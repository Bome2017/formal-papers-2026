# Formalization of *Breaking ACDGV MinRank Gabidulin Encryption Schemes over Matrix Codes*

## Source & Attribution

- **Title**: *Breaking ACDGV MinRank Gabidulin encryption schemes over matrix codes*
- **Author(s)**: Thai Hung Le
- **Copyright**: Copyright © 2026 Thai Hung Le (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.03328 (`arXiv:2608.03328v2`); arXiv cs.CR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (including [Formalization Notes](#formalization-notes)) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  - `Papers.arxiv_2608_03328.DimKerMConjecture` (Macaulay quotient-dimension conjecture `conj:dim_ker_m`, `article_asiacrypt.tex:602-610`), taken explicitly as a `Prop` hypothesis by Section 3.1 Phase 3 extraction results, with an unconditional `ZMod 2` witness proved in `Papers.arxiv_2608_03328.dimKerMConjecture_toyBasisF2`.

## Scope

All declarations in `Papers.arxiv_2608_03328` (and the supporting commutative-algebra leaf
`PaperLib.RingTheory.Nullstellensatz.ZeroDimensionalExt`) are proved **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no custom axioms.

The formalization covers the mathematical definitions, algebraic modelings, Finiteness and
Eigenvalue theorems (`theo:finiteness`, `theo:ETbasic`), FGLM and eigenvalue extractions,
code-extension recovery, trapdoor decryption reductions, Frobenius-orbit bounds (`lem:orbit_subfield`,
`lem:rankU_le_d`, `prop:dimA_lower` / `prop:frobenius_orbit_full_rank`), random-subspace probability
analysis (`prop:dimA_upper`), asymptotic complexity bounds, Table 1 log₂ bounds, and Macaulay column
counts across Sections 2–7 and Appendices A–C of the compiled LaTeX source
(`article_asiacrypt.tex`, `arXiv:2608.03328v2`), together with the
random-slicing alternative retained from the `v1` appendix:

- **Theorems 1–2 (`theo:finiteness`, `theo:ETbasic`)**: Exposed directly in
  `Papers.arxiv_2608_03328` (`HybridExtraction.lean`) in full bidirectional (`↔`) generality as
  `finiteness_theorem` / `finiteness_theorem_ideal` and `eigenvalue_theorem` /
  `eigenvalue_theorem_ideal` (recalling `PaperLib.RingTheory.Nullstellensatz.ZeroDimensionalExt`),
  alongside their specializations to `affineMinorIdeal K t₀` (`finite_zeroLocus_affineMinorIdeal`,
  `exists_zeroLocus_of_distinct_eigenvalues`).
- **Explicit conjecture hypothesis (`conj:dim_ker_m`)**: Results in Section 3.1 Phase 3 that rely
  on the zero-dimensional Macaulay quotient conjecture take
  `Papers.arxiv_2608_03328.DimKerMConjecture` (`FiniteDimensional F (...) ∧ Module.finrank F (...) = m`)
  explicitly as a `Prop` hypothesis; an unconditional concrete witness over `ZMod 2` is proved in
  `Papers.arxiv_2608_03328.dimKerMConjecture_toyBasisF2`.
- **Random-subspace probability model (`prop:dimA_upper`) and empirical tables**: Section 6.2
  formalizes the deterministic reduction bridges connecting `1 ≤ a₁(V)`, `#𝒮(V) > m`, and
  `dim_{F_q} A > m` under prime `m`, the paper's empirical EGMC assumption `a_m(V) = 1`, and
  `dim_{F_q} A = #𝒮(V)` (or affine-chart embedding) (`card_projectiveRankOneSolutions_gt_iff_rationalRankOneCount_pos`,
  `finrank_quotient_gt_of_rationalRankOneCount_pos`, `finrank_quotient_gt_iff_rationalRankOneCount_pos`),
  together with the exact uniform Grassmannian expectation and Markov inequality for
  `Pr[1 ≤ a₁(L₀)]` (`expected_rationalRankOne_eq`, `markov_prob_rationalRankOne_pos`,
  `prob_dimA_gt_of_randomSubspace_le_sharp`). Note that on arbitrary Grassmannian subspaces
  `L₀ ∈ Gr(r₀, ab)`, the bridge from `a₁(L₀) ≥ 1` to `dim A > m` depends on `a_m = 1` and
  `dim A = #𝒮`. Empirical Macaulay matrix ranks (`1000` random trials in Appendices A–B) and
  implementation timings (`< 10` minutes in Section 1) are outside the analytical scope. For the
  four Table 1 rows with `ℓ₂ = 0` (`article_asiacrypt.tex:114, 122-124`), the formalization verifies
  exact log₂ bounds for the displayed formula `eq:guessU_solveV_cost_main`
  (`article_asiacrypt.tex:1496-1503`: `174..175`, `242..243`, `263..264`, and `241..242` bits,
  whereas Table 1 prints `186`, `255`, `275`, and `253`; the winning direction
  `min(V → U, U → V)` is determined by `V → U` at `35`, `38`, `41`, and `41` bits).
- **Statement discrepancies and repairs**: Three discrepancies identified in the compiled source
  (`prop:main_prop`, `prop:dimA_upper`, and Appendix C's encryption residuals) are proved false by
  concrete counterexamples and repaired in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Source Coverage | Summary |
| :--- | :--- | :--- |
| [`Papers.arxiv_2608_03328`](Papers/arxiv_2608_03328/) | Root export | Re-exports all eight paper modules |
| [`Preliminaries`](Papers/arxiv_2608_03328/Preliminaries.lean) | Section 2 | Vectorization, Frobenius powers, matrix-code equivalence, stabilizer algebras, `GL`/`Gr` counts, Overbeck Frobenius sums, `RRC`, `EGMC` `PMF` distribution, EGMC security problems |
| [`HybridModeling`](Papers/arxiv_2608_03328/HybridModeling.lean) | Section 3.1 Phases 1–2 | Valid column compressions, Grassmannian subspace bridge and probability, repaired `prop:main_prop`, bilinear system `A(V)` |
| [`HybridExtraction`](Papers/arxiv_2608_03328/HybridExtraction.lean) | Section 3.1 Phases 2–4 | `DimKerMConjecture`, Frobenius stability, Theorems 1–2 (`finiteness_theorem`, `eigenvalue_theorem`), eigenvalue/FGLM extraction, rank-1 factorization, soundness |
| [`GuessUSolveV`](Papers/arxiv_2608_03328/GuessUSolveV.lean) | Section 3.2 (and v1 random slicing) | Valid row compressions, trace-dual Gabidulin theorem, systematic MDS parity checks, bilinear system `systemMatrixGuessU`, random slicing |
| [`CodeExtension`](Papers/arxiv_2608_03328/CodeExtension.lean) | Section 4 | Punctured reconstruction, canonical lift, extension kernel `ℒ`, full length-`n` Gabidulin extension theorem |
| [`Cryptanalysis`](Papers/arxiv_2608_03328/Cryptanalysis.lean) | Section 5, Appendix C | Unique Gabidulin decoding, EGMC-McEliece and EGMC-Niederreiter decryption and equivalent-trapdoor key recovery |
| [`OrbitProbability`](Papers/arxiv_2608_03328/OrbitProbability.lean) | Section 6 | Orbit subfields (`lem:orbit_subfield`), `lem:rankU_le_d` (`rank_rowCompOfVec_le_of_mem_frobeniusPow`), Macaulay lower bound `dim A ≥ m`, prime orbit decomposition, Segre count, Prop. 3 reduction bridges, sharp repaired `prop:dimA_upper`, `𝔽₂` counterexample |
| [`ComplexityAndErrata`](Papers/arxiv_2608_03328/ComplexityAndErrata.lean) | Section 7, Table 1, Appendices A–B | Complexity formulas, Table 1 log₂ bounds, Macaulay column counts `binom(n + D, D)`, and counterexamples for `prop:main_prop` and Appendix C |

## Shared Upstream Foundations

General mathematical infrastructure is imported from `Mathlib`, `TauCeti`, and `PaperLib`:

- `PaperLib.RingTheory.Nullstellensatz.ZeroDimensionalExt` (Finiteness and Eigenvalue theorems
  for zero-dimensional ideals, quotient dimension lower bound from distinct affine zeros, and
  transpose multiplication-matrix eigenvector characterization).
- `PaperLib.InformationTheory.Coding.{Gabidulin,RankMetric}` (vector and matrix Gabidulin codes,
  `basisCoordMatrix`, and minimum rank distance bounds).
- `PaperLib.FieldTheory.Finite.{MooreMatrix,SubfieldLattice}` (Moore matrices, finite-field
  subfield lattice `frobeniusPow`, and trace surjectivity).
- `PaperLib.LinearAlgebra.FiniteDimensional.{GaussianBinomial,GaussianBinomialBounds,SubspaceCount}`
  (Gaussian binomial coefficients, asymptotic bounds, and Grassmannian subspace counts).

## Formalization Notes

Source: Thai Hung Le, *Breaking ACDGV MinRank Gabidulin encryption schemes over matrix codes*,
`arXiv:2608.03328v2` (`article_asiacrypt.tex`).

All counterexamples and repaired statements below are formalized **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`).

### 1. Fixed-Basis Hyperplane Characterization under Two-Sided Equivalence (`prop:main_prop`)

- **Location**: `article_asiacrypt.tex:441-464` (`\label{prop:main_prop}`, `arXiv:2608.03328v2`).
- **Source statement**: Section 3.1 fixes an `F_q`-basis `\gamma` for `\col_{\F_{q^m}} = (\Psi_\gamma^{-1})^{\oplus (k+1)}` and states that if `\mathcal{S}_{U,V}` is two-sided equivalent (`L \Psi_{\gamma'}(\mathcal{D}) R`) to the matrix representation of a `[k+1, k]` Gabidulin code over `\F_{q^m}`, then `\col_{\F_{q^m}}(\mathcal{S}_{U,V}) = \{x \in \F_{q^m}^{k+1} : \langle h, x \rangle = 0\}` for some nonzero `h \in \F_{q^m}^{k+1}` (justifying `\gamma' = \gamma` because equivalence permits left multiplication by `\GL_m(\F_q)`).
- **Discrepancy**: Two-sided equivalence permits replacing `\mathcal{S}_{U,V}` by `L \mathcal{S}_{U,V} R`, whereas `\mathcal{S}_{U,V}` itself already fixes the left action of `U`. A left multiplier `L \in \GL_m(\F_q)` need not commute with `\F_{q^m}`-multiplication under `\Psi_\gamma`, so `\col_\gamma(\mathcal{S}_{U,V})` need not be an `\F_{q^m}`-linear hyperplane even though `L^{-1} \mathcal{S}_{U,V}` is.
- **Counterexample**: `Papers.arxiv_2608_03328.prop_main_prop_counterexample` (`Papers/arxiv_2608_03328/ComplexityAndErrata.lean`) constructs a minimal binary counterexample over `F = ZMod 2`, `E = GaloisField 2 3` (`k = 1`, `m = 3`) with basis `\gamma = (1, \alpha, \alpha^2)`, `g = (1, \alpha)`, `U = I_3 + E_{0,2} \in \GL_3(\F_2)`, and `V = I_2`, where `S = U C V` is equivalent to `\Psi_\gamma(\mathcal{G}_g(2, 1, 3))` yet `\col_\gamma(S)` is annihilated by no nonzero `h \in E^2` (note that at `m = 2`, `\GL_2(\F_2) \cong \F_4^\times \rtimes \mathrm{Gal}(\F_4/\F_2)` acts semilinearly and always preserves `\F_4`-lines).
- **Repaired theorems**:
  - `Papers.arxiv_2608_03328.prop_main_prop_rightEquiv` (`Papers/arxiv_2608_03328/HybridModeling.lean`): holds verbatim under right equivalence `S = \Psi_\gamma(\mathcal{G}_g(k+1, k, m)) R` with the fixed basis `\gamma`.
  - `Papers.arxiv_2608_03328.prop_main_prop_quotient` (`Papers/arxiv_2608_03328/HybridModeling.lean`): whenever `S_{U,V}` is two-sided equivalent to `\Psi_\gamma(\mathcal{G}_g(k+1, k, m))`, there exists an equivalent row compression `U' = L U` in the same `(U, V)` equivalence class such that `\col_\gamma(S_{U',V})` is an `E`-hyperplane `{x : \langle h, x \rangle = 0}`.

### 2. Omitted `(q / (q - 1))^2` Factor in the Random-Subspace Probability Bound (`prop:dimA_upper`)

- **Location**: `article_asiacrypt.tex:1374-1478` (`\label{prop:dimA_upper}`, `\label{eq:Ea1_asymp_general}` at `L1439-1449`, `arXiv:2608.03328v2`).
- **Source statement**: Under prime `m`, `a_m(V) = 1`, and the uniform random-subspace model on `\mathrm{Gr}(r_0, \mathcal{M}_{(k+1) \times (m+\ell_1)}(\F_q))` with `r_0 = m + (k+1)\ell_1`, the proposition states `\Pr[\dim_{\F_q} A > m] \le q^{(1-k)(m-1)+\ell_1}`.
- **Discrepancy**: Passing from the exact expectation `((q^{r_0} - 1)(q^a - 1)(q^b - 1)) / ((q - 1)^2 (q^{ab} - 1))` (`a = k+1`, `b = m+\ell_1`) to `q^{r_0 + a + b - ab - 2} = q^{(1-k)(m-1)+\ell_1}` in `article_asiacrypt.tex:1448` drops the factor `(q / (q - 1))^2` arising from `(q^a - 1)/(q - 1) \le (q/(q - 1)) q^{a-1}` and `(q^b - 1)/(q - 1) \le (q/(q - 1)) q^{b-1}`.
- **Counterexamples**:
  - `Papers.arxiv_2608_03328.prop_dimA_upper_counterexample` (`Papers/arxiv_2608_03328/OrbitProbability.lean`) exhibits `F = ZMod 2`, `k = 2`, `m = 3`, `\ell_1 = 0` (`m` prime, `k \ge 2`, `k < m`, `a = 3`, `b = 3`, `r_0 = 3`), where `|\Sigma_0| = 49`, `|\mathrm{Gr}(3, 9)| = 788035`, `\mathbb{E}[a_1] = 49/73 > 1/4 = 2^{(1-2)(3-1)+0}`, and the Bonferroni pair-incidence lower bound gives `\Pr[a_1 \ge 1] \ge 379603/788035 > 1/4`.
  - `Papers.arxiv_2608_03328.not_prop_dimA_upper_unadjusted` refutes the universal unadjusted inequality (with standing hypotheses `Nat.Prime m`, `2 \le k`, and `k < m`) across all type universes.
- **Repaired theorems and reduction bridges**:
  - `Papers.arxiv_2608_03328.card_projectiveRankOneSolutions_gt_iff_rationalRankOneCount_pos`, `Papers.arxiv_2608_03328.finrank_quotient_gt_of_rationalRankOneCount_pos`, and `Papers.arxiv_2608_03328.finrank_quotient_gt_iff_rationalRankOneCount_pos` (`Papers/arxiv_2608_03328/OrbitProbability.lean`): formalize the deterministic equivalence between `1 \le a_1(V)`, `\#\mathcal{S}(V) > m`, and `\dim_{\F_q} A > m` under prime `m`, `a_m(V) = 1`, and `\dim_{\F_q} A = \#\mathcal{S}(V)`.
  - `Papers.arxiv_2608_03328.expected_rationalRankOne_le_sharp` and `Papers.arxiv_2608_03328.prob_dimA_gt_of_randomSubspace_le_sharp` (`Papers/arxiv_2608_03328/OrbitProbability.lean`) prove for all prime powers `q \ge 2`, `k \ge 1`, `m \ge 1`, and `\ell_1 \ge 0`:
    `\Pr[a_1 \ge 1] \le \mathbb{E}[a_1] \le (q / (q - 1))^2 q^{(1-k)(m-1)+\ell_1} \le 4\, q^{(1-k)(m-1)+\ell_1}`.

### 3. Omitted Scrambler `P` and Lower Error Blocks in Appendix C Decryption Residuals

- **Location**: `article_asiacrypt.tex:1708, 1753-1755` (`\label{fig:egmc_mceliece}` and `\label{fig:egmc_niederreiter}`, Appendix C, `arXiv:2608.03328v2`).
- **Source statement**: In the decryption step of Figure 1 (`fig:egmc_mceliece`, `article_asiacrypt.tex:1708`), the source writes `Y - (E' \mid N) Q = \sum_{i=1}^{km} \mu_i M_i` (with `(E' \mid N) \in \F_q^{m \times (m+\ell_2)}`), omitting the left scrambler `P \in \GL_{m+\ell_1}(\F_q)` and the `\ell_1` bottom rows `(N' \mid N'')` of `P^{-1} E Q^{-1}` (which have ambient size `(m+\ell_1) \times (m+\ell_2)` matching `Y` and `M_i`). Analogously, Figure 2 (`fig:egmc_niederreiter`, `article_asiacrypt.tex:1753-1755`, Steps 5–6) writes `E = (E' \mid N) \in \mathcal{M}_{m \times (m+\ell_2)}(\F_q)` and solves `c = \sum \bar{e}_i \boldsymbol{h}_i^\top` with `\bar{e} = \mathrm{Unfold}(E)`, likewise omitting `P`, `Q`, and the lower `\ell_1` error rows `(N' \mid N'')` of `P^{-1} E Q^{-1}`.
- **Counterexample**: `Papers.arxiv_2608_03328.appendixD_omitted_scrambler_decodable_counterexample` (`m = 3`, `k = 1`, `\ell_1 = \ell_2 = 0`, `r = 1`, satisfying the unique decoding radius `2r < m - k + 1`, `Papers/arxiv_2608_03328/ComplexityAndErrata.lean`) constructs an `EGMCSecret` instance with `P \ne 1`, `Q = 1`, `\mu = 0`, and nonzero rank-1 error `Err` where `Y - E' Q \ne \sum \mu_i M_i` while the full-block equation `Y - P \mathrm{blockEmbed}(E', N, N', N'') Q = \sum \mu_i M_i` holds.
- **Repaired theorems**:
  - `Papers.arxiv_2608_03328.egmcMcEliece_decrypt_fullBlock_residual` and `Papers.arxiv_2608_03328.egmcMcEliece_decrypt_topLeft` (`Papers/arxiv_2608_03328/Cryptanalysis.lean`).
  - `Papers.arxiv_2608_03328.egmcNiederreiter_decrypt_syndrome` (`Papers/arxiv_2608_03328/Cryptanalysis.lean`), solving for the remaining `(N, N', N'')` blocks of `P^{-1} E Q^{-1}` via `P \mathrm{blockEmbed}(E', N, N', N'') Q`.

### 4. Note on Table 1 `U \to V` Entries when `\ell_2 = 0`

- **Location**: `article_asiacrypt.tex:114, 122-124, 1496-1503` (`\label{tab:attack_cost_summary}`, `arXiv:2608.03328v2`).
- **Observation**: Formula `eq:guessU_solveV_cost_main` (`C_{U \to V} = q^{m\ell_1} \binom{m + \ell_2(1 + k(m-k)) + 1}{2}^\omega` with `\omega = 2.8`) matches all `16` printed `V \to U` values and all `12` printed `U \to V` values with `\ell_2 > 0` to within `0.5` bits (`costVtoU_table1_bounds`, `costUtoV_table1_bounds` in `Papers/arxiv_2608_03328/ComplexityAndErrata.lean`). For the four rows with `\ell_2 = 0` (`(2,17,37,4,0)`, `(2,23,43,5,0)`, `(2,33,47,5,0)`, `(2,41,53,4,0)`), formula `eq:guessU_solveV_cost_main` gives `174.48`, `242.68`, `263.39`, and `241.35` bits respectively (`costUtoV_table1_ell2_zero_bounds`), whereas Table 1 prints `186`, `255`, `275`, and `253`. The overall minimum `\min\{\log_2 C_{V \to U}, \log_2 C_{U \to V}\}` (`35, 38, 41, 41`, verified in `hybridCostLog2_table1`) is unchanged.
