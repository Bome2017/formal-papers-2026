# Letting Homogeneity Entropy Select S-Pairs in Buchberger's Algorithm

Formalization in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the mathematical definitions, lemmas, theorems, reduction criteria, Algorithm 1 execution semantics, and S-pair selection strategies from `arXiv:2606.07321v2`.

## Source & Attribution

- **Title**: *Letting Homogeneity Entropy Select S-Pairs in Buchberger's Algorithm*
- **Author(s)**: Uzma Shafiq, Matthew England, AmirHosein Sadeghimanesh, Nayyar Zaidi
- **Copyright**: Copyright © 2026 Uzma Shafiq, Matthew England, AmirHosein Sadeghimanesh, Nayyar Zaidi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.07321 (`arXiv:2606.07321v2`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, equations, lemmas, theorems, pair-update reduction criteria, Algorithm 1 semantics, and S-pair selection strategies in `arXiv:2606.07321v2` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero imported megatheorems and zero open-conjecture assumptions:

- **Section 2 & Subsection 2.1 (`Preliminaries.lean`)**:
  - Monomial degrees, total degrees, homogeneous components, decomposition of any polynomial into homogeneous components (`sum_homogeneousComponent_eq`), and characterization of homogeneous polynomials as those with a unique nonzero homogeneous component (`exists_isHomogeneous_iff_existsUnique_homogeneousComponent_ne_zero`).
  - Leading monomial $\mathrm{LM}(f)$ (`leadingMonomial`), leading coefficient $\mathrm{LC}(f)$, leading term $\mathrm{LT}(f)$, initial ideal bridge (`initialIdeal_eq_span_leadingMonomial`) to canonical `MonomialOrder.initialIdeal`, and **Definition 1** (`IsPaperGroebnerBasis`) with its equivalence over a field to `MonomialOrder.IsGroebnerBasis` (`isPaperGroebnerBasis_iff_isGroebnerBasis`).
  - Least common multiples of leading monomials $\mathrm{L}(F)$ (`leadingLcm`, `pairLcm`, `tripleLcm`), field-normalized S-polynomials $\mathrm{S}(f, g) = \frac{\mathrm{L}(f, g)}{\mathrm{LT}(f)}f - \frac{\mathrm{L}(f, g)}{\mathrm{LT}(g)}g$ (`fieldSPolynomial`) and their scalar bridge to `MonomialOrder.sPolynomial`, reduced polynomials (`IsReducedMod`), **Theorem 2.1** (Buchberger's criterion), and **Equation (1)** (`normal_inequality_fieldSPolynomial`).
- **Subsection 2.2 (`BuchbergerReduction.lean`)**:
  - Buchberger's First Criterion ($\mathrm{L}(f, g) = \mathrm{LM}(f)\mathrm{LM}(g) \implies \overline{\mathrm{S}(f, g)}^{\{f, g\}} = 0$, `isRemainder_fieldSPolynomial_zero_of_pairLcm_eq_add`) and Buchberger's Second Criterion / three-term S-polynomial chain identity (`fieldSPolynomial_chain_identity`, `sPolynomial_chain_identity`) when $\mathrm{L}(f_i, f_j, f_k) = \mathrm{L}(f_i, f_j)$.
  - S-pair queue validity (`IsValidPairQueue`) and formal models of **Algorithm 2** (`naivePairsUpdate`), **Algorithm 3** (simultaneous `basicPairsUpdate` and sequential `basicPairsSeqUpdate` parameterized by `cut : ℕ`, where `cut = 0` checks every pair $(i, j) \in Q$ as in the `v2` pseudocode and `cut = 1` models skipping the final queue element), and **Algorithm 4** (`gebauerMollerPairsUpdate`), proving queue validity, coprime-pair filtering, deduplication uniqueness, and divisibility minimality.
- **Completion and Chain Coverage (`PairChain.lean`)**:
  - One-step field S-polynomial completion (`FieldSPolynomialStep`), embedding into `MonomialOrder.RemainderStep`, Noetherian well-foundedness (`wellFounded_fieldSPolynomialStep`), and `buchberger_fieldSPolynomial_finite_completion`.
  - S-pair chain coverage (`PairChainCovered`, `AllOutsideQCovered`, `PairChainInv`) and the telescope bridge `isPaperGroebnerBasis_of_pairChainInv_nil` showing that empty-queue chain coverage implies Buchberger's LCM criterion for a Gröbner basis.
- **Section 3 (`HomogeneityEntropy.lean`)**:
  - Term-degree sample space $\Omega_f$ (`degreeSpectrum`), degree fibers (`degreeFiber`) and their identity with supports of homogeneous components (`degreeFiber_eq_support_homogeneousComponent`), the homogeneity probability distribution $p_f$ (**Equation (4)**, `homogeneityProb`, `homogeneityPMF`), and **Definition 2** (`homogeneityEntropy`).
  - **Lemma 1**:
    - Part (a): `homogeneityEntropy_eq_zero_of_isHomogeneous` and the sharp equivalence `homogeneityEntropy_eq_zero_iff` ($\mathrm{E}_f = 0 \iff \exists d,\, f.\mathrm{IsHomogeneous}\ d$).
    - Part (b) via `MvPolynomial.IsBinomial`: `homogeneityEntropy_eq_zero_of_isBinomial_isHomogeneous`, `homogeneityEntropy_eq_one_of_isBinomial_not_isHomogeneous`, and `homogeneityEntropy_dichotomy_of_isBinomial`.
    - Part (c): `homogeneityEntropy_nonneg`, `homogeneityEntropy_le_logb_card`, `homogeneityEntropy_bounds` ($0 \le \mathrm{E}_f \le \log_2 |\Omega_f|$), and the uniform maximum-entropy characterization `homogeneityEntropy_eq_logb_card_iff_card_degreeFiber_eq`.
- **Subsection 2.3 & Section 3 (`SelectionStrategies.lean`)**:
  - Bridges to canonical `MonomialOrder.IsDegreeCompatible` (`isDegreeCompatible_degLex` for `grlex`, `isDegreeCompatible_degRevLex` for `grevlex`, `not_isDegreeCompatible_lex` for `lex`), the degree identity $\deg(h) = \deg(\mathrm{LM}(h))$ (`totalDegree_eq_degree_degree_of_isDegreeCompatible`), and the degree-strategy bound $\deg(\overline{\mathrm{S}(f, g)}^F) \le \deg(\mathrm{S}(f, g)) \le \deg(\mathrm{L}(f, g))$ (`degree_strategy_inequality_fieldSPolynomial_of_isDegreeCompatible`).
  - Sugar degree $\mathrm{sugar}(f, g)$ (`sugarDegree`), **Equation (2)** (`totalDegree_fieldSPolynomial_le_sugarDegree`), and the identity $\mathrm{sugar}(f, g) = \deg(\mathrm{L}(f, g))$ for degree-compatible orders (`sugarDegree_eq_degree_pairLcm_of_isDegreeCompatible`) and for homogeneous polynomials (`sugarDegree_eq_degree_pairLcm_of_isHomogeneous`).
  - Candidate scoring (`normalScore`, `degreeScore`, `sugarScore`, `sugarNormalScore`, `entropyScore`) and the five S-pair selection strategies (`selectFirst`, `selectNormal`, `selectDegree`, `selectSugar`, `selectEntropy`) with exact FIFO and Normal tie-breaking rules, coincidence `selectSugar_eq_selectNormal_of_isDegreeCompatible`, queue-membership and score-optimality theorems, and priority of homogeneous S-polynomials under `selectEntropy` (`exists_isHomogeneous_fieldSPolynomial_of_selectEntropy`).
- **Subsections 2.1–2.2 (`BuchbergerAlgorithm.lean`)**:
  - Faithful execution model of **Algorithm 1**: `BuchbergerUpdateKind` (`.naive`, `.basic`, `.basicSeq cut`, `.gebauerMoller`), `applyPairsUpdate`, `BuchbergerAlgoState`, `initBuchbergerState`, and `BuchbergerAlgoStep`.
  - Selector validity (`IsValidPairSelector`) verified for all five strategies (`isValidPairSelector_selectFirst`, `isValidPairSelector_selectNormal`, `isValidPairSelector_selectDegree`, `isValidPairSelector_selectSugar`, `isValidPairSelector_selectEntropy`), loop-invariant preservation (`StateChainInv`), lexicographic Noetherian termination (`wellFounded_buchbergerAlgoStep`), and **Theorem 2.2** (`theorem2_buchberger_algorithm`, `theorem2_buchberger_algorithm_filter`, and `theorem2_ideal_finset_exists`).
- **Sections 2.2 & 4–6 (`Benchmarks.lean`)**:
  - Concrete pair-update and three-term chain witnesses over $\mathbb{Q}[x_0, x_1]$ (`basicNewPairs_pair_X_eq_nil`, `gebauerMollerPairsUpdate_pair_X_eq_nil`, `fieldSPolynomial_chain_witness`).
  - Primality of $32003$ (`prime_32003`, `instFactPrime32003`) equipping $\mathbb{Z}/32003\mathbb{Z}$ with `Field`, `grevlex2` (`TauCeti.MonomialOrder.degRevLex`), separation witnesses (`separation_degRevLex`, `separation_degRevLex_rat`, `separation_degRevLex_zmod32003`), Section 6 tie-fallback converse witnesses (`tieFallbackSystem`, `tieFallbackQueue`, `tieFallback_degRevLex_rat`, `tieFallback_degRevLex_zmod32003`), and concrete Theorem 2.2 executions (`theorem2_benchmarkSystem_rat`, `theorem2_benchmarkSystem_zmod32003`, `theorem2_tieFallbackSystem_rat`, `theorem2_tieFallbackSystem_zmod32003`).

Sections 4 and 5 of `arXiv:2606.07321v2` also report empirical wall-clock runtime measurements and scatter-plot comparisons (`speedup.pdf`, Figure 1, Tables 1–4) on randomly generated polynomial corpora and the external PHCpack benchmark suite (noting that the Python experiments in Subsection 4.2 additionally inter-reduce the basis after insertion); the mathematical coefficient fields ($\mathbb{Z}/32003\mathbb{Z}$ and $\mathbb{Q}$), monomial order (`degRevLex`), strategy-separation phenomena, Section 6 tie-fallback behavior, and concrete Theorem 2.2 executions are formalized in `Benchmarks.lean`.

## Formalization Notes

- **Lemma 1(c) nonzero convention**: In Definition 2, the homogeneity probability distribution $p_f$ is defined over the non-empty term-degree spectrum $\Omega_f$, implicitly assuming $f \neq 0$. In `HomogeneityEntropy.lean`, `homogeneityEntropy_nonneg` proves $0 \le \mathrm{E}_f$ unconditionally, while `homogeneityEntropy_le_logb_card` and `homogeneityEntropy_bounds` make the $f \neq 0$ hypothesis explicit so that $|\Omega_f| \ge 1$ and $\log_2 |\Omega_f| \ge 0$.
- **Algorithm 3 sequential parameter**: `BuchbergerReduction.lean` provides both the simultaneous update `basicPairsUpdate` and the sequential update `basicPairsSeqUpdate` parameterized by `cut : ℕ`; setting `cut = 0` checks every pair $(i, j) \in Q$ as written in Algorithm 3 of `arXiv:2606.07321v2`, while `cut = 1` also covers skipping the final queue element.

## Module Structure

| Module | Paper Section(s) | Main Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2606_07321/Preliminaries.lean` | Section 2, Subsection 2.1, Subsection 2.3 (Eq. 1) | Homogeneous components, $\mathrm{LM}/\mathrm{LC}/\mathrm{LT}$, `MonomialOrder.initialIdeal` bridge, Definition 1, $\mathrm{L}(F)$, $\mathrm{S}(f,g)$, Theorem 2.1 (Buchberger's criterion), Equation (1) |
| `Papers/arxiv_2606_07321/BuchbergerReduction.lean` | Subsection 2.2 | Buchberger's First and Second (chain) Criteria, `IsValidPairQueue`, Algorithms 2–4 (`naivePairsUpdate`, `basicPairsUpdate`, `basicPairsSeqUpdate`, `gebauerMollerPairsUpdate`) |
| `Papers/arxiv_2606_07321/PairChain.lean` | Subsections 2.1–2.2 | `FieldSPolynomialStep`, finite completion, `PairChainCovered`, `AllOutsideQCovered`, `PairChainInv`, telescope bridge to `IsPaperGroebnerBasis` |
| `Papers/arxiv_2606_07321/HomogeneityEntropy.lean` | Section 3 | Degree spectrum $\Omega_f$, degree fibers, homogeneity distribution $p_f$ (Equation (4)), homogeneity entropy $\mathrm{E}_f$ (Definition 2), Lemma 1(a)–(c) |
| `Papers/arxiv_2606_07321/SelectionStrategies.lean` | Subsection 2.3, Section 3 | `IsDegreeCompatible` (`grlex`, `grevlex` vs `lex`), Sugar degree and Equation (2), `selectFirst`/`selectNormal`/`selectDegree`/`selectSugar`/`selectEntropy`, homogeneous priority |
| `Papers/arxiv_2606_07321/BuchbergerAlgorithm.lean` | Subsections 2.1–2.2 | Algorithm 1 state and step semantics, `IsValidPairSelector` for all five selectors, `StateChainInv` for all four `PairsUpdate` modes, termination and Theorem 2.2 |
| `Papers/arxiv_2606_07321/Benchmarks.lean` | Subsection 2.2, Sections 4–6 | Coprime/chain witnesses, $\mathbb{Z}/32003\mathbb{Z}$ and $\mathbb{Q}$ `degRevLex` separation witnesses, Section 6 tie-fallback witnesses, concrete Theorem 2.2 runs |
| `Papers/arxiv_2606_07321.lean` | All | Top-level umbrella re-exporting all modules |
