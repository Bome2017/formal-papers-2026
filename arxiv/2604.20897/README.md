# Watts-per-Intelligence Part II: Algorithmic Catalysis (`arXiv:2604.20897v2`)

Lean 4 formalization of Elija Perrier, *"Watts-per-Intelligence Part II: Algorithmic Catalysis"*
(`arXiv:2604.20897v2`), developed under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) on top of `PaperLib.Computability.KolmogorovComplexity.MutualInformation` and
`PaperLib.Computability.Complexity.PolynomialHierarchy`.

## Formalization Notes

The notes below record statement-level discrepancies identified in Elija Perrier, *"Watts-per-Intelligence Part II: Algorithmic Catalysis"* (`arXiv:2604.20897v2`, `samplepaper.tex`). Both discrepancies remain present in `arXiv:2604.20897v2` and are repairable (with sharp amended hypotheses under which all downstream theorems follow):

1. **Lemma 2 (`\label{lem:zurek-bennett}`, Eq. (10))**:
   - **Source location**: `samplepaper.tex` (`arXiv:2604.20897v2`), standing assumption at lines
     467–471 (and line 651), Lemma 2 (`\label{lem:zurek-bennett}`, Eq. (10)) at lines 483–493,
     and proof step at lines 527–534.
   - **Note**: Section 5 assumes only marginal uninformativeness of the initial state,
     $$K_U(\sigma(\Class) \mid S_0) = K_U(\sigma(\Class)) + O(1)$$
     (lines 470, 651), and asserts in the proof of Lemma 2 (lines 527–531) that conditioning on
     $S_0$ changes the mutual information with $\mathcal{D}$ by at most $O(\log)$,
     $$\MutInfo(\mathcal{D} : \sigma(\Class) \mid S_0) \le \MutInfo(\mathcal{D} : \sigma(\Class)) + O(\log),$$
     concluding Equation (10):
     $\Herase \ge \mu - \MutInfo(\mathcal{D} : \sigma(\Class)) - c_U$.
     As stated, marginal uninformativeness of $S_0$ alone does not prevent $S_0$ and $\mathcal{D}$
     from acting as a one-time pad sharing $\sigma(\Class)$: for any $n \ge 3$, a counting
     argument over $\{0,1\}^n \times \{0,1\}^n$ yields $S_0, \sigma \in \{0,1\}^n$ and
     $\mathcal{D} := S_0 \oplus \sigma$ such that:
     1. the reversible involution $(S_0, \mathcal{D}) \mapsto (S_0 \oplus \mathcal{D}, \mathcal{D})$
        recovers $S = \sigma$ exactly with zero logical erasures ($\Herase = 0$) and empty advice;
     2. both marginal mutual informations are at most logarithmic:
        $\MutInfo(S_0 : \sigma) \le 2\lfloor \log_2 n \rfloor + c_{\mathrm{log}} + 2$ and
        $\MutInfo(\mathcal{D} : \sigma) \le 2\lfloor \log_2 n \rfloor + c_{\mathrm{log}} + 2$;
     3. yet $\MutInfo(S : \sigma) = \MutInfo(\sigma : \sigma) \ge (n - 2) - c_{\mathrm{self}}$ and
        $\MutInfo(\mathcal{D} : \sigma \mid S_0) \ge (n - 2) - O(1)$, violating both line 530 and
        Equation (10) by an arbitrarily large linear gap $\Omega(n) - O(\log n)$.
   - **Lean counterexample**: `Papers.arxiv_2604_20897.exists_lemma2_xor_counterexample`,
     `Papers.arxiv_2604_20897.exists_lemma2_xor_gap_arbitrarily_large`, and
     `Papers.arxiv_2604_20897.xorAdaptation_involutive` in `Papers/arxiv_2604_20897/Errata.lean`
     (proved unconditionally under standard Lean axioms).
   - **Formalized statement**: Replacing marginal uninformativeness with conditional
     uninformativeness of $S_0$ given $\mathcal{D}$,
     $$K_U(\sigma(\Class) \mid \mathcal{D}) \le K_U(\sigma(\Class) \mid \langle S_0, \mathcal{D}\rangle) + c_0$$
     (which holds automatically whenever $K_U(S_0) \le c_0$, for instance for a canonical
     blank/reset initial substrate $S_0$), restores Lemma 2 cleanly:
     `Papers.arxiv_2604_20897.erasure_ge_of_reversibleSim`,
     `Papers.arxiv_2604_20897.erasure_ge_of_boundedInit`, and
     `Papers.arxiv_2604_20897.lemma2_repaired`. All downstream results (Theorems 2, 3, 4 and
     the Affine-SAT adaptation energy lower bound) are proved from this amended bound.

2. **Theorem 4**:
   - **Source location**: `samplepaper.tex` (`arXiv:2604.20897v2`), Theorem 4, lines 685–690 and proof lines 705–715.
   - **Note**: Theorem 4 assumes that $\descop(\Hw_{\mathrm{exec},2})$ refines
     $\descop(\Hw_{\mathrm{exec},1})$ and states the stronger additive bound
     $$\eta_{1\circ 2} \ge \eta_1 + \eta_2 - c_U$$
     under the condition that
     $\MutInfo(\descop(\Hw_{\mathrm{exec},1}) : \descop(\Hw_{\mathrm{exec},2}) \mid \sigma(\Class)) = O(1)$.
     1. That conditional independence condition together with refinement and full
        `IsAlgorithmicCatalyst` chains does not prevent $\Hw_{\mathrm{exec},1} = \Hw_{\mathrm{exec},2}$
        from both encoding the same complete copy of $\sigma(\Class)$ with
        $\eta_1 = \eta_2 = K_U(\sigma(\Class)) - c_{\mathrm{self}}$. In that case
        $K_U(\descop(\Hw_1) \mid \sigma(\Class)) = O(1)$ forces
        $\MutInfo(\descop(\Hw_2) : \descop(\Hw_1) \mid \sigma(\Class)) = O(1)$, while
        $\MutInfo(\descop(\Hw_2) : \sigma(\Class)) \le K_U(\sigma(\Class))$ is only about half of
        $\eta_1 + \eta_2 \approx 2 K_U(\sigma(\Class))$.
     2. In the proof (lines 709–714), the telescoping identity
        $\MutInfo(\descop(\Hw_2): \sigma(\Class)) = \MutInfo(\descop(\Hw_1): \sigma(\Class)) + (K_U(\sigma(\Class) \mid \descop(\Hw_1)) - K_U(\sigma(\Class) \mid \descop(\Hw_2)))$
        yields $\eta_1 + \eta_2 - (c_1 + c_2)$ when the second stage supplies conditional
        information gain $K_U(\sigma(\Class) \mid \descop(\Hw_1)) - K_U(\sigma(\Class) \mid \descop(\Hw_2)) \ge \eta_2 - c_2$
        rather than marginal selectivity $\eta_2$ of $\Hw_2$ alone.
   - **Lean counterexample**: `Papers.arxiv_2604_20897.exists_composition_additive_eta_counterexample`
     in `Papers/arxiv_2604_20897/Errata.lean` constructs, for every $c_0 \in \mathbb{N}$, a full
     two-stage `IsAlgorithmicCatalyst` chain on an infinite 3-SAT `TaskClass CNFFormula`
     satisfying refinement and uniform $O(1)$ conditional mutual information
     $\MutInfo(\descop(\Hw_2) : \descop(\Hw_1) \mid \sigma(\Class))$ with $\eta_1, \eta_2 > 0$,
     while strictly violating $\MutInfo(\descop(\Hw_2) : \sigma(\Class)) \ge \eta_1 + \eta_2 - c_0$.
   - **Formalized statement**: `Papers.arxiv_2604_20897.composition_additive_eta_repaired` (and
     `Papers.arxiv_2604_20897.composition_eta_ge_add_of_condGain` in
     `Papers/arxiv_2604_20897/CompositionAndExamples.lean`) establishes
     $\MutInfo(\descop(\Hw_2) : \sigma(\Class)) \ge \eta_1 + \eta_2 - (c_1 + c_2)$ under the exact
     conditional information-gain hypothesis
     $K_U(\sigma(\Class) \mid \descop(\Hw_1)) - K_U(\sigma(\Class) \mid \descop(\Hw_2)) \ge \eta_2 - c_2$.

3. **Additional `v2` revision alignment**:
   - Corollary 1 (`samplepaper.tex` `v2` line 440) weakened $K_U(\sigma(\Class) \mid \descop(\Hw_{\mathrm{cache}})) = K_U(\sigma(\Class)) - O(1)$ to $\ge$; `cache_selectivity_bounded` already formalizes the `≥` hypothesis.
   - Section 7.1 (`samplepaper.tex` `v2` line 753) weakened $K_U(\sigma(\Class_{n,d})) = nd + n + O(\log n)$ to $\le$; `prefixComplexity_rawAffineBasis_le` and `prefixComplexity_encodeAffineBasis_le` formalize this upper bound for both the raw offset-and-basis payload and the self-delimiting descriptor `encodeAffineBasis`.

## Source & Attribution

- **Title**: *Watts-per-Intelligence Part II: Algorithmic Catalysis*
- **Author(s)**: Elija Perrier
- **Copyright**: Copyright © 2026 Elija Perrier (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.20897 (`arXiv:2604.20897v2`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Carriers

All Kolmogorov complexity quantities use the prefix-free complexity `Computability.prefixComplexity`,
conditional prefix-free complexity `Computability.prefixComplexityCond`, algorithmic mutual
information `Computability.prefixMutualInfoReal`, and information distance
`Computability.prefixInfoDist` on the universal prefix-free machine
`Computability.univPrefixMachine`.

## Section-to-Module Mapping

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2: WPI framework, `\label{eq:wpi}` | `Papers/arxiv_2604_20897/Defs.lean`, `Catalyst.lean` | `landauerCost`, `Substrate`, `AlgorithmSpec`, `CompSystem`, `TaskClass`, `energyFloor`, `weightedIntelligence`, `wpiRatio`, `wpiLandauerFloor`, `wpiLandauerFloor_le_wpiRatio`, `wpiLandauerFloor_ratio_eq_inv_speedup` |
| Section 3: `\label{eq:mutinfo}`, Definition 1, Definition 2, Lemma 1 | `Papers/arxiv_2604_20897/Defs.lean`, `Catalyst.lean` | `speedupFactor`, `operationBarrier`, `unboundedTasksFilter`, `HasPathwayOpening`, `HasBoundedReconfiguration`, `HasStructuralSelectivity`, `IsAlgorithmicCatalyst`, `RefinesSubstrate`, `operationBarrier_sub_eq_logb_speedup`, `substrate_monotonicity`, `substrate_monotonicity_eta` |
| Section 4: Definition 3, Theorem 1, Corollary 1 | `Papers/arxiv_2604_20897/Defs.lean`, `SelectivityAndCoupling.lean` | `UniversalSearchCostModel`, `programSearchCost`, `IsAdmissibleProgram`, `univSearchCostModel`, `structural_selectivity_minSearchCost`, `structural_selectivity_tight_on_univSearchCostModel`, `structural_selectivity_catalyst`, `baselineWork`, `cacheWork`, `cache_speedup_tendsto_one`, `cache_liminf_eq_one`, `cache_not_algorithmicCatalyst`, `cache_selectivity_bounded` |
| Section 5: Lemma 2, Theorem 2, Theorem 3 | `Papers/arxiv_2604_20897/Defs.lean`, `SelectivityAndCoupling.lean` | `ReversibleAdaptationSim`, `erasure_ge_of_reversibleSim`, `erasure_add_two_log_ge_of_reversibleSim`, `erasure_ge_of_boundedInit`, `adaptationEnergy_ge_of_reversibleSim`, `adaptationEnergy_ge_of_boundedInit`, `coupling_adaptationEnergy_ge`, `breakEvenHorizon_eq_div`, `coupling_breakEvenHorizon_ge`, `coupling_no_breakEven_of_nonpos_savings`, `coupling_no_breakEven_of_neg_savings` |
| Section 6: Theorem 4 | `Papers/arxiv_2604_20897/CompositionAndExamples.lean` | `composition_speedup_eq_mul`, `composition_speedup_ge`, `composition_eta_ge_max`, `composition_eta_ge_add_of_condGain`, `composition_isAlgorithmicCatalyst`, `composition_adaptationEnergy_ge` |
| Section 7.1: Affine-SAT worked example | `Papers/arxiv_2604_20897/CompositionAndExamples.lean` | `IsThreeSATOn`, `MatchesAffineSubspace`, `encodeAffineBasis`, `length_rawAffineBasis`, `prefixComplexity_rawAffineBasis_le`, `prefixComplexity_encodeAffineBasis_le`, `affineSATTaskClass`, `affineSATTaskClass_infinite`, `card_affineSubspace`, `affineSATSpeedup_eq_two_pow`, `logb_affineSATSpeedup_eq`, `affineSAT_selectivity_slack`, `affineSAT_isAlgorithmicCatalyst`, `affineSAT_exists_nondegenerate_catalyst`, `affineSAT_unique_of_affineIndependent`, `affineSAT_adaptationEnergy_ge` |
| Section 7.2: Proposition 1 | `Papers/arxiv_2604_20897/CompositionAndExamples.lean` | `ccLimit_exact_restoration`, `ccLimit_selectivity_bound`, `ccLimit_coupling_degenerates` |
| Lemma 2 & Theorem 4 counterexamples and amended statements | `Papers/arxiv_2604_20897/Errata.lean` | `exists_composition_additive_eta_counterexample`, `composition_additive_eta_repaired`, `xorAdaptationSim`, `xorAdaptation_involutive`, `exists_lemma2_xor_counterexample`, `exists_lemma2_xor_gap_arbitrarily_large`, `lemma2_repaired` |
