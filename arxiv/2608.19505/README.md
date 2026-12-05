# Counting Linear Extensions Faster than $2^n$ (`arXiv:2608.19505`)

Complete Lean 4 (`v4.36.0`) formalization of Keigo Oka, *"Counting Linear Extensions Faster than
$2^n$"* (manuscript title in `main.tex`: *"Breaking the $2^n$ Barrier for Counting Linear
Extensions with a Short Elementary Algorithm"*), establishing unconditionally under standard Lean
axioms that the number of linear extensions $e(P)$ of an arbitrary $n$-element finite poset $P$ can
be computed deterministically on a multi-tape Turing machine in time $O^*(1.89^n)$.

## Source & Attribution

- **Title**: *Counting Linear Extensions Faster than $2^n$*
- **Author(s)**: Keigo Oka
- **Copyright**: Copyright © 2026 Keigo Oka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.19505 (`arXiv:2608.19505`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, equation, lemma, and theorem in Sections 1–5 of
`main.tex` is formalized and proved without `sorry` in
`namespace Papers.arxiv_2608_19505`, including:

1. **Chain-partition ideal bound (Section 2, Equations (1)–(2))**: exact order-ideal recurrence,
   antichain–ideal bijection, Dilworth chain cover, and $|\mathcal{I}(P)| \le 2^n (3/4)^k$.
2. **First-upper-element patterns & profile decoding (Section 3, Equations (3)–(5), Lemma 1)**:
   core split $X = X^- \mathbin{\dot\cup} X^+$ with orientation $s = |X^+| \le k/2$, partition
   $\mathcal{L}(P) = \dot\bigcup_{R\text{ consistent}} \mathcal{L}(P_R)$, and both the
   combinatorial and polynomial-time multi-tape TM profile decoder.
3. **Deadline dynamic program (Section 4, Lemma 2)**: release counts $A_c(I)$, queue-count states
   $(I, q)$, transitions (i) and (ii), weight-preserving correspondence with $e(P_R)$, and exact
   forward layered recurrence.
4. **State-count & numerical bounds (Section 5, Equations (6)–(8))**: per-pattern state count,
   paired-box stars-and-bars identity, binomial monotonicity bound $(n + 1) \cdot 2^k \binom{n}{k}$,
   candidate-profile bound, and verified real inequalities $2 (3/4)^{99/500} < 1.8893 < 1.89$ and
   $\frac{500}{401}(\frac{802}{99})^{99/500} < 1.887 < 1.89$.
5. **Deterministic $O^*(1.89^n)$ multi-tape Turing machine algorithm (Theorem 1)**: full
   polynomial-time maximum-antichain computation (via `CslibFrontier.Algorithms.Order.Dilworth`
   and WordRAM-to-TM simulation), streaming radix-sort/merge layered DP engine, Branch 1
   order-ideal DP, Branch 2 profile enumeration + pattern decoding + acyclicity check + layered
   deadline DP, exact correctness `countLinearExtensions P = P.numLinearExtensions`, and Theorem 1
   in both `Cslib.Complexity.ComputableInTimeO` and `Cslib.Complexity.ComputableInExpTime`
   ($\delta = \log_2(1.89) < 1$) forms, together with concrete 6-element non-vacuity witnesses
   exercising both branches.

Appendix A of `main.tex` contains a standalone Python verification script not used in any proof
and is outside the formal mathematical claims.

## Upstream Declarations Reused

- **`Mathlib`**: `IsAntichain`, `IsChain`, `IsLowerSet`, `Relation.TransGen`, `OrderDual`,
  `Nat.choose`, `Real.rpow`, `Real.logb`.
- **`Cslib` & `CslibFrontier`**:
  - `Cslib.Complexity.ComputableInTimeO`, `Cslib.Complexity.ComputableInExpTime`
    (`CslibFrontier.Computability.Complexity.FineGrained.FunctionRates`)
  - `Turing.MultiTapeTM.ComputableInO`, `Turing.MultiTapeTM.ComputableInPolyTime`,
    `Turing.MultiTapeTM.encNat`, `Turing.MultiTapeTM.encUnary`, `Turing.MultiTapeTM.encBits`,
    `Turing.MultiTapeTM.encList`, `Turing.MultiTapeTM.encPair`, `Turing.MultiTapeTM.encOption`
  - `CslibFrontier.Algorithms.Order.Dilworth` (`PosetInstance`, `posetChainCoverProgram`,
    `posetChainCover_spec`) and `CslibFrontier.Computability.WordRAM.TuringSimulation` for
    polynomial-time maximum-antichain computation.

## Module Structure

| Module | Role |
| :--- | :--- |
| `Papers/arxiv_2608_19505/Defs.lean` | Canonical finite poset carrier `FinitePoset`, linear extensions `numLinearExtensionsOf`, `orderIdeals`, `posetWidth`, binary encoding `encFinitePoset`, and basic polytime accessors. |
| `Papers/arxiv_2608_19505/ChainPartition.lean` | Section 2: order-ideal recurrence, ideal–antichain bijection, and Equations (1)–(2). |
| `Papers/arxiv_2608_19505/ProfileDecoding.lean` | Section 3: Lemma 1 (`decodeProfile`), core split $X^- \dot\cup X^+$ (Equation (3)), patterns & relations (Equation (4)), and partition (Equation (5)). |
| `Papers/arxiv_2608_19505/ProfileDecodingTM.lean` | Polynomial-time multi-tape TM realization `decodeProfileList` of Lemma 1 and exact agreement with `decodeProfile`. |
| `Papers/arxiv_2608_19505/DeadlineDP.lean` | Section 4: deadline classes, release counts $A_c(I)$, transitions (i)–(ii), Lemma 2 (`deadlineDP_totalWeight_eq`), and forward layered recurrence. |
| `Papers/arxiv_2608_19505/StateCount.lean` | Section 5: Equations (6)–(8), paired-box stars-and-bars identity, candidate-profile bound, and exact $1.89^n$ numerical inequalities. |
| `Papers/arxiv_2608_19505/MaxAntichainTM.lean` | Polynomial-time multi-tape TM computation of a maximum antichain (`maxAntichainList`, `maxAntichainMask`) via Dilworth's algorithm and WordRAM simulation. |
| `Papers/arxiv_2608_19505/RadixMerge.lean` | Streaming list traversal, LSD radix sort (`radixSort`), sorted merge (`mergeSorted`), and linear-in-table-size TM complexity bounds. |
| `Papers/arxiv_2608_19505/LayeredDP.lean` | Generic streaming layered-DP engine (`dpLayerStep`, `layeredDP`) and streaming weight summation (`sumWeights`) with TM complexity bounds. |
| `Papers/arxiv_2608_19505/Branch1DP.lean` | Branch 1 order-ideal DP (`countBranch1`), exactness, and $O^*(\lvert\mathcal{I}(P)\rvert)$ multi-tape TM bound. |
| `Papers/arxiv_2608_19505/PatternEnumTM.lean` | Fixed-width bit-packing, poset orientation (`orientPoset`, `orientCtx`), pattern edge matrix, Boolean transitive closure, and polynomial-time acyclicity test. |
| `Papers/arxiv_2608_19505/ProfileEnumTM.lean` | Layered weak-composition enumeration of candidate profiles (`enumProfilesOfPoset`) in $O^*((\binom{n}{k} + 1))$ time when $2 k < n$. |
| `Papers/arxiv_2608_19505/Branch2Bridge.lean` | Concrete bit-encoded Branch 2 states (`encodeBranch2State`), release counters (`releasedCountList`), and exact semantic bridges to `ProfileDecoding` and `DeadlineDP`. |
| `Papers/arxiv_2608_19505/Branch2Init.lean` | Stage 2a consistent-pattern filter and initial deadline-DP layer (`initBranch2`) with exact specification and TM bound. |
| `Papers/arxiv_2608_19505/Branch2Expand.lean` | Stage 2b polynomial-time deadline-DP transition expander (`expandBranch2`) and exact weighted agreement with `transWeight`. |
| `Papers/arxiv_2608_19505/Branch2DP.lean` | Full Branch 2 layered deadline DP (`branch2Layer`, `countBranch2`), exactness, state/weight bounds, and $O^*((n + 1) \cdot 2^k \binom{n}{k})$ TM bound. |
| `Papers/arxiv_2608_19505/Algorithm.lean` | Main algorithm (`countLinearExtensions`), Theorem 1 (`countLinearExtensions_computableInTimeO`, `countLinearExtensions_computableInExpTime`), and concrete 6-element non-vacuity witnesses. |

## Paper-to-Lean Correspondence

All declarations below live in `namespace Papers.arxiv_2608_19505`.

| Paper reference (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Theorem 1 (`thm:main`, lines 64–66, 251–281) | `countLinearExtensions`, `countLinearExtensions_eq`, `countLinearExtensions_ofEquiv`, `countLinearExtensions_computableInTimeO`, `countLinearExtensions_computableInExpTime`, `real_logb_189_lt_one`, `exists_expTime_lt_one` |
| Section 2 order-ideal DP recurrence & bijection (lines 72–79) | `numLinearExtensionsSub_empty`, `numLinearExtensionsSub_eq_sum_maximal`, `orderIdealsEquivAntichains`, `countBranch1_eq`, `countBranch1_inO` |
| Section 2 chain-product bound (lines 86–89) | `numOrderIdeals_le_chain_prod` |
| Equation (1) (`eq:chain-one`, lines 90–97) | `chain_one_nat`, `chain_one_real`, `chain_one_eq_one`, `chain_one_eq_two` |
| Equation (2) (`eq:ideal-bound`, lines 98–101) | `numOrderIdeals_mul_four_pow_le`, `numOrderIdeals_le_pow_three_fourths` |
| Section 3 core partition & Equation (3) (`eq:s-bound`, lines 105–120) | `core_eq_union_minus_plus`, `disjoint_coreMinus_corePlus`, `card_coreMinus_add_card_corePlus`, `corePlus_le_half_or_coreMinus_le_half`, `card_corePlus_reverse`, `orientAntichain_spec` |
| Section 3 pattern relations & Equation (4) (`eq:pattern-relations`, lines 122–129) | `Pattern`, `patternEdge`, `patternTC`, `Pattern.IsConsistent`, `PatternPoset` |
| Equation (5) (`eq:partition`, lines 130–133) | `linearExtPartitionEquiv`, `numLinearExtensionsOf_eq_sum_consistent_patterns` |
| Lemma 1 (`lem:profile`, lines 136–156) | `decodeProfile`, `decodeProfile_sound`, `decodeProfile_complete`, `profile_decoding_unique`, `decodeProfileList`, `decodeProfileList_eq_decodeProfile`, `decodeProfileList_computableInPolyTime` |
| Section 3 profile uniqueness & pattern enumeration (lines 158–164) | `consistent_pattern_realizable`, `consistent_pattern_profile_injective`, `enumProfilesOfPoset_inO`, `initBranch2_spec`, `initBranch2_inO` |
| Section 4 deadlines, release counts, and transitions (i)–(ii) (lines 168–190) | `deadline`, `corePlus_isUpperSet_patternTC`, `patternTC_to_antichain_iff`, `releasedCount`, `DeadlineState`, `initialState`, `terminalState`, `deadlineStep`, `expandBranch2_sound_and_weight` |
| Lemma 2 (`lem:deadline`, lines 192–202) | `pathWeightFrom_idealProjection`, `deadlineDP_totalWeight_eq`, `numLinearExtensionsOf_eq_sum_deadlineDP`, `countBranch2_eq` |
| Equation (6) (`eq:state-one`, lines 212–216) | `card_reachableStates_le` |
| Equation (7) (`eq:state-sum`, lines 218–226) | `sum_weakCompositions_prod_add_one`, `sum_card_reachableStates_le` |
| Equation (8) (`eq:binom-bound`, lines 228–241) | `choose_deadline_bound`, `sum_card_reachableStates_le_binom`, `length_branch2Layer_le`, `countBranch2_inO` |
| Section 5 candidate-profile count bound (lines 243–249) | `candidate_profiles_le_choose`, `length_enumProfilesOfPoset_le` |
| Section 5 numerical base bounds (lines 251–281) | `branch1_base_lt`, `branch1_bound_le`, `branch2_base_lt`, `branch2_bound_le` |
| Non-degenerate concrete witnesses (non-vacuity) | `witness_branch1_and_branch2` |
