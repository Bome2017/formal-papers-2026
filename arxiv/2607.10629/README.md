# Independent Set Reconfiguration via Dilworth Decompositions (`arXiv:2607.10629v2`)

This directory contains a Lean 4 formalization of **arXiv:2607.10629v2** (*Independent Set
Reconfiguration via Dilworth Decompositions*, by Ziad Ismaili Alaoui).

## Source & Attribution

- **Title**: *Independent Set Reconfiguration via Dilworth Decompositions*
- **Author(s)**: Ziad Ismaili Alaoui
- **Copyright**: Copyright © 2026 Ziad Ismaili Alaoui (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.10629 (`arXiv:2607.10629v2`); arXiv cs.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, constructions, lemmas, observations, claims, corollaries, theorems, and examples
in the compiled `.tex` source of `arXiv:2607.10629v2` are formalized in Lean 4, reusing canonical
`PaperLib` graph carriers (`SimpleGraph.VicinalLe`, `SimpleGraph.TokenStep`,
`SimpleGraph.IsThresholdGraph`) and extracting the general theory of threshold signed graphs and
vicinal Dilworth-$k$ decompositions into reusable `PaperLib/` leaves:

- **Reusable `PaperLib/` leaves**:
  - `PaperLib/Combinatorics/SimpleGraph/ThresholdDimension/ThresholdSigned.lean`: `SimpleGraph.IsThresholdSignedRep`, `SimpleGraph.IsThresholdSignedGraph`, `SimpleGraph.IsVicinalChain`, `SimpleGraph.IsDilworthKGraph`, `SimpleGraph.dilworthNumber`, `SimpleGraph.IsDilworth2Graph`, `SimpleGraph.IsThresholdSignedGraph.isDilworth2Graph`, `SimpleGraph.IsThresholdGraph.isThresholdSignedGraph`, and standard-axiom separation/sharpness witnesses (`twoK2Graph`, `cycleGraph 4`, `pathGraph 4`, `octahedralGraph 3`, `cycleGraph 5`).
  - `PaperLib/Combinatorics/SimpleGraph/ThresholdDimension/BenzakenDeWerra.lean`: Benzaken–Hammer–de Werra (1985) characterization (`PaperLib.SimpleGraph.IsDilworth2Graph.isThresholdSignedGraph`, `PaperLib.SimpleGraph.isThresholdSignedGraph_iff_isDilworth2Graph`) alongside standard-axiom base cases and obstruction witnesses.
- **Sections 1–2 (`Prelims.lean`)**:
  - Open and closed neighborhoods $\Gamma(u), \Gamma[u]$ (`openNeighborhood`,
    `closedNeighborhood`) and the neighborhood-domination preorder $u \preceq v \iff
    \Gamma(u) \subseteq \Gamma[v]$ (`Dominates`, abbreviating `SimpleGraph.VicinalLe`,
    `StrictlyDominates`, `dominates_refl`, `Dominates.trans`).
  - Threshold signed graphs (`IsThresholdSignedRep`, `IsThresholdSignedGraph`, abbreviating
    `SimpleGraph.IsThresholdSignedRep` / `SimpleGraph.IsThresholdSignedGraph`) with weight
    function $a : V \to \mathbb{R}$, thresholds $S, T > 0$, and weight bound
    $\lvert a(v)\rvert < \min(S, T)$ for all $v \in V$.
  - Dilworth-$k$ graphs (`IsDilworthKGraph`), Dilworth number $\mathcal{D}(G)$ (`dilworthNumber`),
    Dilworth-2 graphs (`IsDilworth2Graph`), explicit two-chain Dilworth decompositions
    $V(G) = A \sqcup B$ (`Dilworth2Decomposition`, `nonempty_dilworth2Decomposition_iff`), and
    general $d$-chain decompositions (`DilworthDecomposition`, `nonempty_dilworthDecomposition_iff`).
  - Benzaken et al. (1985) characterization (`prelims.tex:22-26`): the constructive sign partition
    $V(G) = \{v \mid a(v) < 0\} \sqcup \{v \mid a(v) \ge 0\}$
    (`IsThresholdSignedRep.exists_dilworth2Decomposition`,
    `IsThresholdSignedGraph.isDilworth2Graph` under standard Lean axioms) and the full `↔`
    equivalence `isThresholdSignedGraph_iff_isDilworth2Graph`.
  - The 12-vertex Figure 1 benchmark threshold signed graph (`figIntroGraph`, `figIntroWeights`,
    `figIntroWeightsQ`, `figIntroGraph_adj_iff_rat`, `instDecidableRelFigIntroGraphAdj`,
    `figIntroDecomposition`, `isInducedP4_figIntroGraph`, `figIntroPath4Embedding`,
    `not_isThresholdGraph_figIntroGraph`) with $S = 4.5$ and $T = 5$.
  - $k$-token independent set reconfiguration under Token Jumping (`TokenJumpingStep`,
    `tokenJumpingStep_iff_card_symmDiff`, `TokenJumpingReachable`, `tokenJumpingReconfigGraph`) and
    Sliding Token (`SlidingTokenStep`, `slidingTokenStep_iff_symmDiff_eq_pair`,
    `SlidingTokenReachable`, `slidingTokenReconfigGraph`), bridged to canonical
    `SimpleGraph.TokenJumpStep`, `SimpleGraph.TokenSlideStep`, and `SimpleGraph.TokenStep`,
    together with movable tokens (`IsMovableTJ`, `IsMovableST`).
- **Section 3, Dilworth-2 (`TokenJumping.lean`)**:
  - Chain prefixes $A_r$ (`prefixA`) and $B_s$ (`prefixB`), prefix independent-set monotonicity,
    single-step left-normalisation (`isChainLeftNormalised_iff_inter_eq_chainPrefix`,
    `inter_eq_chainPrefix_of_reflTransGen_isLeftwardChainMove_of_isChainLeftNormalised`,
    `leftNormaliseTJ`, `tokenJumpingStepsWithin_leftNormaliseTJ`, Lemma 1
    `\label{lem:left-normalisation}`), attempted transfer $T_{B \to A}(I)$ (`attemptTransferBToATJ`,
    `leftNormaliseTJ_attemptTransferBToATJ`, `isIndepSet_insert_firstA_erase_lastB_of_mem_sdiff`,
    Observation 1 `\label{lem:transfer-pres-norm}`), `leftNormaliseTJ_eq_of_countA_eq` (Corollary 1
    `\label{cor:nabla-equal}`), greedy $B \to A$ transfer (`transferBToATJ`, `CanTransferBToATJ`,
    `canTransferBToATJ_of_reachable_of_countA_lt`,
    `attemptTransferBToATJ_ne_self_of_reachable_of_countA_lt`, Lemma 2 `\label{lem:greedy}`),
    component-maximum $A$-count (`countA_canonicalTJ_eq_max'`, `countA_canonicalTJ_eq_sup`,
    `countA_canonicalTJ_eq_sSup`, `canonicalTJ_eq_prefix_max`, Lemma 3 `\label{lem:max}`), the
    canonical representative `canonicalTJ`, the reachability characterization
    `tokenJumpingReachable_iff_canonicalTJ_eq`, the computable polynomial-time Token Jumping
    decision procedure (`decideTokenJumping`, `decideTokenJumping_eq_true_iff`,
    `exists_decideTokenJumping_of_isDilworth2Graph`,
    `exists_decideTokenJumping_of_isThresholdSignedGraph`, Theorem 1 `\label{thm:tj}`), and the
    Figure 1 Token Jumping benchmark (`tokenJumpingReachable_figIntroConfigI_figIntroConfigJ`).
- **Section 3, Parameterised $\mathsf{XP}$ Algorithm (`TokenJumpingXP.lean`)**:
  - Token-count vectors $\boldsymbol{\nabla}(S)$ (`DilworthDecomposition.countVec`), $d$-chain
    prefix configurations (`configOfCountVec`), generalised left-normalisation (`leftNormaliseTJ`,
    `tokenJumpingReachable_leftNormaliseTJ`), valid candidate count vectors (`IsValidCountVec`,
    `candidateCountVecs`, `validCountVecs`), exact state-space bounds
    $\le \prod_{i=1}^d (\min(|X_i|, k) + 1) \le (k + 1)^d \le (n + 1)^d$
    (`card_validCountVecs_le_prod`, `card_validCountVecs_le_pow`,
    `card_validCountVecs_le_univ_pow`), the reduced graph $\mathcal{H}_k$ (`reducedGraphTJ`) and
    exact reachability equivalence (`tokenJumpingReachable_iff_reducedGraphTJ_reachable`),
    computable BFS decision procedure (`decideTokenJumpingXP`, `decideTokenJumpingXP_eq_true_iff`,
    `exists_decideTokenJumpingXP_of_isDilworthKGraph`,
    `exists_decideTokenJumpingXP_of_dilworthNumber`, Theorem 2 `\label{thm:xp}`), and concrete
    Dilworth-3 verification on `SimpleGraph.octahedralGraph 3` ($K_{2,2,2}$, `SimpleGraph.dilworthNumber_octahedralGraph_three`).
- **Section 4, Part 1 (`SlidingToken.lean`)**:
  - Exponential vertex weights $w(v) = 2^{\mathrm{rank}(v)}$ (`weightRank`, `vertexWeight`),
    configuration weights $W(I) = \sum_{v \in I} w(v)$ (`configWeight`), injectivity of $W$ on
    finite sets (`configWeight_inj`), and the unique maximum-weight reachable canonical
    configuration $\mathrm{can}(I)$ (`canonicalST`, `slidingTokenReachable_iff_canonicalST_eq`).
  - Single-token reachable destination sets $M_I(v)$ (`SingleTokenSlideStep`, `reachableDestST`,
    Observation 2 `\label{obs:M-invariant}`), the rightmost movable token theorem and $\le 2$
    movable-token bound (`isRightmostInChain_of_isMovableST`,
    `isRightmostInChain_of_mem_reachableDestST_ne`, `isRightmostA_of_isMovableST`,
    `isRightmostB_of_isMovableST`, `ncard_isMovableST_le_two`, `card_filter_isMovableST_le_two`,
    Lemma 4 `\label{lem:rightmost}`), the post-slide rightmost and unique movable token corollary
    (`isRightmostInChain_insert_erase_of_mem_reachableDestST_ne`,
    `eq_of_isMovableST_insert_erase_of_mem_reachableDestST_ne`,
    `isRightmostA_of_slidingTokenStep_to_setA`, `isRightmostB_of_slidingTokenStep_to_setB`,
    Corollary 2 `\label{cor:atmosttwo}`), and the general Dilworth bound $\le \mathcal{D}(G)$ on
    arbitrary graphs (`ncard_isMovableST_le_dilworthNumber`).
  - The linear token ordering $A \prec B$ (`sortedTokens`), the no-overtaking theorem
    (`sortedTokens_insert_erase_of_mem_reachableDestST`), neighborhood-domination blocking
    (`reachableDestST_subset_of_dominates`, `reachableDestST_subset_of_leA`,
    `reachableDestST_subset_of_leB`, Lemma 5 `\label{lem:block}`), greedy inter-chain transfer
    dominance (`reachableDestST_subset_of_transfer_A_to_B`,
    `reachableDestST_subset_of_transfer_B_to_A`, Lemma 6 `\label{lem:greedy-transfer}`), and weight
    optimality of leftmost transfers (`configWeight_insert_erase_le_of_leB`,
    `configWeight_insert_erase_le_of_leA`, Lemma 7 `\label{lem:transfer-weight}`).
- **Section 4, Part 2 (`SlidingTokenLeftNorm.lean`)**:
  - Canonical index-based token access `tokenAt`, chain-wise characterizations of `weightRank`
    (`weightRank_le_iff_cases`, `weightRank_lt_iff_cases`), additive rank potential
    $\Phi(I) = \sum_{v \in I} \mathrm{weightRank}(v)$ (`rankPotential`), token improvement from
    configuration weight improvement (`exists_token_improvement_of_configWeight_lt`, Lemma 10
    `\label{lem:weight-improvement}`), single-chain left-normalisation (`leftNormaliseChainA`,
    `leftNormaliseChainB`), and two-chain left-normalisation (`leftNormaliseST`).
- **Section 4, Part 3 (`SlidingTokenPass.lean`)**:
  - Greedy inter-chain transfers (`transferAToBST`, `transferBToAST`), iterated transfers
    (`iterTransferAToBST`, `iterTransferBToAST`), half-passes (`halfPassAToB`, `halfPassBToA`),
    full passes (`passST`), the LIFO stack return principle (`wellParenthesized_stack_return`),
    pass monotonicity (`pass_monotonicity`, `weightRank_le_passST`, Lemma 9
    `\label{lem:pass-monotonicity}`), and pass weight monotonicity
    (`configWeight_le_configWeight_passST`, `configWeight_lt_configWeight_passST_of_ne`, Corollary 4
    `\label{cor:pass-weight}`).
- **Section 4, Part 4 (`SlidingTokenCanonical.lean`)**:
  - Forced exposure along non-improving reconfiguration sequences
    (`forced_exposure_chainA_of_nonImprovingReachable`,
    `forced_exposure_chainB_of_nonImprovingReachable`, Lemma 11 `\label{lem:forced-exposure}`),
    forced $B \to A$ transfer (`forced_transfer_of_nonImprovingReachable`), one-step pass domination
    (`weightRank_le_passST_of_nonImprovingReachable_step`), fixed-point characterization of
    $\mathrm{can}(I)$ (`eq_canonicalST_of_passST_eq`), the $O(kn)$-pass `Canonical` specification
    (`canonicalAlgST`, `canonicalAlgST_eq_canonicalST`, Theorem 5 `\label{thm:can}`), the Sliding
    Token decision specification (`decideSlidingToken`, `decideSlidingToken_eq_true_iff`,
    `exists_decideSlidingToken_of_isDilworth2Graph`,
    `exists_decideSlidingToken_of_isThresholdSignedGraph`, Theorem 3 `\label{thm:st}`), and the
    Figure 1 Sliding Token benchmark (`slidingTokenReachable_figIntroGraph_pair`).
- **Section 4, Part 5 (`SlidingTokenAlgorithm.lean`)**:
  - Graph-theoretic induced-subgraph connected-component characterization of $M_I(v)$ (`st.tex:3`,
    `freeVertices`, `mem_reachableDestST_iff_reachable_induce`), computable BFS computation of
    $M_I(v)$ (`reachableDestSTComp`, `reachableDestSTComp_eq_reachableDestST`,
    `decidableMemReachableDestST`), fully computable Algorithm 2 (`leftNormaliseSTComp`,
    `halfPassAToBComp`, `halfPassBToAComp`, `passSTComp`, `canonicalAlgSTComp`,
    `canonicalAlgSTComp_eq_canonicalST`, `passSTComp_canonicalAlgSTComp_eq_self`,
    `canonicalPassCountST`, `passSTComp_iterate_canonicalPassCountST`,
    `canonicalPassCountST_le_card_mul`, `decideSlidingTokenComp`,
    `decideSlidingTokenComp_eq_true_iff`, `decidableSlidingTokenReachable`), computable Theorem 3
    (`exists_decideSlidingTokenComp_of_isDilworth2Graph`,
    `exists_decideSlidingTokenComp_of_isThresholdSignedGraph`), Figure 1
    verification (`decideSlidingTokenComp_figIntroGraph_pair`), and direct kernel-reduction
    computability witness on $P_4$ (`p4Graph`, `p4Decomposition`,
    `decideSlidingTokenComp_p4Graph_exec`).
- **Section 4, Part 6 (`SlidingTokenExecution.lean`)**:
  - Exact equality characterization of transfer-weight maximality (`configWeight_le_transferSlideAToBST`,
    `configWeight_le_transferSlideBToAST`), exact two-blockers
    monotonicity with boundary cases (`reachableDestST_subset_of_two_blockers_{A,B}`,
    `two_blockers_{A,B}`, Lemma 8 `\label{claim:two-blockers}`), exact pass-weight equality iff
    (`configWeight_passST_ge_and_eq_iff`, Corollary 4 `\label{cor:pass-weight}`), full pass
    execution sequence (`passExecutionSeq`, `fixed_pass_execution`, Corollary 3
    `\label{cor:fixed-pass}`), Claim 1 (`claim_exp_A`), and execution-sequence
    forced exposure (`forced_exposure_of_reconfig_seq`, `forced_exposure_of_canonical_seq`, Lemma 11
    `\label{lem:forced-exposure}`).
- **Section 5 (`conclusion.tex`)**: Concluding discussion and open questions on graphs of higher
  Dilworth number (no formal theorem claims).

## Section-to-Module Mapping

| Source Section | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 1 (Introduction & Figure 1) | `Papers/arxiv_2607_10629/Prelims.lean` | `figIntroGraph`, `figIntroWeights`, `figIntroWeightsQ`, `figIntroGraph_adj_iff_rat`, `instDecidableRelFigIntroGraphAdj`, `figIntroDecomposition`, `isInducedP4_figIntroGraph`, `figIntroPath4Embedding`, `not_isThresholdGraph_figIntroGraph`, `IsThresholdSignedRep.exists_dilworth2Decomposition` |
| Section 2 (Threshold Signed & Dilworth Theory) | `PaperLib/Combinatorics/SimpleGraph/ThresholdDimension/{ThresholdSigned,BenzakenDeWerra}.lean` | `SimpleGraph.IsThresholdSignedRep`, `SimpleGraph.IsThresholdSignedGraph`, `SimpleGraph.IsVicinalChain`, `SimpleGraph.IsDilworthKGraph`, `SimpleGraph.dilworthNumber`, `SimpleGraph.IsDilworth2Graph`, `SimpleGraph.IsThresholdSignedGraph.isDilworth2Graph`, `PaperLib.SimpleGraph.IsDilworth2Graph.isThresholdSignedGraph`, `PaperLib.SimpleGraph.isThresholdSignedGraph_iff_isDilworth2Graph` |
| Section 2 (Preliminaries) | `Papers/arxiv_2607_10629/Prelims.lean` | `Dominates`, `StrictlyDominates`, `IsThresholdSignedRep`, `IsThresholdSignedGraph`, `IsDilworthKGraph`, `dilworthNumber`, `IsDilworth2Graph`, `isThresholdSignedGraph_iff_isDilworth2Graph`, `Dilworth2Decomposition`, `DilworthDecomposition`, `TokenJumpingStep`, `tokenJumpingStep_iff_isIndepSet_and_tokenStep`, `tokenJumpingStep_iff_card_symmDiff`, `TokenJumpingReachable`, `tokenJumpingReconfigGraph`, `SlidingTokenStep`, `slidingTokenStep_iff_isIndepSet_and_tokenStep`, `slidingTokenStep_iff_symmDiff_eq_pair`, `SlidingTokenReachable`, `slidingTokenReconfigGraph` |
| Section 3 (Token Jumping, Dilworth-2) | `Papers/arxiv_2607_10629/TokenJumping.lean` | `prefixA`, `prefixB`, `isChainLeftNormalised_iff_inter_eq_chainPrefix`, `inter_eq_chainPrefix_of_reflTransGen_isLeftwardChainMove_of_isChainLeftNormalised`, `leftNormaliseTJ`, `leftNormaliseTJ_eq_of_countA_eq`, `attemptTransferBToATJ`, `leftNormaliseTJ_attemptTransferBToATJ`, `isIndepSet_insert_firstA_erase_lastB_of_mem_sdiff`, `tokenJumpingStepsWithin_leftNormaliseTJ`, `canTransferBToATJ_of_reachable_of_countA_lt`, `attemptTransferBToATJ_ne_self_of_reachable_of_countA_lt`, `countA_canonicalTJ_eq_max'`, `canonicalTJ_eq_prefix_max`, `canonicalTJ`, `tokenJumpingReachable_iff_canonicalTJ_eq`, `decideTokenJumping`, `exists_decideTokenJumping_of_isDilworth2Graph`, `exists_decideTokenJumping_of_isThresholdSignedGraph` |
| Section 3 (Token Jumping, $\mathsf{XP}$) | `Papers/arxiv_2607_10629/TokenJumpingXP.lean` | `DilworthDecomposition.countVec`, `configOfCountVec`, `leftNormaliseTJ`, `tokenJumpingReachable_leftNormaliseTJ`, `IsValidCountVec`, `candidateCountVecs`, `validCountVecs`, `card_validCountVecs_le_pow`, `card_validCountVecs_le_univ_pow`, `reducedGraphTJ`, `tokenJumpingReachable_iff_reducedGraphTJ_reachable`, `decideTokenJumpingXP`, `exists_decideTokenJumpingXP_of_isDilworthKGraph`, `exists_decideTokenJumpingXP_of_dilworthNumber`, `octahedralDecomp`, `SimpleGraph.dilworthNumber_octahedralGraph_three` |
| Section 4 (Sliding Token: Structural Properties) | `Papers/arxiv_2607_10629/SlidingToken.lean` | `vertexWeight`, `configWeight`, `configWeight_inj`, `canonicalST`, `reachableDestST`, `isRightmostInChain_of_isMovableST`, `ncard_isMovableST_le_two`, `ncard_isMovableST_le_dilworthNumber`, `isRightmostInChain_insert_erase_of_mem_reachableDestST_ne`, `eq_of_isMovableST_insert_erase_of_mem_reachableDestST_ne`, `isRightmostA_of_slidingTokenStep_to_setA`, `isRightmostB_of_slidingTokenStep_to_setB`, `sortedTokens`, `sortedTokens_insert_erase_of_mem_reachableDestST`, `reachableDestST_subset_of_dominates`, `reachableDestST_subset_of_transfer_A_to_B`, `reachableDestST_subset_of_transfer_B_to_A`, `configWeight_insert_erase_le_of_leB`, `configWeight_insert_erase_le_of_leA` |
| Section 4 (Sliding Token: Left-Normalisation & Lemma 10) | `Papers/arxiv_2607_10629/SlidingTokenLeftNorm.lean` | `tokenAt`, `rankPotential`, `exists_token_improvement_of_configWeight_lt`, `leftNormaliseChainA`, `leftNormaliseChainB`, `leftNormaliseST` |
| Section 4 (Sliding Token: Pass Operator & Lemma 9) | `Papers/arxiv_2607_10629/SlidingTokenPass.lean` | `transferAToBST`, `transferBToAST`, `halfPassAToB`, `halfPassBToA`, `passST`, `wellParenthesized_stack_return`, `pass_monotonicity`, `weightRank_le_passST`, `configWeight_le_configWeight_passST`, `configWeight_lt_configWeight_passST_of_ne` |
| Section 4 (Sliding Token: Canonicality & Theorem 3) | `Papers/arxiv_2607_10629/SlidingTokenCanonical.lean` | `forced_exposure_chainA_of_nonImprovingReachable`, `forced_exposure_chainB_of_nonImprovingReachable`, `forced_transfer_of_nonImprovingReachable`, `eq_canonicalST_of_passST_eq`, `canonicalAlgST`, `canonicalAlgST_eq_canonicalST`, `decideSlidingToken`, `exists_decideSlidingToken_of_isDilworth2Graph`, `exists_decideSlidingToken_of_isThresholdSignedGraph`, `slidingTokenReachable_figIntroGraph_pair` |
| Section 4 (Sliding Token: Computable BFS & Algorithm 2) | `Papers/arxiv_2607_10629/SlidingTokenAlgorithm.lean` | `freeVertices`, `mem_reachableDestST_iff_reachable_induce`, `reachableDestSTComp`, `reachableDestSTComp_eq_reachableDestST`, `canonicalAlgSTComp`, `canonicalAlgSTComp_eq_canonicalST`, `passSTComp_canonicalAlgSTComp_eq_self`, `canonicalPassCountST`, `passSTComp_iterate_canonicalPassCountST`, `canonicalPassCountST_le_card_mul`, `decideSlidingTokenComp`, `decideSlidingTokenComp_eq_true_iff`, `exists_decideSlidingTokenComp_of_isDilworth2Graph`, `exists_decideSlidingTokenComp_of_isThresholdSignedGraph`, `decideSlidingTokenComp_figIntroGraph_pair`, `decideSlidingTokenComp_p4Graph_exec` |
| Section 4 (Sliding Token: Execution Sequences & Exact Claims) | `Papers/arxiv_2607_10629/SlidingTokenExecution.lean` | `configWeight_le_transferSlideAToBST`, `configWeight_le_transferSlideBToAST`, `reachableDestST_subset_of_two_blockers_A`, `two_blockers_A`, `reachableDestST_subset_of_two_blockers_B`, `two_blockers_B`, `configWeight_passST_ge_and_eq_iff`, `passExecutionSeq`, `fixed_pass_execution`, `claim_exp_A`, `forced_exposure_of_reconfig_seq`, `forced_exposure_of_canonical_seq` |

## Formalization Notes

None.
