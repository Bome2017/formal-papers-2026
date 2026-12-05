# Proximity Theorem and FPT Algorithm for Minimum Group-Labeled Matroid Bases

Lean 4 formalization of Siyue Liu, Taihei Oki, and Chao Xu, *Proximity Theorem and FPT Algorithm
for Minimum Group-labeled Matroid Bases* (`arXiv:2610.32798v1`).

## Formalization Notes

The notes below record two mathematical statement discrepancies encountered while formalizing Siyue Liu,
Taihei Oki, and Chao Xu, *Proximity Theorem and FPT Algorithm for Minimum Group-labeled Matroid
Bases* (`arXiv:2610.32798v1`, https://arxiv.org/abs/2610.32798, `main.tex`).
Both items leave all main theorems of the paper intact once repaired.

### 1. Lemma 18 (`\label{lem:fpt-schrijver}`, `main.tex:1037–1041`)

- **Compiled statement (`arXiv:2610.32798v1`, `main.tex:1037–1041`)**:
  Let $A$ be a base of a matroid $M = (E, \mathcal{I})$, and let $Z_1, Z_2 \subseteq E$ be disjoint
  subsets. Suppose that $A - x + y$ is not a base for all $x \in Z_1 \cap A$ and
  $y \in Z_2 \setminus A$. Then $Z_1 \cup Z_2$ is exchangeable for $A$ if and only if both $Z_1$
  and $Z_2$ are exchangeable for $A$.
- **Note**:
  As noted at `main.tex:1030`, an exchangeable set $Z$ for a base $A$ satisfies
  $|Z \cap A| = |Z \setminus A|$, and in the forward direction of the proof (`main.tex:1047–1052`),
  after setting $X_i = A \cap Z_i$ and $Y_i = B \cap Z_i = Z_i \setminus A$ (for
  $B = A \mathbin{\triangle} (Z_1 \cup Z_2)$) and showing $Y_0 \subseteq Y_1$ for a
  multiple-exchange subset $Y_0$ with $|Y_0| = |X_1|$, line 1050 invokes $|X_1| = |Y_1|$
  (`"As |Y_0| = |X_1| = |Y_1|, it follows that Y_0 = Y_1"`). This cardinality balance
  $|Z_1 \cap A| = |Z_1 \setminus A|$ is part of Schrijver's original bimatroid / linking-system
  formulation (A. Schrijver, "Matroids and linking systems," *Journal of Combinatorial Theory,
  Series B* 26 (1979), 349–369, Section 4, Lemma), but is omitted from the compiled statement of
  Lemma 18 at `main.tex:1037–1041`.
- **Counterexample in Lean**:
  On the loopless, coloopless rank-$3$ partition matroid $M$ on $\mathrm{Fin}\,6$ with unit-capacity
  blocks $\{0, 1\}$, $\{2, 3\}$, $\{4, 5\}$, distinct base costs $c(x) = 2^x$, base
  $A = \{0, 2, 4\}$, and disjoint subsets $Z_1 = \{0, 1, 3\}$ and $Z_2 = \{2, 4, 5\}$, all four
  sets $Z_1 \cap A = \{0\}$, $Z_1 \setminus A = \{1, 3\}$, $Z_2 \cap A = \{2, 4\}$, and
  $Z_2 \setminus A = \{5\}$ are nonempty, the unique cross-exchange candidate
  $A - 0 + 5 = \{2, 4, 5\}$ misses block $\{0, 1\}$ and is not a base, and
  $A \mathbin{\triangle} (Z_1 \cup Z_2) = \{1, 3, 5\}$ is a base of $M$, whereas neither
  $A \mathbin{\triangle} Z_1 = \{1, 2, 3, 4\}$ nor $A \mathbin{\triangle} Z_2 = \{0, 5\}$ is a base
  of $M$. This non-vacuous counterexample is formalized in
  `Papers.arxiv_2610_32798.exists_counterexample_unbalanced_schrijver_exchange` and
  `Papers.arxiv_2610_32798.not_schrijver_exchange_unbalanced`
  (`Papers/arxiv_2610_32798/ExchangeDigraph.lean`).
- **Formalization**:
  Assuming $(Z_1 \setminus A).\mathrm{ncard} \le (Z_1 \cap A).\mathrm{ncard}$ suffices for the full
  equivalence (`Papers.arxiv_2610_32798.isExchangeable_union_iff_of_ncard_le`), which specializes
  immediately to the balanced hypothesis $(Z_1 \cap A).\mathrm{ncard} = (Z_1 \setminus A).\mathrm{ncard}$
  (`Papers.arxiv_2610_32798.isExchangeable_union_iff`). Every downstream application of Lemma 18
  in Lemma 19 (`\label{lem:fpt-scc-factorization}`, `isExchangeable_iff_forall_isAuxSCC`) applies it
  to vertex-pair supports of a bijection $\pi : Z \cap A \to Z \setminus A$, where
  $|Z_1 \cap A| = |Z_1 \setminus A|$ holds automatically, so Lemma 19 and all subsequent results are
  unaffected.

### 2. Proof of Theorem 17 (`\label{thm:weighted-fpt}`, `main.tex:1502`)

- **Compiled inequality (`arXiv:2610.32798v1`, `main.tex:1502`)**:
  In the running-time derivation of Theorem 17, for $|\Lambda_a| \le 2|F|^2\,2^{4|F|}$, line 1502
  displays
  $$\binom{|\Lambda_a| + |F|}{|F|}^2 \le (|\Lambda_a| + |F| + 1)^{|F|} \le (2|F| + 2)^{4|F|}\,2^{8|F|^2}.$$
- **Note**:
  Because the binomial coefficient on the left-hand side is squared, the exponent of the middle
  expression in `main.tex:1502` should be $2|F|$ rather than $|F|$.
- **Counterexample in Lean**:
  For $|F| = 1$ and $|\Lambda_a| = 2$, $\binom{2 + 1}{1}^2 = 9 > 4 = (2 + 1 + 1)^1$, while
  $2 \le 2 \cdot 1^2 \cdot 2^{4 \cdot 1} = 32$ satisfies the upper bound on $|\Lambda_a|$. This is
  formalized in `Papers.arxiv_2610_32798.not_choose_sq_le_add_one_pow`
  (`Papers/arxiv_2610_32798/Derivation.lean`).
- **Formalization**:
  Replacing the middle term by $(|\Lambda_a| + |F|)^{2|F|}$ (or $(|\Lambda_a| + |F| + 1)^{2|F|}$)
  restores both inequalities:
  $$\binom{|\Lambda_a| + |F|}{|F|}^2 \le (|\Lambda_a| + |F|)^{2|F|} \le (2|F| + 2)^{4|F|}\,2^{8|F|^2},$$
  formalized in `Papers.arxiv_2610_32798.choose_sq_le_fpt_bound`
  (`Papers/arxiv_2610_32798/Derivation.lean`). The outer bound $(2|F| + 2)^{4|F|}\,2^{8|F|^2}$ and
  the stated running time of Theorem 17 remain unchanged.

## Source & Attribution

- **Title**: *Proximity Theorem and FPT Algorithm for Minimum Group-labeled Matroid Bases*
- **Author(s)**: Siyue Liu, Taihei Oki, Chao Xu
- **Copyright**: Copyright © 2026 Siyue Liu, Taihei Oki, Chao Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.32798 (`arXiv:2610.32798v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, propositions, corollaries, theorems, and algorithmic procedures of
`arXiv:2610.32798v1` are formalized and proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms or external megatheorems:

- **Carriers**: Matroids are represented on Mathlib's `Matroid α` (`[M.Finite]`), group labelings
  `ℓ : α → G` take values in an arbitrary universe-polymorphic additive commutative group
  `[AddCommGroup G]` (without finiteness or decidable-equality restrictions unless mathematically
  required), and element costs are real functions `c : α → ℝ`.
- **Open conjecture status**: Conjecture 3 (`\label{conj:schrijver_seymour}`, the Schrijver–Seymour
  conjecture for general finite abelian groups) is stated as the `Prop` predicates
  `Matroid.SchrijverSeymourConjectureOn` and `Matroid.SchrijverSeymourConjecture` in
  `PaperLib/Combinatorics/Matroid/GroupLabeling.lean` and proved unconditionally for prime-order
  cyclic groups `ZMod p` (`Matroid.schrijver_seymour_zmod_prime`, `schrijver_seymour`), matching
  Theorem 2. None of the paper's main theorems assume
  Conjecture 3.
- **Algorithmic & complexity statements**: The signature-enumeration subroutine (Lemma 15),
  unweighted FPT procedure (Theorem 16), and recursive weighted FPT procedure `Solve(F)` with real
  cost perturbation (Algorithm 1, Theorem 17) are formalized as total mathematical functions
  (`signatureEnumSolve`, `unweightedFPT`, `weightedSolveCore`, `weightedFPT`) proved sound and
  complete (`Option` returning `some B` for an optimal `F`-avoiding base `B`, or `none` if and only
  if no `F`-avoiding base exists), paired with explicit non-asymptotic combinatorial bounds for
  every search ball, candidate-signature set, `q`-step group-label derivation set, kernel size, and
  recursion-tree invocation count underlying the paper's `O(·)` oracle-model running-time analyses.

## Module Map

### Shared Matroid Group-Labeling Library

- `PaperLib/Combinatorics/Matroid/GroupLabeling.lean`:
  Base label sets `Matroid.baseLabelSet`, color preimages and fibers (`Matroid.colorPreimage`,
  `Matroid.colorFiber`), rank submodularity across color classes, unconditional proof of the
  Schrijver–Seymour theorem over `ZMod p` for prime `p` (`Matroid.schrijver_seymour_zmod_prime`),
  additive set stabilizers `Matroid.setAddStabilizer`, the open conjecture predicates
  `Matroid.SchrijverSeymourConjectureOn` and `Matroid.SchrijverSeymourConjecture`, isomorphism
  invariance, and sharpness witnesses over `ZMod 3` and `ZMod 4`.

### Paper Modules (`namespace Papers.arxiv_2610_32798`)

- `Papers/arxiv_2610_32798.lean`: Umbrella module re-exporting all eight paper modules below.
- `Papers/arxiv_2610_32798/Preliminaries.lean`: Section 2 definitions (`setSum`, `labelImage`,
  `colorClass`, `baseDist`, `IsBlockMatroid`, `IsAvoidingBase`, `IsLabelBase`, `IsMinCostBase`,
  `IsMinCostAvoidingBase`, `IsMinCostLabelBase`, `IsUniqueLabelBase`, `IsUniqueMinCostLabelBase`,
  `baseLabels`, `boundedCostBaseLabels`), Brualdi's perfect matching exchange (Lemma 5), Greene's
  multiple basis exchange (Lemma 6), base-circuit exchange and Krogdahl's exchangeability-graph
  component theorem (Lemma 7), and the Kemperman–Scherk sumset theorem (Theorem 8).
- `Papers/arxiv_2610_32798/Proximity.lean`: Section 1 Schrijver–Seymour bridges (Theorem 2,
  Conjecture 3), Section 3.1 contraction chains and unique additive representation (Lemma 9),
  weighted and unweighted base-label counting theorems (Theorem 4, Corollary 10), Section 3.2
  block-matroid circuit, independence, closure, and counting theorems (Lemmas 11–13, Theorem 14),
  Section 3.3 weighted and unweighted proximity theorems and target-label corollaries (Theorem 1),
  and the rank-`r` partition-matroid sharpness witness (`sharpnessMatroid`,
  `proximity_sharpness_witness`).
- `Papers/arxiv_2610_32798/SignatureEnum.lean`: Distance-`d` local-search ball bound
  (`ncard_localSearchBall_le`), Section 4.1 group-label signatures, partition-matroid common-base
  equivalence, exact stars-and-bars candidate count `Nat.choose (Λ.ncard + d) d ^ 2`, and
  `signatureEnumSolve` (Lemma 15), plus Section 4.2 componentwise label shifting into
  `diffLabels F` and `unweightedFPT` correctness (Theorem 16).
- `Papers/arxiv_2610_32798/ExchangeDigraph.lean`: Section 4.3.1 exchangeable sets
  (`IsExchangeable`), counterexample and sharp cardinality-balanced repair for Schrijver's
  exchange lemma (Lemma 18), and the auxiliary digraph `D^π(A)` strongly connected component
  factorization lemma (Lemma 19).
- `Papers/arxiv_2610_32798/LightComponents.lean`: Section 4.3.3 light exchangeable pairs in SCCs of
  `D^π(A)` (Lemma 20), the light exchangeability graph `G^∘` and exchangeability of unions of its
  connected components (Lemma 21), and Section 4.3.2 tie-breaking cost perturbation
  (`perturbedCost`, `hasDistinctBaseCosts_perturbedCost`, `IsMinCostAvoidingBase.of_perturbedCost`).
- `Papers/arxiv_2610_32798/SeparatedComponent.lean`: Light incidence (`IsLightIncident`), optimal
  subproblem kernel `optSubproblemKernel` with proximity cardinality bounds
  (`ncard_optSubproblemKernel_le`, `ncard_labelImage_optSubproblemKernel_insert_le`), and the
  separated component lemma (Lemma 22, `fpt_separated_optKernel`).
- `Papers/arxiv_2610_32798/Derivation.lean`: `q`-step group-label derivations (`derivationSteps`),
  light-graph walk and component label reachability, signed-multiset cardinality bounds
  (`ncard_derivationSteps_le`, `ncard_derivationSteps_two_mul_le`), candidate-signature FPT bound
  (`choose_sq_le_fpt_bound`), and recursion-tree invocation bound (`recursionInvocations_le`).
- `Papers/arxiv_2610_32798/WeightedFPT.lean`: Recursive solver `weightedSolveCore` (Algorithm 1),
  profile-enumeration completeness (Lemma 23, `fpt_complete_optKernel`, `fpt_complete`),
  strong-induction correctness (`weightedSolveCore_correct`), tie-broken solver `weightedFPT` for
  arbitrary real costs `c : α → ℝ` (Theorem 17, `weightedFPT_correct`), and concrete execution
  witnesses on `sharpnessMatroid`.

## Theorem Correspondence

| Paper item (`arXiv:2610.32798v1`) | Primary Lean declarations |
|:--- |:--- |
| Theorem 1 & sharpness | `proximity`, `proximity_finset`, `unweighted_proximity`, `proximity_target_label`, `unweighted_proximity_target_label`, `proximity_sharpness_witness` |
| Theorem 2 | `Matroid.schrijver_seymour_zmod_prime`, `schrijver_seymour` |
| Conjecture 3 | `Matroid.SchrijverSeymourConjectureOn`, `Matroid.SchrijverSeymourConjecture`, `schrijverSeymourConjectureOn_iff_baseLabels` |
| Theorem 4 | `weighted_counting` |
| Lemma 5 | `exists_perfect_matching_exchange` |
| Lemma 6 | `exists_multiple_exchange` |
| Lemma 7 | `exists_isBase_exchange_of_isCircuit`, `exchangeGraph_reachable_iff_circuitRel` |
| Theorem 8 | `kemperman_scherk`, `kemperman_scherk_of_unique_add` |
| Lemma 9 | `unique_add_rep_contractChain`, `ncard_labelChain_step_ge`, `rk_filteredChain_sub_le` |
| Corollary 10 | `unweighted_counting` |
| Lemma 11 | `circuit_argmax_inter_nonempty` |
| Lemma 12 | `indep_colorClass_of_block` |
| Lemma 13 | `mem_closure_colorClassChain_iff` |
| Theorem 14 | `rk_colorClassChain_sub_eq`, `weighted_counting_block` |
| Lemma 15 | `mem_signatureSearchRange_iff_exists_commonBase`, `ncard_validCloseSignatures_on_le`, `signatureEnumSolve`, `signatureEnumSolve_some`, `signatureEnumSolve_none_iff` |
| Theorem 16 | `ncard_diffLabels_le`, `exists_avoidingBase_of_diffLabels_notMem`, `isAvoidingBase_shiftedLabel_iff`, `unweightedFPT`, `unweightedFPT_correct`, `unweightedFPT_exists_some` |
| Theorem 17 | `weightedSolveCore_correct`, `weightedFPT`, `weightedFPT_correct`, `weightedFPT_exists_some`, `ncard_derivationSteps_recursiveKernel_le`, `choose_sq_le_fpt_bound`, `recursionInvocations_le` |
| Lemma 18 | `exists_counterexample_unbalanced_schrijver_exchange`, `isExchangeable_union_iff_of_ncard_le`, `isExchangeable_union_iff` |
| Lemma 19 | `isExchangeable_iff_forall_isAuxSCC` |
| Algorithm 1 | `weightedSolveAux`, `weightedSolveCore`, `recursiveKernel`, `collectedBases` |
| Lemma 20 | `isLightExchangeablePair_of_auxArc_in_scc` |
| Lemma 21 | `isExchangeable_of_isLightComponent_closed`, `isExchangeable_biUnion_lightComponents` |
| Lemma 22 | `fpt_separated_optKernel`, `fpt_separated` |
| Lemma 23 | `fpt_complete_optKernel`, `fpt_complete`, `mem_collectedBases_of_isMinCostAvoidingBase` |
