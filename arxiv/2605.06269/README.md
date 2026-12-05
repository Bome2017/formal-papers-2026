# Edit Distance of Finite-Valued Transducers (`arXiv:2605.06269`)

Complete Lean 4 (`v4.36.0`) formalization of *Edit Distance of Finite-Valued Transducers* by Prince Mathew and Saina Sunny (`arXiv:2605.06269`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero `admit`s, zero `native_decide`s, and zero megatheorem axioms.

Every compiled definition, table, example, remark, equation, figure counterexample, claim, proposition, lemma, and theorem in `main.tex` is formalized inside `namespace Papers.arxiv_2605_06269` and exported via `Papers/arxiv_2605_06269.lean`. All decision procedures and distance computations (`decideFunctionalDistFinite`, `decideRelDistFinite`, `decideRelDistLe`, `computeRelDist`, `computeMultiSeqDist`, `computeFiniteValuedDist`, `computeFunctionalUnionDist`) are defined as computable Lean functions returning `Bool` or `Option ℕ` (`none` representing `∞`), together with exact correctness proofs against the semantic Hausdorff and relative edit distances.

## Source & Attribution

- **Title**: *Edit Distance of Finite-Valued Transducers*
- **Author(s)**: Prince Mathew, Saina Sunny
- **Copyright**: © Prince Mathew and Saina Sunny
- **Source**: https://arxiv.org/abs/2605.06269 (`arXiv:2605.06269`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Quantifier scope in Proposition 1 (`prop:conj`, `main.tex:283-285`, `arXiv:2605.06269`)**: The literal prose of Proposition 1 (`prop:conj`) fixes a constant $C$ outside the implication: *"Let $x,y,x',y',u,v$ be words and $C \in \mathbb{N}$. For any metric $d \in \{d_l, d_{lcs}, d_{dl}\}$, $d(xu^ky,x'v^{k}y') \leq C$ for all $k$ in some infinite subset $\mathbb{I} \subseteq \mathbb{N}$, iff $u$ and $v$ are conjugate."* When $C$ is universally quantified (independent of $x, y, x', y'$), the forward direction fails even for $u = v = \varepsilon$ whenever $d(x y, x' y') > C$. This literal wording is disproved under standard Lean axioms by `Papers.arxiv_2605_06269.prop_conj_literal_false`. Quantifying $C$ existentially (`∃ C : ℕ, ∃ I : Set ℕ, I.Infinite ∧ ∀ k ∈ I, wordDist d (x ++ wordPow u k ++ y) (x' ++ wordPow v k ++ y') ≤ C`), which matches the proof in `main.tex:291-293` (where for $u = pq$ and $v = qp$, $d(x(pq)^k y, x'(qp)^k y') \le d(xpy, x'py')$ for $k \ge 1$) and every downstream invocation, holds unconditionally for all three edit metrics $d \in \{d_{\mathrm{lcs}}, d_l, d_{dl}\}$ and is proved as `Papers.arxiv_2605_06269.prop_conj`.

## Architecture & Upstream Reuse

The formalization is organized into 14 focused modules inside `Papers/arxiv_2605_06269/` (exported via `Papers/arxiv_2605_06269.lean`) and reuses canonical upstream libraries from `Mathlib`, `Cslib`, and `CslibFrontier`:

- **Upstream `Cslib` & `CslibFrontier` reuse**:
  - `CslibFrontier.Algorithms.Lean.EditDistance.Basic` (`EditOp`, `EditScript`, `levenshtein`, `indelDist`) and `CslibFrontier.Algorithms.Lean.EditDistance.LCS` (`lcsLength`) are bridged to our unified three-metric edit framework (`EditMetric.{lcs, lev, dl}`, `OneStepEdit`, `EditSteps`, `dlDist`, `wordDist`).
  - `Cslib.Computability.Automata.NA.Basic` (`Automata.NA.FinAcc`) and `Cslib.Computability.Automata.DA.Basic` (`Automata.DA.FinAcc`) are bridged to `RealTimeNFA` (`toCslibNA`) and `TotalDFA` (`toCslibDA`).
  - `Cslib.Computability.Automata.Transducers.Transducer` (`Automata.Transducer`) is bridged to `RealTimeTransducer`.
  - `CslibFrontier.Algorithms.Lean.DFS.SCC` (`tarjanSCC`, `sccs_partition_vertices`) is reused in the SCC condensation and lag-potential machinery (`SCCPotential.lean`).
  - `Mathlib` supplies `List.IsRotated` (for word conjugacy), `ENat` complete lattice structure (`⨆`, `⨅`), `Fintype`/`Finset` combinatorics, and `Partrec`/`Computable` (`Mathlib.Computability.RE`) for Proposition 3 (`prop:disttoclose`).

- **Notable formalization & proof-engineering details**:
  - **Synchronous product (`FiniteValued.lean`)**: In Lemma 1 (`finitetomulti`), each constructed sequential transducer $\mathcal{T}'_i$ (resp. $\mathcal{S}'_j$) restricts its accepting states to states accepted by both the global product automaton $\mathcal{A}$ and component $i$ (resp. $j$), and handles the empty word $\varepsilon$ directly via a choice-free singleton-`Finset` evaluator (`finsetUniqueEval`) and empty-initial-set completion (`RealTimeTransducer.completeNonemptyInit`). This avoids any `[LinearOrder]` requirement on `computeFiniteValuedDist`.
  - **Exact $k$-closeness decision (`BoundedLagNFA.lean`, `RelativeDist.lean`)**: In Lemma 4 (`lem:kclosemult`), rather than forming a single bounded-lag NFA across non-conjugate components, `decideMultiOutLeCore` recurses strongly on the number of remaining target components along each SCC condensation path: every component whose loops are all conjugate to the reference transducer has an exact regular $k$-closeness language recognized by `boundedLagNFA`, and restricting the input domain to the uncovered complement DFA (`uncoveredDFA`) strictly decreases the number of remaining targets.
  - **Pure computability (`RelativeDist.lean`, `FiniteValued.lean`)**: Exponential + binary search (`expBinarySearchDec`) takes only computable decision oracles and a finiteness witness, so `computeRelDist`, `computeMultiSeqDist`, `computeFiniteValuedDist`, and `computeFunctionalUnionDist` are all computable `def`s rather than `noncomputable def`s.

### Module Map

| Module | Contents |
| :--- | :--- |
| `EditOps.lean` | Table 1 `EditMetric` (`lcs`, `lev`, `dl`), `OneStepEdit`, `EditSteps`, `UnifiedOp`, `UnifiedScript`, bridge to `CslibFrontier` `EditScript` |
| `EditMetrics.lean` | Unified Wagner–Fischer / Lowrance–Wagner DP, computable `dlDist` & `wordDist`, metric axioms, bi-Lipschitz equivalence, LCS append identities |
| `RelationDist.lean` | `WordRel`, `IsKValued`, `IsFiniteValued`, `IsFunctional`, `directedDist`, `hausdorffDist`, `relDistance`, `relDist`, Lemma 2 (`prop:multusingreldis`), Example 1 (`app:exdistance`), Remark (`main.tex:458`), Proposition 3 (`prop:disttoclose`) |
| `WordsConjugacy.lean` | `wordPow`, `WordConjugate`, `HasPeriod`, Fine–Wilf theorem (`fine_wilf`), Proposition 1 (`prop:conj`: `prop_conj_literal_false` & `prop_conj`) |
| `ConjugacyMonoid.lean` | `IsPrimitive`, primitive roots (`exists_primitive_root`, `primitive_root_unique`), Conjugacy Monoid Theorem (`conjugacy_monoid_two_roots`, `conjugacy_monoid_single_root`) |
| `Automata.lean` | `GraphWalk`, `reachableSet`, Definition 1 (`def:fsa`: `EpsilonNFA`, `RealTimeNFA`, `TotalDFA`, `SeqAutomaton`), `Cslib` bridges, determinization, complement, product, emptiness, equivalence, trimming |
| `Transducers.lean` | Definition 2 (`RealTimeTransducer`, `SeqTransducer`, `MultiSeqTransducer`, `UnambigUnion`, `FunctionalUnion`), `Cslib` bridge, completion, Eilenberg's theorem (`functionalToUnambig`) |
| `SCCPotential.lean` | Reduced lag pairs (`reducePair`), `PairedGraph`, `SCCDelayPotential`, decidable SCC conjugacy (`decideAllSCCsConjugate`), walk-distance bound |
| `FunctionalDist.lean` | Trim product graph, Proposition 2 (`prop:levboundconj`: `prop_levboundconj`, `decideFunctionalDistFinite`), paired sequential specialization (`pairedSeq_dist_finite_iff`) |
| `BoundedLagNFA.lean` | Uniform prefix-lag bound (`prefix_lag_bound_of_allLoopsConjugate`), computable `boundedLagNFA`, exact language characterization (`boundedLagNFA_lang`) |
| `PartitionProd.lean` | `MultiOutSeq`, `SeqAutomaton.trim`, partition classes $C_P$, Equation (1) (`relDist_eq_sup_partition`), partition product $\mathcal{T}_P$ (`partitionProd`), domain subset decision (`seqSubsetMultiDecide`) |
| `RelativeDistFinite.lean` | `MultiOutLoop`, Claim 1 (`claim:connected`), Figure 1 counterexample (`figure1_disconnected_loops_counterexample`), SCC condensation paths (`condPaths`, `pathAuto`), Claim 2 (`claim:distclaim`), Lemma 3 (`lem:compreldis`: `decideRelDistFinite`) |
| `RelativeDist.lean` | `MultiOutSeq.restrictByDFA`, `uncoveredDFA`, recursive $k$-closeness decision (`decideMultiOutLeCore`), Lemma 4 (`lem:kclosemult`: `decideRelDistLe`), computable `expBinarySearchDec`, Theorem 2 (`th:relativeDist`: `computeRelDist`) |
| `FiniteValued.lean` | Multi-sequential distance (`computeMultiSeqDist`), Lemma 1 (`finitetomulti`: `finitetomultiPair`, `finitetomulti_dom_eq`, `finitetomulti_dist_eq`), Theorem 1 (`th:finitevalued`: `computeFiniteValuedDist`, `computeFunctionalUnionDist`), non-degenerate 2-valued witness |

## Theorem & Definition Inventory

All declarations below live in `namespace Papers.arxiv_2605_06269`.

| Source item (`main.tex` line) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| Definition 1 (`def:fsa`, `main.tex:139-150`) | `EpsilonNFA`, `RealTimeNFA`, `TotalDFA`, `SeqAutomaton`, `RealTimeNFA.IsUnambiguous`, `RealTimeNFA.IsComplete`, `RealTimeNFA.IsTrim` | Formalized |
| Definition 2 (`main.tex:153-166`) | `RealTimeTransducer`, `SeqTransducer`, `MultiSeqTransducer`, `UnambigUnion`, `FunctionalUnion` | Formalized |
| Eilenberg's theorem (`main.tex:173`) | `RealTimeTransducer.functionalToUnambig`, `RealTimeTransducer.functionalToUnambig_isUnambiguous`, `RealTimeTransducer.functionalToUnambig_rel`, `FunctionalUnion.toUnambigUnion_rel` | Proved |
| Table 1 (`table:editdistance`, `main.tex:198-211`) | `EditMetric`, `OneStepEdit`, `EditSteps`, `wordDist`, `isLeast_wordDist`, `wordDist_self`, `wordDist_eq_zero_iff`, `wordDist_comm`, `wordDist_triangle`, `wordDist_equiv_lcs` | Proved |
| Definition 3 (`def:distrel`, `main.tex:223-237`) | `WordRel`, `relDom`, `relImage`, `IsKValued`, `IsFiniteValued`, `IsFunctional`, `directedDist`, `hausdorffDist`, `relDistance`, `relDistance_eq_zero_iff`, `relDistance_comm`, `relDistance_triangle` | Proved |
| Example 1 (`app:exdistance`, items 1 & 2, `main.tex:239-268`) | `example_exdistance_one`, `example_exdistance_two` | Proved |
| Definition 4 (Conjugacy, `main.tex:278-280`) | `WordConjugate`, `wordConjugate_iff_exists_append`, `wordConjugate_iff_exists_comm` | Proved |
| Fine–Wilf theorem (`main.tex:289`, footnote 1) | `HasPeriod`, `fine_wilf` | Proved |
| Proposition 1 (`prop:conj`, `main.tex:283-285`) | `prop_conj_literal_false` (counterexample to universal-$C$ wording), `prop_conj` (existential-$C$ repair) | Clarified & proved (see Formalization Notes) |
| Proposition 2 (`prop:levboundconj`, `main.tex:296-298`) | `ProdTrimLoopsConjugate`, `prop_levboundconj`, `decideFunctionalDistFinite`, `decideFunctionalDistFinite_eq_true_iff` | Proved |
| Lemma 1 (`finitetomulti`, `main.tex:312-314`) | `syncProductAuto`, `finitetomultiPair`, `finitetomulti_dom_eq`, `finitetomulti_dist_eq` | Proved |
| Definition 5 (`def:relative`, `main.tex:435-439`) | `relDist`, `relDist_le_nat_iff`, `relDist_lt_top_iff` | Formalized |
| Lemma 2 (`prop:multusingreldis`, `main.tex:442-447`) | `relDistance_union_eq_relDist` | Proved |
| Remark (`main.tex:458`) | `remark_relDist_needed` | Proved |
| Theorem 1 (`th:finitevalued`, `main.tex:463-466`, `main.tex:752`) | `computeMultiSeqDist`, `optionToENat_computeMultiSeqDist`, `computeFiniteValuedDist`, `optionToENat_computeFiniteValuedDist`, `computeFunctionalUnionDist`, `optionToENat_computeFunctionalUnionDist`, `witness_finiteValued_twoValued_dist_one` | Proved |
| Proposition 3 (`prop:disttoclose`, `main.tex:472-476`) | `binarySearchAux`, `expBinarySearch`, `optionToENat_expBinarySearch`, `computable_relDist_iff` | Proved |
| Theorem 2 (`th:relativeDist`, `main.tex:483-485`, `main.tex:743-746`) | `expBinarySearchDec`, `optionToENat_expBinarySearchDec`, `computeRelDist`, `optionToENat_computeRelDist` | Proved |
| Equation (1) (`eq: rel`, `main.tex:493`) | `partitionClass`, `relDist_eq_sup_partition` | Proved |
| Product $\mathcal{T}_P$ (`main.tex:499-522`) | `MultiOutSeq`, `partitionProd`, `partitionProd_lang`, `partitionProd_relDistVal_le_iff` | Proved |
| Figure 1 (`fig`, `main.tex:524-591`, `main.tex:646`) | `figure1Prod`, `figure1_disconnected_loops_counterexample` | Proved |
| Claim 1 (`claim:connected`, `main.tex:596-598`) | `MultiOutLoop`, `LoopsOnSingleRun`, `claim_connected_finite_chain`, `claim_connected` | Proved |
| Claim 2 (`claim:distclaim`, `main.tex:656-658`) | `condPaths`, `pathAuto`, `pathAuto_isTrim`, `lang_eq_biUnion_pathAuto`, `MultiOutSeq.pathRestrict`, `claim_distclaim` | Proved |
| Lemma 3 (`lem:compreldis`, `main.tex:672-674`) | `decideMultiOutFinite`, `decideMultiOutFinite_eq_true_iff`, `decideRelDistFinite`, `decideRelDistFinite_eq_true_iff` | Proved |
| Lemma 4 (`lem:kclosemult`, `main.tex:679-681`) | `boundedLagNFA`, `boundedLagNFA_lang`, `decideMultiOutLe`, `decideMultiOutLe_eq_true_iff`, `decideRelDistLe`, `decideRelDistLe_eq_true_iff` | Proved |
