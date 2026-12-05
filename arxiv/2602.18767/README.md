# Nazrin: An Atomic Neural Proof Automation Tactic in Lean 4 (`arXiv:2602.18767`)

Lean 4 (`v4.36.0`) formalization of the syntactic, operational, graph-theoretic, probabilistic,
and algorithmic foundations of Leni Aniva, Iori Oikawa, David Dill, and Clark Barrett,
*Nazrin: An Atomic Neural Proof Automation Tactic in Lean 4* (`arXiv:2602.18767`). All
definitions and theorems live in `namespace Papers.arxiv_2602_18767`, exported via
`Papers/arxiv-2602.18767.lean`, and are proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry` and zero custom axioms.

> **Scope note:** The staged source manuscript (`main.tex`) is an
> automated theorem proving and machine-learning systems paper presented in informal prose,
> tables, figures, and pseudocode without formal theorem/proof environments. This package
> constructs faithful Lean 4 models of the structures, rules, and algorithms in Sections 3–5
> (expression AST, goal states, coupling/cross-section, atomic tactics, transposing atomization,
> `ExprGraph`, Neural Probabilistic Automaton, and `generate_embeddings`) and proves their
> stated mathematical invariants, commutation laws, structural graph properties, probability
> factorizations, and topological-ordering guarantees. Section 6's empirical benchmarks on
> Lean's standard library and Mathlib are out of scope.

## Source & Attribution

- **Title**: *Nazrin: An Atomic Neural Proof Automation Tactic in Lean 4*
- **Author(s)**: Leni Aniva, Iori Oikawa, David Dill, Clark Barrett
- **Copyright**: \Copyright{Leni Aniva and Iori Oikawa and David Dill and Clark Barrett}
- **Source**: https://arxiv.org/abs/2602.18767v1 (`arXiv:2602.18767v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview & Source Correspondence

| Module | Source sections (`main.tex`) | Key definitions & theorems |
| :--- | :--- | :--- |
| `Papers/arxiv-2602.18767/Expr.lean` | Table 1 (L461–488), §4.1–4.2 (L695–725, L923–926), §5.1 (L1051–1055) | 12-constructor `NExpr`; capture-avoiding `openRec`/`closeRec`; Table 1 unfolding (`NExpr.unfold_isUnfolded`, `NExpr.unfold_topLevel_atomic`); `Cslib.HasAlphaEquiv` instance (`NExpr.alphaEquiv_equivalence`); subexpression loci (`NExpr.mem_loci_iff`, `NExpr.replaceAt_comm_of_disjoint`, `NExpr.generalizeAt_subst_inverse`). |
| `Papers/arxiv-2602.18767/GoalState.lean` | §3.1 (L278–355), §4.2 (L817–832), §5.1 (L1010–1025), §5.2 (L1216–1220) | `Hyp`, `Goal`, `GoalState`, `GoalState.WellFormed`; `ImmediatePred` (`≺`), `Successor` (`≺⁺`), `coupledGraph` (`SimpleGraph ℕ`), `crossSection` (`crossSection_pos_of_mem`, `crossSection_le_card`, `crossSection_eq_one_of_uncoupled`, paper examples `example_coupled_crossSection_eq_two` and `example_uncoupled_crossSection_eq_one`); rainbow guidance (`rainbowScore_strictMono`, `exists_maximal_successor`, `rainbowBetter_trichotomy`); `SearchViewEquiv` and `example_searchViewEquiv_delayed`. |
| `Papers/arxiv-2602.18767/AtomicTactics.lean` | §4.1 (L499–739), Figs. 2–3 (L551–665), Table 2 (L936–955) | All built-in, synthetic, positional, and projection `AtomicTactic`s; 7-category `TacticGrade`; finite action space (`validAtomicTactics_finite`) contrasted with infinite non-atomic `simp`/`conv` (`nonAtomic_simp_infinite`, `nonAtomic_conv_infinite`); operational semantics `stepTactic` with all four Section 4.1 properties: Invariance (`stepTactic_invariance`), Completeness (`stepTactic_completeness`), Progress (`stepTactic_progress`), Determinism (`stepTactic_determinism`), plus `stepTactic_preserves_wellFormed`. |
| `Papers/arxiv-2602.18767/Atomization.lean` | §4.1–4.2 (L515–529, L745–968), Listing 1 (L834–875) | Multi-step `replayTrace` (`replayTrace_preserves_wellFormed`, `replayTrace_invariance`); `atomizeExpr` replay soundness & reconstruction (`atomizeUnfolded_complete_and_reconstruct`, `atomizeExpr_complete_and_reconstruct`, witness `witness_atomizeExpr_nonvacuity`); literal sharpness (`inhabit_cannot_synthesize_nondefault_lit`); goal-level transposition (`semigrade_rewritePosTarget_commute`, `prograde_retrograde_rewritePos_commute`, sharpness witness `prograde_retrograde_dependency_counterexample`); state-level transposition (`stateLevel_transposition_terminal_commute`). |
| `Papers/arxiv-2602.18767/ExprGraph.lean` | §5.1 (L996–1099), Figs. 5–6 (L1067–1093) | Heterogeneous graph `ExprGraph` with locus vertices and condensed symbol vertices; all four Section 5.1 properties: Symmetry (`exprGraph_symmetry_alpha`, `exprGraph_symmetry_searchView`), Self-Similarity (`exprGraph_selfSimilarity`), Locus Conservation (`exprGraph_locusConservation`), and Condensation (`exprGraph_condensation_const`, `exprGraph_condensation_sort`, `exprGraph_condensation_lit`); Figure 5 benchmark `fig5_symmetry_and_condensation`. |
| `Papers/arxiv-2602.18767/NPA.lean` | §5.2 (L1101–1190), Fig. 8 (L1129–1168), Listing 2 (L1182–1190) | Figure 8 `Mora` DAG acyclicity (`mora_acyclic`) and depth bound `≤ 4` (`mora_path_len_le_four`); `PMF`-based `NPAModel.tacticDist` (`npa_tacticDist_sum_one`, branch probability factorizations `npa_tacticDist_apply`, `npa_tacticDist_induction`, `npa_tacticDist_rewrite`, exact `card_npaAction`); Listing 2 `generate_embeddings` soundness (`generateEmbeddings_deps_ready`) reusing `CslibFrontier.Algorithms.Lean.DFS.TopologicalSort`; non-vacuity witnesses `witness_npa_nonvacuity` and `witness_generateEmbeddings_diamond`. |

## Upstream Libraries Reused

- **Cslib**: `Cslib.Foundations.Syntax.HasAlphaEquiv` (`HasAlphaEquiv` instance on `NExpr`),
  `Cslib.Probability.PMF` (`uniformOfFintype` for concrete NPA distribution witnesses).
- **CslibFrontier**: `CslibFrontier.Algorithms.Lean.DFS.TopologicalSort` (`topologicalSort`,
  `IsTopologicalOrder`, `isTopologicalOrder_topologicalSort_iff`, `Edge`, `Relation.Acyclic`)
  for Listing 2's topological embedding schedule.
- **Mathlib**: `Mathlib.Probability.ProbabilityMassFunction.{Basic,Monad}` (`PMF`, `PMF.bind`,
  `PMF.pure`), `Mathlib.Combinatorics.SimpleGraph.Basic` (`SimpleGraph`), `Mathlib.Logic.Relation`
  (`Relation.TransGen`, `Relation.ReflTransGen`), and `Mathlib.Data.{Finset,Fintype}.*`.

## Formalization Notes

1. **Manuscript title variation (`main.tex:62` vs. arXiv metadata):** The arXiv metadata recorded
   in `formalization.yaml` uses the title *"Nazrin: An Atomic Neural Proof Automation Tactic in
   Lean 4"*, whereas `\title{...}` in `main.tex` (line 62) reads
   *"Nazrin: Atomic Tactics for Graph Neural Networks for Theorem Proving in Lean 4"*. Both refer
   to the same manuscript `arXiv:2602.18767`.
2. **Parameterless `inhabit` and non-default literals (`main.tex:515–520`):** Section 4.1 notes
   that `inhabit` takes no arguments and generates a single default inhabitant per type, relying
   on external lemmas or unification to introduce arbitrary numeric/string literals. This boundary
   is formalized in `Papers.arxiv_2602_18767.inhabit_cannot_synthesize_nondefault_lit`, while
   `atomizeExpr_complete_and_reconstruct` proves exact termination, replay, and reconstruction
   for the algebraic proof-term fragment (constants, free variables, applications, projections,
   and arbitrary nested `.letE`/`.mdata` expressions eliminated by Table 1 unfolding).
3. **Hypothesis-independence condition for prograde–retrograde swapping (`main.tex:932–934`):**
   Section 4.2 remarks informally that a prograde tactic and a retrograde tactic can swap without
   affecting proof validity. We prove commutation for semi-prograde hypothesis rewrites paired
   with semi-retrograde target rewrites (`prograde_retrograde_rewritePos_commute`), and record
   with `prograde_retrograde_dependency_counterexample` that swapping fails if a retrograde or
   terminal step (such as `assumption`) reads a hypothesis whose type is altered by the prograde
   rewrite.
4. **Informal source components not formalized:** The unreleased Lean/Julia implementation
   subroutines omitted from Listing 1 (`unfold_automation_lemmas`, `unfold_generated_lemmas`,
   `try_semigrade`, `try_holograde`, `main.tex:795–797`), the neural network parameter training
   setup (`main.tex:1192–1208`), and the empirical evaluation plots in Section 6
   (`main.tex:1228–1306`) are outside the scope of formal Lean 4 theorems.
