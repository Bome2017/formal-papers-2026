# GLP: A Grassroots, Multiagent, Concurrent, Logic Programming Language for AI

Formalization in Lean 4 (`v4.36.0`) of Ehud Shapiro, *GLP: A Grassroots, Multiagent, Concurrent, Logic Programming Language for AI* (`arXiv:2607.21189`, ICLP 2026 / EPTCS 450, DOI `10.4204/EPTCS.450.11`).

All declarations live in `namespace Papers.arxiv_2607_21189` and are exported through the root module [`Papers/arxiv_2607_21189.lean`](Papers/arxiv_2607_21189/).

## Source & Attribution

- **Title**: *GLP: A Grassroots, Multiagent, Concurrent, Logic Programming Language for AI*
- **Author(s)**: Ehud Shapiro
- **Copyright**: Copyright © 2026 Ehud Shapiro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.21189 (`arXiv:2607.21189`); DOI: https://doi.org/10.4204/EPTCS.450.11
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

- **Mathlib**: `FirstOrder.Language` (`Term`, `Formula`, `Structure`, `Realize`), `Relation.ReflTransGen`, `Finset`, `Equiv`, `List.Perm`, `Function.update`, `Infinite`.
- **Cslib**: `Cslib.Foundations.Semantics.LTS.Basic`, `Cslib.Foundations.Semantics.LTS.Execution`, and `Cslib.Foundations.Semantics.LTS.OmegaExecution` (`TransitionSystem.toLTS`, `isSafe_finite_to_cslib_execution`, and `isSafe_infinite_to_cslib_omegaExecution` bridge the paper's transition systems and finite/infinite computations to `Cslib`'s canonical LTS API).

## Module Architecture

| Module | Contents |
|---|---|
| `SyntaxDefs.lean` | GLP variables (`GLPVar`), terms, atoms, goals, clauses, SO/SRSW invariants, programs, and first-order logical consequence (Defs. 2.1–2.3). |
| `Syntax.lean` | Writer/reader substitutions, pair completions, GLP renamings, writer MGU, GLP reduction, and one-sided matching (Defs. 2.6–2.9). |
| `Guards.lean` | Guarded clauses, guard tripartition and monotonicity, guarded SRSW, and anonymous variables (Def. 2.16, Remarks 2.17–2.18). |
| `TransitionSystem.lean` | Transition systems, computations, safety/liveness/correctness, Cslib LTS bridge, MTS, transaction closure, TBMTS, obliviousness, interactivity, and grassroots protocols (Defs. 2.5, 3.1–3.4). |
| `CGLPDefs.lean` | Goal identity, resolvents, cGLP transition system, and proper runs (Defs. 2.10–2.12). |
| `CGLP.lean` | Linear resource invariant `CGLPResourceInv` and cGLP SO preservation (Prop. 2.14). |
| `CGLPDeduction.lean` | First-order soundness of proper cGLP runs (Prop. 2.13). |
| `CGLPMonotonicity.lean` | Monotonicity of goal reduction under concurrent substitutions (Prop. 2.15). |
| `CGLPExamples.lean` | Fair Merge program and non-vacuity trace (Example 2.4) plus three formalization-note witness theorems. |
| `MaGLP.lean` | maGLP language, agent-owned variables, agent-agnostic programs, Reduce/Communicate/Cold-call/UserSend transactions, `NetOutResolve`, and `maGLPMTS` / `maGLPProtocol` (Def. 3.5). |
| `MaGLPOblivious.lean` | Reachability invariants (`LocalOwnersIn`, `LocalAgentIdsIn`) and full safe + live obliviousness (`maGLP_isOblivious`). |
| `AsyncCGLP.lean` | Asynchronous cGLP runs (preserving writer-substitution composition semantics for the lifted simulation), SO preservation, and deduction soundness. |
| `MaGLPLifted.lean` | Lifted language `LiftedLang`, `network/2n` routing clauses (`coldcallWriterClause`, `coldcallValClause`), `liftedProgram`, and `WriterLift`. |
| `MaGLPLiftedMGU.lean` | Writer MGU lifting and network-clause reduction lemmas for the lifted simulation. |
| `MaGLPLiftedAgent.lean` | Agent-step and cold-call replay infrastructure for the lifted cGLP simulation. |
| `MaGLPRun.lean` | Structured maGLP runs, properness, per-agent `Outcome`, and `liftedInitGoal` (Def. 3.7). |
| `MaGLPSim.lean` | Lockstep simulation invariant `SimState` and step preservation for Reduce and Communicate. |
| `MaGLPDeduction.lean` | Cold-call simulation step, `maglp_simulated_by_lifted_cglp`, maGLP SO preservation (Prop. 3.6), and maGLP deduction (Prop. 3.8). |
| `MaGLPCounterexampleRun.lean` | Concrete execution trace infrastructure for the eager-composition witness. |
| `MaGLPCounterexample.lean` | Public witness `maglp_eager_comp_blocks_literal_cglp_simulation`. |
| `SocialGraph.lean` | Verbatim Section 4 guarded social-graph clauses (`socialGraphGuardedClauses_srsw`) and executable 12-clause pure-SRSW agent-agnostic `socialGraphProgram`. |
| `SocialGraphRun.lean` | 7-step local maGLP execution trace `socialGraph_coldcall_ready` producing a resolved cross-group cold-call message. |
| `Grassroots.lean` | `LocalNetInReady` reachability invariant, `GLPApplication` / `UsesColdCalls` (Def. 5.2), `glp_application_is_grassroots` (Prop. 5.3), `maglp_is_grassroots` (Thm. 5.1), `social_graph_is_grassroots` (Cor. 5.4), and non-agent-agnostic live-obliviousness witness. |

## Statement Mapping (1:1 against `main.tex`)

All compiled definitions, propositions, theorems, corollaries, examples, and remarks in `main.tex` (`\appendixfalse`, `arXiv:2607.21189`) are formalized as follows:

### Definitions, Examples, and Remarks

| Paper Item | Source (`main.tex`) | Lean Declaration (`Papers.arxiv_2607_21189.*`) | Module |
|---|---|---|---|
| Def. 2.1 (`def:glp-variables`) | L213–218 | `GLPVar`, `GLPVar.pair`, `GLPVar.isWriter`, `GLPVar.isReader` | `SyntaxDefs.lean` |
| Def. 2.2 (`def:so-invariant`) | L219–223 | `TermSatisfiesSO`, `Atom.SatisfiesSO`, `GoalSatisfiesSO`, `Clause.SatisfiesSO`, `Clause.SatisfiesSRSW` | `SyntaxDefs.lean` |
| Def. 2.3 (`def:glp-program`) | L224–231 | `Clause`, `GLPProgram`, `Goal`, `ModelsProgram`, `LogicalConsequenceUniv` | `SyntaxDefs.lean` |
| Ex. 2.4 (`ex:merge`) | L232–249 | `fairMergeProgram`, `fairMergeInitGoal`, `cglp_fair_merge_nonvacuity` | `CGLPExamples.lean` |
| Def. 2.5 (`def:ts`) | L255–262 | `TransitionSystem`, `Computation`, `Computation.IsRun`, `IsSafe`, `IsLive`, `IsCorrect` | `TransitionSystem.lean` |
| Def. 2.6 (`def:writers-assignment`) | L263–267 | `WriterAssign`, `ReaderAssign`, `WriterSubst`, `ReaderSubst`, `HasPairCompletion` | `Syntax.lean` |
| Def. 2.7 (`def:glp-renaming`) | L268–272 | `GLPRenaming`, `HasVarInCommon`, `VarsApart` | `Syntax.lean` |
| Def. 2.8 (`def:writer-mgu`) | L273–277 | `MoreGeneralWriterSubst`, `IsWriterMGU` | `Syntax.lean` |
| Def. 2.9 (`def:glp-reduction`) | L278–284 | `GLPReduction`, `CanReduceWith` | `Syntax.lean` |
| Def. 2.10 (`def:goal-identity`) | L285–289 | `IdAtom`, `IdGoal` | `CGLPDefs.lean` |
| Def. 2.11 (`def:cglp-ts`) | L290–318 | `Resolvent`, `CGLPAction`, `CGLPReduceData`, `CGLPCommData`, `cGLPTransitionSystem` | `CGLPDefs.lean` |
| Def. 2.12 (`def:cglp-proper-run`) | L319–323 | `CGLPRun`, `CGLPRun.IsProper`, `CGLPRun.IsLiteralProper`, `CGLPRun.IsSuccessful` | `CGLPDefs.lean` |
| Def. 2.16 (`def:guarded-clause`) | L353–360 | `StdGuard`, `GuardSucceeds`, `GuardSuspends`, `GuardFails`, `GuardedClause`, `GuardedGLPReduction` | `Guards.lean` |
| Rem. 2.17 (`rem:guards-srsw`) | L362–367 | `GuardedClause.SatisfiesGuardedSRSW`, `guarded_body_ground_subst_so`, `known_not_implies_ground`, `compound_not_implies_ground` | `Guards.lean` |
| Rem. 2.18 (`rem:anonymous-variables`) | L369–373 | `AnonGLPVar`, `AnonGLPVar.expand`, `AnonGLPVar.expand_injective`, `AnonGLPVar.no_anon_reader`, `AnonGLPVar.expand_term_so` | `Guards.lean` |
| Def. 3.1 (`def:transaction`) | L408–412 | `Config`, `AtomicTransaction`, `TaggedTransaction` | `TransitionSystem.lean` |
| Def. 3.2 (`def:mts`) | L413–418 | `MultiagentTS` | `TransitionSystem.lean` |
| Def. 3.3 (`def:closure`) | L419–433 | `InClosure`, `SetClosureStep`, `EquivClosure`, `equivClosure_isEquivalence` | `TransitionSystem.lean` |
| Def. 3.4 (`def:tbmts`) | L435–440 | `TransactionsBasedMTS` | `TransitionSystem.lean` |
| Def. 3.5 (`definition:maGLP`) | L454–469 | `MaGLPLang`, `MaGLPLocalState`, `MaGLPReduceStep`, `MaGLPCommStep`, `MaGLPColdCallStep`, `MaGLPUserSendStep`, `maGLPMTS`, `maGLPProtocol` | `MaGLP.lean` |
| Def. 3.7 (`def:maglp-proper-run`) | L482–487 | `MaGLPRun`, `MaGLPRun.IsProper`, `MaGLPRun.Outcome` | `MaGLPRun.lean` |
| Section 4 (`sec:ma-social-graph`) | L500–581 | `socialGraphGuardedClauses`, `socialGraphGuardedClauses_srsw`, `socialGraphProgram`, `socialGraphProgram_agentAgnostic`, `socialGraph_coldcall_ready` | `SocialGraph.lean`, `SocialGraphRun.lean` |
| Def. 5.2 (GLP Application) | L600–602 | `GLPApplication`, `GLPApplication.UsesColdCalls`, `socialGraphApp` | `Grassroots.lean` |

### Main Theorems, Propositions, and Corollaries

| Paper Claim | Source (`main.tex`) | Lean Theorem (`Papers.arxiv_2607_21189.*`) | Module | Status |
|---|---|---|---|---|
| **Proposition 2.13** (`prop:cglp-deduction`) | L325–328 | `cglp_computation_is_deduction` | `CGLPDeduction.lean` | Proved (with explicit `HasPairCompletion`; see Formalization Note 1) |
| **Proposition 2.14** (`prop:so-preservation`) | L332–335 | `cglp_so_preservation` | `CGLP.lean` | Proved (under full-history properness; see Formalization Note 2) |
| **Proposition 2.15** (`prop:glp-monotonicity`) | L337–340 | `cglp_monotonicity`, `cglp_goal_evolution` | `CGLPMonotonicity.lean` | Proved (clause-indexed reduction monotonicity; see Formalization Note 3) |
| **Proposition 3.6** (`prop:maglp-so-preservation`) | L477–480 | `maglp_so_preservation` | `MaGLPDeduction.lean` | Proved via lifted lockstep simulation |
| **Proposition 3.8** (`prop:maglp-deduction`) | L489–492 | `maglp_computation_is_deduction`, `maglp_simulated_by_lifted_cglp` | `MaGLPDeduction.lean` | Proved via asynchronous lifted cGLP simulation (see Formalization Note 5) |
| **Theorem 5.1** (`theorem:maGLP-grassroots`) | L593–596 | `maglp_is_grassroots`, `maglp_grassroots_exists`, `maGLP_isOblivious` | `Grassroots.lean`, `MaGLPOblivious.lean` | Proved for agent-agnostic programs using cold-calls (see Formalization Note 6) |
| **Proposition 5.3** (`prop:app-grassroots`) | L604–607 | `glp_application_is_grassroots` | `Grassroots.lean` | Proved |
| **Corollary 5.4** (`corollary:social-graph-grassroots`) | L609–612 | `social_graph_is_grassroots`, `socialGraphApp_usesColdCalls` | `Grassroots.lean` | Proved unconditionally for `socialGraphApp` |

## Formalization Notes

During formalization of `arXiv:2607.21189`, six subtle semantic side-conditions surfaced where the informal text omits an implicit invariant or treats a cyclic/unrestricted case loosely. In each case, we formalize both a compiling public witness theorem (on standard Lean axioms) exhibiting why the literal unrestricted reading fails, and the sharp positive theorem under the intended condition:

1. **Existence of pair completion $\sigma_n^\star$ (Definition 2.12 / Proposition 2.13, `main.tex:319-328`, `arXiv:2607.21189`)**: A proper cGLP run can produce an occurs-check-free writer substitution whose reader/writer bindings form a two-variable cycle $X? \mapsto f(Y?),\; Y? \mapsto X?$, for which no finite first-order term assignment $\theta$ satisfies $\theta(X) = \theta(X?) = \theta(t)$ across all bindings (`pairCompletion_may_not_exist` in `CGLPExamples.lean`). Proposition 2.13 (`cglp_computation_is_deduction`) is therefore stated with the explicit hypothesis `r.subst.HasPairCompletion θ`.

2. **Full-history freshness in proper runs (Definition 2.12 / Proposition 2.14, `main.tex:319-335`, `arXiv:2607.21189`)**: Checking freshness only against earlier *goals* $G_j$ (`CGLPRun.IsLiteralProper`) allows a renamed clause to reuse a variable that was eliminated from $G_j$ into the pending substitution $\sigma_i$, or to reuse a variable already present in $G_1$ so that $G_2 \setminus G_1 = \emptyset$; specifically, `literal_proper_not_so_preserving` in `CGLPExamples.lean` witnesses `IsLiteralProper` failure via two Reduce steps with $G_2 \setminus G_1 = \emptyset$ (reducing `[p1(c), r1(c)]` with `p1(c) :- p2(Y, Y?).` and `r1(c) :- p2(Y, Y?).` reusing `Y`, producing `[p2(Y, Y?), p2(Y, Y?)]` and breaking SO). Defining `CGLPRun.IsProper` to require freshness against all previously used variables (`run.usedVars`) and goal IDs (`run.usedIds`) yields both `cglp_so_preservation` (Prop. 2.14) and `cglp_computation_is_deduction` (Prop. 2.13).

3. **First-clause priority under concurrent substitution (Proposition 2.15, `main.tex:337-340`, `arXiv:2607.21189`)**: In a multi-clause program where clause 1 initially fails to unify with a goal because a reader is unbound and clause 2 succeeds, applying a substitution that binds that reader can enable clause 1 and preempt clause 2 under first-clause-priority semantics (`first_clause_priority_can_shift` in `CGLPExamples.lean`). Proposition 2.15 (`cglp_monotonicity`) holds unconditionally for clause-indexed reduction (`canReduceWith_subst_reader`: if goal $A$ reduces with a specific clause $C$, then $A\sigma$ reduces with the same clause $C$ under every reader substitution $\sigma$), and `cglp_goal_evolution` tracks each goal across concurrent steps until its own reduction.

4. **Transitivity of transaction-equivalence closure on stationary transitions (Definition 3.3, `main.tex:419-433`, `arXiv:2607.21189`)**: Because an active transaction changes at least one participant's state (`AtomicTransaction.ne`), excluding stationary components (`TaggedTransaction.AllActive`) guarantees that distinct transactions have disjoint closures (`maGLP_disjoint_closures`) and that `EquivClosure` is an equivalence relation (`equivClosure_isEquivalence`). Allowing a stationary atomic transaction in $R$ breaks transitivity of the closure relation (`not_equivClosure_trans_with_stationary` in `TransitionSystem.lean`).

5. **Eager substitution composition vs. asynchronous lifting (Definition 3.5 / Proposition 3.8, `main.tex:454-492`, `arXiv:2607.21189`)**: In cGLP (Definition 2.11), a Reduce step composes the pending substitution eagerly ($\sigma' = \sigma \circ \theta?$) whereas in maGLP local substitutions live independently on distinct agents until communicated; an eager single-resolvent cGLP run cannot literally mirror a cross-agent binding order where two agents eagerly compose against different subsets of bindings (`maglp_eager_comp_blocks_literal_cglp_simulation` in `MaGLPCounterexample.lean`). Formalizing the lifted semantics via `AsyncCGLPRun` (which accumulates reader bindings asynchronously while retaining exact first-order soundness `asyncCGLP_computation_is_deduction` and SO preservation `asyncCGLP_so_preservation`) yields the lockstep simulation `maglp_simulated_by_lifted_cglp`, `maglp_so_preservation` (Prop. 3.6), and `maglp_computation_is_deduction` (Prop. 3.8).

6. **Agent-agnosticism for live obliviousness (Theorem 5.1 / Proposition 5.3, `main.tex:593-607`, `arXiv:2607.21189`)**: An unrestricted SRSW program that hardcodes a literal agent identifier $q \in P_2$ inside a clause head allows an agent $p \in P_1$ to emit a cold-call targeted at $q$ while running in isolation; the fair interleaving of the two terminating isolated runs then ends in a configuration with an enabled mandatory cross-group Cold-call transaction, violating liveness in $P_1 \cup P_2$ (`out_of_group_coldcall_breaks_unrestricted_live_obliviousness` in `Grassroots.lean`). Under the natural `AgentAgnosticProgram` condition (clauses contain no hardcoded `agentId` constants — proved for `socialGraphProgram` in `socialGraphProgram_agentAgnostic`), agents can only learn foreign agent identifiers via interaction, yielding full safe + live obliviousness (`maGLP_isOblivious`), `maglp_is_grassroots` (Thm. 5.1), `glp_application_is_grassroots` (Prop. 5.3), and `social_graph_is_grassroots` (Cor. 5.4).
