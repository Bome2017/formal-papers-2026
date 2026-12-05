# Extending CDCL to Disjunctions of Parity Equations

Lean 4 (`v4.36.0`) formalization of the theoretical results in Paul Beame and Glenn Sun,
*"Extending CDCL to disjunctions of parity equations"* (`arXiv:2605.15002v1`).

## Source & Attribution

- **Title**: *Extending CDCL to disjunctions of parity equations*
- **Author(s)**: Paul Beame, Glenn Sun
- **Copyright**: Copyright (c) 2026 Paul Beame and Glenn Sun
- **Source**: https://arxiv.org/abs/2605.15002v1 (`arXiv:2605.15002v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

This formalization covers all theoretical definitions, propositions, theorems, corollaries,
algorithms, formal remarks, and worked mathematical examples in `arXiv:2605.15002v1`,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s and zero custom axioms:

- **Sections 2–4 and Appendix B** (`Res(⊕)`, `CDCL(⊕)`, Gaussian unit propagation, asserting clause
  learning, input `Res(⊕)` equivalence, and polynomial simulation between `Res(⊕)` and `CDCL(⊕)`):
  formalized in full.
- **Section 5 (Theoretical results)**: the sampling probability bound (Proposition 5.1) and the
  CSIDS activity ordering remarks (BerkMin and CMTF) are formalized in `Sampling.lean`.
- **Appendix A (Classical CDCL)**: semantic characterizations of classical unit propagation
  (Proposition A.1), conflict cuts (Proposition A.2), unique implication points (Proposition A.3),
  and the polynomial simulation of propositional Resolution by classical CDCL (Corollary 4.11) are
  formalized directly on `Cslib.Logic.PL.{Literal, Clause, CNF}` and `Cslib.Logic.PL.CNF.IsProof`
  from `CslibFrontier.Logics.Propositional`.
- **Section 8 (Open Conjecture)**: the 1-UIP optimality conjecture for `CDCL(⊕)` (Conjecture 8.1)
  is formalized as a `Prop` definition (`oneUIPConjecture`) and is not assumed as an axiom.
- **Out of formalization scope**: empirical solver benchmarks, cactus/regression plots, the
  `Xorcle` C++ implementation, and the informal proof-logging discussion (`LRUP(⊕)`) in Sections
  6–7.

## Formalization Notes

- **Standing CDCL saturation invariant in Proposition A.3 (`prop_sem_uip`)**: the paper's proof of
  Proposition A.3 relies on the standard CDCL invariant that unit propagation was saturated prior
  to the final decision (so every literal at the final decision level and `⊥` are reachable from
  the last decision in the implication graph). The Lean statement `prop_sem_uip` makes this
  saturation hypothesis explicit (`hsat`) and derives reachability via
  `reachable_from_lastDecision_of_saturated`.
- **Asserting learning scheme bounds in Corollary 4.4 (`cor_cdcl_to_resParity_*`)**: the
  formalization states the `Res(⊕)` addition bound explicitly across asserting schemes, proving
  `M ≤ nE` for Algorithm 3 (`cor_cdcl_to_resParity_algAssert`) and any reverted-level asserting
  scheme (`cor_cdcl_to_resParity_reverted`), and `M ≤ (nL + 1) * |V|` for completely arbitrary
  asserting clause learning schemes (`cor_cdcl_to_resParity_any_asserting`).
- **Open Conjecture 8.1 (`oneUIPConjecture`)**: encoded faithfully as a `Prop` definition and
  neither assumed as an axiom nor proved.

## Module Overview

All declarations live in `namespace Papers.arxiv_2605_15002` and are re-exported from
`Papers/arxiv_2605_15002.lean`.

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2605_15002/AffineEq.lean` | Affine equations over `GF(2)`, consistent linear subspaces, linear clauses, `XNF` / `k`-XNF formulas, linear negation `C.linneg`, and `equiv_iff_linneg_eq`. |
| `Papers/arxiv_2605_15002/ResParity.lean` | Variable usage and isolation (`Uses`, `Isolates`), Resolution + Weakening, Addition + Change-of-Basis, and Affine Resolution proof systems (`prop_aff_res`, `thm_res_parity_*`, `remark_*`, `ex_new_rules`). |
| `Papers/arxiv_2605_15002/UnitProp.lean` | Unit propagation on linear clauses (`UnitPropBot`, `UnitPropEq`), linear-algebraic and semantic characterizations (`prop_eff_up_*`, `prop_semantic_*`), confluence and unique fixpoint (`prop_up_unique_fixpoint`), termination, and `ex_unitprop`. |
| `Papers/arxiv_2605_15002/UnitPropAlg.lean` | Computable row-echelon Gaussian elimination and Algorithm 2 (`algUnitProp`, `algUnitProp_correct`). |
| `Papers/arxiv_2605_15002/Trail.lean` | Conflict-like subspaces (`ConflictLike`), `CDCL(⊕)` trails, decision levels, valid and conflict trails, conflict clauses, asserting levels, and asserting clauses. |
| `Papers/arxiv_2605_15002/ClauseLearning.lean` | Algorithm 3 (`algAssert`, `prop_assert_correct`), Algorithm 1 `CDCL(⊕)` transition system (`CDCLStep`, `CDCLRun`, `cdcl_sound`), open 1-UIP conjecture (`oneUIPConjecture`), and `ex_assert_extended`. |
| `Papers/arxiv_2605_15002/InputRes.lean` | Input `Res(⊕)` proofs (`InputResProof`), equivalence with conflict-like subspaces (`thm_input_res_to_conflictLike`, `thm_conflictLike_to_input_res`), `CDCL(⊕)`-to-`Res(⊕)` simulation (`cor_cdcl_to_resParity_*`), and `ex_not_absorbed_cdcl_parity`. |
| `Papers/arxiv_2605_15002/Simulation.lean` | Absorption (`IsAbsorbed`), asserting-like decompositions (`IsAssertingLike`), `prop_findassertlike`, `prop_absorb`, and full simulation of `Res(⊕)` by `CDCL(⊕)` (`thm_full_simulation*`). |
| `Papers/arxiv_2605_15002/Sampling.lean` | Sampling-based branching probability bound (`prop_sample`, `prop_sample_rat`) and CSIDS activity ordering remarks (`csids_berkmin_order`, `csids_cmtf_order`). |
| `Papers/arxiv_2605_15002/ClassicalUP.lean` | Semantic characterization of classical unit propagation (`prop_sem_up_bot`, `prop_sem_up_lit`) and classical trails over `Cslib.Logic.PL`. |
| `Papers/arxiv_2605_15002/ClassicalGraph.lean` | Classical implication graphs (`ImplVertex`, `ImplEdge`, `ImplWalk`), conflict cuts (`prop_sem_cc`, `prop_sem_cc_minimal`), UIPs (`IsUIP`), and asserting cut clauses (`prop_sem_uip`). |
| `Papers/arxiv_2605_15002/ClassicalCDCL.lean` | Classical CDCL transition system (`ClassCDCLStep`, `ClassCDCLRun`), soundness (`classCDCL_sound`), confluence/termination of classical UP, and bridge to `Cslib.Logic.PL.CNF.IsProof`. |
| `Papers/arxiv_2605_15002/ClassicalSim.lean` | Full simulation of propositional Resolution (`Cslib.Logic.PL.CNF.IsProof`) by classical CDCL (`cor_full_sim_resolution_steps`, `cor_full_sim_resolution`) and non-vacuity witnesses. |

## Paper-to-Lean Result Mapping

| Source item (`arXiv:2605.15002v1`) | Lean declaration(s) (`Papers.arxiv_2605_15002.*`) |
| :--- | :--- |
| Definitions 2.1–2.2: Linear clause, XNF, `neg(C)` | `AffineEq`, `LinearClause`, `XNF`, `IsKXNF`, `LinearClause.linneg` |
| Proposition 2.3: `C ≡ D ↔ neg(C) = neg(D)` | `LinearClause.equiv_iff_linneg_eq`, `LinearClause.entails_iff_linneg_le` |
| Definition 2.4: `Res(⊕)` | `ResWeakProof`, `ResWeakTree`, `ResWeakProof.sound` |
| Theorem 2.5: Addition and change-of-basis equivalence | `thm_res_parity_addCoB_to_resWeak`, `thm_res_parity_addCoBTree_to_resWeakTree`, `thm_res_parity_resWeak_to_addCoB`, `thm_res_parity_resWeak_to_addCoB_strong`, `thm_res_parity_resWeakTree_to_addCoBTree`, `thm_res_parity_resWeakTree_to_addCoBTree_strong` |
| Definition 2.6: Equation usage and isolation | `LinearClause.Uses`, `LinearClause.Isolates`, `exists_isolation`, `exists_explicit_isolation` |
| Example 2.7: Resolution vs. addition/change-of-basis | `ex_new_rules` |
| Definition 2.8 & Remark 2.9: Affine resolution | `AffResStep`, `AffResProof`, `remark_resWeak_to_affRes`, `remark_affRes_to_addCoB` |
| Proposition 2.10: Affine resolution subspace identity | `prop_aff_res`, `AffResStep.sound` |
| Algorithm 1: Basic `CDCL(⊕)` & soundness | `CDCLState`, `CDCLStep`, `CDCLRun`, `cdcl_sound`, `cdcl_sound_unsat`, `cdcl_sound_sat` |
| Example 3.1: Linear-algebraic unit propagation | `ex_unitprop` |
| Definition 3.2: Unit propagation on a clause | `UnitPropBot`, `UnitPropEq`, `UnitPropagates` |
| Algorithm 2: Row-echelon unit propagation | `UnitPropResult`, `algUnitProp`, `algUnitProp_correct` |
| Proposition 3.3: Properties and correctness of Algorithm 2 | `prop_eff_up_mem`, `prop_eff_up_unique_span`, `algUnitProp_correct` |
| Proposition 3.4: Semantic characterization of unit propagation | `prop_semantic_bot`, `prop_semantic_eq` |
| Definition 3.5 & Proposition 3.6: Unique fixed point of UP | `UPStep`, `UPReach`, `UPFixpoint`, `prop_up_unique_fixpoint`, `upReach_confluent`, `up_terminates` |
| Definition 3.7: Conflict clauses, asserting levels, asserting clauses | `ValidTrail`, `ConflictTrail`, `IsConflictClause`, `IsAssertingLevel`, `IsAssertingClause` |
| Algorithm 3 & Proposition 3.8: 1-UIP–like asserting clause learning | `algAssert`, `prop_assert_correct`, `prop_assert_correct_exists` |
| Example 3.9 & Appendix B: Extended asserting clause example | `ex_assert_extended` |
| Definitions 4.1–4.2: Input `Res(⊕)` and conflict-like subspaces | `InputResProof`, `ConflictLike`, `ConflictLikeN` |
| Theorem 4.3: Input `Res(⊕)` vs. conflict-like equivalence | `thm_input_res_to_conflictLike`, `thm_conflictLike_to_input_res` |
| Corollary 4.4: `CDCL(⊕)` execution to `Res(⊕)` proof | `cor_cdcl_to_resParity_reverted`, `cor_cdcl_to_resParity_algAssert`, `cor_cdcl_to_resParity_any_asserting` |
| Example 4.5: Clause absorption counterexample in `CDCL(⊕)` | `ex_not_absorbed_cdcl_parity` |
| Definitions 4.6–4.7: Decompositions, absorption, asserting-like | `IsAbsorbed`, `IsDecomposition`, `IsAssertingLike` |
| Proposition 4.8: Finding an asserting-like decomposition | `prop_findassertlike`, `prop_findassertlike_trace` |
| Proposition 4.9: Absorbing an asserting-like decomposition | `prop_absorb` |
| Theorem 4.10: `CDCL(⊕)` `p`-simulation of `Res(⊕)` | `thm_full_simulation`, `thm_full_simulation_addCoB`, `thm_full_simulation_anyAsserting` |
| Corollary 4.11: Classical CDCL `p`-simulation of Resolution | `cor_full_sim_resolution_steps`, `cor_full_sim_resolution` |
| Proposition 5.1: Uniform equation sampling bound (`3/4`) | `prop_sample`, `prop_sample_rat`, `prop_sample_of_not_satisfied` |
| Section 5: CSIDS BerkMin & CMTF activity ordering remarks | `CSIDSParams`, `csidsActivity`, `csids_berkmin_order`, `csids_cmtf_order` |
| Conjecture 8.1: 1-UIP optimality in `CDCL(⊕)` | `assertingIndex`, `IsOneUIPClause`, `oneUIPConjecture` (`Prop` definition) |
| Proposition A.1: Semantic characterization of classical UP | `prop_sem_up_bot`, `prop_sem_up_lit` |
| Proposition A.2: Semantic characterization of conflict cuts | `ImplVertex`, `ImplEdge`, `ImplWalk`, `ConflictCut`, `prop_sem_cc`, `prop_sem_cc_minimal` |
| Proposition A.3: Semantic characterization of UIPs | `IsUIP`, `IsCutClause`, `IsAssertingCutClause`, `prop_sem_uip` |
| Non-vacuity witnesses | `nonvacuity_xnf_full_simulation`, `nonvacuity_prop_sample` |

## Upstream Libraries Reused

- `Mathlib`: finite-dimensional vector spaces over `ZMod 2`, subspaces (`Submodule`), `Module.finrank`, `Finset`, `Fintype`, `List.Perm`, and `Rat`.
- `CslibFrontier.Logics.Propositional.{CNF, Resolution, Resolution.Proof}` (re-exporting `Cslib.Logic.PL`): `Literal`, `Clause`, `CNF`, `Literal.eval`, `Clause.eval`, `CNF.eval`, `CNF.Satisfiable`, `Clause.resolvent`, `CNF.IsProof`, `CNF.Derives`.
