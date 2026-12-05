# Categorical Message Passing Language (CaMPL) for programmers (`arXiv:2605.09491`)

## Source & Attribution

- **Title**: *Categorical Message Passing Language (CaMPL) for programmers*
- **Author(s)**: Daniel Kiyoshi Hashimoto, Alexanna Little Berg, Priyaa Varshinee Srinivasan
- **Copyright**: Copyright © 2026 Daniel Kiyoshi Hashimoto, Alexanna Little Berg, Priyaa Varshinee Srinivasan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.09491 (`arXiv:2605.09491`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

*Categorical Message Passing Language (CaMPL) for programmers* (`arXiv:2605.09491`) is an
expository programmer-facing introduction to CaMPL without numbered theorem environments. This
Lean 4 formalization faithfully mechanizes the mathematical foundations, type system,
operational semantics, concurrency invariants, and worked programs presented in prose and tables
across §§1–6 and Appendices A–E of the active compiled LaTeX source
(`main.tex`), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Categorical Foundations (§1, `LinearActegory.lean`)**: linearly distributive categories
   (`⊗`, `⅋`, `distL`, `distR`), linear actegories combining covariant and contravariant
   `Mathlib` monoidal left actions (`MonoidalLeftAction M X` and `MonoidalLeftAction Mᵒᵖ X`),
   linear cut `plugCompose`, and a non-degenerate Boolean-algebra model
   `BoolAlgObj (Finset (Fin 2))` proving `distL` and `distR` are non-isomorphisms (`main.tex:194`).
2. **Polarized Channel Types & MLL Correspondence (§§1–4, `Syntax.lean`)**: polarized channel
   types (`TopBot`, `Neg`, `Put`, `Get`, `(*)`, `(+)`, `protocol`, `coprotocol`), polarity
   complementarity (`allowsAction_complementary`, `not_both_get`, `not_both_race`), and a direct
   Curry–Howard–Lambek translation `MLLDeriv.toCslibMLL` into upstream `Cslib.Logic.CLL.MLL.Proof`.
3. **Full Table 1 Operational Semantics & Typing (§§2–6, App. A–B, `Semantics.lean`)**: linear
   polarized typing (`HasType`, `ProgWellTyped`) and small-step rendezvous semantics for all 14
   commands (`halt`, `close`, `neg`, `|=|`, `put`, `get`, `fork`, `split`, `hput`, `hcase`,
   `plug`, `race`, `call`, `use`) packaged as an upstream `Cslib.LTS`, together with the
   Appendix B unpolarized deadlock witness (`unpolarized_both_get_deadlocked`).
4. **Graph-Topology Invariance, Subject Reduction, Deadlock Freedom & Strong Normalization
   (§1, App. D, `GraphTopology.lean`, `DeadlockFreedom.lean`, `LivelockFreedom.lean`,
   `SubjectReduction*.lean`)**:
   - `subject_reduction` / `wellTypedNet_trInv` / `wellTypedNet_mtrInv`: every operational step
     preserves linear typing, absence of parallel edges/self-loops, and communication-graph
     acyclicity (`SimpleGraph.IsAcyclic`).
   - `deadlock_freedom` and `reachable_acyclic_and_deadlock_free`: every network reachable from
     a well-typed top-level `run :: | =>` process stays acyclic and is either halted or able to
     step.
   - `formal_livelock_freedom` and `reachable_terminates_of_recursionFree`: every recursion-free
     well-typed network admits no infinite `Cslib.LTS.OmegaExecution` and terminates within
     `procSize body` steps.
   - `MLLDeriv.toBoolAlgHom`: denotational soundness of the multiplicative CaMPL sequent
     calculus in `BoolAlgObj B` via `plugCompose`.
5. **Worked Examples 1–9 & Appendices C–E (`Examples.lean`, `ExamplesExtended.lean`)**: static
   typechecking and concrete `Cslib.LTS.MTr` executions of all active code listings (`helloworld`,
   `serverecho`, `broadcast`, `server_id = 5`, tensor `(*)` `two_clients`/`server` plus dual
   par `(+)` Appendix D Fig. 2, single-message `forward`, recursive `PassMessages` `forward`,
   non-deterministic `race` `server` with both winning traces, higher-order `Store`/`use`
   `ho_sender`/`ho_receiver`, and Appendix E `CoPassMessages` `coforward`), plus a well-typed
   recursive `PassMessages` infinite execution (`ex7Livelock_omegaExecution`) contrasting with
   recursion-free livelock freedom.

All declarations reside strictly inside `namespace Papers.arxiv_2605_09491`.

## Formalization Notes

- **Example 7 recursive call polarity (`main.tex:466`,
  `arXiv:2605.09491`)**: In Listing `ex:forwardmsgs` (`main.tex:458–471`), `forward` is declared
  with signature `proc forward :: | PassMessages([Char] | ) => PassMessages([Char] | )` and binds
  `| source => dest ->` (`main.tex:459`), placing `source` at input polarity and `dest` at output
  polarity. Inside the `SendMsg` branch on line 466, however, the printed recursive call reads
  `forward( | source, dest => )`, placing both channels on the input side (matching the coprotocol
  variant `ex:coforwardmsgs` at `main.tex:963–971` rather than the `PassMessages` signature).
  - Compiling witness showing the literal line-466 body fails static typing:
    `Papers.arxiv_2605_09491.ex7_literal_l466_illTyped` (proved under standard Lean axioms).
  - Repaired recursive call `forward( | source => dest )`: verified well-typed and executed
    end-to-end in `Papers.arxiv_2605_09491.ex7_repaired_wellTyped`,
    `Papers.arxiv_2605_09491.ex7Full_progWellTyped`, and
    `Papers.arxiv_2605_09491.ex7_terminating_trace`.

## Upstream Library Reuse

- **`Mathlib`**:
  - `Mathlib.CategoryTheory.Monoidal.Category`, `Mathlib.CategoryTheory.Monoidal.Action.Basic`,
    `Mathlib.CategoryTheory.Monoidal.Opposite` (`MonoidalCategory`, `MonoidalLeftAction`,
    `Opposite`) for `LinearlyDistributiveCategory` and `LinearActegory`.
  - `Mathlib.Combinatorics.SimpleGraph.Acyclic` (`SimpleGraph.IsAcyclic`,
    `SimpleGraph.Walk.IsCycle`, `SimpleGraph.Reachable`) for communication-graph acyclicity.
  - `Mathlib.Data.Finset.BooleanAlgebra` (`Finset (Fin 2)`) for the non-degenerate linear
    actegory model.
- **`Cslib`**:
  - `Cslib.Logic.CLL.Basic` and `Cslib.Logic.CLL.MLL` (`Proposition`, `Sequent`, `MLL.Proof`)
    for the Curry–Howard–Lambek translation `MLLDeriv.toCslibMLL`.
  - `Cslib.Foundations.Semantics.LTS.Basic` and `Cslib.Foundations.Semantics.LTS.OmegaExecution`
    (`Cslib.LTS`, `Cslib.LTS.MTr`, `Cslib.LTS.CanReach`, `Cslib.LTS.TrInv`,
    `Cslib.LTS.MTrInv`, `Cslib.LTS.mtrInv_of_trInv`, `Cslib.LTS.OmegaExecution`,
    `Cslib.LTS.OmegaExecution.append`, `Cslib.LTS.OmegaExecution.extract_mTr`) for the
    operational semantics, safety invariance, livelock freedom, and recursive livelock witness.

## Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2605_09491.lean` | Umbrella module re-exporting all submodules |
| `LinearActegory.lean` | `LinearlyDistributiveCategory`, `LinearActegory`, `plugCompose`, `BoolAlgObj` non-iso witness |
| `Syntax.lean` | Polarized types, `allowsAction_complementary`, `MLLDeriv.toCslibMLL`, ASTs, `standardProtoEnv` |
| `Semantics.lean` | `HasType`, `ProgWellTyped`, `Step`, `camplLTS`, `WellTypedNet`, App. B unpolarized deadlock |
| `GraphTopology.lean` | `SimpleGraph.IsAcyclic` preservation under `plug`, `fork`/`split`, `|=|`, mutual-wait lemma |
| `DeadlockFreedom.lean` | `deadlock_freedom` across all 14 CaMPL commands |
| `LivelockFreedom.lean` | `formal_livelock_freedom` and linear trace bound for recursion-free networks |
| `SubjectReductionAux.lean` | Typing permutation, binding/redirect helpers, edge-update & call/use preservation |
| `SubjectReductionLocal.lean` | Subject reduction for `commPut`, `commGet`, `handle*`, `race*`, `call`, `use`, `close`, `neg` |
| `SubjectReductionTopology.lean` | Subject reduction for `identFuse` (`|=|`) and `plugSpawn` (`plug`) |
| `SubjectReductionTensor.lean` | Subject reduction for `forkSplitTensor` (`(*)`, App. D Fig. 1) |
| `SubjectReductionPar.lean` | Subject reduction for `splitForkPar` (`(+)`, App. D Fig. 2) |
| `SubjectReduction.lean` | Top-level `subject_reduction`, `Cslib.LTS` invariants, `MLLDeriv.toBoolAlgHom` |
| `Examples.lean` | Worked Examples 1–6, App. C–D, `neg`/`|=|` and `MLLDeriv` non-vacuity witnesses |
| `ExamplesExtended.lean` | Worked Examples 7–9, App. E, Ex. 7 L466 polarity witness, recursive livelock & `race` witnesses |

## Main Definitions and Theorems

| Source Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2605_09491.*`) |
| :--- | :--- |
| §1 (L185–194): Linear actegories & non-iso distributors | `LinearlyDistributiveCategory`, `LinearActegory`, `plugCompose`, `boolAlg_distL_not_isIso`, `boolAlg_distR_not_isIso`, `MLLDeriv.toBoolAlgHom` |
| §1 (L189), §4.2.2 (L387): MLL correspondence | `ChanType.toCLL`, `toCLLSequent`, `MLLDeriv.toCslibMLL` |
| §4.1 (L334–349), App. B (L678–706): Polarities & deadlock | `allowsAction_complementary`, `not_both_get`, `not_both_race`, `unpolarized_both_get_deadlocked` |
| App. A Table 1 (L635–670): Commands & semantics | `Proc`, `HasType`, `Step`, `camplLTS`, `WellTypedNet` |
| §1 (L192–194), App. D (L731–931): Acyclic topology | `isAcyclic_plugEdge`, `isAcyclic_forkSplitEdge`, `isAcyclic_suppressDegTwo`, `subject_reduction`, `wellTypedNet_mtrInv` |
| §1 (L192–197): Deadlock freedom | `deadlock_freedom`, `reachable_acyclic_and_deadlock_free` |
| Abstract (L170–171), §1 (L195–196): Livelock freedom vs. recursion | `formal_livelock_freedom`, `reachable_terminates_of_recursionFree`, `ex2Inline_strong_normalization`, `ex7Livelock_omegaExecution` |
| Ex. 1 (`ex:helloworld`, L226–238) | `ex1Prog`, `ex1_progWellTyped`, `ex1_run_hasType`, `ex1_terminating_trace` |
| Ex. 2 (`ex:serverecho`, L246–278) | `ex2Prog`, `ex2_progWellTyped`, `ex2_run_hasType`, `ex2_terminating_trace` |
| Ex. 3 (`ex:broadcastmsg`, L301–311) | `ex3Prog`, `ex3_progWellTyped`, `ex3_run_hasType`, `ex3_terminating_trace` |
| Ex. 4 (`ex:serverid-run`, L366–373, App. C L712–729) | `ex4Prog`, `ex4_progWellTyped`, `ex4_run_hasType`, `ex4_terminating_trace` |
| Ex. 5 (`ex:clientfork`, L396–420, App. D Fig. 1–2) | `ex5Prog`, `ex5_progWellTyped`, `ex5_terminating_trace`, `parDual_hasType`, `parDual_terminating_trace` |
| Ex. 6 (`ex:forward`, L430–437) | `ex6Prog`, `ex6_progWellTyped`, `ex6_terminating_trace` |
| Ex. 7 (`ex:forwardmsgs`, L447–472; typo L466) | `ex7_literal_l466_illTyped`, `ex7_repaired_wellTyped`, `ex7Full_progWellTyped`, `ex7_terminating_trace` |
| Ex. 8 (`ex:nondetserver`, L503–520): `race` non-determinism | `ex8Prog`, `ex8_progWellTyped`, `ex8_reach_raceState`, `ex8_race_both_winners` |
| Ex. 9 (`ex:hoprocs`, L580–596): `Store`/`use` | `ex9Prog`, `ex9_progWellTyped`, `ex9_run_hasType`, `ex9_terminating_trace` |
| App. E (`ex:coforward`, `ex:coforwardmsgs`, L941–977) | `appEProg`, `appE_progWellTyped`, `appE_run_hasType`, `appE_terminating_trace` |
