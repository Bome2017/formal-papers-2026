# Computer Science as Infrastructure: the Spine of the Lean Computer Science Library (CSLib)

Lean 4 formalization of the mathematical definitions, operational semantics abstractions, automata subset construction, behavioural equivalences, Calculus of Communicating Systems (CCS) metatheory, and locally nameless binding infrastructure presented in `arXiv:2602.15078v2`, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Computer Science as Infrastructure: the Spine of the Lean Computer Science Library (CSLib)*
- **Author(s)**: Christopher Henson, Fabrizio Montesi
- **Copyright**: Copyright © 2026 Christopher Henson, Fabrizio Montesi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.15078 (`arXiv:2602.15078v2`); DOI: https://doi.org/10.4204/EPTCS.449.9; EPTCS 449, 2026, pp. 141-148
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization Code License**: Apache License 2.0 (`Apache-2.0`)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All mathematical definitions, structures, typeclasses, theorems, and examples appearing in the compiled paper are formalized under standard Lean axioms inside `namespace Papers.arxiv_2602_15078`:

1. **Shared Abstractions (Section 2)**:
   - **Operational Semantics (Section 2.1)**: `ReductionSystem` and `LTS`, multistep reduction (`ReductionSystem.MRed`) with `Trans` instances for `calc` proofs, multistep word transitions (`LTS.MTr`), transition images, reachable states, normal forms, determinism, the diamond property, confluence, image-finiteness, termination, and the natural-number predecessor reduction system (`predRed`, `predRS`, `predRS_four_mred_one`).
   - **Computable Definitions (Section 2.2)**: `HasFresh` typeclass equipping a type with a computable fresh-element generator `fresh : Finset α → α` satisfying `fresh s ∉ s`, two-way theory bridging with Mathlib's `Infinite α` (`HasFresh.infinite`, `instInfiniteOfHasFresh`, `HasFresh.ofInfinite`), and computable instances for `ℕ` and `String`.
   - **Contexts and Congruences (Section 2.3)**: `HasContext` typeclass with scoped hole-filling notation `c[t]` and `Congruence` typeclass extending `IsEquiv α r` and `CovariantClass (HasContext.Context α) α HasContext.fill r`.
2. **Proof Automation and Automata Subset Construction (Section 3)**:
   - Set-level transition image `LTS.setImage`, nondeterministic finite-word automata (`NA`), deterministic finite-word automata (`DAFinAcc`), the powerset translation `NA.toDAFinAcc`, and language equivalence `toDAFinAcc_language_eq` (`na.toDAFinAcc.language = na.language`, proved via `ext xs; grind`).
3. **Behavioural Equivalences (Section 5.1.1)**:
   - Simulation (`LTS.IsSimulation`), similarity (`LTS.Similarity`), simulation equivalence (`LTS.SimulationEquiv`), strong bisimulation (`LTS.IsBisimulation`), strong bisimilarity (`LTS.Bisimilarity`), trace sets (`LTS.traces`), trace equivalence (`LTS.TraceEquiv`), silent multistep transitions (`LTS.TauStar`), weak transitions (`LTS.WeakTr`), weak bisimulation (`LTS.IsWeakBisimulation`), and weak bisimilarity (`LTS.WeakBisimilarity`).
   - Closure of bisimulations under union (`Bisimulation.union`) and the bounded join-semilattice structure on `Bisimulation lts` (`PartialOrder`, `SemilatticeSup`, `OrderBot` with `⊥` as the empty relation, `OrderTop` with `⊤` as `LTS.Bisimilarity`, `BoundedOrder`).
   - Strict inclusion of bisimilarity in trace equivalence (`bisimilarity_strictly_finer_than_traceEquiv`), witnessed on Milner's branching LTS (`branchingLTS`).
   - Soundness of the bisimulation up-to method (`LTS.IsBisimulationUpTo.bisimilarity`) and soundness and completeness of the sw-bisimulation method (`LTS.isSWBisimulation_iff_isWeakBisimulation`, `LTS.IsSWBisimulation.weakBisimilarity`).
4. **Calculus of Communicating Systems and Locally Nameless Metatheory (Sections 5.1.2 & 5.2)**:
   - Milner's CCS syntax (`Act`, `Process`), single-hole contexts (`Context`, `instHasContextProcess`), completeness of process contexts (`Context.complete`), operational semantics (`CCS.Tr`, `lts`), algebraic and behavioural laws under bisimilarity (commutativity, associativity, and nil-identity of parallel composition and choice, idempotence of choice, distributivity of restriction over choice, restriction laws, and constant unfolding), and the congruence instance (`bisimilarityCongruence`).
   - Locally nameless typing contexts (`TypingContext`) reusing `Mathlib.Data.List.Sigma`, fresh variable selection via `HasFresh`, finite-set free-variable union assembly (`freeUnion`, `freeUnion_example_eq`), and locally nameless simply typed $\lambda$-calculus (`STLC`) with cofinite typing rules and $\beta$-reduction.

Note: Sections 1, 4, and 6 of the paper discuss project motivation, CI/linting infrastructure, kernel export testing, and related work, which are narrative descriptions rather than mathematical statements.

## Section-to-Module Mapping

| Paper Section | Module | Main Declarations |
|:--- |:--- |:--- |
| Section 2.1 (Operational Semantics) | `Papers/arxiv_2602_15078/Abstractions.lean` | `ReductionSystem`, `ReductionSystem.MRed`, `ReductionSystem.HasDiamond.isConfluent`, `predRed`, `predRS`, `predRS_four_mred_one`, `LTS`, `LTS.MTr`, `LTS.image`, `LTS.reachable`, `LTS.IsImageFinite`, `LTS.IsDeterministic`, `LTS.IsBisimulation`, `LTS.Bisimilarity` |
| Section 2.2 (Computable Definitions) | `Papers/arxiv_2602_15078/Abstractions.lean` | `HasFresh`, `HasFresh.infinite`, `instInfiniteOfHasFresh`, `HasFresh.ofInfinite`, `instHasFreshNat`, `instHasFreshString` |
| Section 2.3 (Contexts and Congruences) | `Papers/arxiv_2602_15078/Abstractions.lean` | `HasContext`, `Congruence`, `Congruence.fill`, `Congruence.equivalence` |
| Section 3 (Proof Automation / Automata) | `Papers/arxiv_2602_15078/Abstractions.lean` | `LTS.setImage`, `NA`, `NA.language`, `DAFinAcc`, `DAFinAcc.language`, `NA.toDAFinAcc`, `NA.mem_toDAFinAcc_mtr_iff`, `toDAFinAcc_language_eq` |
| Section 5.1.1 (Behavioural Equivalences) | `Papers/arxiv_2602_15078/Equivalences.lean` | `LTS.IsSimulation`, `LTS.Similarity`, `LTS.SimulationEquiv`, `Bisimulation`, `Bisimulation.union`, `LTS.traces`, `LTS.TraceEquiv`, `bisimilarity_strictly_finer_than_traceEquiv`, `LTS.TauStar`, `LTS.WeakTr`, `LTS.IsWeakBisimulation`, `LTS.WeakBisimilarity`, `LTS.IsBisimulationUpTo.bisimilarity`, `LTS.IsSWBisimulation.weakBisimilarity` |
| Section 5.1.2 (Calculus of Communicating Systems) | `Papers/arxiv_2602_15078/CCS.lean` | `Act`, `Process`, `Context`, `instHasContextProcess`, `Context.complete`, `CCS.Tr`, `lts`, `CCS.par_comm`, `CCS.par_assoc`, `CCS.par_nil_right`, `CCS.choice_comm`, `CCS.choice_assoc`, `CCS.choice_idem`, `CCS.res_choice_distrib`, `bisimilarityCongruence` |
| Section 5.2 (Lambda Calculi and Binding Metatheory) | `Papers/arxiv_2602_15078/CCS.lean` | `TypingContext`, `TypingContext.dom`, `TypingContext.fresh_notMem_dom`, `TypingContext.nodupKeys_extend_fresh`, `freeUnion`, `freeUnion_example_eq`, `STLC.Ty`, `STLC.Term`, `STLC.IsLC`, `STLC.Step`, `STLC.reductionSystem`, `STLC.HasType`, `STLC.HasType.isLC`, `STLC.HasType.exists_fresh_body` |

## Formalization Notes

The following minor representation choices and scope clarifications apply relative to `arXiv:2602.15078v2`:

- **`HasContext` universe constraint (Section 2.3)**: The paper listing writes `HasContext (Term : Sort*)` with `Context : Sort*`, whereas the formalization restricts `Term : Type u` and `Context : Type u` so that `HasContext` is directly compatible with Mathlib's `Type*` constraint on `CovariantClass` in `Congruence`.
- **Plain Lean encodings of metaprograms (Sections 2.1 & 5.2.2)**: Rather than implementing custom Lean metaprograms, the `@[reduction_sys pred_rs "ₙ"]` attribute is modeled via the explicit `predRS` definition and `Trans` instances (`predRS_four_mred_one`), and the `free_union` term elaborator is modeled via the plain Lean function `freeUnion` together with `freeUnion_example_eq` and `fresh_freeUnion_example_spec`.
- **`Similarity` as a preorder (Section 5.1.1)**: While the prose informally groups bisimilarity, weak bisimilarity, simulation equivalence, similarity, and trace equivalence as equivalence relations, `LTS.Similarity` is formalized as a preorder (`IsPreorder State lts.Similarity`) and the four behavioural equivalences (`Bisimilarity`, `WeakBisimilarity`, `SimulationEquiv`, `TraceEquiv`) are proved to satisfy `IsEquiv`.
- **System F with subtyping (Section 5.2)**: Mentioned only in prose without formal definitions or theorem statements in the paper, System F with subtyping is outside the scope of this formalization.
