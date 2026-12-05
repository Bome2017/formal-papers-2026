# Certified Split Windows for Parallel Lexing (`arXiv:2608.09761`)

Lean 4 (`v4.36.0`) formalization of Nicklas Nidhögg, *Certified Split Windows for Parallel Lexing:
Recovering Boundaries Where No Byte Certifies* (`arXiv:2608.09761`), proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All 9 formal definitions, invariants, lemmas, theorems, and corollaries in the compiled paper—along
with the Section 8 boundary-to-parallel-cut composition, a self-contained proof of the length-one
necessity theorem, all analytical witnesses and counterexamples from Sections 2, 3, 5, 7, 9, and
10, and a 256-byte rescue witness—are formally proved in `namespace Papers.arxiv_2608_09761` on
top of Mathlib's `DFA` carrier (`Mathlib.Computability.DFA`). The empirical software benchmarks in
Section 9 (400 random token sets, named C-like/JSON lexer probes, and 1,079,392 rewind-stress
executions) are implementation measurements rather than mathematical claims and are noted under
[Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Certified Split Windows for Parallel Lexing: Recovering Boundaries Where No Byte Certifies*
- **Author(s)**: Nicklas Nidhögg
- **Copyright**: Copyright © 2026 Nicklas Nidhögg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.09761 (`arXiv:2608.09761`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Definitions, Lemmas, and Theorems

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2608_09761.*`) | Module |
| :--- | :--- | :--- |
| Live subautomaton $A^+$ & re-entrancy (`main.tex:123–203`) | `IsNonNullable`, `IsLive`, `LiveState`, `IsReentrant`, `isReentrant_iff_nonempty_live_cycle` | `Defs.lean` |
| Maximal-munch semantics (`main.tex:118–126`) | `IsLongestAcceptingPrefix`, `IsMaximalMunchTokenization`, `isMaximalMunchTokenization_unique`, `coveringTokenStart`, `ContainsAt` | `Defs.lean` |
| Definition 1 (`def:window`, `main.tex:128–134`) | `IsCertifiedSplitWindow` | `Defs.lean` |
| Definition 2 (`def:witnessed`, `main.tex:136–139`) | `IsWitnessedWindow` | `Defs.lean` |
| Cloud model (`main.tex:170–203`) | `Origin`, `Cloud`, `initCloud`, `directOrigin`, `cloudStep`, `runCloud`, `ModelCertifies`, `ModelAdmitsWindow` | `Defs.lean` |
| Section 8 parallel cut (`main.tex:474–483`) | `certifiedSplitWindow_parallel_cut` | `Defs.lean` |
| Lemma 1 (`lem:representation`, `main.tex:223–226`) | `representation` | `Soundness.lean` |
| Theorem 1 (`thm:soundness`, `main.tex:253–257`) | `soundness`, `soundness_of_modelCertifies` | `Soundness.lean` |
| Invariant 1 (`inv:single`, `main.tex:277–280`) | `SingleOccupancy`, `singleOccupancy_runCloud` | `Quotient.lean` |
| Quotient key $\kappa(C) = (B, m)$ (`main.tex:289–290`) | `CloudKey`, `cloudKey`, `card_cloudKey` ($|\mathrm{CloudKey}(M)| = 6^{|Q^+|}$) | `Quotient.lean` |
| Lemma 2 (`lem:congruence`, `main.tex:292–301`) | `cloudKey_cloudStep`, `congruence_of_fresh`, `congruence_depth_aligned`, `congruence_suffix` | `Quotient.lean` |
| Theorem 2 (`thm:decision`, `main.tex:339–346`) | `bfsSearch`, `bfsSearch_some_spec`, `bfsSearch_none_iff`, `bfsSearch_retainedKeys_le`, `bfsSearch_work_bounds`, `bfsSearch_byte_bounds`, `decideModelAdmitsWindow` | `Decision.lean` |
| Section 6 quantifier equivalence (`main.tex:370–373`) | `isLive_of_isReachable_step_isLive`, `isSplitPoint_iff_reachable` | `Defs.lean`, `Specialization.lean` |
| Theorem 3 (`thm:specialization`, `main.tex:375–379`) | `IsUseful`, `IsSplitPoint`, `specialization_length_one` | `Specialization.lean` |
| Corollary 1 (`cor:strictness`, `main.tex:451–457`) | `not_certifiedSplitWindow_of_occurring_not_isSplitPoint`, `nonvacuous_strictness_length_two`, `modelCertifies_singleton_iff_isCertifiedSplitWindow_of_occurring` | `Specialization.lean` |
| Vacuous certificate `{"0", "00", "01"}` (`main.tex:142–146`) | `vacuousDFA_modelCertifies`, `vacuousDFA_certified_not_witnessed` | `Witnesses.lean` |
| Boundary vs. covering-origin separation (`main.tex:159–161`) | `sepDFA_offset_zero_is_boundary`, `sepDFA_not_certified_ab` | `Witnesses.lean` |
| Refuted restart-on-failure predecessor (`main.tex:204–213`) | `predDFA_predecessor_refuted`, `predDFA_repaired_witnessed_one` | `Witnesses.lean` |
| Freshness & saturated-state unanimity (`main.tex:299–301, 331–335`) | `aPlusBDFA_freshness_necessary`, `aPlusBDFA_saturated_still_certifies` | `Witnesses.lean` |
| Strictness witnesses 1 & 2 (`main.tex:432–447`) | `strictTwoDFA_witness_one`, `strictThreeDFA_witness_two` | `StrictnessWitnesses.lean` |
| Occurrence necessity & rename exclusion (`main.tex:307–309, 454–456`) | `singleADFA_vacuous_refusal`, `singleADFA_rename_excludes_before` | `StrictnessWitnesses.lean` |
| Negative row `a+` (3 retained keys, `main.tex:519–521, 543`) | `aPlusDFA_bfs_exhausted_three_keys` | `StrictnessWitnesses.lean` |
| Reset-word non-equivalence (`main.tex:600–604`) | `abSingleDFA_certified_empty_action`, `bStarADFA_rank_one_not_certified` | `StrictnessWitnesses.lean` |
| 256-byte no-byte-certifies rescue witness | `byteRescueDFA_no_single_byte_rescued_at_two` | `StrictnessWitnesses.lean` |

## Formalization Notes

- **Canonical DFA carrier and partial transitions**: Token DFAs are modeled using Mathlib's total
  `DFA α σ` (`Mathlib.Computability.DFA`). Any partial DFA is canonically represented by adjoining
  a non-accepting dead sink state; because dead states are not co-accessible to acceptance, the
  live subautomaton $A^+$ (`IsLive M`), re-entrancy (`IsReentrant M`), and maximal-munch
  tokenization semantics (`IsMaximalMunchTokenization M`) coincide identically with the partial-DFA
  formulation.
- **Alphabet and universe generality**: Core definitions and theorems are proved polymorphically
  over arbitrary alphabets `α : Type u` and state spaces `σ : Type v`, generalizing both the
  256-byte alphabet (`Fin 256`, explicitly specialized in `bfsSearch_byte_bounds` and
  `byteRescueDFA_no_single_byte_rescued_at_two`) and the small alphabets used in the paper's
  analytical witnesses.
- **Self-contained length-one necessity proof**: The proof of Corollary 1 (`cor:strictness`,
  `main.tex:459–464`) invokes the length-one necessity theorem of arXiv:2608.03473; here we prove
  that necessity theorem directly from first principles (`not_certifiedSplitWindow_of_occurring_not_isSplitPoint`)
  under standard Lean axioms by constructing a single-token accepted word placing $b$ strictly
  inside a token whenever $b$ is useful yet fails `IsSplitPoint`.
- **Empirical software evaluation (Section 9)**: The random-grammar sweep (400 grammars), named
  C-like/JSON lexer probes in Table 1, and 1,079,392 rewind-stress runs are empirical artifacts of
  the external `munch` software probe rather than mathematical theorems and are not formalized as
  theorems; the mathematical negative row `a+` (exhausting BFS with exactly 3 retained keys) and
  every analytical witness and counterexample in the paper are formally proved.
