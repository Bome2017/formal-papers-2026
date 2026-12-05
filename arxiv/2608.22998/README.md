# Nonstandard Axiomatic Semantics (`arXiv:2608.22998`)

Lean 4 (`v4.36.0`) formalization of Patrick Cousot, *Nonstandard Axiomatic Semantics* (`arXiv:2608.22998`, 2026), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Nonstandard Axiomatic Semantics*
- **Author(s)**: Patrick Cousot
- **Copyright**: Copyright © 2026 Patrick Cousot (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.22998 (`arXiv:2608.22998`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live in `namespace Papers.arxiv_2608_22998` and are re-exported by `Papers/arxiv_2608_22998.lean`. Upstream Mathlib structures (`OrderHom.lfp`/`gfp`, `GaloisConnection`, `FirstOrder.Language.Theory.exists_large_model_of_infinite_model`, `Ordinal`, `Prod.Lex`, `WellFounded`, `Function.update`) are reused directly. The imperative language syntax uses `Stmt.loop` in place of the Lean keyword `while`, with explicit program-point labels and a structural well-labeledness predicate `Stmt.WellLabeled` matching the distinct-label convention of Section 2 (`main.tex:32-34`).

| Module | Source sections | Main contents |
| :--- | :--- | :--- |
| `Defs.lean` | §2 (`main.tex:28-59`) | Syntax `Stmt`, `WellLabeled`, `FinTrace`/`InfTrace`/`StdTrace`, `semFin`, `semInf`, `semStd`, `whileFinStep_lfp_eq_gfp`, `CompSet` computational ordering `⊑`, `whileCompStep_lfp_eq_semStd` |
| `HoareLogic.lean` | §3, §4, Remark 1, §14 (`main.tex:61-101, 366-369`) | `HoareDerivable` with infinitary union/intersection rules, Galois connection `(alphaStd, gammaStd)`, soundness & completeness (`hoareDerivable_iff_mem_alphaStd`), Remark 1 (`remark1Loop`), abstract Hoare logic infimum/join results |
| `NonstandardArithmetic.lean` | §5, §9, §15 (`main.tex:103-132, 280, 370-371`) | `PeanoModel`, recurrence ↔ infinite descent, Skolem model `ℕ ⊕ ℤ`, Dedekind categoricity, Park fixpoint induction, first-order elementary nonstandard model existence, `ω` has no predecessor |
| `NonstandardDomains.lean` | §6 (`main.tex:133-161`) | Linearly ordered domains `NatPlus δ` (`ℕ^{+δ}`), `NatMinus δ` (`ℕ^{-δ}`), `NatBidir δ δ'` (`ℕ^{-δ+δ'}`), `NatPM δ` (`ℕ^{±δ}`), order isomorphisms, gluing, `BackSeq`/`BiSeq` |
| `NonstandardTraces.lean` | §7 (`main.tex:163-235`) | Literal operators `BMinusLit`/`FPlusLit` + counterexamples, repaired coinductive `semBack`/`semFwd`/`semBidir`/`semNonstd`, `semFwd_zero_iff_semInf`, `semBack_wellLabeled_suffix`, `whileTrueSkip` |
| `Ambiguity.lean` | §8, §9, §6 (`main.tex:236-285, 138-142`) | Literal `alphaNonstdLit` + counterexample, repaired `alphaNonstd`, Theorem 1 (`nonstdHoareTheory_eq_standardHoareTheory`), Example 1 (`example1Loop`), Example 2 (`example2Loop`), reviewer's Skolem-trace example (`reviewerLoop`) |
| `Standardisation.lean` | §10, §11, §12, §15 (`main.tex:287-379`) | Turing–Floyd termination, Knuth rule soundness & incompleteness, strongest-invariant remark, forward & backward ordinal standardisation obligations, transfinite ordinal exclusion, automatic satisfaction in standard Hoare logic, `joint_nonvacuity_witness` |

## Result Coverage (1:1 Map to `main.tex`)

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2608_22998` |
| :--- | :--- |
| §2 Standard trace semantics (`eq:def:Bast`, `eq:def:Foo`, `main.tex:28-59`) | `Stmt`, `Stmt.WellLabeled`, `semFin`, `semInf`, `semStd`, `whileFinStep_lfp_eq_gfp`, `CompSet`, `whileCompStep_lfp_eq_semStd` |
| §3–§4 Extensional Hoare logic & Galois connection (`def:standard:Hoare:logic:theory`, `main.tex:61-101`) | `HoareDerivable`, `HoareDerivable.iUnion`, `HoareDerivable.iInter`, `alphaStd`, `gammaStd`, `galoisConnection_alphaStd_gammaStd`, `standardHoareTheory`, `hoareDerivable_sound`, `hoareDerivable_complete`, `hoareDerivable_iff_mem_alphaStd` |
| Remark 1 (`main.tex:86-88`) | `semInf_loop_invariant_at_loopHead`, `remark1Loop`, `remark1_hoareDerivable`, `remark1Trace_mem_semInf`, `remark1_loop_invariant` |
| §5 Peano, Skolem, Dedekind, Park (`main.tex:103-132`) | `PeanoModel`, `satisfiesRecurrence_iff_infiniteDescent`, `skolemModel`, `skolemModel_not_satisfiesRecurrence`, `skolemModel_not_iso_nat`, `dedekind_categoricity`, `nat_erase_not_peano_closed`, `park_fixpoint_induction_iff`, `eq_natLfp_iff_closed_and_recurrence` |
| §6 Nonstandard trace domains & reviewer's example (`main.tex:133-161`) | `NatPlus`, `NatMinus`, `NatBidir`, `NatPM`, `NatPlus.orderIsoNat`, `NatPlus.peanoIsoSkolem`, `NatMinus.orderIsoDualNatPlus`, `NatBidir.glue`, `reviewerLoop`, `reviewerNonstdTrace_spec` |
| §7 Nonstandard trace semantics & `while true do skip` (`eq:def:B-delta`, `eq:def:F+delta`, `main.tex:163-235`) | `semBack`, `semFwd`, `semBidir`, `semNonstd`, `semFwd_zero_iff_semInf`, `semBack_wellLabeled_suffix`, `whileTrueSkip_semNonstd_eq`, `whileTrueSkip_fwd_bidir_nonempty` (plus literal counterexamples below) |
| §8–§9 Nonstandard Hoare theory & Theorem 1 (`def:nonstandard:Hoare:logic:theory`, `th:same:theories`, `main.tex:236-263`) | `alphaNonstd`, `nonstdHoareTheory`, `alphaNonstd_semNonstd_eq_alphaStd_semStd`, `nonstdHoareTheory_eq_standardHoareTheory` (plus literal counterexample below) |
| §9 Example 1 & first-order compactness (`main.tex:265-281`) | `example1Loop`, `example1FinTraceNeg_mem_semFin`, `example1FinTraceNonneg_mem_semFin`, `example1Loop_semInf_empty`, `example1_hoare_interval`, `example1_hoare_nonneg`, `example1_hoare_nonpos`, `example1BackTrace_mem_semBack`, `example1_ambiguity`, `exists_nonstandard_elementary_model_nat` |
| §9 Example 2 (`main.tex:282-285`) | `example2Loop`, `example2Loop_semFin_empty`, `example2InfTrace_mem_semInf`, `example2BidirTrace_mem_semBidir`, `example2_ambiguity` |
| §10 Turing–Floyd & Knuth termination (`eq:Knuth:rule`, `main.tex:287-301`) | `turing_floyd_termination`, `knuth_rule_sound`, `knuth_incompleteness_unbounded_nondet` |
| §11 Opening remark on strongest invariant (`main.tex:307`) | `strongest_invariant_not_excluding_nonstd_fwd` |
| §11.1 Forward ordinal standardisation (`eq:no:nonstandard:forward:traces`, `main.tex:323-339`) | `ForwardOrdinalObligation`, `no_step_incrementing_ordinal_of_pos`, `no_monotone_lt_omega0_of_pos`, `forwardOrdinalObligation_iff_zero`, `standard_forward_counter_sup` |
| §11.2 Backward & bidirectional ordinal standardisation (`eq:no:nonstandard:backward:traces`, `main.tex:341-354`) | `BackwardOrdinalObligation`, `no_backward_nonstd_ordinal_of_pos`, `no_backward_std_ordinal_bounded`, `backwardOrdinalObligation_impossible`, `bidir_backward_obligation_impossible`, `FiniteBackwardObligation`, `finite_trace_backward_obligation_satisfied` |
| §12 Standard Hoare logics (`sec:StandardHoareLogics`, `main.tex:356-362, 376`) | `standard_hoare_obligations_automatic` |
| §14 Abstract Hoare logics (`main.tex:366-369`) | `AbstractHoareValid`, `abstractHoare_inf_of_galoisConnection`, `abstractHoare_inf_counterexample`, `abstractHoare_join_counterexample` |
| §15 Related work on ordinal-indexed traces (`main.tex:370-371`) | `ordinal_omega0_no_pred`, `no_transfinite_ordinal_counter` |

## Formalization Notes

Three equations in the compiled source (`arXiv:2608.22998`) do not literally satisfy the properties stated in the surrounding prose and Theorem 1; in each case, we formalize both a counterexample to the literal equation under standard Lean axioms and a sharp repair matching the paper's prose, and prove Theorem 1 and all downstream results on the repaired definitions:

1. **Disjunction vs. conjunction in `\tilde{α}_S(T)` (`main.tex:241-247`, `arXiv:2608.22998`)**:
   In the displayed definition of `\tilde{α}_S(T)` (`main.tex:244`), the finite-trace clause and the backward-nonstandard-trace clause are joined by `∨` rather than `∧`. Whenever a terminating statement has no backward nonstandard traces (`⟦S⟧^{-δ} = ∅`, e.g., `while false do skip`), the second disjunct holds vacuously for every `P, Q`, placing `{Set.univ} S {∅}` in the literal nonstandard Hoare theory while it is absent from `ℋ(ℒ)`.
   - Counterexample: `Papers.arxiv_2608_22998.nonstdHoareTheoryLit_ne_standardHoareTheory` (refuting `\tilde{ℋ}^{lit}(ℒ) = ℋ(ℒ)` for all `δ, δ' : ℕ`).
   - Sharp repair: `Papers.arxiv_2608_22998.alphaNonstd` replaces `∨` with `∧`, matching the explanatory prose at `main.tex:248-249`, and restores Theorem 1 (`Papers.arxiv_2608_22998.nonstdHoareTheory_eq_standardHoareTheory`).

2. **One-step stabilization of literal `B^{-δ}` (`eq:def:B-delta`, `main.tex:177-188`) and `F^{+δ}` (`eq:def:F+delta`, `main.tex:208-219, 232`, `arXiv:2608.22998`)**:
   In both displayed loop transformers, the recursion variable `X` appears only as the ambient set `τ ∈ Seed^{±δ}⟦S⟧ X` rather than on shifted subtraces, so each transformer acts as intersection with a fixed set and its greatest fixpoint stabilizes after one step (`BMinusLit_gfp_eq_one_step`, `FPlusLit_gfp_eq_one_step`). Consequently:
   - On `while x < 0 do x := x + 1` with `δ = 0`, `gfp BMinusLit` contains a trace whose states prior to the final iteration are unconstrained (`x = 42` at loop head), refuting the backward-suffix property used in the proof of Theorem 1 (`main.tex:190-195, 260-262`). Counterexample: `Papers.arxiv_2608_22998.BMinusLit_refutes_suffix_property`.
   - On `while true do skip` with `δ = 0`, `gfp FPlusLit` contains a trace whose states after the first iteration are arbitrary garbage states `(2, ())`, refuting the literal claim `gfp F^{+0}⟦S⟧ = gfp F^∞⟦S⟧` (`main.tex:219, 232`). Counterexample: `Papers.arxiv_2608_22998.FPlusLit_zero_ne_semInf`.
   - Sharp repair: `Papers.arxiv_2608_22998.whileBackLoop`, `whileBiInfStep`, `semBack`, and `semFwd` enforce recursive shift-closure matching the iterative prose at `main.tex:190-195, 218-219`, restoring both `Papers.arxiv_2608_22998.semFwd_zero_iff_semInf` (`⟦S⟧^{+0} = ⟦S⟧^∞`) and `Papers.arxiv_2608_22998.semBack_wellLabeled_suffix`.

3. **Gluing domain for `⟦S⟧^{-δ+δ'}` (`main.tex:224-227`, `arXiv:2608.22998`)**:
   The displayed gluing `σ⟨ℓ, ρ⟩ ∈ gfp B^{-δ}⟦S⟧` with `⟨ℓ, ρ⟩σ' ∈ gfp F^{+δ'}⟦S⟧` requires the first component to end at the loop-entry label `ℓ`, whereas terminating traces in `⟦S⟧^{-δ}` end at the exit label `ℓ'' ≠ ℓ` (making the literal gluing empty on any terminating backward trace set and empty on `while true do skip` where `⟦S⟧^{-δ} = ∅`, contrary to `main.tex:234` and Example 2 at `main.tex:283`).
   - Counterexample: `Papers.arxiv_2608_22998.semBidirLit_empty_of_terminating`.
   - Sharp repair: `Papers.arxiv_2608_22998.semBidir` glues non-terminating backward loop prefixes (`Papers.arxiv_2608_22998.semBackLoop`, ending at `⟨ℓ, ρ⟩`) with `semFwd`, restoring `Papers.arxiv_2608_22998.whileTrueSkip_semNonstd_eq`, `whileTrueSkip_fwd_bidir_nonempty`, and `example2BidirTrace_mem_semBidir`.
