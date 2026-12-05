# DateSAT: A Framework for Solving Date and Period Constraints (`arXiv:2605.25180`)

Lean 4 (`v4.36.0`) formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of all definitions, properties, theorems, and corollaries in *DateSAT: A Framework for Solving Date and Period Constraints* (`arXiv:2605.25180`).

## Source & Attribution

- **Title**: *DateSAT: A Framework for Solving Date and Period Constraints*
- **Author(s)**: Leyi Cui, Shrey Tiwari, Rohan Padhye
- **Copyright**: Copyright © 2026 Leyi Cui, Shrey Tiwari, Rohan Padhye (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.25180 (`arXiv:2605.25180`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers Sections 3–4 and Appendix A of `arXiv:2605.25180` unconditionally under standard Lean axioms:

- **Date and Period Semantics (Section 3.1):** Proleptic Gregorian dates `Date`, lexicographic total ordering, calendar periods `Period` as an additive `ℤ`-module, the seven small-step rules of Figure 3 (`Step`, `MultiStep`), the order isomorphism `dateOrderIsoEpoch : Date ≃o ℤ` relative to March 1, 2000, Theorem 1 (Normalization and Well-Formedness), Properties 1–3 (Monotonicity, Non-commutativity, Non-associativity), and equivalence with one-day-at-a-time Naive stepping.
- **Constraint Languages, Bounding, and Computable Decidability (Sections 3.2–3.3, Appendix A):** Full `DateSAT` syntax and semantics (`Constraint`, `DateSAT.Satisfiable`), bounded instances `boundConstraint` (`DateSAT^[lb, ub]`), restricted core `DateSAT#` (`SharpConstraint`), equisatisfiable desugaring (`desugarConstraint_equisat`), the target SMT theory `𝒯_LIA` (quantifier-free linear integer arithmetic extended with Euclidean division/modulo by positive constants and `ITE`), and a computable decision procedure (`decidableDateSAT`, `decideDateSAT`) built via `Matrix.exists_int_mulVec_le_abs_le` from `CslibFrontier.Foundations.LinearAlgebra.Matrix.IntegerSolution`.
- **SMT Encodings and Equivalence Proofs (Section 4):** Explicit `𝒯_LIA` encoders for the Naive, Epoch-based, Hybrid (with concrete encoder-level validity flags and lazy synchronization), and Alpha-Beta strategies, Definition 7 (`eval`), Theorems 3–5 (evaluation equivalence to Naive), Corollaries 1–3 (model-level and `𝒯_LIA`-formula-level equisatisfiability), plus the Alpha-Beta-Table lookup tables (`dim48`, `dbm48`) and verified witnesses for the paper's motivating examples.

Empirical benchmark curation and Z3 solver timing experiments in Sections 5–6 and Appendix B (`DateSATBench`) are experimental evaluations rather than mathematical claims and are outside the formalization scope.

## Modules

- `Papers/arxiv_2605_25180.lean` — Top-level umbrella re-exporting all submodules.
- `Papers/arxiv_2605_25180/DatePeriod.lean` — Dates, periods, Figure 3 small-step semantics, epoch bijection, Theorem 1, Properties 1–3, and Naive day-stepping equivalence.
- `Papers/arxiv_2605_25180/QF_LIA.lean` — Target theory `𝒯_LIA` (`LIATerm`, `LIAFormula`, `LIASatisfiable`) and computable decidability `decidableLIASatisfiable`.
- `Papers/arxiv_2605_25180/Syntax.lean` — Full `DateSAT` grammar, bounded instances, `DateSAT#` core language, and Definitions 5–6 (`WellFormed`, `Closed`).
- `Papers/arxiv_2605_25180/Desugar.lean` — Equisatisfiable desugaring from full `DateSAT` to well-formed `DateSAT#` (`desugarConstraint_wellFormed`, `desugarConstraint_equisat`).
- `Papers/arxiv_2605_25180/Encodings.lean` — `𝒯_LIA` compilers for Naive, Epoch-based, Hybrid, and Alpha-Beta encodings, Definition 7 (`eval`), and Alpha-Beta-Table lookup tables.
- `Papers/arxiv_2605_25180/Equivalence.lean` — Theorems 2–5, Corollaries 1–3, `𝒯_LIA`-level equisatisfiability, motivating-example witnesses, and formalization-note counterexamples.

## Main Results

All declarations below live in `namespace Papers.arxiv_2605_25180`.

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Definition 1: Date (`def:date`, L354–358) | `daysInMonth`, `RawDate`, `ValidDate`, `Date` |
| Definition 2: Date Comparison (`def:date-comparison`, L360–369) | `instLinearOrderDate`, `Date.le_iff`, `Date.lt_iff` |
| Definition 3: Period (`def:period`, L371–378) | `Period`, `instAddCommGroupPeriod`, `instModuleIntPeriod` |
| Definition 4 & Fig. 3: Date and Period Addition (`def:date-period-add`, L380–423) | `ArithExpr`, `Step`, `MultiStep`, `addPeriod` |
| Theorem 1: Normalization and Well-Formedness (`thm:normalization`, L432–435) | `normalization_and_well_formedness`, `multiStep_addPeriod_iff` |
| Property 1: Monotonicity (L438–442) | `addPeriod_mono`, `addPeriod_not_strictMono` |
| Property 2: Non-commutativity (L444–448) | `addPeriod_not_comm` |
| Property 3: Non-associativity (L450–455) | `addPeriod_not_assoc` |
| Theorem 2: Decidability (L544–546) | `decidableDateSAT`, `decideDateSAT_eq_true_iff`, `decidableSharpSatBy`, `decidableDateSATBounded` |
| Section 3.3: Bounded Instances (`sec:bounding`, L550–555) | `dateSubexprs`, `boundConstraint`, `defaultLB`, `defaultUB` |
| Definition 5: Well-formedness of `DateSAT#` (L654–656) | `SharpConstraint.WellFormed` |
| Definition 6: Closed `DateSAT#` constraints (L659–661) | `Val`, `Env`, `SharpConstraint.Closed` |
| Definition 7: Evaluation (L663–665) | `EncodingStrategy`, `encode`, `envToLIA`, `eval` |
| Theorem 3: Equivalence of Epoch-based encoding (`thm:eq-epoch`, L670–673) | `eq_epoch` |
| Theorem 4: Equivalence of Hybrid encoding (`thm:eq-hybrid`, L676–679) | `eq_hybrid` |
| Theorem 5: Equivalence of Alpha-Beta encoding (`thm:eq-ab`, L682–685) | `eq_alphaBeta` |
| Corollary 1: Equisatisfiability of Epoch-based encoding (L687–689) | `equisat_epoch`, `lia_equisat_epoch` |
| Corollary 2: Equisatisfiability of Hybrid encoding (L692–694) | `equisat_hybrid`, `lia_equisat_hybrid` |
| Corollary 3: Equisatisfiability of Alpha-Beta encoding (L697–699) | `equisat_alphaBeta`, `lia_equisat_alphaBeta` |
| Motivating & running examples (L236–249, L316, L342, L565) | `birthday_puzzle_sat`, `refactoring_counterexample_sat`, `legal_irc338g_sat`, `running_example_all_encodings_witness` |

## Formalization Notes

1. **Zero-indexed day clamping in the Alpha-Beta encoding (`main.tex:633`, `arXiv:2605.25180`):**
   Section 4.4 defines the Alpha-Beta day component `a_{βΔ}` as zero-indexed (`0 ≤ a_{βΔ} < dim(a_{αΔ})`, `main.tex:629, 634`), while the prose equation in Step 1 (`main.tex:633`) writes `a''_{βΔ} = min(a_{βΔ}, dim(a''_{αΔ}))`. Under the literal unshifted upper bound `dim(a''_{αΔ})`, adding `Period(0, 1, 0)` to `|2020, 1, 31|` (`(238, 30)`) produces intermediate `(239, 29)`, which lies outside `[0, 29)` and rolls over to `|2020, 3, 1|` instead of `|2020, 2, 29|` (verified by `Papers.arxiv_2605_25180.alphaBeta_literal_clamp_counterexample`). The formalization uses the zero-indexed clamp `min(a_{βΔ}, dim(a''_{αΔ}) - 1)` in `alphaBetaAddPeriod` and `alphaBetaAddPeriodTerm`, under which Theorem 5 (`Papers.arxiv_2605_25180.eq_alphaBeta`) and Corollary 3 (`Papers.arxiv_2605_25180.equisat_alphaBeta`) hold unconditionally.
2. **Alpha-Beta-Table prose formulas and February 2100 boundary (`main.tex:641, 645-646`, `arXiv:2605.25180`):**
   Section 4.5 (which is not among the encodings covered by Theorems 3–5 in Section 4.6) presents two table-based optimizations for the bounded window `[|1900, 3, 1|, |2100, 2, 28|]`:
   - In the prose equation `a_Δ = DBM_48[a_{αΔ} mod 48] + a_{βΔ}` (`main.tex:646`), the 4-year cycle multiple `1461 * (a_{αΔ} div 48)` is omitted (yielding `0` rather than `1461` on `|2004, 3, 1|`; verified by `Papers.arxiv_2605_25180.alphaBetaTable_literal_epoch_counterexample`). Including that term (`alphaBetaTableToEpoch`) restores exact agreement with `alphaBetaToEpoch` over the full window `[|1900, 3, 1|, |2100, 2, 28|]` (`Papers.arxiv_2605_25180.alphaBetaTableToEpoch_eq_alphaBetaToEpoch`).
   - At the final month of the default window (`|2100, 2, 1|`–`|2100, 2, 28|`, `α = 1199`), `1199 mod 48 = 47` indexes February of a leap year (`DIM_48[47] = 29`), whereas 2100 is a non-leap century year with 28 days (`Papers.arxiv_2605_25180.alphaBetaTable_feb2100_counterexample`). Over March 1900 through January 2100 (`-1200 ≤ α ≤ 1198`), `DIM_48[α mod 48]` agrees identically with `dimAlpha α` (`Papers.arxiv_2605_25180.dim48_eq_dimAlpha_of_bounds`).
