# Formalization of *BARReL: a modern backend for Atelier B in Lean* (`arXiv:2606.20121`)

Lean 4 formalization of the mathematical embedding, well-definedness (WD) theory, builtins
library results, `DerivFalse` soundness example, and three-level `MinSearch` refinement case study
from Ghilain Bergeron and Vincent Trélat, *BARReL: a modern backend for Atelier B in Lean*
(`arXiv:2606.20121`). All theorems are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *BARReL: a modern backend for Atelier B in Lean*
- **Author(s)**: Ghilain Bergeron, Vincent Trélat
- **Copyright**: Copyright © 2026 Ghilain Bergeron and Vincent Trélat (`\Copyright{Ghilain Bergeron and Vincent Tr\'elat}`)
- **Source**: https://arxiv.org/abs/2606.20121 (`arXiv:2606.20121`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Structure

This formalization covers the mathematical content of the source paper (`main.tex`,
Sections 3, 4, and 5, plus Table 2); tool-engineering implementation metrics and Atelier B
external binary invocation (`bxml`/`pog`) are outside the scope of mathematical theorems.

| Module | Summary |
| :--- | :--- |
| `Papers/arxiv_2606_20121/Defs.lean` | B basic sets (`INTEGER`, `NATURAL`, `NATURAL1`, `BOOL`, `lo..hi`, `FIN`, `FIN₁`), relational and function spaces over Mathlib's `SetRel` (`⟷`, `⇸`, `⟶`, `⤔`, `↣`, `⤀`, `↠`, `⤖`, `◁`, `⩤`, `▷`, `⩥`, overriding, identity, λ-abstraction, sequences), and dependent-type partial operators (`MinWD`/`bMin`, `MaxWD`/`bMax`, `AppWD`/`bApp`, `CardWD`/`bCard`, `SizeWD`/`bSize`). |
| `Papers/arxiv_2606_20121/Builtins.lean` | B relational and functional-relation laws, Listings 3–4 extrema/interval lemmas, Atelier B integer WD equivalences (`minWD_iff_atelierB_WD`, `maxWD_iff_atelierB_WD`), prose-clarification counterexamples, Section 3.3 WD-extraction example, and Section 5 `DerivFalse` soundness results. |
| `Papers/arxiv_2606_20121/MinSearch.lean` | Three-level B refinement chain `MinSearch` → `MinSearch_r1` → `MinSearch_r2`, all invariant/refinement/WD obligations, formal forward simulations via `Cslib.LTS.IsSimulation`, composed trace simulation, termination with `min(S)`, and non-degenerate witnesses. |
| `Papers/arxiv_2606_20121.lean` | Top-level re-export module. |

## Source-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2606_20121`.

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Listing 1 (`main.tex:667-683`) & Table 2 (`main.tex:1136-1165`) | `rels`, `pfun`, `tfun`, `pinj`, `injTFun`, `psurj`, `tsurj`, `bij`, `domRestr`, `domSubtr`, `ranRestr`, `ranSubtr`, `override`, `idRel`, `lambdaRel`, `bSeq` |
| Prose theorem (`main.tex:685`): `dom(f) = A` for `f ∈ A ⟶ B` | `dom_eq_of_mem_tfun` |
| Remark (`main.tex:709-712`): `min.WD_iff_AtelierB_WD`, `max.WD_iff_AtelierB_WD` | `minWD_iff_atelierB_WD`, `maxWD_iff_atelierB_WD` |
| Listing 2 (`main.tex:725-740`): `min.WD`, `min`, `app.WD`, `app` (+ `max`, `card`, `size`) | `MinWD`, `bMin`, `MaxWD`, `bMax`, `AppWD`, `bApp`, `CardWD`, `bCard`, `SizeWD`, `bSize` |
| Example (`main.tex:759-788`): non-positive finite set minimum | `example_min_nonpos` |
| Listing 3 (`main.tex:825-835`): `min.WD_singleton`, `min.WD_of_finite`, `min.WD_interval` | `minWD_singleton`, `minWD_of_finite`, `minWD_interval` |
| Listing 4 (`main.tex:839-848`): `interval.FIN₁_mem`, `min.of_singleton`, `interval.min_eq` | `interval_mem_fin1`, `bMin_singleton`, `bMin_interval` |
| Section 4.1 (`main.tex:883-950`), Listings 5 & 6 | `MinSearchState`, `MinSearchInv`, `minSearchInit`, `minSearchStep`, `minSearchLTS`, `minSearch_init_nonempty`, `minSearch_init_inv`, `minSearch_step_done_union_mem_fin1`, `minSearch_step_wd`, `minSearch_step_min_mem`, `minSearch_step_inv`, `minSearch_step_progress`, `minSearch_searchMin_correct` |
| Section 4.2 (`main.tex:951-967`), Listing 7 | `minSearchR1Step`, `minSearchR1LTS`, `minSearchR1Glue`, `minSearchR1_step_witness_fin1`, `minSearchR1_step_union_singleton_fin1`, `minSearchR1_step_wd`, `minSearchR1_step_min_lt`, `minSearchR1_step_min_ge`, `minSearchR1_step_inv`, `minSearchR1_step_simulates`, `minSearchR1_isSimulation` |
| Section 4.3 (`main.tex:968-1019`), Listing 8 | `MinSearchR2Props`, `MinSearchR2State`, `MinSearchR2Inv`, `minSearchR2Init`, `minSearchR2Step`, `minSearchR2LTS`, `minSearchR2Glue`, `exists_minSearchR2Props`, `minSearchR2_init_wd`, `minSearchR2_init_simulates`, `minSearchR2_done_eq_iff`, `minSearchR2_step_guard_iff`, `minSearchR2_searchMin_correct`, `minSearchR2_step_wd`, `minSearchR2_next_mem_sdiff`, `minSearchR2_image_succ`, `minSearchR2_step_simulates`, `minSearchR2_isSimulation_r1` |
| Section 4.4 (`main.tex:1020-1077`): end-to-end refinement & witnesses | `minSearchR2_isSimulation_abstract`, `minSearchR2_trace_simulates_abstract`, `minSearchR2_terminates_with_min`, `nonvacuity_minSearch_chain`, `nonvacuity_partial_operators` |
| Section 5 (`main.tex:1084-1100`): `DerivFalse` and `min(∅)` | `derivFalse_unprovable`, `not_minWD_empty` |

## Upstream Libraries Used

- `Mathlib.Basic.Rel`: `SetRel`, `SetRel.dom`, `SetRel.cod`, `SetRel.image`, `SetRel.inv`, `SetRel.comp`, `SetRel.id`.
- `Mathlib.Data.Set.Card`, `Mathlib.Data.Int.Interval`, `Mathlib.Order.Int.LeastGreatest`, `Mathlib.Data.Finset.Max`, `Mathlib.Basic.Real.Basic`.
- `Cslib.Foundations.Semantics.LTS.Basic` & `Cslib.Foundations.Semantics.LTS.Simulation`: `Cslib.LTS`, `Cslib.LTS.MTr`, `Cslib.LTS.IsSimulation`, `Cslib.LTS.IsSimulation.comp`, `Cslib.LTS.IsSimulation.sim_trace`.

## Formalization Notes

1. **Partial-order generality of `MinWD` / `bMin` (`main.tex:707, 726-731, 827-844`)**: Listing 2 displays `[LinearOrder α]` on `min.WD` and `min`, whereas Remark (`main.tex:707`), Listing 3 (`min.WD_singleton`, `main.tex:827`), and Listing 4 (`min.of_singleton`, `main.tex:843`) use `[PartialOrder α]`. We define `MinWD` and `bMin` (and dually `MaxWD` and `bMax`) over `[PartialOrder α]`, which strictly generalizes `[LinearOrder α]` while reserving `[LinearOrder α]` for lemmas that require totality (`minWD_of_finite`, `minWD_union`, `bMin_union`).
2. **Informal prose clarification in Remark (`main.tex:706-707`, `arXiv:2606.20121`)**:
   - Immediately before the formal Lean statements at `main.tex:709-712`, the prose sentence at `main.tex:706` describes Atelier B's integer WD condition as requiring `S` to be "non-empty when intersected with `ℕ`" (for `min`) and "non-empty when intersected with `-ℕ`" (for `max`). As confirmed by the paper's own Lean code at `main.tex:709-712` (formalized as `Papers.arxiv_2606_20121.minWD_iff_atelierB_WD` and `Papers.arxiv_2606_20121.maxWD_iff_atelierB_WD`), the true condition is `S ≠ ∅ ∧ S ∩ (INTEGER \ NATURAL) ∈ FIN INTEGER` (resp. `S ≠ ∅ ∧ S ∩ NATURAL ∈ FIN INTEGER`). The prose paraphrase is refuted by `Papers.arxiv_2606_20121.not_minWD_iff_inter_natural_nonempty` (witness `S = {-1}`) and `Papers.arxiv_2606_20121.not_maxWD_iff_inter_nonpos_nonempty` (witness `S = {1}`).
   - Similarly, the prose at `main.tex:706-707` describes the real-number minimum condition as "non-empty and bounded below", whereas on `ℝ` a non-empty bounded-below set need not attain its minimum (refuted by `Papers.arxiv_2606_20121.not_minWD_Ioi_zero_real` on `Set.Ioi (0 : ℝ)`). Listing 2's formal predicate `MinWD` (`∃ x ∈ S, ∀ y ∈ S, x ≤ y`) accurately requires a least element in `S`, which is equivalent to non-emptiness plus boundedness below on `ℤ` (`Papers.arxiv_2606_20121.minWD_iff_nonempty_bddBelow_int`).
