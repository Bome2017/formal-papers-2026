# From Phase Semantics to Base-extension Semantics (and back)

Lean 4 formalization of Ekaterina Piotrovskaya, *From Phase Semantics to Base-extension Semantics (and back)* (`arXiv:2606.13855v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2606_13855`.

## Formalization Notes

The notes below record discrepancies identified while formalizing Ekaterina Piotrovskaya, *From Phase Semantics to Base-extension Semantics (and back)* (`arXiv:2606.13855v1`, `arxiv_main.tex`), together with compiling Lean counterexamples and the amended definitions used in the formalization.

### 1. Structural-Atom Preservation in Base Extensions

#### Source Location (`arXiv:2606.13855v1`)

- `arxiv_main.tex`, Section 2.3, Definition (Extensions), lines 347–349:
  `C ⊇ B` is defined by `At_C = At_B`, `Rule_C ⊇ Rule_B`, and `♭_C = ♭_B`, without requiring that `C` preserve the set of structural atoms of `B`.
- `arxiv_main.tex`, Section 2.3, Definition (Support), clauses `\label{eq:supp-bang}` and `\label{eq:supp-quest}`, lines 423–425:
  both exponential clauses quantify over multisets `S` that are structural in the outer base `B`.
- Affected statements in `arXiv:2606.13855v1`:
  - Appendix A, Lemma (Monotonicity, lines 933–935);
  - Appendix A, Lemma (`\label{lemma:notbang}`, lines 937–945);
  - Appendix A, Theorem (Soundness, lines 994–1028);
  - Section 3.1, Lemma (`\label{lmm:intersupport}`, lines 687–703) under the alternative inner-extension reading described below.

#### Note

1. **Literal reading (`S` structural in `B`, unrestricted `Rule_C ⊇ Rule_B`)**:
   Because an unrestricted extension `C ⊇ B` can add weakening and contraction rules for an atom that was not structural in `B`, `Struct(B)` can be a proper subset of `Struct(C)`. In the `(?φ)` clause, quantification over `S` structural in the base occurs in a negative position, so passing from `B` to `C` strengthens the condition on `(?φ)`. Consequently, monotonicity fails for `(?p)`, the reverse direction of `\label{lemma:notbang}` fails for `p^\bot`, and soundness fails for the classical linear logic theorem `?p ⊢_{LL} (!(p^\bot))^\bot`.
   - Specifically, consider the 3-atom base `B` over `{p, q, ⊥}` (`ErrataAtom`) closed under `Ax`, `Subs`, and the single rule `(∅; p ⊢ ⊥) / (∅ ⊢ ⊥)`, and its extension `C` adding weakening and contraction rules for `q` together with `p, q ⊢ ⊥`. In `B`, no atom is structural (`Struct(B) = {∅}`), so `⊩_B^∅ ?p` holds, whereas in `C`, `q` is structural and `p ⊩_C^{q} ⊥` while `q ⊬_C ⊥`, so `⊩_C^∅ ?p` fails. Moreover, `⊩_B^∅ (!(p^\bot))^\bot` fails (witnessed at `C` with multiset `{q}`), giving a counterexample to both `\label{lemma:notbang}` and soundness of `?p ⊢_{LL} (!(p^\bot))^\bot`.

2. **Inner-extension alternative (`S` structural in `C`, unrestricted `Rule_C ⊇ Rule_B`)**:
   Replacing "structural in `B`" by "structural in `C`" in `\label{eq:supp-bang}` and `\label{eq:supp-quest}` restores monotonicity, but allows an unrestricted extension `C ⊇ P_𝔹` of a phase-induced base `P_𝔹` to make a non-exponential atom `a ∈ D_M` structural whenever `a ⊆ 1` and `a ⊆ a ⊗ a` even though `a` is not of the form `!b` (which occurs whenever the phase space's submonoid `J` is not maximal).
   - Specifically, take the phase space `(𝒫({false, true}), ∩, {false, true})` with `⊥ = {∅}` and trivial submonoid `J = {{false, true}}`, with valuation `v(()) = {∅, {false}}` (`powersetBoolTrivialJModel`), and let `a = {∅, {false}}` and `b = a^\bot = {∅, {true}}`. Then `⟦?b⟧ = 𝒫({false, true}) = 1` is supported by `∅` in `P_𝔹`, whereas extending `P_𝔹` by weakening and contraction for `a` preserves phase inclusion (since `a ⊆ 1` and `a ∩ a = a`) so `{a} ⊬_C ⊥` while `b ⊩_C^{a} ⊥`, giving a counterexample to `⊩_{P_𝔹}^∅ ?b` and hence `\label{lmm:intersupport}` (`?b ⊣⊢_{P_𝔹} ⟦?b⟧`).

#### Compiling Counterexamples (`Papers/arxiv_2606_13855/ErrataCounterexamples.lean`)

All counterexamples are formalized on genuine `Base` and `PhaseModel` carriers satisfying every standing assumption of `arXiv:2606.13855v1`:

- `Papers.arxiv_2606_13855.raw_monotonicity_counterexample`: refutes `\label{lemma:monotonicity}` under the literal extension and support definitions.
- `Papers.arxiv_2606_13855.raw_notbang_counterexample`: refutes `\label{lemma:notbang}` under the literal definitions.
- `Papers.arxiv_2606_13855.raw_soundness_counterexample`: refutes `\label{thm:soundness}` for `?p ⊢_{LL} (!(p^\bot))^\bot` under the literal definitions.
- `Papers.arxiv_2606_13855.variantA_intersupport_counterexample` and `Papers.arxiv_2606_13855.not_variantAIntersupported_quest_factB`: refute `\label{lmm:intersupport}` under the inner-extension alternative for non-maximal `J`.

#### Repair Used in the Formalization

In `Papers/arxiv_2606_13855/BaseExtension.lean`, `Base.IsExtension B C` adds the structural-atom preservation condition:

```lean
∀ p : Atom, C.IsStructural p ↔ B.IsStructural p
```

Equivalently, extensions of a base `B` may add new atomic rules as long as they do not promote previously non-structural atoms of `B` into structural atoms. With this condition in place, the paper's exponential support clauses, monotonicity (`Base.Supports.mono`), `\label{lemma:notbang}` (`Base.supports_perp_bang_iff`), soundness (`soundness`), completeness (`completeness`), phase-to-base intersupport (`PhaseModel.intersupported_toBase_evalBaseFormula`), base-to-phase validity (`Base.starInterp_eq_supportFact`), and both round-trip equivalence theorems (`PhaseModel.roundTrip_comp_eq_id`, `Base.roundTrip_intersupported`) all hold under standard Lean axioms.

## Source & Attribution

- **Title**: *From Phase Semantics to Base-extension Semantics (and back)*
- **Author(s)**: Ekaterina Piotrovskaya
- **Copyright**: `\Copyright{Ekaterina Piotrovskaya}`
- **Source**: https://arxiv.org/abs/2606.13855 (`arXiv:2606.13855v1`); arXiv cs.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This formalization covers all compiled definitions, propositions, lemmas, theorems, corollaries, concrete examples, and technical remarks of Sections 2–3 and Appendices A–B of `arXiv:2606.13855v1` under standard Lean axioms (zero `sorry`s, zero additional axioms, zero imported megatheorems).

One definitional adjustment relative to the literal text of `arXiv:2606.13855v1` is required: `Base.IsExtension` requires base extensions to preserve the set of structural atoms (`∀ p, C.IsStructural p ↔ B.IsStructural p`). Without this condition, monotonicity, the characterization of `(!φ)^\bot`, and soundness fail under the literal support clauses, while quantifying over structural atoms in the inner extension breaks intersupport in `P_𝔹` for phase models with non-maximal `J`. Both failure modes are documented and formally disproved on concrete bases in `## Formalization Notes` and `ErrataCounterexamples.lean`.

Classical phase spaces (`PhaseSpace`) are also connected directly to `LinearLogic.setLolli` and `LinearLogic.IntuitionisticPhaseSpace` from `PaperLib.Logic.LinearLogic.PhaseSpace` via `PhaseSpace.orth_eq_setLolli` and `PhaseSpace.toIntuitionisticPhaseSpace`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Main Formalized Content |
|:--- |:--- |:--- |
| Sec. 2.1–2.2 | `Papers/arxiv_2606_13855/PhaseSemantics.lean` | Classical linear logic formulas (`Formula`), phase spaces (`PhaseSpace`), facts (`PhaseSpace.Fact`), orthogonality properties (`prop:psproperties`), `(ℕ, +, 0)` with `⊥ = {1}` example, phase models (`PhaseModel`), interpretation, validity, definable facts, and bridge to `PaperLib.Logic.LinearLogic.PhaseSpace`. |
| Sec. 2.3 & App. A (lemmas) | `Papers/arxiv_2606_13855/BaseExtension.lean` | Two-zone atomic sequents (`Sequent`), rules (`Rule`), bases (`Base`), structural atoms (`Base.IsStructural`), structural-preserving extensions (`Base.IsExtension`), atomic derivability (`Base.Derives`), CSL-deadline example, support (`Base.Supports`, `Base.ContextSupports`) for MALL and exponentials (`!`, `?`), validity, intersupport, `lemma:phitobangphi`, monotonicity (`lemma:monotonicity`), `lemma:notbang`, `cor:notbang`, `lmm:raa`, and generic elimination lemmas (`lemma:generictensor`–`lemma:genericzero`). |
| Sec. 3.1 & App. B (Pt. 1) | `Papers/arxiv_2606_13855/PhaseToBase.lean` | Phase-to-base translation `PhaseModel.toBase` (`def:phasetobase`), maximal-`J` remark, formula/multiset evaluation `⟦-⟧` (`evalBaseFormula`, `evalMultiset`), structural atom characterization (`lmm:structatinb`), support-derivability equivalence (`lmm:deriveqsupport`), inclusion characterization (`lmm:inclusion`), and formula intersupport `φ ⊣⊢_{P_𝔹} ⟦φ⟧` (`lmm:intersupport`, all connectives and exponentials). |
| Sec. 3.1 (examples) | `Papers/arxiv_2606_13855/PhaseToBaseExamples.lean` | Concrete phase-to-base examples on `(ℕ, +, 0)` with `⊥ = {0, 1}` and `(𝒫({a, b}), ∩, {a, b})` with `⊥ = {∅}` under valuations `v₁` and `v₂`. |
| App. A (soundness) | `Papers/arxiv_2606_13855/Soundness.lean` | Classical linear logic natural deduction calculus `LLProvable` and base-extension soundness (`soundness_in_base`, `soundness`, `thm:soundness`). |
| App. A (completeness) | `Papers/arxiv_2606_13855/Completeness.lean` | Simulation base `simulationBase`, structural atom characterization (`lemma:struct`), completeness lemma (`lemma:completeness`), completeness theorem (`completeness`, `thm:completeness`), and soundness-completeness equivalence (`llProvable_iff_isValidInference`). |
| Sec. 3.2 & App. B (Pt. 2) | `Papers/arxiv_2606_13855/BaseToPhase.lean` | Base-to-phase translation `Base.toPhaseSpace` and `Base.toPhaseModel` (`def:basetophase`), `(-)^*` interpretation (`Base.starInterp`), support-fact characterization (`lmm:validphasespace`, all 12 cases), corollary for `A^v`, three-atom concrete example, and the `J = {∅}` remark. |
| Sec. 3.3 | `Papers/arxiv_2606_13855/Correspondence.lean` | Phase model morphisms (`PhaseModelMorphism`), round-trip isomorphism `g_P ∘ f_P = id` and `f_P ∘ g_P = id` (`PhaseModel.roundTrip_comp_eq_id`, `PhaseModel.roundTripEquiv`), base morphisms (`BaseMorphism`), `lmm:starissquarebracket`, `lmm:starissquarebracket2`, round-trip isomorphism up to intersupport (`Base.roundTrip_intersupported`), and concrete non-vacuity instantiations. |
| Formalization notes verification | `Papers/arxiv_2606_13855/ErrataCounterexamples.lean` | Compiling counterexamples on concrete bases disproving monotonicity, `lemma:notbang`, and soundness under the unpatched extension definition, and disproving `lmm:intersupport` under the inner-extension variant. |
| Umbrella | `Papers/arxiv_2606_13855.lean` | Re-exports all nine modules above. |

## Key Formalized Theorems

- **Soundness and Completeness of B-eS for Classical Linear Logic** (`Soundness.lean`, `Completeness.lean`):
  - `Papers.arxiv_2606_13855.soundness`: `LLProvable Γ φ → IsValidInference Γ φ`
  - `Papers.arxiv_2606_13855.completeness`: `IsValidInference Γ φ → LLProvable Γ φ`
  - `Papers.arxiv_2606_13855.llProvable_iff_isValidInference`: `LLProvable Γ φ ↔ IsValidInference Γ φ`
- **Phase-to-Base Translation Properties** (`PhaseToBase.lean`):
  - `Papers.arxiv_2606_13855.PhaseModel.isStructural_toBase_iff`
  - `Papers.arxiv_2606_13855.PhaseModel.supports_toBase_atom_iff`
  - `Papers.arxiv_2606_13855.PhaseModel.derives_toBase_iff_le`
  - `Papers.arxiv_2606_13855.PhaseModel.intersupported_toBase_evalBaseFormula`
- **Base-to-Phase Translation Properties** (`BaseToPhase.lean`):
  - `Papers.arxiv_2606_13855.Base.toPhaseModel_interp_eq_starInterp`
  - `Papers.arxiv_2606_13855.Base.starInterp_eq_supportFact`
  - `Papers.arxiv_2606_13855.Base.toPhaseModel_interp_eq_supportFact`
- **Bidirectional Round-Trip Equivalences** (`Correspondence.lean`):
  - `Papers.arxiv_2606_13855.PhaseModel.roundTrip_comp_eq_id` (`g_P ∘ f_P = id` and `f_P ∘ g_P = id`)
  - `Papers.arxiv_2606_13855.Base.roundTrip_intersupported` (`g_B(f_B(φ)) ⊣⊢_ℬ φ` and `f_B(g_B(ψ)) ⊣⊢_{(ℬ_ℙ)_𝔹} ψ`)

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2606_13855'
lake exe axioms --module 'Papers.arxiv_2606_13855'
```
