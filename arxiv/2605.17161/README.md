# Modular Constructive Lyndon Interpolation for Nondistributive Logics

Lean 4 formalization of **Andrea De Domenico, Giuseppe Greco, Alessandra Palmigiano, and Apostolos Tzimoulis**, *"Modular constructive Lyndon interpolation for nondistributive logics"* ([arXiv:2605.17161](https://arxiv.org/abs/2605.17161), `arXiv:2605.17161v1`).

## Source & Attribution

- **Title**: *Modular constructive Lyndon interpolation for nondistributive logics*
- **Author(s)**: Andrea De Domenico, Giuseppe Greco, Alessandra Palmigiano, Apostolos Tzimoulis
- **Copyright**: Copyright © 2026 Andrea De Domenico, Giuseppe Greco, Alessandra Palmigiano, Apostolos Tzimoulis
- **Source**: https://arxiv.org/abs/2605.17161 (`arXiv:2605.17161v1`); arXiv math.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Proposition 2.3 (`prop:type5`, `main.tex:620-622`, `arXiv:2605.17161v1`)**:
   The forward ALBA direction holds in full generality (`Papers.arxiv_2605_17161.proposition_2_3_analyticInductive_to_rules`, recalling `DisplayCalculus.analyticInductive_to_rules`). However, the literal unrestricted converse (*"every analytical structural rule is equivalent to an inductive LE-inequality"*) fails under Definition 2.2 (`AnalyticStructuralRule`, which permits $0$-ary connectives per `main.tex:562`): over the fully residuated signature `cexProp23Sig` with two $0$-ary constants $c \in \mathcal{F}$ and $d \in \mathcal{G}$, the $1$-premise analytic structural rule `ruleGroundPrem` ($(c \vdash d) / (\Pi_0 \vdash \Sigma_0)$, satisfying `AllPrimConcl`) holds vacuously on `Bool × Bool` ($c = (\top, \bot), d = (\bot, \bot)$) yet fails on its surjective homomorphic image `Bool` ($c = \bot, d = \bot$), so no LE-inequality (inductive or not) can be algebraically equivalent to `ruleGroundPrem` on all complete LE-algebras (`Papers.arxiv_2605_17161.counterexample_proposition_2_3_converse_ground_premise` in `Papers/arxiv_2605_17161/Proposition23.lean`).
   - **Sharp repair**: Under the Ackermann-solvability condition `IsAckermannSolvableRule r` (every premise displays a head metavariable not occurring in any premise body — automatically satisfied by all $0$-premise rules, all `IsSpecialRule` rules, and all `IsInterpolationSafeRule` rules), simultaneous Ackermann substitution yields an explicit `IsAnalyticInductive` LE-inequality algebraically equivalent to $r$ on all complete LE-algebras, both in $\mathcal{L}_{\mathrm{LE}}$ when premises and conclusion use primitive connectives (`proposition_2_3_converse_prim`, `proposition_2_3_converse_fullyResiduated`) and unconditionally in $\mathcal{L}_{\mathrm{LE}}^*$ (`proposition_2_3_converse_star`).

2. **Lemma 2.5 (`lem:four_possible_decompositions`, `main.tex:643`, `arXiv:2605.17161v1`)**:
   The literal claim in `main.tex:643` asserts that whenever two $\mathbf{D.LE}$-sequents $\Pi \vdash \Sigma$ and $\Pi' \vdash \Sigma'$ are display-equivalent, one of $\Pi'$ or $\Sigma'$ must occur as a substructure of $\Pi \vdash \Sigma$ (with uniform display decomposition). This literal statement fails whenever a multi-ary primitive connective carries even a single primitive residual: both for multi-coordinate residuated binary connectives (`Papers.arxiv_2605_17161.counterexample_lemma_2_5_without_noMultiCoordPrimRes` in `Papers/arxiv_2605_17161/DisplayEquiv.lean`) and even when every primitive connective carries at most one primitive residual with an acyclic primitive-residuation graph (`Papers.arxiv_2605_17161.counterexample_lemma_2_5_single_coord_primRes` in `Papers/arxiv_2605_17161/Counterexamples.lean`, using two disjoint Heyting-like binary pairs).
   - **Sharp repair**: Adding the sharp condition `NoMultiCoordPrimRes sig` (no primitive connective of arity $\ge 2$ carries a primitive residual; automatically satisfied for all signatures without primitive residuals — including binary signatures such as `cexProp42Sig`, witnessed by `witness_noMultiCoordPrimRes_binary` — and for all unary signatures such as `modalSig` and `sigTenseFundModal`) yields the exact decomposition theorem `Papers.arxiv_2605_17161.lemma_2_5_four_possible_decompositions`. Downstream Lemma 3.4 (`Papers.arxiv_2605_17161.lemma_3_4_display_lyndon_iff_maehara`) is proved unconditionally for all LE-signatures via direct display-step preservation of Maehara witnesses (`maehara_display`), without requiring `NoMultiCoordPrimRes`.

3. **Proposition 4.2 (`lem:localmaeeasyr`, `main.tex:2079`, `arXiv:2605.17161v1`) and Theorem 4.1 (`main.tex:2103`, `arXiv:2605.17161v1`)**:
   For a non-fully-residuated LE-signature $\mathcal{L}_{\mathrm{LE}}$, an interpolation-safe analytic structural rule $r$ whose conclusion contains derived (non-primitive) structural residuals does not in general preserve the local Maehara interpolation property in the base language $\mathcal{L}_{\mathrm{LE}}$, and $\mathbf{D.LE} + \{r\}$ need not satisfy Maehara/Lyndon interpolation in $\mathcal{L}_{\mathrm{LE}}$. Specifically, over the signature `cexProp42Sig` ($\mathcal{F} = \{\otimes\}$, $\mathcal{G} = \{\neg\}$ with no primitive residuals), the 3-premise interpolation-safe rule `ruleR3ary` (`Π ⊢ Σ₁, Π ⊢ ¬̌ Π₂, Π ⊢ ¬̌ Π₃ / Π ⊢ (Σ₁ /̌ Π₃) /̌ Π₂`) fails `PreservesAnalyticRule` for `HasMaeharaInterpolant` on the 4-element Boolean normal lattice expansion `cexB2Alg` ($B_2$), as proved in `Papers.arxiv_2605_17161.counterexample_proposition_4_2_without_allPrimConcl` and `Papers.arxiv_2605_17161.counterexample_theorem_4_3_without_allPrimConcl` (`Papers/arxiv_2605_17161/Counterexamples.lean`).
   - **Sharp repairs**: Both results hold unconditionally in two exact settings:
     - restricting rule conclusions to primitive structural connectives (`r.AllPrimConcl`, which holds automatically whenever `sig.IsFullyResiduated` and for every ALBA-generated rule via `DisplayCalculus.analyticInductiveToRules_allPrimConcl`): `proposition_4_2_interpolationSafe_prim`, `theorem_4_3_maehara_interpolation_prim`, and `theorem_4_3_maehara_interpolation_fullyResiduated`;
     - passing to the fully residuated expansion $\mathcal{L}_{\mathrm{LE}}^*$ (`sig.star`): `proposition_4_2_interpolationSafe_star`, `theorem_4_3_maehara_interpolation_star`, and `theorem_4_3_maehara_interpolation_star_of_provable`.
   - **Scope of `theorem_4_3_maehara_interpolation_*`**: These declarations establish Maehara–Lyndon interpolation at the display-calculus `Provable sig RSet` level (for $\mathbf{D.LE} + R$), while the axiomatic completeness bridge connecting display-calculus provability to axiomatic derivability is proved for Fundamental Logic and Tense Fundamental Modal Logic in `Papers/arxiv_2605_17161/FundamentalCanonicity.lean` and `Papers/arxiv_2605_17161/FundamentalLogic.lean` (Corollary 4.4). (In Lean declaration names, `theorem_4_3_*`, `proposition_4_4_*`, and `corollary_4_5_*` correspond to compiled LaTeX Theorem 4.1, Proposition 4.3, and Corollary 4.4, respectively, since `\newtheorem{theorem}` does not share the `[thm]` counter in `macros.tex`.)

## Module Structure

### Reusable `PaperLib` Foundations

- `PaperLib.Order.Lattice.CanonicalExtension.NormalOps` — Order-type monotonicity, $\sigma$- and $\pi$-extensions on canonical extensions, and $\mathcal{F}$/$\mathcal{G}$-normality preservation.
- `PaperLib.Order.Lattice.CanonicalExtension.NormalResiduals` — Canonical-extension $\sigma/\pi$-residuals and Galois adjunction preservation under canonical extension.
- `PaperLib.Logic.ProofTheory.DisplayCalculus.Basic` — `OrderType`, `SortTag`, `LESig`, `StructOp`, `LESig.star`, `Formula`, `Struct`, `Sequent`, `DisplayStep`, `DisplayEquiv`.
- `PaperLib.Logic.ProofTheory.DisplayCalculus.Context` — `Ctx`, `SeqCtx`, plugging, variable polarities, and `display_property`.
- `PaperLib.Logic.ProofTheory.DisplayCalculus.Rules` — `MStruct`, `MSequent`, `AnalyticStructuralRule`, `LELogicDeriv`, `CutFreeDeriv`, `DisplayDeriv`.
- `PaperLib.Logic.ProofTheory.DisplayCalculus.AlgebraicSemantics` — `LEAlgebra`, `CompleteLEAlgebra`, `LindenbaumAlg`, `LEAlgebra.canonicalExt`, soundness, completeness, and conservativity bridges.
- `PaperLib.Logic.ProofTheory.DisplayCalculus.CutElimination` — Constructive cut elimination (`DisplayDeriv.cut_elimination`, `provable_iff_cutFreeProvable`) for $\mathbf{D.LE}$ + analytic structural rules.
- `PaperLib.Logic.ProofTheory.DisplayCalculus.AnalyticInductiveSyntax` — Analytic PIA/Skeleton formulas, `IsAnalyticInductive`, skeleton splitting trees, and extended metastructures.
- `PaperLib.Logic.ProofTheory.DisplayCalculus.AnalyticInductive` — Constructive ALBA reduction `analyticInductiveToRules`, `analyticInductiveToRules_allPrimConcl`, `analyticInductive_to_rules_iff`, and `analyticInductive_to_rules`.

### Paper Package (`Papers.arxiv_2605_17161`)

- `Papers/arxiv_2605_17161.lean` — Top-level package barrel exporting all paper modules.
- `Papers/arxiv_2605_17161/DisplayEquiv.lean` — Converse display decomposition (`lemma_2_5_four_possible_decompositions`) and cycle counterexample (`counterexample_lemma_2_5_without_noMultiCoordPrimRes`).
- `Papers/arxiv_2605_17161/LocalInterpolation.lean` — Lyndon and Maehara interpolants, `hasMaehara_of_forall_displayEquiv_lyndon`, `lemma_3_5_local_lyndon_iff_local_maehara`, and `lemma_3_6_substructures_of_variables`.
- `Papers/arxiv_2605_17161/BasicInterpolation.lean` — Unconditional `lemma_3_4_display_lyndon_iff_maehara` and constructive interpolation proof for $\mathbf{D.LE}$ (`theorem_3_7_local_maehara_lyndon_DLE`, `corollary_3_8_local_interpolation`).
- `Papers/arxiv_2605_17161/AxiomaticExtensions.lean` — Lyndon interpolation for $\mathbf{L}_{\mathrm{LE}}$ (`corollary_3_9_lyndon_interpolation_LLE`), special/interpolation-safe rules (`IsInterpolationSafeRule`), `modalSig`, `modalNegSig`, and repaired Proposition 4.2 / Theorem 4.1 (`proposition_4_2_*`, `theorem_4_3_*`).
- `Papers/arxiv_2605_17161/Proposition23.lean` — 1:1 recall of Proposition 2.3 forward ALBA reduction (`proposition_2_3_analyticInductive_to_rules`), Ackermann-solvable converse (`IsAckermannSolvableRule`, `proposition_2_3_converse_*`), ground-premise converse counterexample (`counterexample_proposition_2_3_converse_ground_premise`), and `witness_proposition_2_3`.
- `Papers/arxiv_2605_17161/Counterexamples.lean` — Single-coordinate binary `primRes` sharpness counterexample for Lemma 2.5 (`counterexample_lemma_2_5_single_coord_primRes`), counterexamples to literal Proposition 4.2 and Theorem 4.1 (`counterexample_proposition_4_2_without_allPrimConcl`, `counterexample_theorem_4_3_without_allPrimConcl`), and unconditional non-degenerate joint-hypothesis witnesses.
- `Papers/arxiv_2605_17161/FundamentalCanonicity.lean` — Signatures, axiom sets, analytic structural rules, canonical-extension validity, and display completeness for Fundamental Logic (`sigFund`, `axFund`, `rulesFund`) and Tense Fundamental Modal Logic (`sigTenseFundModal`, `axTenseFundModal`, `rulesTenseFundModal`), plus Holliday's Fundamental Modal Logic signature (`sigFundModal`, `axFundModal`).
- `Papers/arxiv_2605_17161/FundamentalLogic.lean` — Constructive Maehara/Lyndon interpolation for `ruleFundNeg`, `ruleFundModal`, Fundamental Logic, and Tense Fundamental Modal Logic (`proposition_4_4_ruleFundNeg_prim`, `proposition_4_4_ruleFundNeg_star`, `maehara_ruleFundModal`, `corollary_4_5_lyndon_interpolation_*`).

## Source Correspondence

| Source item (`main.tex`) | Lean declaration |
| :--- | :--- |
| Example 2.1 (`ex:1`, L285) | `Papers.arxiv_2605_17161.sigFundModal`, `sigTenseFundModal`, `axFundModal`, `axTenseFundModal` |
| Definition 2.2 (`def:AnalyticStructuralRule`, L602) | `DisplayCalculus.AnalyticStructuralRule` |
| Proposition 2.3 (`prop:type5`, L620) | `Papers.arxiv_2605_17161.proposition_2_3_analyticInductive_to_rules`, `proposition_2_3_converse_prim`, `proposition_2_3_converse_star` (plus `counterexample_proposition_2_3_converse_ground_premise`) |
| Definition 2.4 (`def:display_equivalence`, L627) | `DisplayCalculus.DisplayEquiv`, `Papers.arxiv_2605_17161.displayEquiv_equivalence` |
| Lemma 2.5 (`lem:four_possible_decompositions`, L643) | `Papers.arxiv_2605_17161.lemma_2_5_four_possible_decompositions` (plus `counterexample_lemma_2_5_without_noMultiCoordPrimRes`, `counterexample_lemma_2_5_single_coord_primRes`) |
| Definition 3.1 (`def:local_interpolant_cl`, L1331) | `Papers.arxiv_2605_17161.IsLyndonInterpolant`, `HasLyndonInterpolant` |
| Definition 3.2 (`def:local_interpolant_ml`, L1336) | `Papers.arxiv_2605_17161.IsMaeharaInterpolantAt`, `HasMaeharaInterpolant`, `MaeharaWitness` |
| Definition 3.3 (`def:local_interpolation_property`, L1340) | `Papers.arxiv_2605_17161.HasLocalLyndonProp`, `HasLocalMaeharaProp` |
| Lemma 3.4 (`lem:displaycraigtomaehara`, L1344) | `Papers.arxiv_2605_17161.lemma_3_4_display_lyndon_iff_maehara` |
| Lemma 3.5 (L1356) | `Papers.arxiv_2605_17161.lemma_3_5_local_lyndon_iff_local_maehara` |
| Lemma 3.6 (`lem:substructures of variables`, L1363) | `Papers.arxiv_2605_17161.lemma_3_6_substructures_of_variables` |
| Theorem 3.7 (`thm:interpolation_LE`, L1386) | `Papers.arxiv_2605_17161.theorem_3_7_local_maehara_lyndon_DLE` |
| Corollary 3.8 (Local interpolation, L2021) | `Papers.arxiv_2605_17161.corollary_3_8_local_interpolation`, `corollary_3_8_local_interpolation_provable` |
| Corollary 3.9 (Lyndon interpolation, L2030) | `Papers.arxiv_2605_17161.corollary_3_9_lyndon_interpolation_LLE`, `corollary_3_9_lyndon_interpolation_LLE_semantic` |
| Definition 4.1 (`def:InterpolationSafeRules`, L2041) | `Papers.arxiv_2605_17161.IsSpecialRule`, `IsInterpolationSafeRule` |
| Proposition 4.2 (`lem:localmaeeasyr`, L2079) | `Papers.arxiv_2605_17161.proposition_4_2_interpolationSafe_prim`, `proposition_4_2_interpolationSafe_star` (plus `counterexample_proposition_4_2_without_allPrimConcl`) |
| Theorem 4.1 (L2103) | `Papers.arxiv_2605_17161.theorem_4_3_maehara_interpolation_prim`, `theorem_4_3_maehara_interpolation_fullyResiduated`, `theorem_4_3_maehara_interpolation_star` (display-calculus `Provable sig RSet` level; axiomatic completeness bridge proved for Fundamental Logic and Tense Fundamental Modal Logic; plus `counterexample_theorem_4_3_without_allPrimConcl`) |
| Proposition 4.3 (L2495) | `Papers.arxiv_2605_17161.proposition_4_4_ruleFundNeg_prim`, `proposition_4_4_ruleFundNeg_star` |
| Corollary 4.4 (L2502) | `Papers.arxiv_2605_17161.corollary_4_5_lyndon_interpolation_of_unary_tense_rules`, `corollary_4_5_lyndon_interpolation_fundamentalLogic`, `corollary_4_5_lyndon_interpolation_tenseFundamentalModalLogic` |
