# Formalization of *On the Concept of Arithmetic Consequence* (`arXiv:2603.09900v1`)

## Source & Attribution

- **Title**: *On the Concept of Arithmetic Conseqeunce*
- **Author(s)**: Alexander V. Gheorghiu
- **Copyright**: Copyright © 2026 Alexander V. Gheorghiu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.09900 (`arXiv:2603.09900v1`, metadata ID `arXiv:2603.09900`); arXiv math.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, constructions, lemmas, propositions,
theorems, and corollaries of Alexander V. Gheorghiu's preprint *On the Concept of Arithmetic
Consequence* (`arXiv:2603.09900v1`; arXiv metadata spelling *"On the Concept of Arithmetic
Conseqeunce"*) in Lean 4, strictly inside `namespace Papers.arxiv_2603_09900`, built on canonical
first-order and arithmetical carriers from `Mathlib`, `TauCeti`, and `PaperLib` under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional
axioms.

Two statement discrepancies in `arXiv:2603.09900v1`—the hypotheses needed for completeness in
Theorem 8 and the inline formula at Section 4 line 510—are documented with
compiling counterexamples and repaired theorems in [Formalization Notes](#formalization-notes). Because
`FirstOrder.Arithmetic.peanoTheory` and `FirstOrder.Arithmetic.robinsonQ` rely on
`FirstOrder.Language.Theory.HilbertProves` building equality axioms into its logical schemas,
their counterparts in pure support semantics are `peanoWithEq` and `robinsonQWithEq` (adjoining
`equalityTheory Language.arithmetic`). Historical and philosophical commentary in Sections 1 and 5
without formal mathematical claims is outside the mathematical formalization; the formal claims
of Section 5 (reflection, consistency support vs. unprovability, and the equivalence with
$\mathrm{Prov}(\ulcorner \bot \urcorner)$ inconsistency) are fully proved.

## Module Architecture

- [Papers/arxiv-2603.09900.lean](Papers/arxiv_2603_09900/): Top-level entry point exporting all five
  submodules.
- [BaseSupport.lean](Papers/arxiv_2603_09900/BaseSupport.lean): Sections 2.1–2.2 and Section 4 maxiconsistent-base theory:
  `ClosedAtom`, `AtomicRule`, `Base`, `BaseDerivation`, `BaseDerives`, Socrates example
  (`socratesBase`, `baseDerives_mortalSocrates`), Sandqvist's compositional support (`Supports`,
  `SetSupports`, `Valid`, `valid_iff_forall_base`, `valid_allAtoms_bot`), classical double-negation
  elimination (`Supports.of_not_not`), `IsBaseConsistent`, `IsMaxiconsistent`, `valuationBase`,
  `IsMaxiconsistent.supports_not_iff`, `IsMaxiconsistent.supports_sup_iff`,
  `IsMaxiconsistent.supports_ex_iff`, and `exists_isMaxiconsistent_superset_not_supports`.
- [SoundnessCompleteness.lean](Papers/arxiv_2603_09900/SoundnessCompleteness.lean): Section 2.2 proof-theoretic soundness and
  completeness: `IsPureLogicalAxiom`, `PureHilbertProves`, `equalityTheory`, `peanoWithEq`,
  `robinsonQWithEq`, `local_soundness_pure`, `local_soundness_hilbertProves`, counterexamples to
  unconstrained ambient completeness (`counterexample_thm_snc_arithmetic_ambient`,
  `counterexample_pure_constant_free`), sharp repaired completeness theorems
  (`valid_withConstantsAndAtom_iff_pureHilbertProves`,
  `valid_withConstantsAndAtom_iff_hilbertProves`,
  `valid_withConstants_iff_pureHilbertProves_of_refutes_atom`,
  `valid_withConstants_iff_hilbertProves_of_refutes_atom`), and specializations
  (`valid_peanoWithEq_withConstants_iff_hilbertProves`,
  `valid_robinsonQWithEq_withConstants_iff_hilbertProves`).
- [ArithmeticCoding.lean](Papers/arxiv_2603_09900/ArithmeticCoding.lean): Section 3 arithmetical infrastructure and Section 4
  sufficiently strong theories: `robinsonQPresentation`, `IsSufficientlyStrong`,
  `closedTerm_eq_numeral_of_theoryR`, `isSufficientlyStrong_robinsonQ`,
  `isSufficientlyStrong_peanoTheory`, `comp_encodeSentence_iff`, `seqFormula`, `eltFormula`,
  `mpEntryFormula`, `genEntryFormula`, `lineSec3Formula`, `prfAritySec3Formula`, `prfSec3Formula`,
  `provSec3Formula`, `conSec3Sentence`, `seq_elt_unique_numeral`, `seq_elt_exists_numeral`,
  `rule_step_decode_nat`, `rule_mpEntryFormula_nat`, `rule_genEntryFormula_nat`, `prefCode`,
  `len_seqFormula_prefCode`, `pref_prfAritySec3Formula_nat`,
  `pref_hilbertProves_prfFormula_imp`, and `pref_hilbertProves_prfSec3Formula_imp`.
- [ReflectionConsistency.lean](Papers/arxiv_2603_09900/ReflectionConsistency.lean): Section 4–5 equational completeness,
  reflection, consistency support, and incompleteness separation:
  `hilbertProves_of_supports_isOrderDelta0`, `hilbertProves_of_supports_isOrderDelta0_theoryR`,
  `valid_reflection_of_presentation`, `valid_reflection_provSec3_of_presentation`,
  `valid_reflection_peano`, `valid_reflection_robinsonQ`, `valid_conSentence_of_presentation`,
  `valid_conSentence_provSec3_of_presentation`, `valid_conSentence_peano`,
  `valid_conSentence_robinsonQ`, `valid_conSentence_iff_provBot_bot`, `models_equalityTheory`,
  `valuationBase_supports_iff_of_termSurj`, `not_valid_insert_conSentence_peanoWithEq_bot`,
  `peano_unprovable_yet_valid_conSentence`, and `unprovable_yet_valid_conSentence_of_consistent_ext`.
- [SignatureContrast.lean](Papers/arxiv_2603_09900/SignatureContrast.lean): Section 4 infinitary-signature analysis over
  `Language.arithmetic[[ℕ]]`: `zeroConstBase`, `counterexample_prop11_withConstants`,
  `peano_not_valid_conSentence_withConstants`, `peanoStar`, `peanoStar_equational_completeness`,
  `not_peanoStar_hilbertProves_conSentence`, and `valid_peanoStar_conSentence`.

## Formalization Notes

All notes below refer to the compiled LaTeX source in
`main.tex` (`arXiv:2603.09900v1`).

### 1. Section 2.2, Completeness with Infinitely Many Constants (Theorem 8, lines 275–280, 288–296)

- **Compiled statement**: Theorem 8 asserts that in any language with
  "sufficiently many constants" (explained in lines 288–291 as an ambient language containing
  infinitely many constants/atomic expressions absent from $\Gamma$, and specialized in lines
  290–296 to $\sigma = \langle (c_i)_{i \in \mathbb{N}}, S, +, \times \rangle$ and $\mathsf{PA}$),
  one has $\Gamma \Vdash \varphi \iff \vdash_\Gamma \varphi$.
- **Statement discrepancy**:
  1. **Atomic reserve vs. constant-only reserve under equality**: Adding infinitely many fresh
     constants $(c_i)_{i \in \mathbb{N}}$ alone does not ensure a reserve of unprovable/unused
     atomic sentences when the theory contains equality and equates all elements, or otherwise
     renders all closed atoms derivable. Over `Language.arithmetic[[ℕ]]`, the syntactically
     consistent theory `trivialCollapseTheory` (equality axioms together with
     `∀ x y, x = y ∧ x ≤ y`) leaves every closed atom `(con i).term =' (con i).term` syntactically
     outside `(lhomWithConstants ℕ).onTheory trivialCollapseTheory`, yet validates `⊥` in support
     semantics while failing to derive `⊥` in either `PureHilbertProves` or `Theory.HilbertProves`.
     For completeness over an arbitrary consistent theory $\Gamma$, the ambient expansion must
     supply an unrefuted atomic reserve (for example, an unused $0$-ary relation symbol, or else
     $\Gamma$ itself must refute at least one closed atom—which holds for $\mathsf{Q}$ and
     $\mathsf{PA}$ via $\neg(0 + 1 = 0)$).
  2. **Closed-term nonemptiness in the pure calculus**: For `PureHilbertProves` (without the
     domain-nonemptiness schema `allNonempty`), over the constant-free relational language
     `freshPropLang Unit`, the singleton theory `{∀' ⊥}` is consistent (`IsPureConsistent`), yet
     adjoining constants in `withConstantsAndAtom (freshPropLang Unit) ℕ` makes `{∀' ⊥}` validate
     `⊥`. Hence completeness for `PureHilbertProves` requires `[Nonempty (L.Term Empty)]` (or
     including `allNonempty`, as in `Theory.HilbertProves`).
- **Counterexamples and verified repairs** (`Papers/arxiv-2603.09900/SoundnessCompleteness.lean`):
  - `Papers.arxiv_2603_09900.counterexample_thm_snc_arithmetic_ambient`
  - `Papers.arxiv_2603_09900.counterexample_pure_constant_free`
  - Sharp repairs: `Papers.arxiv_2603_09900.valid_withConstantsAndAtom_iff_pureHilbertProves`,
    `Papers.arxiv_2603_09900.valid_withConstantsAndAtom_iff_hilbertProves`,
    `Papers.arxiv_2603_09900.valid_withConstants_iff_pureHilbertProves_of_refutes_atom`,
    `Papers.arxiv_2603_09900.valid_withConstants_iff_hilbertProves_of_refutes_atom`,
    `Papers.arxiv_2603_09900.valid_peanoWithEq_withConstants_iff_hilbertProves`, and
    `Papers.arxiv_2603_09900.valid_robinsonQWithEq_withConstants_iff_hilbertProves`.

### 2. Section 4, Displayed Consistency Claim (line 510)

- **Compiled statement**: Line 510 displays $\mathsf{A}, \mathrm{Con}(\mathsf{A}) \Vdash \bot$.
- **Statement discrepancy**: In the surrounding prose (lines 505–509), the text describes extending
  $\mathsf{A}$ by the claim that there exists a number coding an $\mathsf{A}$-proof of $\bot$,
  i.e., $\mathrm{Prov}_{\mathsf{A}}(\ulcorner \bot \urcorner)$, rather than $\mathrm{Con}(\mathsf{A})
  := \neg \mathrm{Prov}_{\mathsf{A}}(\ulcorner \bot \urcorner)$. Indeed, `peanoWithEq` already
  validates `Con(PA)` (`valid_conSentence_peano`) and `ℕ` yields a maxiconsistent base supporting
  `peanoWithEq` without deriving `⊥`, so inserting `Con(PA)` into `peanoWithEq` does not validate
  `⊥`. The intended judgment appears verbatim in Section 5 (line 915):
  $\mathsf{A} \Vdash \mathrm{Con}(\mathsf{A}) \iff \mathsf{A}, \mathrm{Prov}(\ulcorner \bot \urcorner) \Vdash \bot$.
- **Counterexample and verified form** (`Papers/arxiv-2603.09900/ReflectionConsistency.lean`):
  - Counterexample: `Papers.arxiv_2603_09900.not_valid_insert_conSentence_peanoWithEq_bot`
  - Intended equivalence (line 915): `Papers.arxiv_2603_09900.valid_conSentence_iff_provBot_bot`

### 3. Minor Presentation and Proof-Outline Notes (`arXiv:2603.09900v1`)

- **Figure 1, clause `(At)` (`main.tex` line 226)**: The right-hand side prints
  $\Vdash_{\mathfrak{B}} A$ where atomic derivability $\vdash_{\mathfrak{B}} A$
  (`BaseDerives B A`, Definition 4 / `supports_atomic_iff`) is meant.
- **Proof of Theorem 15 (`main.tex` lines 744–748, 800–801)**: The stated
  induction hypothesis uses $\psi$ for $\varphi'$ and treats the generalization step as returning to
  a closed formula $\psi$. In `Papers/arxiv-2603.09900/ReflectionConsistency.lean`,
  `maxiconsistent_reflection_ind` carries the induction over arbitrary bound-variable arity $k$ via
  `substClosedVec`, handling open subformulas under `Gen` and `weakenLast` directly.
