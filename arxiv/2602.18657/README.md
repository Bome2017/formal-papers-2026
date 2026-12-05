# DSLean: A Framework for Type-Correct Interoperability Between Lean 4 and External DSLs (`arXiv:2602.18657`)

This package contains a Lean 4 formalization of the translation semantics and case-study
mathematical claims from Tate Rowney, Riyaz Ahuja, Jeremy Avigad, and Sean Welleck,
*"DSLean: A Framework for Type-Correct Interoperability Between Lean 4 and External DSLs"*
(`arXiv:2602.18657`). All theorems are proved unconditionally under standard Lean axioms inside
`namespace Papers.arxiv_2602_18657`.

## Source & Attribution

- **Title**: *DSLean: A Framework for Type-Correct Interoperability Between Lean 4 and External DSLs*
- **Author(s)**: Tate Rowney, Riyaz Ahuja, Jeremy Avigad, Sean Welleck
- **Copyright**: Copyright © 2026 Tate Rowney, Riyaz Ahuja, Jeremy Avigad, and Sean Welleck (`\Copyright{Tate Rowney, Riyaz Ahuja, Jeremy Avigad, and Sean Welleck}`)
- **Source**: https://arxiv.org/abs/2602.18657 (`arXiv:2602.18657`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| `Papers.arxiv_2602_18657.Defs` | Sections 2 & 4 (`main.tex:166-309`) | `DefEq`, `multiAbs`, `RuleDirection`, `EquivRule`, `toCFG`, `SyntaxTree`, `ToExternalDeriv`, `TypedSyntaxTree` |
| `Papers.arxiv_2602_18657.Translation` | Sections 2 & 4 (`main.tex:166-309`) | CFG soundness, round-trip consistency, non-injectivity, type preservation, binder-dependence β-reduction, superfluous β-redex matching, scope-escape rejection, `translate_Python` joint witness |
| `Papers.arxiv_2602_18657.GappaExamples` | Section 5.1 (`main.tex:315-409`) | `gappaFloat2` and all three `gappa` real interval arithmetic examples |
| `Papers.arxiv_2602_18657.DesolveExamples` | Section 5.2 (`main.tex:411-485`) | `IsODESolution`, `IsSecondOrderODESolution`, and all three `desolve` ODE general-solution characterizations |
| `Papers.arxiv_2602_18657.LeanM2Examples` | Section 5.3 (`main.tex:486-539`) | All seven positive `lean_m2` ideal-membership theorems and the eighth negative non-membership example |
| `Papers.arxiv_2602_18657` | Umbrella | Public re-export of all five submodules |

## Upstream Carriers Reused

- **`Cslib`**: locally nameless untyped and simply typed λ-calculus (`Cslib.LambdaCalculus.LocallyNameless.Untyped.Term`, `Term.LC`, `Term.FullBeta`, `Term.confluent_fullBeta`, `Term.multiApp`, `Term.multiSubst`, `Term.Env`, `Stlc.Ty`, `Stlc.Typing`, `Stlc.FullBeta.preservation`, `Context`), confluence theory (`Cslib.Foundations.Relation.Confluence`), and fresh-name generation (`Cslib.HasFresh`).
- **`Mathlib`**: context-free grammars (`ContextFreeGrammar`, `ContextFreeRule`, `Symbol`, `ContextFreeGrammar.language`), real intervals (`Set.Icc`), real differentiation and exponentials (`deriv`, `HasDerivAt`, `is_const_of_deriv_eq_zero`, `Real.exp`), and commutative algebra (`Ideal.span`, `ZMod`, `Complex`, `Polynomial`, `MvPolynomial`, quotient rings).

## Correspondence with Source Paper (`main.tex`)

### Sections 2 & 4: DSLean Bidirectional Translation Semantics

| Source Location | Lean Declaration (`Papers.arxiv_2602_18657.*`) | Summary |
| :--- | :--- | :--- |
| `main.tex:288` | `toCFG`, `serialize_mem_toCFG_language` | Well-formed syntax trees serialize into the single-category `ContextFreeGrammar` language |
| `main.tex:259, 271-272` | `toExternalDeriv_roundTrip_defEq`, `roundTrip_with_parser_defEq` | Elaborating a `ToExternalDeriv` syntax tree returns a term definitionally equal (`DefEq`) to the input modulo parser inversion |
| `main.tex:259` | `fromExternal_toExternal_roundTrip` | Bidirectional locally closed syntax trees elaborate and round-trip back to the same derivation |
| `main.tex:227, 269` | `not_isBalanced_of_unused_extNonterminal`, `elaborate_noninjective_of_unused_extNonterminal` | External nonterminals absent from the Lean pattern violate balance and make elaboration non-injective |
| `main.tex:257, 302` | `typing_multiSubst`, `typedSyntaxTree_elaborate_typing`, `fullBeta_steps_preserves_typing` | Simultaneous metavariable substitution, typed CST elaboration, and β-reduction preserve STLC typing |
| `main.tex:274` | `multiAbs_multiApp_unused_steps`, `subst_binderDependence_unused_defEq`, `multiAbs_multiApp_steps` | Wrapping a metavariable as `(λ x₁. ⋯ λ xₙ. ?m) b₁ ⋯ bₙ` β-reduces away unused binders and binds used ones faithfully |
| `main.tex:276` | `superfluous_beta_redex_matches_all` | Pattern `(λ x. ?m₀) ?m₁` reduces in one β-step to any locally closed term `e` under `?m₀ ← x, ?m₁ ← e` |
| `main.tex:304` | `typing_fv_subset_dom`, `not_typing_of_escaped_fvar` | Any free variable escaping an inner binder outside `Γ.dom` is rejected by the outer type-checker |
| `main.tex:171-235` | `translatePythonRules`, `translatePython_joint_witness` | Concrete non-degenerate instantiation of `translate_Python` and `translate_Python_one_way` jointly inhabiting all framework hypotheses |

### Section 5: Case Studies (`gappa`, `desolve`, `lean_m2`)

| Source Location | Lean Declaration (`Papers.arxiv_2602_18657.*`) | Summary |
| :--- | :--- | :--- |
| `main.tex:361, 384-399` | `gappaFloat2`, `gappaFloat2_zero_exp`, `gappaFloat2_zero_left`, `gappaFloat2_one_zero` | Dyadic real representation `x * 2 ^ y` from Gappa's Rocq output |
| `main.tex:321-326` | `gappa_example_1` | Real interval implication `b + 1 ∈ Set.Icc 2 3.5` |
| `main.tex:331-337` | `gappa_example_2` | Unit-interval closure `y ∈ Set.Icc 0 1 → y * y * y ∈ Set.Icc 0 1` |
| `main.tex:339-346` | `gappa_example_3` | Quadratic bound `y ∈ Set.Icc 0 1 → y * (1 - y) ∈ Set.Icc 0 0.5` |
| `main.tex:417-420` | `desolve_example_1`, `desolve_example_1_unconditional` | General solution `C + x` of `deriv y x = 1` |
| `main.tex:422-425` | `desolve_example_2` | General solution `(C + Real.exp x) * Real.exp (-x)` of `deriv y x + y x = 1` |
| `main.tex:428-435` | `desolve_example_3`, `desolve_example_3_goal_equiv` | General solution `Real.exp (-x) * (K2 * x + K1)` of `y'' + 2y' + y = 0` and algebraic goal equivalence |
| `main.tex:492` | `lean_m2_example_1` | `2 * x + 3 * y ∈ Ideal.span {x, y}` over `ℤ` |
| `main.tex:494-496` | `lean_m2_example_2` | Degree-4 ideal membership over `ℚ` |
| `main.tex:498` | `lean_m2_example_3` | `x ^ 3 + y ^ 3 ∈ Ideal.span {x + y}` over `ZMod 5` |
| `main.tex:500` | `lean_m2_example_4` | `x ^ 2 + y ^ 2 ∈ Ideal.span {x - Complex.I * y}` over `ℂ` |
| `main.tex:502` | `lean_m2_example_5` | `p ^ 2 * q + p * q ^ 2 ∈ Ideal.span {p * q}` over `Polynomial ℤ` |
| `main.tex:504-505` | `lean_m2_example_6` | `x * y ∈ Ideal.span {x ^ 3, y}` over `ℚ[X] ⧸ Ideal.span {X ^ 2}` |
| `main.tex:507-511` | `lean_m2_example_7` | `x + y = 0 → x ^ 3 + y ^ 3 = 0` over `ℚ` via ideal membership |
| `main.tex:513-517` | `lean_m2_example_8_not_universal`, `lean_m2_example_8_poly_not_mem` | Unsatisfiability of `x ^ 2 * y + z ^ 3 ∈ Ideal.span {x, y}` over `ℝ` and `MvPolynomial (Fin 3) ℝ` |

## Formalization Notes

1. **Scope of the metatheoretic model (`main.tex:259`)**: The source paper (`arXiv:2602.18657`)
   presents a Lean 4 metaprogramming framework rather than a sequence of numbered theorem
   environments, and explicitly notes in Section 4.1 (`main.tex:259`) that it provides no formal
   verification of Lean 4's native Pratt parser or unsafe meta-level implementation. Accordingly,
   `Defs.lean` and `Translation.lean` formalize the paper's core Section 2 and Section 4 claims
   about bidirectional pattern translation, single-category CFG syntax generation, metavariable
   substitution, binder-dependence λ-abstraction, non-progress β-redex matching, and scope-escape
   rejection over `Cslib`'s locally nameless λ-calculus and simply typed λ-calculus, while keeping
   parser inversion as an explicit hypothesis in `roundTrip_with_parser_defEq`.
2. **Regularity in `isODEsolution` (`main.tex:450, 483`)**: Section 5.2 describes `isODEsolution`
   in prose as stating that all solutions take the given three-parameter form, without giving its
   Lean source definition, and its prototype `desolve` tactic uses an oracle axiom for SageMath.
   Here `IsODESolution` and `IsSecondOrderODESolution` explicitly include the standard $C^1$ and
   $C^2$ differentiability requirements (`Differentiable ℝ y` and `Differentiable ℝ (deriv y)`),
   enabling unconditional proofs of all three ODE characterizations under standard Lean axioms. For
   Example 1 (`deriv y x = 1`), `desolve_example_1_unconditional` also records the stronger
   hypothesis-free equivalence exploiting the fact that `deriv y x = 1 ≠ 0` forces
   differentiability everywhere.
3. **Negative `lean_m2` example (`main.tex:513-517`)**: In the eighth `lean_m2` example, Macaulay2
   treats `x, y, z` as polynomial indeterminates and reports nonzero remainder `x2^3`, while the
   displayed Lean snippet binds `(x y z : ℝ)`. We formalize both the universal negation over `ℝ`
   (`lean_m2_example_8_not_universal`, witnessed by `x = 0, y = 0, z = 1`) and ideal non-membership
   in `MvPolynomial (Fin 3) ℝ` (`lean_m2_example_8_poly_not_mem`).
