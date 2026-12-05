# Solving Fuzzy Satisfiability via Mixed-Integer Non-Linear Programming (`arXiv:2604.15992`)

Lean 4 (`v4.36.0`) formalization of **Pablo F. Castro**, *"Solving Fuzzy Satisfiability via
Mixed-Integer Non-Linear Programming"* (`arXiv:2604.15992`).

## Source & Attribution

- **Title**: *Solving Fuzzy Satisfiability via Mixed-Integer Non-Linear Programming*
- **Author(s)**: Pablo F. Castro
- **Copyright**: Copyright © 2026 Pablo F. Castro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.15992 (`arXiv:2604.15992`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization faithfully models all definitions, fuzzy logic operators, polynomial MINLP
formulations, and translation algorithms (`\textsc{toMINLP}` and `\textsc{SAT}`) of
`arXiv:2604.15992` strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), and establishes:

1. **Foundational fuzzy-logic theory (Section 2)**: t-norm axioms (`TNorm`), proofs that
   Łukasiewicz, Product, and Gödel conjunctions form t-norms with residuated implications,
   expressive interdefinability of Łukasiewicz and Gödel connectives, discontinuity of
   Product/Gödel negation, and unsatisfiability of the Footnote 1 Product-logic clause set
   (`main.tex:95-98`).
2. **Formal refutations of the four main claims (Section 3 & Appendix)**: each of **Lemma 1**
   (`lemma:MINLP-to-SAT`), **Lemma 2** (`lemma:SAT-to-MINLP`), **Theorem 1** (`th:iso`), and
   **Theorem 2** (`theorem:correctness`) is false as stated on the paper's definitions — both
   under the charitable continuous-`x'` interpretation (`prodImpAuxInt = false`, matching
   Algorithm 1 line 204 and the Appendix proofs) and under the literal integer-`x'`
   interpretation (`prodImpAuxInt = true`, matching Algorithm 1 line 210). We also prove a
   **topological obstruction** showing that no bounded polynomial MINLP with linear objective
   can satisfy Theorem 1 for the Product-negation clause `{ 0 ≤ ¬_Π x₀ ≤ 0 }`.
3. **Positive soundness and completeness results**: under continuous `x'`
   (`prodImpAuxInt = false`), Algorithm 2 is **complete** for the full language
   (`satProcedure_of_isSatInf`); on the **continuous operator fragment**
   `{var, const, ⇒_Ł, ∧_Π, ∨_Π}` (which expresses all of Łukasiewicz logic plus Gödel
   `min`/`max` and Product conjunction/disjunction), every **feasible** assignment evaluates
   all subformulas faithfully, giving exact feasible solution preservation
   `feasibleValuations b Φ = satisfyingValuations Φ` and exact `SAT_∞` correctness
   `IsSatInf Φ ↔ satProcedure b Φ` (`theorem_correctness_of_continuous`); and on the pure
   positive Product fragment `{var, const, ∧_Π, ∨_Π}` (`M = ∅`), literal Lemma 2 (`∃!`) and
   Theorem 1 hold as stated.

Experimental benchmark sections (Section 4) and software architecture prose (Section 3) do not
contain mathematical theorem claims and are outside formalization scope.

## Refuted Key Results

Each of the four formal claims in `arXiv:2604.15992` is directly refuted under standard Lean
axioms on genuine carriers satisfying all standing hypotheses (jointly inhabited by the
non-degenerate 2-variable witness `Papers.arxiv_2604_15992.standing_hypotheses_nonvacuous`):

- **Lemma 1 (`lemma:MINLP-to-SAT`, `main.tex:408-412`, `arXiv:2604.15992`)**: disproved by
  `Papers.arxiv_2604_15992.refute_lemma_minlp_to_sat` (using `ψ = ¬_Π (¬_Π x₀)` for both
  `prodImpAuxInt : Bool`), strengthened to fiberwise optimality by
  `Papers.arxiv_2604_15992.refute_lemma_minlp_to_sat_fiberwise`, and confirmed without `¬_Π`
  by `Papers.arxiv_2604_15992.refute_lemma_minlp_to_sat_prodImp` (using
  `ψ = (x₀ ⇒_Π x₀) ⇒_Π 0`).
- **Lemma 2 (`lemma:SAT-to-MINLP`, `main.tex:447-451`, `arXiv:2604.15992`)**: disproved by
  `Papers.arxiv_2604_15992.refute_lemma_sat_to_minlp` and
  `Papers.arxiv_2604_15992.refute_lemma_sat_to_minlp_exists` (even in pure Łukasiewicz logic
  via `φ = x₀ ⇒_Ł x₁` at `v(x₀) = 1, v(x₁) = 0`), with fiberwise uniqueness also disproved by
  `Papers.arxiv_2604_15992.refute_lemma_sat_to_minlp_fiberwise_unique`.
- **Theorem 1 (`th:iso`, `main.tex:275-278`, `arXiv:2604.15992`)**: disproved in the `⊆`
  direction by `Papers.arxiv_2604_15992.refute_theorem_iso` (on
  `{ 0 ≤ (¬_Π x₀) ∨_Π x₀ ≤ 0 }`) and
  `Papers.arxiv_2604_15992.refute_theorem_iso_and_correctness_prodImp` (on
  `{ 0 ≤ (x₀ ⇒_Π x₀) ≤ 0 }`), disproved in the `⊇` direction even in pure Łukasiewicz logic by
  `Papers.arxiv_2604_15992.refute_theorem_iso_lukImp` (on `{ 1/2 ≤ (x₀ ⇒_Ł x₁) ≤ 1 }`), and
  shown irreparable in bounded polynomial MINLP by
  `Papers.arxiv_2604_15992.no_bounded_minlp_captures_prodNot_clause`.
- **Theorem 2 (`theorem:correctness`, `main.tex:280-281`, `arXiv:2604.15992`)**: disproved by
  `Papers.arxiv_2604_15992.refute_theorem_correctness` (unsatisfiable single clause
  `{ 0 ≤ (¬_Π x₀) ∨_Π x₀ ≤ 0 }` classified as `"SAT"`),
  `Papers.arxiv_2604_15992.refute_theorem_iso_and_correctness_prodImp` (unsatisfiable
  `{ 0 ≤ (x₀ ⇒_Π x₀) ≤ 0 }` classified as `"SAT"`),
  `Papers.arxiv_2604_15992.refute_theorem_correctness_literal_incomplete` (completeness
  failure under literal line 210 `x' ∈ Z`), and
  `Papers.arxiv_2604_15992.footnoteOne_false_positive_sat` (false-positive SAT on the
  paper's own Footnote 1 unsatisfiable instance under continuous `x'`).

Downstream results not formalized: none (all four formal statements in the paper are directly
refuted above, and positive analogues are proved for the continuous fragment).

## Formalization Notes

1. **Global minimization vs. local indicator minimization (Lemma 2 and Theorem 1 `⊇`,
   `main.tex:246, 275-278, 447-451`, `arXiv:2604.15992`)**:
   Algorithm 2 minimizes `∑_{x ∈ M} x` globally over all feasible assignments (jointly over both
   fuzzy variables and indicator variables). For `φ = x₀ ⇒_Ł x₁`, setting `x₀ = x₁ = 0, x = 0`
   achieves objective `0`, so every optimal solution `f ∈ O(P_φ)` has `f(x) = 0` and therefore
   `f(x₀) ≤ f(x₁)`. Consequently, no valuation with `v(x₀) > v(x₁)` extends to an element of
   `O(P_φ)` (`refute_lemma_sat_to_minlp`, `refute_lemma_sat_to_minlp_exists`,
   `refute_theorem_iso_lukImp`). Moreover, even restricting optimality fiberwise over a fixed
   valuation `v(x₀) = 0` on `ψ = ¬_Π (¬_Π x₀)`, uniqueness fails with two distinct optimal
   extensions achieving objective `1` (`refute_lemma_sat_to_minlp_fiberwise_unique`). All
   standing assumptions are jointly inhabited on the non-degenerate 2-variable Łukasiewicz
   instance `standing_hypotheses_nonvacuous`. Replacing `O(P_Φ)` by the feasible set `F(P_Φ)`
   restores exact solution correspondence and `SAT_∞` correctness on the entire continuous
   fragment `{var, const, ⇒_Ł, ∧_Π, ∨_Π}`
   (`feasibleValuations_eq_satisfyingValuations_of_continuous`,
   `theorem_correctness_of_continuous`).

2. **One-sided indicator constraints and indicator trade-offs for `¬_Π` and `⇒_Π` (Lemma 1,
   Theorem 1 `⊆`, Theorem 2, `main.tex:202-220, 275-281, 408-412`, `arXiv:2604.15992`)**:
   - For `¬_Π φ'`, the constraint `x ≥ x_{φ'}` allows `x = 1` (giving `x_{¬_Π φ'} = 0`) even
     when `x_{φ'} = 0` (where the true value is `1`). Similarly, for `φ' ⇒_Π ψ'`, when
     `x_{φ'} = x_{ψ'} = 0`, the constraints `x ≥ 0`, `x' ≤ x`, `x' · 0 = x · 0`, and
     `x_φ = x' · x + (1 - x)` permit `x = 1` and any `x' ∈ [0, 1]` (giving `x_φ = x' ≠ 1`).
   - In `ψ = ¬_Π (¬_Π x₀)` (and `ψ = (x₀ ⇒_Π x₀) ⇒_Π 0`), the two indicator variables satisfy
     `a + b ≥ 1`, so the unintended assignment `x₀ = 0, a = 1, b = 0` achieves the minimum
     objective `1` (both globally and fiberwise over `v(x₀) = 0`) while assigning
     `f(x_{¬_Π x₀}) = 0 ≠ 1 = f|_X(¬_Π x₀)` (`refute_lemma_minlp_to_sat`,
     `refute_lemma_minlp_to_sat_fiberwise`, `refute_lemma_minlp_to_sat_prodImp`).
   - On the unsatisfiable clauses `{ 0 ≤ (¬_Π x₀) ∨_Π x₀ ≤ 0 }` and `{ 0 ≤ (x₀ ⇒_Π x₀) ≤ 0 }`
     (and, under continuous `x'`, the paper's own Footnote 1 example `{ 0.75 ≤ ¬_Π(x₁ ⇒_Π x₂) ⇒_Π x₃ ≤ 0.75, 0 ≤ x₃ ≤ 0.5 }`),
     the clause bounds force `x = 1` at `0`, making `P_Φ` feasible and optimal while `Φ` is
     unsatisfiable (`refute_theorem_iso`, `refute_theorem_correctness`,
     `refute_theorem_iso_and_correctness_prodImp`, `footnoteOne_false_positive_sat`).
   - Topologically, `{ v ∈ [0, 1]^{{x₀}} | v ⊨_∞ (0 ≤ ¬_Π x₀ ≤ 0) }` corresponds to `(0, 1]`,
     which is not closed in `[0, 1]`, whereas both `π '' F(P)` and `π '' O(P)` of any bounded
     polynomial MINLP with linear objective are compact and hence closed
     (`not_isClosed_satisfyingValuations_prodNot`, `no_bounded_minlp_captures_prodNot_clause`).

3. **Integrality of `x'` in Algorithm 1 line 210 (`main.tex:204, 210`, `arXiv:2604.15992`)**:
   Line 204 introduces `x' ∈ [0, 1]`, and the Appendix proofs (`main.tex:433, 474`) set
   `f(x') = f(x_{ψ'}) / f(x_{φ'})`, whereas line 210 places `x'` in the integer variable set
   `Z = {x, x'}`. Under literal `x' ∈ Z` (`prodImpAuxInt = true`), `x_φ` can only take values
   in `{0, 1}`, rendering the satisfiable clause `{ 1/2 ≤ (x₀ ⇒_Π x₁) ≤ 1/2 }` infeasible
   (`refute_theorem_correctness_literal_incomplete`). Our encoding parameterizes this choice by
   `prodImpAuxInt : Bool` and proves the refutations of Lemma 1, Lemma 2, Theorem 1, and
   Theorem 2 for **both** values of `prodImpAuxInt`.

4. **Minor presentation clarifications in the compiled source**:
   - Line 184 of Algorithm 1 lists `# ∈ {⇒_Ł, ∧_Π, ⇒_Π}` in the outer `if` guard while line 196
     inside the block explicitly handles `∨_Π` (and the Appendix proofs cover `∨_Π`); we include
     `∨_Π` in the binary-operator cases.
   - Line 241 of Algorithm 2 writes `⟨I, Z', M'⟩ ← toMINLP(φ)` where line 242 uses `I'`; we use
     the intended fresh `I'`.
   - Line 226 remarks that Gödel logic operators can be expressed using Łukasiewicz ones.
     We prove `godelAnd_eq_luk` and `godelOr_eq_luk` (Gödel `∧_G` and `∨_G` are definable from
     `⇒_Ł` and `0`), `godelNot_eq_prodNot`, and `godelImp_eq_luk_prodNot` (`⇒_G` is definable
     from `⇒_Ł`, `¬_Π`, and `0`), together with `not_continuous_prodNot` (since `¬_G = ¬_Π` is
     discontinuous, it requires `¬_Π` in addition to continuous Łukasiewicz operators).

## Module Map

| Module | Contents |
| :--- | :--- |
| [FuzzyLogic.lean](Papers/arxiv_2604_15992/FuzzyLogic.lean) | `TNorm`, Łukasiewicz/Product/Gödel operators, residuation, interdefinability, `FuzzyFormula`, `FuzzyClause`, `IsSatInf`, Footnote 1 unsatisfiability |
| [Minlp.lean](Papers/arxiv_2604_15992/Minlp.lean) | `PolyConstraint`, `MinlpProblem`, `Feasible`, `Optimal`, closedness, compactness, Weierstrass optimality |
| [Encoding.lean](Papers/arxiv_2604_15992/Encoding.lean) | `MinlpVar`, Algorithm 1 (`formulaVars`, `formulaIntVars`, `formulaMinVars`, `formulaConstraints`), Algorithm 2 (`clauseSetMinlp`, `formulaMinlp`, `satProcedure`), restrictions |
| [ContinuousFragment.lean](Papers/arxiv_2604_15992/ContinuousFragment.lean) | Full-language feasibility completeness (`prodImpAuxInt = false`), continuous-fragment soundness & `SAT_∞` correctness, pure positive Product `∃!` correspondence |
| [Refutations.lean](Papers/arxiv_2604_15992/Refutations.lean) | Non-vacuity witness, disproofs of Lemma 1, Lemma 2, Theorem 1, Theorem 2, Footnote 1 false positive, topological obstruction |
| [arxiv-2604.15992.lean](Papers/arxiv_2604_15992/) | Public re-export umbrella for `Papers.arxiv_2604_15992` |
