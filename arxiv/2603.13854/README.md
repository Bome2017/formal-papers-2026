# Power Term Polynomial Algebra for Boolean Logic

Lean 4 (`v4.36.0`) formalization of *Power Term Polynomial Algebra for Boolean Logic* by
Emanuele Sansone and Armando Solar-Lezama (`arXiv:2603.13854`), verified unconditionally under
standard Lean axioms.

## Source & Attribution

- **Title**: *Power Term Polynomial Algebra for Boolean Logic*
- **Author(s)**: Emanuele Sansone, Armando Solar-Lezama
- **Copyright**: Copyright © 2026 Emanuele Sansone and Armando Solar-Lezama
- **Source**: https://arxiv.org/abs/2603.13854 (`arXiv:2603.13854`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Architecture

Every compiled mathematical definition, proposition, theorem, table rule, and worked example in
`main.tex` (`arXiv:2603.13854`) is formalized inside
`namespace Papers.arxiv_2603_13854` and exported via `Papers/arxiv_2603_13854.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2603_13854/BoolPoly.lean` | Boolean functions, CNF (`Cslib.Logic.PL.CNF`), the Boolean polynomial ring `BoolPoly ι := MvPolynomial ι (ZMod 2) ⧸ boolPolyIdeal ι`, the Möbius-transform ring isomorphism `BoolPoly.equivFunc` (reusing `Cslib.BitString.subsetMobius`), maxterm `Boolean → CNF` and direct/twin-variable `CNF → ANF` conversions, positive-clause ANF exponential blowup (`2 ^ #U - 1`), and power-sum identities (`eq:FU-FV`). |
| `Papers/arxiv_2603_13854/PowerTerm.lean` | Well-formed power terms `PowerTerm ι` (`S.P_U` with `S ∩ U = ∅`, `|U| ≠ 1`, `U = ∅ → S ≠ ∅`), atomic expressions `AtomicExpr ι` (`S_∅.P_∅`, `S_I.P_∅`, `S.P_U`), power term polynomials `PowerTermPoly ι` with characteristic-2 `AddCommGroup` structure, equivalence between set-family (`Appendix A`) and Boolean-polynomial (`Appendix B`) semantics, canonical size-`≤ 3` clause encoding (`PowerTermPoly.ofClause`), and Proposition (Property 3: Shortening / Expanding Power Term Polynomials). |
| `Papers/arxiv_2603_13854/Multiplication.lean` | Complete ordered 24-rule atomic multiplication calculus `mulAtomicWithRule` / `mulAtomic` matching Table `ex:multip2`, Theorem (Multiplication Rewriting Principle, `multiplication_rewriting_principle`), exhaustive non-vacuity of all 24 rules (`mulRule_inhabited`), bilinear multiplication `PowerTermPoly.mul`, variable-free CNF encoding `PowerTermPoly.ofCNF`, and the ring isomorphism `PowerTermAlgebra.equivBoolPoly : PowerTermAlgebra ι ≃+* BoolPoly ι`. |
| `Papers/arxiv_2603_13854/Examples.lean` | Worked Examples `representations` (including the `4 × 4` Möbius matrix over `𝔽₂`), `conversions` (direct, twin-variable, and power-term clause encodings), and `inverse_conversions`, plus non-degenerate intended-domain witnesses for Proposition (Property 3). |

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2603_13854` |
| :--- | :--- |
| Boolean functions, CNF, Boolean polynomials `𝔽₂[x_i]/⟨x_i^2 = x_i⟩`, Möbius bijection (`Section 2`, L99–158) | `BoolPoly`, `BoolPoly.monomial`, `BoolPoly.equivFunc`, `BoolPoly.ofFamily_injective`, `cnf_eval_surjective` |
| Example `representations` (`main.tex:116-158`) | `ex1_cnf_equiv`, `ex1_anf_eq`, `ex1_anf_coeffs`, `ex1_mobius_matrix_eq` |
| Conversions `Boolean ↔ CNF/ANF`, `CNF → ANF` direct & twin-variable (`Section 2.1`, L160–212) | `eval_maxtermCNF`, `eval_clauseANF`, `eval_cnfANF`, `positiveClause_anf_card`, `eval_twinCNF`, `eval_cnfANF_twinCNF` |
| Example `conversions` (`main.tex:170-193`) | `ex2_clause_anfs`, `ex2_twin_equiv`, `ex2_powerTerm_clause_sizes` |
| Example `inverse_conversions` (`main.tex:199-201`) | `ex3_chunk_equiv` |
| Compact disjunctive clause encoding (`Abstract`, `Section 3`, `Conclusion`) | `PowerTermPoly.ofClause`, `PowerTermPoly.size_ofClause_le_three`, `PowerTermPoly.eval_ofClause`, `PowerTermPoly.size_ofClause_positive` |
| Proposition (Property 3: Shortening / Expanding Power Term Polynomials, `Appendix A`, `main.tex:305-416`) | `shortenExpand_case1`, `shortenExpand_case2`, `shortenExpand_case3`, `proposition_shorten_expand`, `shortenExpand_nondegenerate_witness` |
| Table `ex:multip2` (Rules 1–24, `main.tex:421-458`) | `MulRule`, `MulRule.expectedSize`, `mulAtomicWithRule`, `mulRuleOf`, `mulAtomic`, `mulAtomic_size_eq_expected`, `mulRule_inhabited` |
| Theorem (Multiplication Rewriting Principle, `Appendix B`, `main.tex:461-830`) | `BoolPoly.powerSum_mul_powerSum`, `powerSum_mul_decomp`, `mulAtomic_eval`, `mulAtomic_size_le_three`, `multiplication_rewriting_principle` |
| Power term polynomial algebra & variable-free CNF encoding (`Section 3.3`, `Conclusion`) | `PowerTermPoly.mul`, `PowerTermPoly.eval_mul`, `PowerTermPoly.size_mul_le`, `PowerTermPoly.ofCNF`, `PowerTermPoly.eval_ofCNF`, `PowerTermAlgebra`, `PowerTermAlgebra.equivBoolPoly` |

## Upstream Libraries Reused

- **CslibFrontier**: `Cslib.Logic.PL.Literal`, `Cslib.Logic.PL.Clause`, `Cslib.Logic.PL.CNF`,
  `Cslib.Logic.PL.Algebraic.boolAxiom`, `Cslib.Logic.PL.Algebraic.eval_boolAxiom`,
  `Cslib.Logic.PL.Clause.toBoolPoly`, `Cslib.Logic.PL.Clause.eval_toBoolPoly`,
  `Cslib.BitString.bitVal`, `Cslib.BitString.bitPoint`, `Cslib.BitString.monomial`,
  `Cslib.BitString.subsetMobius`, `Cslib.BitString.subsetMobius_monomial`,
  `Cslib.BitString.eq_sum_subsetMobius_smul_monomial`.
- **Mathlib**: `MvPolynomial`, `Ideal.Quotient`, `ZMod 2`, `Finset`, `symmDiff`, `Matrix.mulVec`.

## Formalization Notes

- **Staged TeX structure (`arXiv:2603.13854`)**: In `main.tex`,
  Subsections 3.1–3.3 contain only section headings, while all definitions, set-family and
  Boolean-polynomial semantics, Proposition (Property 3, `app_shorten`), Table `ex:multip2`
  (Rules 1–24), and Theorem (Multiplication Rewriting Principle, `app_theorem`) appear in full in
  Section 2, the Abstract and Conclusion, and Appendices A–B. All formal definitions and theorems
  follow those explicit specifications faithfully over an arbitrary variable type `ι` (with
  `[Fintype ι]` required only for truth-table and full-cube bijections).
- **Direct algebraic verification of Rules 16–24**: All 24 rules of Table `ex:multip2` are
  verified directly in `BoolPoly ι` via the power-sum product identity `eq:FU-FV`
  (`BoolPoly.powerSum_mul_powerSum`) and the disjoint overlap decomposition
  `F_U * F_V = F_C + F_A * F_B + F_A * F_B * F_C` (`powerSum_mul_decomp`), establishing both
  semantic equivalence and exact atomic-term cardinality (`1` or `3`) for every rule.
