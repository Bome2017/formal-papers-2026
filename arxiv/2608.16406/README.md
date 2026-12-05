# SATisfying the High School Identities but not Wilkie's Identity (`arXiv:2608.16406`)

Lean 4 (`v4.36.0`) formalization of Agon Hajdari and Johannes Niederhauser, *SATisfying the High
School Identities but not Wilkie's Identity* (`arXiv:2608.16406`), proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *SATisfying the High School Identities but not Wilkie's Identity*
- **Author(s)**: Agon Hajdari, Johannes Niederhauser
- **Copyright**: Copyright © 2026 Agon Hajdari, Johannes Niederhauser (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.16406 (`arXiv:2608.16406`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization covers all algebraic foundations, structural pruning lemmas, 12-element
countermodel verification, the direct CNF SAT encoding, equisatisfiability, exact variable and
clause counts, asymptotics, Table 2 instance sizes, and the certified LRAT/LRUP unsatisfiability
bridge from Sections 2–4 of `arXiv:2608.16406`:

- **Algebraic framework & equational soundness (`Defs.lean`)**: signature `{+, ·, exp, 1}`,
  the eleven High School Identities (HSI), equational derivability (`HSIDerives`) and soundness
  (`hsiDerives_sound`), Wilkie's identity (`SatisfiesWilkie`), Gurevič–Burris algebras
  (`IsGBA`, `ExistsGBAOfCard`), and verification that `(ℕ, +, ·, exp, 1)` satisfies both HSI
  (`nat_isHSIAlgebra`) and Wilkie's identity (`nat_satisfiesWilkie`).
- **Structural constraints & pruning lemmas (`Pruning.lean`)**: pure equational proofs of the
  universal identity `P · S = Q · R`, Zhang's five divisibility lemmas `(L1)`–`(L5)`
  (`lemma_L1`–`lemma_L5`), Burris–Lee's constraints (`1, 2, 3` pairwise distinct and `a, b` not
  integers), Zhang's seventeen integer-collapse lemmas `(M01)`–`(M17)` (`lemma_M01`–`lemma_M17`),
  the minimum-size bound `5 ≤ card A` (`five_le_card_of_gba`), the canonical `Fin n` relabeling
  theorem (`exists_canonical_gba_on_fin`), and a pure algebraic proof that no GBA of size
  `n ≤ 5` exists (`no_gba_of_card_le_five`).
- **12-element countermodels & Table 1 audit (`Table12.lean`)**: audit of the literal printed
  Table 1 (`table1Raw_not_isHSIAlgebra`), its uniquely forced HSI repair (`table1Repaired`,
  `table1Repaired_unique`), verification that `table1Repaired` is a 12-element GBA refuting
  Wilkie's identity at `(4, 5)` (`table1Repaired_isGBA`, `exists_gba_card_12`), semantic
  non-derivability of Wilkie's identity from HSI (`wilkie_not_hsiDerivable`), and a second
  provably non-isomorphic 12-element GBA (`exists_two_nonisomorphic_gba_card_12`).
- **SAT encoding, equisatisfiability & certified LRAT bridge (`SATDefs.lean`, `SATEncoding.lean`)**:
  exact CNF encoding built on `Cslib.Logic.PL.CNF` (`CslibFrontier.Logics.Propositional.CNF`),
  exact integer variable and clause count formulas, equisatisfiability for every `n ≥ 5`
  (`wilkieCNF_satisfiable_iff`, `wilkieCNFNat_satisfiable_iff`), an unconditional satisfiability
  witness at `n = 12` (`wilkieCNF_12_satisfiable`), and the certified LRAT/LRUP unsatisfiability
  bridge (`no_gba_of_checkLRAT`) via `Cslib.Logic.PL.CNF.not_satisfiable_of_checkLRAT`.
- **Rational counts, asymptotics & Table 2 (`EncodingSize.lean`)**: rational formulas for `F(n)`
  and `C(n)`, asymptotic orders `V(n) = Θ(n^3)` (`varCount_isTheta`) and `C(n) = Θ(n^7)`
  (`clauseCount_isTheta`), and all seven rows of Table 2 for `n = 5, …, 11` (`table2_sizes`).

**Scope boundaries:**
- The empirical SAT solver benchmarks (Tables 3–4, Section 4) and replaying the external Zenodo
  LRUP/LRAT UNSAT certificates (`doi:10.5281/zenodo.18568303`, up to 63,811,234 clauses at
  `n = 11`, verified externally in 50.0 min using `lrat_isa`) are not bundled in the arXiv source
  and exceed in-kernel Lean reduction. Unconditional non-existence of GBAs is proved algebraically
  in Lean for `n ≤ 5` (`no_gba_of_card_le_five`), while for arbitrary `n ≥ 5` the formalization
  proves the complete certified reduction `no_gba_of_checkLRAT`.
- The previously known Burris–Yeats (2001) 12-element countermodel is cited externally
  (`[burris2005saga]`) and not printed in `main.tex`; the formalization instead proves
  non-isomorphism between two explicit 12-element GBAs (`table1Repaired` and `table1Variant`).

## Formalization Notes

1. **Table 1 exponentiation table (`tab:operations-12`, `main.tex:160–219`, `arXiv:2608.16406`)**:
   In the literal exponentiation table printed in `main.tex:201–216` (`table1Raw`), two rows do
   not satisfy the High School Identities:
   - Row `7` (0-indexed `6`, `main.tex:210`) is printed as all `7`s, whereas `table1Mul 7 7 = 11`
     (`main.tex:192`), violating `x^(y + z) = x^y · x^z` at `(7, 1, 1)`
     (`7^(1 + 1) = 7 ≠ 11 = 7^1 · 7^1`; `Papers.arxiv_2608_16406.table1Raw_fails_exp_add`) and
     violating `(x^y)^z = x^(y · z)` at `(2, 4, 2)` since `2^4 = 7` and `4 · 2 = 10` give
     `(2^4)^2 = 7 ≠ 11 = 2^10` (`Papers.arxiv_2608_16406.table1Raw_fails_exp_exp_2_4_2`).
   - Row `8` (0-indexed `7`, `main.tex:211`) has `exp(8, 4) = exp(8, 8) = 11`, whereas `3^5 = 8`,
     `5 · 4 = 5 · 8 = 12`, and `3^12 = 12`, violating `(x^y)^z = x^(y · z)` at `(3, 5, 4)` and
     `(3, 5, 8)` (`Papers.arxiv_2608_16406.table1Raw_fails_exp_exp_3_5_4`,
     `Papers.arxiv_2608_16406.table1Raw_fails_exp_exp_3_5_8`).

   `Papers.arxiv_2608_16406.table1Raw_not_isHSIAlgebra` proves unconditionally under standard
   Lean axioms that `table1Raw` is not an HSI-algebra. Since `2^4 = 7` and `3^5 = 8` appear in
   rows `2` and `3`, the identity `(x^y)^z = x^(y · z)` uniquely determines every entry of rows
   `7` and `8` (`Papers.arxiv_2608_16406.table1Repaired_unique`): row `7` must be
   `[7, 11, 11, …, 11]` and row `8` must have `exp(8, 4) = exp(8, 8) = 12`. The resulting repaired
   table `table1Repaired` satisfies all eleven HSI axioms (`table1Repaired_isHSIAlgebra`) and
   falsifies Wilkie's identity at `(4, 5)` with `LHS = 11 ≠ 12 = RHS`
   (`table1Repaired_wilkie_eval_4_5`, `table1Repaired_isGBA`).

2. **Guarded integer-collapse clauses (`main.tex:434–440, 477–480`, `arXiv:2608.16406`)**:
   In Section 3, `main.tex:438` sketches the guarded form of `(M05)`, `(M06)`, `(M11)`, `(M14)`,
   and `(M17)` schematically as `¬v_{a^2=k} ∨ ¬v_{t=k} ∨ ¬v_{u=k}`. To faithfully encode the
   intended inequalities while matching the exact reported clause count `n^2 + 8n + 8`
   (`main.tex:477`) and `P(n) = 4n^3 + n^2 + 9n + 8` (`main.tex:480`), `pruningClauses` uses the
   standard guarded operation clauses: `8` unit clauses for `(M01)`–`(M04)` and `(M07)`–`(M10)`,
   `8n` binary clauses for `(M05)`, `(M06)`, `(M11)`–`(M13)`, `(M15)`–`(M17)`, and `n^2` ternary
   clauses `¬v_{a^2=j} ∨ ¬v^×_{j,a,k} ∨ ¬v^+_{1,a,k}` for `(M14)` (`a^2 · a ≠ 1 + a`).

## Module Map

| Module | Contents | Source lines (`main.tex`) |
| :--- | :--- | :--- |
| `Papers.arxiv_2608_16406.Defs` | HSI signature, axioms, equational soundness, Wilkie's identity, `ℕ` model | `81–158` |
| `Papers.arxiv_2608_16406.Pruning` | Burris–Lee constraints, `(L1)`–`(L5)`, `(M01)`–`(M17)`, canonical relabeling, `n ≤ 5` | `222–294` |
| `Papers.arxiv_2608_16406.Table12` | Table 1 disproof, unique repair, Wilkie non-derivability, non-isomorphic GBAs | `136–219, 550–566` |
| `Papers.arxiv_2608_16406.SATDefs` | `Cslib.Logic.PL.CNF` variables, six clause families, eval lemmas, exact integer lengths | `277–487` |
| `Papers.arxiv_2608_16406.SATEncoding` | Equisatisfiability (`n ≥ 5`), `n = 12` witness, certified LRAT bridge | `277–442, 526–542` |
| `Papers.arxiv_2608_16406.EncodingSize` | Rational `F(n)` & `C(n)`, `Θ(n^3)` / `Θ(n^7)` asymptotics, Table 2 (`n = 5..11`) | `444–509` |
| `Papers.arxiv_2608_16406` | Root re-export umbrella | — |
