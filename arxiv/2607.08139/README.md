# arXiv:2607.08139 — Invertibility of Anticommutator and Commutators of Higher Degree of $n$-potent Elements

## Formalization Notes

Source examined: `main.tex` (`arXiv:2607.08139`, 2026-07-09),
compiled sections up to `\end{document}` (excluding `%`-commented draft blocks).

### Note

#### 1. Part (4)(b) of Theorem 2.17 (`main.tex:568`)

- **Compiled source statement**: Under the hypotheses that $S$ is a commutative ring with only
  trivial idempotents and $A, B \in M_2(S)$ are tripotents with $\det(B) = 0$ and $\det(A)$ a unit
  in $S$, Part (4)(b) states:
  > If any of $-B^3 + I - [A, B]_2^L$ or $-B^3 + I - [A, B]_2^R$ is not a unit in $M_2(S)$ then
  > either $\langle A, B \rangle_3$ or $[A, B]_3^R$ and $[A, B]_3^L$ are not units in $M_2(S)$.
- **Note**: Because $A^2 = I$ when $\det(A)$ is a unit and $A^3 = A$, the
  factorization identities parallel to Part (3) (`main.tex:582–583`) and Part (4)(a)
  (`main.tex:567`) are
  $$(A + B)(A - B) = -B^2 + I - [A, B]_2^L, \qquad (A - B)(A + B) = -B^2 + I - [A, B]_2^R.$$
  Replacing $B^2$ by $B^3$ yields $-B + I - [A, B]_2^{L,R}$ (since $B^3 = B$), which is not
  equivalent to invertibility of $(A + B)(A - B)$ or $(A - B)(A + B)$ and makes the literal
  Part (4)(b) implication false.
- **Lean counterexample (`Papers/arxiv_2607_08139/TrivialIdempotents.lean`)**:
  `Papers.arxiv_2607_08139.matrix_fin_two_tripotent_det_unit_zero_part_b_counterexample` proves that in
  $M_2(\mathbb{Z}/3\mathbb{Z})$, where $\mathbb{Z}/3\mathbb{Z}$ is a nontrivial commutative ring
  with only trivial idempotents (`OnlyTrivialIdempotents (ZMod 3)` and `Nontrivial (ZMod 3)`),
  the matrices
  $$A = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}, \qquad B = \begin{pmatrix} 0 & 0 \\ 0 & -1 \end{pmatrix}$$
  satisfy $A^3 = A$, $B^3 = B$, $\det(B) = 0$, and $\det(A) = -1 \in (\mathbb{Z}/3\mathbb{Z})^\times$,
  neither $-B^3 + I - [A, B]_2^L$ nor $-B^3 + I - [A, B]_2^R$ is a unit (both have determinant $0$
  in $\mathbb{Z}/3\mathbb{Z}$), yet $\langle A, B \rangle_3$, $[A, B]_3^L$, and $[A, B]_3^R$ are
  all units in $M_2(\mathbb{Z}/3\mathbb{Z})$.
- **Amended theorem (`Papers/arxiv_2607_08139/TrivialIdempotents.lean`)**:
  `Papers.arxiv_2607_08139.matrix_fin_two_tripotent_det_unit_zero_part_b` proves the intended
  statement with $-B^2 + I - [A, B]_2^L$ and $-B^2 + I - [A, B]_2^R$ (and without needing to
  assume $\det(B) = 0$ or `OnlyTrivialIdempotents S`, since only $A^2 = I$ is used).

### Formalization and Typographical Notes

The remaining items below are minor typographical slips or standard standing conventions in
`main.tex` whose mathematical intent is clear from context and proofs; none produces a false
statement once the intended reading or standard convention is used:

1. **Matrix size typo (`main.tex:554`)**: The opening sentence of Theorem 2.17
   writes "$A \in M_2(S)$ for any $m \ge 1$" where $M_m(S)$ is used in the proof. The formalization
   proves the $m \times m$ claim in `Papers.arxiv_2607_08139.det_eq_zero_or_isUnit_of_isNPotent_matrix`
   and specializes to $2 \times 2$ in
   `Papers.arxiv_2607_08139.det_eq_zero_or_isUnit_of_isNPotent_matrix_fin_two`.
2. **Repeated $\det(A)$ in Part (2) (`main.tex:556`)**: Part (2) states "If $\det(A)$ and $\det(A)$
   are units in $S$" whereas the proof uses $\det(A)$ and $\det(B)$ being units. Over a commutative
   ring with only trivial idempotents, `IsUnit A.det` alone already suffices (if $\det(B) = 0$, the
   result follows by reducing modulo maximal ideals to $2 \times 2$ matrices over fields). The
   formalization proves both the literal single-determinant version
   (`Papers.arxiv_2607_08139.matrix_fin_two_tripotent_det_unit_equiv`) and the two-determinant
   version over an arbitrary commutative ring
   (`Papers.arxiv_2607_08139.matrix_fin_two_tripotent_det_both_unit_equiv`).
3. **Standing ring nontriviality ($0 \neq 1$) in Parts (1) and (4) (`main.tex:533, 536`)**:
   `Papers.arxiv_2607_08139.higherAnticommutator_eq_zero_not_isUnit` and
   `Papers.arxiv_2607_08139.higherAnticommutator_neg_one_one_not_isUnit` include `[Nontrivial S]`
   so that $0$ is not a unit in $S$.
4. **Standing exponent conventions ($n \ge 2$, $m \ge 1$)**: Throughout the paper, "$n$-potent"
   assumes $n \ge 2$ (`main.tex:272, 306, 591, 616`), and Lemma 2.8
   (`main.tex:433`) considers positive powers $x^m$ ($m \ge 1$, avoiding $m = 0$ when $n = 2$, where
   $0 \equiv 1 \pmod 1$ holds while $x^0 = 1$ need not equal $x$).
5. **Proof-only typographical slips**: In the proof texts (outside theorem statements),
   `main.tex:368, 377` write $[a,b]_n^{L,R}$ at $n=3$, `main.tex:436` writes $1 \le r < n-1$,
   `main.tex:452` writes $(a+b+1)$ for $(a+b-1)$, `main.tex:623` writes $D_n(S)$ for $D_m(S)$,
   `main.tex:650` writes $D_n(S)$ for $T_m(S)$, and `main.tex:623–626, 635–638, 650–651, 687, 693–698`
   write anticommutator notation ($\langle a, b \rangle_n$, $\langle A, B \rangle_n$,
   $\langle r_1, r_2 \rangle_n$, $\langle s_1, s_2 \rangle_n$) in the proofs for Property $K_n$.
   All formal theorems and proofs handle these cleanly.

## Source & Attribution

- **Title**: *Invertibility of Anticommutator and Commutators of Higher Degree of $n$-potent Elements*
- **Authors**: Vivek Bhabani Lama, Suhas B N
- **Copyright**: Copyright © 2026 Vivek Bhabani Lama and Suhas B N (retained by the original authors under the CC BY 4.0 license).
- **Source**: <https://arxiv.org/abs/2607.08139> (`arXiv:2607.08139`, 2026-07-09; staged source in `main.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (full legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: Both the source preprint and this adapted formalization are provided without warranties of any kind (see Section 5 of the CC BY 4.0 Legal Code at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation & Non-Endorsement Notice**: The Lean 4 modules (`Papers/arxiv-2607.08139.lean` and `Papers/arxiv-2607.08139/*.lean`), this `README.md` constitute an AI-generated adapted formalization translating the mathematical definitions, statements, and proofs of the source preprint into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Complete formalization of all compiled definitions, remarks, examples, lemmas, theorems, and corollaries in Sections 1–3 of `main.tex` (`arXiv:2607.08139`).
- **Formalization note & Witnesses**: Part (4)(b) of Theorem 2.17 contains a verified exponent discrepancy (`-B^3` instead of `-B^2`), for which `TrivialIdempotents.lean` supplies both a compiling counterexample in $M_2(\mathbb{Z}/3\mathbb{Z})$ and the amended theorem (see `## Formalization Notes`). Each main theorem family is accompanied by concrete non-vacuity witnesses over `Matrix (Fin 2) (Fin 2) ℚ`, `ZMod 3`, `ZMod 6`, `ZMod 13`, `D_m(S)`, `T_m(S)`, and `FormalTriangular S₁ S₂ M`.

## Module Overview & Source Correspondence

| Module | Coverage | Source labels (`main.tex`) |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2607_08139/Defs.lean) | `IsNPotent`, `higherAnticommutator`, `higherLeftCommutator`, `higherRightCommutator`, noncommutative `wordProd` and word sums, `OnlyTrivialIdempotents`, `IsGenuineTripotent`, `HasNoGenuineTripotents`, `PropertyK`, `PropertyKBar`, geometric-sum and homomorphism APIs | Section 1 (`n`-potents), `DEF: Anticommutator of Higher degree`, `remark on anti-commutator` (2)–(3), `DEF: commutators of higher degree`, `REM: Remark on commutators of higher degree` (3), `DEF: Ring with only trivial Idempotents`, `DEF: Genuine Tripotents`, `DEF: Property Kn`, `DEF: Property Kn bar` |
| [HigherCommutators.lean](Papers/arxiv_2607_08139/HigherCommutators.lean) | Word-sum characterizations, degree-3 example evaluation, Theorem A (anticommutator vs. left/right commutators for `n`-potents) and degree-2 corollary, periodicity of powers $x^m = x$, Theorem B (degree-$n$ vs. degree-$m$ invertibility) and idempotent corollary, plus `M_2(ℚ)` witnesses | `remark on anti-commutator` (1), `REM: Remark on commutators of higher degree` (1)–(3), `EG: Example to show definition and remark are same...`, `THM: Invertability of anticommutator vs commutator` (Theorem A), `COR: Corollary for anticommutator vs commutator for n=2`, `LEM: when is x^k=x?`, `THM: Higher vs Lower` (Theorem B), `COR: Higher vs Lower for Idempotents` |
| [TrivialIdempotents.lean](Papers/arxiv_2607_08139/TrivialIdempotents.lean) | `n`-potents and absence of genuine tripotents in rings with only trivial idempotents, unity anticommutators, 5-case invertibility classification, $2 \times 2$ matrix determinant dichotomy and degree-3 tripotent invertibility cases (1)–(4), repaired part (4)(b) and `ZMod 3` counterexample, plus finite-ring and `M_2(ℚ)` witnesses | `LEM: n-potents in rings with only trivial idempotents`, `Cor: Ring with only trivial idempotents has no genuine tripotents`, `LEM: Commutators and Anticommutators that include Unity`, `THM: Commutators and Anticommutators in Rings with only trivial idempotents`, `THM: Commutators and Anticommutators in matrix rings over Rings with only trivial idempotents` |
| [MatrixSubrings.lean](Papers/arxiv_2607_08139/MatrixSubrings.lean) | Degree-2 characterizations `K_2` and `\overline{K_2}`, implication `K_2 → \overline{K_2}`, inheritance on subrings, invariance for `D_m(S)` (`Matrix.constDiagUpperTriangularSubring`), `T_m(S)` (`Matrix.upperTriangularSubring`), and formal triangular matrix rings (`FormalTriangular`), plus positive and negative witnesses | `REM: K_n and K_n bar`, `THM: Property Kn for D_m(S)`, `LEM: Kn and Kn bar on subrings`, `THM: Property Kn for T_m(S)`, `COR: Property K2 for T_m(S)`, `THM: Property Kn for triangular matrix rings`, `COR: Property K2 for triangular matrix rings` |
| [../arxiv-2607.08139.lean](Papers/arxiv_2607_08139/) | Umbrella module re-exporting all four formalization modules | All compiled results of `arXiv:2607.08139` |

## Building & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2607_08139'
```
