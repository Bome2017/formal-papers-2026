# On the Product of Coninvolutory Affine Transformations (`arXiv:2603.10719`)

Formalization of Sandipan Dutta, Krishnendu Gongopadhyay, and Rahul Mondal,
*On the Product of Coninvolutory Affine Transformations* (`arXiv:2603.10719v1`),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s and zero external axioms.

## Formalization Notes

Source version: `DGM-3.tex` (`arXiv:2603.10719v1`).
All main theorems (Theorems 1.2, 1.4, and 1.5), propositions, and lemmas of the paper hold as stated
and are proved unconditionally under standard Lean axioms. The two items below record minor
statement/formula discrepancies encountered in Section 3 of the compiled LaTeX source, together
with compiling Lean counterexamples and the sharp amended formulations.

### 1. Missing $A^{-1}$ factor in the printed adjoint action formula (Section 3, lines 566–569)

- **Source location**: `DGM-3.tex` (`arXiv:2603.10719v1`), Section 3,
  lines 566–569.
- **Note**: Using the faithful embeddings
  $\Theta(A, v) = \begin{pmatrix} A & v \\ 0 & 1 \end{pmatrix} \in \mathrm{GL}(n + 1, \mathbb{C})$
  and $\iota(X, u) = \begin{pmatrix} X & u \\ 0 & 0 \end{pmatrix} \in \mathfrak{gl}(n + 1, \mathbb{C})$,
  the display at lines 566–569 states
  \[
    \mathrm{Ad}_{(A, v)}(X, u) = \bigl(A X A^{-1},\; A(u - X v)\bigr).
  \]
  However, direct conjugation $\Theta(A, v)\,\iota(X, u)\,\Theta(A, v)^{-1}$ yields
  \[
    \mathrm{Ad}_{(A, v)}(X, u) = \bigl(A X A^{-1},\; A u - A X A^{-1} v\bigr),
  \]
  which differs from the printed expression whenever $A$ and $X$ do not cancel $A^{-1}$ on the
  right (in particular whenever $A \ne I_n$ and $X v \ne 0$). Moreover, the printed formula fails
  to define a group action of $\mathrm{Aff}(n, \mathbb{C})$ on $\mathfrak{aff}(n, \mathbb{C})$.
  Note that Lemma 3.5 (lines 601–607) in the paper itself follows from the true
  conjugation formula $(B N B^{-1},\; B x - B N B^{-1} w)$.
- **Lean counterexample**: `Papers.arxiv_2603_10719.source_adAction_formula_counterexample` in
  `Papers/arxiv_2603_10719/LieAlgebra.lean`, taking $n = 1$, $g = (2 I_1, 1) \in \mathrm{Aff}(1, \mathbb{C})$,
  and $X = (I_1, 0) \in \mathfrak{aff}(1, \mathbb{C})$, where the printed formula disagrees with
  $\Theta(g)\,\iota(X)\,\Theta(g)^{-1}$ and violates $\mathrm{Ad}_{g^2}(X) = \mathrm{Ad}_g(\mathrm{Ad}_g(X))$.
- **Formalized statement**: `Papers.arxiv_2603_10719.adAction`, verified to agree with
  $\mathrm{GL}(n + 1, \mathbb{C})$ conjugation (`affineLieEmbed_adAction`), satisfy the group
  action axioms (`adAction_one`, `adAction_mul`), intertwine the exponential map (`expAffLie_conj`),
  and yield Lemma 3.5 (`isStronglyAdjointCReal_iff`) verbatim.

### 2. Boundary case $r = 0$ in Remark 3.4 (Section 3, lines 581–599)

- **Source location**: `DGM-3.tex` (`arXiv:2603.10719v1`), Section 3,
  Remark 3.4, lines 581–599.
- **Note**: To illustrate that $\exp(A)$ can be $c$-reversible without $A$ being adjoint
  $c$-real, Remark 3.4 considers $A = \mathrm{diag}(r + 2\pi i, -r)$ for arbitrary $r \in \mathbb{R}$
  and states that $A$ is not adjoint $c$-real since $A \not\sim -\overline{A}$. When $r = 0$,
  however, $A = \mathrm{diag}(2\pi i, 0)$ satisfies $-\overline{A} = \mathrm{diag}(2\pi i, 0) = A$,
  so $(A, 0)$ is in fact strongly adjoint $c$-real (with coninvolutory witness $g = I$).
- **Lean counterexample**: `Papers.arxiv_2603_10719.isStronglyAdjointCReal_diag_zero` in
  `Papers/arxiv_2603_10719/LieAlgebra.lean`.
- **Formalized statement**: Adding the side condition $r \ne 0$, the determinant of $A$ has
  imaginary part $-2\pi r \ne 2\pi r = \mathrm{Im}\det(-\overline{A})$, so $(A, 0)$ is not adjoint
  $c$-real while $\exp(A, 0)$ is $c$-reversible (`not_isAdjointCReal_diag_counterexample` and
  `isCReversible_expAffLie_diag_counterexample` in `Papers/arxiv_2603_10719/LieAlgebra.lean`).

## Source & Attribution

- **Title**: *On the Product of Coninvolutory Affine Transformations*
- **Author(s)**: Sandipan Dutta, Krishnendu Gongopadhyay, Rahul Mondal
- **Copyright**: Copyright © 2026 Sandipan Dutta, Krishnendu Gongopadhyay, Rahul Mondal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.10719 (`arXiv:2603.10719v1`); arXiv math.GR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, propositions, theorems, remarks, and examples in
the compiled LaTeX source `DGM-3.tex` (`arXiv:2603.10719v1`), together
with self-contained proofs under standard Lean axioms of every cited linear-algebraic prerequisite:

- Complex Jordan normal form and unipotent Jordan normal form (Rodman) in
  `PaperLib/LinearAlgebra/Matrix/JordanNormalForm.lean`.
- Horn–Johnson's $S \overline{S}^{-1}$ factorization of coninvolutory matrices (Lemma 4.6.9) and
  the real Pascal involution reversing unipotent Jordan blocks in
  `PaperLib/LinearAlgebra/Matrix/Coninvolutory.lean`.
- The Abara–Merino–Paras characterization of $c$-reversible matrices as products of two
  coninvolutions, Fitting block-diagonal decomposition, and Sylvester equation vanishing in
  `PaperLib/LinearAlgebra/Matrix/ConinvolutoryTwo.lean`.
- Ballantine's theorem (1979, Theorem 5) expressing every complex matrix with $|\det A| = 1$ as a
  product of four coninvolutions, proved via a unit-circle lower-upper factorization induction in
  `PaperLib/LinearAlgebra/Matrix/ConinvolutoryFour.lean`.

Two minor formalization notes concerning Section 3 of `DGM-3.tex` (the printed adjoint action
formula at lines 566–569 and the $r = 0$ boundary case of Remark 3.4 at lines 581–599) are
documented with compiling Lean counterexamples and amended statements in
`## Formalization Notes`.

## Module Map & Source Correspondence

All paper-specific declarations live inside `namespace Papers.arxiv_2603_10719` on the canonical
Mathlib carrier `AffComplex n := (Fin n → ℂ) ≃ᵃ[ℂ] (Fin n → ℂ)`.

| Module | Source section (`DGM-3.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2603_10719/Basic.lean` | §1 (L269–281, L327–337, L349–350), §2 (L409–453) | `AffComplex`, `affOfPair`, `linearPart`, `transPart`, `affEquivSemidirect`, `conjGL`, `conjAff`, `IsConinvolution`, `IsCReversible`, `IsStronglyCReversible`, `IsConsimilar`, `equivalence_isConsimilar`, `IsProdConinvolutions`, `isCReversible_conj_iff` (Lemma 2.3), `isStronglyCReversible_conj_iff` (Lemma 2.3), `isStronglyCReversible_iff_isProdConinvolutions_two` (Lemma 2.4) |
| `Papers/arxiv_2603_10719/LieAlgebra.lean` | §3 (L458–476, L549–684) | `affineEmbed`, `AffLieAlgebra`, `affineLieEmbed`, `adAction`, `expAffLie`, `IsAdjointCReal`, `IsStronglyAdjointCReal`, `IsAdjointCReal.exp_isCReversible`, `IsStronglyAdjointCReal.exp_isStronglyCReversible`, `not_isAdjointCReal_diag_counterexample` (Remark 3.4), `isCReversible_expAffLie_diag_counterexample` (Remark 3.4), `isStronglyAdjointCReal_iff` (Lemma 3.5), `isStronglyAdjointCReal_jordanBlock_zero` (Lemma 3.6), `isStronglyCReversible_jordanBlock_one` (Lemma 3.7), `isStronglyCReversible_of_isUnipotent` & `isProdConinvolutions_two_of_isUnipotent` (Proposition 3.8), `source_adAction_formula_counterexample`, `isStronglyAdjointCReal_diag_zero` |
| `Papers/arxiv_2603_10719/TwoConinvolutions.lean` | §1 (Theorem 1.2, L309–321), §3 (L480–547, L686–771) | `isCReversible_affOfPair_iff` (Lemma 3.1), `isStronglyCReversible_affOfPair_iff` (Lemma 3.2), `exists_conj_decomp_no_eig_one_unipotent` (Lemma 3.3), `exists_conj_transPart_zero_of_isUnit_sub_one` (Lemma 3.3), `theorem_one_tfae` (Theorem 1.2), `isCReversible_iff_isStronglyCReversible`, `isCReversible_iff_isProdConinvolutions_two`, `isCReversible_iff_linearPart_isConjReversible`, `isProdConinvolutions_two_iff_linearPart_isConjReversible`, `theorem_one_nonvacuity_witness` |
| `Papers/arxiv_2603_10719/ThreeFourConinvolutions.lean` | §1 (Theorems 1.4 and 1.5, L339–350), §4 (L772–881), §5 (L882–976) | `isProdConinvolutions_odd_of_isConsimilar` (Lemma 4.1), `isConinvolution_iff_exists_mul_inv_conjAff` (Lemma 4.3), `isProdConinvolutions_three_iff_exists_isConsimilar_two` (Theorem 1.4), `isProdConinvolutions_even_conj_iff` (Lemma 5.1), `isConinvolution_translation_iff` (Example 5.3), `conj_translation_eq`, `translation_conj_add_star_eq`, `not_conj_invariant_isConinvolution`, `isProdConinvolutions_four_of_norm_det_eq_one` (Theorem 1.5), `exists_le_four_isProdConinvolutions_of_norm_det_eq_one`, `isProdConinvolutions_four_iff_norm_det_eq_one`, `not_isProdConinvolutions_of_norm_det_ne_one`, `theorem_two_nonvacuity_witness`, `theorem_three_nonvacuity_witness` |
| `Papers/arxiv_2603_10719.lean` | Full paper entrypoint | Re-exports all four paper modules |
