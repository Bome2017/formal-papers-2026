# Formalization of *Pseudo-Euclidean Novikov Superalgebras: Structure and Properties* (`arXiv:2605.20775`)

Lean 4 formalization of Saïd Benayadi, Sofiane Bouarroudj, and Hamza El Ouali,
*Pseudo-Euclidean Novikov Superalgebras: Structure and Properties* (`arXiv:2605.20775`,
DOI `10.1016/j.bulsci.2026.103971`).

## Scope

All definitions, propositions, lemmas, theorems, corollaries, and examples in the compiled TeX
source `Main-New.tex` (Sections 2–6) are formalized completely
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry` and
no custom axioms.

Nine mathematical discrepancies discovered in the compiled source text are documented with exact
locations, compiling counterexamples (`Papers/arxiv_2605_20775/Errata.lean`), and sharp repaired
statements in [Formalization Notes](#formalization-notes). In particular, while the two
2-dimensional admissible-data propositions (Section 6.2) omit nilpotent skew-symmetric
endomorphisms and the odd double-extension theorem for odd bases (Section 4.3.4) drops the central
scalar term $+\lambda e$, the downstream 4-dimensional even and odd classifications over an
algebraically closed field of characteristic zero (Section 6.2) hold verbatim once those repaired
families are routed by explicit basis changes into $\mathcal{A}_{12}^4, \mathcal{A}_{13}^4$ and
$\mathcal{A}_{15}^4, \mathcal{A}_{18}^4, \mathcal{A}_{19}^4$, respectively.

## Module Structure

All declarations reside in `namespace Papers.arxiv_2605_20775` and are exported via the root
module [`Papers/arxiv_2605_20775.lean`](Papers/arxiv_2605_20775/):

| Module | Paper Section | Main Formalized Content |
| :--- | :--- | :--- |
| `SuperBilin.lean` | Preliminaries | Superspace bilinear forms, orthogonality, super-adjoints, dual gradings, `ParityShift` |
| `Defs.lean` | Sections 2 & 3.1 | Novikov, `L`-, `R`-, `LR`-, left-Leibniz, and pseudo-Euclidean Novikov superalgebras; normalizers; ideals; derived/nilpotent series; `PseudoEuclideanIso` |
| `Background.lean` | Section 2 | Superdimension constraints lemma, `LR`-superalgebra proposition, Levi-Civita product proposition, flatness equivalence |
| `NovikovStructure.lean` | Section 3.1 (Part 1) | Tensor-product construction, key vanishing lemma (`(u • v) • w = 0`), Novikov/`LR`/left-Leibniz `L`-superalgebra equivalence proposition and right-symmetric corollary, `2`-step solvability |
| `MilnorStructure.lean` | Section 3.1 (Part 2) | Nilpotency equivalences proposition, orthogonal normalizer identities, derived-ideal properties proposition, Milnor superalgebra definition and structure proposition, nondegenerate-square theorem, nilpotency dichotomy corollary |
| `Representations.lean` | Section 3.2 (Part 1) | Representation definitions, left-symmetric and left-Leibniz `L`-superalgebra representation characterizations, adjoint representation, associated product `⋆` proposition (with minor typo repair in part (b)), `2`-step nilpotent Lie correspondence, and repaired coincidence remark |
| `DualRepresentations.lean` | Section 3.2 (Part 2) | Dual representations, dual-representation proposition and remark, bimodule-isomorphism proposition, repaired pseudo-Euclidean existence theorem and bimodule corollary |
| `CotangentExtensions.lean` | Section 3.2 (Part 3) | Even cotangent extension `T*(A)` theorem and corollary, repaired purely-even odd cotangent example, repaired parity-shifted dual representation proposition, odd cotangent extension `(Π T*)(A)` theorem and corollary |
| `DoubleExtensionsBase.lean` | Sections 4.1–4.2 | Central extensions, almost semi-direct products, unified double-extension carrier and bilinear form |
| `DoubleExtensionsEven.lean` | Section 4.3 (Even base) | Even and odd central-extension / semi-direct-product lemmas, even double-extension theorem, non-nilpotency remark, repaired odd semi-direct-product lemma and odd double-extension theorem, nilpotency proposition |
| `DoubleExtensionsOdd.lean` | Section 4.3 (Odd base) | Even double-extension theorem for odd bases, odd central-extension lemma, repaired odd semi-direct-product lemma and odd double-extension theorem (with central scalar `λ`), nilpotency proposition |
| `InductiveStructure.lean` | Section 5 | Repaired isotropic-ideal reduction proposition, even and repaired odd converse double-extension theorems, even and repaired odd nilpotent inductive-chain corollaries, even and odd Milnor reduction theorems |
| `ClassificationNonDegBase.lean` | Section 6.1 (Part 1) | Coordinate framework; nondegenerate even classification proposition (dims `≤ 3`, models `A^3_2`, `A^3_3`, `A^3_4`); nondegenerate odd classification theorem (dims `≤ 4`, model `A^4_6`) |
| `ClassificationNonDegDim4.lean` | Section 6.1 (Part 2) | Coordinate models `A^4_2`–`A^4_5` and 4-dimensional even non-degenerate classification theorem (Section 6.1) |
| `AdmissibleDim2.lean` | Section 6.2 (Part 1) | Model `A_2^2(α)`, 2-dimensional degenerate classification proposition, repaired 2-dimensional even and odd admissible-data propositions, admissible-data proposition on `A_2^2(α)` |
| `ClassificationDegEven.lean` | Section 6.2 (Part 2) | Models `A^3_5`, `A^3_6`, `A^4_7`–`A^4_{13}`; 3-dimensional and 4-dimensional even degenerate classifications (Section 6.2) |
| `ClassificationDegOdd.lean` | Section 6.2 (Part 3) | Models `A^4_{14}`–`A^4_{19}`; 4-dimensional odd degenerate classification theorem and full 4-dimensional odd classification (Section 6.2) |
| `Errata.lean` | Errata | Compiling counterexamples for all 9 verified source discrepancies listed in [Formalization Notes](#formalization-notes) |

## Source & Attribution

- **Title**: *Pseudo-Euclidean Novikov Superalgebras: Structure and Properties*
- **Author(s)**: Saïd Benayadi, Sofiane Bouarroudj, Hamza El Ouali
- **Copyright**: Copyright © 2026 Saïd Benayadi, Sofiane Bouarroudj, Hamza El Ouali (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.20775 (`arXiv:2605.20775`); DOI: https://doi.org/10.1016/j.bulsci.2026.103971; Bulletin des Sciences Mathématiques
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This section records mathematical discrepancies found in the compiled TeX source
`Main-New.tex` of Saïd Benayadi, Sofiane Bouarroudj, and Hamza El
Ouali, *Pseudo-Euclidean Novikov Superalgebras: Structure and Properties* (`arXiv:2605.20775`,
DOI `10.1016/j.bulsci.2026.103971`), together with the corresponding compiling counterexamples in
`Papers/arxiv_2605_20775/Errata.lean` and the repaired statements formalized in this project.

---

### 1. Existence of pseudo-Euclidean forms theorem and its bimodule corollary (Section 3.2, lines 1549–1690)

- **Compiled statement**: The existence theorem (lines 1549–1562) asserts that for a
  finite-dimensional Novikov superalgebra $(\mathcal{A}, \bullet)$, there exists a non-degenerate
  supersymmetric bilinear form $\langle\cdot,\cdot\rangle : \mathcal{A} \times \mathcal{A} \to
  \mathbb{K}$ making $(\mathcal{A}, \bullet, \langle\cdot,\cdot\rangle)$ a pseudo-Euclidean
  Novikov superalgebra if and only if there exists a homogeneous linear isomorphism
  $\Phi : \mathcal{A} \to \mathcal{A}^*$ satisfying
  $\Phi(\mathcal{L}_u^\bullet(a)) = (-1)^{|\Phi||u|}(\mathcal{L}_u^\bullet)^*(\Phi(a))$ and
  $\Phi(\mathcal{R}_u^\bullet(a)) = -(-1)^{|\Phi||u|}(\mathcal{L}_u^\star)^*(\Phi(a))$ for an
  antisymmetric product $\star$. The Corollary at lines 1683–1690 restates this equivalence in
  bimodule language.
- **Discrepancy**: In the reverse direction, an arbitrary homogeneous bimodule isomorphism
  $\Phi : \mathcal{A} \to \mathcal{A}^*$ need not yield a supersymmetric bilinear form when the
  superdimension of $\mathcal{A}$ violates the superdimension constraints lemma (Section 2.1: even
  $\dim \mathcal{A}_1$ for an even form; $\dim \mathcal{A}_0 = \dim \mathcal{A}_1$ for an odd
  form). In particular, on the $(0|1)$-dimensional purely odd trivial Novikov superalgebra
  $(\mathcal{A}, \bullet = 0, \star = 0)$, an even bimodule isomorphism
  $\Phi : \mathcal{A} \to \mathcal{A}^*$ exists, yet no pseudo-Euclidean superspace structure of
  either parity exists because $\dim \mathcal{A}_1 = 1$ is odd and
  $\dim \mathcal{A}_0 = 0 \neq 1 = \dim \mathcal{A}_1$.
- **Counterexample**: `Papers.arxiv_2605_20775.erratum_thm7_11_counterexample` in
  `Papers/arxiv_2605_20775/Errata.lean`.
- **Repaired statement**: `exists_isPseudoEuclideanNovikovSuper_iff` and
  `exists_isPseudoEuclideanNovikovSuper_iff_isSuperBimoduleIso` in
  `Papers/arxiv_2605_20775/DualRepresentations.lean` include the necessary and sufficient
  superdimension constraint (`Even (finrank K (𝒜 1))` for `p = 0`;
  `finrank K (𝒜 0) = finrank K (𝒜 1)` for `p = 1`).

---

### 2. Odd cotangent extension example for purely even algebras (Section 3.2, lines 1761–1777)

- **Compiled statement**: The Example at lines 1761–1777 starts from an arbitrary ordinary Novikov
  algebra $(\mathcal{A}, \bullet)$ together with $\star$ satisfying identities (a), (c), (d), and
  (e) of the associated-product proposition (Section 3.2), and claims that the cotangent extension
  $(\mathcal{H} = \mathcal{A} \oplus \mathcal{A}^*, *, \langle\cdot,\cdot\rangle_c)$ is an odd
  pseudo-Euclidean Novikov superalgebra.
- **Discrepancy**: Because every pseudo-Euclidean Novikov superalgebra is a left-Leibniz
  $\mathcal{L}$-superalgebra (in particular $(u \bullet v) \bullet w = 0$), the base algebra
  $(\mathcal{A}, \bullet)$ must be a left-Leibniz $\mathcal{L}$-algebra rather than an arbitrary
  Novikov algebra. On the 1-dimensional commutative associative algebra $\mathbb{K}$ with
  $1 \bullet 1 = 1$ and $\star = 0$, $(\mathbb{K}, \bullet)$ is Novikov and $\star = 0$ satisfies
  (a), (c), (d), and (e), yet $((1 + 0) * (1 + 0)) * (1 + 0) = (1 + 0) \neq 0$, so
  $(\mathcal{H}, *, \langle\cdot,\cdot\rangle_c)$ is not pseudo-Euclidean Novikov.
- **Counterexample**: `Papers.arxiv_2605_20775.erratum_example_L1761_counterexample` in
  `Papers/arxiv_2605_20775/Errata.lean`.
- **Repaired statement**: `isPseudoEuclideanNovikovSuper_evenAlgebraOddCotangent` in
  `Papers/arxiv_2605_20775/CotangentExtensions.lean` assumes that $(\mathcal{A}, \bullet)$ is a
  left-Leibniz $\mathcal{L}$-algebra.

---

### 3. Parity-shifted dual representation proposition and odd cotangent extension theorem (Section 3.2, lines 1784–1827)

- **Compiled statement**: Lines 1789–1791 define the parity-shifted dual representation without a
  sign twist: $(\phi^*)^\Pi(u) = \Pi \circ \phi^*(u) \circ \Pi$. The parity-shifted dual
  representation proposition (lines 1793–1800) and the odd cotangent extension theorem
  (lines 1801–1827) use this unshifted action to construct an odd pseudo-Euclidean left-Leibniz
  $\mathcal{L}$-superalgebra on $(\Pi T^*)(\mathcal{A}) = \mathcal{A} \oplus \Pi(\mathcal{A}^*)$.
- **Discrepancy**: Without the Manin parity-shift sign $(-1)^{|u|}$ in
  $(\phi^*)^\Pi(u)(\Pi f) = (-1)^{|u|} \Pi(\phi^*(u)(f))$, left multiplication fails
  $\langle\cdot,\cdot\rangle_c$-antisymmetry for odd $u \in \mathcal{A}_1$. On the
  $(1|1)$-dimensional left-Leibniz $\mathcal{L}$-superalgebra $\mathcal{A}_2^2(1)$
  ($f_1 \bullet f_1 = e_1$) with $\star = 0$, evaluating at $u = f_1$, $v = f_1$,
  $w = \Pi(e_1^*)$ gives $\langle (f_1 * f_1), \Pi(e_1^*) \rangle_c = 1$ whereas
  $-(-1)^{|f_1||f_1|} \langle f_1, f_1 * \Pi(e_1^*) \rangle_c = -1$.
- **Counterexample**: `Papers.arxiv_2605_20775.erratum_constriction1_counterexample` in
  `Papers/arxiv_2605_20775/Errata.lean`.
- **Repaired statement**: `parityShiftDualAction`, `isLeftLeibnizLSuperRep_parityShiftDual`,
  `oddCotangentExtension_theorem`, and `oddCotangentExtension_of_isPseudoEuclideanNovikovSuper` in
  `Papers/arxiv_2605_20775/CotangentExtensions.lean` incorporate the Manin sign $(-1)^{|u|}$.

---

### 4. Odd semi-direct product lemma and odd double-extension theorem for even bases (Section 4.3, lines 2177–2288)

- **Compiled statement**: The admissibility system in the odd semi-direct product lemma
  (lines 2177–2255) and the corresponding odd double-extension theorem (lines 2257–2288)
  characterizes odd double extensions of even pseudo-Euclidean Novikov superalgebras, writing
  $D(u \bullet v) = u \bullet D(v)$ without the Koszul sign $(-1)^{|u|}$ and omitting the condition
  $b_0 \in \ker(\xi^*)$ (equivalently $\langle \xi(u), b_0 \rangle_{\mathcal{B}} = 0$ for all
  $u \in \mathcal{B}$).
- **Discrepancy**: Both omissions cause the almost semi-direct product / double extension to fail
  the left-Leibniz $\mathcal{L}$-superalgebra (and hence Novikov) axioms:
  1. On a $(2|2)$-dimensional even pseudo-Euclidean Novikov superalgebra with
     $f_2 \bullet f_2 = e_1$, $f_2 \bullet e_2 = -f_1$, the odd skew endomorphism
     $D(e_1) = f_1$, $D(f_2) = -e_2$ with $\xi = 0, b_0 = c_0 = 0$ satisfies every condition of
     the literal admissibility system (including $D(u \bullet v) = u \bullet D(v)$), yet the
     resulting product fails the $\mathcal{L}$-superalgebra identity on $(d, f_2, f_2)$.
  2. On the $(2|2)$-dimensional trivial even superspace with $\langle e_1, e_2 \rangle = 1$,
     $\langle f_1, f_2 \rangle = 1$, choosing $D = 0$, $\xi(f_2) = e_2$, $b_0 = e_1$, $c_0 = 0$
     satisfies every condition of the literal admissibility system, yet
     $\langle \xi(f_2), b_0 \rangle = 1 \neq 0$ and the resulting double extension fails the
     $\mathcal{L}$-superalgebra identity on $(d, f_2, d)$.
- **Counterexamples**: `Papers.arxiv_2605_20775.erratum_lemma4_sign_counterexample` and
  `Papers.arxiv_2605_20775.erratum_lemma4_ker_counterexample` in
  `Papers/arxiv_2605_20775/Errata.lean`.
- **Repaired statement**: `IsOddAdmissibleEven`, `lemma4_oddSemiDirectEven_iff`, and
  `theorem_double_ex2` in `Papers/arxiv_2605_20775/DoubleExtensionsEven.lean` restore the Koszul
  sign $D(u \bullet v) = (-1)^{|u|} u \bullet D(v)$ and the condition
  $\forall u, \langle \xi(u), b_0 \rangle_{\mathcal{B}} = 0$.

---

### 5. Odd double-extension lemma and theorem for odd bases, and the odd converse/inductive results (Sections 4.3 & 5, lines 2443–2538, 2832–2870)

- **Compiled statement**:
  1. The admissibility system in the odd semi-direct product lemma for odd bases (lines 2443–2505)
     and the corresponding odd double-extension theorem (lines 2507–2538) writes
     $D(u \bullet v) = u \bullet D(v)$ without the Koszul sign $(-1)^{|u|}$.
  2. Although line 2421 introduces $\tilde{b}_0 = b_0 + \lambda e$ for an odd double extension of
     an odd pseudo-Euclidean Novikov superalgebra ($|d| = 1$, $|e| = 0$), the product formula in
     the odd double-extension theorem drops the central term $+\lambda e$ and sets
     $d \bullet d = b_0$. The odd converse double-extension theorem (line 2832) and the odd
     nilpotent inductive-chain corollary (line 2843) then assert that every finite-dimensional odd
     pseudo-Euclidean Novikov superalgebra with degenerate $\mathcal{A} \bullet \mathcal{A}$ (or
     nilpotent) arises from an even or odd double extension of an odd base.
- **Discrepancy**:
  1. On a $(5|5)$-dimensional odd pseudo-Euclidean Novikov superalgebra with odd skew $D$
     satisfying all conditions of the literal admissibility system (with $\xi = 0, b_0 = c_0 = 0$),
     the resulting odd double extension fails the $\mathcal{L}$-superalgebra and Novikov axioms.
  2. Without the central term $+\lambda e$ in $d \bullet d = b_0 + \lambda e$, the
     $(1|1)$-dimensional odd pseudo-Euclidean Novikov superalgebra $\mathcal{A}_2^2(1)$
     ($f_1 \bullet f_1 = e_1$) has degenerate $\mathcal{A} \bullet \mathcal{A} = \mathbb{K} e_1$,
     yet any even double extension or $\lambda = 0$ odd double extension of a $0$-dimensional base
     has trivial multiplication ($0$), so $\mathcal{A}_2^2(1)$ cannot be obtained by the odd
     converse double-extension theorem or its nilpotent corollary.
- **Counterexamples**: `Papers.arxiv_2605_20775.erratum_lemma6_sign_counterexample` and
  `Papers.arxiv_2605_20775.erratum_double_ex4_A22_counterexample` in
  `Papers/arxiv_2605_20775/Errata.lean`.
- **Repaired statement**: `IsOddAdmissibleOdd`, `lemma6_oddSemiDirectOdd_iff`,
  `oddDoubleExtOddMul`, and `theorem_double_ex4` in
  `Papers/arxiv_2605_20775/DoubleExtensionsOdd.lean`, together with `theorem_central1` and
  `corollary_start_abel2` in `Papers/arxiv_2605_20775/InductiveStructure.lean`, restore both the
  Koszul sign $(-1)^{|u|}$ and the scalar parameter $\lambda \in \mathbb{K}$ in
  $d \bullet d = b_0 + \lambda e$.

---

### 6. Reduction modulo an isotropic ideal proposition, part (i) (Section 5, lines 2556–2572)

- **Compiled statement**: Part (i) of the isotropic-ideal reduction proposition (lines 2558–2564)
  takes a nonzero homogeneous element
  $e \in (\mathcal{A} \bullet \mathcal{A}) \cap (\mathcal{A} \bullet \mathcal{A})^\perp$, sets
  $I := \mathbb{K} e$, and states that both $I$ and $I^\perp$ are totally isotropic graded
  two-sided ideals of $(\mathcal{A}, \bullet)$.
- **Discrepancy**: Only $I$ is totally isotropic ($I \subseteq I^\perp$); $I^\perp$ is a graded
  two-sided ideal containing $I$, and need not be totally isotropic whenever $\dim I < \frac{1}{2}
  \dim \mathcal{A}$. For example, on a $4$-dimensional purely even pseudo-Euclidean Novikov
  superalgebra with basis $\{e_0, e_1, e_2, e_3\}$, form
  $e_0^* \odot e_1^* + e_2^* \otimes e_2^* + e_3^* \otimes e_3^*$, and products
  $e_2 \bullet e_3 = e_0$, $e_2 \bullet e_1 = -e_3$, the ideal $I = \mathbb{K} e_0$ satisfies all
  hypotheses, yet $e_2 \in I^\perp$ has $\langle e_2, e_2 \rangle = 1 \neq 0$.
- **Counterexample**: `Papers.arxiv_2605_20775.erratum_prop_reduit_counterexample` in
  `Papers/arxiv_2605_20775/Errata.lean`.
- **Repaired statement**: `prop_reduit_part_i` in
  `Papers/arxiv_2605_20775/InductiveStructure.lean` proves that $I$ is totally isotropic and
  $I^\perp$ is a graded two-sided ideal containing $I$.

---

### 7. 2-dimensional even admissible-data proposition (Section 6.2, lines 3609–3733)

- **Compiled statement**:
  1. Part `(i)` (lines 3638–3656) states that on a $2$-dimensional purely odd even
     pseudo-Euclidean superspace $(\mathcal{B} = \mathcal{B}_1, \langle\cdot,\cdot\rangle)$, every
     even admissible triple $(D, \xi, b_0)$ has either $\xi = 0$ and $D$ diagonalizable
     ($\mathrm{diag}(a, -a)$), or $\xi \neq 0$ and $D = 0$.
  2. Part `(ii)` (lines 3668–3671) writes the bilinear form on $\mathcal{B} = \mathcal{B}_1$ as
     $\langle\cdot,\cdot\rangle = -e_1^* \otimes e_1^* + \epsilon e_2^* \otimes e_2^*$.
- **Discrepancy**:
  1. Any traceless endomorphism of a $2$-dimensional symplectic space is skew-symmetric, including
     nonzero nilpotent operators $D(e_1) = 0$, $D(e_2) = b e_1$ ($b \neq 0$). This nilpotent
     operator is even admissible both with $\xi = 0$ (not diagonalizable in any basis) and with
     $\xi = D \neq 0$ (refuting $D = 0$).
  2. An even supersymmetric bilinear form on a purely odd superspace is skew-symmetric
     ($\langle u, u \rangle = 0$ for all $u$ in characteristic $0$), so it cannot take the diagonal
     form $-e_1^* \otimes e_1^* + \epsilon e_2^* \otimes e_2^*$; the correct form is the symplectic
     form $-e_1^* \odot e_2^*$.
- **Counterexamples**: `Papers.arxiv_2605_20775.erratum_solutioneven_part_i_counterexample` and
  `Papers.arxiv_2605_20775.erratum_solutioneven_part_ii_counterexample` in
  `Papers/arxiv_2605_20775/Errata.lean`.
- **Repaired statement**: `prop_solutioneven_even` and `prop_solutioneven_odd` in
  `Papers/arxiv_2605_20775/AdmissibleDim2.lean`. (Note: the downstream 4-dimensional even
  classification theorem at lines 3902–3953 remains true over an algebraically closed field of
  characteristic $0$, because the two missing nilpotent $(0|2)$ families are isomorphic to
  $\mathcal{A}_{12}^4$ and $\mathcal{A}_{13}^4$, as proven in
  `Papers/arxiv_2605_20775/ClassificationDegEven.lean`.)

---

### 8. 2-dimensional odd admissible-data proposition, part (ii) (Section 6.2, lines 3749–3775)

- **Compiled statement**: Part (ii) of the 2-dimensional odd admissible-data proposition lists all
  odd admissible quadruples $(D, \xi, b_0, c_0)$ on a $(1|1)$-dimensional odd pseudo-Euclidean
  superspace with form $e_1^* \odot f_1^*$, requiring $D = 0$ in all three cases `(iia)`, `(iib)`,
  and `(iic)`.
- **Discrepancy**: An odd endomorphism $D$ with $D(e_1) = 0$, $D(f_1) = b e_1$ ($b \in \mathbb{K}$)
  satisfies $\langle D(u), v \rangle = -(-1)^{|u|} \langle u, D(v) \rangle$ (since
  $\langle D(f_1), f_1 \rangle = b = +\langle f_1, D(f_1) \rangle$), $D^2 = 0$, and all odd
  admissibility equations in both case `(iia)` ($\xi = 0$) and case `(iic)`
  ($\xi(e_1) = 0, \xi(f_1) = a e_1$).
- **Counterexample**: `Papers.arxiv_2605_20775.erratum_solutioneven1_counterexample` in
  `Papers/arxiv_2605_20775/Errata.lean`.
- **Repaired statement**: `prop_solutioneven1_odd` in
  `Papers/arxiv_2605_20775/AdmissibleDim2.lean`. (Note: the downstream 4-dimensional odd
  classification theorem at lines 3967–4011 remains true over an algebraically closed field of
  characteristic $0$, because every repaired odd double extension with $\lambda \in \mathbb{K}$ and
  nonzero $D(f_1) = b e_1$ reduces via binary cubic roots to $\mathcal{A}_{15}^4$,
  $\mathcal{A}_{18}^4$, or $\mathcal{A}_{19}^4$, as proven in
  `Papers/arxiv_2605_20775/ClassificationDegOdd.lean`.)

---

### 9. Remark on coincidence of $\star$ and $[\cdot,\cdot]_\bullet$ (Section 3.2, lines 1447–1453)

- **Compiled statement**: The Remark at lines 1447–1453 (with commutator
  $[u, v]_\bullet := u \bullet v - (-1)^{|u||v|} v \bullet u$ defined at line 528) claims that
  the two Lie superalgebra structures $(\mathcal{A}, [\cdot,\cdot]_\bullet)$ and
  $(\mathcal{A}, \star)$ coincide — *"that is, $\star = [\cdot,\cdot]_\bullet$, if and only if
  $(\mathcal{A}, \bullet)$ is an anticommutative superalgebra."*
- **Discrepancy**: Super-anticommutativity ($u \bullet v = -(-1)^{|u||v|} v \bullet u$) is
  equivalent to $\star = \bullet$, under which $[u, v]_\bullet = 2(u \bullet v) = 2(u \star v)$.
  Hence in characteristic $\neq 2$, $\star = [\cdot,\cdot]_\bullet$ fails on every nonzero
  super-anticommutative pseudo-Euclidean Novikov superalgebra. For example, on
  $\mathcal{A}_2^2(1)$ ($f_1 \bullet f_1 = e_1$, $\langle e_1, f_1 \rangle = 1$),
  $(\mathcal{A}_2^2(1), \bullet)$ is super-anticommutative and $\star = \bullet$, yet
  $[f_1, f_1]_\bullet = 2 e_1 \neq e_1 = f_1 \star f_1$.
- **Counterexample**: `Papers.arxiv_2605_20775.erratum_remark_L1452_counterexample` in
  `Papers/arxiv_2605_20775/Errata.lean`.
- **Repaired statement**: `associatedProd_eq_mul_iff_isSuperSkewBilin` ($\star = \bullet$ iff
  super-anticommutative) and `two_smul_associatedProd_eq_unnormSuperComm_of_isSuperSkewBilin`
  ($2 \cdot \star = [\cdot,\cdot]_\bullet$ when super-anticommutative) in
  `Papers/arxiv_2605_20775/Representations.lean`.

---

### Minor Typographical Repair

- **Associated-product proposition, part (b) (Section 3.2)**: In the compiled statement of part (b),
  the left-hand side contains a minor variable-name repetition, writing $(u \bullet v) \star v$
  instead of $(u \bullet v) \star w$. The proof in `Main-New.tex` establishes the intended identity
  with $w$, which is formalized as `Papers.arxiv_2605_20775.IsAssociatedProd.leftSymm_identity` in
  `Papers/arxiv_2605_20775/Representations.lean`.
