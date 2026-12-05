# Visibility of Lattice Points across Polynomials (`arXiv:2601.15877v1`)

Lean 4 formalization of Chahat Ahuja, *"Visibility of Lattice Points across Polynomials"* (`arXiv:2601.15877v1`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All notes below refer to the compiled source `main.tex` (`arXiv:2601.15877v1`, dated 2026-01-23). Each item documents a minor mathematical discrepancy in the source statements alongside a compiling counterexample and the repaired formalization in `Papers/arxiv_2601_15877/`.

### 1. Newton Polygon Root Valuations and $\mathbb{Q}_\ell$-Irreducibility (`main.tex:264–265`, Section 2)

- **Source statement**: After showing that the nonzero coefficients $c_i = \frac{b a_i}{\ell a}$ ($1 \le i \le d$) of $\mathcal{P}(x) = \frac{xb}{\ell a}(a_d x^{d-1} + \cdots + a_1)$ all have $\ell$-adic valuation $-1$ (so the Newton polygon consists of a single horizontal segment of slope $0$), the text states that *"all roots of $\mathcal{P}(x)$ in $\mathbb{Q}_\ell$ have a valuation $-0 = 0$, i.e., they are $\ell$-adic units"* and that *"the absence of any break in the Newton polygon implies that $\mathcal{P}(x)$ does not factor non-trivially over $\mathbb{Q}_\ell$."*
- **Note**:
  1. Because the constant term of $\mathcal{P}(x)$ is $0$, $x = 0$ is always a root of $\mathcal{P}(x)$ (with $\ell$-adic valuation $+\infty$ rather than $0$); the slope-$0$ conclusion applies to **nonzero** roots.
  2. Even after factoring out $x$, a single horizontal Newton polygon segment does not prevent factorization over $\mathbb{Q}_\ell$.
- **Counterexample and repaired formalization (`Papers/arxiv_2601_15877/PointToPoly.lean`)**:
  - For $(a, b) = (2, 1)$ and $\ell = 5$, $\mathcal{P}(x) = \frac{x}{10}(x^2 + 1)$ vanishes at $0$ (`pointToPadicPoly_eval_zero`) and splits completely into linear factors over $\mathbb{Q}_5$ because $-1 \equiv 4 = 2^2 \pmod 5$ admits a square root in $\mathbb{Z}_5$ by Hensel's lemma (`exists_padic_sqrt_neg_one_five`, `pointToPadicPoly_2_1_5_splits`, `pointToPadicPoly_2_1_5_not_irreducible`).
  - The slope-$0$ valuation statement for all nonzero roots is proved in `pointToPadicPoly_norm_eq_one_of_eval_eq_zero`.

### 2. Implication Direction Between $\gcd(b, \mathscr{L}_P(a)) = 1$ and $\gcd_P(a, b) = 1$ (`main.tex:421, 429`, Section 3)

- **Source statement**: Lines 421 and 429 write $\gcd(b, \mathscr{L}_P(a)) = 1 \implies \gcd_P(a, b) = 1$ (expressed as $\gcd(b, P(a)) = 1$).
- **Note**: Because $\mathscr{L}_P(a) \mid P(a)$ (`lcmCrit_dvd_eval`), $\gcd_P(a, b) = 1$ implies $\gcd(b, \mathscr{L}_P(a)) = 1$, whereas the converse fails whenever a prime divides both $b$ and $P(a)$ while having constant $p$-adic valuation $v_p(P(t)) = v_p(P(a))$ for $1 \le t \le a$.
- **Counterexample and repaired formalization (`Papers/arxiv_2601_15877/GcdAndLcmVisibility.lean`)**:
  - For $P(x) = x^2 + x$ (`quadraticPoly 1 1`) and $(a, b) = (2, 2)$, $\mathscr{L}_P(2) = 6 / \gcd(6, 2) = 3$, so $\gcd(2, \mathscr{L}_P(2)) = 1$ and $(2, 2)$ is $P$-visible, whereas $\gcd_P(2, 2) = \gcd(6, 2) = 2 \neq 1$ (`exists_coprime_lcmCrit_and_one_lt_polyGcd`).
  - The valid implication $\gcd_P(a, b) = 1 \implies \gcd(b, \mathscr{L}_P(a)) = 1$ is proved in `coprime_lcmCrit_of_polyGcd_eq_one`.

### 3. Asymptotic Constant for $\mathscr{E}_P(N)$ When $P$ Has Fixed Prime Divisors (`main.tex:437–459`, Section 3)

- **Source statement**: Theorem 3.7 states $\mathscr{E}_P(N) = \mathcal{C}_P N^2 + O(N \log N)$ with $\mathcal{C}_P = \prod_p (1 - \rho_P(p)/p^2)$, where $\rho_P(p) = \#\{x \bmod p : P(x) \equiv 0 \pmod p\}$.
- **Note**: For $a > p^{m_p(P) + 1}$, where $m_p(P) := \min_{t \ge 1} v_p(P(t))$, we have $p \mid \mathscr{L}_P(a)$ if and only if $v_p(P(a)) > m_p(P)$, i.e., $p^{m_p(P) + 1} \mid P(a)$ (`prime_dvd_lcmCrit_iff_pow_dvd`). When $m_p(P) = 0$ for all primes $p$ (no fixed prime divisor), the Euler product agrees with $\mathcal{C}_P$ (`exactECountConst_eq_naiveConst`); when $m_p(P) \ge 1$ for some prime $p$, the local density of $\{a : p \mid \mathscr{L}_P(a)\}$ is $\delta_P(p) = \rho_P^*(p) / p^{m_p(P)+1}$ rather than $\rho_P(p)/p$, and the general error bound is $O(N (\log N)^{\deg P})$.
- **Counterexample and repaired formalization (`Papers/arxiv_2601_15877/ECountAsymptotics.lean`)**:
  - For $P(x) = x^2 + x$, $v_2(P(t)) \ge 1$ for every $t \ge 1$ (so $m_2(P) = 1$), with $v_2(P(t)) \ge 2$ precisely when $t \equiv 0, 3 \pmod 4$ (so e.g. $2 \mid \mathscr{L}_P(3)$). Thus $\rho_P^*(2) = 2$ and $\delta_P(2) = 2/4 = 1/2$, giving the $2$-adic local factor $1 - \delta_P(2)/2 = 3/4$, whereas the naive formula uses $1 - \rho_P(2)/2^2 = 1 - 2/4 = 1/2$. Consequently, $\mathcal{C}_P^* = \frac{3}{2}\mathcal{C}_P \neq \mathcal{C}_P$ (`fixedPrimeVal_quadraticPoly_one_one_two`, `primePowerModRootCount_quadraticPoly_one_one_two`, `lcmPrimeDensity_quadraticPoly_one_one_two`, `exactECountConst_quadraticPoly_one_one_eq`, `exactECountConst_quadraticPoly_one_one_ne_naiveConst`).
  - The corrected asymptotic formula $\mathscr{E}_P(N) = \mathcal{C}_P^* N^2 + O(N (\log N)^{\deg P})$ is proved in `eCount_asymptotic`, with `hasPolyDensity_coprimeLcmSet` and `hasPolyDensity_coprimeLcmSet_eq_naiveConst`.

### 4. Non-Monomial Hypothesis in Corollary 3.10 (`main.tex:592–596`, Section 3)

- **Source statement**: Corollary 3.10 states $\mathsf{dens}(\mathcal{L}(a_n, \dots, a_1)) = 1$ without excluding single-term monomials $P(x) = c x^n$.
- **Note**: The asymptotic density equals $1$ whenever $P(x) = \sum_{i=1}^n a_i x^i$ ($a_i \ge 0$) has at least two nonzero terms (`IsNonMonomialZeroConst P`), whereas monomials $P(x) = c x^n$ have asymptotic density $1/\zeta(n+1) < 1$.
- **Counterexamples and repaired formalization (`Papers/arxiv_2601_15877/MonomialVisibility.lean`, `DensityOne.lean`)**:
  - For $P(x) = x$, `hasPolyDensity_visibleSet_X` proves $\mathsf{dens}(\mathcal{L}(1)) = 6/\pi^2 < 1$.
  - For every $n \ge 1$ and $P(x) = x^n$, `hasPolyDensity_visibleSet_X_pow_lt_one` proves that any box density of $\mathcal{L}(X^n)$ is at most $1 - 1/2^{n+1} < 1$.
  - For every non-monomial polynomial $P$ with $P(0) = 0$, `hasPolyDensity_visibleSet_one` and `polyDensity_visibleSet_eq_one` prove $\mathsf{dens}(\mathcal{L}(P)) = 1$.

### 5. Two Non-Block Entries in Table 1 (`main.tex:749–751`, Section 4)

- **Source statement**: Rows 11 and 12 of Table 1 report $(116, 759)$ for $x^2 + 18x$ and $(23, 440)$ for $x^2 + 14x$ as $2 \times 2$ invisible blocks.
- **Note**: Neither $(116, 759)$ for $x^2 + 18x$ ($\gcd(P(116), 759) = 1$) nor $(23, 440)$ for $x^2 + 14x$ ($\gcd(P(23), 440) = 1$) is invisible, and their upper neighbors $(116, 760)$ and $(23, 441)$ are also visible, so neither anchor spans a $2 \times 2$ invisible block (the remaining 10 block entries in Table 1 are valid and verified in `table1_valid_blocks`).
- **Counterexamples (`Papers/arxiv_2601_15877/BlockSearch.lean`)**:
  - Row 11 (`A = 1, B = 18`): `table1_row11_visible_point` proves $(116, 760)$ is $(x^2 + 18x)$-visible, and `table1_row11_not_invisibleBlock` refutes `IsInvisibleBlock (quadraticPoly 1 18) 2 116 759`.
  - Row 12 (`A = 1, B = 14`): `table1_row12_visible_point` proves $(23, 441)$ is $(x^2 + 14x)$-visible, and `table1_row12_not_invisibleBlock` refutes `IsInvisibleBlock (quadraticPoly 1 14) 2 23 440`.

## Source & Attribution

- **Title**: *Visibility of Lattice Points across Polynomials*
- **Author(s)**: Chahat Ahuja
- **Copyright**: Copyright © 2026 Chahat Ahuja (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.15877 (`arXiv:2601.15877v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Covers all definitions, theorems, lemmas, corollaries, examples, inclusion–exclusion counts, asymptotic density bounds, Newton polygon slope/root analyses, and BFS/table computations in `main.tex` (`arXiv:2601.15877v1`), including adjusted formulations and counterexamples for five minor statement discrepancies documented in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2601_15877.lean`](Papers/arxiv_2601_15877/) — Top-level module importing all formalization components.
- [`Papers/arxiv_2601_15877/Defs.lean`](Papers/arxiv_2601_15877/Defs.lean) — Polynomial curve families (`polyFamily`, `polyFromCoeffs`, `quadraticPoly`, Definition 1.1), lattice-point visibility (`IsPolyVisible`, `visibleSet`, `quadraticVisibleSet`, Definition 1.2) with slope/integrality/divisibility equivalences, box density (`gridBox`, `polyCount`, `HasPolyDensity`, `polyDensity`, Definition 1.3), polynomial gcd (`polyGcd`, Definition 3.1), and the LCM visibility modulus (`lcmStep`, `lcmCrit`, `eCount`, Definition 3.5).
- [`Papers/arxiv_2601_15877/PointToPoly.lean`](Papers/arxiv_2601_15877/PointToPoly.lean) — Point-to-polynomial visibility construction (`pointToPoly`, Theorem 2.1), the $(3, 5)$ with $\ell = 7$ illustration and infinitely-many-primes remark, higher-dimensional visibility curves (`curveGamma`, Lemma 2.2), composite-$M$ averaged curves (`avgPointToPoly`), and $\ell$-adic Newton polygon valuation/slope analysis with the $(2, 1, 5)$ counterexample (`## Formalization Notes` §1).
- [`Papers/arxiv_2601_15877/GcdAndLcmVisibility.lean`](Papers/arxiv_2601_15877/GcdAndLcmVisibility.lean) — Sufficient visibility criteria via $\gcd_P(a, b) = 1$ (Lemma 3.2) and $\gcd(b, \mathscr{L}_P(a)) = 1$ (Theorem 3.6), comparison between the two criteria (`## Formalization Notes` §2), and exact inclusion–exclusion double sums for quadratic and general polynomials (`quadratic_visible_count_eq_ie`, Theorem 3.8; `polyCount_visibleSet_eq_ie`, `hasPolyDensity_visibleSet_iff_ie`, Lemma 3.9).
- [`Papers/arxiv_2601_15877/ECountAsymptotics.lean`](Papers/arxiv_2601_15877/ECountAsymptotics.lean) — Local residue counts, fixed-prime valuations $m_p(P)$, Euler products `naiveConst` ($\mathcal{C}_P$) and `exactECountConst` ($\mathcal{C}_P^*$), the $x^2 + x$ counterexample (`## Formalization Notes` §3), and the asymptotic formula `eCount_asymptotic` ($\mathscr{E}_P(N) = \mathcal{C}_P^* N^2 + O(N(\log N)^{\deg P})$, Theorem 3.7).
- [`Papers/arxiv_2601_15877/MonomialVisibility.lean`](Papers/arxiv_2601_15877/MonomialVisibility.lean) — Classical $6 / \pi^2$ density for $P(x) = x$, upper density bounds $1 - 1 / 2^{n+1} < 1$ for monomials $P(x) = x^n$ (`## Formalization Notes` §4), and the Chaubey–Pandey–Regavim Euler-product constants $\mathcal{C}_{p,q}$ and $\mathcal{C}_{p,q}^*$.
- [`Papers/arxiv_2601_15877/RootSpacing.lean`](Papers/arxiv_2601_15877/RootSpacing.lean) — Non-monomial zero-constant polynomial predicate (`IsNonMonomialZeroConst`), leading-term approximations, affine-shift polynomial non-vanishing, and dyadic-interval spacing bounds.
- [`Papers/arxiv_2601_15877/DensityOne.lean`](Papers/arxiv_2601_15877/DensityOne.lean) — Asymptotic density $1$ for all non-monomial polynomials (`hasPolyDensity_visibleSet_one`, `polyDensity_visibleSet_eq_one`, Corollary 3.10) and unconditional lower bounds by the Chaubey–Pandey–Regavim constants $\mathcal{C}_{p,q}$ and $\mathcal{C}_{p,q}^*$ (Theorems 3.3 and 3.4).
- [`Papers/arxiv_2601_15877/BlockSearch.lean`](Papers/arxiv_2601_15877/BlockSearch.lean) — Algorithmic polynomial evaluation and visibility checks (`polynomialFunction`, `isVisibleLatticePoint`), $n \times n$ invisible lattice blocks (`IsInvisibleBlock`), BFS nearest-visible-point optimality (`findVisiblePointNearby`, `findPointWithRadius`, Section 4 & Appendix A), verification of the 10 valid $2 \times 2$ blocks in Table 1, and counterexamples for rows 11 and 12 (`## Formalization Notes` §5).
