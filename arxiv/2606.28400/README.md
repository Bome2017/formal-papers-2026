# On Apostol-Type Mersenne-Bernoulli and Mersenne-Euler Polynomials

Lean 4 formalization of Artatrana Suna and Prasanta Kumar Ray, *On Apostol-Type Mersenne-Bernoulli and Mersenne-Euler Polynomials* (`arXiv:2606.28400v1`).

## Formalization Notes

All line and label references below refer to the compiled source `main.tex` of Artatrana Suna and Prasanta Kumar Ray, *On Apostol-Type Mersenne-Bernoulli and Mersenne-Euler Polynomials* (`arXiv:2606.28400v1`).

### 1. Theorem 3.6 (`eq:apostol-bm-number-recurrence`, `main.tex:262`)

- **Source statement**: For $n \ge 1$,
  $$\lambda \sum_{k=0}^n \binom{n+1}{k}_M \mathbb{B}_{k,M}^{(\alpha)}(\lambda) = M_{n+1}\mathbb{B}_{n,M}^{(\alpha-1)}(\lambda) + \mathbb{B}_{n+1,M}^{(\alpha)}(\lambda).$$
- **Formalization note**: Setting $x = 0$ in Theorem 3.4 (`eq:apostol-bm-difference`) with index $n + 1$ gives
  $$\lambda \mathbb{B}_{n+1,M}^{(\alpha)}(0 +_M 1;\lambda) - \mathbb{B}_{n+1,M}^{(\alpha)}(\lambda) = M_{n+1}\mathbb{B}_{n,M}^{(\alpha-1)}(\lambda),$$
  where $\mathbb{B}_{n+1,M}^{(\alpha)}(0 +_M 1;\lambda) = \sum_{k=0}^{n+1} \binom{n+1}{k}_M \mathbb{B}_{k,M}^{(\alpha)}(\lambda)$ has $n + 2$ terms (`main.tex:273`). Separating the $k = n + 1$ term $\lambda \mathbb{B}_{n+1,M}^{(\alpha)}(\lambda)$ yields a coefficient of $1 - \lambda$ rather than $1$ on $\mathbb{B}_{n+1,M}^{(\alpha)}(\lambda)$:
  $$\lambda \sum_{k=0}^n \binom{n+1}{k}_M \mathbb{B}_{k,M}^{(\alpha)}(\lambda) = M_{n+1}\mathbb{B}_{n,M}^{(\alpha-1)}(\lambda) + (1 - \lambda)\mathbb{B}_{n+1,M}^{(\alpha)}(\lambda).$$
  (The companion Euler number recurrence `eq:apostol-em-number-recurrence` at `main.tex:266` is unaffected because its sum runs up to $n$ rather than $n + 1$.)
- **Formalized theorem and counterexample**: Proved in `Papers.arxiv_2606_28400.apostolMersenneBernoulliNumber_recurrence` (`ApostolMersenne.lean`); disproved in its un-amended form at $n = 1, \alpha = 1, \lambda = 2$ over $\mathbb{Q}$ ($6 \ne -6$) in `Papers.arxiv_2606_28400.erratum_thm_3_6_counterexample` (`ExamplesAndCounterexamples.lean`).

### 2. Theorem 3.8 (`thm:mixed-euler`, `main.tex:328-333`)

- **Source statement**: For $n \ge 0$,
  $$\mathbb{E}_{n,M}^{(\alpha)}(x +_M y;\lambda) = \sum_{k=0}^n \frac{2}{M_{k+1}}\binom{n}{k}_M \Bigl[\mathbb{E}_{k+1,M}^{(\alpha-1)}(y;\lambda) - \mathbb{E}_{k+1,M}^{(\alpha)}(y;\lambda)\Bigr] \mathbb{B}_{n-k,M}(x;\lambda),$$
  with the convention $\mathbb{E}_{k+1,M}^{(\alpha-1)}(y;\lambda) = 0$ when $\alpha = 0$.
- **Formalization note**: In `main.tex:352`, dividing $G_{\alpha-1}(t) - G_\alpha(t)$ by $t$ omitted the $t^{-1}$ singular term $\frac{2}{t}\bigl[\mathbb{E}_{0,M}^{(\alpha-1)}(y;\lambda) - \mathbb{E}_{0,M}^{(\alpha)}(y;\lambda)\bigr]$. Upon multiplication by $\frac{t}{\lambda e_M^t - 1}e_M^{xt}$, this term contributes $\frac{2}{M_{n+1}}\bigl[\mathbb{E}_{0,M}^{(\alpha-1)}(y;\lambda) - \mathbb{E}_{0,M}^{(\alpha)}(y;\lambda)\bigr]\mathbb{B}_{n+1,M}^{(1)}(x;\lambda)$. When $\lambda = 1$, $\mathbb{E}_{0,M}^{(\alpha-1)}(y;1) = 1 = \mathbb{E}_{0,M}^{(\alpha)}(y;1)$, so this boundary term vanishes and the source formula holds verbatim; for general $\lambda \ne -1$, the exact identity is
  $$\mathbb{E}_{n,M}^{(\alpha)}(x +_M y;\lambda) = \frac{2}{M_{n+1}}\Bigl[\mathbb{E}_{0,M}^{(\alpha-1)}(y;\lambda) - \mathbb{E}_{0,M}^{(\alpha)}(y;\lambda)\Bigr]\mathbb{B}_{n+1,M}^{(1)}(x;\lambda) + \sum_{k=0}^n \frac{2}{M_{k+1}}\binom{n}{k}_M \Bigl[\mathbb{E}_{k+1,M}^{(\alpha-1)}(y;\lambda) - \mathbb{E}_{k+1,M}^{(\alpha)}(y;\lambda)\Bigr] \mathbb{B}_{n-k,M}^{(1)}(x;\lambda).$$
  Moreover, at $\alpha = 0$ (`main.tex:333`), the generating function `eq:apostol-em-def` defines $\mathbb{E}_{k+1,M}^{(-1)}(y;\lambda) = \frac{1}{2}\bigl(\lambda(y +_M 1)^{k+1} + y^{k+1}\bigr)$ rather than $0$.
- **Formalized theorems and counterexamples**: Proved in `Papers.arxiv_2606_28400.apostolMersenneEuler_mixed_add` and `Papers.arxiv_2606_28400.apostolMersenneEuler_mixed_add_one` (`MixedAdditionAndDerivatives.lean`); disproved in its un-amended form at $n = 0, \alpha = 1, \lambda = 0, x = 0, y = 0$ ($2 \ne 0$) in `Papers.arxiv_2606_28400.erratum_thm_3_8_counterexample` and for the $\alpha = 0$ convention at $n = 0, \alpha = 0, \lambda = 1, x = 0, y = 1$ ($1 \ne 0$) in `Papers.arxiv_2606_28400.erratum_thm_3_8_alpha_zero_convention_counterexample` (`ExamplesAndCounterexamples.lean`).

### 3. Theorem 3.10 (`main.tex:390-394`)

- **Source statement**: Let $b_n = \mathbb{B}_n^{(1)}(\lambda)$; then $\sum_{k=0}^n \binom{n}{k}_M 2^k b_k b_{n-k} = -2\bigl(M_{n-1}b_n + 2^{n-2} M_n b_{n-1}\bigr)$.
- **Formalization note**: As shown in the proof (`main.tex:428`), the coefficient comparison applies to $n \ge 1$ (at $n = 0$, $M_{n-1}$ and $b_{n-1}$ have negative index). Adding the hypothesis $1 \le n$ makes the statement well-defined and exact.
- **Formalized theorem**: Proved in `Papers.arxiv_2606_28400.apostolMersenneBernoulliNumber_conv` (`ConvolutionsAndIntegrals.lean`).

### 4. Theorem 3.11 (`main.tex:434-438`)

- **Source statement**: If $e_n = \mathbb{E}_n^{(1)}(\lambda)$, then
  $$\sum_{k=0}^n \binom{n}{k}_M 2^k e_k e_{n-k} = 2\bigl(2^n e_n + M_{n+1} e_{n-1}\bigr).$$
- **Formalization note**: In `main.tex:458-459`, $\mathcal{D}^t(g(t)) = \sum_{n=0}^\infty e_{n+1}\frac{t^n}{M_n!}$ was inadvertently written as $\sum_{n=1}^\infty M_n e_{n-1}\frac{t^n}{M_n!}$ and then rewritten with $M_{n+1} e_{n-1}$. Using $\mathcal{D}^t(g(t)) = \sum_{n=0}^\infty e_{n+1}\frac{t^n}{M_n!}$ gives the exact identity for all $n \ge 0$ and $\lambda \ne -1$:
  $$\sum_{k=0}^n \binom{n}{k}_M 2^k e_k e_{n-k} = 2\bigl(2^n e_n + e_{n+1}\bigr).$$
- **Formalized theorem and counterexample**: Proved in `Papers.arxiv_2606_28400.apostolMersenneEulerNumber_conv` (`ConvolutionsAndIntegrals.lean`); disproved in its un-amended form at $n = 0, \lambda = 1$ over $\mathbb{Q}$ ($1 \ne 2$) in `Papers.arxiv_2606_28400.erratum_thm_3_11_counterexample` (`ExamplesAndCounterexamples.lean`).

## Source & Attribution

- **Title**: *On Apostol-Type Mersenne-Bernoulli and Mersenne-Euler Polynomials*
- **Author(s)**: Artatrana Suna, Prasanta Kumar Ray
- **Copyright**: Copyright © 2026 Artatrana Suna, Prasanta Kumar Ray (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.28400 (`arXiv:2606.28400v1`); DOI: https://doi.org/10.1051/ita/2026017; arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, theorems, and corollaries in Sections 2–3 of `main.tex` (`arXiv:2606.28400v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) over any field of characteristic zero:

1. **$M$-Calculus Preliminaries (`Papers/arxiv_2606_28400/MCalculus.lean`)**:
   - Mersenne numbers $M_n = 2^n - 1$, $M$-factorials $M_n! = [n]_2!$, and $M$-binomial coefficients $\binom{n}{k}_M = \binom{n}{k}_2$.
   - Umbral $M$-binomial addition powers $(x +_M y)^n = \sum_{k=0}^n \binom{n}{k}_M x^k y^{n-k}$ and umbral polynomial evaluation $P(x +_M y)$.
   - The $M$-exponential formal power series $e_M^{xt} = \sum_{n=0}^\infty x^n \frac{t^n}{M_n!}$ and its addition law $e_M^{xt} e_M^{yt} = e_M^{(x+_M y)t}$.
   - The formal power series $M$-derivative $\mathcal{D}_M$, the algebraic polynomial $M$-derivative $\mathcal{D}^x$ (with pointwise agreement with Jackson's $q$-derivative at $q = 2$, including at $x = 0$), the $M$-product rule, and the definite polynomial $M$-integral $\int_a^b P(x)\,d_M x$ with both integration-by-parts formulas.
2. **Apostol-Mersenne-Bernoulli and Apostol-Mersenne-Euler Polynomials (`Papers/arxiv_2606_28400/ApostolMersenne.lean`)**:
   - Exponential generating functions (Definition 3.1), explicit series expansions (Theorem 3.2), umbral addition formulas (Theorem 3.3), order-shift difference equations (Theorem 3.4 and Corollary 3.5), and recurrences for $\mathbb{B}_{n,M}^{(\alpha)}(\lambda)$ and $\mathbb{E}_{n,M}^{(\alpha)}(\lambda)$ (Theorem 3.6).
3. **Mixed Addition Formulas and $M$-Derivatives (`Papers/arxiv_2606_28400/MixedAdditionAndDerivatives.lean`)**:
   - Mixed addition formulas expressing $\mathbb{B}_{n,M}^{(\alpha)}(x +_M y;\lambda)$ and $\mathbb{E}_{n,M}^{(\alpha)}(x +_M y;\lambda)$ in terms of order-$1$ Euler and Bernoulli polynomials (Theorems 3.7 and 3.8).
   - Polynomial and pointwise $M$-derivative lowering formulas $\mathcal{D}^x \mathbb{B}_{n+1,M}^{(\alpha)}(x;\lambda) = M_{n+1}\mathbb{B}_{n,M}^{(\alpha)}(x;\lambda)$ and $\mathcal{D}^x \mathbb{E}_{n+1,M}^{(\alpha)}(x;\lambda) = M_{n+1}\mathbb{E}_{n,M}^{(\alpha)}(x;\lambda)$ (Theorem 3.9).
4. **Quadratic Convolutions and Weighted $M$-Integrals (`Papers/arxiv_2606_28400/ConvolutionsAndIntegrals.lean`)**:
   - Quadratic $M$-binomial convolution identities for order-$1$ numbers $b_n = \mathbb{B}_{n,M}^{(1)}(\lambda)$ and $e_n = \mathbb{E}_{n,M}^{(1)}(\lambda)$ (Theorems 3.10 and 3.11).
   - Closed-form recurrences for the weighted $M$-integrals $I_{m,n}^{(\alpha)} = \int_0^1 x^n \mathbb{B}_{m,M}^{(\alpha)}(x;\lambda)\,d_M x$ and $J_{m,n}^{(\alpha)} = \int_0^1 x^n \mathbb{E}_{m,M}^{(\alpha)}(x;\lambda)\,d_M x$ (Theorems 3.12 and 3.13).
5. **Explicit Evaluations, Monicity, and Counterexamples (`Papers/arxiv_2606_28400/ExamplesAndCounterexamples.lean`)**:
   - Low-degree rational values of $\mathbb{B}_{n,M}^{(1)}(\lambda)$ and $\mathbb{E}_{n,M}^{(1)}(\lambda)$, monicity of $\mathbb{B}_{n,M}^{(\alpha)}(x;1)$ and $\mathbb{E}_{n,M}^{(\alpha)}(x;1)$, and compiling counterexamples over $\mathbb{Q}$ for the four statement discrepancies documented in `## Formalization Notes`.
