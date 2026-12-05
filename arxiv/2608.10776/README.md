# Permutation Polynomials from the Trace Functions (`arXiv:2608.10776`)

## Formalization Notes

### 1. Section 4, Theorem 4.2 (`PPs_Trace.tex`, line 515): Missing $m > 1$ ($q > 2$) Hypothesis

#### Source Statement
In `PPs_Trace.tex` (Section 4, Theorem 4.2, lines 515–520), the authors state for $q = 2^m$ (where $m$ is a positive integer) and $\gamma \in \mathbb{F}_{q^n}$ that
$$f(X) = X + \gamma \operatorname{Tr}_{q}^{q^n}(X^3 + X^{q+2}) \in \mathbb{F}_{q^n}[X]$$
is a permutation polynomial over $\mathbb{F}_{q^n}$ if and only if $\gamma \in \mathbb{F}_q$.

#### Note
When $m = 1$ ($q = 2$), the expansion of $(a + \gamma c)^3 + (a + \gamma c)^{q+2} = (a + \gamma c)^3 + (a + \gamma c)^4$ for $c \in \mathbb{F}_2$ satisfies $c^2 = c^3 = c^4 = c$, so the $c^2$ and $c^3$ coefficients merge into the linear $c$ coefficient:
$$(a + \gamma c)^3 + (a + \gamma c)^4 = (a^3 + a^4) + c(\gamma^3 + \gamma^4) + c(\gamma + \gamma^4) a^2 + \bigl(\gamma^2 a c + (\gamma^2 a c)^2\bigr).$$
Because $\operatorname{Tr}_{2}^{2^n}(\gamma^2 a c + (\gamma^2 a c)^2) = 0$, whenever $\gamma \in \mathbb{F}_{2^n} \setminus \mathbb{F}_2$ satisfies $\gamma^4 = \gamma$ (i.e., $\gamma \in \mathbb{F}_4 \setminus \mathbb{F}_2$, which occurs whenever $2 \mid n$) and $\operatorname{Tr}_2^{2^n}(\gamma^3 + \gamma^4) = 0$ (which holds whenever $4 \mid n$), we have
$$\operatorname{Tr}_2^{2^n}\bigl((a + \gamma c)^3 + (a + \gamma c)^4\bigr) = \operatorname{Tr}_2^{2^n}(a^3 + a^4)$$
for all $a \in \mathbb{F}_{2^n}$ and $c \in \mathbb{F}_2$. Consequently, $f(f(x)) = x$ for every $x \in \mathbb{F}_{2^n}$, so $f(X)$ is an involution and therefore a permutation polynomial over $\mathbb{F}_{2^n}$ even though $\gamma \notin \mathbb{F}_2$.

#### Concrete Counterexample (`theorem3_5_counterexample_gf16`)
Take $K = \mathbb{F}_2$ (`ZMod 2`, so $m = 1$, $q = 2$) and $L = \mathbb{F}_{16}$ (`GaloisField 2 4`, so $n = 4$), and let $\gamma \in \mathbb{F}_{16}$ be either root of $X^2 + X + 1 = 0$. Then:
- $\gamma \notin \mathbb{F}_2$ (since $0^2 + 0 + 1 = 1^2 + 1 + 1 = 1 \neq 0$ in $\mathbb{F}_2$),
- $\gamma^3 = 1$ and $\gamma^4 = \gamma$,
- $\operatorname{Tr}_{\mathbb{F}_{16}/\mathbb{F}_2}(\gamma^3 + \gamma^4) = \operatorname{Tr}_{\mathbb{F}_{16}/\mathbb{F}_2}(1 + \gamma) = 0 + (\gamma + \gamma^2 + \gamma^4 + \gamma^8) = 0$.

Therefore $f(X) = X + \gamma \operatorname{Tr}_{\mathbb{F}_{16}/\mathbb{F}_2}(X^3 + X^4)$ is a permutation polynomial over $\mathbb{F}_{16}$ with $\gamma \notin \mathbb{F}_2$. This is formally proved in `Papers.arxiv_2608_10776.theorem3_5_counterexample_gf16` (`Papers/arxiv-2608.10776/OddExtensions.lean`).

#### Sharp Amended Statement (`theorem3_5` and `theorem3_5_sharp`)
1. Under the additional hypothesis $m > 1$ ($q > 2$), the stated equivalence $f \text{ is a permutation polynomial over } L \iff \gamma \in K$ holds unconditionally (`Papers.arxiv_2608_10776.theorem3_5`).
2. For all $m \ge 1$, $f(X) = X + \gamma \operatorname{Tr}_{L/K}(X^3 + X^{q+2})$ is a permutation polynomial over $L$ if and only if $\gamma \in K$ or ($q = 2$, $\gamma^4 = \gamma$, and $\operatorname{Tr}_{L/K}(\gamma^3 + \gamma^4) = 0$) (`Papers.arxiv_2608_10776.theorem3_5_sharp`).

## Source & Attribution

- **Title**: *Permutation polynomials from the trace functions*
- **Author(s)**: Sartaj Ul Hasan, Ramandeep Kaur, Hridesh Kumar
- **Copyright**: Copyright © 2026 Sartaj Ul Hasan, Ramandeep Kaur, Hridesh Kumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.10776v1 (`arXiv:2608.10776v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, lemmas, propositions, and theorems in Sections 2–4 of *Permutation polynomials from the trace functions* (`arXiv:2608.10776`, `PPs_Trace.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 (Preliminaries)**: Relative trace polynomial identities and quadratic-extension trace lemmas (`lemma2_1`, `lemma2_2`, `lemma2_3`), odd-degree extension permutation polynomial (`lemma2_4`), involution permutation polynomial (`lemma2_5`), and the quadratic-extension specializations (`lemma2_6`, `lemma2_7`, `lemma2_8`, `lemma2_9`) derived in Remark 4.4.
- **Section 3 (Permutation Polynomials over $\mathbb{F}_{q^2}$ and $\mathbb{F}_{q^3}$)**: Complete necessary-and-sufficient characterizations for three classes of permutation polynomials of the form $X + \gamma \operatorname{Tr}_{L/K}(H(X))$ over quadratic and cubic extensions in characteristic $2$:
  1. Theorem 3.1: $H(X) = X^2 + X^{q+1}$ (`theorem3_1`),
  2. Theorem 3.2: $H(X) = X + X^2 + X^{2q-1}$ (`theorem3_2`),
  3. Theorem 3.3: $H(X) = X + X^3 + X^{q+2} + X^{2q-1}$ (`theorem3_3`).
- **Section 4 (Permutation Polynomials over $\mathbb{F}_{q^n}$ & Compositional Inverses)**: Complete characterizations for arbitrary-degree and odd-degree extensions, together with compositional inverses:
  1. Theorem 4.1: $H(X) = X^{(q+q^2)/2}$ for odd $[L : K]$, with explicit compositional inverse (`theorem3_4`, `theorem3_4_compInverse`),
  2. Theorem 4.2: $H(X) = X^3 + X^{q+2}$ for $m > 1$, together with the involution property (`theorem3_5`, `theorem3_5_involution`) and the sharp characterization covering $m = 1$ (`theorem3_5_sharp`, `theorem3_5_counterexample_gf16`; see `## Formalization Notes`),
  3. Theorem 4.3: $H(X) = c_1 X + c_2 X^2 + X^2 \operatorname{Tr}_{L/K}(X)$ (`theorem3_6`),
  4. Remark 4.4 (specializations `lemma2_6`–`lemma2_9`), Lemmas 4.5–4.7 (`lemma4_1`, `lemma4_2`, `lemma4_3`), Proposition 4.8 (`proposition4_1`) giving the explicit piecewise compositional inverse for Theorem 4.3, and Remark 4.9 (noting that $n = 2$ specializes Proposition 4.8 to results of Singh–Kumar–Prakash), along with joint non-vacuity witnesses on cubic extensions (`nonvacuity_cubic_extension`).

## Module Map

| Module | Source Reference | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2608.10776/Basic.lean` | Sections 1–2 (lines 147–191) | `relTracePoly`, `eval_relTracePoly`, `IsCompInverseMod`, `exists_root_quadratic_in_quadratic_ext`, `sum_inv_trace_eq_one_self`, `sum_trace_eq_one_eq_zero` |
| `Papers/arxiv-2608.10776/QuadraticTraceLemmas.lean` | Section 2, Lemmas 2.1–2.3 | `lemma2_1`, `lemma2_2`, `lemma2_3` |
| `Papers/arxiv-2608.10776/LowDegreeExtensions.lean` | Section 3, Theorems 3.1–3.3 | `theorem3_1`, `theorem3_2`, `theorem3_3` |
| `Papers/arxiv-2608.10776/OddExtensions.lean` | Section 2, Lemmas 2.4–2.5; Section 4, Theorems 4.1–4.2 | `theorem3_4_compInverse`, `theorem3_4`, `lemma2_4`, `lemma2_5`, `theorem3_5_involution`, `theorem3_5`, `theorem3_5_sharp`, `theorem3_5_counterexample_gf16` |
| `Papers/arxiv-2608.10776/TraceCubicExtensions.lean` | Section 4, Theorem 4.3 & Remark 4.4 (Lemmas 2.6–2.9) | `theorem3_6`, `lemma2_6`, `lemma2_7`, `lemma2_8`, `lemma2_9` |
| `Papers/arxiv-2608.10776/CompositionalInverse.lean` | Section 4, Lemmas 4.5–4.7 & Proposition 4.8 | `traceCubicPoly`, `traceCubicInversePoly`, `lemma4_1`, `lemma4_2`, `lemma4_3`, `proposition4_1`, `nonvacuity_cubic_extension` |
| `Papers/arxiv-2608.10776.lean` | Full paper entrypoint | Re-exports all modules in `Papers.arxiv_2608_10776` |
