# Low-Order Inclusion Probabilities Do Not Determine Asymptotic Normality

Formalization in Lean 4 of Jiahua Chen, *Low-Order Inclusion Probabilities Do Not Determine Asymptotic Normality* (`arXiv:2610.09168v1`).

## Source & Attribution

- **Title**: *Low-Order Inclusion Probabilities Do Not Determine Asymptotic Normality*
- **Author(s)**: Jiahua Chen
- **Copyright**: Copyright © 2026 Jiahua Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.09168 (`arXiv:2610.09168v1`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, lemmas, theorems, numerical parameter instantiations, and the open higher-order conjecture from `main_2026Oct6.tex` (`arXiv:2610.09168v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Section-to-Module Map

| Source Section (`main_2026Oct6.tex`) | Lean Module | Main Results |
|:--- |:--- |:--- |
| Section 1 (`Introduction`) & Section 2 | `Papers/arxiv_2610_09168/BlockDesignSampling.lean` | SRSWOR sample-mean and sample-total moments; BIBD parameter identities $NR = Bn$ and $R(n-1) = \lambda(N-1)$; first- and second-moment determination by $\pi_i$ and $\pi_{ij}$; strength-$t$ block-design joint inclusion equivalence $\pi_{i_1 \cdots i_s} = n^{(s)}/N^{(s)} = \binom{n}{s}/\binom{N}{s}$ |
| Section 3 | `Papers/arxiv_2610_09168/ProjectivePlaneBIBD.lean` & `Papers/arxiv_2610_09168/BlockDesignSampling.lean` | Finite fields $\mathbb{F}_q$ and $\mathrm{GF}(p^m)$; projective plane $PG(2, F)$ on `Projectivization F (Fin 3 → F)` ($N = q^2 + q + 1$, $n = q + 1$); symmetric $(q^2 + q + 1, q + 1, 1)$-BIBD; cyclic Singer difference-set representation on $\mathbb{Z}_N$ and cyclic shift sampling |
| Subsection 4.1 (`Prescribing the BIBD sample totals`) | `Papers/arxiv_2610_09168/ProjectivePlaneBIBD.lean` & `Papers/arxiv_2610_09168/ExponentialQuantile.lean` | Incidence matrix algebra $A A^\top = A^\top A = qI + J$, inverse population $\mathbf{y} = q^{-1} A^\top \mathbf{w}$, centered exponential law $E - 1$, and centered exponential-quantile sequence $\mathbf{w}_N$ with $\sum w_{N,i} = 0$, $O(\log N)$ bounds, $N^{-1}\|\mathbf{w}_N\|^2 \to 1$, and weak convergence to $E - 1$ |
| Subsections 4.2–4.3 (`The SRSWOR requirement`, `Existence of a suitable permutation`) | `Papers/arxiv_2610_09168/PermutationConcentration.lean` | Uniform permutation pushforward to SRSWOR, permuted populations $\mathbf{y}_\tau = q^{-1} A^\top \tau(\mathbf{w}_N)$, exact variance equality $\mathrm{Var}(T_{\mathrm{SRS}}) = \mathrm{Var}(T_{\mathrm{BIBD}}) \to 1$, Serfling exponential tail and union bounds for $\max_i \lvert y_{i\tau}\rvert$, existence of non-dominating permutations $\tau_q$, and Lindeberg ratio convergence to $0$ |
| Subsection 4.4 | `Papers/arxiv_2610_09168/Counterexample.lean` | Weak convergence $T_{\mathrm{BIBD}} \xrightarrow{d} E - 1$ versus $T_{\mathrm{SRS}} \xrightarrow{d} N(0, 1)$ under exact agreement of first- and second-order inclusion probabilities, expectations, and variances (`theorem_counterexample_of_fieldSeq`, `theorem_counterexample`) |
| Section 5 | `Papers/arxiv_2610_09168/PermutationConcentration.lean` | Concrete parameters for $\mathrm{GF}(2^{10})$ ($q = 1024$, $N = 1{,}049{,}601$, $n = 1025$), cyclic Singer representation, single-random-permutation tail guarantee $\ge 1 - 2 / 1{,}049{,}601^2$, and exact BIBD sample-total law |
| Section 6 | `Papers/arxiv_2610_09168/BlockDesignSampling.lean` & `Papers/arxiv_2610_09168/Counterexample.lean` | Unconditional resolution for $r = 2$ and $r = 1$ (`higherOrderInclusionInsufficiencyAt_two`, `higherOrderInclusionInsufficiencyAt_one`) and statement of the open higher-order inclusion insufficiency conjecture (`ProbabilityTheory.HigherOrderInclusionInsufficiencyConjecture`) |
