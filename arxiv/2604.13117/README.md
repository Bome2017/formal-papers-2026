# Structure and Zero Asymptotics of Differential Operators Associated with $\Xi_n$ and $\Lambda_n$

Lean 4 formalization of Luc Ramsès Talla Waffo, *"Structure and Zero Asymptotics of Differential Operators Associated with $\Xi_n$ and $\Lambda_n$"* (`arXiv:2604.13117v1`).

## Scope

All definitions, propositions, lemmas, theorems, and corollaries in Part I (Sections 1–6) and Part II (Sections 7–9) of `arXiv:2604.13117v1` are formalized inside `namespace Papers.arxiv_2604_13117` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Three minor sign/boundary oversights in the source preprint (`arXiv:2604.13117v1`, Section 1 displays at $x = 0$ and the $n = 0$ boundary cases of Lemmas `\label{lem:An-interval-0b}` and `\label{lem:Bn-interval-0b}`) are documented with Lean counterexample witnesses and sharp amended statements in `## Formalization Notes`.

## Module Structure

- [`Papers/arxiv_2604_13117.lean`](Papers/arxiv_2604_13117/): Top-level module re-exporting all submodules below.
- [`Operators.lean`](Papers/arxiv_2604_13117/Operators.lean) (Part I, Sections 1–2): Definitions of the second-order differential operators $\mathcal{D}_{\Xi}$ and $\mathcal{D}_{\Lambda}$ (`dXi`, `dLambda`, `dXiFun`, `dLambdaFun`), monomial actions, degree and leading-coefficient formulae, boundary evaluations at $0$ and $1$, invariance of $(x - 1)\mathbb{R}[x]$, first-order factorizations $\mathcal{D}_{\Xi} = A_1 \circ B_1$ and $\mathcal{D}_{\Lambda} = A_2 \circ B_2$ (`prop:factorization`), weighted Sturm–Liouville representations (`prop:weighted-form`), and formal self-adjointness (`cor:formal-selfadjoint`).
- [`EigenvalueTheory.lean`](Papers/arxiv_2604_13117/EigenvalueTheory.lean) (Part I, Section 3): Sturm–Liouville orthogonality (`prop:orthogonality`) and complete hypergeometric basis solutions, indicial equations, and uniqueness theorems for the eigenvalue problems $\mathcal{D}_{\Xi}[f] = (2\alpha + 1)^2 f$ (`prop:eigen-DXi`) and $\mathcal{D}_{\Lambda}[g] = 4(\beta + 1)^2 g$ (`prop:eigen-DLambda`) on $(0, 1)$.
- [`HyperbolicityAndZeros.lean`](Papers/arxiv_2604_13117/HyperbolicityAndZeros.lean) (Part I, Sections 4–6): Upper-half-plane stability and real-hyperbolicity preservation for $A_n$, $B_n$, $\mathcal{D}_{\Xi}$, and $\mathcal{D}_{\Lambda}$ (`lem:An-hyperbolicity`, `lem:Bn-hyperbolicity`, `prop:D-hyperbolicity`); preservation of zeros in $(0, b)$ for $b \ge 1$ (`lem:An-interval-0b`, `lem:Bn-interval-0b`, `prop:D-interval-0b`) with $0 < b < 1$ sharpness counterexamples; strict root interlacing for $A_n$ and $B_n$ (`lem:An-interlacing`, `lem:Bn-interlacing`); non-interlacing counterexamples for $\mathcal{D}_{\Xi}$ and $\mathcal{D}_{\Lambda}$; and preservation of proper position (`def:proper-position`, `lem:proper-position-preservation`).
- [`IteratedSequences.lean`](Papers/arxiv_2604_13117/IteratedSequences.lean) (Part II, Sections 7–8 and Section 9 decomposition): Normalization sequences $a_n, b_n$, auxiliary families $\widetilde{\Xi}_n, \widetilde{\Lambda}_n$, general iterated sequences $P_n^\Xi, P_n^\Lambda$, closed-form representations (`prop:closed-form-iterates`), strict interlacing thresholds $3/7 < d/c < 1$ and $1/3 < d/c < 1$ (Propositions 8.1 and 8.2), and the logarithmic derivative decomposition (`lem:log-derivative-decomposition`).
- [`EulerianIdentities.lean`](Papers/arxiv_2604_13117/EulerianIdentities.lean) (Part II, Section 9): Type A and Type B Eulerian polynomials $A_m(w)$ and $B_m(w)$, exponential generating functions, root negativity, nonvanishing on the punctured slit disk $D^* = \{|w| < 1\} \setminus (-1, 0]$, and exact square-coordinate identities for $\widetilde{\Xi}_n(s^2)$, $\widetilde{\Lambda}_n(s^2)$, $R_n^\Xi(s^2)$, and $R_n^\Lambda(s^2)$.
- [`EulerianCauchyAsymptotics.lean`](Papers/arxiv_2604_13117/EulerianCauchyAsymptotics.lean) (Part II, Section 9): Geometry and principal square root on the slit domain $\Omega = \mathbb{C} \setminus (-\infty, 1]$, properties of the Cayley–Möbius parameter $u(z) = (\sqrt{z} - 1)/(\sqrt{z} + 1)$, and locally uniform Cauchy-integral quotient and logarithmic derivative asymptotics for $A_m$ and $B_m$ on $D^* \setminus \{0\}$.
- [`EulerianAsymptotics.lean`](Papers/arxiv_2604_13117/EulerianAsymptotics.lean) (Part II, Section 9): Locally uniform ratio asymptotics $R_n^\Xi, R_n^\Lambda \to -1/(\log u)^2$ on $\Omega$ (`lem:ratio-asymptotics`), vanishing of the rank-one perturbation term (`lem:correction-term-vanishes`), and locally uniform convergence of the normalized logarithmic derivatives $s_n^\Xi, s_n^\Lambda \to s_\infty$ on $\Omega$ (`thm:log-derivative-general-sequences`).
- [`LimitDistribution.lean`](Papers/arxiv_2604_13117/LimitDistribution.lean) (Part II, Section 9): Explicit limiting density $\rho(x)$, cumulative distribution function $F(x)$, inverse quantile function $F^{-1}(t) = \tanh^2(\frac{\pi}{2}\tan(\frac{\pi t}{2}))$, and probability measure $\mu$ on $(0, 1)$, together with absolute continuity and smoothness/monotonicity properties.
- [`ZeroAsymptotics.lean`](Papers/arxiv_2604_13117/ZeroAsymptotics.lean) (Part II, Section 9): Empirical real-zero measures, Stieltjes transform identification $\int (x - z)^{-1} d\mu(x) = -s_\infty(z)$ on the upper half-plane, weak convergence of the empirical zero distributions of $P_n^\Xi$ and $P_n^\Lambda$ to $\mu$ (`cor:transport-zero-distribution`), pointwise convergence of empirical distribution functions to $F$ (`cor:transport-density-cdf`), and the asymptotic quantile law for ordered zeros (`cor:transport-quantiles`).

## Formalization Notes

All line numbers and labels below refer to the compiled LaTeX source `article4.tex` of `arXiv:2604.13117v1`.

### 1. Sign of $6p'(0)$ in the boundary evaluations at $x = 0$ (Section 1, lines 250–260)

- **Source statement**: In Section 1 (`article4.tex`, lines 250–260), the evaluations of $\mathcal{D}_{\Xi}[p]$ and $\mathcal{D}_{\Lambda}[p]$ at $x = 0$ are written as
  $$(\mathcal{D}_{\Xi}[p])(0) = -6p'(0) - 5p(0), \qquad (\mathcal{D}_{\Lambda}[p])(0) = -6p'(0) - 8p(0).$$
- **Note**: Substituting $x = 0$ into the defining formulas
  $$\mathcal{D}_{\Xi}[p](x) = 4x(x - 1)^2 p''(x) + 2(x - 1)(7x - 3)p'(x) + (6x - 5)p(x)$$
  and
  $$\mathcal{D}_{\Lambda}[p](x) = 4x(x - 1)^2 p''(x) + 6(x - 1)(3x - 1)p'(x) + 4(3x - 2)p(x)$$
  gives first-order coefficients $2(0 - 1)(7 \cdot 0 - 3) = +6$ and $6(0 - 1)(3 \cdot 0 - 1) = +6$, respectively. Hence the true identities are
  $$(\mathcal{D}_{\Xi}[p])(0) = 6p'(0) - 5p(0), \qquad (\mathcal{D}_{\Lambda}[p])(0) = 6p'(0) - 8p(0).$$
- **Counterexample witnesses**: For $p(x) = x$ over $\mathbb{R}$, $(\mathcal{D}_{\Xi}[X])(0) = 6 \neq -6$ (`Papers.arxiv_2604_13117.dXi_eval_zero_erratum_witness`) and $(\mathcal{D}_{\Lambda}[X])(0) = 6 \neq -6$ (`Papers.arxiv_2604_13117.dLambda_eval_zero_erratum_witness`).
- **Amended formalization**: `Papers.arxiv_2604_13117.eval_dXi_zero` and `Papers.arxiv_2604_13117.eval_dLambda_zero` in [`Operators.lean`](Papers/arxiv_2604_13117/Operators.lean).

### 2. Boundary case $n = 0$ in Lemma `\label{lem:An-interval-0b}` (Section 5, lines 805–807)

- **Source statement**: Lemma `\label{lem:An-interval-0b}` states that for every $n \in \mathbb{N}_0$, every $b \ge 1$, and every polynomial $f \in \mathbb{R}[x]$ all of whose zeros lie in $(0, b)$, all zeros of $A_n[f] = 2(x - 1)f'(x) + n f(x)$ also lie in $(0, b)$.
- **Note**: When $n = 0$, $A_0[f](x) = 2(x - 1)f'(x)$ vanishes identically if $f$ is a nonzero constant, and has $x = 1 \notin (0, 1)$ as a zero whenever $b = 1$ and $\deg f \ge 1$ (where the proof's step $A_n[f](1) = n f(1) \neq 0$ fails because $n = 0$).
- **Counterexample witnesses**:
  1. $n = 0$, $b = 1$, $f(x) = 1$: all zeros of $f$ lie vacuously in $(0, 1)$, while $A_0[1] = 0$ (`Papers.arxiv_2604_13117.lem_An_interval_0b_erratum_witness_const`).
  2. $n = 0$, $b = 1$, $f(x) = x - \frac{1}{2}$: the unique zero $\frac{1}{2}$ of $f$ lies in $(0, 1)$, while $A_0[f](x) = 2(x - 1)$ has zero $1 \notin (0, 1)$ (`Papers.arxiv_2604_13117.lem_An_interval_0b_erratum_witness_linear`).
- **Amended formalization**: `Papers.arxiv_2604_13117.allRootsInIoo_aOp` in [`HyperbolicityAndZeros.lean`](Papers/arxiv_2604_13117/HyperbolicityAndZeros.lean) adds the exact necessary and sufficient guard `1 ≤ n ∨ (1 < b ∧ 0 < f.natDegree)`.

### 3. Boundary case $n = 0$ in Lemma `\label{lem:Bn-interval-0b}` (Section 5, lines 846–848)

- **Source statement**: Lemma `\label{lem:Bn-interval-0b}` states that for every $b \ge 1$, every $n \in \mathbb{N}_0$, and every polynomial $f \in \mathbb{R}[x]$ all of whose zeros lie in $(0, b)$, all zeros of $B_n[f] = 2x(x - 1)f'(x) + ((n + 1)x - 1)f(x)$ also lie in $(0, b)$.
- **Note**: When $n = 0$, $B_0[f](1) = 0 \cdot f(1) = 0$ for every polynomial $f$ (as noted in the paper's Remark at lines 1080–1086), so $x = 1 \notin (0, 1)$ is always a zero when $b = 1$.
- **Counterexample witness**: $n = 0$, $b = 1$, $f(x) = x - \frac{1}{2}$: $f$ has its unique zero $\frac{1}{2} \in (0, 1)$, while $B_0[f]$ has zero $1 \notin (0, 1)$ (`Papers.arxiv_2604_13117.lem_Bn_interval_0b_erratum_witness`).
- **Amended formalization**: `Papers.arxiv_2604_13117.allRootsInIoo_bOp` in [`HyperbolicityAndZeros.lean`](Papers/arxiv_2604_13117/HyperbolicityAndZeros.lean) adds the exact necessary and sufficient guard `1 ≤ n ∨ 1 < b`.

## Source & Attribution

- **Title**: *Structure and Zero Asymptotics of Differential Operators Associated with $\Xi_n$ and $\Lambda_n$*
- **Author(s)**: Luc Ramsès Talla Waffo
- **Copyright**: Copyright © 2026 Luc Ramsès Talla Waffo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.13117 (`arXiv:2604.13117v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
