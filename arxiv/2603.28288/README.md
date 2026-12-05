# FI-KAN: Fractal Interpolation Kolmogorov–Arnold Networks (`arXiv:2603.28288v1`)

## Formalization Notes

The notes below record six statement discrepancies identified during the Lean 4 formalization of:

- **Title**: *FI-KAN: Fractal Interpolation Kolmogorov-Arnold Networks*
- **Author**: Gnankan Landry Regis N'guessan
- **Version**: `arXiv:2603.28288v1` (`main.tex`)

---

### 1. Section 2.2, Theorem 2.2 (lines 306–309)

#### Source Location

`main.tex` (`arXiv:2603.28288v1`), Section 2.2, Theorem 2.2, lines 306–309.

#### Printed Statement

> **Theorem 2.2 (Barnsley, 1986).** If $|d_i| < 1$ for all $i = 1, \ldots, N$, then the IFS (4)
> has a unique attractor that is the graph of a continuous function $f^* \colon [a, b] \to \mathbb{R}$
> satisfying $f^*(x_i) = y_i$ for all $i$.

#### Note

While the continuous Read–Bajraktarević fixed point $f^* \in C([a, b], \mathbb{R})$ exists and is
unique for every $N \ge 1$, uniqueness of $\mathrm{Graph}(f^*)$ among nonempty compact invariant
subsets of $[a, b] \times \mathbb{R}$ under the Hutchinson union $\bigcup_{i=1}^N w_i(\cdot)$
requires $N \ge 2$ so that the horizontal affine maps $L_i(x) = x_{i-1} + (x - a)/N$ are strict
contractions. When $N = 1$, $L_1(x) = x$ has horizontal contraction factor $1$, and the endpoint
singleton $\{(a, y_0)\}$ is also invariant under $w_1$.

In addition, `Papers/arxiv_2603_28288/FIF.lean` specializes the arbitrary strictly increasing knots
$a = x_0 < x_1 < \cdots < x_N = b$ of Definition 2.1 and Theorem 2.2 to the uniform grid
`uniformGrid` ($x_i = a + i(b-a)/N$), matching the uniform-grid standing convention of Sections 3–4.

#### Counterexample

For $N = 1$ on any interval $[a, b]$ ($a < b$) with $|d_1| < 1$, $w_1(a, y_0) = (a, y_0)$, so
$K_0 = \{(a, y_0)\}$ satisfies $w_1(K_0) = K_0$ while $(b, f^*(b)) \in \mathrm{Graph}(f^*) \setminus K_0$
(`Papers.arxiv_2603_28288.exists_other_attractor_fifIFSMap_one` in
`Papers/arxiv_2603_28288/FIF.lean`).

#### Amended Statement

On `uniformGrid`, existence and uniqueness of the continuous RB fixed point $f^*$ hold for all
$N \ge 1$ (`Papers.arxiv_2603_28288.existsUnique_fif`), and uniqueness of $\mathrm{Graph}(f^*)$
among all nonempty compact IFS-invariant sets holds for all $N \ge 2$
(`Papers.arxiv_2603_28288.graph_fif_is_unique_attractor`).

---

### 2. Section 2.2, Theorem 2.3 (lines 311–322)

#### Source Location

`main.tex` (`arXiv:2603.28288v1`), Section 2.2, Theorem 2.3, lines 311–322.

#### Printed Statement

> **Theorem 2.3 (Fractal Dimension; Barnsley, 1986).** For the FIF $f^*$ with $c_i = 0$ and
> $|d_i| < 1$, the box-counting dimension of the graph satisfies
> $$\dim_{\mathrm{B}}\bigl(\mathrm{Graph}(f^*)\bigr) = \begin{cases} 1 & \text{if } \sum_{i=1}^N |d_i| \le 1, \\[4pt] 1 + \dfrac{\log \sum_{i=1}^N |d_i|}{\log N} & \text{if } \sum_{i=1}^N |d_i| > 1. \end{cases}$$

#### Note

In Barnsley's box-counting dimension theorem (Barnsley, 1986, Theorem 3), the supercritical
formula $1 + \log\bigl(\sum_{i=1}^N |d_i|\bigr) / \log N$ when $\sum_{i=1}^N |d_i| > 1$ requires
$N \ge 2$ and the standard non-collinearity hypothesis that the interpolation points
$\{(x_i, y_i)\}_{i=0}^N$ do not all lie on a single straight line. When all interpolation points
are collinear, the unique FIF $f^*$ is the affine line segment joining $(x_0, y_0)$ to
$(x_N, y_N)$, whose graph has box-counting dimension $1$ regardless of $\sum_{i=1}^N |d_i|$.

#### Counterexample

On $[a, b] = [0, 1]$ with $N = 2$, collinear interpolation ordinates $y = (0, 0, 0)$, and
contraction parameters $d = (3/4, 3/4)$:
- Every contraction factor satisfies $|d_i| = 3/4 < 1$, and $\sum_{i=1}^2 |d_i| = 3/2 > 1$.
- All shear coefficients vanish: $c_i = 0$ for $i = 1, 2$.
- The unique FIF is $f^*(x) = 0$, whose graph is $[0, 1] \times \{0\}$ and has box-counting
  dimension $\dim_{\mathrm{B}}(\mathrm{Graph}(f^*)) = 1 \ne 1 + \log(3/2) / \log 2$.

This counterexample is formalized in
`Papers.arxiv_2603_28288.upperBoxDim_fifGraphSet_zero_ord_eq_one` in
`Papers/arxiv_2603_28288/FractalDimension.lean`.

#### Amended Statement

Under $N \ge 2$ and `NonCollinearData y` (there exists $i \in \{0, \dots, N\}$ such that
$y_i \ne y_0 + (y_N - y_0)(i / N)$), both lower and upper box-counting dimensions satisfy
$$\underline{\dim}_{\mathrm{B}}\bigl(\mathrm{Graph}(f^*)\bigr) = \overline{\dim}_{\mathrm{B}}\bigl(\mathrm{Graph}(f^*)\bigr) = 1 + \frac{\log \sum_{i=1}^N |d_i|}{\log N}$$
whenever $\sum_{i=1}^N |d_i| > 1$ (proved in
`Papers.arxiv_2603_28288.lowerBoxDim_fifGraphSet_eq_of_sum_gt_one` and
`Papers.arxiv_2603_28288.upperBoxDim_fifGraphSet_eq_of_sum_gt_one`, with non-collinearity
verified for all Kronecker basis vectors $j \in \{0, \dots, N\}$ in
`Papers.arxiv_2603_28288.nonCollinearData_kroneckerOrd`).

---

### 3. Section 2.3, Equations (9)–(10) (lines 351–378)

#### Source Location

`main.tex` (`arXiv:2603.28288v1`), Section 2.3, Equations (9)–(10), lines 351–378.

#### Printed Statements

> Given a base function $b \in C([a, b])$ that interpolates the data $\{(x_i, y_i)\}_{i=0}^N$, the
> $\alpha$-fractal function $f_b^\alpha$ is defined as the FIF satisfying
> $$f_b^\alpha(L_i(x)) = \alpha_i f_b^\alpha(x) + b(L_i(x)) - \alpha_i b(x), \qquad (9)$$
> where $\alpha_i \in (-1, 1)$ are the fractal parameters and $b$ is the base function. Setting
> $h = f_b^\alpha - b$, one obtains
> $$h(L_i(x)) = \alpha_i h(x), \quad h(x_j) = 0 \text{ for all } j. \qquad (10)$$

#### Note

In Navascués's $\alpha$-fractal construction (Navascués, 2005), given a target function
$f \in C([a, b])$ and a base function $b \in C([a, b])$ with $b(a) = f(a)$ and $b(b) = f(b)$, the
functional equation is $f^\alpha(L_i(x)) = f(L_i(x)) + \alpha_i (f^\alpha(x) - b(x))$. Printed
Equation (9) replaces $f(L_i(x))$ by $b(L_i(x))$, reducing Equation (10) to the homogeneous
recursion $h(L_i(x)) = \alpha_i h(x)$. Because $[a, b] = \bigcup_{i=1}^N L_i([a, b])$ and
$\max_i |\alpha_i| < 1$, any continuous solution satisfies $\|h\|_\infty \le (\max_i |\alpha_i|) \|h\|_\infty$,
hence $h \equiv 0$ and $f_b^\alpha \equiv b$ independently of $\alpha$ (so properties 2–3 in lines
374–376 become vacuous under printed Equation (9)).

#### Formal Collapse Proof

Every continuous solution to printed Equation (10) vanishes identically
(`Papers.arxiv_2603_28288.eq_zero_of_printed_alphaPerturb_eq`,
`Papers.arxiv_2603_28288.alphaPerturb_eq_zero`) and every continuous solution to printed
Equation (9) equals $b$ identically for all $\alpha \in (-1, 1)^N$
(`Papers.arxiv_2603_28288.eq_base_of_printed_navascues_eq`,
`Papers.arxiv_2603_28288.alphaFractal_eq_base`) in
`Papers/arxiv_2603_28288/TruncationAndArchitecture.lean`.

#### Amended Statement

For any target $f \in C([a, b], \mathbb{R})$ and endpoint-compatible base
$b \in C([a, b], \mathbb{R})$ ($b(a) = f(a)$, $b(b) = f(b)$), the Read–Bajraktarević operator
$(T_\alpha g)(L_i(x)) = f(L_i(x)) + \alpha_i (g(x) - b(x))$ is a strict contraction with constant
$\max_i |\alpha_i| < 1$ (`Papers.arxiv_2603_28288.contractingWith_navascuesRbOp`), yielding a
unique continuous fixed point $f^\alpha$ (`Papers.arxiv_2603_28288.navascuesAlphaFractal`,
`Papers.arxiv_2603_28288.existsUnique_navascuesAlphaFractal`) whose perturbation
$h = f^\alpha - f$ satisfies $h(L_i(x)) = \alpha_i (h(x) + f(x) - b(x))$
(`Papers.arxiv_2603_28288.navascuesAlphaPerturb_rb_eq`), interpolates $f^\alpha(x_k) = f(x_k)$ at
all grid points (`Papers.arxiv_2603_28288.navascuesAlphaFractal_apply_grid`), recovers $f^0 = f$
at $\alpha = 0$ (`Papers.arxiv_2603_28288.navascuesAlphaFractal_zero_eq`), satisfies
$f^\alpha = f \iff (\alpha = 0 \lor f = b)$
(`Papers.arxiv_2603_28288.navascuesAlphaFractal_eq_target_iff`, with explicit witness
`Papers.arxiv_2603_28288.exists_navascuesAlphaFractal_nontrivial`), and satisfies the sharp local
Lipschitz bound $\|f^\alpha - f^{\alpha'}\|_\infty \le \frac{\|f - b\|_\infty}{(1 - \delta)^2} \|\alpha - \alpha'\|_\infty$
on $[-\delta, \delta]^N$ (`Papers.arxiv_2603_28288.norm_navascuesAlphaFractal_sub_le`,
`Papers.arxiv_2603_28288.continuous_navascuesAlphaFractal`).

---

### 4. Section 4.1, Lemma 4.3, Equation (21) (lines 682–691)

#### Source Location

`main.tex` (`arXiv:2603.28288v1`), Section 4.1, Lemma 4.3, Equation (21), lines 682–691.

#### Printed Statement

> **Lemma 4.3 (Continuity in the Contraction Parameters).** The map $\mathbf{d} \mapsto \varphi_j(\cdot; \mathbf{d})$
> is continuous from $(-1, 1)^N$ to $C([a, b])$ equipped with the supremum norm. More precisely,
> for $\mathbf{d}, \mathbf{d}' \in [-\delta, \delta]^N$ with $\delta < 1$:
> $$\|\varphi_j(\cdot; \mathbf{d}) - \varphi_j(\cdot; \mathbf{d}')\|_\infty \le \frac{C_j}{1 - \delta} \|\mathbf{d} - \mathbf{d}'\|_\infty, \qquad (21)$$
> where $C_j$ depends only on the grid and the index $j$.

#### Note

In the proof (line 712), the authors derive $(1 - \delta)\|\varphi_j(\cdot; \mathbf{d}) - \varphi_j(\cdot; \mathbf{d}')\|_\infty \le \|\mathbf{d} - \mathbf{d}'\|_\infty \|\varphi_j(\cdot; \mathbf{d}')\|_\infty$
and set $C_j = \|\varphi_j(\cdot; \mathbf{d}')\|_\infty$. However, $\|\varphi_j(\cdot; \mathbf{d}')\|_\infty$
depends on $\mathbf{d}'$ and blows up at rate $\Theta((1 - \delta)^{-1})$ as $\delta \to 1^-$, so
the true uniform Lipschitz constant over $[-\delta, \delta]^N$ scales as $\Theta((1 - \delta)^{-2})$
rather than $O((1 - \delta)^{-1})$.

#### Counterexample

On $[a, b] = [0, 1]$ with $N = 2$ and interior basis index $j = 1$, the 2-cycle $\{1/3, 2/3\}$
under $(L_1, L_2)$ yields $\varphi_1(1/3; (t, t)) = \frac{2}{3(1 - t)}$ for all $t \in (-1, 1)$
(`Papers.arxiv_2603_28288.fifBasis_two_mid_one_third`). Taking $\mathbf{d} = (\delta, \delta)$
and $\mathbf{d}' = (2\delta - 1, 2\delta - 1)$ for $\delta \in (1/2, 1)$ gives
$\mathbf{d}, \mathbf{d}' \in [-\delta, \delta]^2$, $\|\mathbf{d} - \mathbf{d}'\|_\infty = 1 - \delta$,
and
$$\|\varphi_1(\cdot; \mathbf{d}) - \varphi_1(\cdot; \mathbf{d}')\|_\infty \ge \frac{1}{3(1 - \delta)} = \frac{1}{3(1 - \delta)^2} \|\mathbf{d} - \mathbf{d}'\|_\infty$$
(`Papers.arxiv_2603_28288.fifBasis_sub_lower_bound_quadratic`), giving a counterexample to the existence of any
$\delta$-independent constant $C_1$ satisfying Equation (21) (`Papers.arxiv_2603_28288.not_exists_linear_inv_lipschitz_fifBasis`
in `Papers/arxiv_2603_28288/FIF.lean`).

#### Amended Statement

For every $\delta \in [0, 1)$, every basis index $j \in \{0, \dots, N\}$, and all
$\mathbf{d}, \mathbf{d}' \in [-\delta, \delta]^N$,
$$\|\varphi_j(\cdot; \mathbf{d}) - \varphi_j(\cdot; \mathbf{d}')\|_\infty \le \frac{1}{(1 - \delta)^2} \|\mathbf{d} - \mathbf{d}'\|_\infty$$
(`Papers.arxiv_2603_28288.norm_fifBasis_sub_le_uniform`,
`Papers.arxiv_2603_28288.lipschitzOnWith_fifBasis`), which implies continuity of
$\mathbf{d} \mapsto \varphi_j(\cdot; \mathbf{d})$ on $(-1, 1)^N$
(`Papers.arxiv_2603_28288.continuous_fifBasis`).

---

### 5. Section 4.3, Theorem 4.7 (lines 783–790)

#### Source Location

`main.tex` (`arXiv:2603.28288v1`), Section 4.3, Theorem 4.7, lines 783–790.

#### Printed Statement

> **Theorem 4.7 (Variation Dichotomy for FIF Bases).** Let $\varphi_j(\cdot; \mathbf{d})$ be a
> FIF basis function on $N$ intervals with non-degenerate data (i.e., $j \notin \{0, N\}$ or the
> endpoint basis is non-trivial). Then:
> (i) If $\sum_{i=1}^N |d_i| \le 1$, then $V(\varphi_j) < \infty$. In particular, when
> $\mathbf{d} = \mathbf{0}$, $V(\varphi_j) = 2$ (the hat function variation).
> (ii) If $\sum_{i=1}^N |d_i| > 1$, then $V(\varphi_j) = \infty$.

#### Note

1. **Critical boundary $\sum_{i=1}^N |d_i| = 1$ in part (i):** The variation recursion
   $V(T_{\mathbf{d}}(g)) \le \bigl(\sum_{i=1}^N |d_i|\bigr) V(g) + C_{\mathrm{grid}}$ is strictly
   contractive only when $\sum_{i=1}^N |d_i| < 1$. At the equality boundary $\sum_{i=1}^N |d_i| = 1$,
   the recursion is merely non-expansive and $V(\varphi_j)$ can diverge to $\infty$.
2. **Endpoint hat variation at $\mathbf{d} = \mathbf{0}$:** At $\mathbf{d} = \mathbf{0}$, interior
   hat functions ($0 < j < N$) rise from $0$ to $1$ and fall back to $0$, giving $V(\varphi_j) = 2$,
   whereas the half-hat endpoint basis functions $j \in \{0, N\}$ are monotone from $1$ to $0$ (or
   $0$ to $1$) and therefore satisfy $V(\varphi_0) = V(\varphi_N) = 1 \ne 2$.

#### Counterexample

On $[a, b] = [0, 1]$ with $N = 2$, interior index $j = 1$ (Kronecker ordinates $y = (0, 1, 0)$),
and $d = (1/2, 1/2)$, we have $|d_i| = 1/2 < 1$ and $\sum_{i=1}^2 |d_i| = 1$, while $\varphi_1$ is
twice the classical Takagi function and has $V(\varphi_1) = \infty$
(`Papers.arxiv_2603_28288.eVariationOn_takagiBasis_eq_top` in
`Papers/arxiv_2603_28288/VariationAndRegularizer.lean`).

#### Amended Statements

- For $\sum_{i=1}^N |d_i| < 1$, every FIF $f^*$ (and every FIF basis function $\varphi_j$) has
  finite total variation (`BoundedVariationOn`), and at $\mathbf{d} = \mathbf{0}$ the total
  variation equals $2$ for interior nodes $0 < j < N$ and $1$ for endpoint nodes $j \in \{0, N\}$
  (`Papers.arxiv_2603_28288.boundedVariationOn_fif_of_sum_lt_one`,
  `Papers.arxiv_2603_28288.boundedVariationOn_fifBasis_of_sum_lt_one`,
  `Papers.arxiv_2603_28288.eVariationOn_fifBasis_zero_eq_two`, and
  `Papers.arxiv_2603_28288.eVariationOn_fifBasis_zero_endpoints`).
- Whenever $\sum_{i=1}^N |d_i| > 1$ (with $|d_i| < 1$, which automatically implies $N \ge 2$),
  every FIF basis function $\varphi_j$ for all $j \in \{0, \dots, N\}$ (both interior and endpoint
  indices) has infinite total variation $V(\varphi_j) = \infty$
  (`Papers.arxiv_2603_28288.eVariationOn_fifBasis_eq_top_of_sum_gt_one`).

---

### 6. Section 4.6, Proposition 4.15(ii), (v) (lines 921–938)

#### Source Location

`main.tex` (`arXiv:2603.28288v1`), Section 4.6, Proposition 4.15, lines 921–938.

#### Printed Statements

> **Proposition 4.15 (Regularizer Properties).** Define
> $\Delta(\mathbf{d}) = \dim_{\mathrm{B}}(\mathbf{d}) - 1 = \log^+\bigl(\sum_i |d_i|\bigr)/\log N$
> and $R(\mathbf{d}) = \Delta(\mathbf{d})^2$. Then:
> - **(ii) Smoothness:** $R$ is continuously differentiable on
>   $(-1,1)^N \setminus \{\mathbf{d} : \sum_i |d_i| = 1\}$ and Lipschitz on $(-1,1)^N$.
> - **(v) Local convexity:** $R$ is convex on the set
>   $\{\mathbf{d} : 1 \le \sum_i |d_i| \le e\}$, which includes a neighborhood of the transition
>   surface $\sum_i |d_i| = 1$.

#### Note

1. **Coordinate-hyperplane non-differentiability in part (ii):** In the active region
   $\sum_{j=1}^N |d_j| > 1$ (which occurs for $N \ge 3$ even when one coordinate vanishes),
   $R(\mathbf{d}) = \bigl(\log(\sum_j |d_j|) / \log N\bigr)^2$ depends on $|d_i|$, which is not
   differentiable at $d_i = 0$ (consistent with Proposition 4.15(iii), which restricts the partial
   derivative formula to $d_i \ne 0$).
2. **Non-convexity of the annular domain in part (v):** The set
   $A = \{\mathbf{d} \in \mathbb{R}^N : 1 \le \sum_{i=1}^N |d_i| \le e\}$ is a hollow $\ell^1$
   annulus excluding the origin $\mathbf{0}$ and is therefore not a convex set. The function $R$ is
   convex on the full $\ell^1$ sublevel ball $\{\mathbf{d} \in \mathbb{R}^N : \sum_{i=1}^N |d_i| \le e\}$.

#### Counterexamples

1. **Non-differentiability at a zero coordinate:** For $N = 3$ and
   $\mathbf{d} = (3/4, 3/4, 0) \in (-1, 1)^3$, we have $\sum_{i=1}^3 |d_i| = 3/2 \ne 1$, yet along
   the third coordinate direction $t \mapsto R(3/4, 3/4, t)$ has distinct right and left
   derivatives $\pm \frac{2 \log(3/2)}{(3/2)(\log 3)^2} \ne 0$ at $t = 0$, so $R$ is not
   differentiable at $\mathbf{d}$
   (`Papers.arxiv_2603_28288.not_differentiableAt_edgeFractalReg_zero_coord`).
2. **Non-convexity of the annulus:** For $N = 2$, the points $\mathbf{d}_1 = (3/4, 3/4)$ and
   $\mathbf{d}_2 = (-3/4, -3/4)$ both satisfy $\sum_{i=1}^2 |d_i| = 3/2 \in [1, e]$, whereas their
   midpoint $\frac{1}{2}\mathbf{d}_1 + \frac{1}{2}\mathbf{d}_2 = (0, 0)$ satisfies
   $\sum_{i=1}^2 |0| = 0 < 1$
   (`Papers.arxiv_2603_28288.not_convex_annulus_edgeFractalReg`).

#### Amended Statements

- $R$ is $C^\infty$ on the open subcritical ball $\{\mathbf{d} : \sum_i |d_i| < 1\}$
  (`Papers.arxiv_2603_28288.contDiffAt_edgeFractalReg_of_sum_lt_one`), differentiable at every
  point of $\{\mathbf{d} : \sum_i |d_i| > 1\}$ with $d_i \ne 0$ for all $i$
  (`Papers.arxiv_2603_28288.differentiableAt_edgeFractalReg_of_sum_gt_one`), and globally
  Lipschitz on $\mathbb{R}^N$ and $(-1, 1)^N$ with Lipschitz constant $2N / (\log N)^2$
  (`Papers.arxiv_2603_28288.lipschitzWith_edgeFractalReg`,
  `Papers.arxiv_2603_28288.lipschitzWith_edgeFractalReg_contractionVec`).
- $R$ is convex (`ConvexOn ℝ`) on the full sublevel ball
  $\{\mathbf{d} \in \mathbb{R}^N : \sum_{i=1}^N |d_i| \le e\}$, which is convex and contains an
  open neighborhood of the transition surface $\{\mathbf{d} : \sum_{i=1}^N |d_i| = 1\}$
  (`Papers.arxiv_2603_28288.convexOn_edgeFractalReg_sublevel`).

## Source & Attribution

- **Title**: *FI-KAN: Fractal Interpolation Kolmogorov-Arnold Networks*
- **Author(s)**: Gnankan Landry Regis N'guessan
- **Copyright**: Copyright © 2026 Gnankan Landry Regis N'guessan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.28288 (`arXiv:2603.28288v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Overview and Scope

This directory contains a Lean 4 formalization of the mathematical definitions, algorithms, and
approximation-theoretic results of `arXiv:2603.28288v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no imported megatheorems or unproven conjecture hypotheses.

The paper introduces **Fractal Interpolation Kolmogorov–Arnold Networks (FI-KAN)**, replacing or
augmenting the fixed-grid B-spline edge activations of Kolmogorov–Arnold Networks (KAN) with
learnable fractal interpolation function (FIF) bases from iterated function system (IFS) theory:

1. **Barnsley Fractal Interpolation Functions and Basis System (Sections 2.2 & 4.1)**:
   Given a uniform partition $x_i = a + i(b-a)/N$ ($0 \le i \le N$) and vertical contraction
   factors $\mathbf{d} = (d_1, \dots, d_N) \in (-1, 1)^N$, the Read–Bajraktarević (RB) operator
   $T_{\mathbf{d}}$ is a strict contraction on continuous endpoint-fixing functions in
   $C([a, b], \mathbb{R})$ (and on `NonemptyCompacts ([a, b] × ℝ)` in a weighted metric),
   yielding a unique FIF $f^*$ whose graph is the unique compact IFS attractor. Specializing to
   Kronecker ordinates $\delta_{ij}$ produces a continuous partition-of-unity basis
   $\{\varphi_j(\cdot; \mathbf{d})\}_{j=0}^N$ that reduces to piecewise linear hat functions at
   $\mathbf{d} = \mathbf{0}$ and depends continuously (locally Lipschitz) on $\mathbf{d}$.
2. **Box-Counting Dimension of FIF Graphs (Section 2.2)**:
   For $N \ge 2$ and $\mathbf{d} \in (-1, 1)^N$, both lower and upper box-counting dimensions
   (`Metric.lowerBoxDim`, `Metric.upperBoxDim`) of $\mathrm{Graph}(f^*)$ equal $1$ when
   $\sum_{i=1}^N |d_i| \le 1$, and equal $1 + \log\bigl(\sum_{i=1}^N |d_i|\bigr) / \log N$ when
   $\sum_{i=1}^N |d_i| > 1$ and the interpolation data are non-collinear.
3. **Alpha-Fractal Operator, Truncated Basis Evaluation & FI-KAN Architectures (Sections 2.3, 3 & 4.2)**:
   Navascués's $\alpha$-fractal operator $f^\alpha$ solves
   $f^\alpha(L_i(x)) = f(L_i(x)) + \alpha_i (f^\alpha(x) - b(x))$ for a target $f$ and
   endpoint-compatible base $b$, decomposing $f^\alpha = f + h$ with residual perturbation $h$
   vanishing at grid nodes (whereas printed Equation (9) writes $b(L_i(x))$ in place of $f(L_i(x))$,
   forcing $h = 0$). Algorithm 1 evaluates $\varphi_j^{(K)}(x; \mathbf{d})$ via $K$ steps of the RB
   iteration starting from the hat basis, achieving geometric truncation error at most
   $d_{\max}^K / (1 - d_{\max})$ (and tightly $d_{\max}^{K+1} / (1 - d_{\max})$), which motivates
   Pure FI-KAN edges/layers, Hybrid FI-KAN edges/layers, and the box-counting dimension regularizer
   $R_{\mathrm{edge}}(\mathbf{d}) = (\dim_{\mathrm{B}}(\mathbf{d}) - 1)^2$.
4. **Total Variation Dichotomy, Smooth Approximation Obstruction & Regularizer Analysis (Sections 4.3 & 4.6)**:
   FIF basis functions have bounded total variation when $\sum_{i=1}^N |d_i| < 1$ (with exact
   variation $2$ for interior nodes and $1$ for boundary nodes at $\mathbf{d} = \mathbf{0}$), and
   infinite total variation when $\sum_{i=1}^N |d_i| > 1$ (and already at $\sum_{i=1}^N |d_i| = 1$
   for the Takagi basis function). Consequently, no finite-variation FIF with
   $\sum_{i=1}^N |d_i| > 1$ can approximate a non-affine continuous or $C^2$ function within half
   its chord deviation. Analytical properties of $R_{\mathrm{edge}}(\mathbf{d})$ — non-negativity,
   zero locus, smoothness on $\{\sum |d_i| < 1\}$, differentiability away from coordinate
   hyperplanes on $\{\sum |d_i| > 1\}$, global Lipschitz continuity, partial derivative formula,
   convexity of the global minimizer polytope, and convexity on the sublevel ball
   $\{\sum |d_i| \le e\}$ — are proved in full.
5. **Hölder Approximation Rates and Hybrid FI-KAN Guarantees (Sections 4.4 & 4.5)**:
   Clamped uniform B-splines of any order $k = p + 1 \ge 1$ achieve $O(h^\alpha)$ approximation on
   $C^{0,\alpha}([a, b])$ ($0 < \alpha \le 1$) and cannot beat $\Omega(h^\alpha)$ on the midpoint
   cusp $|x - (a+b)/2|^\alpha$, whereas Pure FI-KAN represents self-affine FIFs on $N$ intervals
   with zero error, and Hybrid FI-KAN subsumes KAN, satisfies a smooth–rough decomposition error
   bound, and strictly improves upon spline-only KAN edges on targets with non-trivial fractal
   components.

Section 5 and Appendices A–C of `arXiv:2603.28288v1` report empirical neural-network and finite-element
benchmarks (1D/2D synthetic functions, Hölder sweeps, scaling laws, noise robustness, continual
learning, regularization sweeps, depth ablations, and PDE regression experiments); all mathematical
definitions, algorithms, lemmas, propositions, theorems, and corollaries from Sections 2–4 are
formalized.

---

## Section-to-Module Mapping

| Paper Section | Lean Module | Mathematical Contents |
|:--- |:--- |:--- |
| Section 2.1 (Equations (1)–(3)) | `Papers/arxiv_2603_28288/TruncationAndArchitecture.lean`, `Papers/arxiv_2603_28288/ApproximationRates.lean` | SiLU activation, clamped uniform B-spline KAN edge and layer activations (`kanEdge`, `kanEdgeCMap`, `kanLayer`) |
| Section 2.2 (Definition 2.1, Theorem 2.2, Remark 2.4) | `Papers/arxiv_2603_28288/FIF.lean` | Uniform grid, affine subinterval maps $L_i$, shear/shift coefficients $c_i, f_i$, IFS maps $w_i$, Read–Bajraktarević contraction `rbOp`, Theorem 2.2 existence/uniqueness of FIF ($N \ge 1$) and IFS graph attractor ($N \ge 2$, with $N = 1$ singleton witness) |
| Section 2.2 (Theorem 2.3) | `Papers/arxiv_2603_28288/FractalDimension.lean` | Theorem 2.3 lower and upper box-counting dimension formula on `Metric.lowerBoxDim` / `Metric.upperBoxDim`, Kronecker basis non-collinearity for all $j$, collinear sharpness witness |
| Section 2.3 (Equations (9)–(11)) | `Papers/arxiv_2603_28288/TruncationAndArchitecture.lean` | Collapse proof for printed Equations (9)–(10) (`alphaPerturb_eq_zero`, `eq_base_of_printed_navascues_eq`) and Navascués's genuine $\alpha$-fractal operator (`navascuesAlphaFractal`, `navascuesAlphaPerturb`), grid interpolation, recovery at $\alpha = 0$, non-triviality characterization, and local Lipschitz / continuous dependence on $\alpha$ |
| Sections 3.1–3.4 (Algorithm 1, Proposition 3.1, Definitions 3.2–3.4) | `Papers/arxiv_2603_28288/TruncationAndArchitecture.lean` | Algorithm 1 (`algFractalBasis`) and equivalence to `rbOp^[K]` on hat bases, `tanh` contraction reparameterization, Pure and Hybrid FI-KAN edges and layers (`pureFIKANEdge`, `hybridFIKANEdge`, `pureFIKANLayer`, `hybridFIKANLayer`), fractal energy ratio $\rho$, fractal dimension regularizer `edgeFractalReg` and `totalFractalReg` |
| Sections 4.1–4.2 (Theorem 4.1, Lemma 4.3, Theorem 4.4, Corollary 4.5) | `Papers/arxiv_2603_28288/FIF.lean`, `Papers/arxiv_2603_28288/TruncationAndArchitecture.lean` | Theorem 4.1 FIF Kronecker basis system, linear representation, partition of unity, degeneration to hat functions at $\mathbf{d} = \mathbf{0}$; Lemma 4.3 sharp $(1 - \delta)^{-2}$ Lipschitz/continuity bounds and refutation of $\delta$-independent $(1 - \delta)^{-1}$ scaling; Theorem 4.4 uniform truncation error bounds; Corollary 4.5 logarithmic depth sufficiency |
| Section 4.3 (Theorem 4.7, Corollary 4.8) | `Papers/arxiv_2603_28288/VariationAndRegularizer.lean` | Theorem 4.7 variation dichotomy (`BoundedVariationOn` for $\sum |d_i| < 1$, exact variation $2$ / $1$ at $\mathbf{d} = \mathbf{0}$, Takagi counterexample at $\sum |d_i| = 1$, infinite variation for all $j \in \{0, \dots, N\}$ when $\sum |d_i| > 1$); Corollary 4.8 affine collapse under finite variation and uniform approximation obstruction for non-affine continuous and $C^2$ functions |
| Sections 4.4–4.5 (Theorem 4.11, Theorem 4.12, Theorem 4.14) | `Papers/arxiv_2603_28288/ApproximationRates.lean` | Theorem 4.11 Hölder B-spline approximation rate $O((n+1)^{-\alpha})$, piecewise-constant bound $[f]_\alpha ((b-a)/N)^\alpha$, and cusp lower bound $\Omega(h^\alpha)$ for all orders $k \ge 1$; Theorem 4.12 exact Pure FI-KAN representation of self-affine FIFs; Theorem 4.14 Hybrid FI-KAN subsumption, smooth–rough decomposition bound, and strict improvement witness |
| Section 4.6 (Proposition 4.15) | `Papers/arxiv_2603_28288/VariationAndRegularizer.lean` | Proposition 4.15 regularizer zero characterization, $C^\infty$ smoothness on $\{\sum |d_i| < 1\}$, differentiability away from coordinate axes on $\{\sum |d_i| > 1\}$, global Lipschitz bound, zero-coordinate non-differentiability counterexample, partial derivative formula, minimizer polytope convexity, sublevel ball $\{\sum |d_i| \le e\}$ convexity, and annulus non-convexity counterexample |
| Umbrella | `Papers/arxiv_2603_28288.lean` | Re-exports `FIF`, `TruncationAndArchitecture`, `FractalDimension`, `VariationAndRegularizer`, and `ApproximationRates` |

---
