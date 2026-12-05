# `arxiv-2606.09609` — Polynomial Differential Variational Inequalities

Lean 4 formalization of Zhang Huang, Wei Li, and Jie Wang, *Complete Trajectory Tracking for Polynomial Differential Variational Inequalities: A Moment-SOS Based Structure-Aware Approach* (`arXiv:2606.09609`, compiled source `PDVI.tex`).

## Scope and Truthful Summary

This formalization establishes all sound definitions, theorems, remarks, and model characterizations in `PDVI.tex` (Definitions 1–8, Remarks 1–3, Assumption 1, Theorem 1, Theorem 4, the interior-solution zero property of Theorem 5, the gap function properties of Section 5.1, the sound parts of Example 1, and the Section 6 cyber-physical system) and commits formal counterexamples refuting the false compiled theorems and claims (Theorems 2, 3, 5, 6, 7, 8, and 9, as well as the specific prose discrepancies in Definition 2, Example 1, Definition 7, and Section 5.3 (B2)) under **all** standing and local hypotheses of the paper, accompanied by joint non-vacuity witnesses showing those standing hypotheses are simultaneously inhabited on canonical carriers.

All declarations reside in `namespace Papers.arxiv_2606_09609` and are proved solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s.

Because Theorems 2, 3, 5 (topological/measure statements), 6, 7, 8, and 9 admit counterexamples as stated, those statements (and conditional wrappers assuming them) are omitted in favor of the counterexamples documented below. Section 6 numerical simulations (YALMIP/MOSEK plots and tables in Figures 1–6 and Table 1) are empirical experiments; the underlying polynomial cyber-physical PDVI model, its regularity properties, and its exact symmetric interior equilibria at $x_0 = (2, 1)^\top$ are formalized in `Examples.lean`.

## Formalization Notes

Source: Zhang Huang, Wei Li, and Jie Wang, *Complete Trajectory Tracking for Polynomial Differential Variational Inequalities: A Moment-SOS Based Structure-Aware Approach* (`PDVI.tex`, `arXiv:2606.09609`).

Every PDVI system item below documents a compiled mathematical statement in `PDVI.tex` that does not hold as stated even when all standing assumptions of the paper (Assumption 1, nonempty interior of $K$, complex nonsingularity in Definition 4, and the Archimedean condition) hold simultaneously; specifically, Definition 2 (§2) is a standalone set-level discrepancy on $\mathbb{R}^1$ prior to PDVI system assumptions, and Theorem 3 (§3) is refuted both in minimal $p = 1$ form (under Assumption 1, nonempty interior, and complex nonsingularity) and in a $p = 2$ companion appending Remark 1's Archimedean ball constraint so all four standing assumptions hold simultaneously. Joint non-vacuity of these standing hypotheses is verified by `Papers.arxiv_2606_09609.intervalPDVI_satisfiesAssCore`, `Papers.arxiv_2606_09609.intervalPDVI_interior_nonempty`, `Papers.arxiv_2606_09609.intervalPDVI_isNonsingular`, `Papers.arxiv_2606_09609.intervalPDVI_satisfiesArchimedean`, and the corresponding `annulusPDVI_*` theorems in `Papers/arxiv_2606_09609/StaticCounterexamples.lean`. All formal disproofs below are proved solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Definition 2 (`PDVI.tex:139-146`) — Semi-algebraic sets omit strict inequalities

- **Compiled statement**: Definition 2 defines a subset $S \subseteq \mathbb{R}^n$ to be semi-algebraic if it is a finite union of sets of the form $\{x \in \mathbb{R}^n : p_i(x) = 0,\, q_j(x) \ge 0\}$, using only non-strict inequalities ($\ge 0$) rather than strict inequalities ($> 0$).
- **Note**: Every finite union of such sets is topologically closed, contradicting the immediately following statement (`PDVI.tex:148`) that semi-algebraic sets are closed under complements. In particular, the open interval $(0, 1) \subset \mathbb{R}$ is semi-algebraic in the standard sense (`TauCeti.IsSemialgebraic`), yet cannot be written as a finite union of basic closed semi-algebraic sets.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2606_09609.Ioo_isSemialgebraic_not_finite_iUnion_basicClosedSet` (`Papers/arxiv_2606_09609/StaticCounterexamples.lean`).

---

### 2. Theorem 2 (`PDVI.tex:257-294`) — Generic finiteness of $\mathcal{S}(x)$

- **Compiled statement**: Under Assumption 1, there exists a Lebesgue null set $\mathcal{N} \subset \mathcal{D}$ such that $\mathcal{S}(x)$ is finite for all $x \in \mathcal{D} \setminus \mathcal{N}$ (and $\#\mathcal{S}(x)$ is locally constant on $\mathcal{D} \setminus \mathcal{N}$).
- **Note**: The proof (`PDVI.tex:289`) asserts $\dim(\mathrm{Graph}(\mathcal{S})) = \dim(\mathcal{D})$ merely because $\mathcal{D}$ is the projection of $\mathrm{Graph}(\mathcal{S})$, which does not hold in general when fibers have positive dimension. Even under Assumption 1, nonempty interior of $K$, complex nonsingularity, and the Archimedean condition:
  1. For $K = [-1, 1] \subset \mathbb{R}$ and $F(x, u) = 0$, $\mathcal{D} = \mathbb{R}$ and $\mathcal{S}(x) = [-1, 1]$ is infinite for every $x \in \mathbb{R}$.
  2. For $K = [-1, 1]^2 \subset \mathbb{R}^2$ and nonconstant $F(x, u) = (u_1 - x_1, 0)$, $\mathcal{D} = \mathbb{R}$ and $\mathcal{S}(x) \supseteq \{\mathrm{clamp}(x_1, -1, 1)\} \times [-1, 1]$ is infinite for every $x \in \mathbb{R}$.
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2606_09609.thm2_counterexample_zero` (`Papers/arxiv_2606_09609/StaticCounterexamples.lean`)
  - `Papers.arxiv_2606_09609.thm2_counterexample_nonconstant_F` (`Papers/arxiv_2606_09609/StaticCounterexamples.lean`)

---

### 3. Theorem 3 (`PDVI.tex:298-303`) — Connected-component bound independent of $\deg(g)$

- **Compiled statement**: For $K$ defined by $p$ polynomial inequalities and $F$ polynomial of degree at most $d$, the number of connected components of $\mathcal{S}(x)$ is bounded above by a constant $C(n, m, p, d)$ depending only on $n, m, p, d$ (omitting the degrees of the constraint polynomials $g_1, \dots, g_p$).
- **Note**: Fixing $n = m = 1$ and $F = 0$ ($\deg F \le 1$), for any $B \in \mathbb{N}$ the polynomial $g_0(u) = -\prod_{j=0}^{2B+1}(u - j)$ defines the compact set $K = \bigcup_{k=0}^B [2k, 2k+1]$ with $\mathcal{S}(0) = K$ having $B + 1 > B$ connected components. At $p = 1$ with $g = (g_0)$, this already satisfies Assumption 1, nonempty interior, and complex nonsingularity. At $p = 2$, appending Remark 1's redundant ball constraint $g_1(u) = (2B + 2)^2 - u^2$ leaves $K$ and complex nonsingularity unchanged (since the roots $\pm(2B+2)$ of $g_1$ are disjoint from $\{0, \dots, 2B+1\}$) while explicitly witnessing the Archimedean condition $(2B + 2)^2 - u^2 = g_1(u)$, so all four standing assumptions hold simultaneously. A valid Milnor–Thom / Warren bound requires dependence on $\max_i \deg(g_i)$ as well.
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2606_09609.thm3_counterexample_unbounded_deg_g` ($p = 1$, `Papers/arxiv_2606_09609/StratificationCounterexamples.lean`)
  - `Papers.arxiv_2606_09609.thm3_counterexample_unbounded_deg_g_archimedean` ($p = 2$ with Archimedean condition, `Papers/arxiv_2606_09609/StratificationCounterexamples.lean`)

---

### 4. Theorem 5 (`PDVI.tex:367-424`) — Topological and measure properties of $\mathcal{D}_{\mathrm{cont}}, \mathcal{D}_{\mathrm{int}}, \mathcal{D}_{\partial}$

- **Compiled statement**: For nonempty, compact basic semi-algebraic $K \subset \mathbb{R}^m$ with nonempty interior and polynomial $F$, (i) $\mathcal{D}_{\mathrm{cont}}$ is closed in $\mathcal{D}$ and has Lebesgue measure zero in $\mathbb{R}^n$; (ii) $\mathcal{D}_{\mathrm{int}}$ is relatively open in $\mathcal{D} \setminus \mathcal{D}_{\mathrm{cont}}$ and $\mathcal{D}_{\partial}$ is relatively closed in $\mathcal{D} \setminus \mathcal{D}_{\mathrm{cont}}$; (iii) every $u \in \mathcal{S}(x) \cap \operatorname{int}(K)$ satisfies $F(x, u) = 0$.
- **Note**: While claim (iii) is true and formalized (`Papers.arxiv_2606_09609.PDVISystem.evalF_eq_zero_of_mem_solSet_inter_interior`), both (i) and (ii) are false even under Assumption 1, complex nonsingularity, and the Archimedean condition:
  - **$\mathcal{D}_{\mathrm{cont}}$ need not be closed in $\mathcal{D}$**: On the unit disk $K = \{u \in \mathbb{R}^2 : u_1^2 + u_2^2 \le 1\}$ with $F(x, u) = (-x_1, u_1 - x_2)$, every $(0, t)$ with $t \in (-1, 1)$ lies in $\mathcal{D}_{\mathrm{cont}}$ (fiber contains the vertical chord $\{t\} \times [-\sqrt{1-t^2}, \sqrt{1-t^2}]$), while the limit $(0, 1) \in \mathcal{D}$ has finite solution set $\{(1, 0), (0, 1)\} \notin \mathcal{D}_{\mathrm{cont}}$.
  - **$\mathcal{D}_{\mathrm{cont}}$ need not have Lebesgue measure zero**: On both $K = [-1, 1]$, $F = 0$ and $K = [-1, 1]^2$, $F(x, u) = (u_1 - x_1, 0)$, we have $\mathcal{D}_{\mathrm{cont}} = \mathbb{R}$, which has infinite Lebesgue measure.
  - **$\mathcal{D}_{\mathrm{int}}$ need not be relatively open and $\mathcal{D}_{\partial}$ need not be relatively closed in $\mathcal{D} \setminus \mathcal{D}_{\mathrm{cont}}$**: On $K = [-1, 1]$ with $F(x, u) = u^2 - x$, we have $\mathcal{D} = \mathbb{R}$ and $\mathcal{D}_{\mathrm{cont}} = \emptyset$. At $x = 0$, $u = 0 \in \mathcal{S}(0) \cap (-1, 1)$ gives $0 \in \mathcal{D}_{\mathrm{int}}$, whereas for every $x < 0$, $u^2 - x > 0$ forces $\mathcal{S}(x) = \{-1\} \subseteq \partial K$, so $(-\infty, 0) \subseteq \mathcal{D}_{\partial}$ accumulates at $0 \in \mathcal{D}_{\mathrm{int}}$.
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2606_09609.thm5_contRegion_not_closed` (`Papers/arxiv_2606_09609/StratificationCounterexamples.lean`)
  - `Papers.arxiv_2606_09609.thm5_volume_contRegion_pos` (`Papers/arxiv_2606_09609/StratificationCounterexamples.lean`)
  - `Papers.arxiv_2606_09609.thm5_volume_contRegion_pos_nonconstant_F` (`Papers/arxiv_2606_09609/StratificationCounterexamples.lean`)
  - `Papers.arxiv_2606_09609.thm5_intRegion_not_open_and_bdryRegion_not_closed` (`Papers/arxiv_2606_09609/StratificationCounterexamples.lean`)

---

### 5. Example 1 (`PDVI.tex:503, 505`) — Misstated boundary assignment between $\mathcal{D}_{\partial}$ and $\mathcal{D}_{\mathrm{int}}$

- **Compiled statement**: For the annular example $K = \{u \in \mathbb{R}^2 : 1 \le \|u\|^2 \le 4\}$ and $G(u) = (u_1^3, u_1 u_2^2)^\top$, the text asserts $\mathcal{D}_{\partial} = \mathbb{R}^2 \setminus G(K)$ (`PDVI.tex:503`) and $\mathcal{D}_{\mathrm{int}} = \operatorname{int}(G(K)) \setminus \{(0, 0)\}$ (`PDVI.tex:505`).
- **Note**:
  1. At $x = (1/8, 3/8)$, $u = (1/2, \sqrt{3}/2) \in \partial_{\mathrm{in}} K$ satisfies $G(u) = x$, so $x \in G(K)$, yet every $u \in \mathcal{S}(x)$ lies on $\partial K$ (no interior preimage exists), giving $x \in G(K) \cap \mathcal{D}_{\partial}$ and giving a counterexample to $\mathcal{D}_{\partial} = \mathbb{R}^2 \setminus G(K)$.
  2. At $x = (2, 0)$, the interior point $u = (2^{1/3}, 0) \in \operatorname{int}(K)$ satisfies $G(u) = x$, so $x \in \mathcal{D}_{\mathrm{int}}$, yet every point $(2, -\varepsilon)$ ($\varepsilon > 0$) has $x_1 x_2 < 0$ and lies outside $G(K)$, so $x \notin \operatorname{int}(G(K))$, giving a counterexample to $\mathcal{D}_{\mathrm{int}} = \operatorname{int}(G(K)) \setminus \{(0, 0)\}$.
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2606_09609.example1_bdry_claim_false` and `Papers.arxiv_2606_09609.example1_bdryRegion_ne_compl_imageG` (`Papers/arxiv_2606_09609/Examples.lean`)
  - `Papers.arxiv_2606_09609.example1_int_claim_false` and `Papers.arxiv_2606_09609.example1_intRegion_ne_interior_imageG_sdiff_zero` (`Papers/arxiv_2606_09609/Examples.lean`)

---

### 6. Definition 7 (`PDVI.tex:531`) — Control discontinuities need not occur on $\mathcal{B}$

- **Compiled statement**: Definition 7 asserts that for any regular solution $(x(\cdot), u(\cdot))$, any discontinuity of $u(\cdot)$ must occur at a time $t$ with $x(t) \in \mathcal{B} := \partial \mathcal{D}_{\mathrm{int}} \cup \partial \mathcal{D}_{\partial} \cup \mathcal{D}_{\mathrm{cont}}$.
- **Note**: When $\mathcal{S}(x)$ has multiple isolated equilibria everywhere, a regular control can switch between distinct branches at any time even when $\mathcal{B} = \emptyset$. For $K = [-1, 1]$, $F(x, u) = -u$, $f(x, u) = 0$, we have $\mathcal{S}(x) = \{-1, 0, 1\}$ for all $x$, $\mathcal{D}_{\mathrm{int}} = \mathbb{R}$, $\mathcal{D}_{\partial} = \mathcal{D}_{\mathrm{cont}} = \emptyset$, hence $\mathcal{B} = \emptyset$, while $x(t) \equiv 0$, $u(t) = -1$ for $t < 1$ and $u(t) = 1$ for $t \ge 1$ is a regular solution on $[0, 2]$ discontinuous at $t = 1$ with $x(1) \notin \mathcal{B}$.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2606_09609.def7_discont_not_subset_bifurcation` (`Papers/arxiv_2606_09609/DynamicCounterexamples.lean`).

---

### 7. Theorem 6 (`PDVI.tex:562-607`) — Existence of maximal Carathéodory solutions and blow-up alternative

- **Compiled statement**: Under Assumption 1, for every $x_0 \in \mathcal{D}$ there exists a Carathéodory solution on a maximal interval $[0, T_{\max})$ ($T_{\max} \in (0, \infty]$), and if $T_{\max} < \infty$ then $\mathrm{dist}(x(t), \partial \mathcal{D}) \to 0$ or $\|x(t)\| \to \infty$ as $t \nearrow T_{\max}$.
- **Note**: The proof (`PDVI.tex:586`) applies Carathéodory's existence theorem to the discontinuous autonomous ODE $\dot{x} = f(x, \sigma(x))$, which fails because Carathéodory's theorem requires continuity in the state variable $x$. On the annular system $K = \{u \in \mathbb{R}^2 : 1 \le \|u\|^2 \le 4\}$, $F(x, u) = -x$, $f(x, u) = -u$ (satisfying Assumption 1, nonempty interior, complex nonsingularity, and the Archimedean condition, with $\mathcal{D} = \mathbb{R}^2$ and $\partial \mathcal{D} = \emptyset$):
  1. For any Carathéodory solution on $[0, b]$, $\frac{d}{dt}\|x(t)\|^2 \le -4\|x(t)\|$ a.e., forcing $2b \le \|x_0\|$.
  2. At $x_0 = (0, 0) \in \mathcal{D}$, **no** Carathéodory solution exists on any positive interval $[0, b]$ or $[0, T)$.
  3. At any $x_0 \ne 0$, every Carathéodory solution satisfies $T \le \|x_0\|/2 < \infty$ while remaining inside the compact disk $\{y : \|y\|^2 \le \|x_0\|^2\} \subset \mathcal{D} = \mathbb{R}^2$ ($\partial \mathcal{D} = \emptyset$), giving a counterexample to the blow-up alternative.
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2606_09609.thm6_counterexample_zero` (`Papers/arxiv_2606_09609/DynamicCounterexamples.lean`)
  - `Papers.arxiv_2606_09609.thm6_counterexample_nonzero_finite_blowup` (`Papers/arxiv_2606_09609/DynamicCounterexamples.lean`)

---

### 8. Theorems 7 and 8 (`PDVI.tex:609-633`) — Regular existence and finite global switching degree

- **Compiled statement**:
  - Theorem 7 asserts that under Assumption 1, for every $x_0 \in \mathcal{D}$ and $u_0 \in \mathcal{S}(x_0)$ there exists a maximal regular solution on $[0, T_{\max})$, and if the trajectory remains in a compact subset of $\mathcal{D}$ then $T_{\max} = \infty$ and the total number of switches on $[0, \infty)$ is finite.
  - Theorem 8 asserts that if a compact positively invariant set $\mathcal{C} \subset \mathcal{D}$ exists, then for every $x_0 \in \mathcal{C}$ the maximal regular solution is defined on $[0, \infty)$ with finite switching degree over $[0, \infty)$.
- **Note**: Both theorems fail in two independent ways:
  1. **Nonexistence / finite-time termination in a compact invariant disk (nonconvex $K$)**: On the annular drift system above, $\mathcal{C} = \{x \in \mathbb{R}^2 : \|x\|^2 \le 1\} \subset \mathcal{D} = \mathbb{R}^2$ is compact and positively invariant for all Carathéodory solutions, yet $(0, 0) \in \mathcal{C}$ admits no regular solution on any $[0, T)$ and $(1, 0) \in \mathcal{C}$ admits no regular solution beyond $T = 1/2$.
  2. **Infinitely many switches on $[0, \infty)$ (convex $K = [-1, 1]$)**: The proof (`PDVI.tex:620, 632`) inaccurately claims that solutions of polynomial ODEs have semi-algebraic trajectories on $[0, \infty)$. For $K = [-1, 1]$, $F(x, u) = -x_1$, and rotational dynamics $f(x, u) = (x_2, -x_1)$ (satisfying Assumption 1, convexity, nonempty interior, complex nonsingularity, and the Archimedean condition, with $\mathcal{C} = \{x : \|x\|^2 \le 1\}$ compact and positively invariant), every global solution from $x_0 = (1, 0)$ satisfies $x(t) = (\cos t, -\sin t)$, forcing $u(t) = 1$ when $\cos t > 0$ and $u(t) = -1$ when $\cos t < 0$, which has infinitely many discontinuities at $t_k = (2k + 1/2)\pi$ ($k \in \mathbb{N}$).
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2606_09609.thm7_thm8_counterexample_annulus` (`Papers/arxiv_2606_09609/DynamicCounterexamples.lean`)
  - `Papers.arxiv_2606_09609.thm7_thm8_counterexample_convex_rotation` (`Papers/arxiv_2606_09609/DynamicCounterexamples.lean`)

---

### 9. Section 5.3 (B2) (`PDVI.tex:814`) — LICQ does not make $\mathrm{Graph}(\mathcal{S})$ a union of $C^1$ manifolds

- **Compiled statement**: Item (B2) states that if LICQ holds at every $u \in \mathcal{S}(x)$ for $x \in \mathcal{N} \cap \mathcal{D}$, then *"Consequently, $\mathrm{Graph}(\mathcal{S}) \cap ((\mathcal{N} \cap \mathcal{D}) \times \mathbb{R}^m)$ is a finite union of disjoint $C^1$ manifolds."*
- **Note**: Active-set transitions produce piecewise-smooth corners even when LICQ, complex nonsingularity, and the Archimedean condition hold everywhere. For $K = [0, 2]$ and $F(x, u) = u - x$, $\mathcal{S}(x) = \{\max(0, \min(2, x))\}$ is a singleton everywhere, yet $\mathrm{Graph}(\mathcal{S})$ has a corner at $(0, 0)$ and admits no local regular $C^1$ curve parameterization $\gamma$ with $\gamma(0) = (0, 0)$ and $\gamma'(0) \ne 0$.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2606_09609.corner_graphS_not_c1_curve_through_origin` (`Papers/arxiv_2606_09609/StratificationCounterexamples.lean`).

---

### 10. Theorem 9 (`PDVI.tex:823-834`) — Local fourth-order convergence of `SOS-PDVIRK4`

- **Compiled statement**: Under (B1)–(B4), there exist $h_0 > 0$ and $C > 0$ such that for any step size $h \in (0, h_0)$, the numerical trajectory $\{x_k\}$ produced by Algorithm 3 satisfies $\max_{0 \le k \le N} \|x_k - x^*(t_k)\| \le C h^4$.
- **Note**: Classical fourth-order RK4 convergence requires the closed-loop right-hand side $x \mapsto f(x, u(x))$ to be $C^4$ (not merely $C^1$), and moreover a $C^1$ (or even $C^\infty$) graph manifold $\mathcal{M} \subset \mathrm{Graph}(\mathcal{S})$ need not be a $C^1$ graph over $x$ when the projection $\pi_x|_{\mathcal{M}}$ has a vertical tangent. Two counterexamples are formalized:
  1. **Single $C^\infty$ graph manifold satisfying (B1)–(B4) literally**: For $K = [-2, 2]$, $F(x, u) = u^3 - x$, $f(x, u) = 1 + u$, $x_0 = 0$, $T = 1/2$, Assumption 1, complex nonsingularity, the Archimedean condition, and (B1)–(B4) all hold with $\mathcal{D} = \mathbb{R}$, unique singleton equilibrium $\mathcal{S}(x) = \{\mathrm{clamp}(x^{1/3}, -2, 2)\}$, and $\mathrm{Graph}(\mathcal{S})$ over $(-2, 2)$ equal to the single $C^\infty$ embedded manifold $u \mapsto (u^3, u)$. The unique exact Carathéodory solution $x^*$ satisfies $x^*(h) - x_1 \ge \frac{1}{50} h^{4/3}$ for every $0 < h \le 10^{-6}$ and every RK4 branch trace, giving a counterexample to any $O(h^4)$ error bound.
  2. **Lipschitz active-set corner**: For $K = [0, 2]$, $F(x, u) = u - x$, $f(x, u) = 1 + u$, $x_0 = -1/3$, $T = 1$, choosing $h = \frac{2}{3(2N+1)}$ places the active-set corner $t = 1/3$ at the midpoint of step $N$, incurring global error at least $h^2 / 24$ at step $N + 1$ and giving a counterexample to $O(h^4)$ convergence.
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2606_09609.thm9_counterexample_cubic` (`Papers/arxiv_2606_09609/ConvergenceCounterexample.lean`)
  - `Papers.arxiv_2606_09609.thm9_corner_counterexample` (`Papers/arxiv_2606_09609/ConvergenceCounterexample.lean`)

## Source & Attribution

- **Title**: *Complete Trajectory Tracking for Polynomial Differential Variational Inequalities: A Moment-SOS Based Structure-Aware Approach*
- **Author(s)**: Zhang Huang, Wei Li, Jie Wang
- **Copyright**: Copyright © 2026 Zhang Huang, Wei Li, Jie Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.09609v1 (`arXiv:2606.09609v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Every PDVI system refutation below holds under all four standing assumptions of `PDVI.tex` (Assumption 1, nonempty interior of $K$, complex nonsingularity in Definition 4, and the Archimedean condition)—with `Papers.arxiv_2606_09609.thm3_counterexample_unbounded_deg_g` additionally showing Theorem 3 fails already at $p = 1$ without assuming the Archimedean condition, `Papers.arxiv_2606_09609.thm3_counterexample_unbounded_deg_g_archimedean` appending the Archimedean ball constraint at $p = 2$, and `Papers.arxiv_2606_09609.Ioo_isSemialgebraic_not_finite_iUnion_basicClosedSet` giving a standalone set-level refutation of Definition 2 on $\mathbb{R}^1$ prior to PDVI system assumptions. All refutations are proved under standard Lean axioms. Joint non-vacuity of the standing PDVI hypotheses is verified by `Papers.arxiv_2606_09609.intervalPDVI_satisfiesAssCore`, `Papers.arxiv_2606_09609.intervalPDVI_interior_nonempty`, `Papers.arxiv_2606_09609.intervalPDVI_isNonsingular`, `Papers.arxiv_2606_09609.intervalPDVI_satisfiesArchimedean`, and the corresponding `annulusPDVI_*` theorems. Full mathematical details appear in `## Formalization Notes`.

- **Theorem 2 (`PDVI.tex:257-294`, `arXiv:2606.09609`)**: Generic finiteness of $\mathcal{S}(x)$ fails even under Assumption 1, nonempty interior, complex nonsingularity, and the Archimedean condition — refuted by `Papers.arxiv_2606_09609.thm2_counterexample_zero` ($F = 0$ on $K = [-1, 1]$) and `Papers.arxiv_2606_09609.thm2_counterexample_nonconstant_F` ($F(x, u) = (u_1 - x_1, 0)$ on $K = [-1, 1]^2$). See `## Formalization Notes` §2.
- **Theorem 3 (`PDVI.tex:298-303`, `arXiv:2606.09609`)**: The number of connected components of $\mathcal{S}(x)$ is not bounded solely by $(n, m, p, d)$ when the constraint degrees $\deg(g_i)$ are unconstrained — refuted at $p = 1$ (under Assumption 1, nonempty interior, and complex nonsingularity) by `Papers.arxiv_2606_09609.thm3_counterexample_unbounded_deg_g` and at $p = 2$ (retaining all four standing assumptions including the Archimedean condition) by `Papers.arxiv_2606_09609.thm3_counterexample_unbounded_deg_g_archimedean`. See `## Formalization Notes` §3.
- **Theorem 5 (`PDVI.tex:367-424`, `arXiv:2606.09609`)**: While the interior zero property $F(x, u) = 0$ holds and is proved (`Papers.arxiv_2606_09609.PDVISystem.evalF_eq_zero_of_mem_solSet_inter_interior`), the claims that $\mathcal{D}_{\mathrm{cont}}$ is closed in $\mathcal{D}$ and Lebesgue null, that $\mathcal{D}_{\mathrm{int}}$ is relatively open in $\mathcal{D} \setminus \mathcal{D}_{\mathrm{cont}}$, and that $\mathcal{D}_{\partial}$ is relatively closed in $\mathcal{D} \setminus \mathcal{D}_{\mathrm{cont}}$ are refuted by `Papers.arxiv_2606_09609.thm5_contRegion_not_closed`, `Papers.arxiv_2606_09609.thm5_volume_contRegion_pos`, `Papers.arxiv_2606_09609.thm5_volume_contRegion_pos_nonconstant_F`, and `Papers.arxiv_2606_09609.thm5_intRegion_not_open_and_bdryRegion_not_closed`. See `## Formalization Notes` §4.
- **Theorem 6 (`PDVI.tex:562-607`, `arXiv:2606.09609`)**: Maximal Carathéodory existence and the blow-up alternative fail on the annular system $K = \{u \in \mathbb{R}^2 : 1 \le \|u\|^2 \le 4\}$, $F(x, u) = -x$, $f(x, u) = -u$ — refuted by `Papers.arxiv_2606_09609.thm6_counterexample_zero` (no solution at $x_0 = 0$) and `Papers.arxiv_2606_09609.thm6_counterexample_nonzero_finite_blowup` (finite-time termination inside a compact subset of $\mathcal{D} = \mathbb{R}^2$ for every $x_0 \ne 0$). See `## Formalization Notes` §7.
- **Theorem 7 (`PDVI.tex:609-623`, `arXiv:2606.09609`) and Theorem 8 (`PDVI.tex:625-633`, `arXiv:2606.09609`)**: Regular existence and global finite-switching existence fail both on the annular drift system (in a compact positively invariant disk $\mathcal{C} \subset \mathcal{D}$) and on a convex $K = [-1, 1]$ planar rotation forcing infinitely many control discontinuities on $[0, \infty)$ — refuted by `Papers.arxiv_2606_09609.thm7_thm8_counterexample_annulus` and `Papers.arxiv_2606_09609.thm7_thm8_counterexample_convex_rotation`. See `## Formalization Notes` §8.
- **Theorem 9 (`PDVI.tex:823-834`, `arXiv:2606.09609`)**: Local $O(h^4)$ RK4 convergence fails under (B1)–(B4) — refuted by `Papers.arxiv_2606_09609.thm9_counterexample_cubic` (on $K = [-2, 2]$, $F(x, u) = u^3 - x$, $f(x, u) = 1 + u$, where $\mathrm{Graph}(\mathcal{S})$ is a single $C^\infty$ manifold and step-1 error is $\ge \frac{1}{50} h^{4/3}$) and `Papers.arxiv_2606_09609.thm9_corner_counterexample` (on the Lipschitz active-set corner $F(x, u) = u - x$, where error is $\ge h^2 / 24$). See `## Formalization Notes` §10.
- **Definition 2 (`PDVI.tex:139-146`, `arXiv:2606.09609`)**: The compiled definition omits strict inequalities ($> 0$), refuted by `Papers.arxiv_2606_09609.Ioo_isSemialgebraic_not_finite_iUnion_basicClosedSet`. See `## Formalization Notes` §1.
- **Example 1 (`PDVI.tex:503, 505`, `arXiv:2606.09609`)**: Boundary assignment claims $\mathcal{D}_{\partial} = \mathbb{R}^2 \setminus G(K)$ and $\mathcal{D}_{\mathrm{int}} = \operatorname{int}(G(K)) \setminus \{(0, 0)\}$ are refuted by `Papers.arxiv_2606_09609.example1_bdry_claim_false`, `Papers.arxiv_2606_09609.example1_bdryRegion_ne_compl_imageG`, `Papers.arxiv_2606_09609.example1_int_claim_false`, and `Papers.arxiv_2606_09609.example1_intRegion_ne_interior_imageG_sdiff_zero`. See `## Formalization Notes` §5.
- **Definition 7 (`PDVI.tex:531`, `arXiv:2606.09609`)**: Control discontinuities need not lie in $\mathcal{B}$, refuted by `Papers.arxiv_2606_09609.def7_discont_not_subset_bifurcation`. See `## Formalization Notes` §6.
- **Section 5.3 (B2) (`PDVI.tex:814`, `arXiv:2606.09609`)**: LICQ does not make $\mathrm{Graph}(\mathcal{S})$ a union of $C^1$ manifolds, refuted by `Papers.arxiv_2606_09609.corner_graphS_not_c1_curve_through_origin`. See `## Formalization Notes` §9.

Downstream results not formalized (depend on refuted Theorems 2, 5, 6, 7, 8, and 9): Remark 5 (`PDVI.tex:838-840`, "On Asymptotic SOS Convergence") is omitted because its $O(h^4)$ temporal-error statement depends directly on refuted Theorem 9 (`Papers.arxiv_2606_09609.thm9_counterexample_cubic`, `Papers.arxiv_2606_09609.thm9_corner_counterexample`). No other separate numbered theorem, lemma, proposition, or corollary depends exclusively on the refuted theorems; every numbered theorem in `PDVI.tex` (Theorems 1–9) is either proved directly (Theorems 1, 4, and the interior-zero clause of Theorem 5) or formally disproved above, while the heuristic/empirical convergence narratives surrounding Algorithms 1–3, Remark 4 (`PDVI.tex:800-802`), and Section 6 rely on the refuted claims and are not formalized as theorems.

## Module Overview

- `Papers/arxiv_2606_09609.lean`: Root re-export module for `Papers.arxiv_2606_09609`.
- `Papers/arxiv_2606_09609/Defs.lean`: `PDVISystem`, canonical bridges to `GameTheory.IsVariationalInequalitySol`, `Optimization.NonlinearProgram.HasLICQ`, `AddSubmonoid.IsArchimedeanQuadraticModule`, `ODE.IsAbsolutelyContinuousOn`, and `TauCeti.semialgebraicDim`; Definitions 1–8, Assumption 1, gap function, and RK4 branch-trace predicate.
- `Papers/arxiv_2606_09609/SemiAlgebraicGraph.lean`: Remark 1 Archimedean ball-constraint extension (`exists_archimedean_extension_of_bdd`, `isCompact_feasibleSet_of_archimedean`), Remark 2 control norm bound (`exists_norm_le_of_isCompact`), Theorem 1 semialgebraicity (`isSemialgebraic_graphS`, `isSemialgebraic_paramFeasibleSet`, `isSemialgebraic_solSet`), Definition 6 partition and finiteness outside $\mathcal{D}_{\mathrm{cont}}$, Theorem 4 local continuous and global Borel-measurable semialgebraic selections (`exists_local_semialgebraic_selection`, `exists_measurable_selection`), Theorem 5 interior zero property (`evalF_eq_zero_of_mem_solSet_inter_interior`), Remark 3 zero-switching ODE reduction (`IsRegularSol.continuousOn_of_switchingDegree_eq_zero`, `IsMinimalSwitchingSol.continuousOn_of_minimalSwitchingDegree_eq_zero`), and Section 5.1 gap function characterizations (`gapFunction_nonpos`, `gapFunction_eq_zero_iff`).
- `Papers/arxiv_2606_09609/StaticCounterexamples.lean`: Joint non-vacuity witnesses (`intervalPDVI`, `annulusPDVI`), Definition 2 refutation, and Theorem 2 refutations.
- `Papers/arxiv_2606_09609/StratificationCounterexamples.lean`: Refutations of Theorem 3, Theorem 5 (topological and measure claims), and the Section 5.3 (B2) $C^1$ manifold claim.
- `Papers/arxiv_2606_09609/DynamicCounterexamples.lean`: Refutations of Definition 7 ($\mathrm{disc} \subseteq \mathcal{B}$), Theorem 6, Theorem 7, and Theorem 8.
- `Papers/arxiv_2606_09609/ConvergenceCounterexample.lean`: Exact solution analysis, uniqueness, smooth manifold verification, and refutations of Theorem 9 on `cubicCuspPDVI` and `cornerPDVI`.
- `Papers/arxiv_2606_09609/Examples.lean`: Example 1 (§3.3) exact image $G(K)$, $\mathcal{D} = \mathbb{R}^2$, $\mathcal{S}(0, 0)$, $\mathcal{D}_{\mathrm{cont}} = \{(0, 0)\}$, finite fibers for $x \ne (0, 0)$, boundary-claim refutations, and Section 6 cyber-physical PDVI model and exact interior equilibria at $x_0 = (2, 1)^\top$.
