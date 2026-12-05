# Formalization of `arXiv:2603.28779`

Lean 4 formalization of Fatma Almaz and Hazel Diken,
*A Generalization of $g$-rectifying curves and $g$-normal curves in Lorentzian $n$-Space*
(`arXiv:2603.28779`).

## Scope

All compiled definitions (Definitions 1–4) and all four main theorems (Theorems 1–4, forward and
converse characterizations) of `the_f-rectifying_curves_in_Ln.tex`
are formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero additional axioms.

Four classes of literal sign, integration, and causal-indicator discrepancies in the printed
statements of Theorems 1–4 are documented in [Formalization Notes](#formalization-notes). For every discrepancy,
this formalization proves both:
1. a formal counterexample (in `WitnessesAndCounterexamples.lean`) refuting the literal printed
   formula on a concrete non-degenerate curve satisfying all standing and local hypotheses, and
2. the sharp corrected forward and converse theorems (in `SpacelikeRectifying.lean`,
   `SpacelikeHyperboloid.lean`, `NullRectifying.lean`, and `SpacelikeNormal.lean`), together with
   joint non-vacuity witnesses for all theorem hypotheses.

All declarations live strictly inside `namespace Papers.arxiv_2603_28779` and use canonical
shared Lorentzian and hyperbolic carriers (`TauCeti.lorentzForm`, `TauCeti.hyperboloid`,
`EuclideanSpace ℝ (Fin m)`, `Real.artanh`, `Real.cosh`, `Real.sinh`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2603_28779.lean` | Root umbrella re-exporting all six submodules. |
| `Papers/arxiv_2603_28779/LorentzianFrenet.lean` | `LorentzSpace m`, causal predicates (`IsSpacelike`, `IsTimelike`, `IsNull`), Lorentzian product rule and constancy lemmas, Definitions 1–2 (`IsEuclideanRectifying`, `IsEuclideanNormal`), $g$-position vector fields (`IsGPositionField`, `gPositionField`), `SpacelikeFrenetFrame` (`(2.2)`), `NullFrenetFrame` (`(3.24a)`–`(3.24b)`), and frame basis decompositions. |
| `Papers/arxiv_2603_28779/SpacelikeRectifying.lean` | Definition 3 (`IsSpacelikeGRectifying`), spacelike rectifying ODE system `(3.3)`–`(3.13)`, and Theorem 1 (`theorem1_spacelike_gRectifying` + all five converses) with corrected square norm $G(s)^2 + C$. |
| `Papers/arxiv_2603_28779/SpacelikeHyperboloid.lean` | Theorem 2 on `TauCeti.hyperboloid` ($H^{n-1}(-1)$): `theorem2_spacelike_gRectifying_hyperboloid`, `theorem2_hyperboloid_reparam_unitSpeed`, `theorem2_hyperboloid_converse`, and `theorem2_hyperboloid_converse_unitSpeed` using the corrected $\mathrm{artanh}$ / $\mathrm{sech}$ parametrization. |
| `Papers/arxiv_2603_28779/NullRectifying.lean` | Null $g$-rectifying curves (`IsNullGRectifying`), null ODE system `(3.25)`–`(3.34)`, constant first binormal law, square-norm law (`nullGRectifying_sqNorm_eq`), and Theorem 3 (`theorem3_null_gRectifying` + converses and `isNullGRectifying_iff_firstBinormal_const`). |
| `Papers/arxiv_2603_28779/SpacelikeNormal.lean` | Definition 4 (`IsSpacelikeGNormal`), normal-frame ODE system `(4.2)`–`(4.12)`, total square-norm conservation (`spacelikeGNormal_sqNorm_const`), and Theorem 4 (`theorem4_spacelike_gNormal` + all converses) with corrected signs and $\varepsilon_1$-cancellation. |
| `Papers/arxiv_2603_28779/WitnessesAndCounterexamples.lean` | Explicit non-degenerate curves in $L^4$ and $L^3$ proving joint non-vacuity (`spacelikeGRectifying_and_hyperboloid_nonvacuous`, `nullGRectifying_nonvacuous`, `spacelikeGNormal_nonvacuous`) and counterexamples to the literal printed formulas (`counterexample_theorem1_sqNorm_sign`, `counterexample_theorem2_speed_and_cosine`, `counterexample_theorem3_literal_claims`, `counterexample_theorem4_literal_claims`). |

## Source Correspondence

| Source Item | Lean Declaration(s) | Status |
|:--- |:--- |:--- |
| Section 2, `(2.1)`–`(2.2)` | `LorentzSpace`, `IsSpacelike`, `IsTimelike`, `IsNull`, `SpacelikeFrenetFrame` | Formalized (`IsNull` uses $W \neq 0$; see `## Formalization Notes`) |
| Section 2, Definitions 1–2 (`(2.3)`–`(2.4)`) | `IsEuclideanRectifying`, `IsEuclideanNormal` | Formalized |
| Section 2, `(2.5)`–`(2.6)` | `IsGPositionField`, `gPositionField`, `isGPositionField_gPositionField` | Formalized |
| Section 3, Definition 3 (`(3.1)`) | `IsSpacelikeGRectifying`, `spacelikeGRectifying_decomp` | Formalized |
| Section 3, Theorem 1 (`(3.2)`–`(3.13)`) | `theorem1_spacelike_gRectifying`, `theorem1_converse_of_*`, `spacelikeSecondBinormal_eq`, `spacelikeHigherBinormal_eq`, `spacelikeLastBinormal_eq_integral` | Repaired + counterexample `counterexample_theorem1_sqNorm_sign` (`## Formalization Notes`) |
| Section 3, Theorem 2 (`(3.14)`–`(3.23)`) | `theorem2_spacelike_gRectifying_hyperboloid`, `theorem2_hyperboloid_reparam_unitSpeed`, `theorem2_hyperboloid_converse`, `theorem2_hyperboloid_converse_unitSpeed` | Repaired + counterexample `counterexample_theorem2_speed_and_cosine` (`## Formalization Notes`) |
| Subsection 3.1, `(3.24a)`–`(3.24b)` | `NullFrenetFrame`, `NullFrenetFrame.coord_decomp` | Formalized |
| Subsection 3.1, Theorem 3 (`(3.25)`–`(3.34)`) | `IsNullGRectifying`, `theorem3_null_gRectifying`, `theorem3_converse_of_*`, `isNullGRectifying_iff_firstBinormal_const`, `nullGRectifying_sqNorm_const_of_firstBinormal_zero` | Repaired + counterexample `counterexample_theorem3_literal_claims` (`## Formalization Notes`) |
| Section 4, Definition 4 (`(4.1)`) | `IsSpacelikeGNormal`, `spacelikeGNormal_decomp` | Formalized |
| Section 4, Theorem 4 (`(4.2)`–`(4.12)`) | `theorem4_spacelike_gNormal`, `theorem4_converse_of_*`, `normalSecondBinormal_eq`, `normalHigherBinormal_eq`, `normalLastBinormal_eq_integral` | Repaired + counterexample `counterexample_theorem4_literal_claims` (`## Formalization Notes`) |

## Formalization Notes

This document records mathematical discrepancies encountered in the compiled LaTeX source
`the_f-rectifying_curves_in_Ln.tex` of Fatma Almaz and Hazel Diken,
*A Generalization of $g$-rectifying curves and $g$-normal curves in Lorentzian $n$-Space*
(`arXiv:2603.28779`), together with formally verified counterexamples and sharp repaired
statements proved under standard Lean axioms in `Papers/arxiv_2603_28779/`.

---

### 1. Theorem 1 (1) & Equations `(3.6)`–`(3.7)`: Sign of $G(s)^2$ in the Square-Norm Formula

- **Source location**: `the_f-rectifying_curves_in_Ln.tex`, Theorem 1 (1) (lines 328–329) and proof
  equations `(3.6)`–`(3.7)` (lines 454–464).
- **Literal printed claim**: For a unit-speed spacelike $g$-rectifying curve $\xi$ in $L^n$,
  $l^2 = \|\xi_g^r\|^2 = -G(s)^2 + c^2$.
- **Note**: Because $\xi$ is unit-speed **spacelike**, $\langle T_\xi, T_\xi \rangle = +1$
  (not $-1$). Expanding $\xi_g^r(s) = w_0^r(s) T_\xi(s) + \sum_{i=1}^{n-2} w_i^r(s) B_i^\xi(s)$
  with $w_0^r(s) = G(s)$ yields
  $$\langle \xi_g^r(s), \xi_g^r(s) \rangle = +G(s)^2 + \sum_{i=1}^{n-2} \varepsilon_{i+1} (w_i^r(s))^2 = G(s)^2 + C,$$
  where the constant $C = \langle \xi_g^{rN}(s), \xi_g^{rN}(s) \rangle \in \mathbb{R}$ may be
  negative, zero, or positive depending on the causal indicators $\varepsilon_{i+1}$ (in
  particular, $C = -c^2 < 0$ is required in Theorem 2 for $\xi_g^r$ to be timelike). In addition,
  equation `(3.4c)` (line 409) prints $+\kappa_{i+1} w_{i+1}^r$ instead of
  $+\kappa_{i+1} w_{i-1}^r$ (used correctly in `(3.5e)` and `(3.13)`), equation `(3.6)` (lines
  454–456) prints summation limits $i = 2, \dots, n - 3$ instead of $i = 1, \dots, n - 2$ (as in
  `(3.9)`), and equation `(3.9)` (line 482) prints $\|\xi_g^{rN}\|^2 = \sqrt{\dots} = c$.
- **Formal counterexample**:
  `Papers.arxiv_2603_28779.counterexample_theorem1_sqNorm_sign`
  (in `Papers/arxiv_2603_28779/WitnessesAndCounterexamples.lean`) exhibits an explicit unit-speed
  spacelike $g$-rectifying curve in $L^4$ with nowhere-vanishing curvatures and nowhere-vanishing
  $g$ on an open interval $I = (0, 1/20)$ satisfying all hypotheses of Theorem 1, for which no
  constant $c \in \mathbb{R}$ satisfies
  $\langle \xi_g(s), \xi_g(s) \rangle = -G(s)^2 + c^2$ on $I$.
- **Amended statement & non-vacuity**:
  `Papers.arxiv_2603_28779.theorem1_spacelike_gRectifying` (and converses
  `theorem1_converse_of_sqNorm`, `theorem1_converse_of_tangential`,
  `theorem1_converse_of_normalComponent_sqNorm`, `theorem1_converse_of_binormal`,
  `theorem1_converse_of_decomp`) in `SpacelikeRectifying.lean`; joint non-vacuity is witnessed by
  `Papers.arxiv_2603_28779.spacelikeGRectifying_and_hyperboloid_nonvacuous`.

---

### 2. Theorem 2 & Equations `(3.20)`–`(3.23)`: Hyperboloid Speed Law and Cosine Parametrization

- **Source location**: `the_f-rectifying_curves_in_Ln.tex`, Theorem 2 (lines 569–587) and proof
  equations `(3.19)`–`(3.23)` (lines 639–668).
- **Literal printed claim**: For a unit-speed spacelike $g$-rectifying curve with normalized
  hyperboloid curve $\zeta(s) = \xi_g^r(s) / l(s)$ in $H^{n-1}(-1)$, the speed satisfies
  $\|\zeta'(s)\| = g(s) / \sqrt{-G(s)^2 + c^2}$ (`(3.20)`), the arc-length parameter is
  $t(s) = \arcsin(G(s)/c) - \arcsin(G(s_0)/c)$ (`(3.21)`), and up to reparametrization
  $\xi_g^r(t) = c \cos(t + \arcsin(G(s_0)/c))\,\zeta(t)$ (`(3.23)`).
- **Note**: In the timelike regime $C = -c^2 < 0$ and $|G(s)| < c$, we have
  $\langle \xi_g^r(s), \xi_g^r(s) \rangle = G(s)^2 - c^2 = -l(s)^2 < 0$ with
  $l(s) = \sqrt{c^2 - G(s)^2} > 0$, $\zeta(s) = \xi_g^r(s) / l(s) \in H^{n-1}(-1)$, and
  $l'(s) = -G(s) g(s) / l(s)$. Differentiating $\xi_g^r = l \zeta$ and using
  $\langle \zeta, \zeta \rangle = -1$, $\langle \zeta, \zeta' \rangle = 0$, and
  $\langle \xi_g^{r\prime}, \xi_g^{r\prime} \rangle = g^2$ gives
  $$g(s)^2 = -(l'(s))^2 + l(s)^2 \langle \zeta'(s), \zeta'(s) \rangle = -\frac{G(s)^2 g(s)^2}{c^2 - G(s)^2} + (c^2 - G(s)^2) \langle \zeta'(s), \zeta'(s) \rangle,$$
  so the actual squared speed on $H^{n-1}(-1)$ is
  $$\langle \zeta'(s), \zeta'(s) \rangle = \left(\frac{c\,g(s)}{c^2 - G(s)^2}\right)^2,$$
  rather than $(g(s) / \sqrt{c^2 - G(s)^2})^2$ (the source omits the $-(l')^2$ contribution in
  `(3.19)`–`(3.20)`). Integrating $t'(s) = \frac{c\,G'(s)}{c^2 - G(s)^2}$ yields
  $$t(s) = \mathrm{artanh}\!\left(\frac{G(s)}{c}\right) - \alpha_0, \qquad \alpha_0 = \mathrm{artanh}\!\left(\frac{G(s_0)}{c}\right), \qquad \xi_g^r(s) = \frac{c}{\cosh(t(s) + \alpha_0)}\,\zeta(t(s)).$$
- **Formal counterexample**:
  `Papers.arxiv_2603_28779.counterexample_theorem2_speed_and_cosine`
  (in `Papers/arxiv_2603_28779/WitnessesAndCounterexamples.lean`) proves on the same explicit
  $L^4$ curve (satisfying every standing and local hypothesis, including $|G(s)| < c$ and
  future-pointing $(\xi_g(s))_0 > 0$) that (i) $\langle \zeta_0'(s), \zeta_0'(s) \rangle \neq
  (g(s) / \sqrt{c^2 - G(s)^2})^2$, (ii) the $\arcsin$ reparametrization fails unit speed, and
  (iii) no differentiable unit-speed curve $\zeta$ in $H^3(-1)$, parameter function $t$, and phase
  shift $\alpha$ can satisfy $\xi_g(s) = c \cos(t(s) + \alpha)\,\zeta(t(s))$ on $I$.
- **Amended statement & non-vacuity**:
  `Papers.arxiv_2603_28779.theorem2_spacelike_gRectifying_hyperboloid`,
  `theorem2_hyperboloid_reparam_unitSpeed`, `theorem2_hyperboloid_converse`, and
  `theorem2_hyperboloid_converse_unitSpeed` in `SpacelikeHyperboloid.lean`; joint non-vacuity is
  witnessed by `Papers.arxiv_2603_28779.spacelikeGRectifying_and_hyperboloid_nonvacuous`.

---

### 3. Theorem 3 & Equations `(3.27a)`–`(3.33)`: Integration of $w_1^{r\prime} = 0$ and Norm Laws for Null $g$-Rectifying Curves

- **Source location**: `the_f-rectifying_curves_in_Ln.tex`, Theorem 3 (1)–(4) (lines 732–755) and
  proof equations `(3.27a)`–`(3.33)` (lines 816–889).
- **Literal printed claims**:
  1. $l^2 = 2 w_0^r w_1^r + c^2 - (w_1^r)^2$ (Theorem 3 (1), `(3.30)`),
  2. $\langle \xi_g, B_1^\xi \rangle = \kappa_1(s + c)$ (Theorem 3 (2), `(3.27a)`),
  3. $\|\xi_g^{rN}(s)\| = c$ is constant (Theorem 3 (3), `(3.29)`, `(3.32)`),
  4. $\langle \xi_g^r, T_\xi \rangle = s + c$ (Theorem 3 (4), `(3.27b)`, `(3.33)`), and
     $w_2^r = (-g(s) + \kappa_1) / \kappa_2$ (`(3.27c)`).
- **Note**: Equation `(3.26c)` correctly yields $w_1^{r\prime}(s) = 0$, whose solution on a
  convex interval is a **constant** $w_1^r(s) = \langle \xi_g(s), T_\xi(s) \rangle = c_1$ rather
  than $s + c_1$ (`(3.27b)`). Substituting $w_1^r = c_1$ into `(3.26b)` and `(3.26a)` gives
  $$w_0^r(s) = \langle \xi_g(s), B_1^\xi(s) \rangle = c_1 \kappa_1(s), \qquad w_2^r(s) = \frac{c_1 \kappa_1'(s) - g(s)}{\kappa_2(s)}.$$
  Furthermore, differentiating the Lorentzian square norm directly gives
  $\frac{d}{ds}\langle \xi_g(s), \xi_g(s) \rangle = 2 g(s) \langle T_\xi(s), \xi_g(s) \rangle = 2 c_1 g(s)$,
  so
  $$\langle \xi_g(s), \xi_g(s) \rangle = 2 c_1 G(s) + C_0, \qquad \langle \xi_g^{rN}(s), \xi_g^{rN}(s) \rangle = 2 c_1 G(s) + C_0 - 2 c_1^2 \kappa_1(s)$$
  (where the source's `(3.28)`–`(3.29)` omits the coupling term $\kappa_2 w_1^r w_2^r$ from
  `(3.26d)` and treats the null vector $B_1^\xi$ as having unit norm in `(3.32)`). When
  $c_1 \neq 0$, neither $\langle \xi_g, \xi_g \rangle$ nor $\langle \xi_g^{rN}, \xi_g^{rN} \rangle$
  is generally constant (both become constant when $c_1 = 0$). Also note the index shift in `(3.33)`
  compared to `(3.27e)` and the swapped $\nabla_T$ labels in the middle of `(3.24a)` (lines
  692–695), where the outer equations $N' = \kappa_1 T - B_1$ and
  $B_1' = -\kappa_1 N + \kappa_2 B_2$ are the metric-compatible Frenet equations used in `(3.25)`.
- **Formal counterexample**:
  `Papers.arxiv_2603_28779.counterexample_theorem3_literal_claims`
  (in `Papers/arxiv_2603_28779/WitnessesAndCounterexamples.lean`) constructs an explicit
  pseudo-arc-length null $g$-rectifying helix in $L^4$ on $I = (0, \infty)$ with
  $\kappa_1 = -7/2$, $\kappa_2 = 12$, $g(s) = 144 s$, and $c_1 = 1$, simultaneously refuting all
  four literal claims (1)–(4) above.
- **Amended statement & non-vacuity**:
  `Papers.arxiv_2603_28779.theorem3_null_gRectifying`,
  `nullGRectifying_sqNorm_eq`, `nullGRectifying_sqNorm_const_of_firstBinormal_zero`, and converses
  (`theorem3_converse_of_firstBinormal_const`, `isNullGRectifying_iff_firstBinormal_const`,
  `theorem3_converse_of_sqNorm`, `theorem3_converse_of_tangential_and_secondBinormal`,
  `theorem3_converse_of_decomp`) in `NullRectifying.lean`; joint non-vacuity is witnessed by
  `Papers.arxiv_2603_28779.nullGRectifying_nonvacuous`.

---

### 4. Theorem 4 & Equations `(4.4b)`–`(4.10)`: Sign of $\langle \xi_g^n, N_\xi \rangle$, Norm Conservation, and $\varepsilon_1$ Factors for Spacelike $g$-Normal Curves

- **Source location**: `the_f-rectifying_curves_in_Ln.tex`, Theorem 4 (1)–(4) (lines 974–1004) and
  proof equations `(4.4b)`–`(4.10)` (lines 1075–1143).
- **Literal printed claims**:
  1. $l^2 = -(g(s)/\kappa_1)^2 + c^2$ (Theorem 4 (1), `(4.6)`),
  2. $\langle \xi_g^n, N_\xi \rangle = g(s) / \kappa_1$ (Theorem 4 (2), line 1116),
  3. $\|\xi_g^{nB}(s)\| = c$ is constant (Theorem 4 (3), `(4.5)`, `(4.8)`),
  4. $\langle \xi_g^n, B_1^\xi \rangle = \frac{-1}{\varepsilon_1 \kappa_2} (g/\kappa_1)'$
     (Theorem 4 (4), `(4.9)`), and analogously `(4.10)` for $\langle \xi_g^n, B_2^\xi \rangle$.
- **Note**:
  - From `(4.3a)`–`(4.4a)`, $\vartheta = -\frac{g(s)}{\varepsilon_1 \kappa_1(s)}$, so multiplying by
    $\varepsilon_1$ (with $\varepsilon_1^2 = 1$) gives
    $$\langle \xi_g^n(s), N_\xi(s) \rangle = \varepsilon_1 \vartheta(s) = -\frac{g(s)}{\kappa_1(s)},$$
    opposite in sign to Theorem 4 (2) (line 1116 drops the minus sign).
  - Differentiating the total square norm along $\xi_g^n \in T_\xi^\perp$ gives
    $\frac{d}{ds}\langle \xi_g^n(s), \xi_g^n(s) \rangle = 2 g(s) \langle T_\xi(s), \xi_g^n(s) \rangle = 0$,
    so the **total** square norm $\langle \xi_g^n(s), \xi_g^n(s) \rangle = C$ is constant, whereas
    the binormal component satisfies
    $$\langle \xi_g^{nB}(s), \xi_g^{nB}(s) \rangle = C - \varepsilon_1 \left(\frac{g(s)}{\kappa_1(s)}\right)^2,$$
    which varies whenever $(g/\kappa_1)^2$ is non-constant (the source's `(4.5)` drops the
    $\kappa_2 \vartheta \mu_1$ term in `(4.3c)`, which actually cancels against $\varepsilon_1 \vartheta \vartheta'$
    from `(4.3b)` to yield total-norm conservation).
  - Substituting $\vartheta = -\frac{g}{\varepsilon_1 \kappa_1}$ into `(4.3b)` cancels $\varepsilon_1$,
    giving $\langle \xi_g^n, B_1^\xi \rangle = \frac{1}{\kappa_2}\left(-\frac{g}{\kappa_1}\right)'$
    (without the extra $1/\varepsilon_1$ factor of `(4.9)`) and
    $\langle \xi_g^n, B_2^\xi \rangle = \frac{1}{\kappa_3}\left(\left(\frac{1}{\kappa_2}\left(-\frac{g}{\kappa_1}\right)'\right)' - \varepsilon_1 \varepsilon_2 \frac{\kappa_2}{\kappa_1} g\right)$
    (repairing `(4.10)`).
- **Formal counterexample**:
  `Papers.arxiv_2603_28779.counterexample_theorem4_literal_claims`
  (in `Papers/arxiv_2603_28779/WitnessesAndCounterexamples.lean`) constructs an explicit unit-speed
  spacelike $g$-normal helix in $L^3$ on $\mathbb{R}$ with $\varepsilon_1 = -1$, $\kappa_1 = 3/5$,
  $\kappa_2 = 4/5$, and $g(s) = \frac{3}{5}\cosh(\frac{4}{5}s)$, simultaneously refuting all four
  literal claims (1)–(4) above.
- **Amended statement & non-vacuity**:
  `Papers.arxiv_2603_28779.theorem4_spacelike_gNormal`, `normalPrincipalCoord_eq`,
  `normalFirstBinormal_eq`, `normalSecondBinormal_eq`, `normalHigherBinormal_eq`,
  `normalLastBinormal_eq_integral`, `spacelikeGNormal_sqNorm_const`, and converses
  (`theorem4_converse_of_sqNorm_const`, `theorem4_converse_of_normal_and_firstBinormal`,
  `theorem4_converse_of_binormalPart_sqNorm`, `theorem4_converse_of_decomp`) in
  `SpacelikeNormal.lean`; joint non-vacuity is witnessed by
  `Papers.arxiv_2603_28779.spacelikeGNormal_nonvacuous`.

---

### 5. Minor Editorial / Typographical Notes in Section 2

- **Null vector definition** (`the_f-rectifying_curves_in_Ln.tex`, line 176): the text prints
  "$g(W,W) = 0$ and $W = 0$" for null (lightlike) vectors; as used throughout Subsection 3.1
  (`(3.24b)` where $\langle T_\xi, T_\xi \rangle = 0$ and $\langle T_\xi, B_1^\xi \rangle = 1$), a
  null vector satisfies $\langle W, W \rangle = 0$ and $W \neq 0$ (formalized in
  `Papers.arxiv_2603_28779.IsNull`).
- **Definition 2 prose** (`the_f-rectifying_curves_in_Ln.tex`, line 252): the sentence preceding
  `(2.4)` refers to "a spacelike rectifying curve $\xi$ in $E^n$" where "a normal curve $\xi$ in
  $E^n$" is intended by `(2.4)` (formalized in `Papers.arxiv_2603_28779.IsEuclideanNormal`).

## Source & Attribution

- **Title**: *A generalisation of g-rectifying and g-normal curves in Lorentzian n-space*
- **Author(s)**: Fatma Almaz, Hazel Diken
- **Copyright**: Copyright © 2026 Fatma Almaz, Hazel Diken (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.28779 (`arXiv:2603.28779`); arXiv math.DG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
