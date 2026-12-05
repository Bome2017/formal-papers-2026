# Periodic Solution and Its Stability of a Damped BBM Equation Posed on $\mathbb{T}$

Lean 4 formalization of Chun-Ho Lau and Taige Wang, *Periodic solution and its stability of a
damped BBM equation posed on $\mathbb{T}$* (`arXiv:2607.23431`), proved entirely under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no extra axioms or megatheorems.

## Scope & Refuted Auxiliary Claim

All four main theorems of the paper — **Theorem 1.3**, **Theorem 1.4**, **Theorem 1.5**, and
**Theorem 1.6** — are proved in full across the entire regularity range $\ell \ge 0$ (both the
energy range $\ell \ge 1$ and the $I$-method low-regularity range $0 \le \ell < 1$), together with
every supporting lemma and proposition (using adjusted formulations where minor statement
discrepancies occur, documented in `## Formalization Notes`), **Remark 5.6 Items (1)–(3)** for all
integers $p \ge 2$ and $\ell \ge \frac{p-2}{2p}$, and **Remark 5.6 Item (4)** for all integers
$p \ge 2$ and $\ell \ge 1$.

One auxiliary claim in the closing remark is refuted on the canonical periodic Sobolev carrier: the
low-regularity $I$-method $N_1$-selection inequality in **Remark 5.6** (`BBM_new_T-2.tex:1389-1390`,
`arXiv:2607.23431`) fails for $p = 3$ at $\ell = 1/6$ (proved in
`Papers.arxiv_2607_23431.erratum7_remark5_6_p3_refutation` and
`Papers.arxiv_2607_23431.erratum7_remark5_6_p3_counterexample`; see `## Refuted Key Results`
below and `## Formalization Notes`). Consequently, the low-regularity $p \ge 3$, $\ell \in [\frac{p-2}{2p}, 1)$
subcase of Remark 5.6 Item (4) is not formalized.

## Formalization Notes

This file records verified mathematical discrepancies found in the compiled LaTeX source
`BBM_new_T-2.tex` of Chun-Ho Lau and Taige Wang,
*Periodic solution and its stability of a damped BBM equation posed on $\mathbb{T}$*
(`arXiv:2607.23431`, dated 2026-07-26). Every counterexample below is proved on the canonical
periodic Sobolev spaces `HPer` and `HPerZero` in `Papers/arxiv_2607_23431/Errata.lean` (Items 1–7)
and `Papers/arxiv_2607_23431/ErrataExtra.lean` (Items 8–10) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

Items 1–6 and 8–10 are repairable statement discrepancies whose adjusted formulations are proved and used
to establish all four main theorems (Theorems 1.3–1.6) across the full range $\ell \ge 0$. Item 7
refutes the universally quantified low-regularity $I$-method $N_1$-selection inequality claimed in
Remark 5.6 across $p \ge 3$ and $\ell \in [\frac{p-2}{2p}, 1)$ via an explicit counterexample at
$p = 3$ and $\ell = 1/6$; the low-regularity ($p \ge 3$, $\ell < 1$) subcase of Remark 5.6
Item (4) relies on this inequality and is omitted.

---

### 1. Proposition 3.1 (`BBM_new_T-2.tex:411-417`): $\min$ instead of $\max$ in the damping threshold

- **Compiled statement**: Proposition 3.1 assumes $\gamma > \min\{0, -\beta / (4\pi^2)\}$ and
  concludes that the semigroup $e^{At}$ decays exponentially on $H^\ell_{\mathrm{per},0}(\mathbb{T})$.
- **Note**: For $\beta = -8\pi^2$ and $\gamma = 1$, we have
  $\gamma = 1 > 0 = \min\{0, -\beta / (4\pi^2)\}$ (whereas $\max\{0, -\beta / (4\pi^2)\} = 2 > 1$),
  yet the eigenvalue $\lambda_k = -\frac{\beta + \gamma (2\pi k)^2 + 2\pi i k}{1 + (2\pi k)^2}$
  at $|k| = 1$ has $\operatorname{Re}(\lambda_{\pm 1}) = \frac{4\pi^2}{1 + 4\pi^2} > 0$. Thus the
  real-valued zero-mean mode $u(x) = \cos(2\pi x)$ grows as
  $\|e^{At} u\|_{H^\ell} = e^{\frac{4\pi^2}{1 + 4\pi^2} t} \|u\|_{H^\ell} > \|u\|_{H^\ell}$ for
  every $t > 0$ and $\ell \in \mathbb{R}$, ruling out exponential decay. (The introduction
  Theorems 1.3–1.6 correctly state $\gamma > \max\{0, -\beta / (4\pi^2)\}$.)
- **Formalized counterexample**: `Papers.arxiv_2607_23431.erratum1_prop3_1_counterexample`
  (`Errata.lean`).
- **Formalization**: Replace $\min$ by $\max\{0, -\beta / (4\pi^2)\} < \gamma$, proved in
  `Papers.arxiv_2607_23431.prop3_1_bbm_semigroup` (`LinearSemigroup.lean`).

---

### 2. Lemma 3.2 (`BBM_new_T-2.tex:489-492`): $Y^\ell_{0,T}$ norm of $v_t$ vs. $L^2$-in-time forcing

- **Compiled statement**: Lemma 3.2 states
  $\|v\|_{Y^\ell_{0,T}}^2 + \|v_t\|_{Y^\ell_{0,T}}^2 \le C (\|\phi\|_{H^\ell_{\mathrm{per}}}^2 + \int_0^T \|f(t)\|_{H^{\ell-2}_{\mathrm{per}}}^2\,dt)$
  for $\ell \ge 1$ and $T > 0$.
- **Note**: Because $\|v_t\|_{Y^\ell_{0,T}}$ contains $\sup_{t \in [0,T]} \|v_t(t)\|_{H^\ell}$
  and $v_t = A v + (1 - \partial_x^2)^{-1} f$, an $L^\infty$-in-time bound on $v_t$ cannot be
  controlled by the $L^2$-in-time norm of $f$. For every $(\beta, \gamma)$, $\ell \in \mathbb{R}$,
  and $T > 0$, taking $\phi = 0$ and $f_n(t) = e^{-nt}\cos(2\pi x)$ gives
  $\|v_t(0)\|_{H^\ell} = \|(1 - \partial_x^2)^{-1} f_n(0)\|_{H^\ell} = \|\cos(2\pi x)\|_{H^{\ell-2}}$
  independent of $n$, whereas
  $\int_0^T \|f_n(t)\|_{H^{\ell-2}}^2\,dt \le \frac{1}{2n} \|\cos(2\pi x)\|_{H^{\ell-2}}^2 \to 0$
  as $n \to \infty$, so no finite constant $C > 0$ exists.
- **Formalized counterexample**: `Papers.arxiv_2607_23431.erratum2_lemma3_2_counterexample`
  (`Errata.lean`).
- **Adjusted formulations**: Either replace $\|v_t\|_{Y^\ell_{0,T}}^2$ by
  $\|v_t\|_{L^2([0,T]; H^\ell)}^2$ (`Papers.arxiv_2607_23431.lemma3_2_linear_est`), or replace
  $\int_0^T \|f(t)\|_{H^{\ell-2}}^2\,dt$ by $\|f\|_{Y^{\ell-2}_{0,T}}^2$
  (`Papers.arxiv_2607_23431.lemma3_2_linear_est_yNorm`), both proved in `LinearEstimates.lean`.

---

### 3. Proposition 3.7 (`BBM_new_T-2.tex:660-664`): strict inequality at the zero solution

- **Compiled statement**: Proposition 3.7 writes the strict inequality
  $\|w\|_{Y^\ell_{\tau,T}} < K (\|w(\tau)\|_{H^\ell_{\mathrm{per}}}^2 + \|v\|_{Y^\ell_{\tau,T}}^2)^{1/2}$
  for some $K > 1$ whenever $(\|w(\tau)\|_{H^\ell_{\mathrm{per}}}^2 + \|v\|_{Y^\ell_{\tau,T}}^2)^{1/2} < \delta$.
- **Note**: For $\phi = 0$ and $f \equiv 0$, we have $v \equiv 0$ and $w \equiv 0$, making
  both sides equal to $0$, so the strict inequality $0 < 0$ fails for every $K > 1$.
- **Formalized counterexample**: `Papers.arxiv_2607_23431.erratum3_prop3_7_strict_ineq_counterexample`
  (`Errata.lean`).
- **Formalization**: Replace $<$ by $\le$ unconditionally (and retain strict $<$ whenever
  $(\|w(\tau)\|_{H^\ell}^2 + \|v\|_{Y^\ell_{\tau,T}}^2)^{1/2} > 0$), proved in
  `Papers.arxiv_2607_23431.prop3_7_wYlT` (`NonlinearWellPosedness.lean`).

---

### 4. Lemma 5.1 (`BBM_new_T-2.tex:1128-1138`): non-divergence product $u v_x$ vs. divergence form $(uv)_x$

- **Compiled statement**: The second estimate of Lemma 5.1 writes
  $\int_0^T \|(1 - \partial_x^2)^{-1} I_N(u v_x)(s)\|_{H^1} ds \le C_T \|I_N u\|_{H^1} \|I_N v\|_{H^1}$
  for $u, v \in H^\ell_{\mathrm{per}}$ (with $u v_x$ instead of $\partial_x(uv)$). Note also the
  upper bound $\|I_N g\|_{H^1} \le C N^{1-\ell} \|g\|_{H^1}$ on line 1131 has a typo $H^1$ for
  $H^\ell$ on the right-hand side.
- **Note**: In the non-divergence form $u v_x$, high–high frequency interactions
  $(k_1, k_2) = (-k, k + 1)$ shift to mode $1$, so the smoothing operator $(1 - \partial_x^2)^{-1} I_N$
  at frequency $1$ does not dampen the factor $2\pi i (k+1)$ from $v_x$. For $0 \le \ell < 1/2$,
  taking $u = \cos(2\pi k x)$ and $v = \sin(2\pi (k+1) x)$ yields
  $\|(1 - \partial_x^2)^{-1} I_N(u v_x)\|_{H^1} / (\|I_N u\|_{H^1} \|I_N v\|_{H^1}) \sim k^{1 - 2\ell} \to +\infty$
  as $k \to \infty$ for every fixed $N \ge 1$ and $T > 0$ (uniformly over any admissible
  $I$-multiplier satisfying `IsPaperIMultiplier`).
- **Formalized counterexample**: `Papers.arxiv_2607_23431.erratum4_lemma5_1_nondiv_counterexample`
  (`Errata.lean`).
- **Formalization**: Use the divergence form $\partial_x(u v)$ (which matches the BBM nonlinearity
  $\frac{1}{2}\partial_x(u^2)$ and the proof on line 1141) and the sharp equivalence
  $\|g\|_{H^\ell} \le \|I_N g\|_{H^1} \le \sqrt{1 + 4\pi^2} N^{1-\ell} \|g\|_{H^\ell}$, proved in
  `Papers.arxiv_2607_23431.lemma5_1_norm_equiv_zero` and `lemma5_1_bilinear` (`IOperator.lean`).

---

### 5. Lemma 5.2 (`BBM_new_T-2.tex:1168-1177`): missing forcing on $[0, \tau]$ in the shifted linear bound

- **Compiled statement**: Lemma 5.2 claims for any $\tau \ge 0, T, N > 0$ that
  $\sup_{t \in [\tau, \tau+T]} \|I_N v(t)\|_{H^1} \le \|I_N \phi\|_{H^1} + C \sup_{t \in [\tau, \tau+T]} \|I_N f(t)\|$
  (and similarly for $\|I_N v\|_{Y^1_{\tau, T}}$), depending only on $f$ on $[\tau, \tau + T]$.
- **Note**: For $\tau = 2$, $T = 1$, $\phi = 0$, and the continuous real-valued forcing
  $f(t) = \max(0, 1 - t)\cos(2\pi x)$ (supported on $[0, 1]$ and vanishing identically on $[2, 3]$),
  the right-hand side is $0$, while Duhamel's formula gives $I_N v(2) \neq 0$, giving a counterexample to both the
  $\sup_{t \in [2, 3]}$ and $Y^1_{2, 1}$ bounds for every valid $(\beta, \gamma)$, $0 \le \ell \le 1$,
  $N \ge 1$, and admissible `IsPaperIMultiplier`.
- **Formalized counterexample**: `Papers.arxiv_2607_23431.erratum5_lemma5_2_counterexample`
  (`Errata.lean`).
- **Formalization**: Take the supremum of $\|I_N f(s)\|$ over $[0, \tau + T]$ (sharpened to
  $H^{-1}_{\mathrm{per},0}$), proved uniformly in $N \ge 1$ and $\tau \ge 0$ in
  `Papers.arxiv_2607_23431.lemma5_2_linear_iOp` (`IOperator.lean`).

---

### 6. Equation (5.10) and Lemma 5.5 (`BBM_new_T-2.tex:1219-1258`): non-symmetric bilinear commutator and bounded-vs-small $a$

- **Compiled statements**:
  - **Eq. (5.10)** (`BBM_new_T-2.tex:1256-1258`): claims
    $|\langle I_N(a w)_x, I_N w \rangle| \le C N^{-3/2} \|I_N a\|_{H^1} \|I_N w\|_{H^1}^2$
    for general $a, w$.
  - **Lemma 5.5** (`BBM_new_T-2.tex:1219-1221`): claims that merely assuming
    $\sup_{\tau \ge 0} \|I_N a\|_{Y^1_{\tau, T}} < \infty$ (without smallness of $a$), there
    exists a large $N_0$ making the linearized solution $I_N w$ decay exponentially as $\tau \to \infty$.
- **Discrepancies**:
  - **(6a)** For low-frequency real-valued modes $a(x) = \cos(2\pi x)$ and
    $w(x) = \cos(2\pi x) + \sin(4\pi x)$, $I_N$ acts as the identity on modes $|k| \le 3$ for
    every $N \ge 3$, yet $\langle I_N(a w)_x, I_N w \rangle = \langle (a w)_x, w \rangle = -\pi/2 \neq 0$
    (unlike the self-interaction $\langle (u^2)_x, u \rangle = 0$). Thus the left-hand side is a
    nonzero constant independent of $N$, giving a counterexample to any $O(N^{-\alpha})$ decay ($\alpha > 0$) as
    $N \to \infty$ for every $0 \le \ell \le 1$ and admissible multiplier family `IsPaperIMultiplier`.
  - **(6b)** At $\beta = -2\pi^2, \gamma = 1$ (valid since $\max\{0, -\beta/(4\pi^2)\} = 1/2 < 1 = \gamma$),
    the smooth real-valued zero-mean pair
    $a(x) = \frac{17\pi\sin(4\pi x)}{7 - 3\cos(4\pi x)}$ and
    $w(x) = \sin(2\pi x) - \frac{3}{17}\sin(6\pi x) \neq 0$ solves the stationary linearized equation
    (Eq. (5.6), `BBM_new_T-2.tex:1204`) $\beta w - \gamma w_{xx} + (a w)_x = 0$. For every
    $0 \le \ell \le 1$, $N \ge 1$, $T > 0$, and admissible `IsPaperIMultiplier`, $\|I_N a\|_{Y^1_{\tau, T}}$
    is bounded uniformly in $\tau \ge 0$, yet the constant-in-time nonzero $I_N w$ cannot decay
    exponentially as $\tau \to \infty$. Thus smallness of $a$ (not mere boundedness) is genuinely
    required for linearized decay.
- **Formalized counterexamples**:
  - `Papers.arxiv_2607_23431.erratum6a_eq5_7_counterexample` (`Errata.lean`),
  - `Papers.arxiv_2607_23431.erratum6b_lemma5_5_counterexample` (`Errata.lean`).
- **Adjusted formulations**:
  - For the self-interaction cubic commutator $(u^2)_x$ against $u$, the $O(N^{-3/2})$ bound
    genuinely holds and is proved in `Papers.arxiv_2607_23431.iOp_cubic_commutator_bound`
    (`IOperator.lean`), powering Theorem 1.6 for $0 \le \ell \le 1$.
  - For the linearized error equation, exponential decay holds under smallness of
    $\sup_{\tau \ge 0} \|a\|_{Y^\ell_{\tau, T}} \le \eta$ or
    $\sup_{\tau \ge 0} \|I_N a\|_{Y^1_{\tau, T}} \le \eta$, proved in
    `Papers.arxiv_2607_23431.lemma5_5_linearized_iOp_decay`,
    `Papers.arxiv_2607_23431.lemma5_5_linearized_iOp_decay_uniform` (`PeriodicStability.lean`),
    and `Papers.arxiv_2607_23431.linearizedBBM_exp_decay` (`LinearizedDecay.lean`).

---

### 7. Remark 5.6 $N_1$-selection inequality (`BBM_new_T-2.tex:1389-1390`, `arXiv:2607.23431`): failure for cubic ($p = 3$) low-regularity $\ell = 1/6$

- **Compiled statement**: In the discussion of Remark 5.6 (`BBM_new_T-2.tex:1386-1390`) for the
  generalized damped BBM equation with $p \ge 2$ and $\ell \in [\frac{p-2}{2p}, 1)$, the manuscript
  invokes $|(I_N \partial_x(u^p), I_N u)| \le C N^{-3/2+} \|I_N u\|_{H^1}^{p+1}$ and asserts that
  one can choose $N_1 \in \mathbb{N}$ large enough so that
  $$\gamma_1 = \gamma' - \frac{1}{8\pi^2} - C N_1^{-3/2+} \|I_N u\|_{H^1}^{p-1} > 0,$$
  and uses this to conclude Remark 5.6 Item (4) (`BBM_new_T-2.tex:1404`) for all $p \ge 2$ and
  $\ell \in [\frac{1}{2} - \frac{1}{p}, \infty)$.
- **Note**: For $p = 3$ and $\ell = 1/6 = \frac{1}{2} - \frac{1}{3} \in [\frac{p-2}{2p}, 1)$,
  the worst-case scaling of $\|I_N u\|_{H^1}^2$ is $N^{2(1 - \ell)} \|u\|_{H^\ell}^2 = N^{5/3} \|u\|_{H^{1/6}}^2$,
  so $N^{-3/2} \|I_N u\|_{H^1}^2$ grows like $N^{1/6} \to +\infty$ rather than decaying. Explicitly,
  constructing the real-valued lacunary datum
  $u(x) = 2 \sum_{j=0}^\infty \frac{2^{-j/6}}{j+1} \cos(2\pi \cdot 2^j x) \in H^{1/6}_{\mathrm{per},0}(\mathbb{T})$
  (with Fourier coefficients $\hat{u}(\pm 2^j) = \frac{2^{-j/6}}{j+1}$) gives
  $N^{-3/2} \|I_N u\|_{H^1}^2 \to +\infty$ as $N \to \infty$ for every admissible multiplier
  family satisfying `IsPaperIMultiplier (1/6) N`, and for every $\gamma' \in \mathbb{R}$, $C > 0$,
  and $\varepsilon \ge 0$, a real scalar multiple $\lambda u$ satisfies
  $\gamma' - \frac{1}{8\pi^2} - C N^{-3/2 + \varepsilon} \|I_N(\lambda u)\|_{H^1}^2 \le 0$ for
  all $N \ge 1$.
- **Formalized counterexample**: `Papers.arxiv_2607_23431.erratum7_remark5_6_p3_refutation`
  and `Papers.arxiv_2607_23431.erratum7_remark5_6_p3_counterexample` (`Errata.lean`), with
  standing-hypothesis witness
  `Papers.arxiv_2607_23431.isPaperIMultiplier_paperStdIMultiplier`.
- **Impact & scope**:
  - Remark 5.6 Items (1), (2), and (3) do not use this inequality and are proved in full for ALL
    $p \ge 2$ and ALL $\ell \ge \frac{p-2}{2p}$ (`remark5_6_item1_well_posedness`,
    `remark5_6_item2_asymptotic_periodicity`, `remark5_6_item3_periodic_solution`).
  - Remark 5.6 Item (4) is proved in full for ALL $p \ge 2$ and ALL $\ell \ge 1$
    (`remark5_6_item4_global_stability`), and for $p = 2$ across ALL $\ell \ge 0$
    (`theorem1_6_global_stability`).
  - **Downstream results not formalized (depend on refuted Remark 5.6 line 1390)**: the
    low-regularity subcase $p \ge 3$, $\ell \in [\frac{p-2}{2p}, 1)$ of Remark 5.6 Item (4)
    (`BBM_new_T-2.tex:1404`).

---

### 8. Remark 3.4 (`BBM_new_T-2.tex:603-619`): explicit constants in the two intermediate pointwise bounds

- **Compiled statements**: Remark 3.4 displays two intermediate pointwise estimates:
  - Line 607: $\|v(\tau)\|_{H^\ell} \le e^{-\omega\tau}\|\phi\|_{H^\ell} + \frac{1}{\sqrt{2\omega}} \bigl(\int_0^\tau e^{-2\omega(\tau - s)} \|f(s)\|_{H^{\ell-2}}^2\,ds\bigr)^{1/2}$;
  - Line 612: $\|v(\tau)\|_{H^\ell} \le e^{-\omega\tau}\|\phi\|_{H^\ell} + \frac{1}{\sqrt{\omega}} \|f\|_{L^\infty([0,\infty); H^{\ell-2})}$.
- **Note**: In line 607, applying Cauchy–Schwarz to $\int_0^\tau e^{-\omega(\tau - s)} \|f(s)\|\,ds$
  splits the exponential factor into $e^{-\frac{\omega}{2}(\tau - s)} \cdot e^{-\frac{\omega}{2}(\tau - s)}$
  (giving $\frac{1}{\sqrt{\omega}}(\int_0^\tau e^{-\omega(\tau-s)} \|f(s)\|^2\,ds)^{1/2}$) or
  $e^{-\omega(\tau - s)} \cdot 1$ (giving $\frac{1}{\sqrt{2\omega}}(\int_0^\tau \|f(s)\|^2\,ds)^{1/2}$),
  not $\frac{1}{\sqrt{2\omega}}(\int_0^\tau e^{-2\omega(\tau - s)}\|f(s)\|^2\,ds)^{1/2}$; and in
  line 612, integrating $\int_0^\tau e^{-\omega(\tau - s)}\,ds \le \frac{1}{\omega}$ gives
  $\frac{1}{\omega}$ rather than $\frac{1}{\sqrt{\omega}}$ (which fails when $\omega < 1$).
  At $\beta = 0, \gamma = 1/16$ (so $\omega = \frac{\pi^2}{4(1 + 4\pi^2)} < 1/16$), $\tau = 1/\omega$,
  $\phi = 0$, and the phase-locked continuous real-valued forcing
  $f(s) = \cos(\alpha s)\cos(2\pi x) + \sin(\alpha s)\sin(2\pi x)$ with
  $\alpha = \frac{2\pi}{1 + 4\pi^2}$ (constant norm $\|f(s)\|_{H^{\ell-2}} = M_f$), we obtain
  $\|v(\tau)\|_{H^\ell} \ge \frac{1 - e^{-1}}{\omega} M_f$, which strictly exceeds both
  $\frac{1}{\sqrt{2\omega}} \bigl(\int_0^\tau e^{-2\omega(\tau - s)} \|f(s)\|_{H^{\ell-2}}^2\,ds\bigr)^{1/2}$
  and $\frac{1}{\sqrt{\omega}} M_f$ for every $\ell \in \mathbb{R}$.
- **Formalized counterexample**: `Papers.arxiv_2607_23431.erratum8_remark3_4_counterexample`
  (`ErrataExtra.lean`).
- **Adjusted formulations**: `Papers.arxiv_2607_23431.remark3_4_pointwise`,
  `Papers.arxiv_2607_23431.remark3_4_linfty_pointwise`, and
  `Papers.arxiv_2607_23431.remark3_4_linfty` (which proves Eq. (3.2) verbatim with a
  $\tau$-independent constant) in `LinearEstimates.lean`.

---

### 9. Lemma 5.3 Eq. (5.4) (`BBM_new_T-2.tex:1179-1190`): fixed constant `2` for long intervals / small damping

- **Compiled statement**: Equation (5.4) (`BBM_new_T-2.tex:1188`) writes
  $\|I_N z\|_{Y^1_{\tau, T}} \le 2 \|I_N z(\tau)\|_{H^1_{\mathrm{per}}} + 2 \|I_N v\|_{Y^1_{\tau, T}}$
  with explicit constant $2$ (independent of $\beta, \gamma, T$) and without an explicit smallness
  condition on $I_N z(\tau)$ and $I_N v$.
- **Note**: Even for $v \equiv 0$ and arbitrarily small real-valued initial data $z_0$,
  the linear evolution $e^{A(t-\tau)} I_N z_0$ on $[\tau, \tau + T]$ has $Y^1_{\tau, T}$-norm
  approximately $(1 + \sqrt{(1 - e^{-2\omega T})/(2\omega)}) \|I_N z_0\|_{H^1}$, which exceeds
  $2 \|I_N z_0\|_{H^1}$ when $\omega$ is small and $T > 1$. Explicitly, at $\beta = 0, \gamma = 1/100$,
  $\tau = 1, T = 4$, and $v \equiv 0$, for every $0 \le \ell \le 1$, $N \ge 1$, admissible
  `IsPaperIMultiplier`, and $\delta > 0$, a sufficiently small real scalar multiple
  $z_0 = r \cos(2\pi x)$ ($0 < \|I_N z_0\|_{H^1} \le \delta$) generates a genuine real-valued
  remainder mild solution $z$ (`IsRemainderMildSolOn`) on $[1, 5]$ with
  $\|I_N z\|_{Y^1_{1, 4}} > 2 \|I_N z_0\|_{H^1} + 2 \|I_N v\|_{Y^1_{1, 4}}$.
- **Formalized counterexample**: `Papers.arxiv_2607_23431.erratum9_lemma5_3_const2_counterexample`
  (`ErrataExtra.lean`).
- **Formalization**: Replace the fixed constant $2$ by an $N$- and $\tau$-uniform constant
  $K = K(\beta, \gamma, T) > 0$ under an $N$-uniform smallness threshold $\eta > 0$, proved in
  `Papers.arxiv_2607_23431.lemma5_3_iOp_remainder` (`PeriodicStability.lean`).

---

### 10. Lemma 5.4 (`BBM_new_T-2.tex:1192-1198`): missing control of $I_N v$ after time $T$

- **Compiled statement**: Lemma 5.4 assumes only $\|I_N v\|_{Y^1_{0, T}} \le \delta'$ and concludes
  $\|I_N z\|_{Y^1_{\tau, T}} \le C \|I_N v\|_{Y^1_{0, T}}$ for $\tau > 0$.
- **Note**: Controlling $I_N v$ solely on $[0, T]$ does not prevent $v$ from turning on
  after time $T$ and driving $z$ away from $0$ on $[\tau, \tau + T]$. At $\beta = 0, \gamma = 1$,
  $\tau = 1, T = 1$, for every $0 \le \ell \le 1$, $N \ge 1$, admissible `IsPaperIMultiplier`,
  $\delta' > 0$, and $C > 0$, taking a sufficiently small continuous real-valued forcing
  $f(t) = \varepsilon \min(1, \max(0, t - 1)) (\cos(2\pi x) + \cos(4\pi x))$ (which vanishes on
  $[0, 1]$ and activates on $[1, \infty)$) produces a linear mild solution $v$ with
  $\|I_N v\|_{Y^1_{0, 1}} = 0 \le \delta'$ and a genuine global real-valued remainder mild solution
  $z$ (`IsRemainderMildSol`) with $0 < \|I_N z(2)\|_{H^1} \le \|I_N z\|_{Y^1_{1, 1}}$, refuting
  $\|I_N z\|_{Y^1_{1, 1}} \le C \|I_N v\|_{Y^1_{0, 1}}$.
- **Formalized counterexample**: `Papers.arxiv_2607_23431.erratum10_lemma5_4_counterexample`
  (`ErrataExtra.lean`).
- **Formalization**: Assume the uniform global bound $\sup_{t \ge 0} \|I_N v\|_{Y^1_{t, T}} \le M_v \le \delta'$
  (matching Proposition 3.8) and conclude $\|I_N z\|_{Y^1_{\tau, T}} \le C M_v$ uniformly in
  $N \ge 1$ and $\tau \ge 0$, proved in `Papers.arxiv_2607_23431.lemma5_4_iOp_global_remainder`
  (`PeriodicStability.lean`).

## Source & Attribution

- **Title**: *Periodic solution and its stability of a damped BBM equation posed on $\mathbb{T}$*
- **Author(s)**: Chun-Ho Lau, Taige Wang
- **Copyright**: Copyright © 2026 Chun-Ho Lau, Taige Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.23431 (`arXiv:2607.23431v1`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Remark 5.6 $N_1$-selection inequality** (`BBM_new_T-2.tex:1389-1390`, `arXiv:2607.23431`):
  refuted by `Papers.arxiv_2607_23431.erratum7_remark5_6_p3_refutation` (derived from
  `Papers.arxiv_2607_23431.erratum7_remark5_6_p3_counterexample`, with standing hypothesis
  witness `Papers.arxiv_2607_23431.isPaperIMultiplier_paperStdIMultiplier`, proved under
  standard Lean axioms in `Papers/arxiv_2607_23431/Errata.lean`; see `## Formalization Notes`, Item 7).
  For cubic generalized BBM ($p = 3$) at $\ell = 1/6 \in [\frac{1}{2} - \frac{1}{p}, 1)$, there
  exists a real-valued zero-mean $u \in H^{1/6}_{\mathrm{per},0}(\mathbb{T})$ such that
  $N^{-3/2} \|I_N u\|_{H^1}^2 \to +\infty$ as $N \to \infty$ for every admissible $I$-multiplier
  family, so no choice of $N \ge 1$ makes
  $\gamma' - \frac{1}{8\pi^2} - C N^{-3/2 + \varepsilon} \|I_N(\lambda u)\|_{H^1}^2 > 0$.
  **Downstream results not formalized (depend on refuted Remark 5.6 line 1390)**: the
  low-regularity subcase $p \ge 3$, $\ell \in [\frac{p-2}{2p}, 1)$ of Remark 5.6 Item (4)
  (`BBM_new_T-2.tex:1404`).

Nine additional repairable discrepancies in intermediate statements (Proposition 3.1, Lemma 3.2,
Remark 3.4, Proposition 3.7, Lemma 5.1, Lemma 5.2, Lemma 5.3 Eq. (5.4), Lemma 5.4, and Eq. (5.10) /
Lemma 5.5) are refuted by formal counterexamples in `Errata.lean` and `ErrataExtra.lean` and
amended in the corresponding modules; see `## Formalization Notes` Items 1–6 and 8–10.

## Mathematical Setting & Canonical Carriers

The damped Benjamin–Bona–Mahony equation on the unit torus $\mathbb{T} = \mathbb{R}/\mathbb{Z}$
(and its generalized $p$-th order version in Remark 5.6) is formulated on the canonical periodic
Sobolev Hilbert space `MeasureTheory.PeriodicSobolev (L := (2 * Real.pi)⁻¹) ℓ` (bridged to
`TauCeti.CircleSobolev ℓ ℂ` via `hPer_equivCircleSobolev`), restricted to the closed zero-mean
Hilbert subspace `HPerZero ℓ` with real-valuedness predicate `HPerZero.IsReal`
($\hat{u}(-k) = \overline{\hat{u}(k)}$), the Banach space `YSpace τ T E` equipped with `yNorm`,
and the strongly continuous semigroup `bbmSemigroup` (`TauCeti.Semigroups.StronglyContinuousSemigroup`).

## Module Map

| Module | Paper Sections & Main Declarations |
| --- | --- |
| `Defs.lean` | Definitions 1.1–1.2 (`IsLocallyStable`, `IsGloballyStable`), Section 2 function spaces (`HPer`, `HPerZero`, `HPerZero.IsReal`, `besselPow`, `invHelmholtz`, `YSpace`, `yNorm`). |
| `LinearSemigroup.lean` | Proposition 3.1 (repaired: `prop3_1_bbm_semigroup`), generator `bbmLinearOp`, analytic $C_0$-semigroup `bbmSemigroup`, spectral decay rate `bbmDecayRate`. |
| `LinearEstimates.lean` | Lemma 3.2 (repaired: `lemma3_2_linear_est`, `lemma3_2_linear_est_yNorm`), Remark 3.4 (repaired: `remark3_4_*`), Lemma 3.6 (`lemma3_6_shifted_linear_est`). |
| `Multilinear.lean` | Periodic Sobolev multiplication (`hPerMul`, `hPerPow`, `hPerFinProd`), fractional Sobolev embedding $H^{1/2-1/q} \hookrightarrow L^q$ (`hPer_memLp_and_eLpNorm_le`), product rule `deriv_hPerMul`. |
| `KimKwak.lean` | Lemma 2.1 (`lemma2_1_bilinear`), Lemma 5.7 (`lemma_kimKwak_multilinear`), Lemma 5.8 (`lemma_multi2_spacetime*`), BBM nonlinearity `bbmNonlin`, `bbmBilin`. |
| `MildSolutions.lean` | Mild solution predicates `IsGenBBMMildSolOn`, `IsGenBBMMildSol`, `IsBBMMildSol`, `IsRemainderMildSol`, unconditional uniqueness, local contraction and grid-stitching machinery. |
| `NonlinearWellPosedness.lean` | Propositions 3.3, 3.5, 3.7 (repaired), 3.8 (`prop3_3_estw`, `prop3_5_wt_est`, `prop3_7_wYlT`, `prop3_8_global_w_est`), **Theorem 1.3** (`theorem1_3_well_posedness`, `theorem1_3_well_posedness_HPer`, `theorem1_3_well_posedness_L2`), **Remark 5.6(1)** (`remark5_6_item1_well_posedness`). |
| `IOperator.lean` | Section 5 smoothing operator $I_N$ (`iMultiplier`, `iOpZero`, `iOpZeroEquiv`), Lemma 5.1 (repaired: `lemma5_1_norm_equiv_zero`, `lemma5_1_bilinear`), Lemma 5.2 (repaired: `lemma5_2_linear_iOp`), $N^{-3/2}$ cubic commutator bound `iOp_cubic_commutator_bound`. |
| `LinearizedDecay.lean` | Reality preservation `IsGenBBMMildSol.isReal`, linearized error equation `IsLinearizedBBMMildSol`, Lemma 4.1 (`lemma4_1_w_l1`, `lemma4_1_w_shifted`, `lemma4_1_wt_shifted`), exponential decay `linearizedBBM_exp_decay`, `genBBM_diff_exp_decay`. |
| `PeriodicStability.lean` | Lemmas 5.3, 5.4, 5.5 (repaired: `lemma5_3_iOp_remainder`, `lemma5_4_iOp_global_remainder`, `lemma5_5_linearized_iOp_decay`, `lemma5_5_linearized_iOp_decay_uniform`), **Theorem 1.4** (`theorem1_4_asymptotic_periodicity`, `theorem1_4_asymptotic_periodicity_HPer`), **Remark 5.6(2)** (`remark5_6_item2_asymptotic_periodicity`), **Theorem 1.5** (`theorem1_5_periodic_solution`, `theorem1_5_periodic_solution_HPer`), **Remark 5.6(3)** (`remark5_6_item3_periodic_solution`). |
| `EnergyAbsorbing.lean` | Large-data continuation (`exists_genBBMMildSol_of_apriori_bound`), energy cancellation `inner_bbmNonlin_self_eq_zero`, $H^1$ energy bound `h1_global_existence_and_absorbing`, inductive $H^\ell$ absorbing ball `hEll_ge_one_global_absorbing` for all $p \ge 2$ and $\ell \ge 1$. |
| `GlobalAbsorbing.lean` | $N$-tracked bilinear bounds (`norm_iOpBilin_mixed_le`, `norm_iOpBilin_self_forcing_le`), single-stage $I_N$ energy bootstrap `iOp_single_stage_bootstrap`, iterated step-down absorbing ball `hEll_lt_one_global_absorbing` for $p = 2$ and $0 \le \ell \le 1$. |
| `GlobalStability.lean` | **Remark 5.6(4)** for all $p \ge 2, \ell \ge 1$ (`remark5_6_item4_global_stability`), **Theorem 1.6** for all $\ell \ge 0$ (`theorem1_6_global_stability`), concrete intended-domain non-vacuity witness `main_theorems_nonvacuity`. |
| `Errata.lean` | Formal counterexamples `erratum1_prop3_1_counterexample` through `erratum7_remark5_6_p3_counterexample`, formal refutation `erratum7_remark5_6_p3_refutation`, and witness `isPaperIMultiplier_paperStdIMultiplier`. |
| `ErrataExtra.lean` | Additional formal counterexamples `erratum8_remark3_4_counterexample`, `erratum9_lemma5_3_const2_counterexample`, and `erratum10_lemma5_4_counterexample`. |
| `Papers/arxiv_2607_23431.lean` | Top-level umbrella re-exporting all 15 modules above. |
