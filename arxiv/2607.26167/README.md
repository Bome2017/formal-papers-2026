# Gelation and Positivity of Solutions to the Discrete Oort--Hulst--Safronov Coagulation Equation

Lean 4 formalization of Mashkoor Ali's paper *Gelation and Positivity of Solutions to the Discrete
Oort--Hulst--Safronov Coagulation Equation* (`arXiv:2607.26167v1`), verified under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Module Map

All declarations live in `namespace Papers.arxiv_2607_26167` and are re-exported by
[`Papers/arxiv_2607_26167.lean`](Papers/arxiv_2607_26167/):

* [`Papers/arxiv_2607_26167/Basic.lean`](Papers/arxiv_2607_26167/Basic.lean): Moments $M_k[\omega]$,
  total mass $M_1$, total cluster number $M_0$, symmetric nonnegative coagulation kernels, discrete
  OHS ODE right-hand side, locally absolutely continuous solution concept (Definition 2.1), discrete
  flux coefficient $\Phi_\psi(i, j)$ and its asymmetry (Remark 2.1), finite-truncation weak identity
  (`IsSolution.partial_sum_eq`), and an exact time-dependent dimer-forming solution witness
  (`exists_nondegenerate_isSolution`).
* [`Papers/arxiv_2607_26167/WeakFormulation.lean`](Papers/arxiv_2607_26167/WeakFormulation.lean):
  Full infinite-series weak formulation for bounded test sequences (Lemma 2.1, `weak_formulation`)
  under local time integrability of the triangular flux majorant (`IntegrableWeightedFlux`), plus a
  counterexample (`not_summable_triangular_flux_of_finiteMass`) showing that $M_1^{\mathrm{in}} < \infty$
  alone does not imply convergence of the double series.
* [`Papers/arxiv_2607_26167/Gelation.lean`](Papers/arxiv_2607_26167/Gelation.lean): Non-increase of
  total mass $M_1(t) \le M_1^{\mathrm{in}}$ (Proposition 3.1, `totalMass_le_initial`), block
  intensity $\Delta(a)$, block occupation $\Pi_t(a)$, key energy estimate
  $\int_0^t \Delta(a)[\Pi_s(a)]^2\,ds \le 2 M_1^{\mathrm{in}}$, and finite-time gelation with
  explicit upper bound on $T_{\mathrm{gel}}$ (Theorem 3.1, `finite_time_gelation_and_bound`).
* [`Papers/arxiv_2607_26167/Kernels.lean`](Papers/arxiv_2607_26167/Kernels.lean): Explicit
  block-intensity and gelation-time upper bounds for Example 3.1 (1)–(5) (including the boundary
  case $\gamma = 1, \varepsilon > 2$), factorized and perturbed factorized kernels with threshold
  equivalence and power-law bound (Proposition 3.2), symmetric polynomial kernels with threshold
  equivalence and the multiplicative kernel $\Lambda_{i,j} = ij$ (Proposition 3.3), initial-data
  monotonicity of the $T_{\mathrm{gel}}$ upper bound, and counterexamples at $a_0 = 1$ for the
  omitted $a = a_0$ boundary term.
* [`Papers/arxiv_2607_26167/Criticality.lean`](Papers/arxiv_2607_26167/Criticality.lean):
  Finite-time gelation in the supercritical logarithmic regime
  $\Lambda_{i,j} \ge C(i + j)\log^\alpha(e + i \wedge j)$ for all $\alpha > 1$ (Proposition 4.1,
  `critical_log_gelation`), discrete Jensen inequality for $x \mapsto x \log(e + x)$, and global
  mass conservation $M_1(t) = M_1^{\mathrm{in}}$ for
  $\Lambda_{i,j} \le C_1(i + j)\log(e + i \wedge j)$ when $M_1^{\mathrm{in}} + M_2^{\mathrm{in}}
  < \infty$ (Proposition 4.2, `critical_log_mass_conservation`).
* [`Papers/arxiv_2607_26167/Positivity.lean`](Papers/arxiv_2607_26167/Positivity.lean):
  Variation-of-constants formula $\omega_i(t) E_i(t) = \omega_i^{\mathrm{in}} + \int_0^t E_i(s) R_i(s)\,ds$,
  sequential gain equivalence $R_i(t) > 0 \iff \omega_{i-1}(t) > 0$, monotonicity of the positivity
  set $\mathcal{J}(t)$ (Lemma 5.1), vanishing below $p^* = \min P$ (Lemma 5.2), propagation to all
  $i \ge p^*$ for $t > 0$ (Lemma 5.3), the half-line characterization
  $\mathcal{J}(t) = \{i \in \mathbb{N}_+ \mid i \ge p^*\}$ (Theorem 5.1), and a counterexample
  (`not_summable_totalLossRate_of_def21`) showing Definition 2.1 alone does not guarantee
  convergence or local integrability of the unweighted loss rate $\varphi_1$.
* `## Formalization Notes`: Mathematical discrepancies and modeling details in the source preprint
  regarding the Lemma 2.1 flux integrability hypothesis, the omitted $a = a_0$ boundary term in
  Section 3 integral comparisons, the Section 5 local integrability hypothesis for $\varphi_i$, and
  the `IsSolution.summable_frag` field in `Basic.lean`.

## Scope & Verification

Every numbered definition, lemma, proposition, theorem, remark, and example in `MA-DOHS-25JUL26.tex`
(`arXiv:2607.26167v1`) is formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero extra axioms. Where the source preprint omits a needed
integrability hypothesis (Lemma 2.1, Section 5) or an $a = a_0$ boundary term in integral
comparisons (Section 3), both compiling counterexamples and the amended theorems are formalized
and documented in `## Formalization Notes`.

## Formalization Notes

The notes below record mathematical discrepancies and formalization choices identified in the
compiled LaTeX source `MA-DOHS-25JUL26.tex` (*Gelation and Positivity of Solutions to the
Discrete Oort--Hulst--Safronov Coagulation Equation*, Mashkoor Ali, `arXiv:2607.26167v1`, dated
2026-07-28) during Lean 4 formalization, together with compiling counterexamples and repaired
statements.

---

### 1. Integrability Condition in Lemma 2.1 (Equation (2.1))

#### Location in source
Section 2, Definition 2.1 and Lemma 2.1 (equation (2.1)).

#### Issue
Lemma 2.1 states that for any solution $(\omega_i(t))_{i \ge 1,\, t \ge 0}$ in the sense of
Definition 2.1 and any bounded sequence $(\psi_i)_{i \ge 1}$ of real numbers,
$$
  \sum_{i=1}^\infty \psi_i\,\omega_i(t)
  = \sum_{i=1}^\infty \psi_i\,\omega_i^{\mathrm{in}}
  + \int_0^t \sum_{\substack{i, j \ge 1 \\ i \ge j}}
    \Phi_\psi(i, j)\,\Lambda_{i, j}\,\omega_i(s)\,\omega_j(s)\,ds.
$$
Definition 2.1 only requires coordinatewise local integrability
$$
  \int_0^T \left[\omega_i(s)\sum_{j=1}^i j\,\Lambda_{i,j}\,\omega_j(s)
    + \omega_i(s)\sum_{j=i}^\infty \Lambda_{i,j}\,\omega_j(s)\right] ds < \infty
$$
for each fixed $i \ge 1$. Even under the additional hypothesis of finite initial mass
$M_1^{\mathrm{in}} = \sum_{i=1}^\infty i\,\omega_i^{\mathrm{in}} < \infty$, the triangular double
series inside the integral need not converge for general bounded test sequences $(\psi_i)$ (for
instance, alternating weights $\psi_i = (-1)^i$).

#### Counterexample (`Papers/arxiv_2607_26167/WeakFormulation.lean`)
Take the multiplicative kernel $\Lambda_{i,j} = ij$ and initial distribution
$\omega_i^{\mathrm{in}} = i^{-5/2}$. Then
$$
  M_1^{\mathrm{in}} = \sum_{i=1}^\infty i \cdot i^{-5/2} = \sum_{i=1}^\infty i^{-3/2} < \infty,
$$
whereas the triangular flux majorant at $t = 0$ diverges:
$$
  \sum_{\substack{i, j \ge 1 \\ i \ge j}} i\,\Lambda_{i,j}\,\omega_i^{\mathrm{in}}\,\omega_j^{\mathrm{in}}
  \ge \sum_{i=1}^\infty i \cdot i^2 \cdot i^{-5/2} \cdot 1^{-5/2}
  = \sum_{i=1}^\infty i^{-1/2} = +\infty.
$$
This is formalized in `Papers.arxiv_2607_26167.not_summable_triangular_flux_of_finiteMass`.

#### Formalization
* For arbitrary $N \in \mathbb{N}_+$ and arbitrary test sequences $(\psi_i)$, the finite-truncation
  identity `IsSolution.partial_sum_eq` (`Papers/arxiv_2607_26167/Basic.lean`) holds unconditionally
  under `IsSolution` and suffices for all eventually constant test sequences used in Sections 3
  and 4.
* For general bounded test sequences $(\psi_i)$, `weak_formulation`
  (`Papers/arxiv_2607_26167/WeakFormulation.lean`) assumes `IntegrableWeightedFlux Λ ω t`, i.e.,
  that the triangular flux majorant
  $\sum_{i \ge j \ge 1} i\,\Lambda_{i,j}\,\omega_i(s)\,\omega_j(s)$ converges pointwise and is
  integrable on $[0, t]$.

---

### 2. Omitted $a = a_0$ Boundary Term in Integral Upper Bounds for $\ell$ (Section 3)

#### Location in source
Section 3:
* Example 3.1, items (1)–(5);
* Proposition 3.2, equation (3.13);
* Proposition 3.3, equation (3.14);
* Multiplicative-kernel specialization, equation (3.15).

#### Issue
To upper-bound $\ell = \sum_{a = a_0}^\infty [\Delta(a)]^{-1/2}$ for a decreasing function $f(x) > 0$,
the paper compares the full series starting at $a = a_0$ directly with the improper integral
$\int_{a_0}^\infty f(x)\,dx$:
$$
  \sum_{a = a_0}^\infty f(a) \le \int_{a_0}^\infty f(x)\,dx.
$$
For a positive decreasing function $f : [a_0, \infty) \to (0, \infty)$, the integral
$\int_{a_0}^\infty f(x)\,dx$ bounds the tail $\sum_{a = a_0 + 1}^\infty f(a)$, so the valid
comparison starting at $a = a_0$ is
$$
  \sum_{a = a_0}^\infty f(a) \le f(a_0) + \int_{a_0}^\infty f(x)\,dx.
$$
Omitting the $a = a_0$ boundary term $f(a_0)$ fails for small $a_0$ (notably at $a_0 = 1$).

#### Counterexamples (`Papers/arxiv_2607_26167/Kernels.lean`)
1. **Multiplicative kernel (equation (3.15), $a_0 = 1$, $r = 2$)**: For $\Lambda_{i,j} = ij$,
   $\Delta(a) = a \cdot a^2 = a^3$, so at $a_0 = 1$,
   $$
     \ell = \sum_{a=1}^\infty a^{-3/2} = \zeta(3/2) > 2.61 > \sqrt{2},
   $$
   contradicting $\ell \le \sqrt{2}$ in equation (3.15) (formalized in
   `Papers.arxiv_2607_26167.mult_kernel_ell_gt_sqrt_two`).
2. **Power-law kernel (Example 3.1 (1), $\gamma = 3$, $C_0 = 1$, $a_0 = 1$)**: Here $\Delta(a) = a^4$,
   so
   $$
     \ell = \sum_{a=1}^\infty a^{-2} = \frac{\pi^2}{6} \approx 1.6449 > 1,
   $$
   contradicting $\ell \le \frac{2 C_0^{-1/2} a_0^{(1-\gamma)/2}}{\gamma - 1} = 1$ (formalized in
   `Papers.arxiv_2607_26167.power_kernel_ell_gt_one`).

#### Formalization
In `Papers/arxiv_2607_26167/Kernels.lean`, we prove the sharp decreasing-function integral
comparison `sum_pnat_ge_le_add_integral` ($\sum_{a = a_0}^\infty f(a) \le f(a_0) +
\int_{a_0}^\infty f(x)\,dx$) together with its power-law (`tsum_pnat_rpow_inv_le`) and logarithmic
(`tsum_pnat_inv_mul_log_rpow_le`) specializations, and derive the repaired explicit upper bounds on
$\ell$ and $T_{\mathrm{gel}}$ (including the $a = a_0$ boundary term) across:
* Example 3.1 (1)–(5): `example_power_lower_gelation`, `example_power_ratio_gelation`,
  `example_truncated_ratio_gelation`, `example_log_ratio_gelation`, and
  `example_mixed_poly_log_gelation` (including the boundary case $\gamma = 1, \varepsilon > 2$);
* Proposition 3.2: `factorized_kernel_summable_iff`, `factorized_kernel_gelation`, and
  `factorized_kernel_power_law_gelation`;
* Proposition 3.3: `polynomial_kernel_summable_iff`, `polynomial_kernel_gelation`, and
  `multiplicative_kernel_gelation` (for $\Lambda_{i,j} = ij$ at $a_0 = 1, r = 2$, yielding
  $\ell \le 1 + 2 = 3$ and $T_{\mathrm{gel}} \le 72\,M_1^{\mathrm{in}} / \mu_0^2$).

---

### 3. Local Integrability of Total Loss Rate $\varphi_i$ in Section 5

#### Location in source
Section 5:
* Integrating factor $E_i(t) := \exp\!\bigl(\int_0^t \varphi_i(s)\,ds\bigr)$ (using $\varphi_i$
  from equation (5.2));
* Variation-of-constants identity (equation (5.3));
* Lemma 5.1, Lemma 5.3, and Theorem 5.1.

#### Issue
In Section 5, the source defines $E_i(t) := \exp\!\bigl(\int_0^t \varphi_i(s)\,ds\bigr)$ with
$\varphi_i(s) = \sum_{j=1}^i j\,\Lambda_{i,j}\,\omega_j(s) + \sum_{j=i}^\infty \Lambda_{i,j}\,\omega_j(s)$
(equation (5.2)) and states that $E_i(t) < \infty$ for all finite $t$ by Definition 2.1. However,
Definition 2.1 only assumes coordinatewise local integrability of the weighted loss terms
$$
  \int_0^T \omega_i(s)\,\varphi_i(s)\,ds
  = \int_0^T \left[\omega_i(s)\sum_{j=1}^i j\,\Lambda_{i,j}\,\omega_j(s)
    + \omega_i(s)\sum_{j=i}^\infty \Lambda_{i,j}\,\omega_j(s)\right] ds < \infty,
$$
which carries the factor $\omega_i(s)$ in front. Whenever $\omega_i(s) = 0$ on a positive-measure
time set (for instance, for $i < p^*$ in Lemma 5.2, or near $s = 0$ when $\omega_i^{\mathrm{in}} = 0$),
the product $\omega_i(s)\,\varphi_i(s) = 0$ places no constraint on $\varphi_i(s)$, so
$\varphi_i(s)$ need not even be finite, let alone integrable on $[0, T]$.

#### Counterexample (`Papers/arxiv_2607_26167/Positivity.lean`)
Define the symmetric nonnegative kernel $\Lambda_{1,j} = \Lambda_{j,1} = 2^j$ for $j \ge 2$ and
$\Lambda_{i,j} = 0$ otherwise, together with the stationary monomer-free profile
$\omega_1(t) \equiv 0$ and $\omega_j(t) \equiv 2^{-j}$ for $j \ge 2$. Then
$M_1^{\mathrm{in}} = \sum_{j=2}^\infty j\,2^{-j} < \infty$, every loss term
$\omega_i(s)\,\varphi_i(s) \equiv 0$ and gain term $R_i(s) \equiv 0$ vanishes identically, and
$\partial_t \omega_i(t) = 0$ matches the discrete OHS right-hand side for all $i \ge 1$ and $t \ge 0$,
yet
$$
  \varphi_1(t) = \sum_{j=1}^\infty \Lambda_{1,j}\,\omega_j(t) = \sum_{j=2}^\infty 1 = +\infty
$$
for all $t \ge 0$. This is formalized in
`Papers.arxiv_2607_26167.not_summable_totalLossRate_of_def21`.

#### Formalization
In `Papers/arxiv_2607_26167/Positivity.lean`, `variation_of_constants` assumes local integrability
`IntegrableOn (totalLossRate Λ ω i) (Set.Icc 0 t)` of $\varphi_i$ on $[0, t]$, and
`positivitySet_mono` (Lemma 5.1), `pos_of_ge_minInitialClusterSize` (Lemma 5.3),
`positivitySet_eq_Ici`, and `positivitySet_infinite` (Theorem 5.1) assume
`∀ (i : ℕ+) (T : ℝ), 0 ≤ T → IntegrableOn (totalLossRate Λ ω i) (Set.Icc 0 T)`. Lemma 5.2
(`eq_zero_of_lt_minInitialClusterSize`) requires no extra integrability hypothesis because it is
proved directly from the integral form of Definition 2.1 (`IsSolution.eq_initial_add_integral`).

---

### 4. Pointwise Fragmentation-Tail Summability in `IsSolution` (Definition 2.1)

#### Location in source and formalization
Section 2, Definition 2.1; `IsSolution.summable_frag` in `Papers/arxiv_2607_26167/Basic.lean`.

#### Note
In `Papers/arxiv_2607_26167/Basic.lean`, the solution predicate `IsSolution` includes the field
`summable_frag`:
```lean
summable_frag : ∀ (i : ℕ+) (t : ℝ), 0 ≤ t →
  Summable (fun j : ℕ+ ↦ if i ≤ j then Λ i j * ω j t else 0)
```
Whereas Definition 2.1 in the source paper only requires local integrability of the weighted
fragmentation loss $\omega_i(s) \sum_{j=i}^\infty \Lambda_{i,j}\,\omega_j(s)$ (carrying the
factor $\omega_i(s)$ in front), `IsSolution.summable_frag` additionally requires pointwise
summability of the unweighted tail $\sum_{j=i}^\infty \Lambda_{i,j}\,\omega_j(t)$ for all
$t \ge 0$. On the zero set $\{t \ge 0 : \omega_i(t) = 0\}$, this strengthens Definition 2.1 so that
the infinite sums in `fragLossSum` and `totalLossRate` converge pointwise for every $i \in \mathbb{N}_+$
and $t \ge 0$. Note that the counterexample `not_summable_totalLossRate_of_def21` in
`Papers/arxiv_2607_26167/Positivity.lean` is stated directly in terms of the Definition 2.1
conditions (without assuming `IsSolution.summable_frag`).

## Source & Attribution

* **Title**: *Gelation and Positivity of Solutions to the Discrete Oort--Hulst--Safronov
  Coagulation Equation*
* **Author(s)**: Mashkoor Ali
* **Copyright**: Copyright © 2026 Mashkoor Ali (retained under CC BY 4.0).
* **Source**: <https://arxiv.org/abs/2607.26167> (`arXiv:2607.26167v1`, submitted 2026-07-28);
  arXiv math.CA (2026)
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`)
  (<https://creativecommons.org/licenses/by/4.0/>, legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
* **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
* **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint.
* **Non-Endorsement Notice**: Mashkoor Ali has not reviewed or endorsed this formalization, and no
  endorsement by or affiliation with the original author or copyright holder is implied.
