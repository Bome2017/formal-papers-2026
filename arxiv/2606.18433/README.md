# Formalization of *On a class of Reflected Mean-Field Stochastic Differential Equations with jumps* (`arXiv:2606.18433`)

Lean 4 formalization under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) of Mohammed Elhachemy, *"On a class of Reflected Mean-Field Stochastic Differential Equations with jumps"*, `arXiv:2606.18433` (`MF_SDEJ_280626.tex`).

**Scope and Case-2 Status**: All Section 2 definitions, standing hypotheses $(\mathcal{H}.1)$–$(\mathcal{H}.4)$, compensated Poisson $L^2$ stochastic calculus, Remark 2.1 (Eq. (2.1)), canonical filtered probability space (`CanonicalOmega`), and standing non-vacuity witnesses are formalized constructively under standard Lean axioms. Every key compiled theorem/proposition that fails under all standing hypotheses (Theorem 3.1, Theorem 4.1 parts `(i)`–`(iv)`, Proposition 5.1, Section 5 Eq. (5.2) at line 396, and Proposition 5.2) is refuted under standard Lean axioms with standing-hypothesis non-vacuity witnesses; strictly dependent downstream Theorem 4.1 part `(v)`, Eq. (5.1) (and dependent proof-internal equations) are omitted and logged below and in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *On a class of Reflected Mean-Field Stochastic Differential Equations with jumps*
- **Author(s)**: Mohammed Elhachemy
- **Copyright**: Copyright © 2026 Mohammed Elhachemy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.18433v1 (`arXiv:2606.18433v1`); arXiv math.PR (2026-06-28)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Sound Results Formalized (Standard Lean Axioms)

| Paper item (`MF_SDEJ_280626.tex`) | Module | Main Lean declarations |
| :--- | :--- | :--- |
| Sec 2 (L110–164), Eq. (1.2) (L90–98), Eq. (5.2) (L387–395), Eq. (5.3) (L401–418) | `Defs.lean` | `IsLevyIntensity`, `IsRichInitSubSigma`, `IsReflectedMFSDEFrame`, `partialExpectation`, `IsCompensatedPoissonIntegral`, `IsVecCompensatedPoissonIntegral`, `IsSmoothDefiningDomain`, `SatisfiesBoundaryCond`, `SatisfiesConvexBoundaryCond`, `SatisfiesCoeffH1`–`SatisfiesCoeffH4`, `IsCadlagReflectedMFSDEJumpSolution`, `IsContReflectedMFSDEJumpSolution`, `IsDecoupledReflectedSDESolution`, `SolvesNeumannIPDE` |
| Sec 2 Remark 2.1 (Eq. (2.1), L135–143) | `BoundaryGeometry.lean` | `exists_satisfiesBoundaryCond_of_isSmoothDefiningDomain`, `satisfiesConvexBoundaryCond_of_convex`, `isSmoothDefiningDomain_ball`, `satisfiesConvexBoundaryCond_ball`, `isSmoothDefiningDomain_annulus`, `satisfiesBoundaryCond_annulus` |
| Sec 2 compensated Poisson $L^2(\mathbb{P})$ calculus (`\tilde{N}(dr, de)`) | `PoissonIncrements.lean`, `PoissonIsometry.lean`, `PoissonCalculus.lean`, `PoissonDyadicApprox.lean` | `memLp_simplePoissonGain`, `martingale_simplePoissonGain`, `eLpNorm_simplePoissonGain_eq`, `IsCompensatedPoissonIntegral.ae_eq_of`, `IsCompensatedPoissonIntegral.of_seq`, `finitePoissonIntegral`, `isCompensatedPoissonIntegral_of_finiteMeasure`, `isVecCompensatedPoissonIntegral_const_finite`, `exists_seq_simplePoissonGain_tendsto_IN`, `tendsto_dyadic_riemann_leftLim` |
| Sec 2 canonical space, rich $\mathcal{F}_0$, and non-vacuity | `Frame.lean` | `CanonicalOmega`, `canonicalMeasure`, `canonicalInitSigma`, `canonicalBrownian`, `canonicalPoisson`, `canonicalFiltration`, `isReflectedMFSDEFrame_canonical`, `exists_nonempty_standing_hypotheses` |

## Refuted Key Results

All refutations and joint non-vacuity witnesses hold under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`); see [Formalization Notes](#formalization-notes) for mathematical details.

- **Theorem 3.1** (`MF_SDEJ_280626.tex:175–177`, `arXiv:2606.18433`): refuted for continuous `A` by `Papers.arxiv_2606_18433.not_theorem3_1_continuous_A` and for general càdlàg `A` by `Papers.arxiv_2606_18433.not_theorem3_1_cadlag_A` (standing non-vacuity witness: `Papers.arxiv_2606_18433.exists_nonempty_theorem3_1_witnesses`; see [Formalization Notes](#formalization-notes)).
- **Theorem 4.1** (`MF_SDEJ_280626.tex:301–313`, `arXiv:2606.18433`): parts `(i)`, `(ii)`, `(iii)`, and `(iv)` refuted for genuine continuous-`A` solutions (`IsContReflectedMFSDEJumpSolution`) by `Papers.arxiv_2606_18433.not_theorem4_1_part_i`, `Papers.arxiv_2606_18433.not_theorem4_1_part_ii`, `Papers.arxiv_2606_18433.not_theorem4_1_part_iii` (via `PureJumpBallExample.lean`), `Papers.arxiv_2606_18433.not_theorem4_1_part_iv` (via `BrownianSkorokhodExample.lean`), and combined `Papers.arxiv_2606_18433.not_theorem4_1` (standing non-vacuity witness: `Papers.arxiv_2606_18433.exists_nonempty_theorem4_1_witnesses`; see [Formalization Notes](#formalization-notes)).
- **Proposition 5.1** (`MF_SDEJ_280626.tex:378–383`, `arXiv:2606.18433`): Markov identity refuted by `Papers.arxiv_2606_18433.not_sec5_prop1` (see [Formalization Notes](#formalization-notes)).
- **Section 5, Eq. (5.2) (line 396, continuous-`A` decoupled existence)** (`MF_SDEJ_280626.tex:387–396`, `arXiv:2606.18433`): refuted even for convex `G`, `SatisfiesConvexBoundaryCond`, and a continuous-`A₀` driver `(X₀, A₀) = (0, 0)` by `Papers.arxiv_2606_18433.not_sec5_decoupled_existence` (via `Papers.arxiv_2606_18433.no_cont_A_ball1_lin_3` in `LinearJumpBallExample.lean`; explicit càdlàg solution witness `Papers.arxiv_2606_18433.cadlag_ball1_drift3_jump3` in `RefutedMarkov.lean`; see [Formalization Notes](#formalization-notes)).
- **Proposition 5.2** (Eqs. (5.3)–(5.4), `MF_SDEJ_280626.tex:399–443`, `arXiv:2606.18433`): Neumann IPDE Feynman-Kac representation refuted both for deterministic coefficients with càdlàg `A` (`Papers.arxiv_2606_18433.not_sec5_prop2_cadlag_A`) and for $\omega$-dependent coefficients even with continuous `A ≡ 0` (`Papers.arxiv_2606_18433.not_sec5_prop2_omega_dependent_continuous_A`; joint continuous-`A₀` + `SolvesNeumannIPDE` non-vacuity witness: `Papers.arxiv_2606_18433.exists_nonempty_sec5_witnesses`; see [Formalization Notes](#formalization-notes)).
Downstream results not formalized (depend on refuted Theorem 3.1, `Papers.arxiv_2606_18433.not_theorem3_1_cadlag_A`, and Theorem 4.1(iv), `Papers.arxiv_2606_18433.not_theorem4_1_part_iv`): Eq. (5.1) (`MF_SDEJ_280626.tex:374–376`), Theorem 4.1 part `(v)` (`MF_SDEJ_280626.tex:310`; see [Formalization Notes](#formalization-notes)), and proof-internal equations (3.1), (3.2), (3.3), (4.1), and (5.5).

## Module Inventory

Root entry point: [Papers/arxiv-2606.18433.lean](Papers/arxiv_2606_18433/).

- `Papers/arxiv-2606.18433/Defs.lean`
- `Papers/arxiv-2606.18433/BoundaryGeometry.lean`
- `Papers/arxiv-2606.18433/PoissonIncrements.lean`
- `Papers/arxiv-2606.18433/PoissonIsometry.lean`
- `Papers/arxiv-2606.18433/PoissonCalculus.lean`
- `Papers/arxiv-2606.18433/PoissonDyadicApprox.lean`
- `Papers/arxiv-2606.18433/Frame.lean`
- `Papers/arxiv-2606.18433/RefutedTheorem3_1.lean`
- `Papers/arxiv-2606.18433/PureJumpBallExample.lean`
- `Papers/arxiv-2606.18433/BrownianSkorokhodExample.lean`
- `Papers/arxiv-2606.18433/RefutedTheorem4_1.lean`
- `Papers/arxiv-2606.18433/LinearJumpBallExample.lean`
- `Papers/arxiv-2606.18433/RefutedMarkov.lean`
- `Papers/arxiv-2606.18433/RefutedIPDE.lean`

## Formalization Notes

Source: Mohammed Elhachemy, *"On a class of Reflected Mean-Field Stochastic Differential Equations with jumps"*, `arXiv:2606.18433` (`MF_SDEJ_280626.tex`, `2026-06-28`).

All refutations and standing-hypothesis non-vacuity witnesses below are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `TauCeti`, `PaperLib`, and `Papers.arxiv_2606_18433` carriers satisfying every Section 2 assumption.

---

### 1. Theorem 3.1 (`MF_SDEJ_280626.tex:175–177`, `arXiv:2606.18433`)

### Statement discrepancies

Under all Section 2 hypotheses — filtered probability frame (`IsReflectedMFSDEFrame`), smooth $C_b^2$ defining domain (`IsSmoothDefiningDomain`), boundary inequality Eq. (2.1) (`SatisfiesBoundaryCond`), and coefficient hypotheses $(\mathcal{H}.1)$–$(\mathcal{H}.4)$ (`SatisfiesCoeffH1`–`SatisfiesCoeffH4`) — Theorem 3.1 asserts existence and uniqueness of a solution $(X, A)$ to Eq. (1.2):

1. **Non-existence for continuous $A$**: On the convex open unit ball $G = B(0, 1) \subset \mathbb{R}^2$ (Eq. (2.1) holds with any $c_0 > 0$), choosing $\mu = 0$, $\sigma = 0$, unit Dirac Lévy measure $\lambda = \delta_{e_0}$, and constant jump $\gamma \equiv 3 e_1$ satisfies $(\mathcal{H}.1)$–$(\mathcal{H}.4)$. Any continuous-$A$ solution on $[0, 1]$ must have jump discontinuities $\Delta X_\tau = 3 e_1$ at jump times of the Poisson random measure while staying in $\overline{B(0, 1)}$ of diameter $2$, a contradiction.
2. **Non-existence even for general càdlàg $A$**: Hypothesis $(\mathcal{H}.4)$ requires only linear growth $|\gamma(t, x', x, e)| \le C(1 + |x| + |x'| + |e|)$, whereas a Lévy intensity measure $\lambda$ on $E = \mathbb{R}^k \setminus \{0\}$ only satisfies $\int_E (1 \wedge |e|^2)\,\lambda(de) < \infty$ (with no first- or second-moment condition for large $|e|$). Taking $\lambda = \sum_{n=0}^{\infty} (n+1)^{-2} \delta_{n+1}$ on $E = \mathbb{R}^1 \setminus \{0\}$ and $\gamma(t, x', x, e) = e_1 \cdot e_1^{\mathrm{coord}}$ satisfies $(\mathcal{H}.1)$–$(\mathcal{H}.4)$, yet $\int_E |\gamma|^2\,d\lambda = \sum_{n=0}^{\infty} 1 = \infty$, so the $L^2(\mathbb{P})$ compensated Poisson stochastic integral in Eq. (1.2) is undefined.

### Lean refutations and non-vacuity witness

* `Papers.arxiv_2606_18433.not_theorem3_1_continuous_A` (refutes continuous-$A$ existence)
* `Papers.arxiv_2606_18433.not_theorem3_1_cadlag_A` (refutes general càdlàg-$A$ existence)
* `Papers.arxiv_2606_18433.exists_nonempty_theorem3_1_witnesses` (joint non-vacuity witness for all standing hypotheses)

---

### 2. Theorem 4.1 (`MF_SDEJ_280626.tex:301–313`, `arXiv:2606.18433`)

### Statement discrepancies

Theorem 4.1 asserts conditional moment and exponential estimates for solutions $(X^{t,\zeta}, A^{t,\zeta})$ under $(\mathcal{H}.1)$–$(\mathcal{H}.4)$ (and convexity of $G$ for parts `(iii)`–`(v)`):

1. **Part `(i)` (`MF_SDEJ_280626.tex:303`)**: Claims $\mathbb{E}[\sup_{s \in [t, T]} |X_s^{t,\zeta} - X_s^{t,\zeta'}|^4 \mid \mathcal{F}_t] \le C|\zeta - \zeta'|^4$. Because the drift $\mathbb{E}'[\mu(r, (X_r^{t,\zeta})', X_r^{t,\zeta})]$ averages over the full distribution of $\zeta$, taking convex $G = B(0, 3) \subset \mathbb{R}^2$, $\mu(\cdot, x', x) = x'$, $\sigma = 0$, $\gamma = 0$, $A = A' = 0$, $\zeta = \mathbf{1}_{E^c} e_1$ (with $E \in \mathcal{F}_0$ and $\mathbb{P}(E) = 1/2$), and $\zeta' = 0$ gives $\zeta = \zeta'$ on $E$, while $X_1^{0,\zeta} - X_1^{0,\zeta'} = \frac{e - 1}{2} e_1 \neq 0$ everywhere, violating the bound on $E$.
2. **Part `(ii)` (`MF_SDEJ_280626.tex:304`)**: Claims $\mathbb{E}[\sup_{s \in [t, T]} |A_s^{t,\zeta} - A_s^{t',\zeta'}|^4 \mid \mathcal{F}_t] \le C|\zeta - \zeta'|^4$ (note also the print typo $t'$ alongside $\zeta' \in \mathbb{L}^2(\mathcal{F}_t)$). Even with $t' = t$, convex $G = B(0, 1)$, and continuous $A, A'$, choosing $\mu(\cdot, x', x) = x'$, $\sigma = 0$, $\gamma = 0$, $\zeta = (\mathbf{1}_E - \mathbf{1}_{E^c}) e_1$, and $\zeta' \equiv e_1$ yields continuous solutions with $A \equiv 0$ and $A'_s = s$, while $\zeta = \zeta'$ on $E$.
3. **Part `(iii)` (`MF_SDEJ_280626.tex:306, 308`)**: Claims $\mathbb{E}[\sup_{s \in [t, t+\theta]} |X_s^{t,\zeta} - \zeta|^2 \mid \mathcal{F}_t] \le C\theta^2$ a.s. for $0 \le \theta \le T - t$, whereas line 355 in the paper's proof derives only $O(\theta)$. Even for a genuine continuous-$A$ solution (`A ≡ 0`) on convex $G = B(0, 1) \subset \mathbb{R}^2$ with $\zeta = 0$, $\mu = \gamma = \frac{1}{2}(e_1 - x)$, $\sigma = 0$, and $\lambda = \delta_{e_0}$, the pure-jump solution $X_s = (1 - 2^{-N_s}) e_1$ satisfies $\mathbb{E}[\sup_{s \in [0, \theta]} |X_s|^2 \mid \mathcal{F}_0] \ge \frac{1}{4}(1 - e^{-\theta}) \ge \frac{\theta}{8}$ (`PureJumpBallExample.lean`), contradicting $C\theta^2$ as $\theta \downarrow 0$.
4. **Part `(iv)` (`MF_SDEJ_280626.tex:306, 309`)**: Claims $\mathbb{E}[|A_{t+\theta}^{t,\zeta}|^2 \mid \mathcal{F}_t] \le C\theta^2$ a.s. for $0 \le \theta \le T - t$, whereas line 367 in the paper's proof derives only $O(\theta)$. Even for a genuine continuous-$A$ solution on convex $G = B(0, 1) \subset \mathbb{R}^1$ with $\zeta = e_1 \in \partial B(0, 1)$, $\mu = 0$, $\gamma = 0$, $\lambda = \delta_{e_0}$, and bounded adapted diffusion $\sigma_r = (2 - 8 \sup_{u \le r} |W_u|)_+ \wedge 1$, the reflected Skorokhod solution $(X_s, A_s)$ (`BrownianSkorokhodExample.lean`) satisfies $\mathbb{E}[A_\theta^2 \mid \mathcal{F}_0] \ge \frac{\theta}{4}$ for small $\theta > 0$, contradicting $C\theta^2$ as $\theta \downarrow 0$.
5. **Note on part `(v)` (`MF_SDEJ_280626.tex:306, 310, 369`)**: Presumes the solution from refuted Theorem 3.1 and asserts $\mathbb{E}[e^{\mu A_s^{t,\zeta}} \mid \mathcal{F}_t] \le C(\mu, s)$ at line 369 solely as *"Is a direct consequence of (iv)"* (which is also false, as second-moment bounds do not imply exponential integrability); omitted as strictly downstream of refuted Theorem 3.1 and Theorem 4.1`(iv)`.

### Lean refutations and non-vacuity witness

* `Papers.arxiv_2606_18433.not_theorem4_1_part_i`
* `Papers.arxiv_2606_18433.not_theorem4_1_part_ii`
* `Papers.arxiv_2606_18433.not_theorem4_1_part_iii` (via `pureJumpBall_isContSolution` and `pureJumpBall_not_theta_sq` in `PureJumpBallExample.lean`)
* `Papers.arxiv_2606_18433.not_theorem4_1_part_iv` (via `brownianSkorokhod_isContSolution` and `brownianSkorokhod_not_theta_sq` in `BrownianSkorokhodExample.lean`)
* `Papers.arxiv_2606_18433.not_theorem4_1`
* `Papers.arxiv_2606_18433.exists_nonempty_theorem4_1_witnesses`

---

### 3. Proposition 5.1 (Markov Property Identity, `MF_SDEJ_280626.tex:378–383`, `arXiv:2606.18433`)

### Statement discrepancy

Proposition 5.1 states $\mathbb{E}(g(X_s^{t,\zeta}) \mid \mathcal{F}_t) = \mathbb{E}(g(X_s^{s, X_s^{t,\zeta}}))$ for $0 \le t \le s \le T$, equating an $\mathcal{F}_t$-conditional expectation to an unconditional expectation. Taking $G = B(0, 2)$, $\mu = 0$, $\sigma = 0$, $\gamma = 0$, $t = 0$, $s = 1 = T$, $\zeta = \mathbf{1}_E e_1$ ($\mathbb{P}(E) = 1/2$), and $g(x) = \min(1, |x|)$ yields $X \equiv Y \equiv \zeta$, so the left-hand side is $\mathbf{1}_E$ while the right-hand side is the constant $1/2$.

### Lean refutation

* `Papers.arxiv_2606_18433.not_sec5_prop1`

---

### 4. Section 5, Eq. (5.2) (Line 396, Continuous-$A$ Decoupled Existence, `MF_SDEJ_280626.tex:387–396`, `arXiv:2606.18433`)

### Statement discrepancy

Line 396 invokes Theorem 3.1 to obtain $X^{0, x_0}$ and asserts that Eq. (5.2) then yields a solution $(X^{t,\zeta}, A^{t,\zeta})$ with **continuous** increasing process $A^{t,\zeta}$. Even on convex $G = B(0, 1) \subset \mathbb{R}^2$ (`SatisfiesConvexBoundaryCond`) with the valid **continuous-$A_0$** solution $(X_0 \equiv 0, A_0 \equiv 0)$ of Eq. (1.2) starting at $x_0 = 0$, choosing $\mu(r, x', x) = 3(x - x')$, $\sigma = 0$, $\gamma(r, x', x, e) = 3(x - x')$, and $\lambda = \delta_{e_0}$ satisfies $(\mathcal{H}.1)$–$(\mathcal{H}.4)$, yet Eq. (5.2) starting from $\zeta = \frac{4}{5} e_1 \in B(0, 1)$ admits no continuous-$A$ solution: before the first Poisson jump $X_s$ stays at $\frac{4}{5} e_1$, and across the jump time the compensated jump $\frac{12}{5} e_1$ exceeds $\mathrm{diam}(\overline{B(0,1)}) = 2$ and cannot be offset by a uniformly continuous $A$.

### Lean refutations

* `Papers.arxiv_2606_18433.no_cont_A_ball1_lin_3` (`LinearJumpBallExample.lean`)
* `Papers.arxiv_2606_18433.not_sec5_decoupled_existence` (`RefutedMarkov.lean`)
* `Papers.arxiv_2606_18433.cadlag_ball1_drift3_jump3` (explicit càdlàg solution witness on $B(0, 1)$ used in Proposition 5.2)

---

### 5. Proposition 5.2 (Neumann IPDE Representation, Eqs. (5.3)–(5.4), `MF_SDEJ_280626.tex:399–443`, `arXiv:2606.18433`)

### Statement discrepancies

Proposition 5.2 claims $v(t, x) = \mathbb{E}[f(X_T^{t,x}) \mid \mathcal{F}_t]$ whenever $v \in C_b^{1,2}$ solves Eq. (5.3) on $[0, T) \times G$ with terminal data $v(T, x) = f(x)$ on $\overline{G}$ and Neumann boundary condition on $[0, T) \times \partial G$:

1. **Exterior nonlocal jump values (`càdlàg` $A$)**: The terminal and boundary conditions of Eq. (5.3) constrain $v$ only on $\overline{G}$, while the nonlocal jump operator $\mathcal{S}v(t, x)$ evaluates $v(t, x + \mathbb{E}[\gamma])$ outside $\overline{G}$. Adding a smooth bump supported near $3 e_1$ (for $G = B(0, 1)$ and $\mu = \gamma = 3e_1$) gives a $C_b^{1,2}$ solution $v$ to Eq. (5.3) with terminal data $f \equiv 0$ and $v(0, e_1) = 1 \neq 0 = \mathbb{E}[f(X_1^{0, e_1}) \mid \mathcal{F}_0]$.
2. **$\omega$-dependent coefficients (even for continuous $A \equiv 0$)**: Assumptions $(\mathcal{H}.1)$–$(\mathcal{H}.4)$ allow $\mu$ to depend on $\bar{\Omega} = \Omega \times \Omega$. Choosing $\mu((\omega', \omega), \cdot) = \mathbf{1}_{E^c}(\omega) e_1$, $\sigma = 0$, $\gamma = 0$ on $G = B(0, 2)$ gives a continuous-$A$ solution (`A ≡ 0`) $X_s^{0,0}(\omega) = \mathbf{1}_{E^c}(\omega) \min(1, s) e_1$. The averaged operator $\mathcal{L}$ in Eq. (5.3) integrates over $\Omega \times \Omega$ with respect to $\mathbb{P} \otimes \mathbb{P}$, so Eq. (5.3) admits a bounded smooth solution $v$ with deterministic $v(0, 0)$, whereas $\mathbb{E}[f(X_1^{0,0}) \mid \mathcal{F}_0] = \mathbf{1}_E$ for $f$ supported near $0$.

### Lean refutations and non-vacuity witness

* `Papers.arxiv_2606_18433.not_sec5_prop2_cadlag_A`
* `Papers.arxiv_2606_18433.not_sec5_prop2_omega_dependent_continuous_A`
* `Papers.arxiv_2606_18433.exists_nonempty_sec5_witnesses` (jointly inhabits `IsContReflectedMFSDEJumpSolution`, `IsDecoupledReflectedSDESolution`, and `SolvesNeumannIPDE`)

---

### 6. Dependent Flow Identity (Eq. (5.1), `MF_SDEJ_280626.tex:374–376`, `arXiv:2606.18433`)

Eq. (5.1) states pathwise uniqueness / the flow identity $X_r^{s, X_s^{t,\zeta}} = X_r^{t,\zeta}$ explicitly *"due to the uniqueness of the solution of Eq. (1.2)"* (line 373), which depends strictly on the refuted uniqueness claim in Theorem 3.1 and is omitted from formalization.
