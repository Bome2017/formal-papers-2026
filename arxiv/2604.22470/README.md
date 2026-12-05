# Formalization of `arXiv:2604.22470`

**Title:** Error of discretization of Caputo fractional derivative in weighted spaces  
**Authors:** Łukasz Płociniczak, Hubert Woszczek  
**Preprint:** `arXiv:2604.22470v1` (<https://arxiv.org/abs/2604.22470>, `math.NA`, 24 April 2026)  
**Axiom Footprint:** Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)

## Overview

This directory formalizes all mathematical definitions, propositions, theorems, and corollaries of Płociniczak and Woszczek (`arXiv:2604.22470v1`) on the L1 discretization of the Caputo fractional derivative $D_{0^+}^\alpha$ ($0 < \alpha < 1$) in weighted Sobolev spaces $W^{2,p}_\omega(0, T)$ ($1 < p < \infty$) with Muckenhoupt $A_p(0, T)$ weights.

### Reusable Harmonic Analysis & Fractional Calculus Extensions (`PaperLib`)

* [`PaperLib/Analysis/HarmonicAnalysis/MuckenhouptWeight/IntervalFractional.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/HarmonicAnalysis/MuckenhouptWeight/IntervalFractional.lean): characterizes restricted interval Muckenhoupt weights $A_p(0, T)$ via zero-extension / periodic extension to $A_p(\mathbb{R})$, proves pointwise domination of the Riemann–Liouville fractional integral $I_{0^+}^\beta$ ($0 < \beta < 1$) by the uncentered Hardy–Littlewood maximal function on $(0, T)$, deduces weighted $L^p_\omega(0, T)$ boundedness of $I_{0^+}^\beta$ for $\omega \in A_p(0, T)$, and verifies $A_p(0, T)$ membership for Jacobi weights $t^\mu (T - t)^\gamma$ ($-1 < \mu, \gamma < p - 1$) and logarithmic weights $(\ln(\mathrm{e} T / t))^{-\mu}$ ($\mu > 0$).

### Paper Modules (`namespace Papers.arxiv_2604_22470`)

* [`Papers/arxiv-2604.22470.lean`](Papers/arxiv_2604_22470/): root export module re-exporting all paper modules.
* [`Papers/arxiv-2604.22470/Defs.lean`](Papers/arxiv_2604_22470/Defs.lean): weighted Lebesgue spaces $L^p_\omega(0, T)$ (`MemWeightedLp`, `weightedLpNorm`, Definition 1), weighted Sobolev spaces $W^{m,p}_\omega(0, T)$ defined via weak derivatives (`MemWeightedSobolev`, `weightedSobolevNorm`, `weightedSobolevSeminorm2`, Definition 2), interval Muckenhoupt weights $A_p(0, T)$ (`IsIntervalMuckenhouptWeight`, Definition 3), uniform meshes `gridPoint`, L1 quadrature weights `l1Weight`, the L1 discretization operator `l1Scheme`, cell dual weight norms `cellDualWeightNorm`, the weight modulus $\Lambda(\omega, \tau)$ (`weightModulus`), and the truncation error $R_n(y) = |D^\alpha y(t_n) - \delta_\tau^\alpha y(t_n)|$ (`truncationError`).
* [`Papers/arxiv-2604.22470/TruncationError.lean`](Papers/arxiv_2604_22470/TruncationError.lean):
  * **Proposition 1** (`weightedLpNorm_caputoDeriv_le`, `caputoDeriv_memWeightedLp`, `caputoDeriv_add_ae`, `caputoDeriv_const_smul_ae`): linearity and boundedness $D^\alpha : W^{1,p}_\omega(0, T) \to L^p_\omega(0, T)$ for $\omega \in A_p(0, T)$.
  * **Theorem 1** (`l1_truncation_error_seminorm_bound`, `l1_truncation_error_bound`): weighted L1 truncation error bound $R_n(y) \le C \tau^{2 - \alpha - 1/p} \Lambda(\omega, \tau) \|y\|_{W^{2,p}_\omega(0, T)}$ for $y \in W^{2,p}_\omega(0, T)$ and $\omega \in A_p(0, T)$ (with the corrected discrete integral bound documented in `## Formalization Notes`).
* [`Papers/arxiv-2604.22470/WeightExamples.lean`](Papers/arxiv_2604_22470/WeightExamples.lean):
  * **Corollary 1** (`isIntervalMuckenhouptWeight_powerWeight`, `weightModulus_powerWeight_le`, `l1_truncation_error_powerWeight`): algebraic power weights $\omega(t) = t^\mu$ ($0 \le \mu < p - 1$), yielding $\Lambda(t^\mu, \tau) \le \bigl(\frac{p}{p - \mu q}\bigr)^{1/q} \tau^{-\mu/p}$ and $R_n(y) \le C \tau^{2 - \alpha - (1 + \mu)/p} \|y\|_{W^{2,p}_{t^\mu}(0, T)}$.
  * **Corollary 2** (`isIntervalMuckenhouptWeight_jacobiWeight`, `weightModulus_jacobiWeight_le`, `l1_truncation_error_jacobiWeight`): Jacobi weights $\omega(t) = t^\mu (T - t)^\gamma$ ($0 \le \mu, \gamma < p - 1$), yielding $\Lambda(\omega, \tau) \le C \tau^{-\max(\mu, \gamma)/p}$ and $R_n(y) \le C \tau^{2 - \alpha - (1 + \max(\mu, \gamma))/p} \|y\|_{W^{2,p}_\omega(0, T)}$.
  * **Corollary 3** (`isIntervalMuckenhouptWeight_logWeight`, `weightModulus_logWeight_le`, `l1_truncation_error_logWeight`): logarithmic weights $\omega(t) = (\ln(\mathrm{e} T / t))^{-\mu}$ ($\mu > 0$), yielding $\Lambda(\omega, \tau) \le C (\ln(\mathrm{e} T / \tau))^{\mu/p}$ and $R_n(y) \le C \tau^{2 - \alpha - 1/p} (\ln(\mathrm{e} T / \tau))^{\mu/p} \|y\|_{W^{2,p}_\omega(0, T)}$.
* [`Papers/arxiv-2604.22470/FractionalODE.lean`](Papers/arxiv_2604_22470/FractionalODE.lean):
  * Discrete L1 grid operator `l1GridScheme`, exact and discrete initial value problems `IsExactFractionalODESol` and `IsDiscreteL1ODESol`, constructive time-marching solver `discreteL1ODESol`, discrete error equation `discrete_error_equation`, unconditional discrete L1 stability `discrete_l1_stability` via the barrier $u(t) = t^\alpha / \Gamma(1 + \alpha)$, **Theorem 2** (`fractional_ode_l1_convergence`) establishing global error convergence $|y(t_n) - Y_n| \le C \tau^{2 - \alpha - 1/p} \Lambda(\omega, \tau) \|y\|_{W^{2,p}_\omega(0, T)}$, and the singular-solution witness `exists_singular_weightedSobolev_fractionalODESol` ($y(t) = t^{3/2} \in W^{2,3}_{t^1}(0, 1) \setminus W^{2,3}(0, 1)$).

## Scope

All analytical definitions, propositions, theorems, and corollaries in Sections 1–3 of `arXiv:2604.22470v1` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 4 of the preprint consists solely of numerical convergence tables (Tables 1–4) illustrating the theoretical convergence rates of Corollaries 1–3.

## Formalization Notes

1. **Direction of Riemann-sum integral bound in the proof of Theorem 1 (`main.tex`, Section 2, lines 191–194):**
   * **Compiled statement in `arXiv:2604.22470v1`:** In the proof of Theorem 1, for $2 \le n \le N$, $\tau = T/N$, $t_k = k\tau$, and $q = p/(p-1)$ (so $(\alpha + 1)q > 1$), the proof bounds the discrete sum over interior cells $0 \le j \le n - 2$ by
     $$\sum_{j=0}^{n-2} (t_n - t_{j+1})^{-(\alpha+1)q} \le \frac{1}{\tau} \int_0^{t_n - \tau} (t_n - s)^{-(\alpha+1)q}\,\mathrm{d}s.$$
   * **Why the intermediate step fails:** Because $(\alpha + 1)q > 0$, the integrand $s \mapsto (t_n - s)^{-(\alpha+1)q}$ is strictly increasing on $[0, t_n)$. On each subinterval $[t_j, t_{j+1}]$, the right-endpoint value $(t_n - t_{j+1})^{-(\alpha+1)q}$ is therefore *larger* than $\frac{1}{\tau}\int_{t_j}^{t_{j+1}} (t_n - s)^{-(\alpha+1)q}\,\mathrm{d}s$, so the left-shifted sum $\sum_{j=0}^{n-2} (t_n - t_{j+1})^{-(\alpha+1)q}$ exceeds $\frac{1}{\tau}\int_0^{t_n - \tau} (t_n - s)^{-(\alpha+1)q}\,\mathrm{d}s$ for every $n \ge 2$ (and in particular at $j = n - 2$, $(t_n - t_{n-1})^{-(\alpha+1)q} = \tau^{-(\alpha+1)q}$ exceeds the entire integral $\frac{1}{\tau}\int_0^{t_n - \tau} (t_n - s)^{-(\alpha+1)q}\,\mathrm{d}s = \frac{\tau^{-(\alpha+1)q} - (t_n)^{-(\alpha+1)q}}{(\alpha+1)q - 1}$ whenever $(\alpha+1)q > 2$).
   * **Resolution formalized in [`Papers/arxiv-2604.22470/TruncationError.lean`](Papers/arxiv_2604_22470/TruncationError.lean) (`sum_interior_kernel_rpow_le`, feeding `sum_interior_cells_le`):** Splitting off the final interior term $j = n - 2$, which equals $\tau^{-(\alpha+1)q}$, and bounding the remaining terms $0 \le j \le n - 3$ by the right-shifted integral $\frac{1}{\tau}\int_{t_1}^{t_{n-1}} (t_n - s)^{-(\alpha+1)q}\,\mathrm{d}s$ (which is valid because $(t_n - t_{j+1})^{-(\alpha+1)q} \le (t_n - s)^{-(\alpha+1)q}$ for $s \in [t_{j+1}, t_{j+2}]$) gives the sharp bound
     $$\sum_{j=0}^{n-2} (t_n - t_{j+1})^{-(\alpha+1)q} \le \frac{(\alpha+1)q}{(\alpha+1)q - 1}\,\tau^{-(\alpha+1)q},$$
     preserving Theorem 1 (`l1_truncation_error_bound`) with explicit constant $C = \frac{1}{\Gamma(2-\alpha)} + \frac{\alpha}{\Gamma(1-\alpha)}\bigl(\frac{(\alpha+1)q}{(\alpha+1)q - 1}\bigr)^{1/q}$.

2. **Regularity exponent $\kappa$ in the numerical test function $y_\kappa(t) = t^\kappa$ of Eq. (6) (`main.tex`, Section 4, lines 348–351, contrasted with Table 1, lines 375–398):**
   * **Compiled statement in `arXiv:2604.22470v1`:** Immediately after Eq. (6), $y_{\kappa}(t) = t^{\kappa}$ (lines 348–350), line 351 states that $\kappa = 2 - \alpha - \frac{1+\mu}{p} + 0.001$.
   * **Why the formula is inaccurate:** Membership $t^\kappa \in W^{2,p}_{t^\mu}(0, T)$ requires $\int_0^T t^{(\kappa - 2)p + \mu}\,\mathrm{d}t < \infty$, i.e., $\kappa > 2 - \frac{1+\mu}{p}$, which is independent of the fractional order $\alpha$ (and matches both the exponent $\rho_0 = 2 - \frac{1+\mu}{p} + 0.001$ in line 357 following Eq. (7) and the actual numerical $\kappa$ entries reported in Table 1, lines 375–398, e.g., $\kappa = 1.134$ for $\alpha = 0.9, p = 3.0, \mu = 1.60$). Subtracting $\alpha$ in line 351 drops $\kappa$ below the critical threshold $2 - \frac{1+\mu}{p}$ whenever $\alpha > 0.001$ (for example, at $\alpha = 0.9, p = 3.0, \mu = 1.60$, $2 - \frac{1+\mu}{p} = 1.1333\dots$, while $2 - \alpha - \frac{1+\mu}{p} + 0.001 = 0.2343\dots < 1.1333\dots$, so $t^\kappa \notin W^{2,p}_{t^\mu}(0, T)$). This typographical $-\alpha$ in line 351 does not affect the Table 1 computations (which used $2 - \frac{1+\mu}{p} + 0.001$) or Corollary 1 (`l1_truncation_error_powerWeight`).

## Source & Attribution

* **Title:** Error of discretization of Caputo fractional derivative in weighted spaces
* **Authors / Creators:** Łukasz Płociniczak, Hubert Woszczek
* **Preprint Identifier & URL:** `arXiv:2604.22470v1` (<https://arxiv.org/abs/2604.22470>)
* **Copyright Notice:** Copyright © 2026 Łukasz Płociniczak, Hubert Woszczek
* **License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`, <https://creativecommons.org/licenses/by/4.0/>; legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>)
* **Disclaimer of Warranties:** As provided under Section 5 of CC BY 4.0 (<https://creativecommons.org/licenses/by/4.0/legalcode>), the original work and this adaptation are provided as-is without warranties of any kind.
* **Adaptation / Modification Notice:** This Lean 4 formalization and accompanying documentation constitute an AI-generated adaptation translated and formalized from the LaTeX source of `arXiv:2604.22470v1`.
* **Non-Endorsement:** No endorsement of this adaptation by the original authors or licensors is implied.
