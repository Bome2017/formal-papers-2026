# Second-Order Linear $q$-Difference Equations

Lean 4 formalization of Daniel Meikle and Adri Olde Daalhuis, *"Second-Order Linear $q$-Difference Equations"* (`arXiv:2611.12688v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Reference source: Daniel Meikle and Adri Olde Daalhuis, *"Second-Order Linear $q$-Difference Equations"*, `arXiv:2611.12688v1` (`main.tex`).

### 1. Sign before the $(-t)^{-n-1}$ contour integral in `\eqref{cnCH}` (`main.tex` lines 884–888)

In `main.tex` lines 884–888, eq. `\eqref{cnCH}` states:
$$c_n q^{n-\binom{n}{2}} = K(q) \int_0^R \kappa(q^2 t)\, u(-t)\, t^{-n-1}\, \mathrm{d}t + \frac{1}{2\pi \mathrm{i}} \int_{|t|=R} y_e(t)(-t)^{-n-1}\, \mathrm{d}t.$$

Using $(-t)^{-n-1} = (-1)^{-n-1} t^{-n-1} = -(-1)^n t^{-n-1}$ for $t \ne 0$, the exact residue and Hankel/keyhole identity (`cCoeff_eq_cauchyHeine` and `cCoeff_eq_cauchyHeineTheta` in `TruncatedCauchyHeine.lean`) is:
$$c_n q^{n-\binom{n}{2}} = K(q) \int_0^R \kappa(q^2 t)\, u(-t)\, t^{-n-1}\, \mathrm{d}t + \frac{(-1)^n}{2\pi \mathrm{i}} \oint_{|t|=R} y(t)\, t^{-n-1}\, \mathrm{d}t,$$
which in $(-t)^{-n-1}$ form has a **minus** sign in front of the circle integral:
$$c_n q^{n-\binom{n}{2}} = K(q) \int_0^R \kappa(q^2 t)\, u(-t)\, t^{-n-1}\, \mathrm{d}t - \frac{1}{2\pi \mathrm{i}} \oint_{|t|=R} y(t)\, (-t)^{-n-1}\, \mathrm{d}t.$$

- **Counterexample**: `cCoeff_cauchyHeine_paper_sign_counterexample` (`Papers/arxiv_2611_12688/TruncatedCauchyHeine.lean`) proves that at $n = 0$, $q = 1/2$, $a_m = b_m = \delta_{m,0}$, as $R \to 0^+$ the integral on $(0, R)$ tends to $0$ while the `+` sign in `\eqref{cnCH}` yields $2 I(R) - 1 \to -1 \neq 1 = c_0 q^{0 - \binom{0}{2}}$.
- **Corrected theorems**: `cCoeff_eq_cauchyHeine_neg` and `cCoeff_eq_cauchyHeineTheta_neg` (`Papers/arxiv_2611_12688/TruncatedCauchyHeine.lean`).

## Source & Attribution

- **Title**: *Second-Order Linear $q$-Difference Equations*
- **Author(s)**: Daniel Meikle, Adri Olde Daalhuis
- **Copyright**: Copyright © 2026 Daniel Meikle, Adri Olde Daalhuis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2611.12688 (`arXiv:2611.12688v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

- Every theorem, lemma, proposition, definition, and quantitative numerical bound in `arXiv:2611.12688v1` is formalized in `namespace Papers.arxiv_2611_12688` with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- All objects are stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`TauCeti.qPochhammer`, `TauCeti.qPochhammerInf`, `TauCeti.qTheta`, `QCalculus.complexQPochhammer`, `QCalculus.basicHypergeom`, `Complex.jacobi_triple_product`, `logDeriv_jacobiTheta₁_four_term`, `QCalculus.tsum_ramanujan_psi11`).
- **Formalization note**: Equation `\eqref{cnCH}` (`main.tex` L884–888) has a sign discrepancy in the preprint; both the corrected identity (`cCoeff_eq_cauchyHeine_neg`, `cCoeff_eq_cauchyHeineTheta_neg`) and a formal counterexample (`cCoeff_cauchyHeine_paper_sign_counterexample`) are proved. See `## Formalization Notes`.
- **Figures**: Figure 1 (`pacman0.pdf`) corresponds to the keyhole contour and sector/Cauchy–Heine theorems in `CauchyHeine.lean`, `TruncatedCauchyHeine.lean`, and `AsymptoticSectors.lean`; Figure 2 (`qlevel1a.pdf`) corresponds to the optimal-truncation and Level-1 bounds in `CauchyHeineAsymptotics.lean` and `NumericalExample.lean` (including `example_level1_smallest_term_bounds`).

## Module Map

- `Papers.arxiv_2611_12688.Defs` — Special-function kernels (`qHat`, `qNormConst`, `qExpKernel`, `qExpKernelLog`, `qThetaFn`, `qPeriodicP`, `kappaE`, `kappaTheta`), integer-order $q$-Pochhammer symbol `qPochhammerInt`, formal power series coefficients (`cCoeff`, `dCoeff`, `betaCoeff`, `alphaCoeff`), hyperterminant integrals (`vHyperE`, `vHyperTheta`, `vHyperDiscrete`), resummations (`ySolE`, `ySolTheta`, `ySolDiscrete`, `remainderE`, `remainderTheta`, `remainderDiscrete`), and meromorphic-continuation ${}_2\phi_0$/${}_0\psi_2$ transforms (`uKumE`, `uKumTheta`, `uKumDiscrete`, `qPsi02`, `ismailLiF`).
- `Papers.arxiv_2611_12688.CoeffBounds` — §3–§4 and Appendix B: reduction to canonical form, coefficient recurrences, analyticity and radius of convergence of $u(z)$, and Lemmas `lemmacn` / `lemmadn`.
- `Papers.arxiv_2611_12688.SecondSolution` — §4: the second solution $u(z)$ and its $q$-difference equation.
- `Papers.arxiv_2611_12688.Wronskian` — §5: the $q$-Wronskian, $\beta(z) = \prod_{j=1}^\infty b(zq^j)$, $\alpha_n$ coefficients, and formal $v_n$-expansions.
- `Papers.arxiv_2611_12688.ThetaIdentities`, `AppendixTheta`, `PartialFractions`, `ThetaLogDerivAndReciprocal`, `PqReciprocal` — Appendix A and §2.1: Jacobi triple product normalization, partial-fraction identities, logarithmic derivatives, reciprocal identities, and Fourier expansion of $\mathcal{P}_q(t)$.
- `Papers.arxiv_2611_12688.LaplaceTable`, `LaplacePairs` — §2.2–§2.3 and Table 1: the three $q$-Laplace transforms $\mathcal{L}_{q,e}$, $\mathcal{L}_{q,\theta}$, $\mathcal{L}_{q,\lambda}$ and their transform table.
- `Papers.arxiv_2611_12688.HyperterminantKernels`, `HyperterminantsAndStokes` — §6: $q$-hyperterminants $v_{n,e}$, $v_{n,\theta}$, $v_{n,\lambda}$, recurrence relations, and large-$n$ bounds.
- `Papers.arxiv_2611_12688.ExactSolutions`, `ExactDiscreteSolutions` — §7: exact resummation of $y_e(z)$, $y_\theta(z)$, and $y_\lambda(z)$ in terms of $u(z)$ and $v_n$-series.
- `Papers.arxiv_2611_12688.ResummationAndErrorBounds`, `RemainderAndStokes` — §7 and Theorem 7.1 (`RNbound0`, `RNboundC`): remainder integral representations and half-plane/sector bounds.
- `Papers.arxiv_2611_12688.StokesConnection`, `StokesMonodromy` — §7–§8: Stokes connection and monodromy formulas across the negative real cut.
- `Papers.arxiv_2611_12688.LogCoverE`, `LogCoverAsymptotics` — §1.1–§1.2 (`\eqref{sectors}`): logarithmic-cover continuation `ySolELog` and uniform asymptotic expansion of $y_E(e^w)$ on every horizontal strip $|\mathrm{Im}(w)| \le \theta$ across all Riemann sheets.
- `Papers.arxiv_2611_12688.ThetaLaplaceAnalyticity` — Sectorial derivative bounds and holomorphicity on $\mathbb{C} \setminus (-\infty, 0]$ for $\theta$-Laplace transforms of bounded Borel functions.
- `Papers.arxiv_2611_12688.Differences`, `UniversalPeriodic` — §8: universal periodic factors $P_q^{(c)}(z)$ and $P_q^{(d)}(z; \lambda)$ and exact solution differences $y_\theta - y_e$ and $y_\theta - y_\lambda$.
- `Papers.arxiv_2611_12688.CauchyHeine`, `TruncatedCauchyHeine`, `AsymptoticSectors`, `CauchyHeineAsymptotics` — §9: Cauchy–Heine keyhole representations, sign correction to `\eqref{cnCH}`, late-term asymptotics of $c_n$, Level-0 optimal truncation, and Level-1 hyperasymptotic re-expansion.
- `Papers.arxiv_2611_12688.AnalyticKummer`, `HypergeometricExamples`, `BilateralPsi02`, `BilateralAndIsmailLi`, `IsmailLiConnection` — §10: ${}_2\phi_0$ resummation, Table 1(8) meromorphic pair, Kummer/Heine transformations, ${}_0\psi_2$ bilateral inversion via Ramanujan's ${}_1\psi_1$, the Ismail–Li discrete $q$-Kummer identity, and the Ismail–Li connection relation `\eqref{1070}`.
- `Papers.arxiv_2611_12688.HypergeometricConnections`, `HypergeometricCauchyHeineHalfPlane`, `HypergeometricCauchyHeineKernel`, `HypergeometricCauchyHeineContours`, `HypergeometricCauchyHeineStrip`, `HypergeometricCauchyHeine` — §10 (`\eqref{UqCauchyHeine}`): identification of $u(z)$ for ${}_2\phi_0$ with $(bq^2 z; q)_\infty {}_1\phi_1(q/a; bq^2 z; q, aq^2 z)$, Heine meromorphic continuation `twoPhi1Merom` with algebraic decay, and the $(0, \infty)$ Cauchy–Heine integral representations for $\mathrm{U}_{q,E}(a, b; x)$ and $\mathrm{U}_{q,\theta}(a, b; x)$.
- `Papers.arxiv_2611_12688.NumericalExampleCoeffBounds`, `NumericalExampleIntegrals`, `NumericalExample` — §11: non-rational example equation at $q = 1/2$, $z = 1/1000$, $\lambda = 6/5$, singularity at $z = q^{-2}$, Darboux $O(q^{2n} n^{-3/2})$ decay, joint non-vacuity witness, $\tau$-integral representation, and rigorous 8-to-11-digit bounds.
