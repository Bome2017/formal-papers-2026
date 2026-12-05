# Notes on Orlicz Spaces and Interpolation (`arXiv:2610.38455v1`)

## Formalization Notes

The notes below record statement discrepancies and typographical notes observed in the compiled LaTeX
source `OrliczSpacesVali.tex` (`arXiv:2610.38455v1`) during Lean 4
formalization, together with their exact formal resolutions and compiling counterexamples under
standard Lean axioms.

---

### 1. Complementary Young Function Strict Positivity (Theorem 2, `arXiv:2610.38455v1`, `OrliczSpacesVali.tex:147-154`)

- **Compiled source statement** (`OrliczSpacesVali.tex:39-49, 147-154`): Definition 1 defines a
  Young function $\Phi : [0, \infty) \to [0, \infty]$ by (1) $\Phi(0) = 0$, (2) $\Phi(t) > 0$ for
  all $t > 0$, (3) convexity on $[0, \infty)$, and (4) $\lim_{t \to \infty} \Phi(t) = \infty$.
  Theorem 2 states that for any Young function $\Phi$, its Legendre–Fenchel complement
  $\Psi(s) = \sup_{t \ge 0} \{s t - \Phi(t)\}$ is again a Young function, arguing at lines 174–176
  that $\Psi(s) > 0$ for every $s > 0$.
- **Note**: Definition 1 allows linear behavior near $0$. In particular,
  $\Phi(t) = t$ (`powerYoung 1`) satisfies all four clauses of Definition 1, yet its complementary
  function is the indicator barrier
  $$\Psi(s) = \begin{cases} 0 & \text{if } 0 \le s \le 1, \\ \infty & \text{if } s > 1, \end{cases}$$
  which vanishes at $s = 1 > 0$ (violating Definition 1(2)), while at line 174 the proof invokes
  $\Phi(t)/t \to 0$ as $t \to 0^+$ (printed there as $\Phi(t)/t \to \infty$ as $t \to \infty$,
  which instead yields finiteness rather than strict positivity at small $s$). Strict positivity
  $\Psi(s) > 0$ for all $s > 0$ holds if and only if $\liminf_{t \to 0^+} \Phi(t)/t = 0$.
- **Formalization & compiling witness** (`Papers/arxiv_2610_38455/YoungBanach.lean`):
  - `Papers.arxiv_2610_38455.powerYoung_one_youngComplement_counterexample` proves both
    `IsPaperYoungFunction (powerYoung 1)` and `youngComplement (powerYoung 1) 1 = 0`.
  - `Papers.arxiv_2610_38455.youngComplement_pos_iff` proves the exact characterization of
    `∀ s > 0, 0 < youngComplement Φ s`.
  - `Papers.arxiv_2610_38455.youngComplement_isYoungFunction` proves stability on the canonical
    `MeasureTheory.IsYoungFunction` carrier, and
    `Papers.arxiv_2610_38455.nComplement_isPaperYoungFunction` proves that for any real
    $N$-function $\Phi$ ($\Phi(t)/t \to 0$ as $t \to 0^+$ and $\Phi(t)/t \to \infty$ as
    $t \to \infty$), `toYoungFunction (nComplement Φ)` satisfies all four clauses of Definition 1.

---

### 2. Luxemburg-Norm Constant in Normalized Power-Function Hölder Remark (`arXiv:2610.38455v1`, `OrliczSpacesVali.tex:277-278`)

- **Compiled source statement** (`OrliczSpacesVali.tex:202-209, 277-278`): Following Theorem 3
  ($\int_\Omega |f g|\, d\mu \le 2 \|f\|_{L^\Phi} \|g\|_{L^\Psi}$ for Luxemburg norms), lines
  277–278 state that when $\Phi(t) = t^p / p$ and $\Psi(s) = s^{p'} / p'$, Theorem 3 reduces
  directly to the classical Hölder inequality $\int_\Omega |f g|\, dx \le \|f\|_p \|g\|_{p'}$ with
  constant $1$.
- **Note**: For $\Phi_p(t) = t^p / p$, scaling in the Luxemburg norm gives
  $\|f\|_{L^{\Phi_p}} = p^{-1/p} \|f\|_p$, so the right-hand side of Theorem 3 equals
  $$2 \|f\|_{L^{\Phi_p}} \|g\|_{L^{\Psi_{p'}}} = 2 p^{-1/p} (p')^{-1/p'} \|f\|_p \|g\|_{p'}.$$
  For $p \ne 2$, $p^{-1/p} (p')^{-1/p'} > 1/2$ by strict concavity of $\log$ (for instance at
  $p = 4$, $p' = 4/3$, $2 \cdot 4^{-1/4} (4/3)^{-3/4} = 27^{1/4} / 2 > 1$), so the Luxemburg-norm
  bound carries a constant strictly larger than $1$ unless one pairs the Luxemburg norm with the
  variational Orlicz norm.
- **Formalization & compiling witness** (`Papers/arxiv_2610_38455/YoungBanach.lean`):
  - `Papers.arxiv_2610_38455.eLuxemburgNorm_powerYoung_div` proves the exact identity
    `eLuxemburgNorm (fun t ↦ powerYoung p t / ENNReal.ofReal p) f μ = ENNReal.ofReal (p ^ (-(1 / p))) * eLpNorm f (ENNReal.ofReal p) μ`.
  - `Papers.arxiv_2610_38455.two_mul_rpow_neg_inv_four_gt_one` proves
    `1 < 2 * 4 ^ (-(1 / 4)) * (4 / 3) ^ (-(1 / (4 / 3)))`.

---

### 3. Atomic-Measure Edge Case in Reflexivity Characterization (Theorem 8, `arXiv:2610.38455v1`, `OrliczSpacesVali.tex:509-512`)

- **Compiled source statement** (`OrliczSpacesVali.tex:509-512`): Theorem 8 states that for a
  $\sigma$-finite measure space $(\Omega, \mu)$, $L^\Phi(\Omega)$ is reflexive if and only if both
  $\Phi$ and its complementary function $\Psi$ satisfy the global $\Delta_2$-condition
  ($\Phi(2t) \le C \Phi(t)$ for all $t \ge 0$).
- **Note**: Sufficiency holds on every $\sigma$-finite measure space, whereas necessity of
  the $\Delta_2$-condition requires the measure space to admit infinitely many disjoint sets of
  positive finite measure (for instance $(\mathbb{R}, m)$). On a finite atomic space such as a
  singleton equipped with Dirac measure $\delta_0$, $L^\Phi(\delta_0)$ is one-dimensional and
  hence reflexive for *every* $N$-function $\Phi$, including $\Phi(t) = e^{t^2} - 1$ which fails
  $\Delta_2$.
- **Formalization & compiling witness** (`Papers/arxiv_2610_38455/DualityReflexivity.lean`):
  - `Papers.arxiv_2610_38455.reflexive_expSqOrlicz_dirac_not_delta2` proves that for
    `expSqNFunction t = Real.exp (t ^ 2) - 1` on `(Unit, Measure.dirac ())`,
    `OrliczSpace ℝ expSqNFunction (Measure.dirac ())` is reflexive while `expSqNFunction` fails
    `SatisfiesDelta2`.
  - `Papers.arxiv_2610_38455.orliczSpace_reflexive_of_delta2` proves sufficiency on arbitrary
    $\sigma$-finite measure spaces, and
    `Papers.arxiv_2610_38455.orliczSpace_volume_reflexive_iff_delta2` proves the exact
    if-and-only-if characterization on $(\mathbb{R}, \mathrm{volume})$.

---

### 4. Uniform Boundedness (`O(1)`) vs. Little-`o` (`o(1)`) in Landau's Theorem (`arXiv:2610.38455v1`, `OrliczSpacesVali.tex:579-583`)

- **Compiled source statement** (`OrliczSpacesVali.tex:576-586`): In Theorem 10, parts (ii) and
  (iii) state that if $u_n(x) = \int_a^b x(t) y_n(t)\, dt$ satisfies $|u_n(x)| \le M_x$ for all
  $n$ and each $x \in L_\Phi^*(a, b)$, then (ii) $\|y_n\|_\Psi = o(1)$ and (iii) there exists
  $\theta > 0$ with $\int_a^b \Psi(\theta |y_n|)\, dt = o(1)$. Part (iv) prints $\|x\|_\Phi \le \infty$.
- **Note**: As shown by the proof itself at lines 620–624 (which applies Banach–Steinhaus
  to deduce $\|y_n\|_\Psi \le 2M$ and $\int_a^b \Psi(|y_n|/N)\, dt \le 1$), pointwise boundedness
  of the functionals $u_n$ yields uniform boundedness $O(1)$, not convergence to zero $o(1)$. On
  $(0, 1]$ with Lebesgue measure, the constant sequence $y_n(t) \equiv 1$ satisfies
  $|u_n(x)| = |\int_0^1 x(t)\, dt| \le \|x\|_{L^1}$ for all $n$, yet $\|y_n\|_\Psi > 0$ and
  $\int_0^1 \Psi(\theta |y_n|)\, dt = \Psi(\theta) > 0$ are constant in $n$ and do not tend to
  $0$. In part (iv), $\|x\|_\Phi \le \infty$ is a typographical slip for $\|x\|_\Phi < \infty$ (as
  written at line 626).
- **Formalization & compiling witness** (`Papers/arxiv_2610_38455/LandauDelta2.lean`):
  - `Papers.arxiv_2610_38455.landau_little_o_counterexample` proves on `(Ioc 0 1, volume)` that
    `y n _ = 1` satisfies all integrability and pointwise-boundedness hypotheses for every
    $N$-function $\Phi$, while neither `luxemburgNorm (nComplement Φ) (y n) μ` nor
    `orliczModular (toYoungFunction (nComplement Φ)) (θ • y n) μ` (`θ > 0`) tends to `0`.
  - `Papers.arxiv_2610_38455.landau_uniform_boundedness_norm`,
    `Papers.arxiv_2610_38455.landau_uniform_boundedness_modular`, and
    `Papers.arxiv_2610_38455.landau_memOrlicz_of_modular_ball_integrable` formalize the intended
    $O(1)$ uniform boundedness conclusions and `MemOrlicz` finiteness conclusion.

---

### 5. Minor Typographical Notes in Proofs and Display Formulas (`arXiv:2610.38455v1`)

The following minor typographical slips in display formulas or proofs do not affect the theorem
statements once transcribed into standard notation and are handled seamlessly in Lean:

1. **Subsection 2.1 proof layout (`OrliczSpacesVali.tex:545-575`)**: Lines 545–574 (deriving
   $|\int x y| \le \|x\|_{(L^\Phi)} \max(1, \rho_y)$ and $\int \Phi(|x|/\|x\|_{(L^\Phi)}) \le 1$,
   used in Theorem 10) are placed inside the `\begin{proof}...\end{proof}` environment of Theorem 9
   (convexity of $\Phi(x) = \int_a^x \phi(u)\, du$, proved at lines 536–543). Both Theorem 9 and
   the two Orlicz-norm modular lemmas are formalized as standalone theorems in
   `Papers/arxiv_2610_38455/LandauDelta2.lean` (`convexOn_integral_of_monotone`,
   `abs_integral_mul_le_paperOrliczNorm_mul_max_one_modular`,
   `integral_div_paperOrliczNorm_le_one`).
2. **Asymptotic $\Delta_2$ claim (`OrliczSpacesVali.tex:645`)**: Line 645 prints
   $C \int_\Omega \Phi(2\theta |x|)\, d\mu + B$ on the right-hand side instead of
   $C \int_\Omega \Phi(\theta |x|)\, d\mu + B$. Formalized cleanly in
   `Papers.arxiv_2610_38455.orliczClass_eq_orliczSpace_of_asymptotic_delta2`.
3. **Section 4 notation (`OrliczSpacesVali.tex:668, 674, 689`)**: Missing norm/subscript
   delimiters in `|f_0|{L^{\Phi_0}} + t |f_1|{L^{\Phi_1}}`, `(L^{\Phi_0}, L^{\Phi_1}){\theta,q}`,
   and `[L^{\Phi_0}, L^{\Phi_1}]\theta`.
4. **Torchinsky's Theorem statement & proof (`OrliczSpacesVali.tex:722-851`)**:
   - Formula `(2.2)` (`L723`) writes $\gamma = \frac{\beta_0/\alpha_0 - \beta_1/\alpha_1}{1/\alpha_0 - 1/\alpha_1}$,
     which has a $0/0$ removable singularity when $p_1 = \infty$ ($\alpha_1 = 0$, treated in the
     proof at lines 842–850 where $\gamma = 0$). In `TorchinskyHelpers.lean`, `interpIntercept` is
     defined everywhere for $\alpha_0 \ne \alpha_1$ via $\gamma = \beta_0 - \varepsilon \alpha_0$,
     and `interpIntercept_eq_paper_formula` proves exact equality with `(2.2)` whenever
     $\alpha_0, \alpha_1 \ne 0$.
   - Line 732 prints $g = I f$ for $g = T f$; line 743 has an extra parenthesis in `\Psi((t) / t^l`;
     lines 757–761 print $\Phi, \phi$ for $\Psi, \psi$ (and $\lambda_0$ for $\lambda$); lines
     788–794 print $1/s$ and $1/q$ in place of $1/\varepsilon$; line 822 prints exponents
     $p_0/q_0, p_1/q_1$ for $q_0/p_0, q_1/p_1$ (and $a(s)$ for $\phi(s)$); line 825 prints
     $\Psi(s)/s^{p_1}$ decreases for $\Phi(s)/s^{p_1}$ decreases — note that both $\Phi(s)/s^{p_0}$
     increasing (derived at line 800) and $\Phi(s)/s^{p_1}$ decreasing ($p_1 < \infty$) follow
     automatically from the inverse scaling relation `(2.6)` together with the monotonicity and
     antitonicity of $\Psi(t)/t^m$ and $\Psi(t)/t^l$, as proved in
     `monotoneOn_div_rpow_of_threshInv` and `antitoneOn_div_rpow_of_threshInv` without any extra
     hypothesis on $\Phi$; and line 850 prints $\varepsilon > 0$ in the negative-slope branch
     $0 < q_1 < q_0 \le \infty$ ($p_0 < p_1$, so $\varepsilon < 0$). All four endpoint regimes
     ($q_0 < q_1 < \infty$, $q_0 < q_1 = \infty$, $q_1 < q_0 < \infty$, and $q_1 < q_0 = \infty$)
     and both $0 < p_0 < p_1$ and $0 < p_1 < p_0$ are proved in full in
     `Papers/arxiv_2610_38455/TorchinskyInterpolation.lean`.

## Source & Attribution

- **Title**: *Notes on Orlicz Spaces and Interpolation*
- **Author(s)**: M. Vali Siadat, Wilfredo Urbina-Romero
- **Copyright**: Copyright © 2026 M. Vali Siadat, Wilfredo Urbina-Romero (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.38455 (`arXiv:2610.38455v1`, 2026-10-28); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope & Verification Summary

This directory contains a complete, `sorry`-free Lean 4 formalization of the mathematical
definitions, propositions, lemmas, theorems, examples, and proof arguments in
`OrliczSpacesVali.tex` (`arXiv:2610.38455v1`), verified **under
standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external
megatheorems and zero open-conjecture hypotheses.

All declarations live inside `namespace Papers.arxiv_2610_38455` and are stated on canonical
shared carriers from `Mathlib`, `TauCeti`, and `PaperLib`:
- `MeasureTheory.IsYoungFunction`, `MeasureTheory.youngComplement`, `MeasureTheory.powerYoung`,
  `MeasureTheory.orliczModular`, `MeasureTheory.eLuxemburgNorm`, `MeasureTheory.MemOrlicz`, and
  `MeasureTheory.SatisfiesDelta2` (`PaperLib.MeasureTheory.Function.OrliczSpace`);
- `MeasureTheory.IsNFunction`, `MeasureTheory.nFunctionInv`, `MeasureTheory.nComplement`, and
  `MeasureTheory.luxemburgNorm` (`PaperLib.MeasureTheory.Function.NFunction`);
- `MeasureTheory.OrliczSpace`, `MeasureTheory.orliczClosure`, and
  `MeasureTheory.OrliczSpace.orliczPairing` (`PaperLib.Analysis.OrliczSobolev.{BanachSpace,Duality}`);
- `MeasureTheory.eOrliczDualNorm` and `MeasureTheory.orliczDualNorm`
  (`PaperLib.Probability.MarkovProcess.SuperPoincare`);
- `TauCeti.CompatibleCouple`, `TauCeti.CompatibleCouple.kFunctional`,
  `TauCeti.CompatibleCouple.KMethodSpace`, and `TauCeti.CompatibleCouple.ComplexMethodSpace`
  (`TauCeti.Analysis.Normed.Interpolation`);
- `MeasureTheory.interpNFunction`, `MeasureTheory.interpNFunctionInv`, and Voigt's Orlicz–Stein
  interpolation theorem (`PaperLib.Analysis.Interpolation.{OrliczCalderon,OrliczStein}`).

Four statement discrepancies in the source (`arXiv:2610.38455v1` — strict positivity of the Young
complement of $\Phi(t) = t$, the Luxemburg-norm constant for $\Phi(t) = t^p / p$, necessity of
non-atomic infinite support in the reflexivity equivalence, and $O(1)$ vs. $o(1)$ in Landau's
uniform-boundedness theorem) are documented with compiling counterexamples in
`## Formalization Notes`.

---

## Module Architecture

| Module | Mathematical Scope |
|:--- |:--- |
| `Papers/arxiv_2610_38455.lean` | Top-level paper umbrella exporting all modules |
| `Papers/arxiv_2610_38455/YoungBanach.lean` | §1: Young functions, monotonicity of $\Phi(t)/t$, Zygmund class $t \log^+ t$, Orlicz spaces, Luxemburg & Orlicz norms, Cauchy & Banach completeness, Young's inequality, generalized Hölder, norm equivalence |
| `Papers/arxiv_2610_38455/DualityReflexivity.lean` | §2 & §2.1: Dual embedding $L^\Psi \hookrightarrow (L^\Phi)^*$, $\Delta_2$-condition, Riesz representation $(L^\Phi)^* \cong L^\Psi$, singular functionals outside $\Delta_2$, dual completeness, reflexivity |
| `Papers/arxiv_2610_38455/LandauDelta2.lean` | §2.1: Antiderivative convexity, Orlicz-norm modular bounds, Landau's four-part duality theorem, asymptotic $\Delta_2$ equivalence $L_\Phi = L^\Phi$ on finite measures |
| `Papers/arxiv_2610_38455/OrliczCoupleInterpolation.lean` | §§3–4: Compatible Orlicz Banach couples over any `[NormedField 𝕜]`, Peetre's $K$-functional, real $K$-method, Calderón–Lozanovskii & $L^p$ power interpolation, $\Delta_2$ stability, complex Orlicz–Stein interpolation |
| `Papers/arxiv_2610_38455/OrliczComplexMethodForward.lean` | §4: Forward Calderón complex-method embedding $[L^{\Phi_0}, L^{\Phi_1}]_\theta \hookrightarrow L^\Phi$ of norm $\le 4$ via three-lines deformation |
| `Papers/arxiv_2610_38455/OrliczComplexMethod.lean` | §4: Reverse embedding $L^\Phi \hookrightarrow [L^{\Phi_0}, L^{\Phi_1}]_\theta$ of norm $\le 1$ under $\Delta_2(\Phi_0), \Delta_2(\Phi_1)$ and continuous linear equivalence $[L^{\Phi_0}, L^{\Phi_1}]_\theta \simeq L^\Phi$ |
| `Papers/arxiv_2610_38455/TorchinskyHelpers.lean` | §4: Sublinear operations, weak type $(p, q)$, line parameters $(\varepsilon, \gamma)$, layercake identities, Riemann–Stieltjes derivative bounds |
| `Papers/arxiv_2610_38455/TorchinskyEndpointBounds.lean` | §4: Thresholds $u, u^{-1}$, derived monotonicity/antitonicity of $\Phi(s)/s^{p_i}$, signed truncations $f = f_u + f^u$, $L^\Phi \subseteq L^{p_0} + L^{p_1}$, $0 < p < \infty$ dyadic layercake bounds, $q = \infty$ endpoint bounds |
| `Papers/arxiv_2610_38455/TorchinskyEndpointIntegrals.lean` | §4: Positive-slope ($\varepsilon > 0$, $q_0 < q_1$) Minkowski & Stieltjes $(2.4)$–$(2.5)$ endpoint integral bounds for $0 < p \le q < \infty$ |
| `Papers/arxiv_2610_38455/TorchinskyNegSlopeIntegrals.lean` | §4: Negative-slope ($\varepsilon < 0$, $q_1 < q_0$) Minkowski & Stieltjes $(2.4)$–$(2.5)$ endpoint integral bounds for $0 < p \le q < \infty$ |
| `Papers/arxiv_2610_38455/TorchinskyInterpolation.lean` | §4: Main assembly of Torchinsky's Orlicz–Marcinkiewicz interpolation theorem across all $0 < p_i \le q_i \le \infty$ regimes on full `MemOrlicz` domain |

---

## Source-to-Lean Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Definition 1 (`OrliczSpacesVali.tex:39-49`) | `IsPaperYoungFunction`, `IsPaperYoungFunction.toIsYoungFunction`, `IsPaperYoungFunction.monotoneOn_div_id`, `isPaperYoungFunction_toYoungFunction` | Function $\Phi : [0,\infty) \to [0,\infty]$ (`ℝ≥0 → ℝ≥0∞`) with $\Phi(0)=0$, $\Phi(t)>0$ ($t>0$), convexity, $\Phi(t)\to\infty$ | Exact 4-clause predicate, monotonicity of $\Phi(t)/t$, and bridges to `MeasureTheory.IsYoungFunction` and `MeasureTheory.IsNFunction` | `MeasureTheory.IsYoungFunction`, `MeasureTheory.IsNFunction`, `MeasureTheory.toYoungFunction` | Verified inhabited on `powerYoung p` ($p \ge 1$) and `expSqNFunction` (`zygmundYoung` inhabits `MeasureTheory.IsYoungFunction`, vanishing on $[0, 1]$); standard Lean axioms | `FAITHFUL` |
| Definition 2 (`OrliczSpacesVali.tex:51-57`) | `InPaperOrliczSpace`, `inPaperOrliczSpace_iff_memOrlicz` | Measure space $(\Omega,\mu)$, Young function $\Phi$, measurable $f$ | $\exists \lambda > 0, \int \Phi(\lvert f\rvert/\lambda) < \infty$, proved equivalent to `MemOrlicz Φ f μ` | `MeasureTheory.MemOrlicz` | Equivalence holds without $\Delta_2$; standard Lean axioms | `FAITHFUL` |
| Definition 3 (`OrliczSpacesVali.tex:61-71`) | `paperLuxemburgNorm`, `paperLuxemburgNorm_eq_toReal_eLuxemburgNorm`, `paperLuxemburgNorm_toYoungFunction_eq_luxemburgNorm` | Measure space $(\Omega,\mu)$, Young function $\Phi$, function $f$ | Exact infimum $\inf \{c > 0 : \int \Phi(\lvert f\rvert/c) \le 1\}$, bridged to `eLuxemburgNorm` and `MeasureTheory.luxemburgNorm` | `MeasureTheory.eLuxemburgNorm`, `MeasureTheory.luxemburgNorm` | Non-vacuous infimum guarded via `ℝ≥0∞`; standard Lean axioms | `FAITHFUL` |
| Classical $L^p(\mathbb{R}^d)$ & Zygmund $t \log^+ t$ (`OrliczSpacesVali.tex:73-76`) | `memOrlicz_powerYoung_volume_iff`, `eLuxemburgNorm_powerYoung_volume`, `zygmundYoung`, `isYoungFunction_zygmundYoung` | $1 \le p < \infty$ on $(\mathbb{R}^d, m)$ and $\Phi(t) = t \log^+ t$ | Exact coincidence with `MemLp` / `eLpNorm` on `(Fin d → ℝ, volume)` and `IsYoungFunction zygmundYoung` | `MeasureTheory.powerYoung`, `MeasureTheory.MemLp`, `MeasureTheory.eLpNorm` | Guarded $\log(\max(t, 1))$ on $[0, \infty)$; standard Lean axioms | `FAITHFUL` |
| Theorem 1 (`OrliczSpacesVali.tex:78-135`) | `orliczSpace_luxemburg_norm_axioms`, `memOrlicz_cauchy_complete`, `orliczSpace_complete` | Measure space $(\Omega,\mu)$, Young/$N$-function $\Phi$, complete codomain $F$ | Definiteness a.e., homogeneity, triangle inequality, Cauchy completeness for every `MeasureTheory.IsYoungFunction` (covering `zygmundYoung`, `powerYoung 1`, and regular `IsPaperYoungFunction`), and `CompleteSpace (OrliczSpace F Φ μ)` | `MeasureTheory.MemOrlicz`, `MeasureTheory.OrliczSpace` | Generalizes scalar $\mathbb{R}$ to any Banach space $F$ and covers general `MeasureTheory.IsYoungFunction`; standard Lean axioms | `GENERALIZES` |
| Definition 4 & Young's inequality (`OrliczSpacesVali.tex:137-146`) | `young_inequality` | $\Phi : [0,\infty) \to [0,\infty]$, $s, t \ge 0$ | $t s \le \Phi(t) + \Psi(s)$ for $\Psi = \sup_{u \ge 0} (u s - \Phi(u))$ | `MeasureTheory.youngComplement` | Exact supremum on `ℝ≥0 → ℝ≥0∞`; standard Lean axioms | `FAITHFUL` |
| Theorem 2 (`OrliczSpacesVali.tex:147-200`) | `youngComplement_isYoungFunction`, `nComplement_isPaperYoungFunction`, `youngComplement_pos_iff`, `powerYoung_one_youngComplement_counterexample` | Young function $\Phi$ (`IsYoungFunction` or `IsNFunction`) | Stability of Young/$N$-functions under conjugation, exact positivity iff, and counterexample $\Phi(t) = t$ | `MeasureTheory.youngComplement`, `MeasureTheory.nComplement`, `MeasureTheory.barrierYoung` | Discrepancy at $s = 1$ for $\Phi(t) = t$ proved in `## Formalization Notes` §1; standard Lean axioms | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Theorem 3 (`OrliczSpacesVali.tex:202-275`) | `generalized_holder_inequality`, `generalized_holder_orliczSpace` | Complementary Young/$N$-functions $\Phi, \Psi$, $f \in L^\Phi$, $g \in L^\Psi$ | $\int_\Omega \lvert f g\rvert\, d\mu \le 2 \lVert f\rVert_{L^\Phi} \lVert g\rVert_{L^\Psi}$ | `MeasureTheory.MemOrlicz`, `MeasureTheory.OrliczSpace` | Both function-level (`IsYoungFunction`) and quotient-space forms proved; standard Lean axioms | `FAITHFUL` |
| Power-div Hölder remark (`OrliczSpacesVali.tex:277-278`) | `eLuxemburgNorm_powerYoung_div`, `two_mul_rpow_neg_inv_four_gt_one` | $\Phi(t) = t^p / p$ ($1 < p < \infty$) | Exact scaling $\lVert f\rVert_{L^{t^p/p}} = p^{-1/p} \lVert f\rVert_p$ and strict inequality $> 1$ at $p = 4$ | `MeasureTheory.powerYoung`, `MeasureTheory.eLpNorm` | Constant discrepancy documented in `## Formalization Notes` §2; standard Lean axioms | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Definition 5, Proposition 1 & Theorem 4 (`OrliczSpacesVali.tex:280-335`) | `paperOrliczNorm`, `paperOrliczNorm_axioms`, `luxemburgNorm_le_paperOrliczNorm_le_two_mul` | Measure space $(\Omega,\mu)$, $N$-function $\Phi$, $f, g \in L^\Phi$ | Norm axioms for $\lVert\cdot\rVert_{(L^\Phi)}$ and $\lVert f\rVert_{L^\Phi} \le \lVert f\rVert_{(L^\Phi)} \le 2 \lVert f\rVert_{L^\Phi}$ | `MeasureTheory.orliczDualNorm`, `MeasureTheory.eOrliczDualNorm`, `MeasureTheory.luxemburgNorm` | Uses canonical `orliczDualNorm` and proves general `eOrliczDualNorm` equivalence without $\sigma$-finiteness; standard Lean axioms | `FAITHFUL` |
| Theorem 5 (`OrliczSpacesVali.tex:353-380`) | `dualFunctionalOfComplement`, `dualFunctionalOfComplement_injective`, `norm_dualFunctionalOfComplement_le`, `norm_le_norm_dualFunctionalOfComplement` | $\sigma$-finite $(\Omega,\mu)$, $N$-function $\Phi$, $g \in L^\Psi$ | Bounded functional $\Lambda_g(f) = \int \langle f, g\rangle\, d\mu$ with $\lVert g\rVert_{L^\Psi} \le \lVert \Lambda_g\rVert \le 2 \lVert g\rVert_{L^\Psi}$ | `MeasureTheory.OrliczSpace.orliczPairing`, `StrongDual` | Generalizes scalar pairing to Hilbert codomain $E$; standard Lean axioms | `GENERALIZES` |
| Definition 6 (`OrliczSpacesVali.tex:386-393`) | `SatisfiesPaperDelta2`, `satisfiesPaperDelta2_iff_satisfiesDelta2` | $\Phi : [0,\infty) \to [0,\infty]$ | $\exists C > 0, \forall t \ge 0, \Phi(2t) \le C \Phi(t)$, equivalent to `SatisfiesDelta2` | `MeasureTheory.SatisfiesDelta2` | Exact equivalence proved; standard Lean axioms | `FAITHFUL` |
| Theorem 6 (`OrliczSpacesVali.tex:395-424`) | `riesz_orlicz_duality_rep`, `riesz_orlicz_duality_equiv`, `norm_riesz_orlicz_duality_equiv` | $\sigma$-finite $(\Omega,\mu)$, $N$-function $\Phi$ satisfying $\Delta_2$ | Unique integral representation and `OrliczSpace E (nComplement Φ) μ ≃L[ℝ] StrongDual ℝ (OrliczSpace E Φ μ)` with $\lVert g\rVert \le \lVert \Lambda_g\rVert \le 2 \lVert g\rVert$ | `MeasureTheory.OrliczSpace`, `StrongDual` | Instantiated on finite-dimensional Hilbert $E$ including $E = \mathbb{R}$; standard Lean axioms | `GENERALIZES` |
| Singular functionals remark (`OrliczSpacesVali.tex:426-431`) | `exists_not_mem_orliczClosure_of_not_delta2_volume`, `exists_singular_dualFunctional_of_not_delta2_volume`, `expSqNFunction`, `exists_singular_dualFunctional_expSq_volume` | $N$-function $\Phi$ failing $\Delta_2$ on $(\mathbb{R}, \mathrm{volume})$ | Existence of $\Lambda \in (L^\Phi)^*$ outside the image of $L^\Psi$, instantiated on $\Phi(t) = e^{t^2} - 1$ | `MeasureTheory.orliczClosure`, `StrongDual` | Non-vacuously inhabited on `expSqNFunction`; standard Lean axioms | `FAITHFUL` |
| Theorem 7 (`OrliczSpacesVali.tex:435-506`) | `dual_orliczSpace_complete` | Measure space $(\beta,\nu)$, $N$-function $\Psi$, normed space $F$ | `CompleteSpace (StrongDual ℝ (OrliczSpace F Ψ ν))` | `StrongDual`, `MeasureTheory.OrliczSpace` | Generalizes to arbitrary measure and normed codomain; standard Lean axioms | `GENERALIZES` |
| Theorem 8 (`OrliczSpacesVali.tex:509-522`) | `orliczSpace_reflexive_of_delta2`, `delta2_of_orliczSpace_reflexive_volume`, `orliczSpace_volume_reflexive_iff_delta2`, `reflexive_expSqOrlicz_dirac_not_delta2` | $\sigma$-finite $(\alpha,\mu)$ for sufficiency; $(\mathbb{R}, \mathrm{volume})$ for necessity | Surjectivity of `NormedSpace.inclusionInDoubleDualLi` iff $\Delta_2(\Phi) \wedge \Delta_2(\Psi)$ on $(\mathbb{R}, \mathrm{volume})$, plus Dirac counterexample | `NormedSpace.inclusionInDoubleDualLi`, `MeasureTheory.SatisfiesDelta2` | Atomic-measure necessity counterexample in `## Formalization Notes` §3; standard Lean axioms | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Theorem 9 (`OrliczSpacesVali.tex:529-543`) | `convexOn_integral_of_monotone` | Monotone non-decreasing $\phi : \mathbb{R} \to \mathbb{R}$, basepoint $a \in \mathbb{R}$ | `ConvexOn ℝ univ (fun x ↦ ∫ u in a..x, φ u)` | `ConvexOn`, `intervalIntegral` | Monotone functions are interval-integrable everywhere; standard Lean axioms | `FAITHFUL` |
| Orlicz-norm modular bounds (`OrliczSpacesVali.tex:545-574`) | `abs_integral_mul_le_paperOrliczNorm_mul_max_one_modular`, `integral_div_paperOrliczNorm_le_one` | $N$-function $\Phi$, $x \in L^\Phi(\mu)$, $\rho_\Psi(y) < \infty$ | $\lvert\int x y\rvert \le \lVert x\rVert_{(L^\Phi)} \max(1, \rho_\Psi(y))$ and $\rho_\Phi(x / \lVert x\rVert_{(L^\Phi)}) \le 1$ | `MeasureTheory.orliczModular`, `MeasureTheory.orliczDualNorm` | Guarded $\lVert x\rVert_{(L^\Phi)} > 0$ for division; standard Lean axioms | `GENERALIZES` |
| Theorem 10 (`OrliczSpacesVali.tex:576-629`) | `landau_memOrlicz_of_forall_integrable`, `landau_uniform_boundedness_norm`, `landau_uniform_boundedness_modular`, `landau_little_o_counterexample`, `landau_memOrlicz_of_modular_ball_integrable` | $\sigma$-finite $(\alpha,\mu)$, $N$-function $\Phi$, integrability / pointwise boundedness of $\int x y_n$ | Parts (i) & (iv) membership, uniform $O(1)$ bounds in (ii)–(iii), and counterexample to $o(1)$ on $(0, 1]$ | `MeasureTheory.MemOrlicz`, `MeasureTheory.orliczModular`, `MeasureTheory.luxemburgNorm` | $o(1)$ vs $O(1)$ discrepancy proved in `## Formalization Notes` §4; standard Lean axioms | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Asymptotic $\Delta_2$ claim (`OrliczSpacesVali.tex:631-649`) | `InPaperOrliczClass`, `orliczClass_eq_orliczSpace_of_asymptotic_delta2` | Finite measure space `[IsFiniteMeasure μ]`, $N$-function $\Phi$ with $\Phi(2t) \le C \Phi(t)$ for $t \ge U$ | `InPaperOrliczClass (toYoungFunction Φ) f μ ↔ MemOrlicz (toYoungFunction Φ) f μ` | `MeasureTheory.orliczModular`, `MeasureTheory.MemOrlicz` | Generalizes $(a, b)$ with $b - a < \infty$ to `[IsFiniteMeasure μ]`; standard Lean axioms | `GENERALIZES` |
| Section 3 & Definition 7 (`OrliczSpacesVali.tex:655-676`) | `orliczAmbientEmbed`, `orliczCompatibleCouple`, `orliczKFunctional`, `orliczKFunctional_eq_iInf`, `orlicz_real_interpolation_complete`, `orlicz_real_interpolation_norm_map_le` | $\sigma$-finite $(\alpha,\mu)$, $N$-functions $\Phi_0, \Phi_1$, `[NormedField 𝕜]`, $t \ge 0$ | Compatible couple in weighted $L^1$, $K$-functional variational formula, completeness, and $M_0^{1-\theta} M_1^\theta$ operator bound | `TauCeti.CompatibleCouple`, `TauCeti.CompatibleCouple.KMethodSpace` | Uses canonical `TauCeti` real interpolation functor; standard Lean axioms | `FAITHFUL` |
| Calderón–Lozanovskii & $L^p$ power example (`OrliczSpacesVali.tex:672-685`) | `memOrlicz_interpNFunction_of_ae_le`, `orlicz_calderon_lozanovskii_norm_le`, `interpNFunction_rpow_eq`, `orliczSpace_rpow_norm_eq_eLpNorm`, `orliczSpaceRpowLinearIsometryEquiv` | $N$-functions $\Phi_0, \Phi_1$ (or $\lvert t\rvert^{p_i}$ with $1 < p_i$), $\theta \in [0, 1]$ | Norm domination, power formula $(1-\theta)/p_0 + \theta/p_1$, and `OrliczSpace E (|·|^p) μ ≃ₗᵢ[ℝ] Lp E p μ` | `MeasureTheory.interpNFunction`, `MeasureTheory.Lp` | Exact linear isometry equivalence; standard Lean axioms | `FAITHFUL` |
| Complex interpolation & $\Delta_2$ (`OrliczSpacesVali.tex:687-702`) | `complexInterpYoungInv_eq`, `isNFunction_complexInterpYoung`, `satisfiesDelta2_complexInterpYoung`, `orliczComplexMethodToOrlicz`, `orliczToComplexMethod`, `orliczComplexMethodEquiv`, `norm_orliczComplexMethodEquiv`, `orlicz_complex_stein_interpolation_le` | $\sigma$-finite $(\alpha,\mu), (\beta,\nu)$, $N$-functions $\Phi_i, \Psi_i$, $\theta \in [0, 1]$ ($\Delta_2(\Phi_0) \wedge \Delta_2(\Phi_1)$ for reverse embedding and equivalence), analytic strip family $T(z)$ | Inverse formula $\Phi^{-1} = (\Phi_0^{-1})^{1-\theta} (\Phi_1^{-1})^\theta$, $\Delta_2$ inheritance, equivalence `[L^{Φ₀}, L^{Φ₁}]_θ ≃L[ℂ] L^Φ` with two-sided norm bounds $[1, 4]$, and Orlicz–Stein bound | `TauCeti.CompatibleCouple.ComplexMethodSpace`, `MeasureTheory.interpNFunction`, `Complex.HadamardThreeLines.verticalStrip` | Full Calderón complex-method space identification proved alongside Orlicz–Stein; standard Lean axioms | `FAITHFUL` |
| Definitions 8–9 (`OrliczSpacesVali.tex:706-726`) | `IsSublinearOn`, `IsSublinearOn.zero_ae`, `HasWeakType`, `interpSlope`, `interpIntercept`, `interpIntercept_eq_paper_formula` | Sublinear $T$ on domain $D$; distinct $\alpha_0 \ne \alpha_1$ in $[0, \infty)$ | Sublinearity properties, weak type $(p, q)$ ($0 < p \le q \le \infty$), and line $y = \varepsilon \omega + \gamma$ through $(\alpha_i, \beta_i)$ | `MeasureTheory.MemLp`, `MeasureTheory.eLpNorm` | Avoids $0/0$ at $\alpha_i = 0$ ($p_i = \infty$) while matching `(2.2)` for $\alpha_i \ne 0$; standard Lean axioms | `FAITHFUL` |
| Theorem 11 (`OrliczSpacesVali.tex:728-853`) | `memOrlicz_decomp_memLp_add_memLp`, `torchinsky_orlicz_marcinkiewicz_unit_ball`, `torchinsky_orlicz_marcinkiewicz` | Sublinear $T$ on $D \supseteq L^{p_0} \cup L^{p_1}$ of weak types $(p_i, q_i)$ ($0 < p_i \le q_i \le \infty$, $p_0 \ne p_1$, $q_0 \ne q_1$), $N$-functions $\Phi, \Psi$ satisfying `(2.4)`–`(2.6)` | $L^\Phi \subseteq L^{p_0} + L^{p_1} \subseteq D$ and $\exists K > 0$ such that $\int \Phi(\lvert f\rvert) \le 1 \implies \int \Psi(\lvert T f\rvert / 2K) \le 1$ and $\lVert T f\rVert_\Psi \le 2 K \lVert f\rVert_\Phi$ for all $f \in L^\Phi$ | `MeasureTheory.IsNFunction`, `MeasureTheory.nFunctionInv`, `MeasureTheory.MemOrlicz`, `MeasureTheory.eLuxemburgNorm` | All 4 $(q_0, q_1)$ finite/infinite orderings and $0 < p_0 \ne p_1$ proved without extra monotonicity assumptions on $\Phi$; standard Lean axioms | `FAITHFUL` |
