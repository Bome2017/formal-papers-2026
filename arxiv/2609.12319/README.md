# Seshadri Slope $\mathrm{K}$-Semistability for the Blow-up of Projective Space along a Linear Subspace

Lean 4 formalization of Nathan Grieve, *Seshadri slope $\mathrm{K}$-semistability for the blow-up of projective space along a linear subspace* (`arXiv:2609.12319`, submitted 2026-09-11).

## Scope & Verification

All definitions, lemmas, propositions, theorems, corollaries, and worked examples from the compiled paper (`Slope-K-stab-PP_n-Calculations-11-Sept-2026.tex`) are formalized in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

In particular, the bridge from the deformation to the normal cone test configuration to the slope difference $\mu(L_\epsilon) - \mu_c(L_\epsilon; E)$ (cited from Grieve, *CM-line bundles and slope K-semistability for big and nef line bundles along subschemes*, Asian J. Math. 29 (2025), no. 6, 703–710) is proved directly under standard Lean axioms via the compactified deformation-to-the-normal-cone Chow ring $A^\bullet_{\mathbb{R}}(\mathrm{Bl}_{E \times \{0\}}(X \times \mathbb{P}^1))$, the Paul–Tian Chow–Mumford degree (`AlgebraicGeometry.paulTianCmDegree`), and the Donaldson–Futaki invariant (`AlgebraicGeometry.donaldsonFutakiInvariant`).

All declarations live inside `namespace Papers.arxiv_2609_12319`. See [Formalization Notes](#formalization-notes) for two minor typographical misstatements in the source preprint documented with compiling counterexamples.

## Module Map

| Module | Contents | Paper correspondence |
| :--- | :--- | :--- |
| [`Papers/arxiv_2609_12319.lean`](Papers/arxiv_2609_12319/) | Top-level re-export umbrella | — |
| [`BundleGeometry.lean`](Papers/arxiv_2609_12319/BundleGeometry.lean) | Scheme-theoretic $\pi : \mathbb{P}(\mathcal{E}) \to \mathbb{P}^s$, line bundles $L_0$, $\pi^*\mathcal{O}_{\mathbb{P}^s}(1)$, Picard classes $M, N, E, K$, and closed immersion $\mathbb{P}(\mathcal{O}_{\mathbb{P}^s}^{\oplus r}) \hookrightarrow \mathbb{P}(\mathcal{E})$ | §§1–3 setup |
| [`ChowRing.lean`](Papers/arxiv_2609_12319/ChowRing.lean) | Grothendieck Chow rings $A^\bullet_R(\mathbb{P}^s)$ and $A^\bullet_R(\mathbb{P}(\mathcal{E}))$, top intersection degree, binomial intersection formulas, big-and-nef positivity, numerical nef cone, Seshadri nef threshold $\epsilon(L_\epsilon; E) = 1 - \epsilon$ | §2 (Chow ring & Seshadri threshold) |
| [`SlopeInvariants.lean`](Papers/arxiv_2609_12319/SlopeInvariants.lean) | Slope invariants $\alpha_0(t)$, $\alpha_0'(t)$, $\alpha_1(t)$, $\mu(L_\epsilon)$, $\mu_c(L_\epsilon; E)$, Beta integral, $\epsilon = 0$ closed-form integrals, deformation-to-the-normal-cone Chow ring, Paul–Tian CM degree & Donaldson–Futaki bridge | §2 & §1 (Theorem 1.1 bridge) |
| [`Examples.lean`](Papers/arxiv_2609_12319/Examples.lean) | Explicit rational-function slope calculations and stability dichotomies for $\mathbb{F}_a$, $\mathbb{F}_1$, $\mathbb{F}_2$, and $\mathrm{Bl}_{\mathbb{P}^1}(\mathbb{P}^3)$ | Examples 2.1, 2.2, 2.3 |
| [`MainResults.lean`](Papers/arxiv_2609_12319/MainResults.lean) | Lemmas 3.2 and 3.3, Theorem 3.1 (eq. (3.1)), Theorem 1.1, Corollary 1.2, joint non-vacuity witness on $\mathrm{Bl}_{\mathbb{P}^1}(\mathbb{P}^3)$, and errata counterexamples | §1 (Thm 1.1, Cor 1.2), §3 (Thm 3.1, Lemmas 3.2–3.3) |

## Source & Attribution

- **Title**: *Seshadri slope $\mathrm{K}$-semistability for the blow-up of projective space along a linear subspace*
- **Author(s)**: Nathan Grieve
- **Copyright**: Copyright © 2026 Nathan Grieve (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.12319 (`arXiv:2609.12319`); arXiv math.AG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source: Nathan Grieve, *Seshadri slope $\mathrm{K}$-semistability for the blow-up of projective space along a linear subspace*, `arXiv:2609.12319` (`Slope-K-stab-PP_n-Calculations-11-Sept-2026.tex`).

The two items below are minor typographical misstatements in the compiled source that do not affect the proofs or conclusions of Section 3 (Theorem 3.1, Lemmas 3.2–3.3) or the worked examples (Examples 2.1–2.3).

### 1. Integrand index in Equation (2.1) (`\label{big:nef:slope}`, line 284)

- **Compiled source**: Equation (2.1) (Section 2, line 284) displays
  $$\mu_1(L_0; E) = \frac{\int_0^1 \left(\alpha_0(L_0; E, t) + \frac{\alpha_0'(L_0; E, t)}{2}\right)\,\mathrm{d}t}{\int_0^1 \alpha_0(L_0; E, t)\,\mathrm{d}t},$$
  writing $\alpha_0(L_0; E, t)$ in the numerator where the definition in Section 2 (line 235) and the proof of Theorem 3.1 (lines 542–546) use $\alpha_1(L_0; E, t)$.
- **Counterexample**: Under all standing assumptions ($r = 1$, $s = 1$, $a = 1$), $\int_0^1 \alpha_0(L_0; E, t)\,\mathrm{d}t = \frac{1}{3}$ and $\int_0^1 \frac{\alpha_0'(L_0; E, t)}{2}\,\mathrm{d}t = -\frac{1}{4}$, so the displayed right-hand side evaluates to $\frac{1/3 - 1/4}{1/3} = \frac{1}{4}$, whereas $\mu_1(L_0; E) = 3$. Formalized in `Papers.arxiv_2609_12319.erratum_eq_big_nef_slope_counterexample` (`MainResults.lean`).
- **Repair**: Replace $\alpha_0(L_0; E, t)$ by $\alpha_1(L_0; E, t)$ in the numerator, matching the definition in Section 2 (line 235) and the calculation in Theorem 3.1 (`slopeMuAlong_def`, `slopeMuAlong_one_zero`).

### 2. Ambient projective space dimension in Theorem 1.1 (`\label{big:and:nef:blow:up:PP:n}`, line 180) and Abstract (line 151)

- **Compiled source**: The Abstract (line 151) and Theorem 1.1 (line 180) write $\mathbb{P}(\mathcal{E}) \simeq \mathrm{Bl}_{\mathbb{P}^{r-1}}(\mathbb{P}^s)$ ("the blowing-up of $\mathbb{P}^s$ along an $r - 1$ plane") for $\mathcal{E} = \mathcal{O}_{\mathbb{P}^s}^{\oplus r} \oplus \mathcal{O}_{\mathbb{P}^s}(1)$, whereas Section 2 (line 212) records $\dim \mathbb{P}(\mathcal{E}) = n := r + s$ and Section 3 (lines 453–455) states the identification correctly as $\mathbb{P}(\mathcal{E}) \xrightarrow{|\mathcal{O}_{\mathbb{P}(\mathcal{E})}(1)|} \mathbb{P}^n$, the blowing-up of $\mathbb{P}^n$ ($n = r + s$) along a $\mathbb{P}^{r-1}$.
- **Counterexample**: For every $r \ge 1$ and $s \ge 1$, $\dim \mathbb{P}(\mathcal{E}) = r + s \neq s$ (for example, when $r = 2, s = 1$ as in Example 2.3, $\mathbb{P}(\mathcal{O}_{\mathbb{P}^1}^{\oplus 2} \oplus \mathcal{O}_{\mathbb{P}^1}(1)) \simeq \mathrm{Bl}_{\mathbb{P}^1}(\mathbb{P}^3)$ has dimension $3 \neq 1$, and in $A^\bullet_{\mathbb{R}}(\mathbb{P}(\mathcal{E}))$ one has $\int M^s = 0$ while $\int M^{r+s} > 0$). Formalized in `Papers.arxiv_2609_12319.erratum_blow_up_dim_counterexample` (`MainResults.lean`).
- **Repair**: Replace $\mathrm{Bl}_{\mathbb{P}^{r-1}}(\mathbb{P}^s)$ by $\mathrm{Bl}_{\mathbb{P}^{r-1}}(\mathbb{P}^n)$ with $n = r + s$, as in Section 3 (lines 453–455) and Example 2.3 (`theorem_big_and_nef_blow_up_PP_n`, `theorem_big_and_nef_blow_up_PP_n_bundle`).
