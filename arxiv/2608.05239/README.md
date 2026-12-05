# Persistence of Invariant Graphs for Twist Maps under Analytic Perturbations

## Source & Attribution

- **Title**: *Persistence of invariant graphs for twist maps under analytic perturbations*
- **Author(s)**: Qi Li, Yi Liu, Lin Wang
- **Copyright**: Copyright © 2026 Qi Li, Yi Liu, Lin Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.05239 (`arXiv:2608.05239v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, propositions, lemmas, theorems, remarks, and proofs in `Persistence_Analytic_IG_10.14.tex` (`arXiv:2608.05239v1`) inside `namespace Papers.arxiv_2608_05239`. Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or unproven conjecture hypotheses.

## Module Map

- [`Papers/arxiv_2608_05239.lean`](Papers/arxiv_2608_05239/): Public umbrella module re-exporting all submodules below.
- [`Papers/arxiv_2608_05239/Defs.lean`](Papers/arxiv_2608_05239/Defs.lean): Cylinder lifts, exact symplectic monotone twist diffeomorphisms, $C^0$-invariant graphs, Property $A_\omega$ rotational conjugacy, integrable and high-frequency perturbed twist maps with generating functions and explicit inverses, Gevrey-$(\gamma, L)$ and trigonometric polynomial spaces on $\mathbb{T}$ and $\mathbb{T} \times \mathbb{R}$, and stretched-exponential small-divisor bounds.
- [`Papers/arxiv_2608_05239/Arithmetic.lean`](Papers/arxiv_2608_05239/Arithmetic.lean): Continued-fraction convergent estimates (Proposition 2.1), Baire-category meagerness of $\Delta^\alpha$, geometric tail bounds (Lemma 2.2), pointwise characterization $\log q_{n+1} = O(q_n^{1/\alpha})$ and inclusions $\mathcal{BR}_\alpha \subsetneq \Delta^\alpha \subseteq \mathcal{BR}_1$ (Proposition 2.3), full Lebesgue measure and Hausdorff dimension one (Proposition 2.4), explicit binary-sequence family of $2^{\aleph_0}$ irrationals in $\Delta^\alpha \setminus \mathcal{BR}_\alpha$ with Lebesgue measure zero and Hausdorff dimension zero (Proposition 2.5), and stretched-exponential small-divisor bounds on $\Delta^\alpha$ (Subsection 4.1).
- [`Papers/arxiv_2608_05239/StripAlg.lean`](Papers/arxiv_2608_05239/StripAlg.lean): Complex horizontal strips $\mathbb{T}_r$, $1$-periodic bounded holomorphic functions $\mathcal{A}_r$, supremum norm $|\cdot|_r$, reality on $\mathbb{R}$, averages, Fourier coefficients, and the bundled Banach algebra `StripAlg r`.
- [`Papers/arxiv_2608_05239/StripCohomology.lean`](Papers/arxiv_2608_05239/StripCohomology.lean): Cauchy derivative estimates, mean-value bounds, exponential Fourier decay and series reconstruction on strips, difference operators $D_+, D_-, \Delta_\omega$, planar-to-scalar rotational conjugacy reduction, translation gauge symmetry, and quantitative $\exp(B t^{-\beta})$ bounds for $D_\pm w = g$ (Lemma 3.1).
- [`Papers/arxiv_2608_05239/NewtonStep.lean`](Papers/arxiv_2608_05239/NewtonStep.lean): Holomorphic periodic primitive on strips, exact compatibility identity $\langle (1 + u')[\Delta_\omega u - f(\mathrm{Id} + u)] \rangle = 0$, factorization of the linearized operator, and single-step quadratic error estimate (Proposition 3.2, Steps 1–2).
- [`Papers/arxiv_2608_05239/AnalyticNewton.lean`](Papers/arxiv_2608_05239/AnalyticNewton.lean): Iterative KAM/Newton scheme on shrinking strips $\mathbb{T}_{r + r \tau^j}$ and convergence to a real-analytic zero-average solution of $\Delta_\omega u = f(\mathrm{Id} + u)$ with derivative bounds (Proposition 3.2, Step 3).
- [`Papers/arxiv_2608_05239/RescaledForce.lean`](Papers/arxiv_2608_05239/RescaledForce.lean): Ultra-analytic Fourier decay, entire periodic extensions for $G^\gamma(\mathbb{T})$ ($0 \le \gamma < 1$), frequency-dependent strip norm bounds $|\varphi(N \cdot)|_{4s} \le F_0 \exp(F_1 (Ns)^{1/(1-\gamma)})$ (Subsection 4.2), exact derivative scaling of $\varphi(N_m \cdot)$, Gevrey-$\alpha$ convergence to $0$, and Gevrey-$(\alpha - \varepsilon)$ divergence to $+\infty$ (Subsection 4.4).
- [`Papers/arxiv_2608_05239/MainTheorem.lean`](Papers/arxiv_2608_05239/MainTheorem.lean): Optimal strip widths $s_m = \frac{1}{8} N_m^{-\sigma}$, uniform frequency threshold $N_*$, Picard contraction inverse $g_m$, Property $A_\omega$ for $\Psi_m = v_m \circ g_m$ (Subsection 4.3), headline Theorem 1 (`persistence_invariant_graph_analytic_perturbation`), and Remark 1.4 (`persistence_every_large_integer_frequency`, `persistence_convergent_denominators`).
