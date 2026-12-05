# Maximum Entropy Probability Distributions on Spheres with Fixed Mean Busemann Function and Holomorphic-Information-Geometric Model of Cognition (`arXiv:2609.20410v1`)

## Formalization Notes

The following mathematical statement discrepancies and formula adjustments were identified in the compiled LaTeX source of Vladimir Jaćimović, *Maximum entropy probability distributions on spheres with fixed mean Busemann function and holomorphic-information-geometric model of cognition* (`arXiv:2609.20410v1`, `Manuscript.tex`). Items 1–6 are accompanied by compiling counterexamples on genuine intended-domain carriers and sharp amended theorems in [`Errata.lean`](Papers/arxiv_2609_20410/Errata.lean); items 7–8 record two notation and formula adjustments formalized in [`BergmanGeometry.lean`](Papers/arxiv_2609_20410/BergmanGeometry.lean) and [`PoincareSphere.lean`](Papers/arxiv_2609_20410/PoincareSphere.lean).

### 1. Sign of Canonical Busemann Energy Levels, Log-Partition Derivatives, and Equilibrium Free Energy (Sections 2.2.3, 2.3.3, and 3.1)

- **Source statement**: With Busemann function $\beta_y(w) = \log \frac{1 - \|w\|^2}{\|y - w\|^2}$ (Eq. (12)) on the Poincaré ball and $\beta_\xi(z) = \log \frac{1 - \|z\|^2}{|1 - z^\dagger \xi|^2}$ (Eq. (25)) on the Bergman ball, and positive-exponent Boltzmann densities $p \propto \exp(\lambda \beta)$ (Eqs. (6), (15), and (28)), Eq. (18) and Eq. (31) write $\mathbb{E}[\beta] = -\frac{\partial}{\partial \lambda} \log Z(\lambda)$, leading to $\mathbb{E}[\beta] = \log(1 - \|w\|^2) \le 0$ at $d = 2$ (Section 2.2.3, following Proposition 3) and $\mathbb{E}[\beta_\xi(z)] = \log(1 - \|z\|^2) \le 0$ in Proposition 5 (Section 2.3.3). Similarly, in Section 3.1 (Eq. (32), leading to Corollary 2), the variational free energy $\mathcal{F}(p) = \int \beta_\xi(z) p(\xi)\,d\sigma(\xi) - \lambda^{-1} H(p)$ has the opposite sign on the potential term relative to the positive-exponent minimizer $p(\xi \mid \lambda, z) \propto \exp(\lambda \beta_\xi(z))$. Moreover, in the equilibrium calculation following Eq. (32), the text writes $Z(m, \|z\|^2) = (1 - \|z\|^2)^{-m}$ (omitting the $(1 - \|z\|^2)^m$ prefactor in Eq. (27)) and equates $\mathcal{F}_{\min} = \log(1 - \|z\|^2)$ to $-K(z, \bar{z})$ (where $K$ is the Bergman kernel Eq. (20)).
- **Note**: Because $Z(\lambda) = \int \exp(\lambda \beta)\,d\sigma$, differentiating $+\log Z(\lambda)$ gives $+\frac{\partial}{\partial \lambda} \log Z(\lambda) = \mathbb{E}_{p_\lambda}[\beta]$. On the circle ($d = 2$, $w = r e^{i\Phi}$ with $0 < r < 1$), the wrapped Cauchy density has expected Busemann value $-\log(1 - r^2) > 0$ (matching Section 2.1.1 and Corollary 1), whereas $\log(1 - r^2) < 0$. In Section 3.1, combining Eq. (27) and Eq. (29) at $\lambda = m$ yields the normalized partition function $Z(m, \|z\|^2) = (1 - \|z\|^2)^m (1 - \|z\|^2)^{-m} = 1$ (so the normalized equilibrium free energy is $0$), while the unnormalized partition function ${}_2F_1(m, m; m; \|z\|^2) = (1 - \|z\|^2)^{-m}$ gives the equilibrium value $\log(1 - \|z\|^2)$, which is the negative of the Kähler potential $-\log(1 - \|z\|^2)$ rather than $-K(z, z) = -\frac{1}{(m+1)(1 - \|z\|^2)^{m+1}}$.
- **Lean formalization**: `erratum1_circle_energy_sign_counterexample` (disproof at $r = 1/2, \Phi = 0$), `erratum1_circle_energy_repaired`, `erratum1_poincare_disc_log_partition_deriv`, and `erratum1_bergman_log_partition_deriv` in [`Errata.lean`](Papers/arxiv_2609_20410/Errata.lean); `paperBusemannFreeEnergy_neg_gibbs_minimizes` in [`Entropy.lean`](Papers/arxiv_2609_20410/Entropy.lean); and `busemannFreeEnergy_cauchyBergman_eq_zero`, `busemannFreeEnergy_cauchyBergman_unnorm_eq_log`, and `canonicalFreeEnergy_potential_eq_log` in [`BergmanSphere.lean`](Papers/arxiv_2609_20410/BergmanSphere.lean).

### 2. Missing Dimension Exponent $d$ in the Poincaré Möbius Jacobian (Section 2.2.1, Eq. (11))

- **Source statement**: For $w = h_b(x)$ on the $d$-dimensional Poincaré ball $\mathbb{B}^d$, Eq. (11) states
  $$J(x, w) = \frac{1 - \|b\|^2}{\rho(x, b)^d} = \frac{(1 - \|w\|^2)^d}{(1 - \|x\|^2)^d}.$$
- **Note**: Since $1 - \|h_b(x)\|^2 = \frac{(1 - \|b\|^2)(1 - \|x\|^2)}{\rho(x, b)}$ (Section 2.2.1, unnumbered display following Eq. (10)), raising to the $d$-th power yields $\frac{(1 - \|w\|^2)^d}{(1 - \|x\|^2)^d} = \frac{(1 - \|b\|^2)^d}{\rho(x, b)^d}$; the numerator of the middle expression omits the exponent $d$.
- **Lean formalization**: `erratum2_poincare_jacobian_counterexample` (at $d = 2, x = 0, b = (1/2, 0)$) and `erratum2_poincare_jacobian_repaired` in [`Errata.lean`](Papers/arxiv_2609_20410/Errata.lean).

### 3. Quadratic Term Sign at $d = 4$ and Proposition 7 for $d \ge 3$ (Section 2.2.3 and Appendix Proposition 7, Eq. (39))

- **Source statement**: In Section 2.2.3 (the $d = 4$ bullet following Proposition 3), the canonical energy formula Eq. (19), $\log(1 - \|w\|^2) - P_1(\|w\|^2)$, is evaluated as $\log(1 - \|w\|^2) + 2\|w\|^2 + \|w\|^4 / 2$. Proposition 7 (Appendix) states that for every integer $d$,
  $$\left.\frac{\partial}{\partial \lambda} \, {}_2F_1\left(\lambda, \lambda - \frac{d-2}{2}; \frac{d}{2}; r^2\right)\right|_{\lambda = d-1} = -\frac{2\log(1 - r^2)}{(1 - r^2)^{d-1}} + \frac{P_{d-3}(r^2)}{(1 - r^2)^{d-1}},$$
  where $P_{d-3}(x) = \sum_{j=1}^{d-2} \frac{1}{j} \sum_{k=1}^j (-1)^k \binom{j}{k} x^k = \sum_{j=1}^{d-2} \frac{(1 - x)^j - 1}{j}$ (Eq. (39)).
- **Note**:
  1. For $d = 4$, $P_1(x) = (-x) + \frac{(1 - x)^2 - 1}{2} = -2x + \frac{x^2}{2}$, so $\log(1 - \|w\|^2) - P_1(\|w\|^2) = \log(1 - \|w\|^2) + 2\|w\|^2 - \|w\|^4 / 2$ (minus $\|w\|^4 / 2$).
  2. For $d \ge 3$, the series-rearrangement step leading to Eq. (41) in the proof of Proposition 7 has denominator $d/2 + k$ (half-integer for odd $d$) and upper limit $n - 1$ rather than $d - 2$; the closed form stated in Proposition 7 holds at $d = 2$ but fails for $d \ge 3$ (for instance at $d = 3, r = 1/2$, where the derivative involves $\log((1+r)/(1-r)) / (2r)$).
- **Lean formalization**: `erratum3_dim4_energy_counterexample`, `erratum3_dim4_energy_repaired`, `erratum3_appendix_prop2_counterexample` ($d = 3, r = 1/2$), `erratum3_appendix_prop2_repaired`, and `erratum3_appendix_prop2_dim4_repaired` in [`Errata.lean`](Papers/arxiv_2609_20410/Errata.lean), alongside closed-form `hasDerivAt_twoF1_poincare_even` and `hasDerivAt_twoF1_poincare_three` in [`Hypergeometric.lean`](Papers/arxiv_2609_20410/Hypergeometric.lean).

### 4. Exponents in the Bhattacharyya–Berezin Identity and Normalized Bergman Kernel (Section 3.2, Eqs. (35) and (36))

- **Source statement**: Eq. (35) writes
  $$\mathrm{BhattC}(z_1, z_2) = \left(\frac{(1 - \|z_1\|^2)(1 - \|z_2\|^2)}{|1 - z_1^\dagger z_2|^2}\right)^{m/2} = B(z_1, z_2),$$
  and Remark 7 (Eq. (36)) writes
  $$K_{nB}(z, \zeta) = \frac{K(z, \zeta)}{\sqrt{K(z, z)}\sqrt{K(\zeta, \zeta)}} = \left(\frac{(1 - \|z\|^2)(1 - \|\zeta\|^2)}{1 - z^\dagger \zeta}\right)^m.$$
- **Note**: By Eq. (33), $B(z_1, z_2) = \left(\frac{(1 - \|z_1\|^2)(1 - \|z_2\|^2)}{|1 - z_1^\dagger z_2|^2}\right)^m$ has exponent $m$, so the middle expression with exponent $m/2$ equals $\sqrt{B(z_1, z_2)}$ rather than $B(z_1, z_2)$, while the squared modulus of the holomorphic Szegő overlap (`szegoOverlap`) equals $B(z_1, z_2)$ identically. Likewise, for $K(z, \zeta) = \frac{1}{m+1}(1 - \langle z, \zeta\rangle)^{-(m+1)}$ (Eq. (20)) and the coherent-state coefficients $\phi^{(\alpha)}$ in Remark 7, the normalized Bergman kernel equals $\left(\frac{\sqrt{(1 - \|z\|^2)(1 - \|\zeta\|^2)}}{1 - z^\dagger \zeta}\right)^{m+1}$.
- **Lean formalization**: `erratum4_bhattacharyya_berezin_counterexample`, `erratum4_bhattacharyya_berezin_repaired`, `erratum4_szego_overlap_repaired`, `erratum4_normalized_bergman_counterexample`, and `erratum4_normalized_bergman_repaired` in [`Errata.lean`](Papers/arxiv_2609_20410/Errata.lean).

### 5. Leading Sign in Proposition 6 (Appendix)

- **Source statement**: Proposition 6 (Appendix) states
  $$\left.\frac{\partial}{\partial \lambda} \, {}_2F_1(\lambda, \lambda; m, r^2)\right|_{\lambda = m} = 2 \frac{\log(1 - r^2)}{(1 - r^2)^m}.$$
- **Note**: As obtained at the end of the proof of Proposition 6 and used in Section 2.3.3 (following Eq. (31)), differentiating $(1 - r^2)^{-\lambda_1}$ at $\lambda_1 = m$ produces a minus sign: $-2 \frac{\log(1 - r^2)}{(1 - r^2)^m}$.
- **Lean formalization**: `erratum5_appendix_prop1_counterexample` ($m = 1, r = 1/2$) and `erratum5_appendix_prop1_repaired` in [`Errata.lean`](Papers/arxiv_2609_20410/Errata.lean).

### 6. Laplace–Beltrami Operator and $M$-Harmonicity of Interior Berezin Sections (Section 3.3)

- **Source statement**: Section 3.3 (first unnumbered display equation) writes $\triangle_M = 4(1 - \|z\|^2)\sum (\delta_{jk} - z_j \bar{z}_k)\frac{\partial^2}{\partial z_j \partial z_k}$ and states that interior Berezin kernel sections $B(\cdot, u)$ ($u \in \mathbb{B}_{\mathbb{C}}^m$) are annihilated by $\triangle_M$.
- **Note**: The invariant Bergman Laplace–Beltrami operator contracts the mixed complex Hessian $\frac{\partial^2}{\partial z_j \partial \bar{z}_k}$ rather than $\frac{\partial^2}{\partial z_j \partial z_k}$, and annihilates the boundary Poisson–Szegő / Cauchy–Bergman kernels $z \mapsto p(\xi \mid z)$ ($\xi \in \partial \mathbb{B}_{\mathbb{C}}^m$), whereas interior Berezin sections $z \mapsto B(z, u)$ ($u \in \mathbb{B}_{\mathbb{C}}^m$) satisfy $\triangle_M (B(\cdot, u))(z) = -4 m^2 (1 - \|m_u(z)\|^2) B(z, u) \ne 0$.
- **Lean formalization**: `erratum6_mLaplacian_berezinKernel_counterexample` ($m = 1, z = u = 0$) and `erratum6_mLaplacian_cauchyBergman_repaired` in [`Errata.lean`](Papers/arxiv_2609_20410/Errata.lean) and [`CognitionRKHS.lean`](Papers/arxiv_2609_20410/CognitionRKHS.lean).

### 7. Inner-Product Order in the Bergman Orthogonal Projection and Möbius Automorphism (Section 2.3.1, Eq. (21))

- **Source statement**: Section 2.3.1 writes the orthogonal projection onto $\mathbb{C} a$ as $P_a(z) = \frac{(z^\dagger a) a}{\|a\|^2}$ and Eq. (21) writes $m_a(z) = \frac{a - P_a z - s_a Q_a z}{1 - z^\dagger a}$.
- **Note**: Orthogonal projection onto $\mathbb{C} a$ requires the inner product $\langle a, z \rangle = a^\dagger z$, i.e., $P_a(z) = \frac{(a^\dagger z) a}{\|a\|^2}$ and $m_a(z) = \frac{a - P_a z - s_a Q_a z}{1 - a^\dagger z}$, which also matches Eq. (24) ($|1 - a^\dagger z|^2$).
- **Lean formalization**: `bergmanProj`, `bergmanMobius`, `bergmanMobius_involutive`, and `one_sub_norm_sq_bergmanMobius` in [`BergmanGeometry.lean`](Papers/arxiv_2609_20410/BergmanGeometry.lean).

### 8. Denominator Square in the Spherical Cauchy Fisher Information (Section 2.2.3, Remark 4)

- **Source statement**: Remark 4 writes the Fisher information matrix for the spherical Cauchy family as $F_{sC}(w) = \frac{(d-1)^2}{d} \frac{4}{(1 - \|w\|^2)} I$, stating that the information manifold is isomorphic to the Poincaré ball up to the multiplier $(d-1)^2 / d$.
- **Note**: By Eq. (8), the Poincaré metric tensor is $g_w = \frac{4 g_E}{(1 - \|w\|^2)^2}$, so the proportional Fisher information matrix has squared denominator $(1 - \|w\|^2)^2$: $F_{sC}(w) = \frac{(d-1)^2}{d} \frac{4}{(1 - \|w\|^2)^2} I$.
- **Lean formalization**: `sphericalCauchyFisherFactor` in [`PoincareSphere.lean`](Papers/arxiv_2609_20410/PoincareSphere.lean).

## Source & Attribution

- **Title**: *Maximum Entropy Probability Distributions on Spheres with Fixed Mean Busemann Function and Holomorphic-Information-Geometric Model of Cognition*
- **Author(s)**: Vladimir Jacimovic
- **Copyright**: Copyright © 2026 Vladimir Jacimovic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.20410 (`arXiv:2609.20410v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all formalizable mathematical definitions, propositions, corollaries, remarks, and Appendix hypergeometric derivative calculations in Vladimir Jaćimović's preprint `arXiv:2609.20410v1`. All results—including the higher-dimensional spherical hypergeometric normalizing integrals on $\mathbb{S}^{d-1}$ and $\partial\mathbb{B}_{\mathbb{C}}^m$—are proved unconditionally in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and are isolated inside `namespace Papers.arxiv_2609_20410`.

Qualitative socio-political and cognitive commentary in Sections 4.1, 4.3, and 5 is outside the mathematical scope of the formalization. Eight mathematical statement notes identified in `arXiv:2609.20410v1` during formalization—six with compiling counterexamples on genuine carriers and sharp amended theorems in [`Errata.lean`](Papers/arxiv_2609_20410/Errata.lean), plus two notation and formula adjustments—are documented in `## Formalization Notes`.

## Module Structure

| Module | Paper Section(s) | Formalized Content |
|:--- |:--- |:--- |
| [`Entropy.lean`](Papers/arxiv_2609_20410/Entropy.lean) | §2 (Eqs. (3)–(4)), §3.1 (Eq. (32)) | Differential Shannon entropy, probability density predicate, Gibbs' inequality and global MaxEnt optimality (`shannonEntropy_le_gibbsExpDensity`), Busemann variational free energy minimization (`busemannFreeEnergy_gibbsExpDensity_le`, `paperBusemannFreeEnergy`), and Kullback–Leibler divergence bridge. |
| [`Hypergeometric.lean`](Papers/arxiv_2609_20410/Hypergeometric.lean) | §2.1.1, §2.2.3 (Eq. (16)), §2.3.3 (Eq. (29)), Appendix (Propositions 6–7, Eq. (39)) | Gauss hypergeometric series `₂F₁` specializations, canonical energy polynomial `canonicalEnergyPoly`, even-dimension closed-form polynomial `poincareEvenPoly`, Proposition 6 diagonal parameter derivative (`hasDerivAt_twoF1_diag`), and Proposition 7 Poincaré parameter derivatives (`hasDerivAt_twoF1_poincare`, `hasDerivAt_twoF1_poincare_even`, `hasDerivAt_twoF1_poincare_three`). |
| [`CircleMaxEnt.lean`](Papers/arxiv_2609_20410/CircleMaxEnt.lean) | §1 (Eq. (1)), §2.1 (Eqs. (5)–(7), Proposition 1, Corollary 1, Remark 1) | Modified Bessel function $I_0$ and von Mises density, circle Busemann potential, hypergeometric normalization integral `integral_circle_kernel_eq_twoF1`, Jones–Pewsey MaxEnt optimality (Proposition 1), wrapped Cauchy distribution and conformal barycenter property (Corollary 1), and cardioid specialization (Remark 1). |
| [`PoincareSlice.lean`](Papers/arxiv_2609_20410/PoincareSlice.lean), [`PoincareIntegral.lean`](Papers/arxiv_2609_20410/PoincareIntegral.lean), [`PoincareSphere.lean`](Papers/arxiv_2609_20410/PoincareSphere.lean) | §1 (Eq. (2)), §2.2 (Eqs. (8)–(19), Propositions 2–3, Remarks 2–4) | Normalized Haar-induced spherical probability measure on `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1`, von Mises–Fisher density, Poincaré ball metric and Möbius isometries, axial spherical slice and hypergeometric normalizing integral `integral_exp_poincareBusemann`, Busemann MaxEnt family on $\mathbb{S}^{d-1}$ (Proposition 2), zero-temperature convergence (Remark 3), spherical Cauchy family and Möbius transformation law (Proposition 3), and Fisher information scaling (Remark 4). |
| [`BergmanGeometry.lean`](Papers/arxiv_2609_20410/BergmanGeometry.lean), [`BergmanSlice.lean`](Papers/arxiv_2609_20410/BergmanSlice.lean), [`BergmanIntegral.lean`](Papers/arxiv_2609_20410/BergmanIntegral.lean), [`BergmanSphere.lean`](Papers/arxiv_2609_20410/BergmanSphere.lean) | §2.3 (Eqs. (20)–(31), Propositions 4–5, Remarks 5–6), §3.1–3.2 (Eqs. (32)–(36), Corollary 2, Remark 7) | Normalized spherical probability measure on `Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1`, Bergman kernel, Bergman metric, holomorphic Möbius automorphisms, complex spherical normalizing integral `integral_exp_bergmanBusemann`, Busemann MaxEnt family on $\partial\mathbb{B}_{\mathbb{C}}^m$ (Proposition 4), Cauchy–Bergman family and canonical energy level (Proposition 5), equilibrium free energy (Corollary 2), Berezin kernel, Bhattacharyya and Szegő overlaps, and normalized Bergman kernel (Remark 7). |
| [`CognitionRKHS.lean`](Papers/arxiv_2609_20410/CognitionRKHS.lean) | §3.3, §4.1–4.3 (Eqs. (37)–(38)) | Positive semi-definiteness of the Berezin kernel, Hilbert space completion `BerezinRKHS`, continuous reproducing point evaluations, Poisson–Berezin boundary integral (`poissonBerezinIntegral_one`), invariant Laplace–Beltrami symbol $\triangle_M$, single-anchor and multi-anchor minimal collective cognitive effort representer theorems, Gram linear system, Calabi's diastasis, and holomorphic barycenter objective. |
| [`Errata.lean`](Papers/arxiv_2609_20410/Errata.lean) | All sections | Compiling counterexamples on genuine intended-domain carriers and sharp amended theorems for the six statement discrepancies (items 1–6) documented in `## Formalization Notes`. |
