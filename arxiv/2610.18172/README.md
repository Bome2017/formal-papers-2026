# Numerical simulation of biological capsules based on interface-fitted polygonal meshes

Lean 4 formalization of Daniele A. Di Pietro, Simon Mendez, and Aurelio E. Spadotto, *Numerical simulation of biological capsules based on interface-fitted polygonal meshes* (`arXiv:2610.18172v1`).

## Formalization Notes

The notes below record mathematical sign, missing-factor, and typographical discrepancies identified in Daniele A. Di Pietro, Simon Mendez, and Aurelio E. Spadotto, *Numerical simulation of biological capsules based on interface-fitted polygonal meshes* (`arXiv:2610.18172v1`), together with their Lean 4 counterexamples and amended theorems in `namespace Papers.arxiv_2610_18172`.

### 1. Curvilinear Divergence Integration by Parts Sign (Eq. (7), Section 3.1)

- **Printed statement**: Equation (7) writes
  $$(\mathrm{div}_\gamma \sigma, z)_\gamma = -(\sigma, \nabla_\gamma z)_\gamma - (\sigma, z \otimes k \hat{n}_\gamma)_\gamma.$$
- **Note**: Under the Frenet–Serret convention $\frac{d\hat{t}_\gamma}{d\eta} = -k \hat{n}_\gamma$ defined in Section 2, differentiating $\sigma \hat{t}_\gamma \cdot z$ along a closed arc-length curve $\gamma$ gives
  $$\frac{d}{d\eta}(\sigma \hat{t}_\gamma \cdot z) = (\mathrm{div}_\gamma \sigma) \cdot z + \sigma : \left(\frac{dz}{d\eta} \otimes \hat{t}_\gamma\right) + \sigma : \left(z \otimes \frac{d\hat{t}_\gamma}{d\eta}\right) = (\mathrm{div}_\gamma \sigma) \cdot z + \sigma : \nabla_\gamma z - \sigma : (z \otimes k \hat{n}_\gamma).$$
  Integrating over $\gamma$ yields a **plus** sign on the curvature term:
  $$(\mathrm{div}_\gamma \sigma, z)_\gamma = -(\sigma, \nabla_\gamma z)_\gamma + (\sigma, z \otimes k \hat{n}_\gamma)_\gamma.$$
  For tangential stress tensors $\sigma = (\sigma \cdot \hat{t}_\gamma) \otimes \hat{t}_\gamma$, the normal contraction vanishes identically, so Equations (8a) and (8b) are unaffected.
- **Lean witness & repair** ([`CurvilinearMembrane.lean`](Papers/arxiv_2610_18172/CurvilinearMembrane.lean)):
  - Counterexample: `div_ipp_printed_sign_counterexample` (evaluated on a circle of radius $R > 0$ with the constant identity tensor $\sigma = \mathcal{I}_2$ and $z = \hat{n}_\gamma$, where the true identity gives $0 = -2\pi + 2\pi$ while the printed minus sign yields $-4\pi \neq 0$).
  - Repair: `curveL2InnerVec_intrinsicDivTensor_eq` and `curveL2InnerVec_intrinsicDivTensor_of_tangential`.

### 2. Bending Virtual-Work Sign Convention (Section 2, Eqs. (2)–(3))

- **Printed statement**: Section 2 writes $\int_\gamma (f_{\mathrm{bnd}} \cdot \delta\gamma)\,d\eta = \delta E = \left.\frac{d}{d\varepsilon} E(\gamma + \varepsilon \delta\gamma)\right|_{\varepsilon = 0}$ alongside $E(\gamma) = \frac{\lambda_{\mathrm{bnd}}}{2}\int_\gamma k^2\,d\eta$ (Eq. (2)) and $f_{\mathrm{bnd}} = \lambda_{\mathrm{bnd}}(\frac{1}{2}k^3 + \Delta_\gamma k)\hat{n}_\gamma$ (Eq. (3)).
- **Note**: Under the outward normal convention $\hat{n}_\gamma$ (Section 2), an outward radial expansion $\delta\gamma = \hat{n}_\gamma$ of a circle of radius $R > 0$ decreases curvature $k = 1/R$ and decreases $E(\gamma) = \pi \lambda_{\mathrm{bnd}} / R$, giving $\delta E = -\pi \lambda_{\mathrm{bnd}} / R^2$, whereas $\int_\gamma f_{\mathrm{bnd}} \cdot \hat{n}_\gamma\,d\eta = +\pi \lambda_{\mathrm{bnd}} / R^2$. Thus the restoring bending force $f_{\mathrm{bnd}}$ satisfies $\int_\gamma (f_{\mathrm{bnd}} \cdot \delta\gamma)\,d\eta = -\delta E(\gamma)$.
- **Lean witness & repair** ([`CurvilinearMembrane.lean`](Papers/arxiv_2610_18172/CurvilinearMembrane.lean)):
  - Counterexample: `bending_virtual_work_sign_circle_counterexample`.
  - Repair: `curveL2InnerVec_bendingForceDensity_circleCurve_eq_neg_deriv`.

### 3. Interface Traction Jump Sign Convention (Section 2, Eq. (6))

- **Printed statement**: Section 2 defines $[\phi]_\gamma \coloneq \phi|_{\partial\Omega_{\mathrm{int}}} - \phi|_{\partial\Omega_{\mathrm{ext}}}$, while the local force-balance equations in Section 2 and Eq. (6) write $[\sigma]_\gamma \cdot \hat{n}_\gamma + f_\gamma = 0$.
- **Note**: With $\hat{n}_\gamma$ pointing outward from $\Omega_{\mathrm{int}}$ into $\Omega_{\mathrm{ext}}$ (Section 2), the outward unit normal to $\Omega_{\mathrm{ext}}$ along $\gamma$ is $-\hat{n}_\gamma$. Applying the divergence theorem to a control volume $X$ split by $\gamma$ gives
  $$\int_{X \cap \Omega_{\mathrm{int}}} \nabla \cdot \sigma + \int_{X \cap \Omega_{\mathrm{ext}}} \nabla \cdot \sigma + \int_{X \cap \gamma} (-[\sigma]_\gamma \cdot \hat{n}_\gamma + f_\gamma) = 0,$$
  so local force balance reads $-[\sigma]_\gamma \cdot \hat{n}_\gamma + f_\gamma = 0$ (equivalently $[\sigma]_\gamma \cdot \hat{n}_\gamma = f_\gamma$). In quiescent flow ($v = 0$, $\sigma = -p\mathcal{I}$), this yields $p_{\mathrm{int}} - p_{\mathrm{ext}} = -f_\gamma \cdot \hat{n}_\gamma$, which agrees with both stationary benchmarks `(T1)` and `(T2)` in Section 4.1 (Eqs. (16)–(17): $f_\gamma = -\frac{\lambda\varepsilon}{R}\hat{n}_\gamma \implies p_{\mathrm{int}} - p_{\mathrm{ext}} = \frac{\lambda\varepsilon}{R}$ and $f_\gamma = \frac{\lambda}{2R^3}\hat{n}_\gamma \implies p_{\mathrm{int}} - p_{\mathrm{ext}} = -\frac{\lambda}{2R^3}$).
- **Lean witness & repair** ([`ContinuumStokes.lean`](Papers/arxiv_2610_18172/ContinuumStokes.lean)):
  - Counterexample: `benchmark_T1_printed_jump_sign_counterexample`.
  - Repairs: `controlVolume_split_rect_force_balance`, `quiescent_force_balance_iff_pressure_jump`, `benchmark_T1_strain_and_force`, and `benchmark_T2_bending_force_and_pressure`.

### 4. Discrete Bending Force Normal Factor and Remark 2 Typos (Section 3.1, Eq. (11) & Remark 2)

- **Printed statements**:
  1. Equation (11) writes $(f_{\mathrm{bnd},h})_V \coloneq \lambda_{\mathrm{bnd}}\left(\|(\Delta_\Gamma \Gamma)_V\|^3 + \frac{1}{2}(\Delta_\Gamma^2 \Gamma)_V\right)$, adding the scalar $\|(\Delta_\Gamma \Gamma)_V\|^3 \in \mathbb{R}$ directly to the vector $\frac{1}{2}(\Delta_\Gamma^2 \Gamma)_V \in \mathbb{R}^2$ without multiplying by the unit vertex normal $\hat{n}_V$ (cf. Eq. (3)).
  2. Remark 2 writes $\frac{1}{6}|E^{(+)}|\hat{k}_{(-)} + \frac{1}{3}(|E^{(-)}| + |E^{(+)}|)\hat{k}_V + \frac{1}{6}|E^{(+)}|\hat{k}_{(+)}$ for the consistent mass-matrix row, using $|E^{(+)}|$ instead of $|E^{(-)}|$ on the left neighbor $\hat{k}_{(-)}$.
  3. Remark 2 writes $\frac{1}{2}(|E^{(-)}| + |E^{(+)}|)\hat{k}_V = \hat{t}_{(+)} - \hat{t}_{(+)}$ (which vanishes identically) instead of $\hat{t}_{(+)} - \hat{t}_{(-)}$.
- **Lean witnesses & repairs** ([`DiscreteMembrane.lean`](Papers/arxiv_2610_18172/DiscreteMembrane.lean)):
  - Counterexamples: `bending_force_missing_normal_counterexample`, `remark2_tridiagonal_left_weight_counterexample`, and `remark2_lumped_tangent_typo_counterexample`.
  - Repairs: `discreteBendingForce`, `discreteIntrinsicLaplacian_tridiagonal_system`, and `lumpedCurvatureVec_balance`.

### 5. Interface Edge Inclusion Notation and Viscous Dissipation Factor of 2 (Sections 3.2 & 4.2, Figure 7)

- **Printed statements**:
  1. Section 3.2 (*Discrete Setting*) writes $\mathcal{E}_\Gamma \in \mathcal{E}_h$ for the set $\mathcal{E}_\Gamma$ of discrete membrane edges; as a collection of interior mesh edges, $\mathcal{E}_\Gamma \subseteq \mathcal{E}_h$.
  2. Section 4.2 (preceding Figure 7) writes $\mathcal{P}_{\mathrm{diss}} = \int_\Omega \mu \nabla_s v : \nabla_s v$, omitting the factor of $2$ from $\sigma = 2\mu \nabla_s v - p\mathcal{I}$ (Eq. (4)).
- **Note**: For Newtonian stress $\sigma = 2\mu\nabla_s v - p\mathcal{I}$ and incompressible flow ($\nabla \cdot v = 0$), the mechanical stress power density is $\sigma : \nabla v = 2\mu \nabla_s v : \nabla_s v$. In pure linear shear $v = \omega y \hat{x}$, $\nabla_s v : \nabla_s v = \omega^2 / 2$, so $\int_\Omega 2\mu \nabla_s v : \nabla_s v = \mu \omega^2 |\Omega| = \mathcal{P}_{\mathrm{diss}}^\infty$, matching Figure 7 ($\mathcal{P}_{\mathrm{diss}}^\infty = 100$ on $\Omega = [-10, 10]^2$ with $\mu = 1, \omega = 1/2$), whereas omitting the factor of $2$ yields $50$.
- **Lean witnesses & repairs** ([`HHOInterfaceStokes.lean`](Papers/arxiv_2610_18172/HHOInterfaceStokes.lean), [`EnergyBalance.lean`](Papers/arxiv_2610_18172/EnergyBalance.lean)):
  - Inclusion field: `InterfaceCompatibleMesh.interfaceEdges_subset_interior`.
  - Counterexample: `viscousDissipationPrinted_shearBenchmark_ne_hundred`.
  - Repairs: `viscousDissipationPhysical`, `viscousDissipationPhysical_shearBenchmark`, and `weak_stokes_energy_rate_balance`.

## Source & Attribution

- **Title**: *Numerical simulation of biological capsules based on interface-fitted polygonal meshes*
- **Author(s)**: Daniele A. Di Pietro, Simon Mendez, Aurelio E. Spadotto
- **Copyright**: Copyright © 2026 Daniele A. Di Pietro, Simon Mendez, Aurelio E. Spadotto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.18172 (`arXiv:2610.18172v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

All declarations live inside `namespace Papers.arxiv_2610_18172` and are exported through [`Papers/arxiv_2610_18172.lean`](Papers/arxiv_2610_18172/):

| Module | Source Section | Contents |
|:--- |:--- |:--- |
| [`CurvilinearMembrane.lean`](Papers/arxiv_2610_18172/CurvilinearMembrane.lean) | Section 2, Section 3.1 | Frenet–Serret frame along closed arc-length curves, intrinsic gradient/divergence/Laplacian operators, curvilinear integration by parts (Eqs. (7), (8a), (8b)), linear elastic strain force (Eq. (1)), Willmore–Helfrich bending energy and force (Eqs. (2)–(3)), and circular profiles. |
| [`ContinuumStokes.lean`](Papers/arxiv_2610_18172/ContinuumStokes.lean) | Section 2, Section 4.1 | Interface jump continuity ($[v]_\gamma \cdot \hat{n}_\gamma = [v]_\gamma \cdot \hat{t}_\gamma = 0$), Newtonian stress (Eq. (4)), Gauss–Green control-volume force balance, weak interface Stokes formulation (Eq. (6)), Young–Laplace pressure jump, and stationary benchmarks `(T1)`–`(T2)` (Eqs. (16)–(17)). |
| [`DiscreteMembrane.lean`](Papers/arxiv_2610_18172/DiscreteMembrane.lean) | Section 3.1 | Broken $\mathcal{P}^0(\Gamma, E)$ and nodal $\mathbb{P}^1(\Gamma, E)$ spaces, consistent tridiagonal mass matrix $M_\Gamma$, discrete elastic strain force (Eq. (9)), Remark 1 spring-model equivalence, discrete intrinsic Laplacian (Eq. (10)), Remark 2 tridiagonal and mass-lumped curvature, and discrete bending force (Eq. (11)). |
| [`HHOInterfaceStokes.lean`](Papers/arxiv_2610_18172/HHOInterfaceStokes.lean) | Section 3.2 | Interface-compatible polygonal meshes, HHO velocity and pressure spaces ($\underline{U}_h^k$, $\underline{U}_{h,0}^k$, $P_{0,h}^k$), local velocity reconstruction $r_T^{k+1}$ (Eq. (13)) and polynomial exactness, discrete Stokes saddle-point problem (Eq. (14)), discrete energy identity and uniqueness, static condensation, and the $k = 0$ jump-stabilization remark (Remark 3). |
| [`VolumeCorrectionAndClipping.lean`](Papers/arxiv_2610_18172/VolumeCorrectionAndClipping.lean) | Section 3.3 (Algorithm 1), Appendix A | Nodal interface velocity projection ($k = 0$), forward-Euler prediction, existence and variational properties of the volume-conserving projection $\mathcal{C}(\Gamma^*, \Gamma^{(n)})$ (Eq. (15)), inductive volume conservation of Algorithm 1, and `polymemb` triangular mesh clipping area and orientation conservation. |
| [`ShearKinematics.lean`](Papers/arxiv_2610_18172/ShearKinematics.lean) | Section 4.2 | Planar linear shear velocity $v = \omega y \hat{x}$, principal strain axis at $\pi / 4$, capillary number $\mathfrak{Ca}$ and benchmark time-horizon scaling, Taylor deformation parameter $\delta_{\mathrm{def}}$, and equivalent inertia ellipse covariance matrix. |
| [`EnergyBalance.lean`](Papers/arxiv_2610_18172/EnergyBalance.lean) | Section 4.2 (Figure 7) | Newtonian viscous dissipation rate, capsule-free shear dissipation $\mathcal{P}_{\mathrm{diss}}^\infty$, membrane elastic power rate $\dot{\varepsilon}_\Gamma$, excess external power $\Delta\mathcal{P}_{\mathrm{ext}}$, variational and discrete HHO energy rate balances, and Helmholtz–Korteweg enhanced dissipation under zero-mean gradient perturbations. |

## Scope

- **Scope boundary**: All mathematical definitions, differential and discrete operators, integration-by-parts identities, variational and HHO saddle-point formulations, optimization existence and inductive conservation guarantees for Algorithm 1, geometric clipping conservation laws, and closed-form benchmark identities are formalized. Empirical trajectory plots and numerical solver runs from Section 4 (`TC_static_*`, `comparison_*`, `shear-final-state`, `energy-balance`) are outside the scope of static formal proof, while their analytical benchmark formulas (`(T1)`–`(T2)`, principal strain angle $\pi/4$, $\mathfrak{Ca}$ step counts, and $\mathcal{P}_{\mathrm{diss}}^\infty = 100$) are verified.
- **Source discrepancies**: Five sign, missing-factor, or typographical discrepancies in `arXiv:2610.18172v1` are documented with Lean counterexamples and amended formulations in `## Formalization Notes`.
