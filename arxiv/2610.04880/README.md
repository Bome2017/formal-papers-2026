# A General Synthetic Iterative Scheme with High-Order Spatial Discretization for Rarefied Gas Mixture Flows (`arXiv:2610.04880`)

Lean 4 (`v4.36.0`) formalization of Jianan Zeng and Wei Su, *A general synthetic iterative scheme with high-order spatial discretization for rarefied gas mixture flows* (`arXiv:2610.04880`).

## Formalization Notes

Reference source: Jianan Zeng and Wei Su, *A general synthetic iterative scheme with high-order spatial discretization for rarefied gas mixture flows*, `arXiv:2610.04880`.

None.

## Source & Attribution

- **Title**: *A general synthetic iterative scheme with high-order spatial discretization for rarefied gas mixture flows*
- **Author(s)**: Jianan Zeng, Wei Su
- **Copyright**: Copyright © 2026 Jianan Zeng, Wei Su (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.04880 (`arXiv:2610.04880`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, mathematical identities, asymptotic-preserving estimates, discontinuous Galerkin (DG) discrete operator properties, boundary flux constructions, coupled iterative scheme characterizations, and analytical benchmark invariants in the compiled preprint are formalized and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.

Empirical simulation runs, solver iteration counts, and wall-clock timings reported in Section 5 are computational experiments rather than mathematical theorems; the analytical formulas, metrics, monatomic Rankine–Hugoniot normal-shock invariants, tensor-product degree-of-freedom counts, and three-dimensional nozzle meridional geometry from Section 5 are formalized in `Benchmarks.lean`.

## Module Map

| Module | Source section | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2610_04880.lean` | Umbrella export | Re-exports all seven formalization modules for `arXiv:2610.04880`. |
| `Papers/arxiv_2610_04880/KineticMoments.lean` | Section 2.1 (`\eqref{reference distribution function}`) | Integrability and exact Gaussian velocity moments through order 3 of the 3D Maxwellian and Li reference distribution $g_{sr}$ on `EuclideanSpace ℝ (Fin 3)`. |
| `Papers/arxiv_2610_04880/KineticModel.lean` | Section 2.1 (`\eqref{eq:Kn_define}`–`\eqref{eq:aux_heatflux}`) | Reference scales, species Knudsen numbers, power-law viscosity, species and mixture moments, relaxation times, auxiliary states, and transport parameter symmetries. |
| `Papers/arxiv_2610_04880/SyntheticEquations.lean` | Section 2.2 (`\eqref{eq:macro_equation}`–`\eqref{eq:getHoTs}`), Section 3.2 (`\eqref{eq:ap-stiff-momentum-exchange}`) | Macroscopic synthetic balance equations, constitutive coupling, higher-order terms (`HoT`), fixed-point constitutive recovery, and exact pairwise momentum/energy conservation. |
| `Papers/arxiv_2610_04880/AsymptoticPreserving.lean` | Section 3 (`\label{sec:ap}`, `\eqref{eq:ap-state}`–`\eqref{eq:ap-dg-condition}`) | Continuous fixed-point consistency, continuum $\varepsilon \to 0$ scaling, mixture Navier–Stokes flux and diffusion enthalpy identities, and DG mesh-order accuracy conditions. |
| `Papers/arxiv_2610_04880/DGOperators.lean` | Sections 4.1–4.2 | Upwind kinetic flux, DG element/face block matrices, energy positivity and invertibility, forward/backward LU-SGS sweeps, mass projection $\Pi_h$, and coupled macroscopic block mass matrix. |
| `Papers/arxiv_2610_04880/BoundaryAndAlgorithm.lean` | Sections 4.3–4.4 | Diffuse-wall, reservoir, and vacuum-outlet VDF boundary treatments, corrected synthetic boundary fluxes, and the coupled outer-inner GSIS-DG iteration with CIS-DG and NS-DG reductions. |
| `Papers/arxiv_2610_04880/Benchmarks.lean` | Section 5 (`\label{sec:4}`, `\eqref{eq:dg-convergence}`, `\eqref{eq:dg-l2-error}`) | Mixture composition ratios, steady-state convergence monitor, normalized weighted $L_2$ error, monatomic Rankine–Hugoniot normal-shock invariants, tensor-product DOF counts, and 3D nozzle meridional geometry. |
