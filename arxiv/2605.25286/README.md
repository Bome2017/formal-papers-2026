# Atomistic-Continuum Coupling by Homogenization (`arXiv:2605.25286v1`)

## Formalization Notes

This file records three local typographical and sign discrepancies encountered while formalizing
Aagashram Neelakandan, Karsten Albe, and Bernhard Eidel, *"Atomistic-Continuum Coupling by
Homogenization"*, `arXiv:2605.25286v1` (https://arxiv.org/abs/2605.25286), in Lean 4 under standard
Lean axioms. In all three cases, downstream equations in the source paper already use the consistent
form, so none of the three discrepancies affects the paper's coupled finite-element--molecular-statics
formulation or numerical conclusions. Each item below cites the exact compiled LaTeX location,
records the compiling 3D counterexample to the unamended expression, and points to the repaired
theorem proved in `Papers/arxiv_2605_25286/`.

---

### 1. Typographical Argument in the Divergence Product Identity (Section 2)

- **Source location**: `antrag_text.tex`, Section 2, line 99 (`arXiv:2605.25286v1`).
- **Source statement**: In passing from the strong equilibrium integral
  $\int_{\mathcal{B}_0} (\mathrm{Div}[\bm{P}] + \rho\,\bm{b}) \cdot \delta\bm{u}\,\mathrm{d}V = 0$
  to the weak form on lines 101--105, line 99 writes the product-rule transformation expression
  $$\mathrm{Div}[\bm{P}^{\mathrm{T}} \cdot \delta\bm{u}]
    - \bm{P} : \mathrm{Grad}[\bm{P}^{\mathrm{T}} \cdot \delta\bm{u}],$$
  applying $\mathrm{Grad}[\,\cdot\,]$ to $\bm{P}^{\mathrm{T}} \cdot \delta\bm{u}$ rather than to
  $\delta\bm{u}$ (whereas line 102 immediately uses the intended integrand
  $\bm{P} : \mathrm{Grad}[\delta\bm{u}]$).
- **Counterexample**: `Papers.arxiv_2605_25286.erratum1_paper_div_grad_identity_false`
  (`Papers/arxiv_2605_25286/VariationalForm.lean`). On the 3D reference cube
  $\mathcal{B}_0 = (0, 1)^3$ with smooth orientation-preserving deformation
  $\bm{\varphi}(\bm{X}) = 2\bm{X}$ ($\det\bm{F} = 8 > 0$), uniform static-equilibrium stress
  $\bm{P}(\bm{X}) = 2\bm{I}$ ($\mathrm{Div}[\bm{P}] = \bm{0}$, $\bm{b} = \bm{0}$), and smooth
  admissible virtual displacement $\delta\bm{u}(\bm{X}) = (X_1, 0, 0)$ vanishing on $\{X_1 = 0\}$,
  $$\mathrm{Div}[\bm{P}^{\mathrm{T}}\delta\bm{u}]
    - \bm{P} : \mathrm{Grad}[\bm{P}^{\mathrm{T}}\delta\bm{u}] = 2 - 4 = -2 \neq 0
    = \mathrm{Div}[\bm{P}] \cdot \delta\bm{u}.$$
- **Formalized statement**: `Papers.arxiv_2605_25286.div_transpose_mulVec_sub_tensorColon_grad`
  (`Papers/arxiv_2605_25286/VariationalForm.lean`) proves
  $$\mathrm{Div}[\bm{P}^{\mathrm{T}}\delta\bm{u}] - \bm{P} : \mathrm{Grad}[\delta\bm{u}]
    = \mathrm{Div}[\bm{P}] \cdot \delta\bm{u},$$
  which integrates via polyhedral Gauss--Green integration to
  `Papers.arxiv_2605_25286.weak_form_of_static_equilibrium_polyhedron`.

---

### 2. Extraneous Factor of $1/2$ in the Discrete Galerkin Weak Form (Section 3.1)

- **Source location**: `antrag_text.tex`, Subsection 3.1, Equation `\label{eq:VariationalFormulationHMM}`,
  line 192 (`arXiv:2605.25286v1`).
- **Source statement**: Equation `\label{eq:VariationalFormulationHMM}` writes the discretized
  virtual work functional as
  $$G^h(\bm{u}^h, \delta\bm{u}^h)
    = \int_{\mathcal{B}_0} \frac{1}{2}\bm{S} : \delta\bm{E}\,\mathrm{d}V
      - \int_{\partial\mathcal{B}_{0N}} \bm{t} \cdot \delta\bm{u}^h\,\mathrm{d}A
      - \int_{\mathcal{B}_0} \bm{b} \cdot \delta\bm{u}^h\,\mathrm{d}V.$$
  Because $\delta\bm{E} = \frac{1}{2}(\bm{F}^{\mathrm{T}}\delta\bm{F} + \delta\bm{F}^{\mathrm{T}}\bm{F})
  = \frac{1}{2}\delta\bm{C}$ already contains the factor $\frac{1}{2}$ (as in Equation
  `\label{eq:Variational-form-Lagrange-continuum}` on line 117), the extra prefactor $\frac{1}{2}$
  halves the internal virtual work relative to the external traction and body-force terms; the
  subsequent internal nodal force formula `\label{eq:f_I^int-f_I^ext}` (line 212) and tangent
  linearization `\label{eq:ModifiedBilinearForm-1}` (line 232) omit this extra $\frac{1}{2}$.
- **Counterexample**: `Papers.arxiv_2605_25286.erratum2_paper_fe_half_factor_false`
  (`Papers/arxiv_2605_25286/MicroscaleFEM.lean`). On $\mathcal{B}_0 = (0, 1)^3$ under uniaxial
  stretch $\bm{\varphi}(\bm{X}) = (2X_1, X_2, X_3)$ ($\det\bm{F} = 2 > 0$), uniform symmetric
  second Piola--Kirchhoff stress $\bm{S} = \bm{e}_1 \otimes \bm{e}_1$, static-equilibrium first
  Piola--Kirchhoff stress $\bm{P} = \bm{F}\bm{S} = 2\,\bm{e}_1 \otimes \bm{e}_1$ with boundary
  traction $\bm{t} = \bm{P}\bm{N} = (2, 0, 0)$ on $\{X_1 = 1\}$, zero body force, and conforming
  $Q_1$ test displacement $\delta\bm{u}^h(\bm{X}) = (X_1, 0, 0)$ vanishing on $\{X_1 = 0\}$, the
  consistent Galerkin weak form evaluates to $2 - 2 = 0$, whereas the expression with
  $\frac{1}{2}\bm{S} : \delta\bm{E}$ evaluates to $1 - 2 = -1 \neq 0$.
- **Formalized statement**: `Papers.arxiv_2605_25286.feElementVirtualWork_eq_sum_nodalResidual`
  (`Papers/arxiv_2605_25286/MicroscaleFEM.lean`) proves the element virtual work identity
  $$\int_K \bm{S} : \delta\bm{E}\,\mathrm{d}V
    - \int_{\partial K_N} \bm{t} \cdot \delta\bm{u}^h\,\mathrm{d}A
    - \int_K \bm{b} \cdot \delta\bm{u}^h\,\mathrm{d}V
    = \sum_{I} (\delta\bm{d}_I^h)^{\mathrm{T}} (\bm{f}_I^{\mathrm{int},h} - \bm{f}_I^{\mathrm{ext},h}).$$

---

### 3. Sign Convention Between $\bm{r}_{ij}$ and Total Atomic Force (Section 4.3)

- **Source location**: `antrag_text.tex`, Subsection 4.3,
  Equation `\label{eq:total_force}`, line 366 (`arXiv:2605.25286v1`).
- **Source statement**: With $\bm{r}_{ij} := \bm{x}_j - \bm{x}_i + \bm{H}\bm{n}_{ij}$ (line 328),
  EAM potential energy $U(\bm{x}; \bm{H}) = \sum_i \mathcal{F}(\rho_i) + \frac{1}{2}\sum_i\sum_{j\neq i}
  \varphi(r_{ij})$ (`\label{eq:EAM_energy}`, line 356), and symmetric pair vector
  $$\bm{f}_{ij} := -\bigl(\varphi'(r_{ij}) + \mathcal{F}'(\rho_i)\psi'(r_{ij})
    + \mathcal{F}'(\rho_j)\psi'(r_{ij})\bigr)\frac{\bm{r}_{ij}}{r_{ij}}$$
  (`\label{eq:EAM_pair_force}`, line 361), Equation `\label{eq:total_force}` states
  $\bm{f}_i(\bm{x}; \bm{H}):= -\frac{\partial U}{\partial \bm{x}_i}(\bm{x}; \bm{H})
  = \sum_{j \neq i} \bm{f}_{ij}$. Because $\frac{\partial r_{ij}}{\partial \bm{x}_i} =
  -\frac{\bm{r}_{ij}}{r_{ij}}$, $\bm{f}_{ij}$ is the force exerted by atom $i$ on atom $j$, so
  $\frac{\partial U}{\partial \bm{x}_i} = \sum_{j \neq i} \bm{f}_{ij}$ and
  $-\frac{\partial U}{\partial \bm{x}_i} = -\sum_{j \neq i} \bm{f}_{ij} = \sum_{j \neq i} \bm{f}_{ji}$.
  Both the molecular-statics equilibrium condition `\label{eq:force_equilibrium}` ($\bm{f}_i = \bm{0}$)
  and the pair virial tensor `\label{eq:virial_pair}`
  ($\bm{W} = \frac{1}{2}\sum_i\sum_{j\neq i}\bm{r}_{ij}\otimes\bm{f}_{ij}
  = \frac{1}{2}\sum_i\sum_{j\neq i}\bm{r}_{ji}\otimes\bm{f}_{ji}$, where both factors negate under
  $i \leftrightarrow j$) remain unchanged.
- **Counterexample**: `Papers.arxiv_2605_25286.erratum3_eam_total_force_sign_discrepancy`
  (`Papers/arxiv_2605_25286/MolecularStatics.lean`). In the 3D periodic cell $\bm{H} = 4\bm{I}$
  ($\det\bm{H} = 64 > 0$) with two atoms at reduced coordinates
  $\bm{s}_1 = (\frac{1}{4}, \frac{1}{2}, \frac{1}{2}), \bm{s}_2 = (\frac{1}{2}, \frac{1}{2}, \frac{1}{2})
  \in [0, 1)^3$, minimum-image shift $\bm{n}_{12} = \bm{0}$ ($r_{12} = 1$), zero embedding term, and
  pair potential $\varphi(r) = \frac{1}{2}(r - \frac{1}{2})^2$, one has
  $-\nabla_{\bm{x}_1} U = (\frac{1}{2}, 0, 0)$ whereas $\sum_{j \neq 1}\bm{f}_{1j} = (-\frac{1}{2}, 0, 0)$.
- **Formalized statement**: `Papers.arxiv_2605_25286.hasFDerivAt_eamPotentialEnergy_coord`
  (`Papers/arxiv_2605_25286/MolecularStatics.lean`) proves
  $-\nabla_{\bm{x}_k} U(\bm{x}; \bm{H}) = -\sum_{j \neq k} \bm{f}_{kj} = \sum_{j \neq k} \bm{f}_{jk}$,
  and `Papers.arxiv_2605_25286.hasFDerivAt_reducedEamEnergy_eq_virial` confirms that `\label{eq:virial_pair}`
  and `\label{eq:sigma_from_virial}` satisfy exact cell-derivative work-conjugacy
  $\frac{\partial \widehat{U}}{\partial \bm{H}}(\bm{s}; \bm{H}) = V(\bm{H})\,\bm{\sigma}(\bm{H})\,\bm{H}^{-\mathrm{T}}$.

## Source & Attribution

- **Title**: *Atomistic-Continuum Coupling by Homogenization*
- **Author(s)**: Aagashram Neelakandan, Karsten Albe, Bernhard Eidel
- **Copyright**: Copyright © 2026 Aagashram Neelakandan, Karsten Albe, Bernhard Eidel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.25286 (`arXiv:2605.25286v1`, `arXiv:2605.25286v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview and Mathematical Scope

This directory formalizes the mathematical theory and coupled numerical-analysis algorithms of Aagashram Neelakandan, Karsten Albe, and Bernhard Eidel, *"Atomistic-Continuum Coupling by Homogenization"* (`arXiv:2605.25286v1`, the latest available version), inside `namespace Papers.arxiv_2605_25286` in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`, with zero extra axioms or external megatheorems).

### Formalized Scope and Upstream Reuse

The formalization builds directly on canonical continuum-mechanics, linear-elasticity, Sobolev/polyhedral-trace, divergence-theorem, and matrix-analysis declarations from `Mathlib`, `TauCeti`, and `PaperLib` (`PaperLib.Analysis.Matrix.ContinuumStrain`, `PaperLib.Analysis.Elasticity.{WalpoleProjector,Orthotropic}`, `PaperLib.Analysis.ConvexPolyhedronSobolev.FacetTrace`, `PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev`, `PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.Basic`, `TauCeti.MeasureTheory.Integral.DivergenceTheorem.Box`, and `TauCeti.Analysis.Matrix.{Polar,LDL,Triangular}`):

- **Variational continuum mechanics (Section 2 & Subsection 2.1)**: double contraction, Green–Lagrange strain linearization, stress-power conjugacy, hyperelastic Piola–Kirchhoff stresses and first tangent tensor, repaired material divergence product identity, admissible `H¹` Dirichlet Sobolev virtual spaces, and Gauss–Green equivalence on polyhedra.
- **Computational homogenization (Section 1, Subsection 2.1, Remark 3)**: periodic representative volume element (RVE) box averages, periodic displacement fluctuation and anti-periodic normal-traction conditions, kinematic gradient averaging, Hill–Mandel macro-homogeneity, equivalence of spatial Cauchy and material Piola–Kirchhoff volume averages (de Souza Neto–Feijóo), and an explicit 3D sinusoidal RVE witness.
- **Microscale FEM, linearization, and tangent moduli (Section 3)**: conforming polynomial finite element subspaces, trilinear `Q₁` hexahedral shape functions, engineering Voigt strain–displacement matrices `B_I`, consistent Gateaux tangent linearization, geometric initial-stress stiffness matrices, global assembly and Newton increments, Miehe perturbation-based forward-difference tangent moduli, 6-column Voigt extraction, analytical convergence, and major/minor Hooke symmetry projection.
- **Nanoscale molecular statics & EAM calculus (Section 4)**: periodic cell domains and volumes, finite-cutoff neighbor finiteness, EAM host electron density, total energy, symmetric pair forces, translation invariance, gauge-pinned first-order optimality (for both unconstrained and pinned atoms), LAMMPS per-atom and virial Cauchy stresses, `SO(3)` spatial objectivity, and exact cell-derivative work-conjugacy.
- **QR–polar kinematics, objective stress transfer, and coupled algorithms (Sections 4.2, 5, 6.1–6.2, Appendices A & C)**: unique positive-diagonal QR and right polar factorizations with `R_p = Q W`, objective spatial Cauchy push-forward and QR-canceling PK2 pull-back, `O(3)` invariance of von Mises stress, 2D (`fig:QR-vs-Polar`) and 3D shear benchmarks, Algorithm 1 (`alg:ms_query`) with relaxed-branch envelope work-conjugacy, Algorithm 2 (`alg:newton_fem_ms`) quadrature assembly with `SO(3)`-invariant algorithmic tangents, homogeneous 8-Gauss-point `Q₁` consistency, and an end-to-end 3D periodic-ring EAM witness.

### Non-Theorem Empirical Outputs and Software Architecture

The large-scale LAMMPS/MPI copper numerical experiments in Section 6 (256,000-atom Mishin Cu EAM force–displacement curves, Newton iteration convergence logs, dislocation/stacking-fault visualizations, and cantilever bending contour plots) and the TCP/MPI client–server software diagram in Appendix B (`app:software_layout`) are empirical simulation outputs and software-engineering descriptions rather than mathematical theorems to prove. The mathematical identities governing those setups (homogeneous `Q₁` deformation-gradient uniformity, `O(3)` von Mises stress invariance, finite-difference tangent convergence, Newton step equations, and a complete 3D EAM coupled element witness) are proved in `StressTransfer.lean`, `TangentModuli.lean`, and `CoupledSolver.lean`.

### Source Discrepancies (`## Formalization Notes`)

Three local typographical/sign discrepancies in the compiled source `antrag_text.tex` (`arXiv:2605.25286v1`) are documented in [Formalization Notes](#formalization-notes), together with compiling 3D counterexamples and amended theorems (`erratum1_paper_div_grad_identity_false` in Section 2, `erratum2_paper_fe_half_factor_false` in Subsection 3.1, and `erratum3_eam_total_force_sign_discrepancy` in Subsection 4.3). In addition, `feExternalNodalForce` in `MicroscaleFEM.lean` includes both surface traction and body force (matching Equations `(117)` and `(194)`), strictly generalizing Equation `(213)` where body force is omitted.

---

## Module Map and Source Correspondence

| Module | Paper Sections / Labels | Key Declarations |
|:--- |:--- |:--- |
| [VariationalForm.lean](Papers/arxiv_2605_25286/VariationalForm.lean) | Sec. 2, Subsec. 2.1 | `tensorColon`, `greenLagrangeVar`, `hasFDerivAt_greenStVenant`, `stress_power_conjugacy_chain`, `hyperelasticPK1`, `hyperelasticFirstTangent`, `hyperelasticPK2`, `IsInStaticEquilibrium`, `div_transpose_mulVec_sub_tensorColon_grad`, `erratum1_paper_div_grad_identity_false`, `admissibleVirtualSpace`, `weak_form_of_static_equilibrium_polyhedron` |
| [Homogenization.lean](Papers/arxiv_2605_25286/Homogenization.lean) | Sec. 1, Subsec. 2.1, Sec. 5 (Remark 3) | `rveBoxVolume`, `rveBoxAvg`, `IsBoxPeriodic`, `HasPeriodicBoxTraction`, `rveSpatialCauchyAvg`, `boxBoundarySum_traction_power_eq_zero`, `rveBoxAvg_grad_periodic_eq_zero`, `rveBoxAvg_affine_add_periodic`, `hill_mandel_of_pbc`, `souzaNeto_feijoo_cauchy_pk1_pbc`, `exists_sinusoidal_pbc_rve_witness_unitCube3` |
| [QRPolar.lean](Papers/arxiv_2605_25286/QRPolar.lean) | Subsec. 4.2, App. A | `IsUpperTriangularPosDiag`, `existsUnique_qr_posDiag`, `qrRot`, `qrStretch`, `deformedCellMatrix`, `existsUnique_rightPolar`, `rightPolarRot`, `rightPolarStretch`, `rightPolar_of_qr_and_triangular_polar`, `rightPolarRot_eq_qrRot_mul`, `unitCubeImage_polar_eq_qr_via_triangular`, `planarShearedDeformation_properties` |
| [StressTransfer.lean](Papers/arxiv_2605_25286/StressTransfer.lean) | Subsec. 2.1, Sec. 5, Subsec. 6.2, App. A | `pk1FromCauchy`, `pk2FromCauchy`, `spatialCauchyPushforward`, `pk2FromCauchy_qr_spatialCauchyPushforward_eq_qrStretch`, `pk2FromCauchy_qr_mul_of_mem_specialOrthogonalGroup`, `vonMisesSq`, `vonMisesStress`, `vonMisesStress_spatialCauchyPushforward`, `shearedDeformationFinThree_qr_ne_rightPolar` |
| [MicroscaleFEM.lean](Papers/arxiv_2605_25286/MicroscaleFEM.lean) | Sec. 3, Subsec. 3.1, Subsec. 3.2 (`\label{eq:ModifiedBilinearForm-1}`–`\label{eq:set-linear-eq-microscale}`), Subsec. 6.1 | `macroFESpace`, `macroFESpace_le_admissibleVirtualSpace`, `hexVertex`, `hexQ1Shape`, `feInterpolate_hexQ1Shape_affine`, `engVoigtVec`, `lagrangianStrainDispMat`, `feInternalNodalForce`, `feExternalNodalForce`, `feElementVirtualWork_eq_sum_nodalResidual`, `erratum2_paper_fe_half_factor_false`, `initStressScalar`, `initStressMatrix`, `feElementTangentBlock`, `assembleGlobalStiffness`, `assembledLinearizedForm_eq_zero_iff_mulVec`, `newton_increment_solve_of_isUnit` |
| [TangentModuli.lean](Papers/arxiv_2605_25286/TangentModuli.lean) | Subsec. 3.3 (`\label{sec:tangent-moduli}`, `\label{eq:DeltaS-by-C}`–`\label{eq:tangent-moduli-FD}`, Remark 1), App. C | `perturbationDeltaF`, `perturbedDeformationGrad`, `exists_pos_det_perturbedDeformationGrad_pos`, `rightCauchyGreen_perturbedDeformationGrad_sub`, `applyMatrix_greenLagrangeVar_perturbationDeltaF`, `fdTangentModuli`, `hasMinorSymm_fdTangentModuli`, `voigtMatrixOfTensor_fdTangentModuli_col`, `tendsto_fdTangentModuli`, `stVenantKirchhoff_shearedDeformationFinThree_benchmark`, `symmetrizeHookeTensor`, `tendsto_symmetrizeHookeTensor_fdTangentModuli` |
| [MolecularStatics.lean](Papers/arxiv_2605_25286/MolecularStatics.lean) | Sec. 4 (`\label{sec:MolecularStatics}`, `\label{eq:EAM_energy}`–`\label{eq:virial_pair}`) | `periodicCellDomain`, `periodicCellVolume`, `volume_periodicCellDomain`, `finite_periodicImages_le_cutoff`, `eamHostDensity`, `eamPotentialEnergy`, `eamPairForceVec`, `hasFDerivAt_eamPotentialEnergy_coord`, `erratum3_eam_total_force_sign_discrepancy`, `gaugePinnedReducedSet`, `firstOrderOptimality_all_atoms`, `lammpsPerAtomStress`, `eamVirialCauchyStress`, `hasFDerivAt_reducedEamEnergy_eq_virial`, `virialCauchyStress_unique_of_cell_power_eq` |
| [CoupledSolver.lean](Papers/arxiv_2605_25286/CoupledSolver.lean) | Sec. 5, Subsec. 6.1, App. C | `msQueryCell`, `msQueryAffinePredictor`, `msQueryRelaxedReduced`, `msQueryFEMCauchy`, `msQueryPK2`, `msEamCauchyStress`, `msEamPK2`, `msEamPK2_mul_of_mem_specialOrthogonalGroup`, `hasFDerivAt_coupledEamEnergyDensity_eq_msEamPK2`, `hasFDerivAt_msQueryCell_relaxedEnergyDensity_eq_msEamPK2`, `quadInternalNodalForce`, `quadElementTangentBlock`, `algTangentModuli`, `coupledNewtonUpdate`, `coupledGlobalStiffness_isSymm`, `algTangentModuli_msEamPK2_mul_of_mem_specialOrthogonalGroup`, `homogeneous_hexQ1_msEam_uniform`, `exists_coupled_hexQ1_eam_witness` |
| [../arxiv-2605.25286.lean](Papers/arxiv_2605_25286/) | Umbrella module | Re-exports all eight submodules above |
| [Formalization Notes](#formalization-notes) | `antrag_text.tex` lines 99, 192, 366 | Three source discrepancies, compiling 3D counterexamples, and amended theorems |

---

## Verification

Every declaration in `Papers.arxiv_2605_25286` builds without `sorry` and uses only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2605_25286'
lake exe axioms --module 'Papers.arxiv_2605_25286'
```
