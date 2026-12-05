# Adjoint-Based Gradient Evaluation for Metasurface Inverse Design via Affine Geometric Transformations

Lean 4 formalization of the mathematical framework and analytical derivations in:

> Vincenzo Mottola, Luisa Faella, Carlo Forestiere, and Antonello Tamburrino,
> *Adjoint-Based Gradient Evaluation for Metasurface Inverse Design via Affine Geometric Transformations*,
> `arXiv:2603.15210v1`.

## Scope

- **Complete theoretical formalization under standard Lean axioms**: Every mathematical definition, geometric parameterization, electromagnetic reciprocity identity, Eulerian shape-derivative formula, boundary interface relation, cost-functional derivative, and adjoint-source prescription in Sections 2–4 of `arXiv:2603.15210v1` is formalized and proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.
- **Boundary-element solver & numerical plots**: Section 4 reports numerical validation experiments (BEM/FMM forward solves, finite-difference plots, and BFGS inverse-design runs on 128 scatterers). We formalize the exact analytical foundations of Section 4—the rounded-rectangle scatterer geometry, $\mathrm{TiO}_2$ permittivity and red-light parameters, $\mathrm{TE}_z$ incident plane wave, normal electric field trace formula from tangential magnetic derivatives, Richmond (1966) $\mathrm{TE}_z$ dyadic Green's tensor, single- and multi-spot time-reversed dipole focusing targets, and an end-to-end non-vacuity witness—while treating external numerical simulations as empirical validation rather than analytical theorems.

## Module Architecture

All declarations live inside `namespace Papers.arxiv_2603_15210` and are re-exported by [`Papers/arxiv_2603_15210.lean`](Papers/arxiv_2603_15210/):

| Module | Paper Section(s) | Main Contents |
|:--- |:--- |:--- |
| [`AffineTransform.lean`](Papers/arxiv_2603_15210/AffineTransform.lean) | Sec. 2, Sec. 3.2.1–3.2.3, Sec. 4.1–4.2 | 5-parameter affine meta-atom transformations (`AffineAtomParams`, `affineAtomMap`, `affineAtomEquiv`), rotation/expansion/translation specializations, Eulerian deformation velocities (`affineParamDeformation`, `affineParamVelocity`), boundary unit tangents (`boundaryCCWUnitTangent`), geometric weights (`rotBoundaryWeight`, `expansionBoundaryWeight`, `translationBoundaryWeight`), and rounded-rectangle scatterer geometry (`roundedRectDomain`, `topRightFilletCenter`). |
| [`GreenFunction.lean`](Papers/arxiv_2603_15210/GreenFunction.lean) | Sec. 4.1–4.4 | Incoming zero-order Hankel potential $H_0^{(2)}(k\|x - y\|)$ (`incomingHankelZero`), Richmond (1966) $\mathrm{TE}_z$ dyadic Green's tensor (`richmondGreenTensor`) and Hessian identity, $\mathrm{TE}_z$ incident plane wave (`tezIncidentPlaneWave`) and longitudinal non-existence theorem (`longitudinalXWave_not_tezMaxwell`), and single-/multi-spot time-reversed dipole targets (`timeReversedDipoleTarget`, `multiSpotDipoleTarget`). |
| [`TEzReciprocity.lean`](Papers/arxiv_2603_15210/TEzReciprocity.lean) | Sec. 3.1, Sec. 4.2 | Planar $\mathrm{TE}_z$ time-harmonic Maxwell system (`SatisfiesTEzMaxwell`) and 3D Maxwell equivalence, boundary normal electric field from tangential magnetic derivatives (`planarBilinDot_normal_eq_tangentialDerivScalar_magnetic`, `normal_displacement_continuity_of_magnetic_trace`), volume equivalence current source (`equivCurrentSource`), PDE and reciprocal Green-kernel Lorentz reciprocity (`lorentz_reciprocity_wholePlane_pde`, `lorentz_reciprocity_greenKernel`), and exact symmetric-difference adjoint variation (`similarityFn_sub_eq_sdiff_integral_greenKernel`). |
| [`ShapeGradient.lean`](Papers/arxiv_2603_15210/ShapeGradient.lean) | Sec. 3.2 | Symmetric-difference Jacobian pullback (`sdiffIntegral_image_eq_integral_det_fderiv`), Reynolds transport / Eulerian shape derivatives (`hasDerivAt_sdiffIntegral_reynolds`), boundary dielectric interface decomposition (`planarBilinDot_interface_formula`), and similarity-functional shape gradients (`hasDerivAt_similarityFn_rot`, `hasDerivAt_similarityFn_expansion`, `hasDerivAt_similarityFn_translation`, `hasDerivAt_similarityFn_affineParam`). |
| [`CostFunctionals.lean`](Papers/arxiv_2603_15210/CostFunctionals.lean) | Sec. 2, Sec. 3.3, Sec. 4.1–4.4 | Master decoupled adjoint boundary gradient (`adjointBoundaryGrad`, `hasDerivAt_cost_eq_adjointBoundaryGrad`), exact derivatives and adjoint sources for all six objective functionals (`costScalarProdMagSq`, `costNormDiffSq`, `costFieldAngle`, `costSqDiffSqNorms`, `costSqNormAngle`, and point-dipole `costPointNormSq` via `Measure.dirac`), Section 4 benchmark constants, and intended-domain non-vacuity (`exists_adjoint_gradient_pipeline_witness`). |

## Formalization Notes

During formalization of `arXiv:2603.15210v1`, four minor typographical discrepancies were identified and resolved in the Lean 4 development (all proved under standard Lean axioms):

### 1. Cross-Product Sign in First-Order Clockwise Rotation (Section 3.2.1, eq. (3.10))

- **Source statement**: For $\mathbf{r} = [x, y]^{\mathsf{T}}$ and out-of-plane unit vector $\hat{\mathbf{i}}_z = [0, 0, 1]^{\mathsf{T}}$, eq. (3.10) writes
  $$\mathbf{T}\mathbf{x} = \mathbf{x} + \phi \begin{bmatrix} y \\ -x \end{bmatrix} = \mathbf{x} - \phi\,\mathbf{r} \times \hat{\mathbf{i}}_z.$$
- **Note**: Under the standard right-handed three-dimensional cross product, $\mathbf{r} \times \hat{\mathbf{i}}_z = [y, -x, 0]^{\mathsf{T}}$. Consequently, the first-order clockwise displacement $\mathbf{x} + \phi [y, -x]^{\mathsf{T}}$ equals $\mathbf{x} + \phi(\mathbf{r} \times \hat{\mathbf{i}}_z)$ with a **plus** sign rather than a minus sign. The subsequent boundary gradient formula, eq. (3.11), uses the velocity $[y, -x]^{\mathsf{T}}$ directly and has the correct sign.
- **Formalization**: Proved in [`AffineTransform.lean`](Papers/arxiv_2603_15210/AffineTransform.lean) via `Papers.arxiv_2603_15210.embedPlanarVec3R_add_smul_rotVelocityVec_eq_add_crossProduct` and the counterexample `Papers.arxiv_2603_15210.embedPlanarVec3R_add_smul_rotVelocityVec_ne_sub_crossProduct` (for all $\phi \ne 0$ and $\mathbf{r} \ne 0$).

### 2. Global Norm vs. Pointwise Intensity in "Angle Between the Square of the Norms" (Section 3.3.5)

- **Source statement**: For $F = \int_S \lvert\mathbf{E}_d\rvert^2 \lvert\mathbf{E}_f\rvert^2\,dx$ and $G = \int_S \lvert\mathbf{E}_f\rvert^4\,dx$, Section 3.3.5 states that $\nabla_{\mathbf{p}} F$ has adjoint source $\mathbf{J}_a = \lVert\mathbf{E}_d\rVert^2 \mathbf{E}_f^*$ ($\beta = 1$) and $\nabla_{\mathbf{p}} G$ has adjoint source $\mathbf{J}_a = \lVert\mathbf{E}_f\rVert^2 \mathbf{E}_f^*$ ($\beta = 2$), using the integrated $L^2(S)$ norm squared $\lVert\mathbf{u}\rVert^2 = \int_S \lvert\mathbf{u}(\mathbf{x})\rvert^2\,d\mathbf{x}$ (defined in Section 3.3) in place of the pointwise squared magnitude $\lvert\mathbf{u}(\mathbf{x})\rvert^2$ (also defined in Section 3.3).
- **Note**: Differentiating $F$ and $G$ via eqs. (3.22) and (3.21) yields the **pointwise** intensity weights $\mathbf{J}_a(\mathbf{x}) = \lvert\mathbf{E}_d(\mathbf{x})\rvert^2 \mathbf{E}_f^*(\mathbf{x})$ and $\mathbf{J}_a(\mathbf{x}) = \lvert\mathbf{E}_f(\mathbf{x})\rvert^2 \mathbf{E}_f^*(\mathbf{x})$. Replacing $\lvert\mathbf{E}_d(\mathbf{x})\rvert^2$ with the global integral $\lVert\mathbf{E}_d\rVert^2$ rescales the gradient whenever $\lVert\mathbf{E}_d\rVert^2 \ne \lvert\mathbf{E}_d(\mathbf{x})\rvert^2$ (in particular, whenever the observation segment length differs from $1$ or the target intensity varies spatially).
- **Formalization**: Proved in [`CostFunctionals.lean`](Papers/arxiv_2603_15210/CostFunctionals.lean) via `Papers.arxiv_2603_15210.hasDerivAt_costIntensityOverlap`, `Papers.arxiv_2603_15210.hasDerivAt_costIntensityQuartic`, and the explicit benchmark counterexample `Papers.arxiv_2603_15210.line_521_norm_vs_pointwise_discrepancy`.

### 3. Top-Right Corner Fillet Center Coordinate (Section 4.1)

- **Source statement**: For a rounded-rectangle scatterer of width $L_x = 660\,\mathrm{nm}$ and height $L_y = 200\,\mathrm{nm}$ centered at the origin with corner radius $R = L_x / 8 = 82.5\,\mathrm{nm}$, Section 4.1 states that the top-right corner arc has center $(L_x/2 - R, L_y - R)$ and is tangent to $x = L_x/2$ and $y = L_y/2$.
- **Note**: Because the rectangle is centered at the origin ($[-L_x/2, L_x/2] \times [-L_y/2, L_y/2]$), its top edge lies at $y = L_y/2 = 100\,\mathrm{nm}$, so the circle of radius $R$ inside the first quadrant tangent to both $x = L_x/2$ and $y = L_y/2$ has center $(L_x/2 - R, L_y/2 - R) = (247.5, 17.5)$. At the stated center $(L_x/2 - R, L_y - R) = (247.5, 117.5)$, the vertical distance to $y = L_y/2$ is $17.5 < 82.5$, so the circle is not tangent to $y = L_y/2$ and intersects that line in two distinct points.
- **Formalization**: Proved in [`AffineTransform.lean`](Papers/arxiv_2603_15210/AffineTransform.lean) via `Papers.arxiv_2603_15210.topRightFilletCenter_tangent_top_and_right`, `Papers.arxiv_2603_15210.not_isTangentToHorizontalLine_paperStatedFilletCenter_benchmark`, and `Papers.arxiv_2603_15210.exists_two_intersections_paperStatedFilletCenter_benchmark`.

### 4. Incident Plane-Wave Polarization Wording (Section 4.1, eq. (4.1))

- **Source statement**: Section 4.1 describes the incident field $\mathbf{E}^i(\mathbf{x}) = E^i e^{-j k_0 x}\hat{\mathbf{i}}_y$ (eq. (4.1)) as "polarized in the $x$ direction".
- **Note**: The displayed field points along $\hat{\mathbf{i}}_y$ and propagates in the $+x$ direction (as stated in Section 4.4). Indeed, a nonzero longitudinal wave $E_{\mathrm{amp}} e^{-j k_0 x}\hat{\mathbf{i}}_x$ cannot satisfy the free-space $\mathrm{TE}_z$ Maxwell equations for $\omega, \varepsilon_0, \mu_0 \ne 0$.
- **Formalization**: Proved in [`GreenFunction.lean`](Papers/arxiv_2603_15210/GreenFunction.lean) via `Papers.arxiv_2603_15210.planarCurl_tezIncidentPlaneWave`, `Papers.arxiv_2603_15210.planarRotGrad_tezIncidentMagnetic`, and `Papers.arxiv_2603_15210.longitudinalXWave_not_tezMaxwell`.

## Source & Attribution

- **Title**: *Adjoint-Based Gradient Evaluation for Metasurface Inverse Design via Affine Geometric Transformations*
- **Author(s)**: Vincenzo Mottola, Luisa Faella, Carlo Forestiere, Antonello Tamburrino
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2603.15210 (`arXiv:2603.15210v1`); arXiv math.NA (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
