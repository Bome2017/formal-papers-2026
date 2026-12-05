# Formalization of *Coordinate and Momentum Distributions of a Small Composite System* (`arXiv:2607.27244v1`)

Lean 4 formalization of all analytical definitions, derivations, and results from Dmitry Naplekov, Yury Bezruk, and Vladimir Yanovsky, *"Coordinate and Momentum Distributions of a Small Composite System"* (`arXiv:2607.27244v1`, source file `NBYar.tex`).

## Formalization Scope

- **Scope**: Covers every analytical definition, kinematic integration limit, exact piecewise coordinate density, normalization constant, mean-square displacement, sequential momentum recurrence, shell momentum distribution $\rho(P)$, shell kinetic energy distribution $\rho(E)$, average shell energy $\langle E \rangle$, and equipartition comparison in Sections 2–5 of `arXiv:2607.27244v1`. Numerical simulation plots (Figs. 2(c,d), 3–7) are empirical comparisons rather than mathematical theorem statements.

## Module Structure

- `Papers/arxiv_2607_27244.lean`: Top-level umbrella module re-exporting all submodules.
- `Papers/arxiv_2607_27244/System.lean` (Sections 2–3, Eqs. `ODO-1-3`, `ODO-1-4`, `ODO-1-6`):
  - `CompositeSystem`, total/reduced mass parameters (`totalInternalMass`, `totalMass`, `reducedMass`), 1D and 2D kinetic energies (`kineticEnergy1D`, `kineticEnergy2D`), total $x$-momentum (`totalMomentumX`), center of mass (`centerOfMass`), confinement predicates (`IsConfined`, `IsStrictlyConfined`, `IsAdmissibleCoord`).
  - One-dimensional elastic collision conservation laws (`elasticCollision1D_momentum`, `elasticCollision1D_energy`) and equal-mass momentum exchange (`elasticCollision1D_equal_mass`).
  - Bivariate Gaussian Laplace transform eliminating two momentum components (`twoBodyLaplaceIntegral`, Eq. `ODO-1-4`) and inverse velocity-difference Jacobian identity (`twoBodyVelocityDiff_sq`, `twoBodyInvVelocityDiff_eq`, Eq. `ODO-1-6`).
  - Concrete benchmark systems from the paper (`benchmarkThreeBodyLight`, `benchmarkThreeBodyHeavy`, `benchmarkEqualMass`).
- `Papers/arxiv_2607_27244/CoordinateGeneral.lean` (Section 4, Eqs. `eq1`, `eq2`, `eq6`, `eq7`):
  - Exact shell coordinate support interval `[-coordSupportMax, coordSupportMax]` (`exists_isAdmissibleCoord_iff`) and sequential iterated integration bounds (`coordLowerBound`, `coordUpperBound`, `isAdmissibleCoord_iff_iteratedBounds`, `isAdmissibleCoord_last_eq`).
  - Segment boundary coordinates $X_{\mathrm{lim}} = R (\sum_i \pm m_i) / (M + m_{\mathrm{tot}})$ (`coordSegmentBoundary`, `coordSegmentBoundary_mem_support`, `centerOfMass_negVertex_eq_zero_iff`, `centerOfMass_vertex_eq_zero_iff`).
  - Reduced $(N - 1)$-dimensional coordinate slice (`reducedCoordDomain`), unnormalized volume density (`unnormCoordDensity`), normalization constant (`coordNormConst`), normalized shell density (`coordDensity`), Fubini normalization (`integral_coordDensity`), universal mean-square shell displacement $\langle X^2_N \rangle$ (`meanSquareShellCoord_general`, Eq. `eq6`), and equal-mass specialization (`meanSquareShellCoord_equal_mass`, Eq. `eq7`).
- `Papers/arxiv_2607_27244/CoordinateThreeBody.lean` (Section 4, Eq. `eq3`):
  - Shifted two-dimensional three-body admissible domain (`threeBodyDomain`, `mem_threeBodyDomain_iff_isAdmissibleCoord`) and its area (`threeBodyUnnormArea`).
  - Explicit seven-branch piecewise polynomial density (`threeBodyUnnormPiecewise`, Eq. `eq3`) covering both $m_3 < m_1 + m_2$ and $m_1 + m_2 \le m_3$, and proof that the Fubini section area equals the piecewise formula everywhere (`threeBodyUnnormArea_eq_piecewise`).
  - Normalization constant (`threeBodyNormConst`, Eq. `eq4`) and normalized density (`threeBodyDensity`).
- `Papers/arxiv_2607_27244/ThreeBodyMoments.lean` (Section 4, Eqs. `eq4`, `eq5`):
  - Normalization integral of the three-body piecewise density (`integral_threeBodyDensity`, Eq. `eq4`), exact three-body mean-square shell displacement (`meanSquareShellCoord_threeBody`, Eq. `eq5`), mass-ordering lemmas (`benchmarkThreeBodyLight_mass_order`, `benchmarkThreeBodyHeavy_mass_order`), and regime verification (`benchmarkThreeBody_regimes`).
- `Papers/arxiv_2607_27244/MomentumAndEnergy.lean` (Section 5, Eqs. `ODO-eq10`–`ODO-eq14`, `eq10`–`eq12`):
  - Sequential $x$-momentum kinematic limits (`seqMomentumLowerLimit`, `seqMomentumUpperLimit`, Eq. `ODO-eq11`), square-completion identity (`seqMomentum_quad_eq`), and Beta-integral recursion raising the exponent by $1/2$ (`seqMomentum_step_integral`, Eq. `ODO-eq12`).
  - Transverse $y$-momentum kinematic limit (`transverseMomentumLimit`, Eq. `ODO-eq135`) and Beta-integral recursion (`transverseMomentum_step_integral`).
  - Shell momentum probability density $\rho(P)$ for arbitrary internal dimension $D$ (`shellMomentumMax`, `shellMomentumNormConst`, `shellMomentumDensity`, `shellMomentumDensity_twoDim_eq`, `shellMomentumDensity_oneDim_threeBody_eq`, `integral_shellMomentumDensity`, Eqs. `ODO-eq14`, `eq10`).
  - Shell kinetic energy probability density $\rho(E)$ (`shellEnergyMax`, `shellEnergyNormConst`, `shellEnergyDensity`, `integral_shellEnergyDensity`, Eq. `eq11`), average shell kinetic energy $\langle E \rangle$ (`meanShellEnergy_eq`, Eq. `eq12`), equipartition violation criterion (`meanShellEnergy_lt_equipartition_iff`), and degenerate equal-mass $D = 1$ identity (`meanShellEnergy_equal_mass_oneDim`).

## Source & Attribution

- **Title**: *Coordinate and Momentum Distributions of a Small Composite System*
- **Author(s)**: Dmitry Naplekov, Yury Bezruk, Vladimir Yanovsky
- **Copyright**: Copyright © 2026 Dmitry Naplekov, Yury Bezruk, Vladimir Yanovsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.27244 (`arXiv:2607.27244v1`); arXiv cond-mat.stat-mech (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
