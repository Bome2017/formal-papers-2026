# Deformation Quantization for Systems with Second-Class Constraints in Deformed Fermionic Phase Space

- **Authors**: Bing-Sheng Lin, Tai-Hua Heng
- **Source**: `arXiv:2603.23411v1`
- **Journal**: *Modern Physics Letters A* **37**(17), 2250107 (2022)
- **DOI**: https://doi.org/10.1142/S0217732322501073
- **Source license**: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
- **Lean namespace**: `Papers.arxiv_2603_23411`
- **Axioms**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`)

## Formalization Notes

### 1. Numerical coefficient in the coordinate Dirac bracket (Section 3, Eq. (25))

- **Source location**: `DeformNAC.tex`, Section 3, Eq. (25).
- **Note**: In Eq. (25), the Dirac bracket $\{F, G\}_D$ on the four Grassmann coordinates $(\theta_1, \theta_2, \theta_3, \theta_4)$ is written as
  $$\{F, G\}_D = \frac{4 i}{1 - C^2/16}\sum_{\alpha=1}^4 (F \overleftarrow{\partial}_{\theta_\alpha})(\overrightarrow{\partial}_{\theta_\alpha} G) + \frac{i C}{1 - C^2/16}\bigl[(F \overleftarrow{\partial}_{\theta_1})(\overrightarrow{\partial}_{\theta_2} G) + (F \overleftarrow{\partial}_{\theta_2})(\overrightarrow{\partial}_{\theta_1} G) + (F \overleftarrow{\partial}_{\theta_3})(\overrightarrow{\partial}_{\theta_4} G) + (F \overleftarrow{\partial}_{\theta_4})(\overrightarrow{\partial}_{\theta_3} G)\bigr],$$
  which evaluates at $F = G = \theta_1$ (with $\theta_1 \overleftarrow{\partial}_{\theta_1} = -1$ and $\overrightarrow{\partial}_{\theta_1}\theta_1 = 1$, Eq. (6)) to $\{\theta_1, \theta_1\}_D = -4 i / (1 - C^2/16)$ (or $+4 i / (1 - C^2/16)$ without the right-derivative sign).
  Evaluating the general Dirac bracket formula Eq. (9) directly using the second-class constraints $\chi_\alpha = \pi_\alpha + \frac{i}{2}\theta_\alpha$ (Section 3, following Eq. (19)), the NAC Poisson brackets $\{\theta_\alpha, \pi_\beta\} = \delta_{\alpha\beta}$ and $\{\theta_1, \theta_2\} = \{\theta_3, \theta_4\} = i C$ (Eq. (21)), and the inverse constraint matrix $C^{-1}_{\alpha\beta}$ from Eq. (24) yields instead
  $$\{\theta_\alpha, \theta_\beta\}_D = \frac{i}{1 - C^2/16}\bigl[\delta_{\alpha\beta} + \frac{C}{4}(\delta_{\alpha 1}\delta_{\beta 2} + \delta_{\alpha 2}\delta_{\beta 1} + \delta_{\alpha 3}\delta_{\beta 4} + \delta_{\alpha 4}\delta_{\beta 3})\bigr],$$
  which differs by a factor of $-4$ in the operator representation (since $(\theta_\alpha \overleftarrow{\partial}_{\theta_\alpha})(\overrightarrow{\partial}_{\theta_\beta}\theta_\beta) = -\delta_{\alpha\beta}$).
- **Lean verification**:
  - Exact coordinate Dirac bracket: `Papers.arxiv_2603_23411.nacDiracBracket_theta_theta` in [`NACDiracQuantization.lean`](Papers/arxiv_2603_23411/NACDiracQuantization.lean).
  - Compiling counterexample at $C = 0$ (where $\{\theta_1, \theta_1\}_D = i \neq \pm 4 i$): `Papers.arxiv_2603_23411.paper_eq25_diracBracket_counterexample` in [`NACDiracQuantization.lean`](Papers/arxiv_2603_23411/NACDiracQuantization.lean).

### 2. Sign convention in the Moyal star-product exponent (Section 3, Eqs. (26) and (30))

- **Source location**: `DeformNAC.tex`, Section 3, Eqs. (26)–(30) (specifically Eqs. (26) and (30)), compared with Section 2, Eqs. (6) and (10).
- **Note**: In Section 2, Eq. (10) writes the Moyal star product with exponent $-\frac{i\hbar}{2}\mathcal{A}_{ij}\overleftarrow{\partial}_{z_i}\overrightarrow{\partial}_{z_j}$, whose linear term matches $+\frac{i\hbar}{2}\{F, G\}_{\mathrm{df}}$ under the right-derivative sign convention $\theta_\beta\overleftarrow{\partial}_{\theta_\alpha} = -\delta_{\alpha\beta}$ of Eq. (6). In Section 3, Eqs. (26) and (30) omit the minus sign in the exponent $\exp\!\left(+\frac{1}{2}\overleftarrow{\partial}_{\theta_\alpha}\mathcal{A}_{\alpha\beta}\overrightarrow{\partial}_{\theta_\beta}\right)$ while asserting the Clifford anticommutation relations $\{\theta_i, \theta_j\}_* = +\mathcal{A}_{ij}$ (Eqs. (28)–(29)). Under Eq. (6), the literal $+\frac{1}{2}$ exponent yields $\{\theta_i, \theta_j\}_* = -\mathcal{A}_{ij}$.
- **Lean verification**:
  - `Papers.arxiv_2603_23411.moyalStar` and `Papers.arxiv_2603_23411.moyalStar_anticomm_gen` in [`DiracAndMoyal.lean`](Papers/arxiv_2603_23411/DiracAndMoyal.lean) realize the intended Cliffordization with $\{\theta_i, \theta_j\}_* = +\mathcal{A}_{ij}$, matching Eqs. (28)–(29).
  - `Papers.arxiv_2603_23411.rawExpMoyalStar` (defined as `moyalStar (-A)`) and `Papers.arxiv_2603_23411.rawExpMoyalStar_anticomm_gen` in [`DiracAndMoyal.lean`](Papers/arxiv_2603_23411/DiracAndMoyal.lean) record the literal $+\frac{1}{2}$ exponent sign convention.

## Source & Attribution

- **Title**: *Deformation quantization for systems with second-class constraints in deformed fermionic phase space*
- **Author(s)**: Bing-Sheng Lin, Tai-Hua Heng
- **Copyright**: Copyright © 2026 Bing-Sheng Lin, Tai-Hua Heng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.23411 (`arXiv:2603.23411`); DOI: https://doi.org/10.1142/S0217732322501073; Modern Physics Letters A 37(17), 2250107 (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This repository formalizes the complete mathematical development of Lin and Heng (`arXiv:2603.23411v1`) on deformation quantization of constrained fermionic systems in non-anticommutative (NAC) Grassmann phase space and its application to entanglement entropy of two coupled fermionic oscillators.

All grassmannian algebras are modeled directly on `ExteriorAlgebra` over commutative rings/fields equipped with the canonical `ZMod 2`-grading (`CliffordAlgebra.evenOdd`), and deformed Moyal star products are constructed via the Clifford–exterior isomorphism `CliffordAlgebra.equivExterior` for the symmetric deformation bilinear form.

## Section-to-Module Mapping

| Paper Section | Equations | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 2 | Eqs. (2)–(7) | [`OddPhaseSpace.lean`](Papers/arxiv_2603_23411/OddPhaseSpace.lean) | `grassmannLeftDeriv`, `grassmannRightDeriv`, `symmetricOddBracket`, `isSuperPoissonBracket_symmetricOddBracket`, `canonicalOddBracket` |
| Section 2 & Section 3 | Eqs. (9)–(10), (18), (26)–(30) | [`DiracAndMoyal.lean`](Papers/arxiv_2603_23411/DiracAndMoyal.lean) | `diracBracket`, `diracBracket_constraint_right`, `isSuperPoissonBracket_diracBracket`, `moyalStar`, `moyalStar_assoc`, `moyalStar_anticomm_gen` |
| Section 3 | Eqs. (18)–(30) | [`NACDiracQuantization.lean`](Papers/arxiv_2603_23411/NACDiracQuantization.lean) | `nacConstraint`, `nacPoissonBracket`, `nacConstraintMatrixInv`, `nacDiracBracket`, `nacDiracBracket_theta_theta`, `nacStar` |
| Section 3 | Eqs. (20), (31)–(48) | [`TwoFermionicOscillators.lean`](Papers/arxiv_2603_23411/TwoFermionicOscillators.lean) | `nacHamiltonian`, `nacHamiltonianPlus`, `nacHamiltonianMinus`, `chiralWigner`, `chiralStarExp_evolution_eq`, `totalWigner`, `nacTrace4_totalWigner` |
| Section 4 | Eqs. (49)–(63) | [`EntanglementEntropy.lean`](Papers/arxiv_2603_23411/EntanglementEntropy.lean) | `quantumRenyiEntropyNat_totalWigner_eq_zero`, `reducedWigner1`, `reducedWigner2`, `reducedEigenfunc1`, `partialEntanglementEntropy`, `partialEntanglementEntropy_pp_cd_strictMono`, `partialEntanglementEntropy_pm_cd_strictAnti` |
| Section 5 | Eqs. (67)–(76) | [`OperatorFormalism.lean`](Papers/arxiv_2603_23411/OperatorFormalism.lean) | `fermionWignerOp`, `fermionWignerOpExp_eq`, `fermionWeylOp`, `reducedOscillatorDensityOp_eq`, `reducedEigenval_bounds`, `absVonNeumannEntropy2_reducedEigenvals` |
