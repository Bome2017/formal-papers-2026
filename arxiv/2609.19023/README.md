# Pointwise Monotonicity of the Allen--Cahn Flow and Dynamical Limitations of Energy-Stable Schemes

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of:

- **Authors**: Pansheng Li, Dongling Wang
- **Title**: *Pointwise Monotonicity of the Allen--Cahn Flow and Dynamical Limitations of Energy-Stable Schemes*
- **Source**: `arXiv:2609.19023v1` (`V8.tex`, arXiv `math.NA`, 2026)

## Formalization Notes

Source checked: `V8.tex` (`arXiv:2609.19023v1`, Pansheng Li and
Dongling Wang, *Pointwise Monotonicity of the Allen--Cahn Flow and Dynamical Limitations of
Energy-Stable Schemes*, 2026).

- **Appendix Theorem A.1 (`HomogeneousODE.lean`)**: In `V8.tex`, Theorem A.1 states the
  homogeneous Duhamel reduction for arbitrary constant initial data $u_0 \in \mathbb{R}$. In this
  formalization, `exactHomogeneousSol_hasDerivAt`, `homogeneous_ode_unique`,
  `exactHomogeneousSol_smul_duhamel`, `homogeneous_duhamel_reduction`, and
  `neumann_homogeneous_duhamel_reduction` are stated for $u_0 \in (0, 1)$, matching the positive
  admissible branch used throughout the main monotonicity and counterexample theorems (while
  Remark A.3, `dirichlet_noninvariance_of_constants`, is formalized for arbitrary $c \in \mathbb{R}$).

## Source & Attribution

- **Title**: *Pointwise Monotonicity of the Allen--Cahn Flow and Dynamical Limitations of Energy-Stable Schemes*
- **Author(s)**: Pansheng Li, Dongling Wang
- **Copyright**: Copyright © 2026 Pansheng Li, Dongling Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.19023 (`arXiv:2609.19023v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all analytical definitions, lemmas, propositions, theorems, corollaries,
explicit examples, initial-velocity diagnostics, and proofs in `V8.tex`
(`arXiv:2609.19023v1`, Sections 1–5, Subsections 6.1 and 6.3, and Appendix A) under standard Lean
axioms, for both periodic and homogeneous Neumann boundary conditions on $\mathbb{R}^d$.
Floating-point spatial/temporal simulation plots in Subsections 6.2–6.3 are computational
illustrations rather than formal theorems.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2609_19023.lean`](Papers/arxiv_2609_19023/) | Top-level umbrella importing all formalization modules |
| [`Papers/arxiv_2609_19023/Defs.lean`](Papers/arxiv_2609_19023/Defs.lean) | Double-well potential $F(u)$, reaction nonlinearity $f(u)=u^3-u$, residual operator $\mathcal{R}_\varepsilon(u)$, periodic and homogeneous Neumann domain settings, admissible classes $\mathcal{A}_\varepsilon^+$, $\mathcal{A}_\varepsilon^-$, $\mathcal{A}_\varepsilon^\sigma$, classical $C^{1,2}$ solution predicate `IsExactAllenCahnSol` |
| [`Papers/arxiv_2609_19023/MaximumPrinciples.lean`](Papers/arxiv_2609_19023/MaximumPrinciples.lean) | Elliptic and parabolic minimum principles, exponential-damping comparison, and invariant range $[0,1]$ under periodic and homogeneous Neumann boundary conditions |
| [`Papers/arxiv_2609_19023/ExactFlow.lean`](Papers/arxiv_2609_19023/ExactFlow.lean) | Theorem 2.1, Corollary 2.2, Corollary 2.4, and Examples 2.5–2.7 |
| [`Papers/arxiv_2609_19023/Diagnostics.lean`](Papers/arxiv_2609_19023/Diagnostics.lean) | Section 1 cosine sign contrast, Subsection 6.1 1D cosine initial-velocity diagnostic, Subsection 6.3 2D cosine admissibility, and Neumann-ball nonhomogeneous admissibility check |
| [`Papers/arxiv_2609_19023/HomogeneousODE.lean`](Papers/arxiv_2609_19023/HomogeneousODE.lean) | Closed-form homogeneous Allen--Cahn ODE solution, monotone convergence to $\pm 1$, uniqueness, classical PDE solution lifting, Theorem A.1 (Duhamel reduction for $u_0 \in (0, 1)$ via constant-preserving heat semigroups and `TauCeti.PDE.neumannSemigroupL2`), Remark A.3 (Dirichlet non-invariance) |
| [`Papers/arxiv_2609_19023/ContinuousDependence.lean`](Papers/arxiv_2609_19023/ContinuousDependence.lean) | Uniform $O(|\delta|)$ continuous dependence of exact Allen--Cahn solutions and their spatial Laplacians under smooth admissible perturbations $u^0_\delta = \overline{u}_0 + \delta\psi$ (Section 5, Equations (48)–(49)) |
| [`Papers/arxiv_2609_19023/MonotoneSchemes.lean`](Papers/arxiv_2609_19023/MonotoneSchemes.lean) | Theorem 3.1 (fully implicit Euler monotonicity), Lemma 4.1 & Theorem 4.2 (CSS1 effective step & monotonicity), Theorem 4.3 (CSS1 large-step delay), Theorem 4.8 (first-order stabilized monotonicity), Theorem 4.9 (first-order stabilized large-step damping) |
| [`Papers/arxiv_2609_19023/NonmonotoneSchemes.lean`](Papers/arxiv_2609_19023/NonmonotoneSchemes.lean) | Large-step loss of pointwise monotonicity for CS-modCN (Theorem 4.5), stabilized CN/AB (Theorem 4.11), IEQ (Theorem 4.13), and SAV (Theorem 4.15) |
| [`Papers/arxiv_2609_19023/PersistenceTwoStep.lean`](Papers/arxiv_2609_19023/PersistenceTwoStep.lean) | Persistence of strict sign reversals under smooth spatially nonhomogeneous admissible perturbations with exact Allen--Cahn starters for CS-modCN (Proposition 5.1) and stabilized CN/AB (Proposition 5.2 & explicit periodic perturbation) |
| [`Papers/arxiv_2609_19023/PersistenceAuxVar.lean`](Papers/arxiv_2609_19023/PersistenceAuxVar.lean) | Persistence of strict sign reversals under smooth spatially nonhomogeneous admissible perturbations for IEQ (Proposition 5.3) and SAV (Proposition 5.4) |

## Item-by-Item Correspondence

| Paper Item (`V8.tex`, `arXiv:2609.19023v1`) | Lean Declaration (`namespace Papers.arxiv_2609_19023`) | Module |
|:--- |:--- |:--- |
| Eq. (1), (5) ($F$, $f$, $\mathcal{R}_\varepsilon$) | `doubleWellPotential`, `allenCahnReaction`, `allenCahnResidual` | `Defs.lean` |
| Eq. (6), (9) ($\mathcal{A}_\varepsilon^\sigma$, $\mathcal{A}_\varepsilon^+$, $\mathcal{A}_\varepsilon^-$) | `AdmissibleSigned`, `AdmissiblePos`, `AdmissibleNeg`, `admissibleNeg_iff_neg_admissiblePos` | `Defs.lean` |
| Section 1 cosine sign contrast | `introductory_cosine_sign_contrast` | `Diagnostics.lean` |
| Theorem 2.1 (pointwise monotone growth) | `exact_monotone_growth`, `exact_monotone_nondecreasing` | `ExactFlow.lean` |
| Corollary 2.2 (monotone decay on $\mathcal{A}_\varepsilon^-$) | `exact_monotone_decay`, `exact_monotone_nonincreasing` | `ExactFlow.lean` |
| Corollary 2.4 (checkable sufficient condition) | `checkable_sufficient_condition` | `ExactFlow.lean` |
| Examples 2.5, 2.6, 2.7 | `example_constant_admissible`, `example_shifted_cosine_admissible`, `example_periodic_perturbation_admissible` | `ExactFlow.lean` |
| Subsection 6.1 (1D cosine initial-velocity diagnostic pair) | `diagnosticProfilePos`, `diagnosticProfileMix`, `diagnostic_cosine_pair` | `Diagnostics.lean` |
| Subsection 6.3 (2D cosine residual positivity) | `diagnosticProfile2D`, `diagnostic_2d_cosine_admissible` | `Diagnostics.lean` |
| Eq. (4) & Appendix A (homogeneous ODE) | `exactHomogeneousSol`, `exactHomogeneousSol_hasDerivAt`, `exactHomogeneousSol_tendsto_one`, `homogeneous_ode_unique`, `exactHomogeneousSol_isExactAllenCahnSol` | `HomogeneousODE.lean` |
| Theorem A.1 (homogeneous Duhamel reduction, $u_0 \in (0, 1)$) | `homogeneous_duhamel_reduction`, `neumann_homogeneous_duhamel_reduction` | `HomogeneousODE.lean` |
| Remark A.3 (Dirichlet non-invariance) | `dirichlet_noninvariance_of_constants` | `HomogeneousODE.lean` |
| Theorem 3.1 (fully implicit Euler monotonicity) | `IsFIEStep`, `fie_monotone_step`, `fie_monotone_seq` | `MonotoneSchemes.lean` |
| Lemma 4.1 (CSS1 effective step) | `css1EffectiveStep`, `css1_effective_step_iff`, `css1_effective_tau_mem_Ioo` | `MonotoneSchemes.lean` |
| Theorem 4.2 (CSS1 monotonicity) | `IsCSS1Step`, `css1_monotone_step`, `css1_monotone_seq` | `MonotoneSchemes.lean` |
| Theorem 4.3 (CSS1 large-step limit) | `css1_large_step_limit` | `MonotoneSchemes.lean` |
| Theorem 4.5 (CS-modCN large-step nonmonotonicity) | `discreteConvexDeriv`, `IsCSmodCNStep`, `csmodcnHomNext`, `csmodcn_large_step_nonmonotone` | `NonmonotoneSchemes.lean` |
| Theorem 4.8 (first-order stabilized monotonicity) | `IsStab1Step`, `stab1_monotone_step`, `stab1_monotone_seq` | `MonotoneSchemes.lean` |
| Theorem 4.9 (first-order stabilized large-step limit) | `stab1HomNext`, `stab1_large_step_limit` | `MonotoneSchemes.lean` |
| Theorem 4.11 (stabilized CN/AB large-step nonmonotonicity) | `IsStabCNABStep`, `stabCNABHomNext`, `tauStarStab`, `stab_cnab_large_step_nonmonotone` | `NonmonotoneSchemes.lean` |
| Theorem 4.13 (IEQ large-step nonmonotonicity) | `ieqQ`, `ieqH`, `ieqTheta`, `IsIEQStep`, `tauStarIEQ`, `ieq_large_step_nonmonotone` | `NonmonotoneSchemes.lean` |
| Theorem 4.15 (SAV large-step nonmonotonicity) | `savSField`, `savS`, `savThetaField`, `savTheta`, `IsSAVStep`, `tauStarSAV`, `sav_large_step_nonmonotone` | `NonmonotoneSchemes.lean` |
| Section 5, Eq. (48)–(49) & continuous dependence | `perturbedInitial`, `common_perturbation_admissible`, `exact_allenCahn_continuous_dependence` | `ContinuousDependence.lean` |
| Proposition 5.1 (CS-modCN nonhomogeneous persistence) | `csmodcn_nonhomogeneous_persistence` | `PersistenceTwoStep.lean` |
| Proposition 5.2 (stabilized CN/AB nonhomogeneous persistence) | `stab_cnab_nonhomogeneous_persistence`, `explicit_periodic_perturbation_admissible` | `PersistenceTwoStep.lean` |
| Proposition 5.3 (IEQ nonhomogeneous persistence) | `ieq_nonhomogeneous_persistence` | `PersistenceAuxVar.lean` |
| Proposition 5.4 (SAV nonhomogeneous persistence) | `sav_nonhomogeneous_persistence` | `PersistenceAuxVar.lean` |
