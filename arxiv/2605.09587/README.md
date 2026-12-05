# Biharmonic Rotational Surfaces in $\mathbb{E}^4$ Are Minimal (`arXiv:2605.09587v1`)

Lean 4 formalization of Shun Maeta, *"Biharmonic rotational surfaces in the four-dimensional Euclidean space are minimal"* (`arXiv:2605.09587v1`).

## Overview

A simple rotational surface in $\mathbb{E}^4$ is parametrized by

$$X(s, \theta) = \bigl(x(s),\; y(s),\; r(s)\cos\theta,\; r(s)\sin\theta\bigr)$$

where $(x(s), y(s), r(s))$ is a unit-speed profile curve ($x'^2 + y'^2 + r'^2 = 1$) with $r(s) > 0$. The surface is **biharmonic** if its mean curvature vector field $\mathbf{H}$ satisfies $\Delta \mathbf{H} = 0$ with respect to the induced metric $g = ds^2 + r(s)^2\,d\theta^2$, and **minimal** if $\mathbf{H} \equiv 0$.

This formalization proves the main theorem (Theorem 1.1): **every biharmonic simple rotational surface in $\mathbb{E}^4$ is minimal**, both in terms of the explicit profile mean curvature vector `meanCurvatureVec` (`biharmonic_simpleRotationalSurface_isMinimal`) and in terms of the extrinsic differential-geometric predicate `TauCeti.IsMinimalAt` (`biharmonic_simpleRotationalSurface_isMinimalAt`). All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Structure

| Module | Paper Section(s) | Main Declarations |
| --- | --- | --- |
| `Papers.arxiv_2605_09587.Basic` | Sections 1–2 | `simpleRotationalSurface`, `simpleRotationalSurfaceParam`, `IsUnitSpeedProfile`, `rotationalLaplacian`, `meanCurvatureVec`, `IsBiharmonicSimpleRotationalSurface`, `meanCurvatureVec_eq_half_tauCeti_meanCurvatureVector`, `isMinimalAt_simpleRotationalSurfaceParam_iff`, `isBiharmonic_iff_ode_s` |
| `Papers.arxiv_2605_09587.Reparametrization` | Section 3 | `BiharmonicTauSystem`, `BiharmonicTauSystem.IsMinimal`, `a_eq_affine`, `b_eq_affine`, `c_eq_exp`, `contDiff_infty_{a,b,c,r,x,y}`, `shift`, `rotate`, `IsBiharmonicSimpleRotationalSurface.exists_tauSystem` |
| `Papers.arxiv_2605_09587.BranchesOneToFive` | Sections 3.1–3.5 | `NonMinimalBranch`, `branch_classification`, `not_caseI` (Proposition 3.1), `not_caseII` (Proposition 3.2), `not_caseIII` (Proposition 3.3), `not_caseIV` (Proposition 3.4), `not_caseV` (Proposition 3.5) |
| `Papers.arxiv_2605_09587.TaylorCoefficients` | Sections 3.6–3.7 | `taylor_r_derivs` (Claim 1), `taylor_xy_derivs`, `compat_deriv_hierarchy`, `polyE0`, `polyE2`, `polyE3`, `polyE4`, `polyE5`, `polyE6`, `caseVII_poly_system` |
| `Papers.arxiv_2605_09587.BranchSix` | Section 3.6 | `not_caseVI` (Proposition 3.6) |
| `Papers.arxiv_2605_09587.BranchSevenElim`, `Papers.arxiv_2605_09587.BranchSevenResultantPolys`, `Papers.arxiv_2605_09587.BranchSevenElimPoly` | Section 3.7 | `caseVII_F4`, `caseVII_F5`, `caseVII_F6`, `caseVII_F0`, `caseVII_R46`, `caseVII_R45`, `caseVII_R40`, `caseVII_Q2`, `caseVII_F_system`, `caseVII_R_system`, `caseVII_g45_bezout`, `caseVII_g40_bezout`, `caseVII_t_poly`, `caseVII_Q2_contra` |
| `Papers.arxiv_2605_09587.BranchSeven` | Section 3.7, Section 1 | `not_caseVII` (Proposition 3.7), `biharmonic_simpleRotationalSurface_isMinimal` (Theorem 1.1), `biharmonic_simpleRotationalSurface_isMinimalAt` |

## Formalization Notes

- **Global profile domain vs. local framing**: In `IsUnitSpeedProfile` and `BiharmonicTauSystem`, the profile curve $\gamma(s) = (x(s), y(s), r(s))$ is assumed to be globally defined and $C^4$ on all of $\mathbb{R}$ with $r(s) > 0$ and unit speed $x'(s)^2 + y'(s)^2 + r'(s)^2 = 1$ (so the induced metric $ds^2 + r(s)^2\,d\theta^2$ is complete, though the immersion is not assumed proper). Because $|r'(s)| \le 1$ implies at most linear growth of $r(s)$ as $|s| \to \infty$, the conformal parameter $\tau(s) = \int_0^s \frac{dw}{r(w)}$ satisfies $\tau(\mathbb{R}) = \mathbb{R}$. This global domain makes rigorous the $\tau$-translations used in Propositions 3.5–3.7 (Cases (V)–(VII)) to shift critical points or zeros of $c(\tau)$ and $a(\tau)$ to $\tau = 0$. By contrast, Section 1 of the paper motivates a local non-existence result without completeness; our formalized Theorem 1.1 (`biharmonic_simpleRotationalSurface_isMinimal` and `biharmonic_simpleRotationalSurface_isMinimalAt`) applies to globally parametrized simple rotational surfaces on $\mathbb{R} \times \mathbb{R}$.
- **Self-contained elimination for Case (VII)**: In Proposition 3.7, the paper relies on an external computer-algebra Gröbner basis computation whose cofactors $K_i$ are omitted from the manuscript. In this formalization, `BranchSevenElim`, `BranchSevenResultantPolys`, and `BranchSevenElimPoly` replace that step with a self-contained polynomial resultant and Bézout elimination verified directly in the Lean kernel.

## Source & Attribution

- **Paper**: Shun Maeta, *"Biharmonic rotational surfaces in the four-dimensional Euclidean space are minimal"*, `arXiv:2605.09587v1` (<https://arxiv.org/abs/2605.09587>).
- **Source license**: CC0 1.0 Universal (<https://creativecommons.org/publicdomain/zero/1.0/>).
