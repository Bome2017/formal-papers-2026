# `arxiv-2607.20597` — *On mappings with Jacobian one*

Formalization of Zbigniew Jelonek, *On mappings with Jacobian one* (`arXiv:2607.20597`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Conditional Assumptions

- **Unconditional results (standard Lean axioms)**: The Main Lemma (Zariski closedness of
  $A(n, d)$ inside $\Omega(n, d)$) and the Main Theorem (irreducible-component dichotomy for
  $X(n, d)$ and dimension lower bound $\dim Y \ge n^2 - 1$ for every irreducible component $Y$ of
  $X(n, d)$) are proved unconditionally under standard Lean axioms.
- **Conditional Main Corollary**: Jelonek's Corollary (`n ≥ 3, d ≥ 6`) cites an unrefereed
  communication (`\cite{cjc}`, Alpöge, X post, July 20, 2026) asserting a counterexample to the
  Jacobian Conjecture in dimension $3$ and degree $6$. In this formalization, that unverified
  external claim is **not** axiomatized; instead, it is passed explicitly as the hypothesis
  `(h_cjc : ¬ MvPolynomial.JacobianConjectureBound ℂ 3 6)` to
  `Papers.arxiv_2607_20597.generic_counterexample_of_isIrreducible_XVar_three_six` (and more
  generally `(h_not : ¬ MvPolynomial.JacobianConjectureBound ℂ n d)` in
  `generic_counterexample_of_isIrreducible_XVar_of_not_bound`), so the theorem remains valid under
  standard Lean axioms.
- **Notation & minor formal conventions**: In `jacobian-copy.tex`,
  the abstract writes $A(n, d)$ once where $X(n, d)$ is meant (line 59; the Theorem on line 107
  uses $X(n, d)$), and the Lemma proof writes $f_n(0) = 0$ where $f_k(0) = 0$ is meant (line 89);
  no mathematical result is affected (`## Formalization Notes` is `None.`). At $n = 0$, $n^2 - 1$ in Lean
  natural-number subtraction is $0$, matching $\dim X(0, d) = 0$.

## Formalization Notes

Source: Zbigniew Jelonek, *On mappings with Jacobian one* (`arXiv:2607.20597`,
`jacobian-copy.tex`).

None.

## Source & Attribution

- **Title**: *On mappings with Jacobian one*
- **Author(s)**: Zbigniew Jelonek
- **Copyright**: Copyright © 2026 Zbigniew Jelonek (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.20597 (`arXiv:2607.20597`); arXiv math.AC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- `Papers/arxiv_2607_20597.lean` (`Papers.arxiv_2607_20597`): root re-export of all paper
  modules.
- `Papers/arxiv_2607_20597/Space.lean`: bounded-degree polynomial space `OmegaSpace n d`
  (`Ω(n, d)`), `polyOf`/`ofPoly` equivalence with `MvPolynomial.restrictTotalDegree`, universal
  Jacobian and composition coordinate polynomials, `XVar n d` (`X(n, d)`), `AVar n d` (`A(n, d)`),
  `IsJacobianCounterexample`, translation invariance, and right `SL_n(ℂ)` action `compLinearOmega`.
- `Papers/arxiv_2607_20597/Closedness.lean`: Jelonek's Main Lemma (`isClosed_affineZariski_AVar`),
  via Zariski constructibility (`AVar_eq_proj_rightInvPairSet_inter_XVar`,
  `isConstructible_affineZariski_AVar`) and Euclidean sequential closedness (`isClosed_AVar`).
- `Papers/arxiv_2607_20597/LinearOrbit.lean`: right `SL_n(ℂ)`-orbit Zariski homeomorphism
  (`slOrbitHomeomorph`), orbit irreducibility (`isIrreducible_affineZariski_slOrbit`) and Krull
  dimension `n ^ 2 - 1` (`topologicalKrullDim_slOrbit`), component point selection avoiding other
  components (`exists_mem_not_mem_other_component`), orbit containment
  (`slOrbit_subset_component_of_not_mem_other`), component dimension lower bound
  (`le_topologicalKrullDim_of_mem_irreducibleComponents_XVar`), bounded-degree stabilization from
  `(3, 6)` to `(n, d)`, and witnesses (`XVar_one_eq_AVar_one`, `isIrreducible_affineZariski_XVar_one`,
  `exists_quadratic_shear_mem_AVar`).
- `Papers/arxiv_2607_20597/Components.lean`: Jelonek's Main Theorem (`component_dichotomy_and_dim`)
  and Main Corollary (`generic_counterexample_of_isIrreducible_XVar_three_six`, conditional on
  `¬ MvPolynomial.JacobianConjectureBound ℂ 3 6`), plus joint non-vacuity checks at `(2, 1)` and
  `(3, 6)`.

### Supporting Reusable Library Modules (`PaperLib/`)

- `PaperLib/AlgebraicGeometry/AffineBezout/InverseDegree.lean`: Gabber / Bass–Connell–Wright
  degree bound `MvPolynomial.totalDegree_symm_le_pow` (`deg(F⁻¹) ≤ d ^ (n - 1)` over arbitrary
  fields).
- `PaperLib/AlgebraicGeometry/Variety/ComplexAnalyticClosure.lean`: Euclidean closure equals
  Zariski closure on Zariski-constructible subsets of `σ → ℂ`
  (`AlgebraicGeometry.isClosed_affineZariski_of_isConstructible_of_isClosed`).
- `PaperLib/AlgebraicGeometry/Variety/SpecialLinearZariski.lean`: Zariski closedness,
  irreducibility, and exact Krull dimension `n ^ 2 - 1` of `AlgebraicGeometry.specialLinearSet ℂ n`.
- `PaperLib/RingTheory/Jacobian/BoundedDegree.lean`: characteristic-zero Jacobian criterion for
  algebraic independence (`MvPolynomial.algebraicIndependent_of_det_jacobianMatrix_ne_zero`),
  `MvPolynomial.JacobianConjectureBound`, and degree/dimension stabilization.

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2607_20597'`
- `lake exe axioms --module 'Papers.arxiv_2607_20597'`
