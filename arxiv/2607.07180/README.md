# Schanuel Integration and Euler Characteristic of Semi-algebraic Sets (`arXiv:2607.07180`)

Formalization in Lean 4 (`v4.36.0`) of Yuxuan Xiao, *Schanuel Integration and Euler
Characteristic of Semi-algebraic Sets* (`arXiv:2607.07180`, `math.AG`, 2026).

## Source & Attribution

- **Title**: *Schanuel Integration and Euler Characteristic of Semi-algebraic Sets*
- **Author(s)**: Yuxuan Xiao
- **Copyright**: Copyright © 2026 Yuxuan Xiao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.07180 (`arXiv:2607.07180`); arXiv math.AG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, lemmas, theorems, corollaries, and remarks in the compiled source
(`Euler_Characteristic_of_Semi_Algebraic_Sets.tex`, Sections 1–5)
are formalized in `namespace Papers.arxiv_2607_07180` and proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no
axiomatized external theorems.

In the two-dimensional Fubini argument (`Papers/arxiv_2607_07180/BasisIndependence.lean`), rather
than forming two-dimensional cells directly over the enlarged polynomial family $L_1$ (which could
introduce root functions of polynomials in $L_1 \setminus L$ whose $x$-derivatives are not in
$L_1$), the proof delineates the $L$-root functions over each 1D cell $C$ of an $L_1$-adapted CAD:
every such root function arises from $L$ while its graph over $C$ lies inside an $L_1$-cell and is
therefore $L_1$-sign-invariant, so Remark 1 applies unconditionally.

## Module Map

- **`Papers/arxiv_2607_07180.lean`**: top-level umbrella module re-exporting all nine submodules.
- **`Papers/arxiv_2607_07180/OneDimIntegral.lean`** (Section 2): one-dimensional Schanuel
  integrability `IsIntegrable1D`, jump `pointJump`, integral `integral1D`, linearity, affine
  change-of-variables invariance (`integral1D_comp_affine`), interval/ray/singleton evaluations, and
  non-integrability witnesses (`not_isIntegrable1D_indicator_int_range`, `not_isIntegrable1D_sin`).
- **`Papers/arxiv_2607_07180/SchanuelIntegral.lean`** (Section 2): iterated Schanuel integrability
  `IsStdIntegrable` and `stdIntegral`, recursive partial slices `iteratedSlice`, block-splitting
  identities (`stdIntegral_append_eq`), ordered-basis integration `IsIntegrableWrt`/`integralWrt`,
  linearity, and basis-independent `IsIntegrable`, `eulerCharFun`, and `schanuelEulerChar`.
- **`Papers/arxiv_2607_07180/ConvexEuler.lean`** (Section 2): Schanuel integrability and Euler
  characteristic evaluations for compact convex bodies (`schanuelEulerChar_of_isCompact_convex`)
  and nonempty relatively open convex sets (`schanuelEulerChar_of_relOpen_convex`,
  `schanuelEulerChar_of_isOpen_convex`), plus integer lattice non-integrability witnesses.
- **`Papers/arxiv_2607_07180/SemialgebraicHomeomorph.lean`** (Section 3): open unit cubes
  `openCube`, semialgebraic homeomorphisms `IsSemialgebraicHomeomorph`, coordinate reversal
  `revCoord`/`revPoly`, and `Fin.snoc` graph/band cells with explicit semialgebraic homeomorphisms
  onto open cubes.
- **`Papers/arxiv_2607_07180/CAD.lean`** (Section 3): `L`-invariance `IsPolySignInvariant`,
  Collins projection `projPoly` and monotonicity `projPoly_mono`, `Fin.snoc`-ordered CADs
  `IsSnocCAD`, and Theorem 3.1 (`cad_theorem`).
- **`Papers/arxiv_2607_07180/RootExtension.lean`** (Section 4): Proposition 4.1
  (`isIntegrableWrt_indicator_of_isSemialgebraic`), Lemma 4.2 smooth local simple-root extension
  (`exists_contDiffOn_extend_simple_root`), and Remark 1 monotonicity/constancy of root functions
  (`monotone_root_of_closed_pderiv_one`).
- **`Papers/arxiv_2607_07180/BasisIndependence.lean`** (Sections 1 & 4): Chen's permutation
  reduction (Proposition 4.3 `permutation_reduction`), two-dimensional Schanuel Fubini
  (`stdIntegral_swap_fin_two`), and basis independence for indicator functions of semialgebraic
  sets (Theorem 4.4 / Theorem 1.1 `isIntegrable_indicator_of_isSemialgebraic`,
  `integralWrt_indicator_eq_schanuelEulerChar`, `integralWrt_indicator_eq`).
- **`Papers/arxiv_2607_07180/SimplicialCells.lean`** (Section 5): relatively open simplices
  `geomOpenSimplex`, explicit stick-breaking semialgebraic homeomorphisms onto open cubes, and
  open-simplex partitions of finite geometric and abstract simplicial complexes.
- **`Papers/arxiv_2607_07180/EulerCharacteristic.lean`** (Sections 1 & 5):
  - Semialgebraic isomorphism invariance (Proposition 5.1,
    `schanuelEulerChar_eq_of_isSemialgebraicHomeomorph`).
  - Open cube and CAD cell formulas (`schanuelEulerChar_openCube`,
    `schanuelEulerChar_eq_pow_of_isSemialgebraicHomeomorph_openCube`,
    `schanuelEulerChar_isCAD_cell`, Corollary 5.2).
  - Agreement with van den Dries's CAD Euler characteristic
    (`schanuelEulerChar_eq_realSemialgebraicEulerChar`), constant-coefficient Borel--Moore Euler
    characteristic (`schanuelEulerChar_eq_borelMooreEulerChar_of_locallyCompact`,
    `schanuelEulerChar_eq_borelMooreEulerChar_zmod_two_of_locallyCompact`,
    `schanuelEulerChar_eq_sum_borelMooreEulerChar_of_isCAD`), and CW Euler characteristic on
    compact semialgebraic sets (`schanuelEulerChar_eq_cwEulerChar_of_isCompact`).
  - Simplicial complex Euler characteristic formulas and compact triangulation form (Corollary 5.3,
    `schanuelEulerChar_eq_sum_simplicialComplex_of_isSemialgebraicHomeomorph`,
    `exists_triangulation_schanuelEulerChar_eq_sum`).
  - Disjoint additivity, inclusion--exclusion, and product formulas (Proposition 5.4, Corollary 5.5,
    Proposition 5.6), together with concrete evaluations on spheres `S^1`/`S^2`, the punctured open
    unit disk, standard simplices, and product cylinders.

### Supporting Reusable Modules

- **`PaperLib/Geometry/RealAlgebraic/BorelMooreEuler.lean`**: locally closed / locally compact
  bridge, `RealAlgebraic.borelMooreEulerChar`, homeomorphism invariance, CW Euler characteristic
  comparison, and compact semialgebraic inclusion--exclusion.
- **`PaperLib/Geometry/RealAlgebraic/BorelMoorePair.lean`**: compact-pair complement
  Borel--Moore homology via fiber-preserving NDRs and simplicial subcomplexes, stereographic
  compactification into `S^n`, coefficient-ring independence, and closed--open additivity.
- **`PaperLib/Geometry/RealAlgebraic/BorelMooreComparison.lean`**: cell-to-Euclidean
  homeomorphisms and comparison `RealAlgebraic.borelMooreEulerChar k A =
  TauCeti.realSemialgebraicEulerChar A` on locally closed / locally compact semialgebraic sets.

## Formalization Notes

All numbered theorems, propositions, lemmas, corollaries, and remarks in Sections 1–5 are
formalized faithfully with no statement discrepancies. In Proposition 5.1, the source paper's
convention for "semi-algebraic isomorphism" is made explicit as a semialgebraic homeomorphism
(`IsSemialgebraicHomeomorph`, i.e., a homeomorphism whose graph is semialgebraic), matching
standard real algebraic geometry conventions and Corollary 5.2.
