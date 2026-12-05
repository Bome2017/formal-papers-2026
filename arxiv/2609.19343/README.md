# Computing the Convex Envelope of Bivariate Piecewise Linear-Quadratic Functions in Linear Time (`arXiv:2609.19343v1`)

This formalization refutes the literal statement of Theorem 10 (`biconjugate.tex:590`, `arXiv:2609.19343v1`) under standard Lean axioms (`Papers.arxiv_2609_19343.not_t_bi_rational_subdivision`, with joint standing-hypothesis non-vacuity witness `Papers.arxiv_2609_19343.t_bi_joint_standing_nonvacuity`), while proving Theorem 9 (`Papers.arxiv_2609_19343.thm1_polyhedral_biconjugate_domain`) and formalizing all remaining compiled definitions, structural characterizations, subdifferential geometry, triangle envelopes and conjugates, Tables 1–6 calculations, and Section 6 worked examples of the paper.

## Source & Attribution

- **Title**: *Computing the convex envelope of bivariate piecewise linear-quadratic functions in linear time*
- **Author(s)**: Tanmaya Karmarkar, Yves Lucet
- **Copyright**: Copyright © 2026 Tanmaya Karmarkar, Yves Lucet (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.19343 (`arXiv:2609.19343v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

One headline theorem in `biconjugate.tex` (`arXiv:2609.19343v1`) is false as literally stated without single-quadratic-piece or decoupled-piece hypotheses and is refuted under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Theorem 10 (`biconjugate.tex:590`, `arXiv:2609.19343v1`)**: literally refuted even under all Section 2 standing hypotheses (`IsPLQ f`, `TauCeti.IsProper f`, and `effectiveDom f` admitting a polyhedral subdivision) by `Papers.arxiv_2609_19343.not_t_bi_rational_subdivision`, exhibiting the proper, continuous, compactly supported two-triangle PLQ function `Papers.arxiv_2609_19343.cePLQFun` on `Papers.arxiv_2609_19343.ceDomain` (whose biconjugate equals `-12 + 2√11 √(1 + y^2)` along `{0} × [-1/10, 1/10]`, `Papers.arxiv_2609_19343.biconjugate_cePLQFun_vertical_segment`) admitting no finite polyhedral subdivision with quadratic-over-linear pieces `Papers.arxiv_2609_19343.IsQuadOverLinearOn`; joint standing-hypothesis non-vacuity is witnessed by `Papers.arxiv_2609_19343.t_bi_joint_standing_nonvacuity`, alongside exact single-triangle and worked-example biconjugate theorems `Papers.arxiv_2609_19343.biconjugate_bilinearProd_triangleNoConvex_eq`, `Papers.arxiv_2609_19343.biconjugate_bilinearProd_triangleOneConvex_eq`, `Papers.arxiv_2609_19343.biconjugate_bilinearProd_triangleTwoConvex_eq`, `Papers.arxiv_2609_19343.biconjugate_ex1Trapezoid_eq`, and `Papers.arxiv_2609_19343.biconjugate_ex2Hexagon_eq` (see [Formalization Notes](#formalization-notes)).

Downstream results not formalized (depend on refuted Theorem 10): None. Theorem 9 holds positively under the Section 2 standing hypotheses (`Papers.arxiv_2609_19343.thm1_polyhedral_biconjugate_domain`), and all remaining compiled definitions, constructions, propositions, lemmas, corollaries, Tables 1–6 formulas, Appendix A–B triangle convex envelopes and conjugates, and Section 6 Examples 6–7 are formalized.

## Module Map

All Lean declarations reside strictly inside `namespace Papers.arxiv_2609_19343` and are exported by [`Papers/arxiv_2609_19343.lean`](Papers/arxiv_2609_19343/):

- [`Papers/arxiv_2609_19343/Preliminaries.lean`](Papers/arxiv_2609_19343/Preliminaries.lean): Sections 1–3 definitions (`vec2`, `erealArgmin`, `IsPLQ`, `IsPolyhedralSubdivision`, `IsParabolicRegion`, `IsParabolicSubdivision`, `IsParabolicFun`, `IsConjugatePieceType1`–`4`), minimizer inclusion, Rockafellar–Wets Prop. 10.21 PLQ regularity, four-step piecewise biconjugate decomposition, and 2D indefinite quadratic reduction.
- [`Papers/arxiv_2609_19343/TriangleEnvelopes.lean`](Papers/arxiv_2609_19343/TriangleEnvelopes.lean): Appendix A.1–A.2 closed-form convex envelopes of `(x, y) ↦ x * y` on zero-convex-edge (`triangleNoConvexEnv`) and one-convex-edge (`triangleOneConvexEnv`) triangles, plus horizontal-chord splitting for three-convex-edge triangles (`horizSplitPoint`).
- [`Papers/arxiv_2609_19343/TwoConvexAndConjugates.lean`](Papers/arxiv_2609_19343/TwoConvexAndConjugates.lean): Appendix A.3–A.4 parabolic convex envelope (`triangleTwoConvexParabolic`), counterexample and two-piece repair (`exampleTwoConvexRepairedEnv`) on `conv{(2, 1), (0, 0), (1, 0)}`, and Appendix B vertex/segment conjugates (`bilinearEdgeConjParabolic`, `oneConvexParabolaPoly`).
- [`Papers/arxiv_2609_19343/SubdifferentialDomain.lean`](Papers/arxiv_2609_19343/SubdifferentialDomain.lean): Section 4 interior subdifferentials (Proposition 1, Corollary 2), closed convex cone polyhedrality in `ℝ^2`, and vertex subdifferentials (Proposition 3) with a nonconvex parabolic counterexample.
- [`Papers/arxiv_2609_19343/ExamplesAndCounterexamples.lean`](Papers/arxiv_2609_19343/ExamplesAndCounterexamples.lean): Section 5 `IsQuadOverLinearOn` rational piece class, Section 6 Example 6 trapezoidal biconjugate (`ex1Trapezoid`, `ex1BiconjugateFun`), and multi-piece counterexample `cePLQFun`.
- [`Papers/arxiv_2609_19343/EdgeSubdifferentials.lean`](Papers/arxiv_2609_19343/EdgeSubdifferentials.lean): Section 4 linear-edge subdifferentials (Lemma 4, Proposition 5, Corollary 6) and Piece 1 / Piece 5 verifications.
- [`Papers/arxiv_2609_19343/ParabolicEdgesAndCones.lean`](Papers/arxiv_2609_19343/ParabolicEdgesAndCones.lean): Section 4 nonparallel linear edges (Corollary 7) and parabolic boundary cones (Proposition 8, Table 3 row 4).
- [`Papers/arxiv_2609_19343/Theorem1BiconjugateDomain.lean`](Papers/arxiv_2609_19343/Theorem1BiconjugateDomain.lean): Section 4 positive proof of Theorem 9 (`thm1_polyhedral_biconjugate_domain`), joint standing-hypothesis non-vacuity witness (`thm1_joint_standing_nonvacuity`), bounded-piece characterization (`isPolyhedralSubdivision_biconjugate_of_bounded_PLQ`), and Section 2 domain-subdivision sharpness (`not_polyhedral_biconjugate_domain_without_convex_subdivision`).
- [`Papers/arxiv_2609_19343/BiconjugateExpressions.lean`](Papers/arxiv_2609_19343/BiconjugateExpressions.lean): Section 2 PLQ overlap necessity (`not_isPLQ_nonmatching_inf`) and PSD/NSD quadratic characterizations, Tables 1–2 witnesses, Section 5 conjugate cases 1–4 (`case4ParabolicConj`), Theorem 10 counterexample and non-vacuity, and Appendix A.3.3 second-root counterexample.
- [`Papers/arxiv_2609_19343/TriangleConjugates.lean`](Papers/arxiv_2609_19343/TriangleConjugates.lean): Appendix B.1–B.3 full piecewise conjugates of `bilinearProd + δ_T` over zero-, one-, two-, and split three-convex-edge triangles.
- [`Papers/arxiv_2609_19343/SectionSixExample1.lean`](Papers/arxiv_2609_19343/SectionSixExample1.lean): Section 6 Example 6 seven-piece planar conjugate (`ex1ConjPiece1`–`7`), extreme-point checks, and Table 5 piecewise biconjugate supremum.
- [`Papers/arxiv_2609_19343/SectionSixExample2.lean`](Papers/arxiv_2609_19343/SectionSixExample2.lean): Section 6 Example 7 hexagonal domain (`ex2Hexagon`), 4-triangle biconjugate (`ex2R11`–`14`), Table 6 seven-piece conjugate, and printed Table 6 typo verifications.

## Scope & Verification

- Every theorem and lemma in `Papers/arxiv_2609_19343/` relies strictly on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no custom axioms.
- Narrative linear-time runtime/complexity claims in the introduction and conclusion are algorithmic remarks about complexity of symbolic computation and are not formalized as Turing-machine/runtime bounds; all mathematical definitions, theorems, propositions, lemmas, corollaries, Tables 1–6 formulas, and worked examples in the compiled TeX are formalized.
- Mathematical discrepancies found in `biconjugate.tex` (`arXiv:2609.19343v1`) are documented and machine-checked in [Formalization Notes](#formalization-notes).

## Formalization Notes

This section records compiled mathematical discrepancies and typos observed in `biconjugate.tex` (`arXiv:2609.19343v1`, Tanmaya Karmarkar & Yves Lucet, *"Computing the convex envelope of bivariate piecewise linear-quadratic functions in linear time"*) together with their formal Lean 4 verifications in `namespace Papers.arxiv_2609_19343` (all proved under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`).

### 1. Theorem 10 (`biconjugate.tex:590`, `arXiv:2609.19343v1`) — Rational Biconjugate Subdivision

- **Compiled statement**: Theorem 10 (`biconjugate.tex:590–592`) asserts that for a bivariate PLQ function under the standing Section 2 hypotheses, the biconjugate admits a polyhedral subdivision on whose pieces it has the quadratic-over-linear rational form Equation (9) (`Papers.arxiv_2609_19343.IsQuadOverLinearOn`).
- **Discrepancy**: Even for a proper, continuous, compactly supported two-triangle PLQ function `Papers.arxiv_2609_19343.cePLQFun` whose effective domain is the compact convex polygon `Papers.arxiv_2609_19343.ceDomain = ceTri1 ∪ ceTri2` with a finite polyhedral subdivision (`Papers.arxiv_2609_19343.isPLQ_cePLQFun`, `Papers.arxiv_2609_19343.isProper_cePLQFun`, `Papers.arxiv_2609_19343.isPolyhedralSubdivision_ceDomain`, `Papers.arxiv_2609_19343.continuousOn_toReal_cePLQFun`), coupling distinct quadratic pieces yields the non-rational hyperbolic formula `-12 + 2√11 √(1 + y^2)` along `{0} × [-1/10, 1/10]` (`Papers.arxiv_2609_19343.biconjugate_cePLQFun_vertical_segment`), so `(cePLQFun)^{**}` admits no finite closed or polyhedral cover by `Papers.arxiv_2609_19343.IsQuadOverLinearOn` pieces (`Papers.arxiv_2609_19343.not_exists_polyhedral_quadOverLinear_cePLQFun`) and has a curved circular contact locus (`Papers.arxiv_2609_19343.not_isConvexPolyhedron_ceTri1_contactLocus`).
- **Lean verification (`BiconjugateExpressions.lean`, `ExamplesAndCounterexamples.lean`)**:
  - Disproof: `Papers.arxiv_2609_19343.not_t_bi_rational_subdivision`.
  - Joint standing-hypothesis non-vacuity witness: `Papers.arxiv_2609_19343.t_bi_joint_standing_nonvacuity` (together with exact single-triangle and worked-example biconjugate theorems `Papers.arxiv_2609_19343.biconjugate_bilinearProd_triangleNoConvex_eq`, `Papers.arxiv_2609_19343.biconjugate_bilinearProd_triangleOneConvex_eq`, `Papers.arxiv_2609_19343.biconjugate_bilinearProd_triangleTwoConvex_eq`, `Papers.arxiv_2609_19343.biconjugate_ex1Trapezoid_eq`, and `Papers.arxiv_2609_19343.biconjugate_ex2Hexagon_eq`).

### 2. Section 4 Example 1 (`biconjugate.tex:355`, `arXiv:2609.19343v1`) — Interior Subdifferential Line of `(x₁ + x₂)^2 / 4`

- **Compiled statement**: `biconjugate.tex:355` states that for `q(x) = (x₁ + x₂)^2 / 4` on the interior of its piece, the subdifferential lies in `{s : s₂ = 0}` between `(0, 0)` and `(1, 1)`.
- **Discrepancy**: The gradient `(x₀ + x₁)/2 · (1, 1)` lies on the diagonal segment `[(0, 0), (1, 1)] ⊆ {s | s₀ - s₁ = 0}` rather than `{s | s₁ = 0}`. At the interior point `(1/2, 1/2)`, `(1/2, 1/2)` belongs to the subdifferential and has second coordinate `1/2 ≠ 0`.
- **Lean verification (`SubdifferentialDomain.lean`)**: `Papers.arxiv_2609_19343.subdifferential_table1_piece4_interior_subset` and `Papers.arxiv_2609_19343.vec2_half_half_mem_subdifferential_table1_piece4`.

### 3. Proposition 3 (`biconjugate.tex:361`, `arXiv:2609.19343v1`) — Nonconvex Parabolic Regions

- **Compiled statement**: Proposition 3 (`biconjugate.tex:360–362`) states that `∂(q_p + I_P)(v)` is an unbounded polyhedral set for any parabolic unbounded region `P` and vertex `v` of `P`.
- **Discrepancy**: Convexity of `P` (or passage to `conv(P)` as noted later in `biconjugate.tex:490–492`) is needed for polyhedrality of the global subdifferential. On the unbounded nonconvex parabolic region `nonconvParabolicP = {x | -x₀ ≤ 0 ∧ -x₁ ≤ 0 ∧ -x₀^2 + x₁ ≤ 0}` at its extreme point `(0, 0)` with `q_p(x) = (x₀ + x₁)^2`, `∂(q_p + δ_P)(0)` contains the parabolic boundary curve `(-2t^2, 1 + 2t)` (`t ≥ 0`) and is not a convex polyhedron.
- **Lean verification (`SubdifferentialDomain.lean`)**: `Papers.arxiv_2609_19343.not_isConvexPolyhedron_subdifferential_nonconvex_parabolicRegion` (and the positive convex theorem `isConvexPolyhedron_and_unbounded_subdifferential_vertex`).

### 4. Section 4 Examples 2, 3, and 5 (`biconjugate.tex:393–395, 476, 522`, `arXiv:2609.19343v1`) — Shifted Inequality System & Normal Cone Shift

- **Compiled statements**:
  1. `biconjugate.tex:393`, `476`, and `522` paste an inequality system (`-x - 2y - 4 ≤ 0`, `x + 2y - 4 ≤ 0`, `48x - 56y + 4xy + x^2 + 4y^2 - 184 ≤ 0`) in which `(0, 0)` lies strictly in the interior rather than being a vertex (whereas the actual Section 6 Example 6 Piece 1 and Piece 5 regions are defined in Section 6, lines 669 and 677).
  2. `biconjugate.tex:395` writes `N_{P₁}(V) = {s : s₂ ≤ 0, s₁ - s₂ ≤ 2}` at `V = (0, 0)`, which is the shifted subdifferential `∂(2 x₀ + δ_{P₁})(0)` (`s₁ - s₀` constant is `2` after adding `∇q(0) = (2, 0)`), whereas the normal cone is `N_{P₁}(0) = {s | s₁ ≤ 0 ∧ s₀ - s₁ ≤ 0}`.
- **Lean verification (`EdgeSubdifferentials.lean`)**: `Papers.arxiv_2609_19343.zero_mem_interior_pastedExampleP1`, `Papers.arxiv_2609_19343.convexNormalCone_piece1ExampleRegion_zero`, `Papers.arxiv_2609_19343.subdifferential_piece1ExampleRegion_zero`, and `Papers.arxiv_2609_19343.not_mem_convexNormalCone_piece1ExampleRegion_vec2_1_0` (`(1, 0) ∉ N_{P₁}(0)`).

### 5. Proposition 5 (`biconjugate.tex:436, 453`, `arXiv:2609.19343v1`) — Pointwise vs. Edge-Union Subdifferential

- **Compiled statement**: Proposition 5 (`biconjugate.tex:436`) states that for any `x ∈ L`, `∂f(x)` equals the full Minkowski sum `{s̄ + ŝ : b s̄₁ - 2 a s̄₂ - b d + 2 a e = 0, ŝ₁ = -m ŝ₂, ŝ₂ ≥ 0}` (and line 453 writes `f(x) = ...` for `∂f(x)`).
- **Discrepancy**: At an individual relative-interior edge point `x ∈ ri(L)`, `∂f(x) = {∇q_p(x) + λ(-m, 1) | λ ≥ 0}` is a single ray inside that Minkowski sum (and the closure of the union over `ri(L)` fills the Minkowski sum when non-parallel); for example, on the lower halfplane `P = {y | y₁ ≤ 0}` with `q_p(y) = (y₀ + y₁)^2` at `x = (0, 0)`, `(1, 1)` belongs to the Minkowski sum `{s̄ + ŝ | ...}` yet `(1, 1) ∉ ∂(q_p + δ_P)(0)`.
- **Lean verification (`EdgeSubdifferentials.lean`)**: `Papers.arxiv_2609_19343.subdifferential_halfplane_zero_ne_prop3_formula` (alongside the positive formulas `subdifferential_parabolic_linearBoundary_eq_ray`, `prop3_union_subset_minkowski_halfplane`, and `isConvexPolyhedron_prop3_minkowski_sum`).

### 6. Corollary 6 (`biconjugate.tex:470, 477`, `arXiv:2609.19343v1`) — Gradient Line Constant and Piece 5 Gradient

- **Compiled statements**:
  1. `biconjugate.tex:470` prints the gradient line equation after substitution as `m s̄₁ - s̄₂ + q / (2 m) = 0`.
  2. `biconjugate.tex:477` prints `∇f(x₁, x₂) = (1/2)(s₁ - s₂)` for `f(x₁, x₂) = (1/4)(x₁ + x₂)^2` along `x₁ + x₂ = 0`.
- **Discrepancy**:
  1. Substituting `a = 1/(4m)`, `b = 1/2`, `d = -q/(2m)`, `e = q/2` into `b s̄₀ - 2 a s̄₁ - b d + 2 a e = 0` yields `m s̄₀ - s̄₁ + q = 0` (the factor `1/(2m)` multiplies the entire equation, not only `q`).
  2. For `f(x₀, x₁) = (x₀ + x₁)^2 / 4`, the gradient is `(1/2)(x₀ + x₁, x₀ + x₁)`, which vanishes (`(0, 0)`) along `x₀ + x₁ = 0`.
- **Lean verification (`EdgeSubdifferentials.lean`)**: `Papers.arxiv_2609_19343.cor2_gradient_line_equation` and `Papers.arxiv_2609_19343.grad_piece5_at_ray_eq_zero`.

### 7. Section 6 Example 6 (`biconjugate.tex:671, 682`, `arXiv:2609.19343v1`) — Extreme Points of Pieces 2 and 7

- **Compiled statements**:
  1. `biconjugate.tex:671` lists the extreme points of Piece 2 (`{s | s₁ - 2 ≤ 0, s₁ - s₀ - 1 ≤ 0, 2 - s₁ - s₀ ≤ 0}`) as `(1/2, 3/2)` and `(1/2, 3/2)`.
  2. `biconjugate.tex:682` lists `(0, 0)` as the vertex of Piece 7 (`{s | 1 - s₀ ≤ 0, 2 - s₁ ≤ 0}`).
- **Discrepancy**: Piece 2 has two distinct extreme points `(1/2, 3/2)` and `(1, 2)`, while `(0, 0)` does not belong to Piece 7, whose unique extreme point is `(1, 2)`.
- **Lean verification (`SectionSixExample1.lean`)**: `Papers.arxiv_2609_19343.ex1ConjPiece2_extreme_vertices` and `Papers.arxiv_2609_19343.ex1ConjPiece7_extreme_vertex_not_zero`.

### 8. Section 6 Example 7, Table 6 (`biconjugate.tex:775, 780`, `arXiv:2609.19343v1`) — Printed Typos in `s₁` and `s₆`

- **Compiled statements**:
  1. `biconjugate.tex:775` prints `s₁ = -5 s₁ + 4 s₂ - 20`.
  2. `biconjugate.tex:780` prints `s₆ = s₁^2 / 8 + s₁ s₂ / 2 + s₁ + s₂^2 / 8 - 2 s₂ + 2`.
- **Discrepancy**:
  1. At the hexagon vertex `(vₓ, vᵧ) = (-5, 4)` with `f(v) = -20`, the vertex conjugate `vₓ s₀ + vᵧ s₁ - vₓ vᵧ` is `-5 s₀ + 4 s₁ + 20`. At `(-6, -5)` in Piece 1, the true conjugate evaluates to `30 ≠ -10`.
  2. Along the convex edge `y = 2 x - 4` (`m = 2, q = -4`), `bilinearEdgeConjParabolic 2 (-4)` is `s₀^2 / 8 + s₀ s₁ / 2 + s₁^2 / 2 + s₀ - 2 s₁ + 2` (coefficient `1/2`, not `1/8`, on `s₁^2`). At `(6, -3)` in Piece 6, the true conjugate evaluates to `14 ≠ 85/8`.
- **Lean verification (`SectionSixExample2.lean`)**: `Papers.arxiv_2609_19343.ex2Table6_s1_sign_erratum` and `Papers.arxiv_2609_19343.ex2Table6_s6_coeff_erratum`.

### 9. Appendix A.3.2–A.3.3 (`biconjugate.tex:1019–1044`, `arXiv:2609.19343v1`) — Single Quadratic Envelope Formula for Two Convex Edges

- **Compiled statement**: Appendix A.3 (`biconjugate.tex:1019–1044`) asserts that unconstrained `E₁–E₂` conjugation yields the convex envelope on the entire triangle (giving both `±2√(m_h m_w)` formulas), and in particular asserts that `(x^2 + 2√2 x y + 2 y^2 - x + 2 y) / (3 + 2√2)` is the convex envelope of `x y` on `conv{(2, 1), (0, 0), (1, 0)}`.
- **Discrepancy**: The single quadratic formula is exact on the whole triangle when the opposite edge `v₂ v₃` has slope `-√(m_h m_w)` (`isConvexEnvelopeOn_triangleTwoConvexParabolic`), whereas on `conv{(2, 1), (0, 0), (1, 0)}` the opposite edge `[(0, 0), (1, 0)]` is horizontal (`0 ≠ -1/√2`). On this triangle, `x y ≥ 0`, so `0` is a convex minorant, yet both displayed single-quadratic roots take strictly negative values at `(1/2, 0)` and hence are not the convex envelope. The true convex envelope combines the one-convex-edge rational formula on `x + √2 y ≤ 1` with the parabolic quadratic on `x + √2 y > 1`.
- **Lean verification (`TwoConvexAndConjugates.lean`, `BiconjugateExpressions.lean`)**: `Papers.arxiv_2609_19343.not_isConvexEnvelopeOn_exampleTwoConvexParabolic`, `Papers.arxiv_2609_19343.not_isConvexEnvelopeOn_exampleTwoConvexSecondRoot`, and `Papers.arxiv_2609_19343.isConvexEnvelopeOn_exampleTwoConvexRepairedEnv`.
