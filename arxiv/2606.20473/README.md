# Formalization of *Invariants of the Colored Braid Groupoid* (`arXiv:2606.20473`)

## Formalization Notes

**Source**: Illia E. Rohozhkin, *Invariants of the Colored Braid Groupoid*, `arXiv:2606.20473v1` (`main-en.tex`, CC BY 4.0; see [Source & Attribution](#source--attribution) below for full license attribution).

All main results of `arXiv:2606.20473` (Theorems 2.1, 2.2, and 2.3, Section 2.4, Section 3, Appendix A, and Appendix B) are mathematically sound and verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). During formalization we recorded two modeling adaptations for Definition 2.1 / Theorem 2.1 and five minor typographical or convention discrepancies in `main-en.tex`, together with machine-checked counterexample witnesses to the literal misprints and sharp amended statements.

---

### Modeling Adaptations (Definition 2.1 and Theorem 2.1)

- **Combinatorial strict triangulations in `AbstractFlipGroupoid` (Definition 2.1)**: `Papers.arxiv_2606_20473.AbstractFlipGroupoid` is defined over all combinatorial strict planar triangulations on $n + 3$ vertices with a fixed outer triangle `outer` (`StrictTriangulation`), rather than restricting the object set to geometrically Delaunay-realizable triangulations. Because the flip groupoid relations (Relations I–IV) and both matrix representations (`rationalFieldRepFunctor` and `orthogRepFunctor`) depend solely on the combinatorial triangulation data, this formulation strictly generalizes the Delaunay-realizable subgroupoid (and geometric strict Delaunay realizations are formalized separately in `PaperLib.Geometry.Euclidean.EnclosedDelaunay` and verified for Example 1.1 in `example11_isStrictDelaunay`).
- **Algebraic Artin-presentation construction of Theorem 2.1 (`colBraidToFlipGroupoid`)**: The groupoid functor `Papers.arxiv_2606_20473.colBraidToFlipGroupoid : ColoredBraidGroupoid n ⥤ AbstractFlipGroupoid n outer` (Theorem 2.1) is constructed algebraically from the Artin presentation of `ColoredBraidGroupoid n` by assigning explicit caterpillar half-twist flip words (`elemTrace`, `braidToFlipPair`) to the elementary generators and verifying the far-commutativity and braid relations (`genPair_comm`, `genPair_braid`) via machine-checked local patch homotopies (`checkHomotopy_sound`), rather than via Delaunay wall-crossing transversality of `SmoothBraid` dynamical systems. The topological dynamical-system side (`SmoothBraid`, `TopologicalColoredBraid`, and canonical functors into configuration-space fundamental groupoids) is formalized separately in `SmoothBraids.lean`, `ArtinHalfTwists.lean`, and `ArtinConfigFunctor.lean`.

---

### 1. Shared-Edge Cardinality in Definition 2.1 (`main-en.tex:245`)

- **Source text (`main-en.tex:243–246`)**: Definition 2.1 writes that for generators $g^{H_i}_{H_j}$ ($i \neq j$) on $n + 3$ vertices, $|H_i \cap H_j| = 3n + 1$ (and $3n + 3$ when $i = j$).
- **Note**: Each strict triangulation on $n + 3$ vertices has $3(n + 3) - 6 = 3n + 3$ edges (Equation (1.1), `main-en.tex:202`, `edges_number_formula`), and a single diagonal flip replaces exactly one interior edge while keeping all remaining $(3n + 3) - 1 = 3n + 2$ edges common (whereas the number of shared interior *triangles* out of $2n + 1$ is $2n - 1$). In particular, for $n = 2$ ($5$ vertices), $K_5$ has $\binom{5}{2} = 10$ edges and every strict triangulation has $9$ edges, so $|H_i \cap H_j| \ge 8 > 7 = 3 \cdot 2 + 1$ for every pair of triangulations.
- **Formalized counterexample & repair**:
  - Counterexample witness: `Papers.arxiv_2606_20473.def21_shared_edges_erratum` (`FlipGroupoid.lean`).
  - Amended theorem: `Papers.arxiv_2606_20473.isSingleFlip_card_inter_edges` (`FlipGroupoid.lean`) and `EuclideanGeometry.IsFlipPair.card_inter_edges_add_three` (`PaperLib/Geometry/Euclidean/StrictTriangulation.lean`).

---

### 2. Reversed Matrix Multiplication Order vs Categorical Composition (`main-en.tex:362, 465`)

- **Source text (`main-en.tex:362, 365–367, 465, 468–470`)**: Equations (2.7) and (2.14) define
  $$f_{n+3}(g^{H_p}_{H_q} g^{H_q}_{H_r} \cdots g^{H_u}_{H_v}) = A^{H_u}_{H_v} \cdots A^{H_q}_{H_r} A^{H_p}_{H_q},$$
  reversing left-to-right word order because matrices act on column coordinate vectors from the left while groupoid generators in Equation (2.1) (`main-en.tex:229`) compose left-to-right ($g_1 g_2$ applies $g_1$ first, then $g_2$).
- **Clarification**: Under standard matrix multiplication `*`, $f_{n+3}(g_1 g_2) = A_2 A_1$ is anti-multiplicative with respect to word order (`A_2 * A_1 ≠ A_1 * A_2` in general), which in Mathlib's `CategoryTheory` coincides directly with a covariant `Functor` into `CategoryTheory.SingleObj (Matrix.GeneralLinearGroup (Fin (2 * n + 1)) K)` because categorical composition `A ≫ B` in `SingleObj G` is defined as `B * A`.
- **Formalized witness & theorems**:
  - Non-commutativity witness: `Papers.arxiv_2606_20473.erratum_word_product_order_noncomm` (`PropertiesAndExamples.lean`).
  - Covariant groupoid functors and word-product formulas: `Papers.arxiv_2606_20473.rationalFieldRepFunctor`, `rationalFieldRepFunctor_ofWord_val` (`RationalRepresentation.lean`), `orthogRepFunctor`, `orthogRepFunctor_ofWord_val` (`OrthogonalRepresentation.lean`).

---

### 3. Subscript Typo in the Rightmost Factor of Equation (2.8) (`main-en.tex:400, 402`)

- **Source text (`main-en.tex:399–403`)**: In Section 2.3, the third (rightmost) $3 \times 3$ matrix on the right-hand side of Equation (2.8) is printed with $\cos\phi_{2345}$ and $\sin\phi_{2345}$ (duplicating the subscripts of the middle factor on `L396–397`).
- **Note**: As shown in the author's explicit derivation in Appendix A (`main-en.tex:546–548` and `L594–596`), that rightmost factor corresponds to the quadrilateral $(1, 2, 4, 5)$ and carries angle $\phi_{1245}$ rather than $\phi_{2345}$.
- **Formalized counterexample & repair**:
  - Counterexample witness: `Papers.arxiv_2606_20473.erratum_eq_pentagon_korep_typo_2345` (`PropertiesAndExamples.lean`).
  - Amended theorems: `Papers.arxiv_2606_20473.korepanov_pentagon_3x3_repaired` (`PropertiesAndExamples.lean`), `appA_pentagon_eq`, and `pentagon_product_eq_one` (`KorepanovPentagon.lean`).

---

### 4. Real vs Complex Vertex Parameters in Section 2.3 (`main-en.tex:411` vs `L435, L460`)

- **Source text (`main-en.tex:411, 435, 460`)**: Line 411 introduces parameters $\zeta_i \in \mathbb{C}$, whereas line 435 specifies that *"all square roots are taken to be positive"* (with purely imaginary entries arising when real differences have opposite signs, as in Appendix B `L639–901`), and Remark 2.4 (`L460`) determines quadrilateral vertex types using strict inequalities $\zeta_u < \zeta_s < \zeta_v < \zeta_t$.
- **Note**: Arbitrary distinct complex parameters $\zeta_i \in \mathbb{C}$ neither admit a compatible strict order `<` nor have real cross-ratios with positive real square roots. For Theorem 2.2 (`rationalFieldRepFunctor`), arbitrary distinct parameters over any field $K$ (including $\mathbb{Q}$ and $\mathbb{C}$) work without restriction; for Theorem 2.3 (`orthogRepFunctor`), the parameter domain matching `L435`, Remark 2.4 (`L460`), Appendix A, and Appendix B is injective real parameters $\zeta : \mathrm{Fin}(n + 3) \to \mathbb{R}$ with matrix entries in $\mathbb{C}$ via `cSqrtRat : ℝ → ℂ`.
- **Formalized witness & repair**:
  - Non-real cross-ratio witness: `Papers.arxiv_2606_20473.erratum_complex_params_cross_ratio_not_real` (`PropertiesAndExamples.lean`).
  - Amended theorems: `Papers.arxiv_2606_20473.pentagon_product_eq_one` (`KorepanovPentagon.lean`) and `Papers.arxiv_2606_20473.orthogRepFunctor` (`OrthogonalRepresentation.lean`).

---

### 5. Omitted Imaginary Units in Appendix B Decimal Summary Matrices (`main-en.tex:816–825, 933–939, 949–958`)

- **Source text (`main-en.tex:815–958`)**: In Appendix B, the individual single-flip factor matrices (`L639–803` and `L861–904`) explicitly display the imaginary unit $i$ on hyperbolic entries (e.g., `-0.77459667i` on `L861`), whereas the rounded $9 \times 9$ summary product matrices (`L815–825`, `L930–940`, `L949–958`) print only the numerical magnitudes without `i`.
- **Note**: Omitting `i` from the purely imaginary entries of $A_{b_{kl}}$ breaks complex orthogonality $A A^{\mathsf{T}} = I_9$: in row 3 (`main-en.tex:933`), the sum of squares without `i` is $1 + \frac{3}{5} + \frac{9}{10} + \frac{9}{16} + \frac{15}{16} = 4 \neq 1$, whereas with the exact imaginary entries $-\frac{3}{4} i$ and $\sqrt{-15/16} = \frac{\sqrt{15}}{4} i$ from the factor product, $1 + \frac{3}{5} + \frac{9}{10} - \frac{9}{16} - \frac{15}{16} = 1$.
- **Formalized witness & exact verification**:
  - Counterexample and restored-`i` witness: `Papers.arxiv_2606_20473.erratum_appB_printed_row_not_unit_norm` (`PropertiesAndExamples.lean`).
  - Exact algebraic verification for $b_{\zeta_4 \zeta_7}$ and $b_{\zeta_5 \zeta_6}$: `Papers.arxiv_2606_20473.appBPureBraids_orthog_props` (`PropertiesAndExamples.lean`).

## Source & Attribution

- **Title**: *Invariants of the Colored Braid Groupoid*
- **Author(s)**: Illia E. Rohozhkin
- **Copyright**: Copyright © 2026 Illia E. Rohozhkin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.20473 (`arXiv:2606.20473v1`); arXiv math.GN
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Source Structure

This repository formalizes the mathematics of Illia E. Rohozhkin, *Invariants of the Colored Braid Groupoid* (`arXiv:2606.20473v1`), verified in Lean 4 with `0` `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Bilingual source bundle note**: The arXiv source archive includes both the English manuscript `main-en.tex` (declared as `"toplevel"` in `00README.json`, 1,018 lines) and an uncompiled Russian companion manuscript `main-ru.tex` with a 1:1 correspondence of section structure, equations, and LaTeX labels. All Lean identifiers, docstrings, and line citations follow `main-en.tex`.
- **Reusable geometric infrastructure (`PaperLib`)**:
  - `PaperLib.Geometry.Euclidean.EnclosedDelaunay`: Planar empty-circumcircle Delaunay quadruples and triangles for finite point configurations enclosed in a triangle (`IsEmptyCocircularQuad`, `IsDelaunayTriangle`, `EnclosedConfig`, `IsDelaunayGeneric`).
  - `PaperLib.Geometry.Euclidean.StrictTriangulation`: Combinatorial strict planar triangulations with a designated outer triangle (`OrientedTriangle`, `StrictTriangulation`), Euler edge and face counts ($3v - 6 = 3n + 3$ edges, $2v - 5 = 2n + 1$ interior triangles), diagonal flip pairs (`IsFlipPair`, shared-edge count $3n + 2$), and explicit 5-vertex Delaunay realizations (`fin5Triangulation`, `fin5FlippedTriangulation`).

## Module & Declaration Map

All paper-specific declarations reside in `namespace Papers.arxiv_2606_20473` and are re-exported by `Papers/arxiv_2606_20473.lean`:

| Module | Source Coverage (`main-en.tex`) | Key Declarations |
|:--- |:--- |:--- |
| `SmoothBraids.lean` | Sec. 1.1, 1.3 (`L90–147`) | `SmoothBraid`, `SmoothBraid.toConfigPath`, `SmoothBraid.toUnorderedConfigLoop`, `SmoothBraidIsotopy` |
| `ColoredBraidGroupoid.lean` | Sec. 1, 1.2 (`L86`, `L115–125`) | `ColoredBraidGroupoid`, `ColoredBraidGroupoid.instGroupoid`, `ColoredBraidGroupoid.gen`, `ColoredBraidGroupoid.hom_induction_on`, `ColoredBraidGroupoid.autEquivPureSubgroup`, `ColoredBraidOn`, `ColoredBraidOn.equivColoredBraidGroupoid` |
| `ArtinHalfTwists.lean` | Sec. 1.1, 1.3 (`L106–147`) | `TopologicalColoredBraid`, `SmoothBraid.sigma`, `elemTwistPath_comm`, `elemTwistPath_braid`, `braidToPath` |
| `ArtinConfigFunctor.lean` | Sec. 1.1–1.3 (`L90–147`) | `toTopologicalColoredBraid`, `toFundamentalGroupoidInBall`, `toFundamentalGroupoidInConvexOpen` |
| `FlipGroupoid.lean` | Sec. 1.3.1–1.3.3, Sec. 2 Def. 2.1 (`L148–253`) | `example11Triangulation`, `example11_oneIndexedEdges`, `example11_isStrictDelaunay`, `braidStabilizeHom`, `braidStabilizeAddThree`, `edges_number_formula`, `interior_triangles_count`, `FlipTriangulation`, `triBasisEquiv`, `IsSingleFlip`, `isSingleFlip_card_inter_edges`, `def21_shared_edges_erratum`, `AbstractFlipGroupoid`, `AbstractFlipGroupoid.rel_inv_cancel`, `AbstractFlipGroupoid.rel_pentagon`, `AbstractFlipGroupoid.rel_far_commute`, `AbstractFlipGroupoid.liftFunctor` |
| `RationalRepresentation.lean` | Sec. 2.2, Thm. 2.2 (`L306–373`) | `rationalQuadOp`, `rationalSingleFlipOp`, `rationalFlipMatrix`, `rationalFlipGL`, `rationalFieldRepFunctor`, `rationalRepFunctor`, `rationalFieldRepFunctor_ofWord_val` |
| `KorepanovPentagon.lean` | Sec. 2.3, App. A (`L375–436`, `L514–598`) | `cSqrtRat`, `QuadType`, `kCos`, `kSin`, `kCos_sq_add_kSin_sq`, `pentagonStepMatrix`, `pentagon_product_eq_one`, `appAMatrix1`–`appAMatrix5`, `appAMatrices_orthog`, `appA_pentagon_eq` |
| `OrthogonalRepresentation.lean` | Sec. 2.3, Thm. 2.3 (`L409–482`) | `orthogQuadOp`, `orthogSingleFlipOp`, `orthogFlipMatrix`, `orthogFlipMatrix_transpose_mul_self`, `orthogFlipGL`, `orthogFlipGL_symm_eq_inv`, `orthogRepFunctor`, `orthogRepFunctor_ofWord_val` |
| `CaterpillarFlipTrace.lean` | Sec. 2.1 (`L254–304`) | `stdBaseStrictTriangulation`, `stdBaseFlipTriangulation`, `coloringPerm`, `permFlipFunctor`, `baseFlipTriangulation`, `GlobalQuadTrace`, `commute_disjoint_quad_traces` |
| `LocalPatchHomotopy.lean` | Sec. 2.1 (`L268–304`) | `IsPatchState`, `PatchMove`, `checkHomotopy`, `checkHomotopy_sound` |
| `CaterpillarPatchEmbed.lean` | Sec. 2.1 (`L254–304`) | `embInit`, `embShift`, `embInit_isPatchState`, `embShift_isPatchState`, `IsPatchState.mapPerm` |
| `BraidFlipFunctor.lean` | Sec. 2.1 Thm. 2.1, Sec. 2.2–2.3 (`L254–304`) | `elemTrace`, `FlipBraidPair`, `braidToFlipPair`, `colBraidToFlipGroupoidStd`, `colBraidToFlipGroupoid`, `colBraidRationalFieldRep`, `colBraidRationalRep`, `colBraidOrthogRep` |
| `PureBraidUnipotency.lean` | Sec. 3 (`L501`) | `det_one_add_of_sq_eq_zero`, `quadPairing`, `starAmb`, `quadPairing_rationalSingleFlipOp`, `rationalSingleFlipOp_starAmb`, `closedHom_rational_unipotent` |
| `OrthogGaugeEquiv.lean` | Sec. 2.3, Sec. 3 (`L421–482`, `L501`) | `orthogGaugeDiag`, `orthogFlipMatrix_eq_gauge_conj`, `orthogWordMatrixProduct_eq_gauge_conj`, `closedHom_orthog_unipotent` |
| `PropertiesAndExamples.lean` | Sec. 2.4, Sec. 3, App. B (`L484–504`, `L600–959`) | `orthogRepFunctor_map_orthogonal`, `colBraidOrthogRep_map_orthogonal`, `rationalRepFunctor_not_orthogonal`, `colBraidRationalRep_not_orthogonal`, `pureBraidRationalFieldHom`, `pureBraidRationalHom`, `pureBraidOrthogHom`, `pureBraid_rational_unipotent`, `pureBraid_orthog_unipotent`, `pureBraidRationalFieldHom_sigma_sq_ne_one`, `pureBraidOrthogHom_sigma_sq_ne_one`, `borromeanBraid`, `borromeanBraid_ne_one`, `borromeanBraid_eq_commutator`, `pureBraidRationalHom_borromean_eq_one`, `pureBraidOrthogHom_borromean_eq_one`, `appBPureBraid47`, `appBPureBraid56`, `appBPureBraids_commute`, `appBPureBraids_orthog_props`, `korepanov_pentagon_3x3_repaired`, plus formalization notes witnesses |

## Formalization Context

All core theorems of `arXiv:2606.20473` (Theorems 2.1, 2.2, and 2.3, together with the properties in Section 2.4, Section 3, Appendix A, and Appendix B) hold after standard typographical/notational clarifications documented in `## Formalization Notes`.
