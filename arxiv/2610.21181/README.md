# Oka--Weil Approximation for Polynomials with Exponents in Compact Convex Sets

Lean 4 (`v4.36.0`, module system) formalization of Duong Thi Thuy Van and Kieu Phuong Chi,
*Oka-Weil approximation theorem for polynomials with exponents in compact convex sets in
$\mathbb{R}^n$* (`arXiv:2610.21181`, 2026).

## Formalization Notes

### Pullback Escaping Hypersurfaces in Remark 6.2(1)

- **Source location**: Remark 6.2(1) (`arXiv:2610.21181`, `Chi-Van_Oka-Weiltheorem.tex:1592-1594`).
- **Statement in source**: Remark 6.2(1) states that *"The preimages of escaping hypersurfaces in
  $\mathbb{C}^{N_j}$ need not escape in $\mathbb{C}^n$, because $\pi_j$ may have unbounded
  fibres."*
- **Mathematical note**: Under the paper's definition of escaping families (`Chi-Van_Oka-Weiltheorem.tex:1522-1526`),
  a family $(Z_t)_{t \ge 0}$ escapes if $Z_t \cap B = \varnothing$ for every compact subset $B$
  and all sufficiently large $t$. Since every monomial map $\pi_j : \mathbb{C}^n \to \mathbb{C}^{N_j}$
  is continuous, the image $\pi_j(B) \subset \mathbb{C}^{N_j}$ is compact for every compact
  $B \subset \mathbb{C}^n$. Hence if $(q_t)_{t \ge 0}$ escapes in $\mathbb{C}^{N_j}$, then
  $\{q_t = 0\} \cap \pi_j(B) = \varnothing$ for large $t$, so
  $\pi_j^{-1}(\{q_t = 0\}) \cap B = \varnothing$ for large $t$: the pullback family
  $(q_t \circ \pi_j)_{t \ge 0}$ **always** escapes in $\mathbb{C}^n$, regardless of whether
  $\pi_j$ has unbounded fibres. (What fails in Remark 6.2(1) is the opposite implication—escaping
  in $\mathbb{C}^n$ need not characterize the infinite intersection $\widehat{K}^\Gamma$ by a
  single finite-stage polynomial family in $\mathcal{B}_j$.)
- **Formalization**:
  - `Papers.arxiv_2610_21181.isContinuousPolyFamily_pullback_monomialMap` and
    `Papers.arxiv_2610_21181.isEscapingHypersurfaceFamily_pullback_monomialMap` prove the general
    pullback continuity and escape properties under standard Lean axioms (`propext`,
    `Classical.choice`, `Quot.sound`).
  - `Papers.arxiv_2610_21181.unbounded_fibre_pullback_escaping_witness` constructs an explicit
    witness ($\pi(z_1, z_2) = z_1$, unbounded fibre $\{0\} \times \mathbb{C}$, and
    $q_t(w) = w - (1 + t)$) showing both an unbounded fibre and an escaping pullback family.
- **Downstream impact**: Nothing downstream depends on this sentence in Remark 6.2(1).

## Source & Attribution

- **Title**: *Oka-Weil approximation theorem for polynomials with exponents in compact convex sets in $\mathbb R^n$*
- **Author(s)**: Duong Thi Thuy Van, Kieu Phuong Chi
- **Copyright**: Copyright © 2026 Duong Thi Thuy Van, Kieu Phuong Chi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.21181 (`arXiv:2610.21181`); arXiv math.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses & Scope

The results in Section 5 that invoke Sigurðardóttir's torus Oka--Weil theorem (Corollary 5.3,
Proposition 5.6, the general projection corollary of Example 5.7, Corollary 5.8, Example 5.9,
and Proposition 5.10) and their Section 1 / Section 4 specializations explicitly take the named
`Prop` binder `Papers.arxiv_2610_21181.SigurdardottirTorusOkaWeilProp` (Á. E. Sigurðardóttir,
*Holomorphic approximation by polynomials with exponents restricted to a convex cone*,
`arXiv:2409.12132v3`, Theorem 1.1), rather than assuming it as an axiom:

- `Papers.arxiv_2610_21181.torus_corona_certificate_and_finite_stage` (Corollary 5.3)
- `Papers.arxiv_2610_21181.block_criterion`,
  `Papers.arxiv_2610_21181.hasOkaWeilProperty_of_block_criterion` (Proposition 5.6)
- `Papers.arxiv_2610_21181.hasOkaWeilProperty_of_blockCone_proj_subset` (Example 5.7)
- `Papers.arxiv_2610_21181.dimtwo_finite_stage` (Corollary 5.8)
- `Papers.arxiv_2610_21181.hasOkaWeilProperty_dim_le_two`
- `Papers.arxiv_2610_21181.face_restriction_convex_and_okaWeil` (Proposition 5.10, 3rd conjunct)
- `Papers.arxiv_2610_21181.hasOkaWeilProperty_nonclosedBidiscSet` (Example 5.9)
- `Papers.arxiv_2610_21181.thmC`, `Papers.arxiv_2610_21181.thmC_coordSubspace` (Theorem C)
- `Papers.arxiv_2610_21181.thmD_dim_two` (Theorem D, $n = 2$ specialization)

Theorems A, B, and D (general finite-stage and rational polyhedral cases), Sections 2--4
(including Gordan's lemma, the polynomial/rational Chart theorems, the rational polyhedral Oka--Weil
theorems, the five-way finite-stage equivalence, and the non-polyhedral certificate example `K_{r,s}`),
Theorem 5.4, Example 5.5, Example 5.7's concrete set `blockPolydiscSet`, and Section 6 (Theorem 6.1,
Remark 6.2, Theorem 6.3, and Example 6.4) do not depend on `SigurdardottirTorusOkaWeilProp`.

Where proofs do not use a standing paper hypothesis, the formalized theorem omits it cleanly and
documents the generalization (for instance, omitting `IsCompact S` in `thmA`, `thmB`, `thmD`, and
`thmD_rationalPolyhedral`; omitting `I.Nonempty` in `anchor_theorem_part_a`,
`anchor_theorem_part_a_of_hasAnchorConditionA1`, and `anchor_theorem_part_b`; omitting `J.Nonempty`
and `J ≠ Finset.univ` in `block_criterion` and `face_restriction_convex_and_okaWeil`; omitting
`IsCompact` in `notMem_algHull_implies_escaping_polyFamily` and
`algRationalHull_eq_rationalHull_of_torus`; and omitting `0 < s` in `isAlgConvex_certificateK` and
`algHull_certificateBaseAlgebra_eq`).

## Module Map & Paper Correspondence

Root export module: [Papers/arxiv_2610_21181.lean](Papers/arxiv_2610_21181/) (namespace
`Papers.arxiv_2610_21181`).

| Module | Paper Section / Results | Main Declarations |
| --- | --- | --- |
| [Defs.lean](Papers/arxiv_2610_21181/Defs.lean) | Sec. 1--2 (Eq. (1.1), Sec. 2) | `IsExponentCone`, `coneOfSet`, `coneMonoid`, `polyConeDegree`, `polyCone`, `polySet`, `polySet_eq_polyCone`, `algHull`, `algRationalHull`, `rationalHull`, `IsAlgConvex`, `IsRationallyConvex`, `IsMonomialAlgebra`, `goodExponents`, `goodLocus`, `goodExponentsCone`, `goodLocusCone`, `IsSparsePolyhedronAround`, `uniformClosureAlg`, `uniformClosureRatAlg`, `HasOkaWeilProperty`, `HasRationalOkaWeilProperty`, `IsContinuousPolyFamily`, `IsEscapingHypersurfaceFamily`, `SigurdardottirTorusOkaWeilProp` |
| [GoodLocus.lean](Papers/arxiv_2610_21181/GoodLocus.lean) | Sec. 2 (Lemma 2.1, Corollary 2.2, Example 2.3) | `goodLocus_strata_tfae`, `subset_goodLocus_of_isAlgConvex`, `subset_goodLocus_of_isRationallyConvex`, `exists_finset_goodExponents_cover`, `nonempty_interior_of_isAlgConvex`, `nonempty_interior_of_algRationalHull_eq`, `notMem_zero_of_isAlgConvex_of_ne_positiveOrthant`, `notMem_zero_of_algRationalHull_eq_of_ne_positiveOrthant`, `triangleSet`, `coneOfSet_triangleSet_eq`, `goodLocusCone_triangleSet_eq`, `isAlgConvex_triangleBidiscSet`, `algHull_triangleSet_unitTorus_eq`, `not_isBounded_algHull_unitTorus`, `algHull_triangleSet_singleton_zero_fst_eq` |
| [OkaWeilClassical.lean](Papers/arxiv_2610_21181/OkaWeilClassical.lean) | Sec. 3 (Gelfand `(G1)`--`(G3)`, classical Oka--Weil) | `characterSpace_norm_apply_le`, `exists_characterSpace_apply_eq_zero_of_not_isUnit`, `exists_sum_mul_eq_one_of_forall_characterSpace_ne_zero`, `isUnit_of_forall_characterSpace_ne_zero`, `oka_weil_polynomial`, `oka_weil_rational` |
| [MonomialCharts.lean](Papers/arxiv_2610_21181/MonomialCharts.lean) | Sec. 3 (Eq. (3.1), Lemma 3.1, Lemma 3.2, Theorem 3.3, Eq. (3.2), Theorem 3.4) | `IsFGMonomialAlgebra`, `monomialMap`, `algHull_eq_preimage_polynomialHull`, `algRationalHull_eq_preimage_rationalHull`, `exists_point_eval_eq_of_algHom_monomial_ne_zero`, `eq_empty_of_polynomialHull_eq_union`, `eq_empty_of_rationalHull_eq_union`, `chart_theorem_poly`, `chart_theorem_rat`, `IsRationalPolyhedralCone`, `fg_polyCone_of_isRationalPolyhedralCone`, `rational_polyhedral_oka_weil_poly`, `rational_polyhedral_oka_weil_rat` |
| [RationalPolyhedralExamples.lean](Papers/arxiv_2610_21181/RationalPolyhedralExamples.lean) | Sec. 3 (Example 3.5, Example 3.6) | `cuspAlgebra`, `cuspDisc`, `not_approx_coord_on_cuspDisc`, `cusp_monoid_ne_coneMonoid`, `threeFacesCone`, `isRationalPolyhedralCone_threeFacesCone`, `polyCone_threeFacesCone_eq`, `goodLocusCone_threeFacesCone_eq`, `closure_range_monomialMap_threeFacesGenerators`, `notMem_range_monomialMap_threeFacesGenerators_and_exists_algHom`, `threeFacesBidiscSet`, `image_threeFacesBidiscSet_eq`, `hasOkaWeilProperty_threeFacesBidiscSet`, `threeFacesTwoPointSet`, `hasOkaWeilProperty_threeFacesTwoPointSet` |
| [ReinhardtAndExamples.lean](Papers/arxiv_2610_21181/ReinhardtAndExamples.lean) | Sec. 4 (Example 4.4) & Sec. 5 (Proposition 5.1, Example 5.2, cones of Examples 5.5, 5.7, 5.9) | `reinhardt_algHull_tfae` (on `Complex.IsReinhardt`), `irrationalRaySet`, `latticeClosedCone_irrationalRayCone_eq_bot`, `dualCone_irrationalRayCone_eq`, `certificateCone`, `certificateK`, `isCompact_certificateK`, `certificateK_norm_bound`, `piCone`, `piCone_anchor_strict`, `blockCone`, `single_notMem_blockCone`, `blockCone_lattice_witnesses`, `nonclosedRaySet`, `coneOfSet_nonclosedRaySet`, `not_isClosed_coneOfSet_nonclosedRaySet`, `not_fg_polySet_nonclosedRaySet` |
| [FiniteStages.lean](Papers/arxiv_2610_21181/FiniteStages.lean) | Sec. 4 (Theorem 4.1, Remark 4.2, Remark 4.3, Example 4.4) | `finite_stage_tfae`, `hasOkaWeilProperty_of_exists_fg_compact_algHull`, `hasOkaWeilProperty_iff_exists_fg_compact_algHull`, `hasOkaWeilProperty_iff_exists_corona_certificate`, `hasOkaWeilProperty_iff_exists_bounded_sparsePolyhedron`, `exists_bounded_sparsePolyhedron_subset`, `algHull_sup_bound_iff`, `algHull_finite_stage_conditions_iff`, `isCompact_algHull_and_okaWeil_of_exists_fg_compact_algHull`, `characterSpace_eq_eval_of_exists_goodExponents_ne_zero`, `not_hasOkaWeilProperty_iff_exists_characterSpace_annihilating`, `isAlgConvex_certificateK`, `certificateBaseAlgebra`, `algHull_certificateBaseAlgebra_eq`, `exists_corona_certificate_certificateK`, `hasOkaWeilProperty_certificateK` |
| [AnchorCriterion.lean](Papers/arxiv_2610_21181/AnchorCriterion.lean) | Sec. 5 (Corollary 5.3, Theorem 5.4) | `torus_corona_certificate_and_finite_stage`, `HasAnchorConditionA1`, `HasAnchorConditionA2`, `anchorAlgebra`, `anchor_theorem_part_a`, `anchor_theorem_part_a_of_hasAnchorConditionA1`, `anchor_theorem_part_b`, `hasOkaWeilProperty_of_anchor_part_a`, `hasOkaWeilProperty_of_anchor_part_a_of_hasAnchorConditionA1`, `hasOkaWeilProperty_of_anchor_part_b`, `not_hasAnchorConditionA2_certificateCone`, `hasAnchorConditionA1_certificateCone`, `notMem_zero_polynomialHull_proj_certificateK`, `hasOkaWeilProperty_certificateK_via_anchor` |
| [BlockCriterion.lean](Papers/arxiv_2610_21181/BlockCriterion.lean) | Sec. 5 (Example 5.5, Proposition 5.6, Example 5.7) | `not_isPolyhedralCone_piCone`, `coneOfSet_piConeCap_eq`, `hasAnchorConditionA1_piCone`, `hasAnchorConditionA2_piCone`, `piPolydiscSet`, `hasOkaWeilProperty_piCone`, `hasOkaWeilProperty_piPolydiscSet`, `sliceSet`, `coordProjFinset`, `HasBlockConditionB1`, `HasBlockConditionB2`, `block_criterion`, `hasOkaWeilProperty_of_block_criterion`, `nonempty_interior_blockCone`, `not_isPolyhedralCone_blockCone`, `coneOfSet_blockConeCap_eq`, `blockMonomialEquiv`, `hasBlockConditionB1_blockCone`, `hasBlockConditionB2_blockCone`, `blockProjBidisc`, `hasOkaWeilProperty_of_blockCone_proj_subset`, `blockPolydiscSet`, `hasOkaWeilProperty_blockPolydiscSet` |
| [DimensionTwoAndFaces.lean](Papers/arxiv_2610_21181/DimensionTwoAndFaces.lean) | Sec. 5 (Corollary 5.8, Example 5.9, Proposition 5.10) | `dimtwo_finite_stage`, `nonclosedBidiscSet`, `isCompact_nonclosedBidiscSet`, `isAlgConvex_nonclosedBidiscSet`, `hasOkaWeilProperty_nonclosedBidiscSet`, `hasOkaWeilProperty_dim_le_two`, `face_restriction_convex_and_okaWeil` |
| [Applications.lean](Papers/arxiv_2610_21181/Applications.lean) | Sec. 6 (Theorem 6.1, Remark 6.2, Theorem 6.3, Example 6.4) | `notMem_algHull_implies_escaping_polyFamily`, `sparse_oka_stolzenberg`, `algHull_eq_iInter_preimage_polynomialHull`, `isContinuousPolyFamily_pullback_monomialMap`, `isEscapingHypersurfaceFamily_pullback_monomialMap`, `unbounded_fibre_pullback_escaping_witness`, `reinhardt_explicit_escaping_family`, `rational_oka_weil_of_fg_compact_rationalHull`, `rational_oka_weil_of_fg_compact_algHull`, `algRationalHull_eq_rationalHull_of_torus`, `rational_oka_weil_of_torus`, `rational_oka_weil_cases`, `circleInTriangleSet`, `image_circleInTriangleSet_eq`, `algHull_circleInTriangleSet_eq`, `algRationalHull_circleInTriangleSet_eq`, `not_polyApprox_inv_secondCoord_on_circleInTriangleSet`, `two_zero_mem_zeroSet_prod_disjoint`, `not_exists_escaping_polyFamily_circleInTriangleSet_at_two_zero`, `algRationalHull_triangleSet_unitTorus_eq` |
| [MainTheorems.lean](Papers/arxiv_2610_21181/MainTheorems.lean) | Sec. 1 (Theorems A--D) | `thmA`, `thmB`, `thmC`, `thmC_coordSubspace`, `thmD`, `thmD_rationalPolyhedral`, `thmD_dim_two` |

## Upstream Carrier Reuse

This formalization builds directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` objects:

- `MvPolynomial (Fin n) ℂ`, `ConvexCone ℝ (Fin n → ℝ)`, `WeakDual.characterSpace ℂ A`, `C(K, ℂ)`,
  and `integralClosure ℚ ℂ` from `Mathlib`;
- `TauCeti.polynomialHull`, `TauCeti.IsPolynomiallyConvex`, `TauCeti.linearIndependent_exp`,
  polydisc power series, Carathéodory's theorem, and torus integration from `TauCeti`;
- `PaperLib.Analysis.SeveralComplexVariables.Reinhardt` (`Complex.IsReinhardt`) and
  `PaperLib.Analysis.SeveralComplexVariablesDbar.{CompactSupport,GlobalDolbeault}` for
  Reinhardt sets and the classical polynomial and rational Oka--Weil theorems via
  Hörmander/Dolbeault machinery.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2610_21181
lake exe axioms --module Papers.arxiv_2610_21181
```
