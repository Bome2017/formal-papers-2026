module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ş. İlker Birbil, Wenhao Chi, "Local
   Violation Certification for Linear Predict-Then-Optimize Pipelines", arXiv:2608.04474 (v1),
   https://arxiv.org/abs/2608.04474. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04474.Defs
public import Papers.arxiv_2608_04474.LinearGeometry
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Transforms

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Local Violation Rate Characterization (`arXiv:2608.04474v1`)

This module formalizes Sections 5.1–5.3 of Ş. İlker Birbil and Wenhao Chi, *"Local Violation
Certification for Linear Predict-Then-Optimize Pipelines"* (`arXiv:2608.04474v1`):

1. **Gaussian pushforward and half-space tail laws**: under `localInputDist x₀ Sigma = N(x₀, Σ)`,
   the affine piece `x ↦ C₀ x + d₀` pushes forward to `N(C₀ x₀ + d₀, C₀ Σ C₀ᵀ)`, linear projections
   `x ↦ ⟪a, x⟫` push forward to `gaussianReal ⟪a, x₀⟫ (aᵀ Σ a)`, hyperplanes `{x | ⟪a, x⟫ = b₀}`
   carry zero Gaussian mass when `Σ ≻ 0` and `a ≠ 0`, and both open and closed half-spaces evaluate
   to `Φ(-d^*_Σ(x₀)) = Q(d^*_Σ(x₀))`.
2. **Facet representation of `X₀` and exit probability bound**: we represent the active-basis
   polyhedron `X₀` by its non-trivial facets `nontrivialFacets` (at most `d - m` facets), prove
   positivity of every facet Mahalanobis margin at `x₀`, and establish the union and Chernoff exit
   bounds `P_local(X ∉ X₀) ≤ ∑_j Φ(-ρ_j(x₀)) ≤ (J / 2) exp(-ρ_min² / 2) ≤ J exp(-ρ_min² / 2)`.
3. **Small-perturbation condition and isotropic specialization**: we define
   `SmallPerturbationCondition`, prove its `minFacetMargin` equivalence, prove
   `P_local(X ∉ X₀) ≤ ε₀` for `ε₀ ∈ (0, 1)`, prove achievability under covariance scaling
   `σ² • Σ`, and establish the isotropic characterization in terms of `minEuclideanFacetDist`.
4. **Closed-form local violation rate, sign thresholds, and rare-event benchmarks**: we define
   `singleComponentViolationSet`, prove the outer-measure squeeze
   `|P.real S - P.real H| ≤ P.real X₀ᶜ` without measurability assumptions on `S`, deduce
   `|ν_local - Φ(-d^*_Σ(x₀))| ≤ ε₀` for both `lpOptimalSol A c ∘ affinePredictor B b` and any
   optimal LP selector on `X₀` (plus the isotropic case), characterize the `1 / 2` safety
   threshold by the sign of `d^*_Σ(x₀)`, and establish two-sided Birnbaum–Mitrinović tail brackets
   together with the `d^*_Σ = 5` benchmark `2.8 × 10⁻⁷ < Φ(-5) < 3 × 10⁻⁷`
   (`1 / Φ(-5) > 3.3 × 10⁶`).

## Main declarations

- **Gaussian affine & projection laws**: `map_affine_localInputDist`, `map_inner_localInputDist`,
  `map_affineDot_localInputDist`, `localInputDist_hyperplane_eq_zero`,
  `localInputDist_real_halfspace_gt`, `localInputDist_real_halfspace_ge`,
  `localInputDist_real_facet_gt`, `localInputDist_real_facet_ge`.
- **Facet geometry & exit probability**: `facetNormal`, `facetOffset`, `nontrivialFacets`,
  `card_nontrivialFacets_le`, `IsNondegenerateVertexOptimal.basisRegion_eq_nontrivialFacets`,
  `IsNondegenerateVertexOptimal.mahalanobisMargin_facet_pos`, `minFacetMargin`,
  `localInputDist_exit_union_le_sum`, `localInputDist_compl_basisRegion_le_sum`,
  `localInputDist_compl_basisRegion_le_half_mul_exp`,
  `localInputDist_compl_basisRegion_le_mul_exp`.
- **Small-perturbation regime**: `SmallPerturbationCondition`,
  `smallPerturbationCondition_iff_le_minFacetMargin`,
  `localInputDist_compl_basisRegion_le_of_smallPerturbation`,
  `IsNondegenerateVertexOptimal.exists_scale_smallPerturbationCondition`,
  `euclideanFacetDist`, `minEuclideanFacetDist`, `smallPerturbationCondition_smul_one_iff`,
  `localInputDist_compl_basisRegion_smul_one_le`.
- **Closed-form violation rate & tail decay**: `singleComponentViolationSet`,
  `abs_violationRate_sub_le_compl`, `local_violation_rate_approx_of_selector`,
  `local_violation_rate_approx`, `euclideanSignedDist`, `local_violation_rate_approx_isotropic`,
  `strictAnti_stdNormalCDF_neg`, `mahalanobisSignedDist_pos_iff_stdNormalCDF_lt_half`,
  `mahalanobisSignedDist_nonpos_iff_half_le_stdNormalCDF`,
  `birnbaum_lt_stdNormalCDF_neg`, `stdNormalCDF_neg_lt_mitrinovic`,
  `stdNormalCDF_neg_five_lt`, `gt_stdNormalCDF_neg_five`,
  `three_million_lt_inv_stdNormalCDF_neg_five`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2608.04474v1`), Sections 5.1–5.3:
- , , :
  `map_affine_localInputDist`, `map_inner_localInputDist`, `map_affineDot_localInputDist`,
  `localInputDist_real_halfspace_gt`, and `localInputDist_real_halfspace_ge`.
- , : `facetNormal`, `facetOffset`,
  `nontrivialFacets`, `card_nontrivialFacets_le`, `minFacetMargin`,
  `localInputDist_compl_basisRegion_le_sum`, `localInputDist_compl_basisRegion_le_half_mul_exp`,
  and `localInputDist_compl_basisRegion_le_mul_exp`.
- : `SmallPerturbationCondition`,
  `smallPerturbationCondition_iff_le_minFacetMargin`,
  `localInputDist_compl_basisRegion_le_of_smallPerturbation`, `minEuclideanFacetDist`,
  `smallPerturbationCondition_smul_one_iff`, and `localInputDist_compl_basisRegion_smul_one_le`.
- , , , ,
  , : `singleComponentViolationSet`,
  `local_violation_rate_approx_of_selector`, `local_violation_rate_approx`,
  `local_violation_rate_approx_isotropic`, `mahalanobisSignedDist_pos_iff_stdNormalCDF_lt_half`,
  `mahalanobisSignedDist_nonpos_iff_half_le_stdNormalCDF`, `stdNormalCDF_neg_five_lt`,
  `gt_stdNormalCDF_neg_five`, and `three_million_lt_inv_stdNormalCDF_neg_five`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix RealInnerProductSpace NNReal

namespace Papers.arxiv_2608_04474

/-! ### 1. Gaussian Affine Pushforward, Projections, and Half-Space Probabilities -/

section GaussianHalfspaces

/-- Pushing `localInputDist x₀ Sigma` along `x ↦ C₀.toEuclideanLin x + WithLp.toLp 2 d₀` yields
`multivariateGaussian (C₀.toEuclideanLin x₀ + WithLp.toLp 2 d₀) (C₀ * Sigma * C₀ᵀ)`. -/
theorem map_affine_localInputDist {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ}
    (hSigma : Sigma.PosSemidef) (C₀ : Matrix κ ι ℝ) (d₀ : κ → ℝ) :
    (localInputDist x₀ Sigma).map (fun x ↦ C₀.toEuclideanLin x + WithLp.toLp 2 d₀) =
      multivariateGaussian (C₀.toEuclideanLin x₀ + WithLp.toLp 2 d₀) (C₀ * Sigma * C₀ᵀ) := by
  rw [localInputDist_def]
  exact TauCeti.Probability.map_affine_multivariateGaussian x₀ hSigma C₀ (WithLp.toLp 2 d₀)

/-- Pushing `localInputDist x₀ Sigma` along the linear functional `x ↦ ⟪a, x⟫` yields the univariate
Gaussian `gaussianReal ⟪a, x₀⟫ (⟪a, Sigma.toEuclideanLin a⟫).toNNReal`. -/
theorem map_inner_localInputDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ a : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosSemidef) :
    (localInputDist x₀ Sigma).map (fun x ↦ ⟪a, x⟫) =
      gaussianReal ⟪a, x₀⟫ (⟪a, Sigma.toEuclideanLin a⟫).toNNReal := by
  rw [localInputDist_def]
  exact TauCeti.Probability.map_inner_multivariateGaussian x₀ a hSigma

/-- Quadratic-form identity identifying the variance `⟪a, Sigma.toEuclideanLin a⟫` along
`a = violationHalfspaceNormal C₀ w` with `w ⬝ᵥ ((C₀ * Sigma * C₀ᵀ) *ᵥ w)`. -/
lemma inner_violationHalfspaceNormal_toEuclideanLin {m p : ℕ} (C₀ : Matrix (Fin m) (Fin p) ℝ)
    (Sigma : Matrix (Fin p) (Fin p) ℝ) (w : Fin m → ℝ) :
    ⟪violationHalfspaceNormal C₀ w, Sigma.toEuclideanLin (violationHalfspaceNormal C₀ w)⟫ =
      w ⬝ᵥ ((C₀ * Sigma * C₀ᵀ) *ᵥ w) := by
  have hlhs :
      ⟪violationHalfspaceNormal C₀ w, Sigma.toEuclideanLin (violationHalfspaceNormal C₀ w)⟫ =
        (C₀ᵀ *ᵥ w) ⬝ᵥ (Sigma *ᵥ (C₀ᵀ *ᵥ w)) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      violationHalfspaceNormal_ofLp, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  calc
    ⟪violationHalfspaceNormal C₀ w, Sigma.toEuclideanLin (violationHalfspaceNormal C₀ w)⟫
        = (C₀ᵀ *ᵥ w) ⬝ᵥ (Sigma *ᵥ (C₀ᵀ *ᵥ w)) := hlhs
    _ = (w ᵥ* C₀) ⬝ᵥ ((Sigma * C₀ᵀ) *ᵥ w) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_transpose]
    _ = w ⬝ᵥ (C₀ *ᵥ ((Sigma * C₀ᵀ) *ᵥ w)) := (Matrix.dotProduct_mulVec w C₀ _).symm
    _ = w ⬝ᵥ ((C₀ * Sigma * C₀ᵀ) *ᵥ w) := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Pushing `localInputDist x₀ Sigma` along the affine scalar score `x ↦ w ⬝ᵥ (C₀ *ᵥ x.ofLp + d₀)`
yields `gaussianReal (w ⬝ᵥ (C₀ *ᵥ x₀.ofLp + d₀)) (w ⬝ᵥ ((C₀ * Sigma * C₀ᵀ) *ᵥ w)).toNNReal`. -/
theorem map_affineDot_localInputDist {m p : ℕ} (x₀ : EuclideanSpace ℝ (Fin p))
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hSigma : Sigma.PosSemidef)
    (C₀ : Matrix (Fin m) (Fin p) ℝ) (d₀ w : Fin m → ℝ) :
    (localInputDist x₀ Sigma).map (fun x ↦ w ⬝ᵥ (C₀ *ᵥ x.ofLp + d₀)) =
      gaussianReal (w ⬝ᵥ (C₀ *ᵥ x₀.ofLp + d₀)) (w ⬝ᵥ ((C₀ * Sigma * C₀ᵀ) *ᵥ w)).toNNReal := by
  let a := violationHalfspaceNormal C₀ w
  have hfun : (fun x : EuclideanSpace ℝ (Fin p) ↦ w ⬝ᵥ (C₀ *ᵥ x.ofLp + d₀)) =
      (fun t : ℝ ↦ w ⬝ᵥ d₀ + t) ∘ (fun x ↦ ⟪a, x⟫) := by
    ext x
    have hm := linear_violation_margin_eq_inner_sub C₀ d₀ w 0 x
    rw [violationHalfspaceOffset_def, zero_sub, sub_neg_eq_add, sub_zero] at hm
    simp only [Function.comp_apply, hm, a]
    ring
  rw [hfun, ← Measure.map_map (by fun_prop) (by fun_prop), map_inner_localInputDist x₀ a hSigma,
    gaussianReal_map_const_add]
  have hmean : ⟪a, x₀⟫ + w ⬝ᵥ d₀ = w ⬝ᵥ (C₀ *ᵥ x₀.ofLp + d₀) := by
    have hm := linear_violation_margin_eq_inner_sub C₀ d₀ w 0 x₀
    rw [violationHalfspaceOffset_def, zero_sub, sub_neg_eq_add, sub_zero] at hm
    dsimp only [a]
    linarith
  rw [hmean, inner_violationHalfspaceNormal_toEuclideanLin]

/-- Under `Sigma.PosDef` and `a ≠ 0`, any affine hyperplane `{x | ⟪a, x⟫ = b₀}` has measure zero
under `localInputDist x₀ Sigma`. -/
theorem localInputDist_hyperplane_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef)
    {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) (b₀ : ℝ) :
    localInputDist x₀ Sigma {x | ⟪a, x⟫ = b₀} = 0 := by
  have hv_pos : 0 < ⟪a, Sigma.toEuclideanLin a⟫ := inner_toEuclideanLin_pos_of_posDef hSigma ha
  have hv_ne : (⟪a, Sigma.toEuclideanLin a⟫).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.mpr hv_pos).ne'
  have hno := nullSingletonClass_gaussianReal (μ := ⟪a, x₀⟫) hv_ne
  have hpre : {x : EuclideanSpace ℝ ι | ⟪a, x⟫ = b₀} = (fun x ↦ ⟪a, x⟫) ⁻¹' {b₀} := rfl
  rw [hpre, ← Measure.map_apply (by fun_prop) (measurableSet_singleton b₀),
    map_inner_localInputDist x₀ a hSigma.posSemidef]
  exact measure_singleton b₀

/-- Under `Sigma.PosDef` and `a ≠ 0`, the open half-space `{x | b₀ < ⟪a, x⟫}` has probability
`stdNormalCDF (-mahalanobisSignedDist Sigma x₀ a b₀)` under `localInputDist x₀ Sigma`. -/
theorem localInputDist_real_halfspace_gt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef)
    {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) (b₀ : ℝ) :
    (localInputDist x₀ Sigma).real {x | b₀ < ⟪a, x⟫} =
      stdNormalCDF (-mahalanobisSignedDist Sigma x₀ a b₀) := by
  have hv_pos : 0 < ⟪a, Sigma.toEuclideanLin a⟫ := inner_toEuclideanLin_pos_of_posDef hSigma ha
  have hv_ne : (⟪a, Sigma.toEuclideanLin a⟫).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.mpr hv_pos).ne'
  have hpre : {x : EuclideanSpace ℝ ι | b₀ < ⟪a, x⟫} = (fun x ↦ ⟪a, x⟫) ⁻¹' Set.Ioi b₀ := rfl
  rw [hpre, ← map_measureReal_apply (by fun_prop) measurableSet_Ioi,
    map_inner_localInputDist x₀ a hSigma.posSemidef,
    TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf ⟪a, x₀⟫ hv_ne b₀,
    Real.coe_toNNReal _ hv_pos.le, ← mahalanobisStdDev_def, ← stdNormalCDF_def,
    mahalanobisSignedDist_def]
  congr 1
  ring

/-- Under `Sigma.PosDef` and `a ≠ 0`, the closed half-space `{x | b₀ ≤ ⟪a, x⟫}` has probability
`stdNormalCDF (-mahalanobisSignedDist Sigma x₀ a b₀)` under `localInputDist x₀ Sigma`. -/
theorem localInputDist_real_halfspace_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef)
    {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) (b₀ : ℝ) :
    (localInputDist x₀ Sigma).real {x | b₀ ≤ ⟪a, x⟫} =
      stdNormalCDF (-mahalanobisSignedDist Sigma x₀ a b₀) := by
  have hsplit : {x : EuclideanSpace ℝ ι | b₀ ≤ ⟪a, x⟫} =
      {x | ⟪a, x⟫ = b₀} ∪ {x | b₀ < ⟪a, x⟫} := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_union, le_iff_eq_or_lt, eq_comm]
  have hdisj : Disjoint {x : EuclideanSpace ℝ ι | ⟪a, x⟫ = b₀} {x | b₀ < ⟪a, x⟫} :=
    disjoint_left.mpr fun x hx1 hx2 ↦ hx2.ne' hx1
  have hmeas : MeasurableSet {x : EuclideanSpace ℝ ι | b₀ < ⟪a, x⟫} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hzero : (localInputDist x₀ Sigma).real {x | ⟪a, x⟫ = b₀} = 0 := by
    rw [measureReal_def, localInputDist_hyperplane_eq_zero x₀ hSigma ha b₀, ENNReal.toReal_zero]
  rw [hsplit, measureReal_union hdisj hmeas, hzero, zero_add,
    localInputDist_real_halfspace_gt x₀ hSigma ha b₀]

/-- `gaussianQ` form of `localInputDist_real_halfspace_gt`. -/
lemma localInputDist_real_halfspace_gt_eq_gaussianQ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef)
    {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) (b₀ : ℝ) :
    (localInputDist x₀ Sigma).real {x | b₀ < ⟪a, x⟫} =
      gaussianQ (mahalanobisSignedDist Sigma x₀ a b₀) := by
  rw [localInputDist_real_halfspace_gt x₀ hSigma ha b₀, stdNormalCDF_neg_eq_gaussianQ]

/-- `gaussianQ` form of `localInputDist_real_halfspace_ge`. -/
lemma localInputDist_real_halfspace_ge_eq_gaussianQ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef)
    {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) (b₀ : ℝ) :
    (localInputDist x₀ Sigma).real {x | b₀ ≤ ⟪a, x⟫} =
      gaussianQ (mahalanobisSignedDist Sigma x₀ a b₀) := by
  rw [localInputDist_real_halfspace_ge x₀ hSigma ha b₀, stdNormalCDF_neg_eq_gaussianQ]

lemma mahalanobisMargin_eq_mahalanobisSignedDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Sigma : Matrix ι ι ℝ) (x₀ n : EuclideanSpace ℝ ι) (h : ℝ) :
    mahalanobisMargin Sigma x₀ n h = mahalanobisSignedDist Sigma x₀ n h := by
  rw [mahalanobisMargin_def, mahalanobisSignedDist_def]

/-- Facet-violation probability `(localInputDist x₀ Sigma).real {x | h < ⟪n, x⟫}` in terms of
`mahalanobisMargin`. -/
theorem localInputDist_real_facet_gt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef)
    {n : EuclideanSpace ℝ ι} (hn : n ≠ 0) (h : ℝ) :
    (localInputDist x₀ Sigma).real {x | h < ⟪n, x⟫} =
      stdNormalCDF (-mahalanobisMargin Sigma x₀ n h) := by
  rw [mahalanobisMargin_eq_mahalanobisSignedDist, localInputDist_real_halfspace_gt x₀ hSigma hn h]

/-- Closed facet-violation probability `(localInputDist x₀ Sigma).real {x | h ≤ ⟪n, x⟫}` in terms
of `mahalanobisMargin`. -/
theorem localInputDist_real_facet_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef)
    {n : EuclideanSpace ℝ ι} (hn : n ≠ 0) (h : ℝ) :
    (localInputDist x₀ Sigma).real {x | h ≤ ⟪n, x⟫} =
      stdNormalCDF (-mahalanobisMargin Sigma x₀ n h) := by
  rw [mahalanobisMargin_eq_mahalanobisSignedDist, localInputDist_real_halfspace_ge x₀ hSigma hn h]

end GaussianHalfspaces

/-! ### 2. Facet Representation of the Active Basis Region and Exit Probability Bound -/

section FacetsAndExitBound

/-- Outward normal vector `n_j = ((M * B)_j)ᵀ` in `EuclideanSpace ℝ (Fin p)` of the `j`-th
non-basic constraint row of `basisRegion`. -/
def facetNormal {d m p : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) (B : Matrix (Fin d) (Fin p) ℝ)
    (B₀ : Finset (Fin d)) (hcard : B₀.card = m) (j : nonbasicIdx B₀) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 ((nonbasicConstraintMatrix A B₀ hcard * B) j)

lemma facetNormal_def {d m p : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) (B : Matrix (Fin d) (Fin p) ℝ)
    (B₀ : Finset (Fin d)) (hcard : B₀.card = m) (j : nonbasicIdx B₀) :
    facetNormal A B B₀ hcard j =
      WithLp.toLp 2 ((nonbasicConstraintMatrix A B₀ hcard * B) j) := by
  rfl

@[simp, grind =]
lemma facetNormal_ofLp {d m p : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) (B : Matrix (Fin d) (Fin p) ℝ)
    (B₀ : Finset (Fin d)) (hcard : B₀.card = m) (j : nonbasicIdx B₀) :
    (facetNormal A B B₀ hcard j).ofLp = (nonbasicConstraintMatrix A B₀ hcard * B) j := by
  rfl

/-- Right-hand side offset `h_j = (-M *ᵥ b)_j` of the `j`-th non-basic constraint row of
`basisRegion`. -/
def facetOffset {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) (b : Fin d → ℝ)
    (B₀ : Finset (Fin d)) (hcard : B₀.card = m) (j : nonbasicIdx B₀) : ℝ :=
  (-(nonbasicConstraintMatrix A B₀ hcard *ᵥ b)) j

lemma facetOffset_def {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) (b : Fin d → ℝ)
    (B₀ : Finset (Fin d)) (hcard : B₀.card = m) (j : nonbasicIdx B₀) :
    facetOffset A b B₀ hcard j = (-(nonbasicConstraintMatrix A B₀ hcard *ᵥ b)) j := by
  rfl

@[simp, grind =]
lemma facetOffset_eq_neg {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) (b : Fin d → ℝ)
    (B₀ : Finset (Fin d)) (hcard : B₀.card = m) (j : nonbasicIdx B₀) :
    facetOffset A b B₀ hcard j = -(nonbasicConstraintMatrix A B₀ hcard *ᵥ b) j := by
  rfl

lemma inner_facetNormal_eq {d m p : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (B : Matrix (Fin d) (Fin p) ℝ) (B₀ : Finset (Fin d)) (hcard : B₀.card = m)
    (j : nonbasicIdx B₀) (x : EuclideanSpace ℝ (Fin p)) :
    ⟪facetNormal A B B₀ hcard j, x⟫ =
      ((nonbasicConstraintMatrix A B₀ hcard * B) *ᵥ x.ofLp) j := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, facetNormal_ofLp,
    Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

lemma inner_facetNormal_sub_facetOffset {d m p : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (B : Matrix (Fin d) (Fin p) ℝ) (b : Fin d → ℝ) (B₀ : Finset (Fin d)) (hcard : B₀.card = m)
    (j : nonbasicIdx B₀) (x : EuclideanSpace ℝ (Fin p)) :
    ⟪facetNormal A B B₀ hcard j, x⟫ - facetOffset A b B₀ hcard j =
      (nonbasicConstraintMatrix A B₀ hcard *ᵥ affinePredictor B b x) j := by
  rw [inner_facetNormal_eq, facetOffset_eq_neg, sub_neg_eq_add, affinePredictor_def,
    Matrix.mulVec_add, Matrix.mulVec_mulVec, Pi.add_apply]

/-- Characterization of `basisRegion` via all non-basic half-space inequalities
`⟪facetNormal A B B₀ hcard j, x⟫ ≤ facetOffset A b B₀ hcard j`. -/
lemma mem_basisRegion_iff_forall_facet {d m p : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    {B : Matrix (Fin d) (Fin p) ℝ} {b : Fin d → ℝ} {B₀ : Finset (Fin d)} {hcard : B₀.card = m}
    {x : EuclideanSpace ℝ (Fin p)} :
    x ∈ basisRegion A B b B₀ hcard ↔
      ∀ j : nonbasicIdx B₀, ⟪facetNormal A B B₀ hcard j, x⟫ ≤ facetOffset A b B₀ hcard j := by
  rw [mem_basisRegion_iff_nonbasic_mulVec_le]
  refine forall_congr' fun j ↦ ?_
  change (nonbasicConstraintMatrix A B₀ hcard *ᵥ affinePredictor B b x) j ≤ 0 ↔ _
  rw [← inner_facetNormal_sub_facetOffset, sub_nonpos]

/-- Finset of non-basic indices whose facet normal `facetNormal A B B₀ hcard j` is non-zero. -/
def nontrivialFacets {d m p : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (B : Matrix (Fin d) (Fin p) ℝ) (B₀ : Finset (Fin d)) (hcard : B₀.card = m) :
    Finset (nonbasicIdx B₀) :=
  Finset.univ.filter fun j ↦ facetNormal A B B₀ hcard j ≠ 0

lemma nontrivialFacets_def {d m p : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (B : Matrix (Fin d) (Fin p) ℝ) (B₀ : Finset (Fin d)) (hcard : B₀.card = m) :
    nontrivialFacets A B B₀ hcard =
      Finset.univ.filter fun j ↦ facetNormal A B B₀ hcard j ≠ 0 := by
  rfl

@[simp, grind =]
lemma mem_nontrivialFacets_iff {d m p : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    {B : Matrix (Fin d) (Fin p) ℝ} {B₀ : Finset (Fin d)} {hcard : B₀.card = m}
    {j : nonbasicIdx B₀} :
    j ∈ nontrivialFacets A B B₀ hcard ↔ facetNormal A B B₀ hcard j ≠ 0 := by
  simp [nontrivialFacets_def]

lemma facetNormal_eq_zero_of_notMem_nontrivialFacets {d m p : ℕ}
    {A : Matrix (Fin d) (Fin m) ℝ} {B : Matrix (Fin d) (Fin p) ℝ}
    {B₀ : Finset (Fin d)} {hcard : B₀.card = m} {j : nonbasicIdx B₀}
    (hj : j ∉ nontrivialFacets A B B₀ hcard) :
    facetNormal A B B₀ hcard j = 0 :=
  not_ne_iff.mp (mt mem_nontrivialFacets_iff.mpr hj)

/-- Cardinality of `nonbasicIdx B₀` equals `d - m` when `B₀.card = m`. -/
lemma card_nonbasicIdx {d m : ℕ} (B₀ : Finset (Fin d)) (hcard : B₀.card = m) :
    Fintype.card (nonbasicIdx B₀) = d - m := by
  have hequiv : nonbasicIdx B₀ ≃ {i : Fin d // i ∈ B₀ᶜ} :=
    Equiv.subtypeEquivRight fun i ↦ Finset.mem_compl.symm
  rw [Fintype.card_congr hequiv, Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hcard]

/-- The number of non-trivial facets `J = (nontrivialFacets A B B₀ hcard).card` is at most
`d - m`. -/
theorem card_nontrivialFacets_le {d m p : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (B : Matrix (Fin d) (Fin p) ℝ) (B₀ : Finset (Fin d)) (hcard : B₀.card = m) :
    (nontrivialFacets A B B₀ hcard).card ≤ d - m :=
  (Finset.card_le_univ _).trans_eq (card_nonbasicIdx B₀ hcard)

/-- Under non-degenerate vertex optimality at `x₀`, every non-basic inequality has strictly
positive slack `0 < h_j - ⟪n_j, x₀⟫`. -/
lemma IsNondegenerateVertexOptimal.facetOffset_sub_inner_pos {d m p : ℕ}
    {A : Matrix (Fin d) (Fin m) ℝ} {B : Matrix (Fin d) (Fin p) ℝ} {b : Fin d → ℝ}
    {c z₀ : Fin m → ℝ} {x₀ : EuclideanSpace ℝ (Fin p)}
    (h : IsNondegenerateVertexOptimal A (affinePredictor B b x₀) c z₀)
    (j : nonbasicIdx (activeConstraints A (affinePredictor B b x₀) z₀)) :
    0 < facetOffset A b (activeConstraints A (affinePredictor B b x₀) z₀)
        h.activeConstraints_card_eq j -
      ⟪facetNormal A B (activeConstraints A (affinePredictor B b x₀) z₀)
        h.activeConstraints_card_eq j, x₀⟫ := by
  have hlt := h.nonbasicConstraintMatrix_mulVec_lt j
  rw [← inner_facetNormal_sub_facetOffset] at hlt
  linarith

/-- Under non-degenerate vertex optimality at `x₀`, any trivial non-basic constraint (`n_j = 0`)
has strictly positive right-hand side `0 < h_j` and therefore holds identically on `ℝᵖ`. -/
lemma IsNondegenerateVertexOptimal.facetOffset_pos_of_notMem_nontrivialFacets {d m p : ℕ}
    {A : Matrix (Fin d) (Fin m) ℝ} {B : Matrix (Fin d) (Fin p) ℝ} {b : Fin d → ℝ}
    {c z₀ : Fin m → ℝ} {x₀ : EuclideanSpace ℝ (Fin p)}
    (h : IsNondegenerateVertexOptimal A (affinePredictor B b x₀) c z₀)
    {j : nonbasicIdx (activeConstraints A (affinePredictor B b x₀) z₀)}
    (hj : j ∉ nontrivialFacets A B (activeConstraints A (affinePredictor B b x₀) z₀)
      h.activeConstraints_card_eq) :
    0 < facetOffset A b (activeConstraints A (affinePredictor B b x₀) z₀)
      h.activeConstraints_card_eq j := by
  have hpos := h.facetOffset_sub_inner_pos j
  rw [facetNormal_eq_zero_of_notMem_nontrivialFacets hj, inner_zero_left, sub_zero] at hpos
  exact hpos

/-- Under non-degenerate vertex optimality at `x₀`, `basisRegion` is cut out purely by its
`nontrivialFacets`. -/
theorem IsNondegenerateVertexOptimal.basisRegion_eq_nontrivialFacets {d m p : ℕ}
    {A : Matrix (Fin d) (Fin m) ℝ} {B : Matrix (Fin d) (Fin p) ℝ} {b : Fin d → ℝ}
    {c z₀ : Fin m → ℝ} {x₀ : EuclideanSpace ℝ (Fin p)}
    (h : IsNondegenerateVertexOptimal A (affinePredictor B b x₀) c z₀) :
    basisRegion A B b (activeConstraints A (affinePredictor B b x₀) z₀)
        h.activeConstraints_card_eq =
      {x | ∀ j ∈ nontrivialFacets A B (activeConstraints A (affinePredictor B b x₀) z₀)
        h.activeConstraints_card_eq,
        ⟪facetNormal A B (activeConstraints A (affinePredictor B b x₀) z₀)
          h.activeConstraints_card_eq j, x⟫ ≤
          facetOffset A b (activeConstraints A (affinePredictor B b x₀) z₀)
            h.activeConstraints_card_eq j} := by
  ext x
  rw [mem_basisRegion_iff_forall_facet, Set.mem_ofPred_eq]
  refine ⟨fun hx j _ ↦ hx j, fun hx j ↦ ?_⟩
  by_cases hj : j ∈ nontrivialFacets A B _ h.activeConstraints_card_eq
  · exact hx j hj
  · rw [facetNormal_eq_zero_of_notMem_nontrivialFacets hj, inner_zero_left]
    exact (h.facetOffset_pos_of_notMem_nontrivialFacets hj).le

/-- Complement of `basisRegion` as a union over `nontrivialFacets` of strict half-space violations
`{x | h_j < ⟪n_j, x⟫}`. -/
lemma IsNondegenerateVertexOptimal.compl_basisRegion_eq_biUnion {d m p : ℕ}
    {A : Matrix (Fin d) (Fin m) ℝ} {B : Matrix (Fin d) (Fin p) ℝ} {b : Fin d → ℝ}
    {c z₀ : Fin m → ℝ} {x₀ : EuclideanSpace ℝ (Fin p)}
    (h : IsNondegenerateVertexOptimal A (affinePredictor B b x₀) c z₀) :
    (basisRegion A B b (activeConstraints A (affinePredictor B b x₀) z₀)
        h.activeConstraints_card_eq)ᶜ =
      ⋃ j ∈ nontrivialFacets A B (activeConstraints A (affinePredictor B b x₀) z₀)
        h.activeConstraints_card_eq,
        {x | facetOffset A b (activeConstraints A (affinePredictor B b x₀) z₀)
          h.activeConstraints_card_eq j <
          ⟪facetNormal A B (activeConstraints A (affinePredictor B b x₀) z₀)
            h.activeConstraints_card_eq j, x⟫} := by
  rw [h.basisRegion_eq_nontrivialFacets]
  ext x
  simp only [mem_compl_iff, Set.mem_ofPred_eq, mem_iUnion, exists_prop]
  push Not
  rfl

/-- Under non-degenerate vertex optimality at `x₀` and `Sigma.PosDef`, every non-trivial facet has
strictly positive Mahalanobis margin `0 < ρ_j(x₀)`. -/
theorem IsNondegenerateVertexOptimal.mahalanobisMargin_facet_pos {d m p : ℕ}
    {A : Matrix (Fin d) (Fin m) ℝ} {B : Matrix (Fin d) (Fin p) ℝ} {b : Fin d → ℝ}
    {c z₀ : Fin m → ℝ} {x₀ : EuclideanSpace ℝ (Fin p)}
    (h : IsNondegenerateVertexOptimal A (affinePredictor B b x₀) c z₀)
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hSigma : Sigma.PosDef)
    {j : nonbasicIdx (activeConstraints A (affinePredictor B b x₀) z₀)}
    (hj : j ∈ nontrivialFacets A B (activeConstraints A (affinePredictor B b x₀) z₀)
      h.activeConstraints_card_eq) :
    0 < mahalanobisMargin Sigma x₀
      (facetNormal A B (activeConstraints A (affinePredictor B b x₀) z₀)
        h.activeConstraints_card_eq j)
      (facetOffset A b (activeConstraints A (affinePredictor B b x₀) z₀)
        h.activeConstraints_card_eq j) :=
  div_pos (h.facetOffset_sub_inner_pos j)
    (mahalanobisStdDev_pos hSigma (mem_nontrivialFacets_iff.mp hj))

/-- General union bound for leaving a polyhedron defined by a finite family of non-zero facets:
the exit probability is at most `∑ j ∈ facets, Φ(-ρ_j(x₀))`. -/
theorem localInputDist_exit_union_le_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef)
    (facets : Finset κ) (n : κ → EuclideanSpace ℝ ι) (h : κ → ℝ)
    (hn : ∀ j ∈ facets, n j ≠ 0) :
    (localInputDist x₀ Sigma).real (⋃ j ∈ facets, {x | h j < ⟪n j, x⟫}) ≤
      ∑ j ∈ facets, stdNormalCDF (-mahalanobisMargin Sigma x₀ (n j) (h j)) := by
  refine (measureReal_biUnion_finset_le facets _).trans_eq ?_
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  exact localInputDist_real_facet_gt x₀ hSigma (hn j hj) (h j)

/-- General Chernoff tail bound on a finite sum of non-negative facet Gaussian tails in terms of
their minimum margin `facets.inf' hne ρ`. -/
theorem sum_stdNormalCDF_neg_le_half_mul_exp {κ : Type*} (facets : Finset κ)
    (hne : facets.Nonempty) (ρ : κ → ℝ) (hρ : ∀ j ∈ facets, 0 ≤ ρ j) :
    ∑ j ∈ facets, stdNormalCDF (-ρ j) ≤
      (facets.card : ℝ) * ((1 / 2) * Real.exp (-(facets.inf' hne ρ ^ 2) / 2)) := by
  let ρ_min := facets.inf' hne ρ
  have hρ_min_nonneg : 0 ≤ ρ_min := Finset.le_inf' hne ρ hρ
  calc
    ∑ j ∈ facets, stdNormalCDF (-ρ j)
        ≤ ∑ _j ∈ facets, (1 / 2) * Real.exp (-ρ_min ^ 2 / 2) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [stdNormalCDF_neg_eq_gaussianQ]
          exact (antitone_gaussianQ (Finset.inf'_le ρ hj)).trans
            (gaussianQ_le_half_mul_exp_neg_sq_div_two hρ_min_nonneg)
    _ = (facets.card : ℝ) * ((1 / 2) * Real.exp (-ρ_min ^ 2 / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]

/-- Minimum Mahalanobis facet margin `ρ_min(x₀) = min_{j ∈ nontrivialFacets} ρ_j(x₀)` across the
non-trivial facets of `basisRegion`. -/
def minFacetMargin {d m p : ℕ} (Sigma : Matrix (Fin p) (Fin p) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin p)) (A : Matrix (Fin d) (Fin m) ℝ)
    (B : Matrix (Fin d) (Fin p) ℝ) (b : Fin d → ℝ) (B₀ : Finset (Fin d))
    (hcard : B₀.card = m) (hne : (nontrivialFacets A B B₀ hcard).Nonempty) : ℝ :=
  (nontrivialFacets A B B₀ hcard).inf' hne fun j ↦
    mahalanobisMargin Sigma x₀ (facetNormal A B B₀ hcard j) (facetOffset A b B₀ hcard j)

lemma minFacetMargin_def {d m p : ℕ} (Sigma : Matrix (Fin p) (Fin p) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin p)) (A : Matrix (Fin d) (Fin m) ℝ)
    (B : Matrix (Fin d) (Fin p) ℝ) (b : Fin d → ℝ) (B₀ : Finset (Fin d))
    (hcard : B₀.card = m) (hne : (nontrivialFacets A B B₀ hcard).Nonempty) :
    minFacetMargin Sigma x₀ A B b B₀ hcard hne =
      (nontrivialFacets A B B₀ hcard).inf' hne fun j ↦
        mahalanobisMargin Sigma x₀ (facetNormal A B B₀ hcard j) (facetOffset A b B₀ hcard j) := by
  rfl

lemma minFacetMargin_le {d m p : ℕ} (Sigma : Matrix (Fin p) (Fin p) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin p)) (A : Matrix (Fin d) (Fin m) ℝ)
    (B : Matrix (Fin d) (Fin p) ℝ) (b : Fin d → ℝ) (B₀ : Finset (Fin d))
    (hcard : B₀.card = m) (hne : (nontrivialFacets A B B₀ hcard).Nonempty)
    {j : nonbasicIdx B₀} (hj : j ∈ nontrivialFacets A B B₀ hcard) :
    minFacetMargin Sigma x₀ A B b B₀ hcard hne ≤
      mahalanobisMargin Sigma x₀ (facetNormal A B B₀ hcard j) (facetOffset A b B₀ hcard j) :=
  Finset.inf'_le _ hj

/-- Under non-degenerate vertex optimality at `x₀` and `Sigma.PosDef`, `0 < minFacetMargin`. -/
lemma IsNondegenerateVertexOptimal.minFacetMargin_pos {d m p : ℕ}
    {A : Matrix (Fin d) (Fin m) ℝ} {B : Matrix (Fin d) (Fin p) ℝ} {b : Fin d → ℝ}
    {c z₀ : Fin m → ℝ} {x₀ : EuclideanSpace ℝ (Fin p)}
    (h : IsNondegenerateVertexOptimal A (affinePredictor B b x₀) c z₀)
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hSigma : Sigma.PosDef)
    (hne : (nontrivialFacets A B (activeConstraints A (affinePredictor B b x₀) z₀)
      h.activeConstraints_card_eq).Nonempty) :
    0 < minFacetMargin Sigma x₀ A B b (activeConstraints A (affinePredictor B b x₀) z₀)
      h.activeConstraints_card_eq hne := by
  rw [minFacetMargin_def]
  exact (Finset.lt_inf'_iff hne).mpr fun _ hj ↦ h.mahalanobisMargin_facet_pos hSigma hj

/-- When `nontrivialFacets = ∅`, `basisRegion = Set.univ` and the exit probability is `0`. -/
theorem localInputDist_compl_basisRegion_eq_zero_of_nontrivialFacets_eq_empty {d m p : ℕ}
    {A : Matrix (Fin d) (Fin m) ℝ} {B : Matrix (Fin d) (Fin p) ℝ} {b : Fin d → ℝ}
    {c z₀ : Fin m → ℝ} {x₀ : EuclideanSpace ℝ (Fin p)}
    (h : IsNondegenerateVertexOptimal A (affinePredictor B b x₀) c z₀)
    (Sigma : Matrix (Fin p) (Fin p) ℝ)
    (hempty : nontrivialFacets A B (activeConstraints A (affinePredictor B b x₀) z₀)
      h.activeConstraints_card_eq = ∅) :
    (localInputDist x₀ Sigma).real (basisRegion A B b
      (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq)ᶜ = 0 := by
  rw [h.compl_basisRegion_eq_biUnion, hempty]
  simp

/-- Union bound on the probability of leaving `basisRegion`:
`P_local(X ∉ X₀) ≤ ∑_{j ∈ nontrivialFacets} Φ(-ρ_j(x₀))`. -/
theorem localInputDist_compl_basisRegion_le_sum {d m p : ℕ}
    {A : Matrix (Fin d) (Fin m) ℝ} {B : Matrix (Fin d) (Fin p) ℝ} {b : Fin d → ℝ}
    {c z₀ : Fin m → ℝ} {x₀ : EuclideanSpace ℝ (Fin p)}
    (h : IsNondegenerateVertexOptimal A (affinePredictor B b x₀) c z₀)
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hSigma : Sigma.PosDef) :
    (localInputDist x₀ Sigma).real (basisRegion A B b
        (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq)ᶜ ≤
      ∑ j ∈ nontrivialFacets A B (activeConstraints A (affinePredictor B b x₀) z₀)
        h.activeConstraints_card_eq,
        stdNormalCDF (-mahalanobisMargin Sigma x₀
          (facetNormal A B (activeConstraints A (affinePredictor B b x₀) z₀)
            h.activeConstraints_card_eq j)
          (facetOffset A b (activeConstraints A (affinePredictor B b x₀) z₀)
            h.activeConstraints_card_eq j)) := by
  rw [h.compl_basisRegion_eq_biUnion]
  exact localInputDist_exit_union_le_sum x₀ hSigma _ _ _ fun _ hj ↦ mem_nontrivialFacets_iff.mp hj

/-- Sharp Chernoff exit probability bound with factor `1 / 2` when `nontrivialFacets` is nonempty:
`P_local(X ∉ X₀) ≤ J * ((1 / 2) * exp(-ρ_min(x₀)² / 2))`. -/
theorem localInputDist_compl_basisRegion_le_half_mul_exp {d m p : ℕ}
    {A : Matrix (Fin d) (Fin m) ℝ} {B : Matrix (Fin d) (Fin p) ℝ} {b : Fin d → ℝ}
    {c z₀ : Fin m → ℝ} {x₀ : EuclideanSpace ℝ (Fin p)}
    (h : IsNondegenerateVertexOptimal A (affinePredictor B b x₀) c z₀)
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hSigma : Sigma.PosDef)
    (hne : (nontrivialFacets A B (activeConstraints A (affinePredictor B b x₀) z₀)
      h.activeConstraints_card_eq).Nonempty) :
    (localInputDist x₀ Sigma).real (basisRegion A B b
        (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq)ᶜ ≤
      ((nontrivialFacets A B (activeConstraints A (affinePredictor B b x₀) z₀)
        h.activeConstraints_card_eq).card : ℝ) *
        ((1 / 2) * Real.exp (-(minFacetMargin Sigma x₀ A B b
          (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq hne ^ 2) /
          2)) :=
  (localInputDist_compl_basisRegion_le_sum h hSigma).trans <|
    sum_stdNormalCDF_neg_le_half_mul_exp _ hne _ fun _ hj ↦
      (h.mahalanobisMargin_facet_pos hSigma hj).le

/-- Exit probability bound `P_local(X ∉ X₀) ≤ J * exp(-ρ_min(x₀)² / 2)` when `nontrivialFacets`
is nonempty. -/
theorem localInputDist_compl_basisRegion_le_mul_exp {d m p : ℕ}
    {A : Matrix (Fin d) (Fin m) ℝ} {B : Matrix (Fin d) (Fin p) ℝ} {b : Fin d → ℝ}
    {c z₀ : Fin m → ℝ} {x₀ : EuclideanSpace ℝ (Fin p)}
    (h : IsNondegenerateVertexOptimal A (affinePredictor B b x₀) c z₀)
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hSigma : Sigma.PosDef)
    (hne : (nontrivialFacets A B (activeConstraints A (affinePredictor B b x₀) z₀)
      h.activeConstraints_card_eq).Nonempty) :
    (localInputDist x₀ Sigma).real (basisRegion A B b
        (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq)ᶜ ≤
      ((nontrivialFacets A B (activeConstraints A (affinePredictor B b x₀) z₀)
        h.activeConstraints_card_eq).card : ℝ) *
        Real.exp (-(minFacetMargin Sigma x₀ A B b
          (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq hne ^ 2) /
          2) := by
  refine (localInputDist_compl_basisRegion_le_half_mul_exp h hSigma hne).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hexp : 0 < Real.exp (-(minFacetMargin Sigma x₀ A B b
      (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq hne ^ 2) / 2) :=
    Real.exp_pos _
  linarith

end FacetsAndExitBound

/-! ### 3. Small Perturbation Condition and Isotropic Specialization -/

section SmallPerturbation

/-- Small-perturbation condition requiring every non-trivial facet of `basisRegion` to lie at
Mahalanobis margin at least `√(2 log (J / ε₀))` from `x₀`. -/
def SmallPerturbationCondition {d m p : ℕ} (Sigma : Matrix (Fin p) (Fin p) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin p)) (A : Matrix (Fin d) (Fin m) ℝ)
    (B : Matrix (Fin d) (Fin p) ℝ) (b : Fin d → ℝ) (B₀ : Finset (Fin d))
    (hcard : B₀.card = m) (ε₀ : ℝ) : Prop :=
  ∀ j ∈ nontrivialFacets A B B₀ hcard,
    Real.sqrt (2 * Real.log (((nontrivialFacets A B B₀ hcard).card : ℝ) / ε₀)) ≤
      mahalanobisMargin Sigma x₀ (facetNormal A B B₀ hcard j) (facetOffset A b B₀ hcard j)

lemma smallPerturbationCondition_def {d m p : ℕ} (Sigma : Matrix (Fin p) (Fin p) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin p)) (A : Matrix (Fin d) (Fin m) ℝ)
    (B : Matrix (Fin d) (Fin p) ℝ) (b : Fin d → ℝ) (B₀ : Finset (Fin d))
    (hcard : B₀.card = m) (ε₀ : ℝ) :
    SmallPerturbationCondition Sigma x₀ A B b B₀ hcard ε₀ =
      ∀ j ∈ nontrivialFacets A B B₀ hcard,
        Real.sqrt (2 * Real.log (((nontrivialFacets A B B₀ hcard).card : ℝ) / ε₀)) ≤
          mahalanobisMargin Sigma x₀ (facetNormal A B B₀ hcard j) (facetOffset A b B₀ hcard j) := by
  rfl

@[simp, grind =]
lemma smallPerturbationCondition_iff {d m p : ℕ} {Sigma : Matrix (Fin p) (Fin p) ℝ}
    {x₀ : EuclideanSpace ℝ (Fin p)} {A : Matrix (Fin d) (Fin m) ℝ}
    {B : Matrix (Fin d) (Fin p) ℝ} {b : Fin d → ℝ} {B₀ : Finset (Fin d)}
    {hcard : B₀.card = m} {ε₀ : ℝ} :
    SmallPerturbationCondition Sigma x₀ A B b B₀ hcard ε₀ ↔
      ∀ j ∈ nontrivialFacets A B B₀ hcard,
        Real.sqrt (2 * Real.log (((nontrivialFacets A B B₀ hcard).card : ℝ) / ε₀)) ≤
          mahalanobisMargin Sigma x₀ (facetNormal A B B₀ hcard j) (facetOffset A b B₀ hcard j) := by
  rfl

/-- When `nontrivialFacets` is nonempty, `SmallPerturbationCondition` is equivalent to
`√(2 log (J / ε₀)) ≤ minFacetMargin`. -/
theorem smallPerturbationCondition_iff_le_minFacetMargin {d m p : ℕ}
    {Sigma : Matrix (Fin p) (Fin p) ℝ} {x₀ : EuclideanSpace ℝ (Fin p)}
    {A : Matrix (Fin d) (Fin m) ℝ} {B : Matrix (Fin d) (Fin p) ℝ} {b : Fin d → ℝ}
    {B₀ : Finset (Fin d)} {hcard : B₀.card = m} {ε₀ : ℝ}
    (hne : (nontrivialFacets A B B₀ hcard).Nonempty) :
    SmallPerturbationCondition Sigma x₀ A B b B₀ hcard ε₀ ↔
      Real.sqrt (2 * Real.log (((nontrivialFacets A B B₀ hcard).card : ℝ) / ε₀)) ≤
        minFacetMargin Sigma x₀ A B b B₀ hcard hne := by
  rw [smallPerturbationCondition_iff, minFacetMargin_def]
  exact (Finset.le_inf'_iff hne _).symm

/-- Under non-degenerate vertex optimality at `x₀`, `Sigma.PosDef`, `ε₀ ∈ (0, 1)`, and
`SmallPerturbationCondition`, the probability of leaving `basisRegion` is at most `ε₀ / 2`. -/
theorem localInputDist_compl_basisRegion_le_half_of_smallPerturbation {d m p : ℕ}
    {A : Matrix (Fin d) (Fin m) ℝ} {B : Matrix (Fin d) (Fin p) ℝ} {b : Fin d → ℝ}
    {c z₀ : Fin m → ℝ} {x₀ : EuclideanSpace ℝ (Fin p)}
    (h : IsNondegenerateVertexOptimal A (affinePredictor B b x₀) c z₀)
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hSigma : Sigma.PosDef)
    {ε₀ : ℝ} (hε₀ : ε₀ ∈ Set.Ioo 0 1)
    (hsmall : SmallPerturbationCondition Sigma x₀ A B b
      (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq ε₀) :
    (localInputDist x₀ Sigma).real (basisRegion A B b
      (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq)ᶜ ≤
        ε₀ / 2 := by
  let B₀ := activeConstraints A (affinePredictor B b x₀) z₀
  let hcard := h.activeConstraints_card_eq
  by_cases hne : (nontrivialFacets A B B₀ hcard).Nonempty
  · set J : ℝ := ((nontrivialFacets A B B₀ hcard).card : ℝ)
    have hJ_one : (1 : ℝ) ≤ J := Nat.one_le_cast.mpr (Finset.one_le_card.mpr hne)
    have hJ_pos : 0 < J := zero_lt_one.trans_le hJ_one
    have hratio_gt_one : 1 < J / ε₀ :=
      (one_lt_div hε₀.1).mpr (hε₀.2.trans_le hJ_one)
    have hlog_pos : 0 < Real.log (J / ε₀) := Real.log_pos hratio_gt_one
    have hrad_le := (smallPerturbationCondition_iff_le_minFacetMargin hne).mp hsmall
    set ρ_min := minFacetMargin Sigma x₀ A B b B₀ hcard hne
    have hsq_le : 2 * Real.log (J / ε₀) ≤ ρ_min ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrad_le 2
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have hexp_le : Real.exp (-(ρ_min ^ 2) / 2) ≤ ε₀ / J := by
      calc
        Real.exp (-(ρ_min ^ 2) / 2)
            ≤ Real.exp (-Real.log (J / ε₀)) :=
              Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (Real.log (J / ε₀)))⁻¹ := Real.exp_neg _
        _ = ε₀ / J := by rw [Real.exp_log (zero_lt_one.trans hratio_gt_one), inv_div]
    calc
      (localInputDist x₀ Sigma).real (basisRegion A B b B₀ hcard)ᶜ
          ≤ J * ((1 / 2) * Real.exp (-(ρ_min ^ 2) / 2)) :=
            localInputDist_compl_basisRegion_le_half_mul_exp h hSigma hne
      _ ≤ J * ((1 / 2) * (ε₀ / J)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hexp_le (by norm_num)) hJ_pos.le
      _ = ε₀ / 2 := by field_simp [hJ_pos.ne']
  · have hempty : nontrivialFacets A B B₀ hcard = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [localInputDist_compl_basisRegion_eq_zero_of_nontrivialFacets_eq_empty h Sigma hempty]
    linarith [hε₀.1]

/-- Under non-degenerate vertex optimality at `x₀`, `Sigma.PosDef`, `ε₀ ∈ (0, 1)`, and
`SmallPerturbationCondition`, the probability of leaving `basisRegion` is at most `ε₀`. -/
theorem localInputDist_compl_basisRegion_le_of_smallPerturbation {d m p : ℕ}
    {A : Matrix (Fin d) (Fin m) ℝ} {B : Matrix (Fin d) (Fin p) ℝ} {b : Fin d → ℝ}
    {c z₀ : Fin m → ℝ} {x₀ : EuclideanSpace ℝ (Fin p)}
    (h : IsNondegenerateVertexOptimal A (affinePredictor B b x₀) c z₀)
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hSigma : Sigma.PosDef)
    {ε₀ : ℝ} (hε₀ : ε₀ ∈ Set.Ioo 0 1)
    (hsmall : SmallPerturbationCondition Sigma x₀ A B b
      (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq ε₀) :
    (localInputDist x₀ Sigma).real (basisRegion A B b
      (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq)ᶜ ≤ ε₀ :=
  (localInputDist_compl_basisRegion_le_half_of_smallPerturbation h hSigma hε₀ hsmall).trans
    (by linarith [hε₀.1])

private lemma mahalanobisStdDev_smul_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Sigma : Matrix ι ι ℝ} {σ : ℝ} (hσ : 0 ≤ σ) (a : EuclideanSpace ℝ ι) :
    mahalanobisStdDev (σ ^ 2 • Sigma) a = σ * mahalanobisStdDev Sigma a := by
  rw [mahalanobisStdDev_def, mahalanobisStdDev_def]
  have hlin : (σ ^ 2 • Sigma).toEuclideanLin a = σ ^ 2 • Sigma.toEuclideanLin a := by simp
  rw [hlin, real_inner_smul_right, Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ]

/-- Non-vacuity and achievability of `SmallPerturbationCondition`: for every non-degenerate
vertex-optimal LP instance at `x₀`, every `Sigma.PosDef`, and every tolerance `ε₀ ∈ (0, 1)`, there
exists `σ₀ > 0` such that `(σ ^ 2 • Sigma).PosDef` and `SmallPerturbationCondition` hold for all
`0 < σ ≤ σ₀`. -/
theorem IsNondegenerateVertexOptimal.exists_scale_smallPerturbationCondition {d m p : ℕ}
    {A : Matrix (Fin d) (Fin m) ℝ} {B : Matrix (Fin d) (Fin p) ℝ} {b : Fin d → ℝ}
    {c z₀ : Fin m → ℝ} {x₀ : EuclideanSpace ℝ (Fin p)}
    (h : IsNondegenerateVertexOptimal A (affinePredictor B b x₀) c z₀)
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hSigma : Sigma.PosDef)
    {ε₀ : ℝ} (hε₀ : ε₀ ∈ Set.Ioo 0 1) :
    ∃ σ₀ > 0, ∀ {σ : ℝ}, 0 < σ → σ ≤ σ₀ →
      (σ ^ 2 • Sigma).PosDef ∧
        SmallPerturbationCondition (σ ^ 2 • Sigma) x₀ A B b
          (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq ε₀ := by
  let B₀ := activeConstraints A (affinePredictor B b x₀) z₀
  let hcard := h.activeConstraints_card_eq
  by_cases hne : (nontrivialFacets A B B₀ hcard).Nonempty
  · set J : ℝ := ((nontrivialFacets A B B₀ hcard).card : ℝ)
    have hJ_one : (1 : ℝ) ≤ J := Nat.one_le_cast.mpr (Finset.one_le_card.mpr hne)
    have hrad_pos : 0 < Real.sqrt (2 * Real.log (J / ε₀)) :=
      Real.sqrt_pos.mpr (mul_pos two_pos (Real.log_pos ((one_lt_div hε₀.1).mpr
        (hε₀.2.trans_le hJ_one))))
    have hρ_pos : 0 < minFacetMargin Sigma x₀ A B b B₀ hcard hne :=
      h.minFacetMargin_pos hSigma hne
    refine ⟨minFacetMargin Sigma x₀ A B b B₀ hcard hne / Real.sqrt (2 * Real.log (J / ε₀)),
      div_pos hρ_pos hrad_pos, fun {σ} hσ hle ↦
        ⟨hSigma.smul (sq_pos_of_pos hσ), fun j hj ↦ ?_⟩⟩
    have hj_ge := minFacetMargin_le Sigma x₀ A B b B₀ hcard hne hj
    rw [mahalanobisMargin_def, mahalanobisStdDev_smul_sq hσ.le, mul_comm σ, ← div_div,
      ← mahalanobisMargin_def, le_div_iff₀ hσ]
    have hmul := (le_div_iff₀ hrad_pos).mp hle
    linarith
  · exact ⟨1, zero_lt_one, fun {σ} hσ _ ↦ ⟨hSigma.smul (sq_pos_of_pos hσ), fun j hj ↦
      False.elim (hne ⟨j, hj⟩)⟩⟩

/-- Euclidean distance `(h - ⟪n, x₀⟫) / ‖n‖` from `x₀` to the facet hyperplane `⟪n, x⟫ = h`. -/
def euclideanFacetDist {ι : Type*} [Fintype ι] (x₀ n : EuclideanSpace ℝ ι) (h : ℝ) : ℝ :=
  (h - ⟪n, x₀⟫) / ‖n‖

lemma euclideanFacetDist_def {ι : Type*} [Fintype ι] (x₀ n : EuclideanSpace ℝ ι) (h : ℝ) :
    euclideanFacetDist x₀ n h = (h - ⟪n, x₀⟫) / ‖n‖ := by
  rfl

/-- Under isotropic covariance `σ ^ 2 • 1` (`0 < σ`), the Mahalanobis facet margin equals
`euclideanFacetDist x₀ n h / σ`. -/
lemma mahalanobisMargin_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : ℝ} (hσ : 0 < σ)
    (x₀ n : EuclideanSpace ℝ ι) (h : ℝ) :
    mahalanobisMargin (σ ^ 2 • (1 : Matrix ι ι ℝ)) x₀ n h =
      euclideanFacetDist x₀ n h / σ := by
  rw [mahalanobisMargin_def, mahalanobisStdDev_smul_one hσ.le, euclideanFacetDist_def,
    div_div, mul_comm σ ‖n‖]

/-- Minimum Euclidean distance `δ(x₀) = min_{j ∈ nontrivialFacets} (h_j - ⟪n_j, x₀⟫) / ‖n_j‖`
from `x₀` to the nearest non-trivial facet of `basisRegion`. -/
def minEuclideanFacetDist {d m p : ℕ} (x₀ : EuclideanSpace ℝ (Fin p))
    (A : Matrix (Fin d) (Fin m) ℝ) (B : Matrix (Fin d) (Fin p) ℝ) (b : Fin d → ℝ)
    (B₀ : Finset (Fin d)) (hcard : B₀.card = m)
    (hne : (nontrivialFacets A B B₀ hcard).Nonempty) : ℝ :=
  (nontrivialFacets A B B₀ hcard).inf' hne fun j ↦
    euclideanFacetDist x₀ (facetNormal A B B₀ hcard j) (facetOffset A b B₀ hcard j)

lemma minEuclideanFacetDist_def {d m p : ℕ} (x₀ : EuclideanSpace ℝ (Fin p))
    (A : Matrix (Fin d) (Fin m) ℝ) (B : Matrix (Fin d) (Fin p) ℝ) (b : Fin d → ℝ)
    (B₀ : Finset (Fin d)) (hcard : B₀.card = m)
    (hne : (nontrivialFacets A B B₀ hcard).Nonempty) :
    minEuclideanFacetDist x₀ A B b B₀ hcard hne =
      (nontrivialFacets A B B₀ hcard).inf' hne fun j ↦
        euclideanFacetDist x₀ (facetNormal A B B₀ hcard j) (facetOffset A b B₀ hcard j) := by
  rfl

/-- Under non-degenerate vertex optimality at `x₀`, `0 < minEuclideanFacetDist`. -/
lemma IsNondegenerateVertexOptimal.minEuclideanFacetDist_pos {d m p : ℕ}
    {A : Matrix (Fin d) (Fin m) ℝ} {B : Matrix (Fin d) (Fin p) ℝ} {b : Fin d → ℝ}
    {c z₀ : Fin m → ℝ} {x₀ : EuclideanSpace ℝ (Fin p)}
    (h : IsNondegenerateVertexOptimal A (affinePredictor B b x₀) c z₀)
    (hne : (nontrivialFacets A B (activeConstraints A (affinePredictor B b x₀) z₀)
      h.activeConstraints_card_eq).Nonempty) :
    0 < minEuclideanFacetDist x₀ A B b (activeConstraints A (affinePredictor B b x₀) z₀)
      h.activeConstraints_card_eq hne := by
  rw [minEuclideanFacetDist_def]
  exact (Finset.lt_inf'_iff hne).mpr fun j hj ↦
    div_pos (h.facetOffset_sub_inner_pos j) (norm_pos_iff.mpr (mem_nontrivialFacets_iff.mp hj))

/-- Under isotropic covariance `σ ^ 2 • 1` (`0 < σ`), `minFacetMargin` equals
`minEuclideanFacetDist / σ`. -/
lemma minFacetMargin_smul_one {d m p : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (x₀ : EuclideanSpace ℝ (Fin p)) (A : Matrix (Fin d) (Fin m) ℝ)
    (B : Matrix (Fin d) (Fin p) ℝ) (b : Fin d → ℝ) (B₀ : Finset (Fin d))
    (hcard : B₀.card = m) (hne : (nontrivialFacets A B B₀ hcard).Nonempty) :
    minFacetMargin (σ ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ)) x₀ A B b B₀ hcard hne =
      minEuclideanFacetDist x₀ A B b B₀ hcard hne / σ := by
  rw [minFacetMargin_def, minEuclideanFacetDist_def]
  refine le_antisymm ?_ ?_
  · obtain ⟨j, hj_mem, hj_eq⟩ := Finset.exists_mem_eq_inf' hne fun j ↦
      euclideanFacetDist x₀ (facetNormal A B B₀ hcard j) (facetOffset A b B₀ hcard j)
    rw [hj_eq, ← mahalanobisMargin_smul_one hσ]
    exact Finset.inf'_le _ hj_mem
  · refine Finset.le_inf' hne _ fun j hj ↦ ?_
    rw [mahalanobisMargin_smul_one hσ]
    exact div_le_div_of_nonneg_right (Finset.inf'_le _ hj) hσ.le

/-- Isotropic characterization of `SmallPerturbationCondition`: for `0 < σ`, `ε₀ ∈ (0, 1)`, and
nonempty `nontrivialFacets`, `SmallPerturbationCondition (σ ^ 2 • 1)` holds iff
`σ ≤ minEuclideanFacetDist / √(2 log (J / ε₀))`. -/
theorem smallPerturbationCondition_smul_one_iff {d m p : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {x₀ : EuclideanSpace ℝ (Fin p)} {A : Matrix (Fin d) (Fin m) ℝ}
    {B : Matrix (Fin d) (Fin p) ℝ} {b : Fin d → ℝ} {B₀ : Finset (Fin d)}
    {hcard : B₀.card = m} {ε₀ : ℝ} (hε₀ : ε₀ ∈ Set.Ioo 0 1)
    (hne : (nontrivialFacets A B B₀ hcard).Nonempty) :
    SmallPerturbationCondition (σ ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ)) x₀ A B b B₀ hcard ε₀ ↔
      σ ≤ minEuclideanFacetDist x₀ A B b B₀ hcard hne /
        Real.sqrt (2 * Real.log (((nontrivialFacets A B B₀ hcard).card : ℝ) / ε₀)) := by
  set J : ℝ := ((nontrivialFacets A B B₀ hcard).card : ℝ)
  have hJ_one : (1 : ℝ) ≤ J := Nat.one_le_cast.mpr (Finset.one_le_card.mpr hne)
  have hs_pos : 0 < Real.sqrt (2 * Real.log (J / ε₀)) :=
    Real.sqrt_pos.mpr (mul_pos two_pos (Real.log_pos ((one_lt_div hε₀.1).mpr
      (hε₀.2.trans_le hJ_one))))
  rw [smallPerturbationCondition_iff_le_minFacetMargin hne, minFacetMargin_smul_one hσ,
    le_div_iff₀ hσ, mul_comm, ← le_div_iff₀ hs_pos]

/-- Under the isotropic small-perturbation bound `σ ≤ δ(x₀) / √(2 log (J / ε₀))`, the exit
probability from `basisRegion` under `N(x₀, σ² I)` is at most `ε₀`. -/
theorem localInputDist_compl_basisRegion_smul_one_le {d m p : ℕ}
    {A : Matrix (Fin d) (Fin m) ℝ} {B : Matrix (Fin d) (Fin p) ℝ} {b : Fin d → ℝ}
    {c z₀ : Fin m → ℝ} {x₀ : EuclideanSpace ℝ (Fin p)}
    (h : IsNondegenerateVertexOptimal A (affinePredictor B b x₀) c z₀)
    {σ : ℝ} (hσ : 0 < σ) {ε₀ : ℝ} (hε₀ : ε₀ ∈ Set.Ioo 0 1)
    (hne : (nontrivialFacets A B (activeConstraints A (affinePredictor B b x₀) z₀)
      h.activeConstraints_card_eq).Nonempty)
    (hσ_le : σ ≤ minEuclideanFacetDist x₀ A B b
        (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq hne /
      Real.sqrt (2 * Real.log (((nontrivialFacets A B
        (activeConstraints A (affinePredictor B b x₀) z₀)
        h.activeConstraints_card_eq).card : ℝ) / ε₀))) :
    (localInputDist x₀ (σ ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ))).real
      (basisRegion A B b (activeConstraints A (affinePredictor B b x₀) z₀)
        h.activeConstraints_card_eq)ᶜ ≤ ε₀ :=
  localInputDist_compl_basisRegion_le_of_smallPerturbation h
    (Matrix.PosDef.one.smul (sq_pos_of_pos hσ)) hε₀
    ((smallPerturbationCondition_smul_one_iff hσ hε₀ hne).mpr hσ_le)

end SmallPerturbation

/-! ### 4. Closed-Form Local Violation Rate, Sign Thresholds, and Tail Benchmarks -/

section LocalViolationRate

/-- Single-component local violation set `S₀ = {x ∈ X₀ | b₀ ≤ ⟪a, x⟫}` on the active-basis
polyhedron `X₀`. -/
def singleComponentViolationSet {d m p : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (B : Matrix (Fin d) (Fin p) ℝ) (b : Fin d → ℝ) (B₀ : Finset (Fin d))
    (hcard : B₀.card = m) (w : Fin m → ℝ) (γ : ℝ) : Set (EuclideanSpace ℝ (Fin p)) :=
  {x ∈ basisRegion A B b B₀ hcard |
    violationHalfspaceOffset w (affineOffsetVec A b B₀ hcard) γ ≤
      ⟪violationHalfspaceNormal (affineCoeffMatrix A B B₀ hcard) w, x⟫}

lemma singleComponentViolationSet_def {d m p : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (B : Matrix (Fin d) (Fin p) ℝ) (b : Fin d → ℝ) (B₀ : Finset (Fin d))
    (hcard : B₀.card = m) (w : Fin m → ℝ) (γ : ℝ) :
    singleComponentViolationSet A B b B₀ hcard w γ =
      {x ∈ basisRegion A B b B₀ hcard |
        violationHalfspaceOffset w (affineOffsetVec A b B₀ hcard) γ ≤
          ⟪violationHalfspaceNormal (affineCoeffMatrix A B B₀ hcard) w, x⟫} := by
  rfl

@[simp, grind =]
lemma mem_singleComponentViolationSet_iff {d m p : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    {B : Matrix (Fin d) (Fin p) ℝ} {b : Fin d → ℝ} {B₀ : Finset (Fin d)}
    {hcard : B₀.card = m} {w : Fin m → ℝ} {γ : ℝ} {x : EuclideanSpace ℝ (Fin p)} :
    x ∈ singleComponentViolationSet A B b B₀ hcard w γ ↔
      x ∈ basisRegion A B b B₀ hcard ∧
        violationHalfspaceOffset w (affineOffsetVec A b B₀ hcard) γ ≤
          ⟪violationHalfspaceNormal (affineCoeffMatrix A B B₀ hcard) w, x⟫ := by
  rfl

lemma measurableSet_singleComponentViolationSet {d m p : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (B : Matrix (Fin d) (Fin p) ℝ) (b : Fin d → ℝ) (B₀ : Finset (Fin d))
    (hcard : B₀.card = m) (w : Fin m → ℝ) (γ : ℝ) :
    MeasurableSet (singleComponentViolationSet A B b B₀ hcard w γ) := by
  have heq : singleComponentViolationSet A B b B₀ hcard w γ =
      basisRegion A B b B₀ hcard ∩
        {x | violationHalfspaceOffset w (affineOffsetVec A b B₀ hcard) γ ≤
          ⟪violationHalfspaceNormal (affineCoeffMatrix A B B₀ hcard) w, x⟫} := by
    ext x
    exact mem_singleComponentViolationSet_iff
  rw [heq]
  exact (measurableSet_basisRegion A B b B₀ hcard).inter
    (measurableSet_le measurable_const (by fun_prop))

/-- On `basisRegion`, `linearViolationSet w γ z` intersected with `X₀` equals
`singleComponentViolationSet` for any LP selector `z` optimal throughout `X₀`. -/
theorem IsNondegenerateVertexOptimal.linearViolationSet_inter_eq_singleComponent {d m p : ℕ}
    {A : Matrix (Fin d) (Fin m) ℝ} {B : Matrix (Fin d) (Fin p) ℝ} {b : Fin d → ℝ}
    {c z₀ : Fin m → ℝ} {x₀ : EuclideanSpace ℝ (Fin p)}
    (h : IsNondegenerateVertexOptimal A (affinePredictor B b x₀) c z₀)
    (w : Fin m → ℝ) (γ : ℝ) {z : EuclideanSpace ℝ (Fin p) → Fin m → ℝ}
    (hz : ∀ x ∈ basisRegion A B b (activeConstraints A (affinePredictor B b x₀) z₀)
      h.activeConstraints_card_eq, lpPrimalOptimal A (affinePredictor B b x) c (z x)) :
    linearViolationSet w γ z ∩
        basisRegion A B b (activeConstraints A (affinePredictor B b x₀) z₀)
          h.activeConstraints_card_eq =
      singleComponentViolationSet A B b (activeConstraints A (affinePredictor B b x₀) z₀)
        h.activeConstraints_card_eq w γ := by
  rw [singleComponentViolationSet_def]
  exact h.linearViolationSet_inter_basisRegion_eq w γ hz

/-- On `basisRegion`, `linearViolationSet w γ (lpOptimalSol A c ∘ affinePredictor B b)` intersected
with `X₀` equals `singleComponentViolationSet`. -/
theorem IsNondegenerateVertexOptimal.linearViolationSet_lpOptimalSol_inter_eq {d m p : ℕ}
    {A : Matrix (Fin d) (Fin m) ℝ} {B : Matrix (Fin d) (Fin p) ℝ} {b : Fin d → ℝ}
    {c z₀ : Fin m → ℝ} {x₀ : EuclideanSpace ℝ (Fin p)}
    (h : IsNondegenerateVertexOptimal A (affinePredictor B b x₀) c z₀)
    (w : Fin m → ℝ) (γ : ℝ) :
    linearViolationSet w γ (lpOptimalSol A c ∘ affinePredictor B b) ∩
        basisRegion A B b (activeConstraints A (affinePredictor B b x₀) z₀)
          h.activeConstraints_card_eq =
      singleComponentViolationSet A B b (activeConstraints A (affinePredictor B b x₀) z₀)
        h.activeConstraints_card_eq w γ := by
  refine h.linearViolationSet_inter_eq_singleComponent w γ fun x hx ↦ ?_
  dsimp only [Function.comp_apply]
  rw [h.lpOptimalSol_eq_affine_on_basisRegion hx]
  exact h.lpPrimalOptimal_affine_on_basisRegion hx

/-- Outer-measure rate-difference bound: for any finite measure `P` and sets `S, H, X₀` agreeing on
`X₀` (`S ∩ X₀ = H ∩ X₀`), `|violationRate P S - violationRate P H| ≤ P.real X₀ᶜ` without any
measurability hypotheses on `S`, `H`, or `X₀`. -/
theorem abs_violationRate_sub_le_compl {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {S H X₀ : Set Ω} (h : S ∩ X₀ = H ∩ X₀) :
    |violationRate P S - violationRate P H| ≤ P.real X₀ᶜ := by
  rw [violationRate_eq_measureReal, violationRate_eq_measureReal]
  have hSH : S ⊆ H ∪ X₀ᶜ := fun x hx ↦ by
    by_cases hx0 : x ∈ X₀
    · exact Or.inl ((h ▸ ⟨hx, hx0⟩ : x ∈ H ∩ X₀).1)
    · exact Or.inr hx0
  have hHS : H ⊆ S ∪ X₀ᶜ := fun x hx ↦ by
    by_cases hx0 : x ∈ X₀
    · exact Or.inl ((h.symm ▸ ⟨hx, hx0⟩ : x ∈ S ∩ X₀).1)
    · exact Or.inr hx0
  have h1 : P.real S ≤ P.real H + P.real X₀ᶜ :=
    (measureReal_mono hSH).trans (measureReal_union_le H X₀ᶜ)
  have h2 : P.real H ≤ P.real S + P.real X₀ᶜ :=
    (measureReal_mono hHS).trans (measureReal_union_le S X₀ᶜ)
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Single-component rate bound: the local violation rate of `linearViolationSet w γ z` and of
`singleComponentViolationSet` differ by at most `P_local(X ∉ X₀)`. -/
theorem abs_violationRate_sub_singleComponent_le_compl {d m p : ℕ}
    {A : Matrix (Fin d) (Fin m) ℝ} {B : Matrix (Fin d) (Fin p) ℝ} {b : Fin d → ℝ}
    {c z₀ : Fin m → ℝ} {x₀ : EuclideanSpace ℝ (Fin p)}
    (h : IsNondegenerateVertexOptimal A (affinePredictor B b x₀) c z₀)
    (Sigma : Matrix (Fin p) (Fin p) ℝ) (w : Fin m → ℝ) (γ : ℝ)
    {z : EuclideanSpace ℝ (Fin p) → Fin m → ℝ}
    (hz : ∀ x ∈ basisRegion A B b (activeConstraints A (affinePredictor B b x₀) z₀)
      h.activeConstraints_card_eq, lpPrimalOptimal A (affinePredictor B b x) c (z x)) :
    |violationRate (localInputDist x₀ Sigma) (linearViolationSet w γ z) -
        violationRate (localInputDist x₀ Sigma)
          (singleComponentViolationSet A B b (activeConstraints A (affinePredictor B b x₀) z₀)
            h.activeConstraints_card_eq w γ)| ≤
      (localInputDist x₀ Sigma).real (basisRegion A B b
        (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq)ᶜ := by
  refine abs_violationRate_sub_le_compl _ ?_
  rw [h.linearViolationSet_inter_eq_singleComponent w γ hz]
  ext x
  simp only [mem_inter_iff, mem_singleComponentViolationSet_iff]
  tauto

/-- Half-space squeeze bound: for any LP selector `z` optimal on `basisRegion`, `Sigma.PosDef`, and
non-zero half-space normal `a ≠ 0`, the local violation rate differs from `Φ(-d^*_Σ(x₀))` by at
most the exit probability `P_local(X ∉ X₀)`. -/
theorem abs_violationRate_sub_stdNormalCDF_le_compl {d m p : ℕ}
    {A : Matrix (Fin d) (Fin m) ℝ} {B : Matrix (Fin d) (Fin p) ℝ} {b : Fin d → ℝ}
    {c z₀ : Fin m → ℝ} {x₀ : EuclideanSpace ℝ (Fin p)}
    (h : IsNondegenerateVertexOptimal A (affinePredictor B b x₀) c z₀)
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hSigma : Sigma.PosDef)
    (w : Fin m → ℝ) (γ : ℝ)
    (ha : violationHalfspaceNormal (affineCoeffMatrix A B
      (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq) w ≠ 0)
    {z : EuclideanSpace ℝ (Fin p) → Fin m → ℝ}
    (hz : ∀ x ∈ basisRegion A B b (activeConstraints A (affinePredictor B b x₀) z₀)
      h.activeConstraints_card_eq, lpPrimalOptimal A (affinePredictor B b x) c (z x)) :
    |violationRate (localInputDist x₀ Sigma) (linearViolationSet w γ z) -
        stdNormalCDF (-mahalanobisSignedDist Sigma x₀
          (violationHalfspaceNormal (affineCoeffMatrix A B
            (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq) w)
          (violationHalfspaceOffset w (affineOffsetVec A b
            (activeConstraints A (affinePredictor B b x₀) z₀)
            h.activeConstraints_card_eq) γ))| ≤
      (localInputDist x₀ Sigma).real (basisRegion A B b
        (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq)ᶜ := by
  let B₀ := activeConstraints A (affinePredictor B b x₀) z₀
  let hcard := h.activeConstraints_card_eq
  let a := violationHalfspaceNormal (affineCoeffMatrix A B B₀ hcard) w
  let b₀ := violationHalfspaceOffset w (affineOffsetVec A b B₀ hcard) γ
  rw [← localInputDist_real_halfspace_ge x₀ hSigma ha b₀, ← violationRate_eq_measureReal]
  refine abs_violationRate_sub_le_compl _ ?_
  rw [h.linearViolationSet_inter_eq_singleComponent w γ hz]
  ext x
  simp only [mem_inter_iff, mem_singleComponentViolationSet_iff, Set.mem_ofPred_eq, b₀]
  tauto

/-- **Closed-form local violation rate for general optimal LP selectors**: under non-degenerate
vertex optimality at `x₀`, `Sigma.PosDef`, `ε₀ ∈ (0, 1)`, `SmallPerturbationCondition`, and `a ≠ 0`,
any LP selector `z` optimal on `basisRegion` satisfies `|ν_local - Φ(-d^*_Σ(x₀))| ≤ ε₀`. -/
theorem local_violation_rate_approx_of_selector {d m p : ℕ}
    {A : Matrix (Fin d) (Fin m) ℝ} {B : Matrix (Fin d) (Fin p) ℝ} {b : Fin d → ℝ}
    {c z₀ : Fin m → ℝ} {x₀ : EuclideanSpace ℝ (Fin p)}
    (h : IsNondegenerateVertexOptimal A (affinePredictor B b x₀) c z₀)
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hSigma : Sigma.PosDef)
    {ε₀ : ℝ} (hε₀ : ε₀ ∈ Set.Ioo 0 1)
    (hsmall : SmallPerturbationCondition Sigma x₀ A B b
      (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq ε₀)
    (w : Fin m → ℝ) (γ : ℝ)
    (ha : violationHalfspaceNormal (affineCoeffMatrix A B
      (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq) w ≠ 0)
    {z : EuclideanSpace ℝ (Fin p) → Fin m → ℝ}
    (hz : ∀ x ∈ basisRegion A B b (activeConstraints A (affinePredictor B b x₀) z₀)
      h.activeConstraints_card_eq, lpPrimalOptimal A (affinePredictor B b x) c (z x)) :
    |violationRate (localInputDist x₀ Sigma) (linearViolationSet w γ z) -
        stdNormalCDF (-mahalanobisSignedDist Sigma x₀
          (violationHalfspaceNormal (affineCoeffMatrix A B
            (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq) w)
          (violationHalfspaceOffset w (affineOffsetVec A b
            (activeConstraints A (affinePredictor B b x₀) z₀)
            h.activeConstraints_card_eq) γ))| ≤ ε₀ :=
  (abs_violationRate_sub_stdNormalCDF_le_compl h hSigma w γ ha hz).trans
    (localInputDist_compl_basisRegion_le_of_smallPerturbation h hSigma hε₀ hsmall)

/-- **Closed-form local violation rate** for the canonical linear PTO pipeline
`lpOptimalSol A c ∘ affinePredictor B b`: under non-degenerate vertex optimality at `x₀`,
`Sigma.PosDef`, `ε₀ ∈ (0, 1)`, `SmallPerturbationCondition`, and `a ≠ 0`,
`|ν_local - Φ(-d^*_Σ(x₀))| ≤ ε₀`. -/
theorem local_violation_rate_approx {d m p : ℕ}
    {A : Matrix (Fin d) (Fin m) ℝ} {B : Matrix (Fin d) (Fin p) ℝ} {b : Fin d → ℝ}
    {c z₀ : Fin m → ℝ} {x₀ : EuclideanSpace ℝ (Fin p)}
    (h : IsNondegenerateVertexOptimal A (affinePredictor B b x₀) c z₀)
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hSigma : Sigma.PosDef)
    {ε₀ : ℝ} (hε₀ : ε₀ ∈ Set.Ioo 0 1)
    (hsmall : SmallPerturbationCondition Sigma x₀ A B b
      (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq ε₀)
    (w : Fin m → ℝ) (γ : ℝ)
    (ha : violationHalfspaceNormal (affineCoeffMatrix A B
      (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq) w ≠ 0) :
    |violationRate (localInputDist x₀ Sigma)
          (linearViolationSet w γ (lpOptimalSol A c ∘ affinePredictor B b)) -
        stdNormalCDF (-mahalanobisSignedDist Sigma x₀
          (violationHalfspaceNormal (affineCoeffMatrix A B
            (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq) w)
          (violationHalfspaceOffset w (affineOffsetVec A b
            (activeConstraints A (affinePredictor B b x₀) z₀)
            h.activeConstraints_card_eq) γ))| ≤ ε₀ := by
  refine local_violation_rate_approx_of_selector h hSigma hε₀ hsmall w γ ha fun x hx ↦ ?_
  dsimp only [Function.comp_apply]
  rw [h.lpOptimalSol_eq_affine_on_basisRegion hx]
  exact h.lpPrimalOptimal_affine_on_basisRegion hx

/-- Euclidean signed distance `d^*(x₀) = (b₀ - ⟪a, x₀⟫) / ‖a‖` from `x₀` to the violation boundary
`{x | ⟪a, x⟫ = b₀}`. -/
def euclideanSignedDist {ι : Type*} [Fintype ι] (x₀ a : EuclideanSpace ℝ ι) (b₀ : ℝ) : ℝ :=
  (b₀ - ⟪a, x₀⟫) / ‖a‖

lemma euclideanSignedDist_def {ι : Type*} [Fintype ι] (x₀ a : EuclideanSpace ℝ ι) (b₀ : ℝ) :
    euclideanSignedDist x₀ a b₀ = (b₀ - ⟪a, x₀⟫) / ‖a‖ := by
  rfl

/-- Under isotropic covariance `σ ^ 2 • 1` (`0 < σ`), `mahalanobisSignedDist` equals
`euclideanSignedDist x₀ a b₀ / σ`. -/
lemma mahalanobisSignedDist_smul_one_eq_div {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : ℝ}
    (hσ : 0 < σ) (x₀ a : EuclideanSpace ℝ ι) (b₀ : ℝ) :
    mahalanobisSignedDist (σ ^ 2 • (1 : Matrix ι ι ℝ)) x₀ a b₀ =
      euclideanSignedDist x₀ a b₀ / σ := by
  rw [mahalanobisSignedDist_smul_one hσ, euclideanSignedDist_def]

/-- **Isotropic closed-form local violation rate**: when `Σ = σ² I` (`0 < σ`),
`|ν_local - Φ(-d^*(x₀) / σ)| ≤ ε₀`. -/
theorem local_violation_rate_approx_isotropic {d m p : ℕ}
    {A : Matrix (Fin d) (Fin m) ℝ} {B : Matrix (Fin d) (Fin p) ℝ} {b : Fin d → ℝ}
    {c z₀ : Fin m → ℝ} {x₀ : EuclideanSpace ℝ (Fin p)}
    (h : IsNondegenerateVertexOptimal A (affinePredictor B b x₀) c z₀)
    {σ : ℝ} (hσ : 0 < σ) {ε₀ : ℝ} (hε₀ : ε₀ ∈ Set.Ioo 0 1)
    (hsmall : SmallPerturbationCondition (σ ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ)) x₀ A B b
      (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq ε₀)
    (w : Fin m → ℝ) (γ : ℝ)
    (ha : violationHalfspaceNormal (affineCoeffMatrix A B
      (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq) w ≠ 0) :
    |violationRate (localInputDist x₀ (σ ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ)))
          (linearViolationSet w γ (lpOptimalSol A c ∘ affinePredictor B b)) -
        stdNormalCDF (-euclideanSignedDist x₀
          (violationHalfspaceNormal (affineCoeffMatrix A B
            (activeConstraints A (affinePredictor B b x₀) z₀) h.activeConstraints_card_eq) w)
          (violationHalfspaceOffset w (affineOffsetVec A b
            (activeConstraints A (affinePredictor B b x₀) z₀)
            h.activeConstraints_card_eq) γ) / σ)| ≤ ε₀ := by
  rw [neg_div, ← mahalanobisSignedDist_smul_one_eq_div hσ]
  exact local_violation_rate_approx h (Matrix.PosDef.one.smul (sq_pos_of_pos hσ)) hε₀ hsmall w γ ha

/-- Value of `stdNormalCDF` at the origin: `Φ(0) = 1 / 2`. -/
@[simp, grind =]
lemma stdNormalCDF_zero : stdNormalCDF 0 = 1 / 2 := by
  rw [← neg_zero, stdNormalCDF_neg_eq_gaussianQ, gaussianQ_zero]

/-- `stdNormalCDF` is strictly increasing on `ℝ`. -/
theorem strictMono_stdNormalCDF : StrictMono stdNormalCDF :=
  TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero

/-- The Gaussian tail rate `d ↦ stdNormalCDF (-d)` is strictly decreasing in the signed distance
`d`. -/
theorem strictAnti_stdNormalCDF_neg : StrictAnti (fun d : ℝ ↦ stdNormalCDF (-d)) := by
  intro x y hxy
  dsimp only
  rw [stdNormalCDF_neg_eq_gaussianQ, stdNormalCDF_neg_eq_gaussianQ]
  exact strictAnti_gaussianQ hxy

/-- Safety threshold equivalence: `0 < d ↔ Φ(-d) < 1 / 2`. -/
theorem pos_iff_stdNormalCDF_neg_lt_half {d : ℝ} :
    0 < d ↔ stdNormalCDF (-d) < 1 / 2 := by
  rw [stdNormalCDF_neg_eq_gaussianQ, ← gaussianQ_zero]
  exact strictAnti_gaussianQ.lt_iff_gt.symm

/-- Violation threshold equivalence: `d ≤ 0 ↔ 1 / 2 ≤ Φ(-d)`. -/
theorem nonpos_iff_half_le_stdNormalCDF_neg {d : ℝ} :
    d ≤ 0 ↔ 1 / 2 ≤ stdNormalCDF (-d) := by
  rw [← not_lt, pos_iff_stdNormalCDF_neg_lt_half, not_lt]

/-- Safety threshold for `mahalanobisSignedDist`: `0 < d^*_Σ(x₀) ↔ Φ(-d^*_Σ(x₀)) < 1 / 2`, which
for `Sigma.PosDef` and `a ≠ 0` is equivalent to `⟪a, x₀⟫ < b₀`. -/
theorem mahalanobisSignedDist_pos_iff_stdNormalCDF_lt_half {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef)
    {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) (b₀ : ℝ) :
    (0 < mahalanobisSignedDist Sigma x₀ a b₀ ↔
      stdNormalCDF (-mahalanobisSignedDist Sigma x₀ a b₀) < 1 / 2) ∧
    (0 < mahalanobisSignedDist Sigma x₀ a b₀ ↔ ⟪a, x₀⟫ < b₀) :=
  ⟨pos_iff_stdNormalCDF_neg_lt_half, by
    rw [mahalanobisSignedDist_def, div_pos_iff_of_pos_right (mahalanobisStdDev_pos hSigma ha),
      sub_pos]⟩

/-- Violation threshold for `mahalanobisSignedDist`: `d^*_Σ(x₀) ≤ 0 ↔ 1 / 2 ≤ Φ(-d^*_Σ(x₀))`,
which for `Sigma.PosDef` and `a ≠ 0` is equivalent to `b₀ ≤ ⟪a, x₀⟫`. -/
theorem mahalanobisSignedDist_nonpos_iff_half_le_stdNormalCDF {ι : Type*} [Fintype ι]
    [DecidableEq ι] (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef)
    {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) (b₀ : ℝ) :
    (mahalanobisSignedDist Sigma x₀ a b₀ ≤ 0 ↔
      1 / 2 ≤ stdNormalCDF (-mahalanobisSignedDist Sigma x₀ a b₀)) ∧
    (mahalanobisSignedDist Sigma x₀ a b₀ ≤ 0 ↔ b₀ ≤ ⟪a, x₀⟫) :=
  ⟨nonpos_iff_half_le_stdNormalCDF_neg, by
    rw [mahalanobisSignedDist_def, div_nonpos_iff,
      or_iff_right (not_and_of_not_right _ (mahalanobisStdDev_pos hSigma ha).not_ge),
      and_iff_left (mahalanobisStdDev_pos hSigma ha).le, sub_nonpos]⟩

/-- Birnbaum strict lower bound for `stdNormalCDF (-d)`:
`2 φ(d) / (√(d² + 4) + d) < Φ(-d)` for every `d : ℝ`. -/
theorem birnbaum_lt_stdNormalCDF_neg (d : ℝ) :
    2 * gaussianPDFReal 0 1 d / (Real.sqrt (d ^ 2 + 4) + d) < stdNormalCDF (-d) := by
  rw [stdNormalCDF_neg_eq_gaussianQ]
  exact two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ d

/-- Strict Mitrinović upper bound for `stdNormalCDF (-d)`:
`Φ(-d) < 2 φ(d) / (d + √(d² + 8 / π))` for every `0 < d`. -/
theorem stdNormalCDF_neg_lt_mitrinovic {d : ℝ} (hd : 0 < d) :
    stdNormalCDF (-d) < 2 * gaussianPDFReal 0 1 d / (d + Real.sqrt (d ^ 2 + 8 / Real.pi)) := by
  rw [stdNormalCDF_neg_eq_gaussianQ]
  exact gaussianQ_lt_mitrinovic hd

/-- Rare-event upper benchmark at Mahalanobis signed distance `d^*_Σ = 5`:
`stdNormalCDF (-5) < 3 * 10 ^ (-7 : ℤ)`. -/
theorem stdNormalCDF_neg_five_lt :
    stdNormalCDF (-5) < 3 * (10 : ℝ) ^ (-7 : ℤ) := by
  have hmit := stdNormalCDF_neg_lt_mitrinovic (by norm_num : (0 : ℝ) < 5)
  have hsp : (5 : ℝ) / 2 < Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.pi_gt_d2])
  have hrad : (256 : ℝ) / 25 < 5 + Real.sqrt ((5 : ℝ) ^ 2 + 8 / Real.pi) := by
    have hdiv : (160 : ℝ) / 63 < 8 / Real.pi :=
      (lt_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_d2])
    have hs : (131 : ℝ) / 25 < Real.sqrt ((5 : ℝ) ^ 2 + 8 / Real.pi) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 131 / 25)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    linarith
  have hexp54 : (85621 : ℝ) / 24576 ≤ Real.exp (5 / 4 : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 4) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    exact hsum
  have hexp : ((85621 : ℝ) / 24576) ^ 10 ≤ Real.exp (25 / 2 : ℝ) := by
    calc
      ((85621 : ℝ) / 24576) ^ 10 ≤ Real.exp (5 / 4 : ℝ) ^ 10 :=
        pow_le_pow_left₀ (by norm_num) hexp54 10
      _ = Real.exp (10 * (5 / 4 : ℝ)) := (Real.exp_nat_mul (5 / 4 : ℝ) 10).symm
      _ = Real.exp (25 / 2 : ℝ) := by norm_num
  have hpdf : gaussianPDFReal 0 1 5 =
      (Real.sqrt (2 * Real.pi) * Real.exp (25 / 2 : ℝ))⁻¹ := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one,
      show -((5 : ℝ) ^ 2 / 2) = -(25 / 2 : ℝ) by norm_num, Real.exp_neg, mul_inv]
  have hprod_pos : 0 < Real.sqrt (2 * Real.pi) * Real.exp (25 / 2 : ℝ) *
      (5 + Real.sqrt ((5 : ℝ) ^ 2 + 8 / Real.pi)) := by positivity
  have hden_lb : (20000000 : ℝ) / 3 < Real.sqrt (2 * Real.pi) * Real.exp (25 / 2 : ℝ) *
      (5 + Real.sqrt ((5 : ℝ) ^ 2 + 8 / Real.pi)) := by
    have h1 : (5 : ℝ) / 2 * ((85621 : ℝ) / 24576) ^ 10 ≤
        Real.sqrt (2 * Real.pi) * Real.exp (25 / 2 : ℝ) :=
      mul_le_mul hsp.le hexp (by norm_num) (by positivity)
    have h2 : (5 : ℝ) / 2 * ((85621 : ℝ) / 24576) ^ 10 * (256 / 25) <
        Real.sqrt (2 * Real.pi) * Real.exp (25 / 2 : ℝ) *
          (5 + Real.sqrt ((5 : ℝ) ^ 2 + 8 / Real.pi)) :=
      mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h1 hrad (by norm_num) (by positivity)
    exact (by norm_num : (20000000 : ℝ) / 3 <
      (5 : ℝ) / 2 * ((85621 : ℝ) / 24576) ^ 10 * (256 / 25)).trans h2
  refine hmit.trans ?_
  rw [hpdf, div_eq_mul_inv, mul_assoc, ← mul_inv,
    show (3 : ℝ) * (10 : ℝ) ^ (-7 : ℤ) = 2 / ((20000000 : ℝ) / 3) by norm_num, div_eq_mul_inv]
  exact mul_lt_mul_of_pos_left (inv_strictAnti₀ (by norm_num) hden_lb) two_pos

/-- Complementary lower benchmark at Mahalanobis signed distance `d^*_Σ = 5`:
`2.8 * 10 ^ (-7 : ℤ) < stdNormalCDF (-5)`. -/
theorem gt_stdNormalCDF_neg_five :
    (28 : ℝ) * (10 : ℝ) ^ (-8 : ℤ) < stdNormalCDF (-5) := by
  have hbirn := birnbaum_lt_stdNormalCDF_neg 5
  have hsp : Real.sqrt (2 * Real.pi) < 251 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith [Real.pi_lt_d2]
  have hrad : Real.sqrt ((5 : ℝ) ^ 2 + 4) + 5 < 52 / 5 := by
    have hs : Real.sqrt ((5 : ℝ) ^ 2 + 4) < 27 / 5 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  have hexp58 : Real.exp (5 / 8 : ℝ) ≤ 734651 / 393216 := by
    have hb := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 5 / 8)
      (by norm_num : (5 / 8 : ℝ) ≤ 1) (by norm_num : 0 < 5)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb
    exact hb
  have hexp : Real.exp (25 / 2 : ℝ) ≤ ((734651 : ℝ) / 393216) ^ 20 := by
    calc
      Real.exp (25 / 2 : ℝ) = Real.exp (20 * (5 / 8 : ℝ)) := by norm_num
      _ = Real.exp (5 / 8 : ℝ) ^ 20 := Real.exp_nat_mul (5 / 8 : ℝ) 20
      _ ≤ ((734651 : ℝ) / 393216) ^ 20 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hexp58 20
  have hpdf : gaussianPDFReal 0 1 5 =
      (Real.sqrt (2 * Real.pi) * Real.exp (25 / 2 : ℝ))⁻¹ := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one,
      show -((5 : ℝ) ^ 2 / 2) = -(25 / 2 : ℝ) by norm_num, Real.exp_neg, mul_inv]
  have hden_pos : 0 < Real.sqrt (2 * Real.pi) * Real.exp (25 / 2 : ℝ) *
      (Real.sqrt ((5 : ℝ) ^ 2 + 4) + 5) := by positivity
  have hden_ub : Real.sqrt (2 * Real.pi) * Real.exp (25 / 2 : ℝ) *
      (Real.sqrt ((5 : ℝ) ^ 2 + 4) + 5) < 50000000 / 7 := by
    have h1 : Real.sqrt (2 * Real.pi) * Real.exp (25 / 2 : ℝ) ≤
        (251 : ℝ) / 100 * ((734651 : ℝ) / 393216) ^ 20 :=
      mul_le_mul hsp.le hexp (Real.exp_pos _).le (by norm_num)
    have h2 : Real.sqrt (2 * Real.pi) * Real.exp (25 / 2 : ℝ) *
          (Real.sqrt ((5 : ℝ) ^ 2 + 4) + 5) <
        (251 : ℝ) / 100 * ((734651 : ℝ) / 393216) ^ 20 * (52 / 5) :=
      mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h1 hrad (by positivity) (by norm_num)
    exact h2.trans (by norm_num)
  refine lt_trans ?_ hbirn
  rw [hpdf, div_eq_mul_inv, mul_assoc, ← mul_inv,
    show (28 : ℝ) * (10 : ℝ) ^ (-8 : ℤ) = 2 / ((50000000 : ℝ) / 7) by norm_num, div_eq_mul_inv]
  exact mul_lt_mul_of_pos_left (inv_strictAnti₀ hden_pos hden_ub) two_pos

/-- At Mahalanobis signed distance `d^*_Σ = 5`, the reciprocal rare-event scale `1 / Φ(-5)` exceeds
`3.3 × 10 ^ 6` (in particular exceeding three million evaluations). -/
theorem three_million_lt_inv_stdNormalCDF_neg_five :
    (33 : ℝ) * (10 : ℝ) ^ (5 : ℕ) < 1 / stdNormalCDF (-5) := by
  have hpos : 0 < stdNormalCDF (-5) := stdNormalCDF_pos (-5)
  rw [lt_div_iff₀ hpos]
  have hlt := stdNormalCDF_neg_five_lt
  norm_num at hlt ⊢
  linarith

end LocalViolationRate

end Papers.arxiv_2608_04474
