module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remi Abgrall, Yongle Liu, Mario Ricchiuto,
   "On the involution preserving properties of semi-discrete Active Flux methods on simplex",
   arXiv:2610.04349, https://arxiv.org/abs/2610.04349. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.BarycentricCalculus.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.BarycentricCalculus.Stokes
public import PaperLib.NumericalAnalysis.FiniteElement.TriangularMesh.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.TriangularMesh.Assembly
public import PaperLib.NumericalAnalysis.FiniteElement.TriangularMesh.Witnesses
public import Papers.arxiv_2610_04349.Discretization

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Low-Order (`k ≤ 2`) Discrete Nodal Curl and Divergence Involutions

Formalization of Section 4.1 (`\eqref{rot discret}`, Proposition `\ref{curl}`, Remark
`\ref{rem:simplex}`), Section 4.2 (`\eqref{div discret}`, Proposition `\ref{div}`), and the
analytical stationary test cases of Section 5 (`\eqref{eq:steady}`, `\eqref{maxwell:1}`) of
R. Abgrall, Y. Liu, and M. Ricchiuto, *"On the involution preserving properties of semi-discrete
Active Flux methods on simplex"* (`arXiv:2610.04349`, `paperV5.tex`),
proved under standard Lean axioms on canonical `Mathlib` and `PaperLib` carriers:

1. **Nodal area and low-order discrete curl (`\eqref{rot discret}`)**:
   `nodalArea F v = ∑_{K, v ∈ K} |K|`, `discreteNodalCurl F v uBar`, its equivalence with the
   cell-volume integral `|C_v|⁻¹ ∑_{K, v ∈ K} ∫_K ⟪∇^⊥ φ_v, u⟫`, and the weak-curl integration by
   parts identity at interior vertices (`discreteNodalCurl_eq_neg_sum_integral_scalarCurl2D`).
2. **Acoustic nodal curl involution (Proposition `\ref{curl}` and Remark `\ref{rem:simplex}`)**:
   exact time-derivative vanishing `discreteNodalCurl_rate_eq_zero`, `HasDerivAt` ODE invariance
   `hasDerivAt_discreteNodalCurl_zero`, interval constancy `discreteNodalCurl_const`, and an
   explicit counterexample on `FiniteElement.unitSquareFourTriangulation` at the boundary vertex
   `(0, 0)` showing boundary vertices need not preserve `discreteNodalCurl`
   (`exists_boundaryVertex_discreteNodalCurl_rate_ne_zero`).
3. **Maxwell nodal divergence involution (`\eqref{div discret}` and Proposition `\ref{div}`)**:
   `discreteNodalDiv F v BBar`, cell-volume and weak-divergence identities, exact rate vanishing
   `discreteNodalDiv_rate_eq_zero`, `HasDerivAt` ODE invariance `hasDerivAt_discreteNodalDiv_zero`,
   and interval constancy `discreteNodalDiv_const`.
4. **Analytical stationary test solutions (`\eqref{eq:steady}`, `\eqref{maxwell:1}`)**:
   exact divergence-free property of the steady acoustic vortex `u = curl ψ` and curl-free
   property of the steady Maxwell magnetic field `B = ∇ψ`.

## Main declarations

* `Papers.arxiv_2610_04349.nodalArea`, `Papers.arxiv_2610_04349.discreteNodalCurl`,
  `Papers.arxiv_2610_04349.discreteNodalCurl_eq_sum_integral`,
  `Papers.arxiv_2610_04349.discreteNodalCurl_eq_neg_sum_integral_scalarCurl2D`.
* `Papers.arxiv_2610_04349.IsSemiDiscreteAcousticCellUpdate`,
  `Papers.arxiv_2610_04349.discreteNodalCurl_rate_eq_zero`,
  `Papers.arxiv_2610_04349.hasDerivAt_discreteNodalCurl_zero`,
  `Papers.arxiv_2610_04349.discreteNodalCurl_const`,
  `Papers.arxiv_2610_04349.exists_boundaryVertex_discreteNodalCurl_rate_ne_zero`.
* `Papers.arxiv_2610_04349.discreteNodalDiv`,
  `Papers.arxiv_2610_04349.discreteNodalDiv_eq_sum_integral`,
  `Papers.arxiv_2610_04349.discreteNodalDiv_eq_neg_sum_integral_div`,
  `Papers.arxiv_2610_04349.IsSemiDiscreteMaxwellCellUpdate`,
  `Papers.arxiv_2610_04349.discreteNodalDiv_rate_eq_zero`,
  `Papers.arxiv_2610_04349.hasDerivAt_discreteNodalDiv_zero`,
  `Papers.arxiv_2610_04349.discreteNodalDiv_const`.
* `Papers.arxiv_2610_04349.steadyAcousticVortex_is_stationary`,
  `Papers.arxiv_2610_04349.steadyMaxwell_is_stationary`.

## Source correspondence

* `paperV5.tex`:
  * Section 4.1 (`lines 402–457`), `\eqref{rot discret}`, Proposition `\ref{curl}`, Remark
    `\ref{rem:simplex}`: `nodalArea`, `discreteNodalCurl`, `discreteNodalCurl_eq_sum_integral`,
    `discreteNodalCurl_eq_neg_sum_integral_scalarCurl2D`, `IsSemiDiscreteAcousticCellUpdate`,
    `discreteNodalCurl_rate_eq_zero`, `hasDerivAt_discreteNodalCurl_zero`,
    `discreteNodalCurl_const`, `exists_boundaryVertex_discreteNodalCurl_rate_ne_zero`.
  * Section 4.2 (`lines 546–585`), `\eqref{div discret}`, Proposition `\ref{div}`:
    `discreteNodalDiv`, `discreteNodalDiv_eq_sum_integral`,
    `discreteNodalDiv_eq_neg_sum_integral_div`, `IsSemiDiscreteMaxwellCellUpdate`,
    `discreteNodalDiv_rate_eq_zero`, `hasDerivAt_discreteNodalDiv_zero`,
    `discreteNodalDiv_const`.
  * Section 5.1.1 (`lines 634–644`, `\eqref{eq:steady}`) and Section 5.2.1 (`lines 700–710`,
    `\eqref{maxwell:1}`): `steadyAcousticVortex_is_stationary`, `steadyMaxwell_is_stationary`.

## Formalization Notes

* In `paperV5.tex`, Section 4.1 (`\eqref{rot discret}`, line 406),
  the formula displays `∂_x φ_σ ū - ∂_x φ_σ v̄` (both `x`-derivatives) as a typographical misprint
  for `∂_y φ_σ ū - ∂_x φ_σ v̄ = ∇φ_σ^⊥ · ū_K`, as shown immediately in lines 410–414. Similarly,
  line 418 omits the minus sign from line 416's integration by parts
  `∫_K ∇φ_σ^⊥ · u = ∫_{∂K} φ_σ u · τ - ∫_K φ_σ curl u`; we state the exact signed identity in
  `discreteNodalCurl_eq_neg_sum_integral_scalarCurl2D`.
-/

@[expose] public section

namespace Papers.arxiv_2610_04349

open Finset Filter MeasureTheory Set
open scoped ContDiff Gradient InnerProductSpace Topology

/-! ### 1. Nodal Area and Low-Order Discrete Nodal Curl (`\eqref{rot discret}`) -/

section NodalCurl

/-- Nodal dual area `|C_v| = ∑_{K, v ∈ K} |K|` around a vertex `v` of a planar triangulation `F`
(`paperV5.tex`, line 403). -/
noncomputable def nodalArea {ι : Type*} [Fintype ι]
    (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ t ∈ FiniteElement.incidentTriangles F v, FiniteElement.triArea (F t)

theorem nodalArea_def {ι : Type*} [Fintype ι]
    (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2)) :
    nodalArea F v = ∑ t ∈ FiniteElement.incidentTriangles F v, FiniteElement.triArea (F t) := rfl

theorem nodalArea_nonneg {ι : Type*} [Fintype ι]
    (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2)) : 0 ≤ nodalArea F v :=
  Finset.sum_nonneg fun t _ ↦ (FiniteElement.triArea_pos (F t)).le

theorem nodalArea_pos_of_nonempty {ι : Type*} [Fintype ι]
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {v : EuclideanSpace ℝ (Fin 2)} (hne : (FiniteElement.incidentTriangles F v).Nonempty) :
    0 < nodalArea F v :=
  Finset.sum_pos (fun t _ ↦ FiniteElement.triArea_pos (F t)) hne

theorem nodalArea_pos {ι : Type*} [Fintype ι]
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {v : EuclideanSpace ℝ (Fin 2)} (hv : FiniteElement.IsInteriorVertex F v) :
    0 < nodalArea F v :=
  nodalArea_pos_of_nonempty hv.nonempty_incidentTriangles

private lemma gradient_localVertexBaryCoord_eq
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v x : EuclideanSpace ℝ (Fin 2)) :
    gradient (FiniteElement.localVertexBaryCoord T v) x =
      FiniteElement.affineGrad (FiniteElement.localVertexBaryCoord T v) := by
  apply ext_inner_right ℝ; intro w
  have hf : HasFDerivAt (FiniteElement.localVertexBaryCoord T v)
      (innerSL ℝ (FiniteElement.affineGrad (FiniteElement.localVertexBaryCoord T v))) x := by
    have hfun : (FiniteElement.localVertexBaryCoord T v : EuclideanSpace ℝ (Fin 2) → ℝ) =
        fun y ↦ FiniteElement.localVertexBaryCoord T v 0 +
          innerSL ℝ (FiniteElement.affineGrad (FiniteElement.localVertexBaryCoord T v)) y := by
      ext y
      have h := FiniteElement.inner_affineGrad_sub (FiniteElement.localVertexBaryCoord T v) 0 y
      rw [sub_zero] at h
      simpa [innerSL_apply_apply] using eq_add_of_sub_eq' h.symm
    rw [hfun]
    let L := innerSL ℝ (FiniteElement.affineGrad (FiniteElement.localVertexBaryCoord T v))
    exact L.hasFDerivAt.const_add _
  rw [gradient, InnerProductSpace.toDual_symm_apply, hf.fderiv, innerSL_apply_apply]

private lemma perpGrad2D_localVertexBaryCoord_eq
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.PDE.perpGrad2D (FiniteElement.localVertexBaryCoord T v) x =
      EuclideanSpace.rotQuarterFinTwoₗᵢ
        (FiniteElement.affineGrad (FiniteElement.localVertexBaryCoord T v)) := by
  rw [TauCeti.PDE.perpGrad2D_def, gradient_localVertexBaryCoord_eq]

private lemma contDiff_localVertexBaryCoord
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (v : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ 1 (FiniteElement.localVertexBaryCoord T v) := by
  have hfun : (FiniteElement.localVertexBaryCoord T v : EuclideanSpace ℝ (Fin 2) → ℝ) =
      fun y ↦ FiniteElement.localVertexBaryCoord T v 0 +
        innerSL ℝ (FiniteElement.affineGrad (FiniteElement.localVertexBaryCoord T v)) y := by
    ext y
    have h := FiniteElement.inner_affineGrad_sub (FiniteElement.localVertexBaryCoord T v) 0 y
    rw [sub_zero] at h
    simpa [innerSL_apply_apply] using eq_add_of_sub_eq' h.symm
  rw [hfun]
  exact contDiff_const.add
    (innerSL ℝ (FiniteElement.affineGrad (FiniteElement.localVertexBaryCoord T v))).contDiff

private lemma oppositeOutwardNormalVec_eq_edgeLength_smul_edgeOutwardNormal
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    FiniteElement.oppositeOutwardNormalVec T i =
      FiniteElement.edgeLength T i • FiniteElement.edgeOutwardNormal T i := by
  rw [FiniteElement.oppositeOutwardNormalVec_eq_sign_smul_curl2D,
    FiniteElement.edgeOutwardNormal_def, smul_smul,
    mul_div_cancel₀ _ (FiniteElement.edgeLength_ne_zero T i)]
  have h1 : T.points (i + 2) - T.points (i + 1) =
      FiniteElement.edgeEnd T i - FiniteElement.edgeStart T i := by
    fin_cases i <;> rfl
  rw [h1]
  congr 1
  have h2area : 2 * FiniteElement.triArea T = |T.orientationDet| := by
    rw [FiniteElement.triArea_eq_abs_triSignedArea, FiniteElement.triSignedArea_def, abs_div]
    ring
  have hdet := T.orientationDet_ne_zero
  have habs : |T.orientationDet| ≠ 0 := abs_ne_zero.mpr hdet
  rw [FiniteElement.triOrientation_def, FiniteElement.triSignedArea_def, div_div, h2area,
    div_eq_div_iff hdet habs, ← sq, sq_abs, sq]

private lemma oppositeTangentVec_eq_edgeLength_smul_edgeUnitTangent
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    FiniteElement.oppositeTangentVec T i =
      FiniteElement.edgeLength T i • FiniteElement.edgeUnitTangent T i := by
  rw [FiniteElement.oppositeTangentVec_def,
    oppositeOutwardNormalVec_eq_edgeLength_smul_edgeOutwardNormal, map_smul,
    FiniteElement.rotQuarterFinTwoₗᵢ_edgeOutwardNormal]

private lemma lineMap_points_eq_edgeParam
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) (s : ℝ) :
    AffineMap.lineMap (T.points (i + 1)) (T.points (i + 2)) s =
      FiniteElement.edgeParam T i s := by
  rw [AffineMap.lineMap_apply_module, FiniteElement.edgeParam_def]
  fin_cases i <;> rfl

/-- Low-order (`k ≤ 2`) discrete nodal curl `ROT u_v` at vertex `v` of a planar triangulation `F`
given cell-average velocities `uBar : ι → ℝ²` (`paperV5.tex`, `\eqref{rot discret}`,
lines 406–414):
`ROT u_v = |C_v|⁻¹ ∑_{K, v ∈ K} |K| ⟪∇^⊥ φ_{K,v}, uBar_K⟫`. -/
noncomputable def discreteNodalCurl {ι : Type*} [Fintype ι]
    (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2))
    (uBar : ι → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (nodalArea F v)⁻¹ *
    ∑ t ∈ FiniteElement.incidentTriangles F v,
      FiniteElement.triArea (F t) *
        ⟪TauCeti.PDE.perpGrad2D (FiniteElement.localVertexBaryCoord (F t) v) 0, uBar t⟫_ℝ

theorem discreteNodalCurl_def {ι : Type*} [Fintype ι]
    (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2))
    (uBar : ι → EuclideanSpace ℝ (Fin 2)) :
    discreteNodalCurl F v uBar =
      (nodalArea F v)⁻¹ *
        ∑ t ∈ FiniteElement.incidentTriangles F v,
          FiniteElement.triArea (F t) *
            ⟪TauCeti.PDE.perpGrad2D (FiniteElement.localVertexBaryCoord (F t) v) 0, uBar t⟫_ℝ :=
  rfl

/-- **Cell-volume integral form of `discreteNodalCurl`** (`paperV5.tex`, lines 410–414): when
`uBar t = |K_t|⁻¹ ∫_{K_t} u_t`, `ROT u_v = |C_v|⁻¹ ∑_{K, v ∈ K} ∫_K ⟪∇^⊥ φ_{K,v}, u_K⟫`. -/
theorem discreteNodalCurl_eq_sum_integral {ι : Type*} [Fintype ι]
    (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2))
    (u : ι → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hu : ∀ t ∈ FiniteElement.incidentTriangles F v, IntegrableOn (u t) (F t).closedSimplex)
    (uBar : ι → EuclideanSpace ℝ (Fin 2))
    (huBar : ∀ t ∈ FiniteElement.incidentTriangles F v,
      uBar t = (FiniteElement.triArea (F t))⁻¹ • ∫ x in (F t).closedSimplex, u t x) :
    discreteNodalCurl F v uBar =
      (nodalArea F v)⁻¹ *
        ∑ t ∈ FiniteElement.incidentTriangles F v,
          ∫ x in (F t).closedSimplex,
            ⟪TauCeti.PDE.perpGrad2D (FiniteElement.localVertexBaryCoord (F t) v) x, u t x⟫_ℝ := by
  rw [discreteNodalCurl_def]
  congr 1
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  let g := TauCeti.PDE.perpGrad2D (FiniteElement.localVertexBaryCoord (F t) v) 0
  have hconst : ∀ x,
      ⟪TauCeti.PDE.perpGrad2D (FiniteElement.localVertexBaryCoord (F t) v) x, u t x⟫_ℝ =
        (innerSL ℝ g) (u t x) := fun x ↦ by
    rw [perpGrad2D_localVertexBaryCoord_eq, ← perpGrad2D_localVertexBaryCoord_eq (F t) v 0]
    rfl
  simp_rw [hconst]
  have hcomm := (innerSL ℝ g).integral_comp_comm
    (μ := MeasureTheory.volume.restrict (F t).closedSimplex) (hu t ht)
  change FiniteElement.triArea (F t) * (innerSL ℝ g) (uBar t) = _
  rw [hcomm, huBar t ht, innerSL_apply_apply, innerSL_apply_apply, inner_smul_right,
    mul_inv_cancel_left₀ (FiniteElement.triArea_ne_zero (F t))]

private lemma localVertexBaryCoord_edge_cont {ι : Type*}
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F) (v : EuclideanSpace ℝ (Fin 2))
    (t₁ t₂ : ι) (_hne : t₁ ≠ t₂) (a b : EuclideanSpace ℝ (Fin 2))
    (he₁ : s(a, b) ∈ SimplexSpline.triEdgeSet (F t₁))
    (he₂ : s(a, b) ∈ SimplexSpline.triEdgeSet (F t₂))
    (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ segment ℝ a b) :
    FiniteElement.localVertexBaryCoord (F t₁) v x =
      FiniteElement.localVertexBaryCoord (F t₂) v x := by
  have hx₁ := (SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet _ he₁).2.2.2 hx
  have hx₂ := (SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet _ he₂).2.2.2 hx
  rw [← FiniteElement.p1VertexHat_eq_localVertexBaryCoord hF v t₁ hx₁,
    ← FiniteElement.p1VertexHat_eq_localVertexBaryCoord hF v t₂ hx₂]

private lemma localVertexBaryCoord_bdry_zero {ι : Type*} [Fintype ι]
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : FiniteElement.IsInteriorVertex F v)
    (t : ι) (a b : EuclideanSpace ℝ (Fin 2))
    (he : s(a, b) ∈ SimplexSpline.triEdgeSet (F t))
    (hb : FiniteElement.IsBoundaryEdge F s(a, b))
    (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ segment ℝ a b) :
    FiniteElement.localVertexBaryCoord (F t) v x = 0 := by
  have hx₁ := (SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet _ he).2.2.2 hx
  rw [← FiniteElement.p1VertexHat_eq_localVertexBaryCoord hF v t hx₁]
  exact FiniteElement.p1VertexHat_eq_zero_on_boundaryEdge_of_isInteriorVertex hF hv hb hx

/-- **Weak-curl integration by parts identity** (`paperV5.tex`, lines 415–418): at any interior
vertex `v` of a conformal planar triangulation `F`, for any piecewise-`C¹` velocity field `u`
continuous across shared interior edges,
`ROT u_v = -|C_v|⁻¹ ∑_{K, v ∈ K} ∫_K φ_{K,v} curl₂D(u_K)`. -/
theorem discreteNodalCurl_eq_neg_sum_integral_scalarCurl2D {ι : Type*} [Fintype ι]
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : FiniteElement.IsInteriorVertex F v)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hFU : SimplexSpline.triDomain F ⊆ U)
    {u : ι → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu : ∀ t, ContDiffOn ℝ 1 (u t) U)
    (hu_cont : ∀ t₁ t₂, t₁ ≠ t₂ → ∀ a b, s(a, b) ∈ SimplexSpline.triEdgeSet (F t₁) →
      s(a, b) ∈ SimplexSpline.triEdgeSet (F t₂) → ∀ x ∈ segment ℝ a b, u t₁ x = u t₂ x)
    (uBar : ι → EuclideanSpace ℝ (Fin 2))
    (huBar : ∀ t ∈ FiniteElement.incidentTriangles F v,
      uBar t = (FiniteElement.triArea (F t))⁻¹ • ∫ x in (F t).closedSimplex, u t x) :
    discreteNodalCurl F v uBar =
      -(nodalArea F v)⁻¹ *
        ∑ t ∈ FiniteElement.incidentTriangles F v,
          ∫ x in (F t).closedSimplex,
            FiniteElement.localVertexBaryCoord (F t) v x * TauCeti.PDE.scalarCurl2D (u t) x := by
  have hcell : ∀ t,
      ∫ x in (F t).closedSimplex,
        ⟪TauCeti.PDE.perpGrad2D (FiniteElement.localVertexBaryCoord (F t) v) x, u t x⟫_ℝ =
      (∑ i : Fin 3,
          (∫ s in (0 : ℝ)..1,
            FiniteElement.localVertexBaryCoord (F t) v
              (AffineMap.lineMap ((F t).points (i + 1)) ((F t).points (i + 2)) s) *
              ⟪u t (AffineMap.lineMap ((F t).points (i + 1)) ((F t).points (i + 2)) s),
                FiniteElement.oppositeTangentVec (F t) i⟫_ℝ)) -
        ∫ x in (F t).closedSimplex,
          FiniteElement.localVertexBaryCoord (F t) v x * TauCeti.PDE.scalarCurl2D (u t) x :=
    fun t ↦ by
      have hibp := FiniteElement.integral_inner_perpGrad2D_closedSimplex (F t) hU
        (fun _ hx ↦ hFU ((SimplexSpline.mem_triDomain_iff F).mpr ⟨t, hx⟩))
        (contDiff_localVertexBaryCoord (F t) v).contDiffOn (hu t)
      rw [hibp]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [lineMap_points_eq_edgeParam, oppositeTangentVec_eq_edgeLength_smul_edgeUnitTangent,
        inner_smul_right]
      ring
  have hzero_not_inc : ∀ t ∉ FiniteElement.incidentTriangles F v,
      ∫ x in (F t).closedSimplex,
        FiniteElement.localVertexBaryCoord (F t) v x * TauCeti.PDE.scalarCurl2D (u t) x = 0 :=
    fun t ht ↦ by
      have hv_not : v ∉ SimplexSpline.triVertexSet (F t) :=
        fun hmem ↦ ht ((FiniteElement.mem_incidentTriangles_iff F).mpr hmem)
      simp [FiniteElement.localVertexBaryCoord_of_notMem (F t) hv_not]
  have hbdry_sum :
      ∑ t : ι, ∑ i : Fin 3,
        (∫ s in (0 : ℝ)..1,
          FiniteElement.localVertexBaryCoord (F t) v
            (AffineMap.lineMap ((F t).points (i + 1)) ((F t).points (i + 2)) s) *
            ⟪u t (AffineMap.lineMap ((F t).points (i + 1)) ((F t).points (i + 2)) s),
              FiniteElement.oppositeTangentVec (F t) i⟫_ℝ) = 0 := by
    refine FiniteElement.sum_edgeIntegral_inner_tangent_eq_zero hF
      (fun t x ↦ FiniteElement.localVertexBaryCoord (F t) v x) u
      (localVertexBaryCoord_edge_cont hF v)
      (localVertexBaryCoord_bdry_zero hF hv)
      (fun t₁ t₂ hne a b he₁ he₂ x hx ↦ by
        rw [hu_cont t₁ t₂ hne a b he₁ he₂ x hx, ← inner_add_right,
          FiniteElement.edgeTangentVec_add_eq_zero_of_ne hF hne he₁ he₂, inner_zero_right])
  have hvol_sum :
      ∑ t ∈ FiniteElement.incidentTriangles F v,
        ∫ x in (F t).closedSimplex,
          ⟪TauCeti.PDE.perpGrad2D (FiniteElement.localVertexBaryCoord (F t) v) x, u t x⟫_ℝ =
      -∑ t ∈ FiniteElement.incidentTriangles F v,
        ∫ x in (F t).closedSimplex,
          FiniteElement.localVertexBaryCoord (F t) v x * TauCeti.PDE.scalarCurl2D (u t) x := by
    have hall :
        ∑ t : ι,
          ∫ x in (F t).closedSimplex,
            ⟪TauCeti.PDE.perpGrad2D (FiniteElement.localVertexBaryCoord (F t) v) x, u t x⟫_ℝ =
        ∑ t ∈ FiniteElement.incidentTriangles F v,
          ∫ x in (F t).closedSimplex,
            ⟪TauCeti.PDE.perpGrad2D (FiniteElement.localVertexBaryCoord (F t) v) x, u t x⟫_ℝ := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun t _ ht ↦ ?_).symm
      have hv_not : v ∉ SimplexSpline.triVertexSet (F t) :=
        fun hmem ↦ ht ((FiniteElement.mem_incidentTriangles_iff F).mpr hmem)
      simp [FiniteElement.localVertexBaryCoord_of_notMem (F t) hv_not]
    rw [← hall]
    simp_rw [hcell]
    rw [Finset.sum_sub_distrib, hbdry_sum, zero_sub,
      ← Finset.sum_subset (Finset.subset_univ _) fun t _ ht ↦ hzero_not_inc t ht]
  rw [discreteNodalCurl_eq_sum_integral F v u
    (fun t _ ↦ ((hu t).continuousOn.mono
      (fun _ hx ↦ hFU ((SimplexSpline.mem_triDomain_iff F).mpr ⟨t, hx⟩))).integrableOn_compact
        (F t).isCompact_closedSimplex)
    uBar huBar, hvol_sum]
  ring

/-! ### 2. Acoustic Nodal Curl Involution (Proposition `\ref{curl}` & Remark `\ref{rem:simplex}`) -/

/-- Semi-discrete Active Flux cell-average update for 2D linear acoustics (`paperV5.tex`,
`\eqref{average}`, lines 399 and 434):
`|K| dū_K/dt = -∑_{e ⊂ ∂K} (|e| ∫_0^1 p_K(γ_e(s)) ds) n_e`. -/
def IsSemiDiscreteAcousticCellUpdate {ι : Type*}
    (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (p : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (uBarDot : ι → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ t : ι, FiniteElement.triArea (F t) • uBarDot t =
    -∑ i : Fin 3,
      (FiniteElement.edgeLength (F t) i *
        ∫ s in (0 : ℝ)..1, p t (FiniteElement.edgeParam (F t) i s)) •
          FiniteElement.edgeOutwardNormal (F t) i

theorem isSemiDiscreteAcousticCellUpdate_def {ι : Type*}
    (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (p : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (uBarDot : ι → EuclideanSpace ℝ (Fin 2)) :
    IsSemiDiscreteAcousticCellUpdate F p uBarDot ↔
      ∀ t : ι, FiniteElement.triArea (F t) • uBarDot t =
        -∑ i : Fin 3,
          (FiniteElement.edgeLength (F t) i *
            ∫ s in (0 : ℝ)..1, p t (FiniteElement.edgeParam (F t) i s)) •
              FiniteElement.edgeOutwardNormal (F t) i :=
  Iff.rfl

private lemma inner_perpGrad2D_localVertexBaryCoord_gradient_eq_edge_fderiv
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2))
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hTU : T.closedSimplex ⊆ U)
    {p : EuclideanSpace ℝ (Fin 2) → ℝ} (hp : ContDiffOn ℝ 2 p U) :
    ∫ x in T.closedSimplex,
        ⟪TauCeti.PDE.perpGrad2D (FiniteElement.localVertexBaryCoord T v) x, gradient p x⟫_ℝ =
      ∑ i : Fin 3,
        ∫ s in (0 : ℝ)..1,
          FiniteElement.localVertexBaryCoord T v
            (AffineMap.lineMap (T.points (i + 1)) (T.points (i + 2)) s) *
            fderiv ℝ p (AffineMap.lineMap (T.points (i + 1)) (T.points (i + 2)) s)
              (FiniteElement.oppositeTangentVec T i) := by
  rw [FiniteElement.integral_inner_perpGrad2D_gradient_closedSimplex T hU hTU
    (contDiff_localVertexBaryCoord T v).contDiffOn hp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [lineMap_points_eq_edgeParam, oppositeTangentVec_eq_edgeLength_smul_edgeUnitTangent,
    map_smul, gradient, InnerProductSpace.toDual_symm_apply]
  simp only [smul_eq_mul]
  ring

/-- **Proposition 4.1 (`\ref{curl}`, algebraic rate invariance)**: at every interior vertex `v` of a
conformal planar triangulation `F`, if `uBarDot` satisfies the semi-discrete Active Flux acoustic
cell-average update for a continuous piecewise-`C²` pressure `p`, then the time rate of change of
`discreteNodalCurl F v` vanishes identically: `discreteNodalCurl F v uBarDot = 0`. -/
theorem discreteNodalCurl_rate_eq_zero {ι : Type*} [Fintype ι]
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : FiniteElement.IsInteriorVertex F v)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hFU : SimplexSpline.triDomain F ⊆ U)
    {p : ι → EuclideanSpace ℝ (Fin 2) → ℝ} (hp : ∀ t, ContDiffOn ℝ 2 (p t) U)
    (hp_cont : ∀ t₁ t₂, t₁ ≠ t₂ → ∀ a b, s(a, b) ∈ SimplexSpline.triEdgeSet (F t₁) →
      s(a, b) ∈ SimplexSpline.triEdgeSet (F t₂) → ∀ x ∈ segment ℝ a b, p t₁ x = p t₂ x)
    {uBarDot : ι → EuclideanSpace ℝ (Fin 2)}
    (hupd : IsSemiDiscreteAcousticCellUpdate F p uBarDot) :
    discreteNodalCurl F v uBarDot = 0 := by
  have hcell : ∀ t : ι,
      FiniteElement.triArea (F t) *
        ⟪TauCeti.PDE.perpGrad2D (FiniteElement.localVertexBaryCoord (F t) v) 0, uBarDot t⟫_ℝ =
      -∫ x in (F t).closedSimplex,
        ⟪TauCeti.PDE.perpGrad2D (FiniteElement.localVertexBaryCoord (F t) v) x,
          gradient (p t) x⟫_ℝ := fun t ↦ by
    have hTU : (F t).closedSimplex ⊆ U :=
      fun _ hx ↦ hFU ((SimplexSpline.mem_triDomain_iff F).mpr ⟨t, hx⟩)
    have hflux := triangle_boundary_normal_integral_eq_gradient (F t) hU hTU
      ((hp t).of_le one_le_two)
    have hupd_t : FiniteElement.triArea (F t) • uBarDot t =
        -∫ x in (F t).closedSimplex, gradient (p t) x := by
      rw [hupd t, hflux]
    have hconst : ∀ x,
        TauCeti.PDE.perpGrad2D (FiniteElement.localVertexBaryCoord (F t) v) 0 =
          TauCeti.PDE.perpGrad2D (FiniteElement.localVertexBaryCoord (F t) v) x := fun x ↦ by
      rw [perpGrad2D_localVertexBaryCoord_eq, perpGrad2D_localVertexBaryCoord_eq]
    have hgp_cont : ContinuousOn (gradient (p t)) (F t).closedSimplex := by
      let Jdual :=
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearMap
      refine Jdual.continuous.comp_continuousOn ?_
      exact (((hp t).of_le one_le_two).continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).mono
        hTU |>.congr fun x hx ↦ (fderivWithin_of_isOpen hU (hTU hx)).symm
    have hgp_int : IntegrableOn (gradient (p t)) (F t).closedSimplex :=
      hgp_cont.integrableOn_compact (F t).isCompact_closedSimplex
    let g := TauCeti.PDE.perpGrad2D (FiniteElement.localVertexBaryCoord (F t) v) 0
    have hcomm := (innerSL ℝ g).integral_comp_comm
      (μ := MeasureTheory.volume.restrict (F t).closedSimplex) hgp_int
    calc FiniteElement.triArea (F t) * ⟪g, uBarDot t⟫_ℝ
        = (innerSL ℝ g) (FiniteElement.triArea (F t) • uBarDot t) := by
            rw [innerSL_apply_apply, inner_smul_right]
      _ = (innerSL ℝ g) (-∫ x in (F t).closedSimplex, gradient (p t) x) := by rw [hupd_t]
      _ = -((innerSL ℝ g) (∫ x in (F t).closedSimplex, gradient (p t) x)) := map_neg _ _
      _ = -∫ x in (F t).closedSimplex, (innerSL ℝ g) (gradient (p t) x) := by rw [← hcomm]
      _ = -∫ x in (F t).closedSimplex,
            ⟪TauCeti.PDE.perpGrad2D (FiniteElement.localVertexBaryCoord (F t) v) x,
              gradient (p t) x⟫_ℝ := by
          congr 1
          refine setIntegral_congr_fun (F t).measurableSet_closedSimplex fun x _ ↦ ?_
          rw [← hconst x]
          rfl
  have hall :
      ∑ t ∈ FiniteElement.incidentTriangles F v,
        FiniteElement.triArea (F t) *
          ⟪TauCeti.PDE.perpGrad2D (FiniteElement.localVertexBaryCoord (F t) v) 0, uBarDot t⟫_ℝ =
      ∑ t : ι,
        FiniteElement.triArea (F t) *
          ⟪TauCeti.PDE.perpGrad2D (FiniteElement.localVertexBaryCoord (F t) v) 0, uBarDot t⟫_ℝ := by
    refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht ↦ ?_
    have hv_not : v ∉ SimplexSpline.triVertexSet (F t) :=
      fun hmem ↦ ht ((FiniteElement.mem_incidentTriangles_iff F).mpr hmem)
    simp [FiniteElement.localVertexBaryCoord_of_notMem (F t) hv_not]
  rw [discreteNodalCurl_def, hall]
  simp_rw [hcell, inner_perpGrad2D_localVertexBaryCoord_gradient_eq_edge_fderiv (F _) v hU
    (fun _ hx ↦ hFU ((SimplexSpline.mem_triDomain_iff F).mpr ⟨_, hx⟩)) (hp _)]
  rw [Finset.sum_neg_distrib,
    FiniteElement.sum_edgeIntegral_fderiv_tangent_eq_zero hF
      (fun t x ↦ FiniteElement.localVertexBaryCoord (F t) v x) p
      (localVertexBaryCoord_edge_cont hF v)
      (localVertexBaryCoord_bdry_zero hF hv)
      (fun t x hx ↦ ((hp t).contDiffAt (hU.mem_nhds
        (hFU ((SimplexSpline.mem_triDomain_iff F).mpr ⟨t, hx⟩)))).differentiableAt
          two_ne_zero)
      hp_cont,
    neg_zero, mul_zero]

/-- **Proposition 4.1 (`\ref{curl}`, `HasDerivAt` ODE time derivative)**: if `t ↦ uBar t k` has
derivative `uBarDot t k` solving the semi-discrete Active Flux acoustic update at time `t`, then
`d/dt (discreteNodalCurl F v (uBar t)) = 0` at every interior vertex `v`. -/
theorem hasDerivAt_discreteNodalCurl_zero {ι : Type*} [Fintype ι]
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : FiniteElement.IsInteriorVertex F v)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hFU : SimplexSpline.triDomain F ⊆ U)
    {p : ℝ → ι → EuclideanSpace ℝ (Fin 2) → ℝ}
    {uBar uBarDot : ℝ → ι → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hu_deriv : ∀ k ∈ FiniteElement.incidentTriangles F v,
      HasDerivAt (fun τ ↦ uBar τ k) (uBarDot t k) t)
    (hp : ∀ k, ContDiffOn ℝ 2 (p t k) U)
    (hp_cont : ∀ k₁ k₂, k₁ ≠ k₂ → ∀ a b, s(a, b) ∈ SimplexSpline.triEdgeSet (F k₁) →
      s(a, b) ∈ SimplexSpline.triEdgeSet (F k₂) → ∀ x ∈ segment ℝ a b, p t k₁ x = p t k₂ x)
    (hupd : IsSemiDiscreteAcousticCellUpdate F (p t) (uBarDot t)) :
    HasDerivAt (fun τ ↦ discreteNodalCurl F v (uBar τ)) 0 t := by
  have hterm : ∀ k ∈ FiniteElement.incidentTriangles F v,
      HasDerivAt (fun τ ↦ FiniteElement.triArea (F k) *
        ⟪TauCeti.PDE.perpGrad2D (FiniteElement.localVertexBaryCoord (F k) v) 0, uBar τ k⟫_ℝ)
        (FiniteElement.triArea (F k) *
          ⟪TauCeti.PDE.perpGrad2D (FiniteElement.localVertexBaryCoord (F k) v) 0,
            uBarDot t k⟫_ℝ) t := fun k hk ↦ by
    let g := TauCeti.PDE.perpGrad2D (FiniteElement.localVertexBaryCoord (F k) v) 0
    have h1 : HasDerivAt (fun τ ↦ (innerSL ℝ g) (uBar τ k)) ((innerSL ℝ g) (uBarDot t k)) t :=
      (innerSL ℝ g).hasFDerivAt.comp_hasDerivAt t (hu_deriv k hk)
    exact h1.const_mul (FiniteElement.triArea (F k))
  have hsum' : HasDerivAt (∑ k ∈ FiniteElement.incidentTriangles F v, fun τ ↦
      FiniteElement.triArea (F k) *
        ⟪TauCeti.PDE.perpGrad2D (FiniteElement.localVertexBaryCoord (F k) v) 0, uBar τ k⟫_ℝ)
      (∑ k ∈ FiniteElement.incidentTriangles F v,
        FiniteElement.triArea (F k) *
          ⟪TauCeti.PDE.perpGrad2D (FiniteElement.localVertexBaryCoord (F k) v) 0,
            uBarDot t k⟫_ℝ) t :=
    HasDerivAt.sum hterm
  have hsum : HasDerivAt (fun τ ↦ ∑ k ∈ FiniteElement.incidentTriangles F v,
      FiniteElement.triArea (F k) *
        ⟪TauCeti.PDE.perpGrad2D (FiniteElement.localVertexBaryCoord (F k) v) 0, uBar τ k⟫_ℝ)
      (∑ k ∈ FiniteElement.incidentTriangles F v,
        FiniteElement.triArea (F k) *
          ⟪TauCeti.PDE.perpGrad2D (FiniteElement.localVertexBaryCoord (F k) v) 0,
            uBarDot t k⟫_ℝ) t := by
    convert hsum' using 1
    ext τ; simp
  have htot := hsum.const_mul (nodalArea F v)⁻¹
  have hval : (nodalArea F v)⁻¹ *
      ∑ k ∈ FiniteElement.incidentTriangles F v,
        FiniteElement.triArea (F k) *
          ⟪TauCeti.PDE.perpGrad2D (FiniteElement.localVertexBaryCoord (F k) v) 0,
            uBarDot t k⟫_ℝ = 0 :=
    discreteNodalCurl_rate_eq_zero hF hv hU hFU hp hp_cont hupd
  rwa [hval] at htot

/-- **Proposition 4.1 (`\ref{curl}`, exact time invariance over `[t₀, t₁]`)**: along any
differentiable semi-discrete Active Flux acoustic trajectory on `[t₀, t₁]`, the discrete nodal curl
`discreteNodalCurl F v` at every interior vertex `v` is constant in time. -/
theorem discreteNodalCurl_const {ι : Type*} [Fintype ι]
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : FiniteElement.IsInteriorVertex F v)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hFU : SimplexSpline.triDomain F ⊆ U)
    {p : ℝ → ι → EuclideanSpace ℝ (Fin 2) → ℝ}
    {uBar uBarDot : ℝ → ι → EuclideanSpace ℝ (Fin 2)}
    {t₀ t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁)
    (hu_deriv : ∀ t ∈ Set.Icc t₀ t₁, ∀ k ∈ FiniteElement.incidentTriangles F v,
      HasDerivAt (fun τ ↦ uBar τ k) (uBarDot t k) t)
    (hp : ∀ t ∈ Set.Icc t₀ t₁, ∀ k, ContDiffOn ℝ 2 (p t k) U)
    (hp_cont : ∀ t ∈ Set.Icc t₀ t₁, ∀ k₁ k₂, k₁ ≠ k₂ →
      ∀ a b, s(a, b) ∈ SimplexSpline.triEdgeSet (F k₁) →
        s(a, b) ∈ SimplexSpline.triEdgeSet (F k₂) → ∀ x ∈ segment ℝ a b, p t k₁ x = p t k₂ x)
    (hupd : ∀ t ∈ Set.Icc t₀ t₁, IsSemiDiscreteAcousticCellUpdate F (p t) (uBarDot t)) :
    discreteNodalCurl F v (uBar t₁) = discreteNodalCurl F v (uBar t₀) := by
  by_cases heq : t₀ = t₁
  · subst heq; rfl
  have ht_lt : t₀ < t₁ := lt_of_le_of_ne ht₀₁ heq
  have hd : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt (fun τ ↦ discreteNodalCurl F v (uBar τ)) 0 t :=
    fun t ht ↦ hasDerivAt_discreteNodalCurl_zero hF hv hU hFU (hu_deriv t ht) (hp t ht)
      (hp_cont t ht) (hupd t ht)
  refine (convex_Icc t₀ t₁).is_const_of_fderivWithin_eq_zero
    (f := fun τ ↦ discreteNodalCurl F v (uBar τ))
    (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ ?_) (right_mem_Icc.mpr ht₀₁) (left_mem_Icc.mpr ht₀₁)
  rw [(hd t ht).differentiableAt.fderivWithin (uniqueDiffOn_Icc ht_lt t ht),
    (hd t ht).hasFDerivAt.fderiv]
  simp

/-- **Remark 4.2 (`\ref{rem:simplex}`, boundary-vertex non-preservation)**: on the conformal
4-triangle mesh `FiniteElement.unitSquareFourTriangulation`, at the boundary vertex `(0, 0)`, a
linear pressure field `p(x, y) = x` produces a semi-discrete Active Flux acoustic update whose
discrete nodal curl rate at `(0, 0)` is nonzero. -/
theorem exists_boundaryVertex_discreteNodalCurl_rate_ne_zero :
    ∃ (p : Fin 4 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (uBarDot : Fin 4 → EuclideanSpace ℝ (Fin 2)),
      (∀ t, ContDiff ℝ 2 (p t)) ∧
      (∀ t₁ t₂ x, p t₁ x = p t₂ x) ∧
      IsSemiDiscreteAcousticCellUpdate FiniteElement.unitSquareFourTriangulation p uBarDot ∧
      discreteNodalCurl FiniteElement.unitSquareFourTriangulation
        (WithLp.toLp 2 ![0, 0]) uBarDot ≠ 0 := by
  let p : Fin 4 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ x 0
  let uBarDot : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ -EuclideanSpace.single 0 1
  have hp_smooth : ∀ t, ContDiff ℝ 2 (p t) := fun _ ↦
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have hp_grad : ∀ t x, gradient (p t) x = EuclideanSpace.single 0 1 := fun t x ↦ by
    apply ext_inner_right ℝ; intro w
    have hf : HasFDerivAt (p t)
        (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    rw [gradient, InnerProductSpace.toDual_symm_apply, hf.fderiv]
    change w 0 = ⟪EuclideanSpace.single 0 1, w⟫_ℝ
    rw [EuclideanSpace.inner_single_left]
    simp
  have hupd : IsSemiDiscreteAcousticCellUpdate
      FiniteElement.unitSquareFourTriangulation p uBarDot := fun t ↦ by
      rw [triangle_boundary_normal_integral_eq_gradient
        (FiniteElement.unitSquareFourTriangulation t) isOpen_univ (Set.subset_univ _)
        ((hp_smooth t).contDiffOn.of_le one_le_two)]
      simp_rw [hp_grad]
      rw [MeasureTheory.integral_const, Measure.real, Measure.restrict_apply_univ,
        FiniteElement.triArea_def, Measure.real, smul_neg]
  refine ⟨p, uBarDot, hp_smooth, fun _ _ _ ↦ rfl, hupd, ?_⟩
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  have hnodal_pos : 0 < nodalArea FiniteElement.unitSquareFourTriangulation v₀ :=
    nodalArea_pos_of_nonempty ⟨0, (FiniteElement.mem_incidentTriangles_iff _).mpr
      (by simp [v₀, FiniteElement.unitSquareFourTriangulation_points,
        FiniteElement.unitSquareCrossPts_def])⟩
  have hterm_neg : ∀ t ∈ FiniteElement.incidentTriangles
      FiniteElement.unitSquareFourTriangulation v₀,
      FiniteElement.triArea (FiniteElement.unitSquareFourTriangulation t) *
        ⟪TauCeti.PDE.perpGrad2D
          (FiniteElement.localVertexBaryCoord (FiniteElement.unitSquareFourTriangulation t) v₀) 0,
          uBarDot t⟫_ℝ < 0 := by
    intro t ht
    refine mul_neg_of_pos_of_neg (FiniteElement.triArea_pos _) ?_
    have hv_mem := (FiniteElement.mem_incidentTriangles_iff _).mp ht
    rw [perpGrad2D_localVertexBaryCoord_eq]
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by fin_cases t <;> simp) with
      rfl | rfl | rfl | rfl
    · have hpt0 : (FiniteElement.unitSquareFourTriangulation 0).points 0 = v₀ := rfl
      rw [← hpt0, FiniteElement.localVertexBaryCoord_points]
      have hgrad := FiniteElement.affineGrad_barycentricCoord_eq
        (FiniteElement.unitSquareFourTriangulation 0) 0
      have hpos : (FiniteElement.unitSquareFourTriangulation 0).IsPositivelyOriented := by
        rw [← FiniteElement.triSignedArea_pos_iff, FiniteElement.triSignedArea_eq_coords]
        simp [FiniteElement.unitSquareFourTriangulation_points,
          FiniteElement.unitSquareCrossPts_def, FiniteElement.unitSquareCenter_def]
      rw [hgrad, map_smul, FiniteElement.rotQuarterFinTwoₗᵢ_edgeOutwardNormal,
        FiniteElement.edgeUnitTangent_eq_of_isPositivelyOriented hpos 0,
        smul_smul, neg_mul, div_mul_eq_mul_div,
        mul_inv_cancel₀ (FiniteElement.edgeLength_ne_zero _ 0),
        FiniteElement.edgeStart_zero, FiniteElement.edgeEnd_zero,
        inner_smul_left, conj_trivial]
      have hinner0 :
          ⟪(FiniteElement.unitSquareFourTriangulation 0).points 2 -
            (FiniteElement.unitSquareFourTriangulation 0).points 1, uBarDot 0⟫_ℝ = 1 / 2 := by
        simp [uBarDot, FiniteElement.unitSquareFourTriangulation_points,
          FiniteElement.unitSquareCrossPts_def, FiniteElement.unitSquareCenter_def,
          PiLp.inner_apply]
        norm_num
      rw [hinner0]
      refine mul_neg_of_neg_of_pos ?_ (by norm_num)
      exact neg_lt_zero.mpr (one_div_pos.mpr
        (mul_pos two_pos (FiniteElement.triArea_pos _)))
    · exfalso
      simp [v₀, FiniteElement.unitSquareFourTriangulation_points,
        FiniteElement.unitSquareCrossPts_def, FiniteElement.unitSquareCenter_def] at hv_mem
    · exfalso
      simp [v₀, FiniteElement.unitSquareFourTriangulation_points,
        FiniteElement.unitSquareCrossPts_def, FiniteElement.unitSquareCenter_def] at hv_mem
    · have hpt1 : (FiniteElement.unitSquareFourTriangulation 3).points 1 = v₀ := rfl
      rw [← hpt1, FiniteElement.localVertexBaryCoord_points]
      have hgrad := FiniteElement.affineGrad_barycentricCoord_eq
        (FiniteElement.unitSquareFourTriangulation 3) 1
      have hpos : (FiniteElement.unitSquareFourTriangulation 3).IsPositivelyOriented := by
        rw [← FiniteElement.triSignedArea_pos_iff, FiniteElement.triSignedArea_eq_coords]
        simp [FiniteElement.unitSquareFourTriangulation_points,
          FiniteElement.unitSquareCrossPts_def, FiniteElement.unitSquareCenter_def]
      rw [hgrad, map_smul, FiniteElement.rotQuarterFinTwoₗᵢ_edgeOutwardNormal,
        FiniteElement.edgeUnitTangent_eq_of_isPositivelyOriented hpos 1,
        smul_smul, neg_mul, div_mul_eq_mul_div,
        mul_inv_cancel₀ (FiniteElement.edgeLength_ne_zero _ 1),
        FiniteElement.edgeStart_one, FiniteElement.edgeEnd_one,
        inner_smul_left, conj_trivial]
      have hinner3 :
          ⟪(FiniteElement.unitSquareFourTriangulation 3).points 0 -
            (FiniteElement.unitSquareFourTriangulation 3).points 2, uBarDot 3⟫_ℝ = 1 / 2 := by
        simp [uBarDot, FiniteElement.unitSquareFourTriangulation_points,
          FiniteElement.unitSquareCrossPts_def, FiniteElement.unitSquareCenter_def,
          PiLp.inner_apply]
      rw [hinner3]
      refine mul_neg_of_neg_of_pos ?_ (by norm_num)
      exact neg_lt_zero.mpr (one_div_pos.mpr
        (mul_pos two_pos (FiniteElement.triArea_pos _)))
  rw [discreteNodalCurl_def]
  exact mul_ne_zero (inv_ne_zero hnodal_pos.ne')
    (Finset.sum_neg hterm_neg ⟨0, (FiniteElement.mem_incidentTriangles_iff _).mpr
      (by simp [v₀, FiniteElement.unitSquareFourTriangulation_points,
        FiniteElement.unitSquareCrossPts_def])⟩).ne

end NodalCurl

/-! ### 3. Maxwell Nodal Divergence Involution (`\eqref{div discret}` & Proposition `\ref{div}`) -/

section NodalDiv

/-- Low-order (`k ≤ 2`) discrete nodal divergence `DIV B_v` at vertex `v` of a planar triangulation
`F` given cell-average magnetic fields `BBar : ι → ℝ²` (`paperV5.tex`, `\eqref{div discret}`,
lines 552–557):
`DIV B_v = |C_v|⁻¹ ∑_{K, v ∈ K} |K| ⟪∇ φ_{K,v}, BBar_K⟫`. -/
noncomputable def discreteNodalDiv {ι : Type*} [Fintype ι]
    (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2))
    (BBar : ι → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (nodalArea F v)⁻¹ *
    ∑ t ∈ FiniteElement.incidentTriangles F v,
      FiniteElement.triArea (F t) *
        ⟪gradient (FiniteElement.localVertexBaryCoord (F t) v) 0, BBar t⟫_ℝ

theorem discreteNodalDiv_def {ι : Type*} [Fintype ι]
    (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2))
    (BBar : ι → EuclideanSpace ℝ (Fin 2)) :
    discreteNodalDiv F v BBar =
      (nodalArea F v)⁻¹ *
        ∑ t ∈ FiniteElement.incidentTriangles F v,
          FiniteElement.triArea (F t) *
            ⟪gradient (FiniteElement.localVertexBaryCoord (F t) v) 0, BBar t⟫_ℝ :=
  rfl

/-- **Cell-volume integral form of `discreteNodalDiv`** (`paperV5.tex`, lines 555–557): when
`BBar t = |K_t|⁻¹ ∫_{K_t} B_t`, `DIV B_v = |C_v|⁻¹ ∑_{K, v ∈ K} ∫_K ⟪∇ φ_{K,v}, B_K⟫`. -/
theorem discreteNodalDiv_eq_sum_integral {ι : Type*} [Fintype ι]
    (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2))
    (B : ι → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hB : ∀ t ∈ FiniteElement.incidentTriangles F v, IntegrableOn (B t) (F t).closedSimplex)
    (BBar : ι → EuclideanSpace ℝ (Fin 2))
    (hBBar : ∀ t ∈ FiniteElement.incidentTriangles F v,
      BBar t = (FiniteElement.triArea (F t))⁻¹ • ∫ x in (F t).closedSimplex, B t x) :
    discreteNodalDiv F v BBar =
      (nodalArea F v)⁻¹ *
        ∑ t ∈ FiniteElement.incidentTriangles F v,
          ∫ x in (F t).closedSimplex,
            ⟪gradient (FiniteElement.localVertexBaryCoord (F t) v) x, B t x⟫_ℝ := by
  rw [discreteNodalDiv_def]
  congr 1
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  let g := gradient (FiniteElement.localVertexBaryCoord (F t) v) 0
  have hconst : ∀ x,
      ⟪gradient (FiniteElement.localVertexBaryCoord (F t) v) x, B t x⟫_ℝ =
        (innerSL ℝ g) (B t x) := fun x ↦ by
    rw [gradient_localVertexBaryCoord_eq, ← gradient_localVertexBaryCoord_eq (F t) v 0]
    rfl
  simp_rw [hconst]
  have hcomm := (innerSL ℝ g).integral_comp_comm
    (μ := MeasureTheory.volume.restrict (F t).closedSimplex) (hB t ht)
  change FiniteElement.triArea (F t) * (innerSL ℝ g) (BBar t) = _
  rw [hcomm, hBBar t ht, innerSL_apply_apply, innerSL_apply_apply, inner_smul_right,
    mul_inv_cancel_left₀ (FiniteElement.triArea_ne_zero (F t))]

/-- **Weak-divergence integration by parts identity** (`paperV5.tex`, lines 555–557): at any
interior vertex `v` of a conformal planar triangulation `F`, for any piecewise-`C¹` magnetic field
`B` continuous across shared interior edges,
`DIV B_v = -|C_v|⁻¹ ∑_{K, v ∈ K} ∫_K φ_{K,v} div(B_K)`. -/
theorem discreteNodalDiv_eq_neg_sum_integral_div {ι : Type*} [Fintype ι]
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : FiniteElement.IsInteriorVertex F v)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hFU : SimplexSpline.triDomain F ⊆ U)
    {B : ι → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hB : ∀ t, ContDiffOn ℝ 1 (B t) U)
    (hB_cont : ∀ t₁ t₂, t₁ ≠ t₂ → ∀ a b, s(a, b) ∈ SimplexSpline.triEdgeSet (F t₁) →
      s(a, b) ∈ SimplexSpline.triEdgeSet (F t₂) → ∀ x ∈ segment ℝ a b, B t₁ x = B t₂ x)
    (BBar : ι → EuclideanSpace ℝ (Fin 2))
    (hBBar : ∀ t ∈ FiniteElement.incidentTriangles F v,
      BBar t = (FiniteElement.triArea (F t))⁻¹ • ∫ x in (F t).closedSimplex, B t x) :
    discreteNodalDiv F v BBar =
      -(nodalArea F v)⁻¹ *
        ∑ t ∈ FiniteElement.incidentTriangles F v,
          ∫ x in (F t).closedSimplex,
            FiniteElement.localVertexBaryCoord (F t) v x * TauCeti.PDE.pointwiseDiv (B t) x := by
  have hcell : ∀ t,
      ∫ x in (F t).closedSimplex,
        ⟪gradient (FiniteElement.localVertexBaryCoord (F t) v) x, B t x⟫_ℝ =
      (∑ i : Fin 3,
          (∫ s in (0 : ℝ)..1,
            FiniteElement.localVertexBaryCoord (F t) v
              (AffineMap.lineMap ((F t).points (i + 1)) ((F t).points (i + 2)) s) *
              ⟪B t (AffineMap.lineMap ((F t).points (i + 1)) ((F t).points (i + 2)) s),
                FiniteElement.oppositeOutwardNormalVec (F t) i⟫_ℝ)) -
        ∫ x in (F t).closedSimplex,
          FiniteElement.localVertexBaryCoord (F t) v x * TauCeti.PDE.pointwiseDiv (B t) x :=
    fun t ↦ by
      have hibp := FiniteElement.integral_inner_gradient_closedSimplex (F t) hU
        (fun _ hx ↦ hFU ((SimplexSpline.mem_triDomain_iff F).mpr ⟨t, hx⟩))
        (contDiff_localVertexBaryCoord (F t) v).contDiffOn (hB t)
      rw [hibp]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [lineMap_points_eq_edgeParam,
        oppositeOutwardNormalVec_eq_edgeLength_smul_edgeOutwardNormal, inner_smul_right]
      ring
  have hzero_not_inc : ∀ t ∉ FiniteElement.incidentTriangles F v,
      ∫ x in (F t).closedSimplex,
        FiniteElement.localVertexBaryCoord (F t) v x * TauCeti.PDE.pointwiseDiv (B t) x = 0 :=
    fun t ht ↦ by
      have hv_not : v ∉ SimplexSpline.triVertexSet (F t) :=
        fun hmem ↦ ht ((FiniteElement.mem_incidentTriangles_iff F).mpr hmem)
      simp [FiniteElement.localVertexBaryCoord_of_notMem (F t) hv_not]
  have hbdry_sum :
      ∑ t : ι, ∑ i : Fin 3,
        (∫ s in (0 : ℝ)..1,
          FiniteElement.localVertexBaryCoord (F t) v
            (AffineMap.lineMap ((F t).points (i + 1)) ((F t).points (i + 2)) s) *
            ⟪B t (AffineMap.lineMap ((F t).points (i + 1)) ((F t).points (i + 2)) s),
              FiniteElement.oppositeOutwardNormalVec (F t) i⟫_ℝ) = 0 := by
    refine FiniteElement.sum_edgeIntegral_inner_outwardNormal_eq_zero hF
      (fun t x ↦ FiniteElement.localVertexBaryCoord (F t) v x) B
      (localVertexBaryCoord_edge_cont hF v)
      (localVertexBaryCoord_bdry_zero hF hv)
      (fun t₁ t₂ hne a b he₁ he₂ x hx ↦ by
        rw [hB_cont t₁ t₂ hne a b he₁ he₂ x hx, ← inner_add_right,
          FiniteElement.edgeOutwardNormalVec_add_eq_zero_of_ne hF hne he₁ he₂, inner_zero_right])
  have hvol_sum :
      ∑ t ∈ FiniteElement.incidentTriangles F v,
        ∫ x in (F t).closedSimplex,
          ⟪gradient (FiniteElement.localVertexBaryCoord (F t) v) x, B t x⟫_ℝ =
      -∑ t ∈ FiniteElement.incidentTriangles F v,
        ∫ x in (F t).closedSimplex,
          FiniteElement.localVertexBaryCoord (F t) v x * TauCeti.PDE.pointwiseDiv (B t) x := by
    have hall :
        ∑ t : ι,
          ∫ x in (F t).closedSimplex,
            ⟪gradient (FiniteElement.localVertexBaryCoord (F t) v) x, B t x⟫_ℝ =
        ∑ t ∈ FiniteElement.incidentTriangles F v,
          ∫ x in (F t).closedSimplex,
            ⟪gradient (FiniteElement.localVertexBaryCoord (F t) v) x, B t x⟫_ℝ := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun t _ ht ↦ ?_).symm
      have hv_not : v ∉ SimplexSpline.triVertexSet (F t) :=
        fun hmem ↦ ht ((FiniteElement.mem_incidentTriangles_iff F).mpr hmem)
      simp [FiniteElement.localVertexBaryCoord_of_notMem (F t) hv_not]
    rw [← hall]
    simp_rw [hcell]
    rw [Finset.sum_sub_distrib, hbdry_sum, zero_sub,
      ← Finset.sum_subset (Finset.subset_univ _) fun t _ ht ↦ hzero_not_inc t ht]
  rw [discreteNodalDiv_eq_sum_integral F v B
    (fun t _ ↦ ((hB t).continuousOn.mono
      (fun _ hx ↦ hFU ((SimplexSpline.mem_triDomain_iff F).mpr ⟨t, hx⟩))).integrableOn_compact
        (F t).isCompact_closedSimplex)
    BBar hBBar, hvol_sum]
  ring

/-- Semi-discrete Active Flux cell-average update for 2D Maxwell equations (`paperV5.tex`,
`\eqref{average}`, line 548):
`|K| dB̄_K/dt = -∑_{e ⊂ ∂K} (|e| ∫_0^1 E_K(γ_e(s)) ds) curl2D(n_e)`. -/
def IsSemiDiscreteMaxwellCellUpdate {ι : Type*}
    (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (E : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (BBarDot : ι → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ t : ι, FiniteElement.triArea (F t) • BBarDot t =
    -∑ i : Fin 3,
      (FiniteElement.edgeLength (F t) i *
        ∫ s in (0 : ℝ)..1, E t (FiniteElement.edgeParam (F t) i s)) •
          EuclideanSpace.curl2Dₗᵢ (FiniteElement.edgeOutwardNormal (F t) i)

theorem isSemiDiscreteMaxwellCellUpdate_def {ι : Type*}
    (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (E : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (BBarDot : ι → EuclideanSpace ℝ (Fin 2)) :
    IsSemiDiscreteMaxwellCellUpdate F E BBarDot ↔
      ∀ t : ι, FiniteElement.triArea (F t) • BBarDot t =
        -∑ i : Fin 3,
          (FiniteElement.edgeLength (F t) i *
            ∫ s in (0 : ℝ)..1, E t (FiniteElement.edgeParam (F t) i s)) •
              EuclideanSpace.curl2Dₗᵢ (FiniteElement.edgeOutwardNormal (F t) i) :=
  Iff.rfl

private lemma inner_gradient_localVertexBaryCoord_scalarCurlOp_eq_edge_fderiv
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2))
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hTU : T.closedSimplex ⊆ U)
    {E : EuclideanSpace ℝ (Fin 2) → ℝ} (hE : ContDiffOn ℝ 2 E U) :
    ∫ x in T.closedSimplex,
        ⟪gradient (FiniteElement.localVertexBaryCoord T v) x, scalarCurlOp E x⟫_ℝ =
      ∑ i : Fin 3,
        ∫ s in (0 : ℝ)..1,
          FiniteElement.localVertexBaryCoord T v
            (AffineMap.lineMap (T.points (i + 1)) (T.points (i + 2)) s) *
            fderiv ℝ E (AffineMap.lineMap (T.points (i + 1)) (T.points (i + 2)) s)
              (FiniteElement.oppositeTangentVec T i) := by
  have hrel : ∀ x,
      ⟪gradient (FiniteElement.localVertexBaryCoord T v) x, scalarCurlOp E x⟫_ℝ =
        ⟪TauCeti.PDE.perpGrad2D (FiniteElement.localVertexBaryCoord T v) x, gradient E x⟫_ℝ :=
    fun x ↦ by
      rw [TauCeti.PDE.perpGrad2D_def, scalarCurlOp_def, PiLp.inner_apply, PiLp.inner_apply,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial, EuclideanSpace.curl2Dₗᵢ_apply_zero,
        EuclideanSpace.curl2Dₗᵢ_apply_one, EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_zero,
        EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_one]
      ring
  simp_rw [hrel]
  exact inner_perpGrad2D_localVertexBaryCoord_gradient_eq_edge_fderiv T v hU hTU hE

/-- **Proposition 4.4 (`\ref{div}`, algebraic rate invariance)**: at every interior vertex `v` of a
conformal planar triangulation `F`, if `BBarDot` satisfies the semi-discrete Active Flux Maxwell
cell-average update for a continuous piecewise-`C²` electric field `E`, then the time rate of change
of `discreteNodalDiv F v` vanishes identically: `discreteNodalDiv F v BBarDot = 0`. -/
theorem discreteNodalDiv_rate_eq_zero {ι : Type*} [Fintype ι]
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : FiniteElement.IsInteriorVertex F v)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hFU : SimplexSpline.triDomain F ⊆ U)
    {E : ι → EuclideanSpace ℝ (Fin 2) → ℝ} (hE : ∀ t, ContDiffOn ℝ 2 (E t) U)
    (hE_cont : ∀ t₁ t₂, t₁ ≠ t₂ → ∀ a b, s(a, b) ∈ SimplexSpline.triEdgeSet (F t₁) →
      s(a, b) ∈ SimplexSpline.triEdgeSet (F t₂) → ∀ x ∈ segment ℝ a b, E t₁ x = E t₂ x)
    {BBarDot : ι → EuclideanSpace ℝ (Fin 2)}
    (hupd : IsSemiDiscreteMaxwellCellUpdate F E BBarDot) :
    discreteNodalDiv F v BBarDot = 0 := by
  have hcell : ∀ t : ι,
      FiniteElement.triArea (F t) *
        ⟪gradient (FiniteElement.localVertexBaryCoord (F t) v) 0, BBarDot t⟫_ℝ =
      -∫ x in (F t).closedSimplex,
        ⟪gradient (FiniteElement.localVertexBaryCoord (F t) v) x, scalarCurlOp (E t) x⟫_ℝ :=
    fun t ↦ by
      have hTU : (F t).closedSimplex ⊆ U :=
        fun _ hx ↦ hFU ((SimplexSpline.mem_triDomain_iff F).mpr ⟨t, hx⟩)
      have hflux := triangle_boundary_curl_normal_integral_eq_scalarCurlOp (F t) hU hTU
        ((hE t).of_le one_le_two)
      have hupd_t : FiniteElement.triArea (F t) • BBarDot t =
          -∫ x in (F t).closedSimplex, scalarCurlOp (E t) x := by
        rw [hupd t, hflux]
      have hconst : ∀ x,
          gradient (FiniteElement.localVertexBaryCoord (F t) v) 0 =
            gradient (FiniteElement.localVertexBaryCoord (F t) v) x := fun x ↦ by
        rw [gradient_localVertexBaryCoord_eq, gradient_localVertexBaryCoord_eq]
      have hcurl_cont : ContinuousOn (scalarCurlOp (E t)) (F t).closedSimplex := by
        refine EuclideanSpace.curl2Dₗᵢ.continuous.comp_continuousOn ?_
        let Jdual :=
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearMap
        refine Jdual.continuous.comp_continuousOn ?_
        exact (((hE t).of_le one_le_two).continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).mono
          hTU |>.congr fun x hx ↦ (fderivWithin_of_isOpen hU (hTU hx)).symm
      have hcurl_int : IntegrableOn (scalarCurlOp (E t)) (F t).closedSimplex :=
        hcurl_cont.integrableOn_compact (F t).isCompact_closedSimplex
      let g := gradient (FiniteElement.localVertexBaryCoord (F t) v) 0
      have hcomm := (innerSL ℝ g).integral_comp_comm
        (μ := MeasureTheory.volume.restrict (F t).closedSimplex) hcurl_int
      calc FiniteElement.triArea (F t) * ⟪g, BBarDot t⟫_ℝ
          = (innerSL ℝ g) (FiniteElement.triArea (F t) • BBarDot t) := by
              rw [innerSL_apply_apply, inner_smul_right]
        _ = (innerSL ℝ g) (-∫ x in (F t).closedSimplex, scalarCurlOp (E t) x) := by rw [hupd_t]
        _ = -((innerSL ℝ g) (∫ x in (F t).closedSimplex, scalarCurlOp (E t) x)) := map_neg _ _
        _ = -∫ x in (F t).closedSimplex, (innerSL ℝ g) (scalarCurlOp (E t) x) := by rw [← hcomm]
        _ = -∫ x in (F t).closedSimplex,
              ⟪gradient (FiniteElement.localVertexBaryCoord (F t) v) x,
                scalarCurlOp (E t) x⟫_ℝ := by
            congr 1
            refine setIntegral_congr_fun (F t).measurableSet_closedSimplex fun x _ ↦ ?_
            rw [← hconst x]
            rfl
  have hall :
      ∑ t ∈ FiniteElement.incidentTriangles F v,
        FiniteElement.triArea (F t) *
          ⟪gradient (FiniteElement.localVertexBaryCoord (F t) v) 0, BBarDot t⟫_ℝ =
      ∑ t : ι,
        FiniteElement.triArea (F t) *
          ⟪gradient (FiniteElement.localVertexBaryCoord (F t) v) 0, BBarDot t⟫_ℝ := by
    refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht ↦ ?_
    have hv_not : v ∉ SimplexSpline.triVertexSet (F t) :=
      fun hmem ↦ ht ((FiniteElement.mem_incidentTriangles_iff F).mpr hmem)
    simp [FiniteElement.localVertexBaryCoord_of_notMem (F t) hv_not]
  rw [discreteNodalDiv_def, hall]
  simp_rw [hcell,
    inner_gradient_localVertexBaryCoord_scalarCurlOp_eq_edge_fderiv (F _) v hU
      (fun _ hx ↦ hFU ((SimplexSpline.mem_triDomain_iff F).mpr ⟨_, hx⟩)) (hE _)]
  rw [Finset.sum_neg_distrib,
    FiniteElement.sum_edgeIntegral_fderiv_tangent_eq_zero hF
      (fun t x ↦ FiniteElement.localVertexBaryCoord (F t) v x) E
      (localVertexBaryCoord_edge_cont hF v)
      (localVertexBaryCoord_bdry_zero hF hv)
      (fun t x hx ↦ ((hE t).contDiffAt (hU.mem_nhds
        (hFU ((SimplexSpline.mem_triDomain_iff F).mpr ⟨t, hx⟩)))).differentiableAt
          two_ne_zero)
      hE_cont,
    neg_zero, mul_zero]

/-- **Proposition 4.4 (`\ref{div}`, `HasDerivAt` ODE time derivative)**: if `t ↦ BBar t k` has
derivative `BBarDot t k` solving the semi-discrete Active Flux Maxwell update at time `t`, then
`d/dt (discreteNodalDiv F v (BBar t)) = 0` at every interior vertex `v`. -/
theorem hasDerivAt_discreteNodalDiv_zero {ι : Type*} [Fintype ι]
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : FiniteElement.IsInteriorVertex F v)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hFU : SimplexSpline.triDomain F ⊆ U)
    {E : ℝ → ι → EuclideanSpace ℝ (Fin 2) → ℝ}
    {BBar BBarDot : ℝ → ι → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hB_deriv : ∀ k ∈ FiniteElement.incidentTriangles F v,
      HasDerivAt (fun τ ↦ BBar τ k) (BBarDot t k) t)
    (hE : ∀ k, ContDiffOn ℝ 2 (E t k) U)
    (hE_cont : ∀ k₁ k₂, k₁ ≠ k₂ → ∀ a b, s(a, b) ∈ SimplexSpline.triEdgeSet (F k₁) →
      s(a, b) ∈ SimplexSpline.triEdgeSet (F k₂) → ∀ x ∈ segment ℝ a b, E t k₁ x = E t k₂ x)
    (hupd : IsSemiDiscreteMaxwellCellUpdate F (E t) (BBarDot t)) :
    HasDerivAt (fun τ ↦ discreteNodalDiv F v (BBar τ)) 0 t := by
  have hterm : ∀ k ∈ FiniteElement.incidentTriangles F v,
      HasDerivAt (fun τ ↦ FiniteElement.triArea (F k) *
        ⟪gradient (FiniteElement.localVertexBaryCoord (F k) v) 0, BBar τ k⟫_ℝ)
        (FiniteElement.triArea (F k) *
          ⟪gradient (FiniteElement.localVertexBaryCoord (F k) v) 0, BBarDot t k⟫_ℝ) t :=
    fun k hk ↦ by
      let g := gradient (FiniteElement.localVertexBaryCoord (F k) v) 0
      have h1 : HasDerivAt (fun τ ↦ (innerSL ℝ g) (BBar τ k)) ((innerSL ℝ g) (BBarDot t k)) t :=
        (innerSL ℝ g).hasFDerivAt.comp_hasDerivAt t (hB_deriv k hk)
      exact h1.const_mul (FiniteElement.triArea (F k))
  have hsum' : HasDerivAt (∑ k ∈ FiniteElement.incidentTriangles F v, fun τ ↦
      FiniteElement.triArea (F k) *
        ⟪gradient (FiniteElement.localVertexBaryCoord (F k) v) 0, BBar τ k⟫_ℝ)
      (∑ k ∈ FiniteElement.incidentTriangles F v,
        FiniteElement.triArea (F k) *
          ⟪gradient (FiniteElement.localVertexBaryCoord (F k) v) 0, BBarDot t k⟫_ℝ) t :=
    HasDerivAt.sum hterm
  have hsum : HasDerivAt (fun τ ↦ ∑ k ∈ FiniteElement.incidentTriangles F v,
      FiniteElement.triArea (F k) *
        ⟪gradient (FiniteElement.localVertexBaryCoord (F k) v) 0, BBar τ k⟫_ℝ)
      (∑ k ∈ FiniteElement.incidentTriangles F v,
        FiniteElement.triArea (F k) *
          ⟪gradient (FiniteElement.localVertexBaryCoord (F k) v) 0, BBarDot t k⟫_ℝ) t := by
    convert hsum' using 1
    ext τ; simp
  have htot := hsum.const_mul (nodalArea F v)⁻¹
  have hval : (nodalArea F v)⁻¹ *
      ∑ k ∈ FiniteElement.incidentTriangles F v,
        FiniteElement.triArea (F k) *
          ⟪gradient (FiniteElement.localVertexBaryCoord (F k) v) 0, BBarDot t k⟫_ℝ = 0 :=
    discreteNodalDiv_rate_eq_zero hF hv hU hFU hE hE_cont hupd
  rwa [hval] at htot

/-- **Proposition 4.4 (`\ref{div}`, exact time invariance over `[t₀, t₁]`)**: along any
differentiable semi-discrete Active Flux Maxwell trajectory on `[t₀, t₁]`, the discrete nodal
divergence `discreteNodalDiv F v` at every interior vertex `v` is constant in time. -/
theorem discreteNodalDiv_const {ι : Type*} [Fintype ι]
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : FiniteElement.IsInteriorVertex F v)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hFU : SimplexSpline.triDomain F ⊆ U)
    {E : ℝ → ι → EuclideanSpace ℝ (Fin 2) → ℝ}
    {BBar BBarDot : ℝ → ι → EuclideanSpace ℝ (Fin 2)}
    {t₀ t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁)
    (hB_deriv : ∀ t ∈ Set.Icc t₀ t₁, ∀ k ∈ FiniteElement.incidentTriangles F v,
      HasDerivAt (fun τ ↦ BBar τ k) (BBarDot t k) t)
    (hE : ∀ t ∈ Set.Icc t₀ t₁, ∀ k, ContDiffOn ℝ 2 (E t k) U)
    (hE_cont : ∀ t ∈ Set.Icc t₀ t₁, ∀ k₁ k₂, k₁ ≠ k₂ →
      ∀ a b, s(a, b) ∈ SimplexSpline.triEdgeSet (F k₁) →
        s(a, b) ∈ SimplexSpline.triEdgeSet (F k₂) → ∀ x ∈ segment ℝ a b, E t k₁ x = E t k₂ x)
    (hupd : ∀ t ∈ Set.Icc t₀ t₁, IsSemiDiscreteMaxwellCellUpdate F (E t) (BBarDot t)) :
    discreteNodalDiv F v (BBar t₁) = discreteNodalDiv F v (BBar t₀) := by
  by_cases heq : t₀ = t₁
  · subst heq; rfl
  have ht_lt : t₀ < t₁ := lt_of_le_of_ne ht₀₁ heq
  have hd : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt (fun τ ↦ discreteNodalDiv F v (BBar τ)) 0 t :=
    fun t ht ↦ hasDerivAt_discreteNodalDiv_zero hF hv hU hFU (hB_deriv t ht) (hE t ht)
      (hE_cont t ht) (hupd t ht)
  refine (convex_Icc t₀ t₁).is_const_of_fderivWithin_eq_zero
    (f := fun τ ↦ discreteNodalDiv F v (BBar τ))
    (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ ?_) (right_mem_Icc.mpr ht₀₁) (left_mem_Icc.mpr ht₀₁)
  rw [(hd t ht).differentiableAt.fderivWithin (uniqueDiffOn_Icc ht_lt t ht),
    (hd t ht).hasFDerivAt.fderiv]
  simp

end NodalDiv

/-! ### 4. Analytical Stationary Test Solutions (`\eqref{eq:steady}` & `\eqref{maxwell:1}`) -/

section StationaryTests

/-- **Section 5.1.1 (`\eqref{eq:steady}`) stationary acoustic vortex**: for any `C²` streamfunction
`ψ` on an open set `U ⊆ ℝ²`, the velocity `u = curl ψ` (`scalarCurlOp ψ`) and zero pressure `p = 0`
satisfy the stationary 2D linear acoustic equations (`∂_t u = 0`, `∂_t p = 0`) at every `x ∈ U`. -/
theorem steadyAcousticVortex_is_stationary {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : ContDiffOn ℝ 2 ψ U)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ U) :
    (0 : EuclideanSpace ℝ (Fin 2)) + gradient (fun _ ↦ (0 : ℝ)) x = 0 ∧
      (0 : ℝ) + TauCeti.PDE.pointwiseDiv (scalarCurlOp ψ) x = 0 := by
  refine ⟨?_, ?_⟩
  · have hg : gradient (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) x = 0 := by
      apply ext_inner_right ℝ; intro w
      rw [gradient, InnerProductSpace.toDual_symm_apply, (hasFDerivAt_const (0 : ℝ) x).fderiv]
      simp
    rw [hg, add_zero]
  · rw [zero_add]
    exact pointwiseDiv_scalarCurlOp_eq_zero hU hψ hx

/-- **Section 5.2.1 (`\eqref{maxwell:1}`) stationary Maxwell state**: for any `C²` scalar potential
`ψ` on an open set `U ⊆ ℝ²`, the magnetic field `B = ∇ψ` and zero electric field `E = 0` satisfy
the stationary 2D Maxwell equations (`∂_t B = 0`, `∂_t E = 0`) at every `x ∈ U`. -/
theorem steadyMaxwell_is_stationary {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : ContDiffOn ℝ 2 ψ U)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ U) :
    (0 : EuclideanSpace ℝ (Fin 2)) + scalarCurlOp (fun _ ↦ (0 : ℝ)) x = 0 ∧
      (0 : ℝ) - TauCeti.PDE.scalarCurl2D (gradient ψ) x = 0 := by
  refine ⟨?_, ?_⟩
  · have hg : gradient (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) x = 0 := by
      apply ext_inner_right ℝ; intro w
      rw [gradient, InnerProductSpace.toDual_symm_apply, (hasFDerivAt_const (0 : ℝ) x).fderiv]
      simp
    rw [scalarCurlOp_def, hg, map_zero, add_zero]
  · rw [scalarCurl2D_gradient_eq_zero hU hψ hx, sub_zero]

end StationaryTests

end Papers.arxiv_2610_04349
