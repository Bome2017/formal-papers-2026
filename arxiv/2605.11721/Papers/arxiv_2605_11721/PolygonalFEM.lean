module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koya Sakakibara, "A stabilized dual-SAV
   parametric finite element framework for constrained planar geometric flows with mesh
   regularization", arXiv:2605.11721, https://arxiv.org/abs/2605.11721v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import PaperLib.Geometry.Polygon.Basic
public import PaperLib.Geometry.Polygon.SignedArea
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2605_11721.Defs

/-!
# Polygonal Curve Kinematics, Periodic P1 FEM Matrices, and Discrete $H^{-1}$ Operators

Polygonal curve geometry, diagnostic indicators, periodic $P^1$ mass/stiffness matrices,
Moore--Penrose discrete $H^{-1}$ metric matrices with rank-one completion, and hybrid normal
stabilizations (`arXiv:2605.11721v1`, Sections 6.1, 6.2, 7.1, and 7.4).

## Main declarations
* `polygonalEdgeTangent`, `polygonalTangentSum`, `IsRegularPolygonCurve`, `polygonalNodalTangent`,
  `polygonalNodalNormal`, `polygonalUpdate`, `polygonalEnclosedArea`, `meshQualityRatio`,
  `one_le_meshQualityRatio`, `meshQualityRatio_eq_one_iff_isEquilateral`, `relativeAreaError`,
  `relativeLengthError`, `geometricSAVGap`.
* `lumpedMassVec`, `lumpedMassMatrix`, `periodicDiffMatrix`, `stiffnessMatrix`,
  `stiffnessMatrix_mulVec_eq_zero_iff`, `discreteZeroMeanSubspace`, `discreteHMinusOneMatrix`,
  `dotProduct_discreteHMinusOneMatrix_pos`, `posDef_add_smul_vecMulVec_self`,
  `dotProduct_rankOneRegInv_eq_discreteHMinusOneMatrix`, `biharmonicStabMatrix`, `hybridStabMatrix`,
  `stabilizedSystemMatrix`.

## Source correspondence
* `2026_S_arXiv.tex` (`arXiv:2605.11721v1`):
  - Section 6.1 (`\label{sec:spatial_discretization}`, lines 1479--1586): `polygonalEdgeTangent`,
    `polygonalTangentSum`, `IsRegularPolygonCurve`, `polygonalNodalTangent`, `polygonalNodalNormal`,
    `polygonalUpdate`.
  - Section 6.2 (`\label{subsec:fully_discrete_matrix_formulation}`, lines 1662--1774):
    `lumpedMassVec`, `lumpedMassMatrix`, `periodicDiffMatrix`, `stiffnessMatrix`,
    `discreteZeroMeanSubspace`, `discreteHMinusOneMatrix`, `biharmonicStabMatrix`,
    `hybridStabMatrix`, `stabilizedSystemMatrix`.
  - Sections 7.1 & 7.4 (lines 2911--2954, 3235--3269): `polygonalEnclosedArea`, `meshQualityRatio`,
    `one_le_meshQualityRatio`, `meshQualityRatio_eq_one_iff_isEquilateral`, `relativeAreaError`,
    `relativeLengthError`, `geometricSAVGap`, `posDef_add_smul_vecMulVec_self`,
    `dotProduct_rankOneRegInv_eq_discreteHMinusOneMatrix`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2605_11721

open Matrix
open scoped Real InnerProductSpace EuclideanGeometry

/-! ### 1. Polygonal Curve Kinematics, Nodal Frame, Update, and Diagnostics -/

section PolygonalKinematics

variable {N : ℕ}

/-- Unit edge tangent vector $\bm{\tau}_{j+1/2} = \mathbf{e}_j / l_j$ of edge $j$. -/
noncomputable def polygonalEdgeTangent (poly : Polygon (EuclideanSpace ℝ (Fin 2)) N) (j : Fin N) :
    EuclideanSpace ℝ (Fin 2) := (poly.edgeLength j)⁻¹ • poly.edgeVec j
theorem polygonalEdgeTangent_def (poly : Polygon (EuclideanSpace ℝ (Fin 2)) N) (j : Fin N) :
    polygonalEdgeTangent poly j = (poly.edgeLength j)⁻¹ • poly.edgeVec j := by rfl

/-- Every edge tangent of a polygon with nondegenerate edges has unit Euclidean norm. -/
theorem norm_polygonalEdgeTangent {poly : Polygon (EuclideanSpace ℝ (Fin 2)) N}
    (hnd : poly.HasNondegenerateEdges) (j : Fin N) : ‖polygonalEdgeTangent poly j‖ = 1 := by
  have hpos : 0 < poly.edgeLength j := poly.hasNondegenerateEdges_iff_edgeLength_pos.mp hnd j
  rw [polygonalEdgeTangent_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
    ← poly.edgeLength_eq_norm_edgeVec, inv_mul_cancel₀ hpos.ne']

/-- Scaling `polygonalEdgeTangent` by `poly.edgeLength j` recovers `poly.edgeVec j`. -/
theorem edgeLength_smul_polygonalEdgeTangent (poly : Polygon (EuclideanSpace ℝ (Fin 2)) N)
    (j : Fin N) : poly.edgeLength j • polygonalEdgeTangent poly j = poly.edgeVec j := by
  by_cases h0 : poly.edgeLength j = 0
  · have hv : poly.edgeVec j = 0 := by rwa [poly.edgeLength_eq_norm_edgeVec, norm_eq_zero] at h0
    simp [h0, hv]
  · rw [polygonalEdgeTangent_def, smul_smul, mul_inv_cancel₀ h0, one_smul]

/-- Sum $\bm{\tau}_{j-1/2} + \bm{\tau}_{j+1/2}$ of the two unit edge tangents incident to $j$. -/
noncomputable def polygonalTangentSum (poly : Polygon (EuclideanSpace ℝ (Fin 2)) N) (j : Fin N) :
    EuclideanSpace ℝ (Fin 2) :=
  polygonalEdgeTangent poly ((finRotate N).symm j) + polygonalEdgeTangent poly j
theorem polygonalTangentSum_def (poly : Polygon (EuclideanSpace ℝ (Fin 2)) N) (j : Fin N) :
    polygonalTangentSum poly j =
      polygonalEdgeTangent poly ((finRotate N).symm j) + polygonalEdgeTangent poly j := by rfl

/-- Regularity predicate for a closed planar polygonal curve: all edges have positive length and
adjacent unit edge tangents never sum to zero. -/
def IsRegularPolygonCurve (poly : Polygon (EuclideanSpace ℝ (Fin 2)) N) : Prop :=
  poly.HasNondegenerateEdges ∧ ∀ j : Fin N, polygonalTangentSum poly j ≠ 0
@[simp] theorem isRegularPolygonCurve_iff {poly : Polygon (EuclideanSpace ℝ (Fin 2)) N} :
    IsRegularPolygonCurve poly ↔
      poly.HasNondegenerateEdges ∧ ∀ j : Fin N, polygonalTangentSum poly j ≠ 0 := by rfl

/-- A regular polygonal curve has nondegenerate edges of strictly positive length. -/
theorem IsRegularPolygonCurve.hasNondegenerateEdges {poly : Polygon (EuclideanSpace ℝ (Fin 2)) N}
    (hreg : IsRegularPolygonCurve poly) : poly.HasNondegenerateEdges := hreg.1

/-- On a regular polygonal curve, adjacent unit edge tangents have nonzero sum at every node. -/
theorem IsRegularPolygonCurve.polygonalTangentSum_ne_zero
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) N} (hreg : IsRegularPolygonCurve poly) (j : Fin N) :
    polygonalTangentSum poly j ≠ 0 := hreg.2 j

/-- Normalized nodal tangent $\bm{\tau}_j$ at vertex $j$ of a planar polygon. -/
noncomputable def polygonalNodalTangent (poly : Polygon (EuclideanSpace ℝ (Fin 2)) N) (j : Fin N) :
    EuclideanSpace ℝ (Fin 2) := ‖polygonalTangentSum poly j‖⁻¹ • polygonalTangentSum poly j
theorem polygonalNodalTangent_def (poly : Polygon (EuclideanSpace ℝ (Fin 2)) N) (j : Fin N) :
    polygonalNodalTangent poly j =
      ‖polygonalTangentSum poly j‖⁻¹ • polygonalTangentSum poly j := by rfl

/-- Nodal normal $\bm{\nu}_j = \mathbf{R}_{\pi/2}\bm{\tau}_j$ obtained by $\pi/2$ rotation. -/
noncomputable def polygonalNodalNormal (poly : Polygon (EuclideanSpace ℝ (Fin 2)) N) (j : Fin N) :
    EuclideanSpace ℝ (Fin 2) := EuclideanGeometry.rot90 (polygonalNodalTangent poly j)
theorem polygonalNodalNormal_def (poly : Polygon (EuclideanSpace ℝ (Fin 2)) N) (j : Fin N) :
    polygonalNodalNormal poly j = EuclideanGeometry.rot90 (polygonalNodalTangent poly j) := by rfl

/-- Unit-norm property of `polygonalNodalTangent` on a regular polygonal curve. -/
theorem IsRegularPolygonCurve.norm_polygonalNodalTangent
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) N} (hreg : IsRegularPolygonCurve poly) (j : Fin N) :
    ‖polygonalNodalTangent poly j‖ = 1 := by
  rw [polygonalNodalTangent_def, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hreg.polygonalTangentSum_ne_zero j))]

/-- Unit-norm property of `polygonalNodalNormal` on a regular polygonal curve. -/
theorem IsRegularPolygonCurve.norm_polygonalNodalNormal
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) N} (hreg : IsRegularPolygonCurve poly) (j : Fin N) :
    ‖polygonalNodalNormal poly j‖ = 1 := by
  rw [polygonalNodalNormal_def, EuclideanGeometry.norm_rot90, hreg.norm_polygonalNodalTangent j]

@[simp] theorem inner_polygonalNodalTangent_polygonalNodalNormal
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) N) (j : Fin N) :
    ⟪polygonalNodalTangent poly j, polygonalNodalNormal poly j⟫_ℝ = 0 := by
  rw [polygonalNodalNormal_def, EuclideanGeometry.inner_self_rot90]

@[simp] theorem inner_polygonalNodalNormal_polygonalNodalTangent
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) N) (j : Fin N) :
    ⟪polygonalNodalNormal poly j, polygonalNodalTangent poly j⟫_ℝ = 0 := by
  rw [polygonalNodalNormal_def, EuclideanGeometry.inner_rot90_self]

/-- Positive orientation $\bm{\tau}_j \times \bm{\nu}_j = 1$ on a regular polygonal curve. -/
theorem IsRegularPolygonCurve.planarCross_polygonalNodalTangent_polygonalNodalNormal
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) N} (hreg : IsRegularPolygonCurve poly) (j : Fin N) :
    EuclideanGeometry.planarCross (polygonalNodalTangent poly j)
      (polygonalNodalNormal poly j) = 1 := by
  rw [polygonalNodalNormal_def, EuclideanGeometry.planarCross_self_rot90,
    hreg.norm_polygonalNodalTangent j, one_pow]

/-- Nodal normal-tangential polygon update
$\mathbf{x}_j^{n+1} = \mathbf{x}_j^n + \Delta t\,(V_{\nu,j}\bm{\nu}_j + V_{\tau,j}\bm{\tau}_j)$. -/
def polygonalUpdate (poly : Polygon (EuclideanSpace ℝ (Fin 2)) N)
    (ν τ : Fin N → EuclideanSpace ℝ (Fin 2)) (dt : ℝ) (Vν Vτ : Fin N → ℝ) :
    Polygon (EuclideanSpace ℝ (Fin 2)) N :=
  ⟨fun j ↦ poly j + dt • (Vν j • ν j + Vτ j • τ j)⟩
theorem polygonalUpdate_def (poly : Polygon (EuclideanSpace ℝ (Fin 2)) N)
    (ν τ : Fin N → EuclideanSpace ℝ (Fin 2)) (dt : ℝ) (Vν Vτ : Fin N → ℝ) :
    polygonalUpdate poly ν τ dt Vν Vτ =
      ⟨fun j ↦ poly j + dt • (Vν j • ν j + Vτ j • τ j)⟩ := by rfl
@[simp] theorem polygonalUpdate_apply (poly : Polygon (EuclideanSpace ℝ (Fin 2)) N)
    (ν τ : Fin N → EuclideanSpace ℝ (Fin 2)) (dt : ℝ) (Vν Vτ : Fin N → ℝ) (j : Fin N) :
    polygonalUpdate poly ν τ dt Vν Vτ j = poly j + dt • (Vν j • ν j + Vτ j • τ j) := by rfl
@[simp] theorem polygonalUpdate_vertices (poly : Polygon (EuclideanSpace ℝ (Fin 2)) N)
    (ν τ : Fin N → EuclideanSpace ℝ (Fin 2)) (dt : ℝ) (Vν Vτ : Fin N → ℝ) :
    (polygonalUpdate poly ν τ dt Vν Vτ).vertices =
      fun j ↦ poly j + dt • (Vν j • ν j + Vτ j • τ j) := by rfl
@[simp] theorem polygonalUpdate_zero_dt (poly : Polygon (EuclideanSpace ℝ (Fin 2)) N)
    (ν τ : Fin N → EuclideanSpace ℝ (Fin 2)) (Vν Vτ : Fin N → ℝ) :
    polygonalUpdate poly ν τ 0 Vν Vτ = poly := by ext j; simp
@[simp] theorem polygonalUpdate_zero_vel (poly : Polygon (EuclideanSpace ℝ (Fin 2)) N)
    (ν τ : Fin N → EuclideanSpace ℝ (Fin 2)) (dt : ℝ) :
    polygonalUpdate poly ν τ dt 0 0 = poly := by ext j; simp

/-! ### 2. Diagnostic Area, Mesh-Quality Ratio, Relative Errors, and SAV Gap -/

/-- Oriented enclosed area $A_h(\bm{\gamma}_h)$ with respect to standard plane orientation. -/
noncomputable def polygonalEnclosedArea (poly : Polygon (EuclideanSpace ℝ (Fin 2)) N) : ℝ :=
  poly.signedArea EuclideanGeometry.stdPlaneOrientation
theorem polygonalEnclosedArea_def (poly : Polygon (EuclideanSpace ℝ (Fin 2)) N) :
    polygonalEnclosedArea poly = poly.signedArea EuclideanGeometry.stdPlaneOrientation := by rfl

/-- Coordinate shoelace determinant formula for `polygonalEnclosedArea`. -/
theorem polygonalEnclosedArea_eq_sum_det (poly : Polygon (EuclideanSpace ℝ (Fin 2)) N) :
    polygonalEnclosedArea poly =
      2⁻¹ * ∑ j : Fin N, (poly j 0 * poly (finRotate N j) 1 - poly j 1 * poly (finRotate N j) 0) :=
  poly.signedArea_stdPlaneOrientation_eq_sum_det

/-- Edge-ratio mesh quality indicator $Q_{\mathrm{mesh}} = (\max_j l_j) / (\min_j l_j)$. -/
noncomputable def meshQualityRatio [NeZero N] (poly : Polygon (EuclideanSpace ℝ (Fin 2)) N) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty poly.edgeLength) /
    (Finset.univ.inf' Finset.univ_nonempty poly.edgeLength)
theorem meshQualityRatio_def [NeZero N] (poly : Polygon (EuclideanSpace ℝ (Fin 2)) N) :
    meshQualityRatio poly =
      (Finset.univ.sup' Finset.univ_nonempty poly.edgeLength) /
        (Finset.univ.inf' Finset.univ_nonempty poly.edgeLength) := by rfl

/-- Lower bound $1 \le Q_{\mathrm{mesh}}$ for any nonempty polygon with nondegenerate edges. -/
theorem one_le_meshQualityRatio [NeZero N] {poly : Polygon (EuclideanSpace ℝ (Fin 2)) N}
    (hnd : poly.HasNondegenerateEdges) : 1 ≤ meshQualityRatio poly := by
  rw [meshQualityRatio_def]
  have hmin : 0 < Finset.univ.inf' Finset.univ_nonempty poly.edgeLength :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr
      (fun j _ ↦ poly.hasNondegenerateEdges_iff_edgeLength_pos.mp hnd j)
  exact (one_le_div hmin).mpr ((Finset.inf'_le poly.edgeLength (Finset.mem_univ (0 : Fin N))).trans
    (Finset.le_sup' poly.edgeLength (Finset.mem_univ (0 : Fin N))))

/-- For a nonempty polygon with nondegenerate edges, $Q_{\mathrm{mesh}} = 1$ holds if and only if
all edges have equal length (`Polygon.IsEquilateral`). -/
theorem meshQualityRatio_eq_one_iff_isEquilateral [NeZero N]
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) N} (hnd : poly.HasNondegenerateEdges) :
    meshQualityRatio poly = 1 ↔ poly.IsEquilateral := by
  rw [meshQualityRatio_def, Polygon.isEquilateral_iff]
  have hmin : 0 < Finset.univ.inf' Finset.univ_nonempty poly.edgeLength :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr
      (fun j _ ↦ poly.hasNondegenerateEdges_iff_edgeLength_pos.mp hnd j)
  rw [div_eq_one_iff_eq hmin.ne']
  refine ⟨fun heq i j ↦ by
      linarith [Finset.inf'_le poly.edgeLength (Finset.mem_univ i),
        Finset.le_sup' poly.edgeLength (Finset.mem_univ i),
        Finset.inf'_le poly.edgeLength (Finset.mem_univ j),
        Finset.le_sup' poly.edgeLength (Finset.mem_univ j)],
    fun heq ↦ le_antisymm
      (Finset.sup'_le Finset.univ_nonempty poly.edgeLength fun i _ ↦
        Finset.le_inf' Finset.univ_nonempty poly.edgeLength fun j _ ↦ (heq i j).le)
      ((Finset.inf'_le poly.edgeLength (Finset.mem_univ (0 : Fin N))).trans
        (Finset.le_sup' poly.edgeLength (Finset.mem_univ (0 : Fin N))))⟩

/-- Relative enclosed-area error $|A_h(\bm{\gamma}_h) - A_h(\bm{\gamma}_h^0)| /
|A_h(\bm{\gamma}_h^0)|$. -/
noncomputable def relativeAreaError (poly polyInit : Polygon (EuclideanSpace ℝ (Fin 2)) N) : ℝ :=
  |polygonalEnclosedArea poly - polygonalEnclosedArea polyInit| / |polygonalEnclosedArea polyInit|
theorem relativeAreaError_def (poly polyInit : Polygon (EuclideanSpace ℝ (Fin 2)) N) :
    relativeAreaError poly polyInit =
      |polygonalEnclosedArea poly - polygonalEnclosedArea polyInit| /
        |polygonalEnclosedArea polyInit| := by rfl

/-- Nonnegativity of `relativeAreaError`. -/
theorem relativeAreaError_nonneg (poly polyInit : Polygon (EuclideanSpace ℝ (Fin 2)) N) :
    0 ≤ relativeAreaError poly polyInit := div_nonneg (abs_nonneg _) (abs_nonneg _)
@[simp] theorem relativeAreaError_self (poly : Polygon (EuclideanSpace ℝ (Fin 2)) N) :
    relativeAreaError poly poly = 0 := by simp [relativeAreaError_def]

/-- When $A_h(\bm{\gamma}_h^0) \neq 0$, `relativeAreaError` vanishes iff enclosed areas match. -/
theorem relativeAreaError_eq_zero_iff {poly polyInit : Polygon (EuclideanSpace ℝ (Fin 2)) N}
    (hA : polygonalEnclosedArea polyInit ≠ 0) :
    relativeAreaError poly polyInit = 0 ↔
      polygonalEnclosedArea poly = polygonalEnclosedArea polyInit := by
  rw [relativeAreaError_def, div_eq_zero_iff, abs_eq_zero, sub_eq_zero, abs_eq_zero]
  exact or_iff_left hA

/-- Relative perimeter error $|L_h(\bm{\gamma}_h) - L_h(\bm{\gamma}_h^0)| /
|L_h(\bm{\gamma}_h^0)|$. -/
noncomputable def relativeLengthError (poly polyInit : Polygon (EuclideanSpace ℝ (Fin 2)) N) : ℝ :=
  |poly.perimeter - polyInit.perimeter| / |polyInit.perimeter|
theorem relativeLengthError_def (poly polyInit : Polygon (EuclideanSpace ℝ (Fin 2)) N) :
    relativeLengthError poly polyInit =
      |poly.perimeter - polyInit.perimeter| / |polyInit.perimeter| := by rfl

/-- Nonnegativity of `relativeLengthError`. -/
theorem relativeLengthError_nonneg (poly polyInit : Polygon (EuclideanSpace ℝ (Fin 2)) N) :
    0 ≤ relativeLengthError poly polyInit := div_nonneg (abs_nonneg _) (abs_nonneg _)
@[simp] theorem relativeLengthError_self (poly : Polygon (EuclideanSpace ℝ (Fin 2)) N) :
    relativeLengthError poly poly = 0 := by simp [relativeLengthError_def]

/-- Strict positivity of the perimeter of any nonempty polygon with nondegenerate edges. -/
theorem perimeter_pos_of_hasNondegenerateEdges [NeZero N]
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) N} (hnd : poly.HasNondegenerateEdges) :
    0 < poly.perimeter :=
  Finset.sum_pos (fun j _ ↦ poly.hasNondegenerateEdges_iff_edgeLength_pos.mp hnd j)
    Finset.univ_nonempty

/-- For a nonempty reference polygon with nondegenerate edges, `relativeLengthError` vanishes iff
the perimeters coincide. -/
theorem relativeLengthError_eq_zero_iff [NeZero N]
    {poly polyInit : Polygon (EuclideanSpace ℝ (Fin 2)) N} (hnd : polyInit.HasNondegenerateEdges) :
    relativeLengthError poly polyInit = 0 ↔ poly.perimeter = polyInit.perimeter := by
  rw [relativeLengthError_def, div_eq_zero_iff, abs_eq_zero, sub_eq_zero, abs_eq_zero]
  exact or_iff_left (perimeter_pos_of_hasNondegenerateEdges hnd).ne'

/-- Geometric SAV consistency gap $\mathrm{Gap}_{\mathrm{g}} = |r_{\mathrm{g}}^2 -
(E_{\mathrm{geom}} + C_{\mathrm{g}})|$. -/
def geometricSAVGap (rg Egeom Cg : ℝ) : ℝ := |rg ^ 2 - (Egeom + Cg)|
theorem geometricSAVGap_def (rg Egeom Cg : ℝ) :
    geometricSAVGap rg Egeom Cg = |rg ^ 2 - (Egeom + Cg)| := by rfl

/-- Nonnegativity of `geometricSAVGap`. -/
theorem geometricSAVGap_nonneg (rg Egeom Cg : ℝ) : 0 ≤ geometricSAVGap rg Egeom Cg := abs_nonneg _

/-- Exact consistency `geometricSAVGap (savScalar E Cg x) (E x) Cg = 0` when $E(x) + C_{\mathrm{g}}
\ge 0$. -/
theorem geometricSAVGap_savScalar {α : Type*} (E : α → ℝ) (Cg : ℝ) {x : α}
    (hnonneg : 0 ≤ E x + Cg) : geometricSAVGap (savScalar E Cg x) (E x) Cg = 0 := by
  rw [geometricSAVGap_def, sq_savScalar hnonneg, sub_self, abs_zero]

end PolygonalKinematics

/-! ### 3. Periodic P1 Lumped Mass, Stiffness Matrix, and Discrete Zero-Mean Subspace -/

section MassAndStiffness

variable {N : ℕ}

/-- Periodic $P^1$ nodal lumped-mass entry $m_j = \frac{1}{2}(l_{j-1} + l_j)$ at vertex $j$. -/
noncomputable def lumpedMassVec (poly : Polygon (EuclideanSpace ℝ (Fin 2)) N) (j : Fin N) : ℝ :=
  (1 / 2 : ℝ) * (poly.edgeLength ((finRotate N).symm j) + poly.edgeLength j)
theorem lumpedMassVec_def (poly : Polygon (EuclideanSpace ℝ (Fin 2)) N) (j : Fin N) :
    lumpedMassVec poly j =
      (1 / 2 : ℝ) * (poly.edgeLength ((finRotate N).symm j) + poly.edgeLength j) := by rfl

/-- Nonnegativity $m_j \ge 0$ of every lumped-mass entry. -/
theorem lumpedMassVec_nonneg (poly : Polygon (EuclideanSpace ℝ (Fin 2)) N) (j : Fin N) :
    0 ≤ lumpedMassVec poly j :=
  mul_nonneg (by positivity) (add_nonneg (poly.edgeLength_nonneg _) (poly.edgeLength_nonneg _))

/-- Strict positivity $m_j > 0$ of every lumped-mass entry under `poly.HasNondegenerateEdges`. -/
theorem lumpedMassVec_pos {poly : Polygon (EuclideanSpace ℝ (Fin 2)) N}
    (hnd : poly.HasNondegenerateEdges) (j : Fin N) : 0 < lumpedMassVec poly j := by
  have hpos := poly.hasNondegenerateEdges_iff_edgeLength_pos.mp hnd
  exact mul_pos (by positivity) (add_pos (hpos _) (hpos _))

/-- Conservation of total curve length by mass lumping: $\sum_j m_j = L_h(\bm{\gamma}_h)$. -/
theorem sum_lumpedMassVec (poly : Polygon (EuclideanSpace ℝ (Fin 2)) N) :
    ∑ j : Fin N, lumpedMassVec poly j = poly.perimeter := by
  simp_rw [lumpedMassVec_def, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [Equiv.sum_comp (finRotate N).symm poly.edgeLength, ← Polygon.perimeter_def]; ring

/-- Diagonal periodic $P^1$ lumped-mass matrix $\mathbf{M}_{\mathrm{L},h} = \mathrm{diag}(m)$. -/
noncomputable def lumpedMassMatrix (poly : Polygon (EuclideanSpace ℝ (Fin 2)) N) :
    Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal (lumpedMassVec poly)
theorem lumpedMassMatrix_def (poly : Polygon (EuclideanSpace ℝ (Fin 2)) N) :
    lumpedMassMatrix poly = Matrix.diagonal (lumpedMassVec poly) := by rfl
/-- Positive semi-definiteness of `lumpedMassMatrix` for any planar polygon. -/
theorem posSemidef_lumpedMassMatrix (poly : Polygon (EuclideanSpace ℝ (Fin 2)) N) :
    (lumpedMassMatrix poly).PosSemidef := PosSemidef.diagonal fun j ↦ lumpedMassVec_nonneg poly j
/-- Hermitian property of `lumpedMassMatrix`. -/
theorem isHermitian_lumpedMassMatrix (poly : Polygon (EuclideanSpace ℝ (Fin 2)) N) :
    (lumpedMassMatrix poly).IsHermitian := (posSemidef_lumpedMassMatrix poly).isHermitian
/-- Symmetry of `lumpedMassMatrix`. -/
theorem isSymm_lumpedMassMatrix (poly : Polygon (EuclideanSpace ℝ (Fin 2)) N) :
    (lumpedMassMatrix poly).IsSymm := (isHermitian_lumpedMassMatrix poly).isSymm
/-- Strict positive definiteness of `lumpedMassMatrix` under `poly.HasNondegenerateEdges`. -/
theorem posDef_lumpedMassMatrix {poly : Polygon (EuclideanSpace ℝ (Fin 2)) N}
    (hnd : poly.HasNondegenerateEdges) : (lumpedMassMatrix poly).PosDef :=
  PosDef.diagonal (lumpedMassVec_pos hnd)
/-- Invertibility (`IsUnit`) of `lumpedMassMatrix` under `poly.HasNondegenerateEdges`. -/
theorem isUnit_lumpedMassMatrix {poly : Polygon (EuclideanSpace ℝ (Fin 2)) N}
    (hnd : poly.HasNondegenerateEdges) : IsUnit (lumpedMassMatrix poly) :=
  (posDef_lumpedMassMatrix hnd).isUnit

/-- Periodic forward-difference matrix $D \in \mathbb{R}^{N \times N}$ sending $u$ to
$(u_{j+1} - u_j)_{j \in \mathrm{Fin}\,N}$. -/
def periodicDiffMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j k ↦ (if k = finRotate N j then (1 : ℝ) else 0) - (if k = j then 1 else 0)
theorem periodicDiffMatrix_def (N : ℕ) :
    periodicDiffMatrix N =
      Matrix.of fun j k ↦
        (if k = finRotate N j then (1 : ℝ) else 0) - (if k = j then 1 else 0) := by rfl
@[simp] theorem periodicDiffMatrix_apply (j k : Fin N) :
    periodicDiffMatrix N j k =
      (if k = finRotate N j then (1 : ℝ) else 0) - (if k = j then 1 else 0) := by rfl
@[simp] theorem periodicDiffMatrix_mulVec (u : Fin N → ℝ) (j : Fin N) :
    (periodicDiffMatrix N *ᵥ u) j = u (finRotate N j) - u j := by
  simp [mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]

/-- Periodic $P^1$ stiffness matrix $\mathbf{K}_h = D^\top \mathrm{diag}(l_j^{-1}) D$. -/
noncomputable def stiffnessMatrix (poly : Polygon (EuclideanSpace ℝ (Fin 2)) N) :
    Matrix (Fin N) (Fin N) ℝ :=
  (periodicDiffMatrix N)ᵀ * Matrix.diagonal (fun j ↦ (poly.edgeLength j)⁻¹) * periodicDiffMatrix N
theorem stiffnessMatrix_def (poly : Polygon (EuclideanSpace ℝ (Fin 2)) N) :
    stiffnessMatrix poly =
      (periodicDiffMatrix N)ᵀ * Matrix.diagonal (fun j ↦ (poly.edgeLength j)⁻¹) *
        periodicDiffMatrix N := by rfl

/-- Bilinear Dirichlet sum representation
$v^\top \mathbf{K}_h u = \sum_j l_j^{-1} (v_{j+1} - v_j)(u_{j+1} - u_j)$. -/
theorem dotProduct_stiffnessMatrix_mulVec (poly : Polygon (EuclideanSpace ℝ (Fin 2)) N)
    (v u : Fin N → ℝ) :
    dotProduct v (stiffnessMatrix poly *ᵥ u) =
      ∑ j : Fin N,
        (poly.edgeLength j)⁻¹ * (v (finRotate N j) - v j) * (u (finRotate N j) - u j) := by
  rw [stiffnessMatrix_def, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
    ← mulVec_mulVec]
  simp only [mulVec_diagonal, dotProduct, periodicDiffMatrix_mulVec]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Positive semi-definiteness of `stiffnessMatrix` for every planar polygon. -/
theorem posSemidef_stiffnessMatrix (poly : Polygon (EuclideanSpace ℝ (Fin 2)) N) :
    (stiffnessMatrix poly).PosSemidef := by
  have hw := PosSemidef.diagonal fun j : Fin N ↦ inv_nonneg.mpr (poly.edgeLength_nonneg j)
  simpa only [stiffnessMatrix_def, conjTranspose_eq_transpose_of_trivial] using
    hw.conjTranspose_mul_mul_same (periodicDiffMatrix N)

/-- Hermitian property of `stiffnessMatrix`. -/
theorem isHermitian_stiffnessMatrix (poly : Polygon (EuclideanSpace ℝ (Fin 2)) N) :
    (stiffnessMatrix poly).IsHermitian := (posSemidef_stiffnessMatrix poly).isHermitian

/-- Symmetry of `stiffnessMatrix`. -/
theorem isSymm_stiffnessMatrix (poly : Polygon (EuclideanSpace ℝ (Fin 2)) N) :
    (stiffnessMatrix poly).IsSymm := (isHermitian_stiffnessMatrix poly).isSymm

private lemma iterate_finRotate_zero {m : ℕ} :
    ∀ k : ℕ, (hk : k < m + 1) → (finRotate (m + 1))^[k] 0 = ⟨k, hk⟩
  | 0, _ => rfl
  | k + 1, hk => by
    rw [Function.iterate_succ_apply', iterate_finRotate_zero k (Nat.lt_of_succ_lt hk)]
    exact finRotate_of_lt (Nat.lt_of_succ_lt_succ hk)

/-- Pairwise-equality characterization of the kernel of `stiffnessMatrix` under
`poly.HasNondegenerateEdges`. -/
theorem stiffnessMatrix_mulVec_eq_zero_iff_forall_eq
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) N} (hnd : poly.HasNondegenerateEdges)
    (u : Fin N → ℝ) : stiffnessMatrix poly *ᵥ u = 0 ↔ ∀ i j : Fin N, u i = u j := by
  refine ⟨fun hu i j ↦ ?_, fun hconst ↦ ?_⟩
  · cases N with
    | zero => exact i.elim0
    | succ m =>
      have hquad : dotProduct u (stiffnessMatrix poly *ᵥ u) = 0 := by simp [hu]
      rw [dotProduct_stiffnessMatrix_mulVec] at hquad
      have hstep : ∀ k : Fin (m + 1), u (finRotate (m + 1) k) = u k := fun k ↦ by
        have hpos : 0 < (poly.edgeLength k)⁻¹ :=
          inv_pos.mpr (poly.hasNondegenerateEdges_iff_edgeLength_pos.mp hnd k)
        have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ ↦ by
          have hl : 0 ≤ (poly.edgeLength l)⁻¹ := inv_nonneg.mpr (poly.edgeLength_nonneg l)
          nlinarith [sq_nonneg (u (finRotate (m + 1) l) - u l)])).mp hquad k (Finset.mem_univ k)
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith))
      have hiter : ∀ r : ℕ, u ((finRotate (m + 1))^[r] 0) = u 0 :=
        Nat.rec rfl fun r ih ↦ by rw [Function.iterate_succ_apply', hstep, ih]
      have hi : u i = u 0 := by simpa [iterate_finRotate_zero i.val i.isLt] using hiter i.val
      have hj : u j = u 0 := by simpa [iterate_finRotate_zero j.val j.isLt] using hiter j.val
      exact hi.trans hj.symm
  · have hdiff : periodicDiffMatrix N *ᵥ u = 0 := by
      ext j; rw [periodicDiffMatrix_mulVec, hconst (finRotate N j) j, sub_self]; rfl
    rw [stiffnessMatrix_def, ← mulVec_mulVec, hdiff, mulVec_zero]

/-- Constant-vector characterization of the kernel of `stiffnessMatrix` under
`poly.HasNondegenerateEdges`: $\mathbf{K}_h u = 0 \iff \exists c \in \mathbb{R},\, u_j = c$. -/
theorem stiffnessMatrix_mulVec_eq_zero_iff {poly : Polygon (EuclideanSpace ℝ (Fin 2)) N}
    (hnd : poly.HasNondegenerateEdges) (u : Fin N → ℝ) :
    stiffnessMatrix poly *ᵥ u = 0 ↔ ∃ c : ℝ, u = fun _ ↦ c := by
  rw [stiffnessMatrix_mulVec_eq_zero_iff_forall_eq hnd]
  refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ _ _ ↦ by simp [hc]⟩
  cases N with
  | zero => exact ⟨0, funext fun i ↦ i.elim0⟩
  | succ _ => exact ⟨u 0, funext fun i ↦ h i 0⟩

/-- Lumped-mass discrete zero-mean velocity subspace
$\mathbb{V}_{h,0} = \{u \in \mathbb{R}^N : m^\top u = 0\}$. -/
def discreteZeroMeanSubspace (m : Fin N → ℝ) : Submodule ℝ (Fin N → ℝ) where
  carrier := {u : Fin N → ℝ | dotProduct m u = 0}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by change dotProduct m (u + v) = 0; rw [dotProduct_add, hu, hv, add_zero]
  smul_mem' c {u} hu := by change dotProduct m (c • u) = 0; rw [dotProduct_smul, hu, smul_zero]
theorem mem_discreteZeroMeanSubspace_def (m u : Fin N → ℝ) :
    u ∈ discreteZeroMeanSubspace m ↔ dotProduct m u = 0 := Iff.rfl
@[simp] theorem mem_discreteZeroMeanSubspace_iff {m u : Fin N → ℝ} :
    u ∈ discreteZeroMeanSubspace m ↔ dotProduct m u = 0 := Iff.rfl

end MassAndStiffness

/-! ### 4. Discrete $H^{-1}$ Metric (`Matrix.pinv`), Rank-One Completion, and Stabilizations -/

section DiscreteHMinusOneAndStabilization

variable {N : ℕ}

/-- Discrete $H^{-1}$ metric matrix $\mathbf{A}_{H^{-1},h} = \mathbf{M}_{\mathrm{L}}
\mathbf{K}^\dagger \mathbf{M}_{\mathrm{L}}$ defined via `Matrix.pinv`. -/
noncomputable def discreteHMinusOneMatrix (M_L K : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ := M_L * K.pinv * M_L
theorem discreteHMinusOneMatrix_def (M_L K : Matrix (Fin N) (Fin N) ℝ) :
    discreteHMinusOneMatrix M_L K = M_L * K.pinv * M_L := by rfl

/-- For any Hermitian real matrix `K`, `K.pinv` coincides with `K.hermitianPseudoInverse`. -/
theorem pinv_eq_hermitianPseudoInverse_of_isHermitian {K : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.IsHermitian) : K.pinv = K.hermitianPseudoInverse := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := K.isMoorePenroseInverse_pinv
  exact Matrix.eq_hermitianPseudoInverse_of_penrose hK h₁ h₂ h₃ h₄

/-- The Moore--Penrose pseudoinverse of a positive semi-definite real matrix is positive
semi-definite. -/
theorem posSemidef_pinv {K : Matrix (Fin N) (Fin N) ℝ} (hK : K.PosSemidef) :
    K.pinv.PosSemidef := by
  rw [pinv_eq_hermitianPseudoInverse_of_isHermitian hK.isHermitian]
  exact Matrix.posSemidef_hermitianPseudoInverse hK

/-- Hermitian property of `discreteHMinusOneMatrix M_L K` when `M_L` and `K` are Hermitian. -/
theorem isHermitian_discreteHMinusOneMatrix {M_L K : Matrix (Fin N) (Fin N) ℝ}
    (hM : M_L.IsHermitian) (hK : K.IsHermitian) :
    (discreteHMinusOneMatrix M_L K).IsHermitian := by
  have hKp : K.pinv.IsHermitian := by rw [IsHermitian, ← K.pinv_conjTranspose, hK.eq]
  rw [discreteHMinusOneMatrix_def, IsHermitian, conjTranspose_mul, conjTranspose_mul, hM.eq,
    hKp.eq, Matrix.mul_assoc]

/-- Symmetry of `discreteHMinusOneMatrix M_L K` when `M_L` and `K` are Hermitian. -/
theorem isSymm_discreteHMinusOneMatrix {M_L K : Matrix (Fin N) (Fin N) ℝ}
    (hM : M_L.IsHermitian) (hK : K.IsHermitian) :
    (discreteHMinusOneMatrix M_L K).IsSymm := (isHermitian_discreteHMinusOneMatrix hM hK).isSymm

/-- Positive semi-definiteness of `discreteHMinusOneMatrix M_L K` when `M_L` is Hermitian and `K`
is positive semi-definite. -/
theorem posSemidef_discreteHMinusOneMatrix {M_L K : Matrix (Fin N) (Fin N) ℝ}
    (hM : M_L.IsHermitian) (hK : K.PosSemidef) :
    (discreteHMinusOneMatrix M_L K).PosSemidef := by
  simpa only [discreteHMinusOneMatrix_def, hM.eq] using
    (posSemidef_pinv hK).conjTranspose_mul_mul_same M_L

private lemma vecMulVec_mulVec_real (u v w : Fin N → ℝ) :
    Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    mul_assoc]
  rw [mul_comm]

private lemma mul_pinv_mulVec_of_sum_eq_zero {K : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.IsHermitian) (hker : ∀ w : Fin N → ℝ, K *ᵥ w = 0 ↔ ∃ c : ℝ, w = fun _ ↦ c)
    {b : Fin N → ℝ} (hb : ∑ j : Fin N, b j = 0) : K *ᵥ (K.pinv *ᵥ b) = b := by
  set r : Fin N → ℝ := b - K *ᵥ (K.pinv *ᵥ b)
  have hKr : K *ᵥ r = 0 := by
    have hnorm := K.conjTranspose_mul_self_mulVec_pinv b
    rw [hK.eq, ← mulVec_mulVec] at hnorm; rw [mulVec_sub, hnorm, sub_self]
  obtain ⟨d, hd⟩ := (hker r).mp hKr
  have hrb : dotProduct r b = 0 := by rw [hd]; simp [dotProduct, ← Finset.mul_sum, hb]
  have hrK : dotProduct r (K *ᵥ (K.pinv *ᵥ b)) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hK.isSymm.eq, hKr, zero_dotProduct]
  have hrr : dotProduct r r = 0 := by
    change dotProduct r (b - K *ᵥ (K.pinv *ᵥ b)) = 0; rw [dotProduct_sub, hrb, hrK, sub_self]
  exact (sub_eq_zero.mp (dotProduct_self_eq_zero.mp hrr)).symm

/-- Strict positive definiteness of `discreteHMinusOneMatrix M_L K` restricted to
`discreteZeroMeanSubspace m` when `M_L = Matrix.diagonal m` has positive diagonal entries and `K` is
positive semi-definite with constant-vector kernel. -/
theorem dotProduct_discreteHMinusOneMatrix_pos {m : Fin N → ℝ}
    {M_L K : Matrix (Fin N) (Fin N) ℝ} (hm : ∀ j : Fin N, 0 < m j)
    (hM_L : M_L = Matrix.diagonal m) (hK : K.PosSemidef)
    (hker : ∀ w : Fin N → ℝ, K *ᵥ w = 0 ↔ ∃ c : ℝ, w = fun _ ↦ c)
    {u : Fin N → ℝ} (hu_mem : u ∈ discreteZeroMeanSubspace m) (hu_ne : u ≠ 0) :
    0 < dotProduct u (discreteHMinusOneMatrix M_L K *ᵥ u) := by
  have hM_herm : M_L.IsHermitian := by subst hM_L; exact (PosDef.diagonal hm).isHermitian
  have hpsd := posSemidef_discreteHMinusOneMatrix hM_herm hK
  refine lt_of_le_of_ne (by simpa using hpsd.dotProduct_mulVec_nonneg u) fun hzero ↦ hu_ne ?_
  set y : Fin N → ℝ := M_L *ᵥ u
  have hy_quad : star y ⬝ᵥ (K.pinv *ᵥ y) = 0 := by
    have h1 : dotProduct u ((M_L * K.pinv * M_L) *ᵥ u) = 0 := by
      simpa [discreteHMinusOneMatrix_def] using hzero.symm
    rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
      hM_herm.isSymm.eq, ← mulVec_mulVec] at h1
    simpa [y] using h1
  have hKpy : K.pinv *ᵥ y = 0 := ((posSemidef_pinv hK).dotProduct_mulVec_zero_iff).mp hy_quad
  have hsum_y : ∑ j : Fin N, y j = 0 := by
    subst hM_L
    simpa [y, mulVec_diagonal, dotProduct] using mem_discreteZeroMeanSubspace_iff.mp hu_mem
  have hy0 : y = 0 := by
    rw [← mul_pinv_mulVec_of_sum_eq_zero hK.isHermitian hker hsum_y, hKpy, mulVec_zero]
  ext j
  have hmj : m j * u j = 0 := by subst hM_L; simpa [y, mulVec_diagonal] using congrFun hy0 j
  exact (mul_eq_zero.mp hmj).resolve_left (hm j).ne'

/-- Strict positive definiteness of the rank-one regularized stiffness matrix
$\mathbf{K} + \alpha\,\mathbf{m}\mathbf{m}^\top$ for $\alpha > 0$, positive mass vector
$\mathbf{m} > 0$, and positive semi-definite $\mathbf{K}$ with constant-vector kernel. -/
theorem posDef_add_smul_vecMulVec_self {m : Fin N → ℝ} {K : Matrix (Fin N) (Fin N) ℝ}
    {α : ℝ} (hm : ∀ j : Fin N, 0 < m j) (hK : K.PosSemidef)
    (hker : ∀ w : Fin N → ℝ, K *ᵥ w = 0 ↔ ∃ c : ℝ, w = fun _ ↦ c) (hα : 0 < α) :
    (K + α • Matrix.vecMulVec m m).PosDef := by
  have hr1 : (Matrix.vecMulVec m m).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star m
  have hpsd : (K + α • Matrix.vecMulVec m m).PosSemidef := hK.add (hr1.smul hα.le)
  refine PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun x hx ↦ ?_
  refine lt_of_le_of_ne (hpsd.dotProduct_mulVec_nonneg x) fun hzero ↦ hx ?_
  have hdecomp : star x ⬝ᵥ ((K + α • Matrix.vecMulVec m m) *ᵥ x) =
      (x ⬝ᵥ (K *ᵥ x)) + α * (m ⬝ᵥ x) ^ 2 := by
    simp only [star_trivial, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      vecMulVec_mulVec_real, smul_eq_mul]
    rw [dotProduct_comm x m]; ring
  have hKx_nn : 0 ≤ x ⬝ᵥ (K *ᵥ x) := by simpa using hK.dotProduct_mulVec_nonneg x
  have hmx_nn : 0 ≤ α * (m ⬝ᵥ x) ^ 2 := mul_nonneg hα.le (sq_nonneg _)
  have hKx0 : star x ⬝ᵥ (K *ᵥ x) = 0 := by simp only [star_trivial]; linarith [hzero.trans hdecomp]
  have hmx2 : α * (m ⬝ᵥ x) ^ 2 = 0 := by linarith [hzero.trans hdecomp]
  obtain ⟨c, rfl⟩ := (hker x).mp (hK.dotProduct_mulVec_zero_iff.mp hKx0)
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx
  have hsum_pos : 0 < ∑ j : Fin N, m j := Finset.sum_pos (fun j _ ↦ hm j) ⟨j₀, Finset.mem_univ j₀⟩
  have hmx0 : m ⬝ᵥ (fun _ : Fin N ↦ c) = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp hmx2).resolve_left hα.ne')
  have hsc : (∑ j : Fin N, m j) * c = 0 := by simpa [dotProduct, ← Finset.sum_mul] using hmx0
  have hc0 : c = 0 := (mul_eq_zero.mp hsc).resolve_left hsum_pos.ne'
  subst hc0; exact (hj₀ rfl).elim

/-- Invertibility (`IsUnit`) of the rank-one regularized stiffness matrix
$\mathbf{K} + \alpha\,\mathbf{m}\mathbf{m}^\top$ for $\alpha > 0$ and $\mathbf{m} > 0$. -/
theorem isUnit_add_smul_vecMulVec_self {m : Fin N → ℝ} {K : Matrix (Fin N) (Fin N) ℝ}
    {α : ℝ} (hm : ∀ j : Fin N, 0 < m j) (hK : K.PosSemidef)
    (hker : ∀ w : Fin N → ℝ, K *ᵥ w = 0 ↔ ∃ c : ℝ, w = fun _ ↦ c) (hα : 0 < α) :
    IsUnit (K + α • Matrix.vecMulVec m m) :=
  (posDef_add_smul_vecMulVec_self hm hK hker hα).isUnit

/-- **Rank-one completion equivalence on the discrete zero-mean subspace**: for any $\alpha > 0$ and
$u, v \in \mathbb{V}_{h,0}$, replacing $\mathbf{K}^\dagger$ by
$(\mathbf{K} + \alpha\,\mathbf{m}\mathbf{m}^\top)^{-1}$ yields the exact same discrete $H^{-1}$
bilinear pairing. -/
theorem dotProduct_rankOneRegInv_eq_discreteHMinusOneMatrix {m : Fin N → ℝ}
    {M_L K : Matrix (Fin N) (Fin N) ℝ} {α : ℝ} (hm : ∀ j : Fin N, 0 < m j)
    (hM_L : M_L = Matrix.diagonal m) (hK : K.PosSemidef)
    (hker : ∀ w : Fin N → ℝ, K *ᵥ w = 0 ↔ ∃ c : ℝ, w = fun _ ↦ c) (hα : 0 < α)
    {u v : Fin N → ℝ} (hu : u ∈ discreteZeroMeanSubspace m)
    (hv : v ∈ discreteZeroMeanSubspace m) :
    dotProduct v ((M_L * (K + α • Matrix.vecMulVec m m)⁻¹ * M_L) *ᵥ u) =
      dotProduct v (discreteHMinusOneMatrix M_L K *ᵥ u) := by
  cases N with
  | zero => simp [Subsingleton.elim v 0]
  | succ n =>
    set K_reg := K + α • Matrix.vecMulVec m m
    have hdet : IsUnit K_reg.det :=
      (isUnit_iff_isUnit_det K_reg).mp (isUnit_add_smul_vecMulVec_self hm hK hker hα)
    set b : Fin (n + 1) → ℝ := M_L *ᵥ u
    have hsum_b : ∑ j : Fin (n + 1), b j = 0 := by
      subst hM_L
      simpa [b, mulVec_diagonal, dotProduct] using mem_discreteZeroMeanSubspace_iff.mp hu
    have hKb : K *ᵥ (K.pinv *ᵥ b) = b := mul_pinv_mulVec_of_sum_eq_zero hK.isHermitian hker hsum_b
    have hS : 0 < ∑ j : Fin (n + 1), m j := Finset.sum_pos (fun j _ ↦ hm j) Finset.univ_nonempty
    set c : ℝ := -(m ⬝ᵥ (K.pinv *ᵥ b)) / ∑ j : Fin (n + 1), m j
    set w : Fin (n + 1) → ℝ := K.pinv *ᵥ b + fun _ ↦ c
    have hmw : m ⬝ᵥ w = 0 := by
      have hmc : m ⬝ᵥ (fun _ : Fin (n + 1) ↦ c) = (∑ j : Fin (n + 1), m j) * c := by
        simp [dotProduct, ← Finset.sum_mul]
      rw [dotProduct_add, hmc]; dsimp [c]; field_simp [hS.ne']; ring
    have hKreg_w : K_reg *ᵥ w = b := by
      have hKc : K *ᵥ (fun _ : Fin (n + 1) ↦ c) = 0 := (hker _).mpr ⟨c, rfl⟩
      rw [show K_reg *ᵥ w = K *ᵥ w + α • (Matrix.vecMulVec m m *ᵥ w) by
        rw [add_mulVec, smul_mulVec], vecMulVec_mulVec_real, hmw, zero_smul, smul_zero, add_zero,
        mulVec_add, hKb, hKc, add_zero]
    have hinv_b : K_reg⁻¹ *ᵥ b = w := by
      rw [← hKreg_w, mulVec_mulVec, K_reg.nonsing_inv_mul hdet, one_mulVec]
    have hdiff : (M_L * K_reg⁻¹ * M_L) *ᵥ u = discreteHMinusOneMatrix M_L K *ᵥ u + c • m := by
      simp only [discreteHMinusOneMatrix_def, ← mulVec_mulVec]
      change M_L *ᵥ (K_reg⁻¹ *ᵥ b) = M_L *ᵥ (K.pinv *ᵥ b) + c • m
      rw [hinv_b, mulVec_add]; congr 1; subst hM_L; ext j; simp [mulVec_diagonal, mul_comm]
    have hvm : dotProduct v m = 0 := by
      rw [dotProduct_comm]; exact mem_discreteZeroMeanSubspace_iff.mp hv
    rw [hdiff, dotProduct_add, dotProduct_smul, smul_eq_mul, hvm, mul_zero, add_zero]

/-- Discrete biharmonic-type normal stabilization matrix
$\mathbf{D}_{\mathrm{bi},h} = \beta_4\,\mathbf{K}\mathbf{M}_{\mathrm{L}}^{-1}\mathbf{K}$. -/
noncomputable def biharmonicStabMatrix (β₄ : ℝ) (M_L K : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ := β₄ • (K * M_L⁻¹ * K)
theorem biharmonicStabMatrix_def (β₄ : ℝ) (M_L K : Matrix (Fin N) (Fin N) ℝ) :
    biharmonicStabMatrix β₄ M_L K = β₄ • (K * M_L⁻¹ * K) := by rfl

/-- Quadratic form identity $u^\top \mathbf{D}_{\mathrm{bi},h} u =
\beta_4\,(\mathbf{K}u)^\top \mathbf{M}_{\mathrm{L}}^{-1}(\mathbf{K}u)$ for symmetric
$\mathbf{K}$. -/
theorem dotProduct_biharmonicStabMatrix_mulVec (β₄ : ℝ) (M_L : Matrix (Fin N) (Fin N) ℝ)
    {K : Matrix (Fin N) (Fin N) ℝ} (hK : K.IsHermitian) (u : Fin N → ℝ) :
    dotProduct u (biharmonicStabMatrix β₄ M_L K *ᵥ u) =
      β₄ * dotProduct (K *ᵥ u) (M_L⁻¹ *ᵥ (K *ᵥ u)) := by
  rw [biharmonicStabMatrix_def, smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.mul_assoc,
    ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hK.isSymm.eq, mulVec_mulVec]

/-- Positive semi-definiteness of `biharmonicStabMatrix` for $\beta_4 \ge 0$, positive-definite
$\mathbf{M}_{\mathrm{L}}$, and positive semi-definite $\mathbf{K}$. -/
theorem posSemidef_biharmonicStabMatrix {β₄ : ℝ} {M_L K : Matrix (Fin N) (Fin N) ℝ}
    (hβ₄ : 0 ≤ β₄) (hM : M_L.PosDef) (hK : K.PosSemidef) :
    (biharmonicStabMatrix β₄ M_L K).PosSemidef := by
  have hcore : (K * M_L⁻¹ * K).PosSemidef := by
    simpa only [hK.isHermitian.eq] using hM.posSemidef.inv.conjTranspose_mul_mul_same K
  exact hcore.smul hβ₄

/-- Hermitian property of `biharmonicStabMatrix` under nonnegativity and positivity hypotheses. -/
theorem isHermitian_biharmonicStabMatrix {β₄ : ℝ} {M_L K : Matrix (Fin N) (Fin N) ℝ}
    (hβ₄ : 0 ≤ β₄) (hM : M_L.PosDef) (hK : K.PosSemidef) :
    (biharmonicStabMatrix β₄ M_L K).IsHermitian :=
  (posSemidef_biharmonicStabMatrix hβ₄ hM hK).isHermitian

/-- Hybrid normal stabilization matrix
$\mathbf{D}_{\nu,h} = \beta_4\,\mathbf{K}\mathbf{M}_{\mathrm{L}}^{-1}\mathbf{K} +
\beta_2\,\mathbf{K}$. -/
noncomputable def hybridStabMatrix (β₄ β₂ : ℝ) (M_L K : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ := biharmonicStabMatrix β₄ M_L K + β₂ • K
theorem hybridStabMatrix_def (β₄ β₂ : ℝ) (M_L K : Matrix (Fin N) (Fin N) ℝ) :
    hybridStabMatrix β₄ β₂ M_L K = biharmonicStabMatrix β₄ M_L K + β₂ • K := by rfl

/-- Positive semi-definiteness of `hybridStabMatrix` whenever $\beta_4 \ge 0$, $\beta_2 \ge 0$,
$\mathbf{M}_{\mathrm{L}} \succ 0$, and $\mathbf{K} \succeq 0$. -/
theorem posSemidef_hybridStabMatrix {β₄ β₂ : ℝ} {M_L K : Matrix (Fin N) (Fin N) ℝ}
    (hβ₄ : 0 ≤ β₄) (hβ₂ : 0 ≤ β₂) (hM : M_L.PosDef) (hK : K.PosSemidef) :
    (hybridStabMatrix β₄ β₂ M_L K).PosSemidef :=
  (posSemidef_biharmonicStabMatrix hβ₄ hM hK).add (hK.smul hβ₂)

/-- Hermitian property of `hybridStabMatrix` whenever $\beta_4 \ge 0$, $\beta_2 \ge 0$,
$\mathbf{M}_{\mathrm{L}} \succ 0$, and $\mathbf{K} \succeq 0$. -/
theorem isHermitian_hybridStabMatrix {β₄ β₂ : ℝ} {M_L K : Matrix (Fin N) (Fin N) ℝ}
    (hβ₄ : 0 ≤ β₄) (hβ₂ : 0 ≤ β₂) (hM : M_L.PosDef) (hK : K.PosSemidef) :
    (hybridStabMatrix β₄ β₂ M_L K).IsHermitian :=
  (posSemidef_hybridStabMatrix hβ₄ hβ₂ hM hK).isHermitian

/-- Zero-order stabilized system matrix $\mathbf{M}_h = \mathbf{A}_h + \Delta t\,\mathbf{D}_h$. -/
def stabilizedSystemMatrix (A D : Matrix (Fin N) (Fin N) ℝ) (dt : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  A + dt • D
theorem stabilizedSystemMatrix_def (A D : Matrix (Fin N) (Fin N) ℝ) (dt : ℝ) :
    stabilizedSystemMatrix A D dt = A + dt • D := by rfl

/-- Hermitian property of `stabilizedSystemMatrix A D dt` when `A` and `D` are Hermitian. -/
theorem isHermitian_stabilizedSystemMatrix {A D : Matrix (Fin N) (Fin N) ℝ} (dt : ℝ)
    (hA : A.IsHermitian) (hD : D.IsHermitian) :
    (stabilizedSystemMatrix A D dt).IsHermitian := by
  rw [stabilizedSystemMatrix_def, IsHermitian, conjTranspose_add, conjTranspose_smul, star_trivial,
    hA.eq, hD.eq]

/-- Positive definiteness of `stabilizedSystemMatrix A D dt` when `A.PosDef`, `D.PosSemidef`, and
`0 ≤ dt`. -/
theorem posDef_stabilizedSystemMatrix {A D : Matrix (Fin N) (Fin N) ℝ} {dt : ℝ}
    (hA : A.PosDef) (hD : D.PosSemidef) (hdt : 0 ≤ dt) :
    (stabilizedSystemMatrix A D dt).PosDef := hA.add_posSemidef (hD.smul hdt)

/-- Invertibility (`IsUnit`) of `stabilizedSystemMatrix A D dt` when `A.PosDef`, `D.PosSemidef`, and
`0 ≤ dt`. -/
theorem isUnit_stabilizedSystemMatrix {A D : Matrix (Fin N) (Fin N) ℝ} {dt : ℝ}
    (hA : A.PosDef) (hD : D.PosSemidef) (hdt : 0 ≤ dt) :
    IsUnit (stabilizedSystemMatrix A D dt) := (posDef_stabilizedSystemMatrix hA hD hdt).isUnit

/-- Strict coercivity on `discreteZeroMeanSubspace m` of the stabilized $H^{-1}$ system matrix
$\mathbf{A}_{H^{-1},h} + \Delta t\,\mathbf{D}$ for $\Delta t \ge 0$ and $\mathbf{D} \succeq 0$. -/
theorem dotProduct_stabilizedHMinusOne_pos {m : Fin N → ℝ}
    {M_L K D : Matrix (Fin N) (Fin N) ℝ} {dt : ℝ} (hm : ∀ j : Fin N, 0 < m j)
    (hM_L : M_L = Matrix.diagonal m) (hK : K.PosSemidef)
    (hker : ∀ w : Fin N → ℝ, K *ᵥ w = 0 ↔ ∃ c : ℝ, w = fun _ ↦ c)
    (hD : D.PosSemidef) (hdt : 0 ≤ dt) {u : Fin N → ℝ}
    (hu_mem : u ∈ discreteZeroMeanSubspace m) (hu_ne : u ≠ 0) :
    0 < dotProduct u (stabilizedSystemMatrix (discreteHMinusOneMatrix M_L K) D dt *ᵥ u) := by
  have hApos := dotProduct_discreteHMinusOneMatrix_pos hm hM_L hK hker hu_mem hu_ne
  have hDnn : 0 ≤ dotProduct u (D *ᵥ u) := by simpa using hD.dotProduct_mulVec_nonneg u
  rw [stabilizedSystemMatrix_def, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  exact add_pos_of_pos_of_nonneg hApos (mul_nonneg hdt hDnn)

end DiscreteHMinusOneAndStabilization

end Papers.arxiv_2605_11721
