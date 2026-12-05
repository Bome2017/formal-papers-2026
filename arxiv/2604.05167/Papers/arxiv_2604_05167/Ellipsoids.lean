module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Owen Shen, Hung-po Chao, Haihao Lu, Patrick
   Jaillet, "End-to-End Learning of Correlated Operating Reserve Requirements in
   Security-Constrained Economic Dispatch", arXiv:2604.05167, https://arxiv.org/abs/2604.05167.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MinimalCholesky
public import PaperLib.Geometry.Convex.DualCurvature.Aleksandrov
public import PaperLib.Geometry.Convex.LpMinkowski.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.Analysis.Convex.Gauge.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Ellipsoidal Uncertainty Sets, Support Functions, and Matrix Gradients

This module formalizes the ellipsoidal specialization for end-to-end learning of correlated
operating reserve requirements in Lean with standard axioms:

1. **Ellipsoidal gauge and uncertainty sets** (`ellipsoidGauge`, `ellipsoidUnitSet`,
   `ellipsoidSet`): for positive-diagonal lower-triangular Cholesky factors
   `Matrix.IsPosDiagLowerTriangular`, the whitened Euclidean norm `u ↦ ‖L⁻¹ u‖₂`, its sublevel
   sets, nonemptiness, convexity, compactness, interiority of the origin
   (`isOriginConvexBody_ellipsoidUnitSet`), Minkowski gauge identification, positive scaling, and
   central symmetry.
2. **Ellipsoidal support function** (`ellipsoid_support_eq`): closed-form evaluation of the
   support function `w ↦ Convex.supportFun (ellipsoidSet L ρ) w = ρ ‖Lᵀ w‖₂`.
3. **Frobenius matrix gradients** (`hasGradientAt_ellipsoid_support`,
   `hasGradientAt_ellipsoid_gauge`): closed-form Fréchet/Frobenius gradients of the support
   function and gauge with respect to the Cholesky factor `L`.
4. **Trace-normalized lower-triangular projection** (`IsTraceNormalizedCholesky`,
   `projectToCholesky`): lower-triangular diagonal clamping followed by Frobenius trace
   normalization `tr(L Lᵀ) = d`, together with feasibility, fixed-point, and Frobenius metric
   projection properties.

## Main declarations

* `Papers.arxiv_2604_05167.toEuclidean`, `ellipsoidGauge`, `ellipsoidUnitSet`, `ellipsoidSet`,
  `ellipsoidUnitSet_nonempty`, `convex_ellipsoidUnitSet`, `isCompact_ellipsoidUnitSet`,
  `zero_mem_interior_ellipsoidUnitSet`, `gauge_ellipsoidUnitSet_eq`, `ellipsoidSet_eq_smul`,
  `centrallySymmetric_ellipsoidSet`, `isOriginConvexBody_ellipsoidUnitSet`.
* `Papers.arxiv_2604_05167.ellipsoid_support_eq_of_isUnit`,
  `Papers.arxiv_2604_05167.ellipsoid_support_eq`,
  `Papers.arxiv_2604_05167.ellipsoid_support_neg`.
* `Papers.arxiv_2604_05167.hasGradientAt_ellipsoid_support`,
  `Papers.arxiv_2604_05167.hasGradientAt_ellipsoid_support'`,
  `Papers.arxiv_2604_05167.hasGradientAt_sSup_ellipsoidSet`,
  `Papers.arxiv_2604_05167.hasGradientAt_ellipsoid_gauge`.
* `Papers.arxiv_2604_05167.IsTraceNormalizedCholesky`,
  `Papers.arxiv_2604_05167.clampLowerTriangular`,
  `Papers.arxiv_2604_05167.projectToCholesky`,
  `Papers.arxiv_2604_05167.projectToCholesky_isTraceNormalizedCholesky`,
  `Papers.arxiv_2604_05167.projectToCholesky_eq_self`,
  `Papers.arxiv_2604_05167.norm_sub_projectToCholesky_zero_le`.

## Source correspondence

Read against `Pre-print-2.tex` (arXiv:2604.05167):

* Section III.E (`eq:uset`, lines 387–399): `Matrix.IsPosDiagLowerTriangular`, `ellipsoidGauge`,
  `ellipsoidUnitSet`, `ellipsoidSet`, `IsTraceNormalizedCholesky`.
* Section IV (`alg:main`, line 439): `projectToCholesky`,
  `projectToCholesky_isTraceNormalizedCholesky`, `norm_sub_projectToCholesky_zero_le`.
* Appendix D (`prop:ellipsoid-support`, lines 777–783): `ellipsoid_support_eq`.
* Appendix D (`prop:ellipsoid-grads`, lines 785–796): `hasGradientAt_ellipsoid_support`,
  `hasGradientAt_ellipsoid_support'`, `hasGradientAt_ellipsoid_gauge`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators InnerProductSpace Matrix Pointwise Topology

namespace Papers.arxiv_2604_05167

/-! ### Invertible Cholesky vector-cancellation helpers -/

section CholeskyHelpers

private lemma inv_mulVec_ne_zero_of_isUnit {d : ℕ} {L : Matrix (Fin d) (Fin d) ℝ}
    (hL : IsUnit L) {u : Fin d → ℝ} (hu : u ≠ 0) : L⁻¹ *ᵥ u ≠ 0 := by
  intro hzero
  have hdet : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hL
  have hmul : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L hdet
  apply hu
  calc
    u = (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ u := (Matrix.one_mulVec u).symm
    _ = (L * L⁻¹) *ᵥ u := by rw [hmul]
    _ = L *ᵥ (L⁻¹ *ᵥ u) := (Matrix.mulVec_mulVec u L L⁻¹).symm
    _ = 0 := by rw [hzero, Matrix.mulVec_zero]

private lemma transpose_mulVec_ne_zero_of_isUnit {d : ℕ} {L : Matrix (Fin d) (Fin d) ℝ}
    (hL : IsUnit L) {w : Fin d → ℝ} (hw : w ≠ 0) : Lᵀ *ᵥ w ≠ 0 := by
  intro hzero
  have hdet : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hL
  have hinvt : (L⁻¹)ᵀ * Lᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv L hdet, Matrix.transpose_one]
  apply hw
  calc
    w = (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ w := (Matrix.one_mulVec w).symm
    _ = ((L⁻¹)ᵀ * Lᵀ) *ᵥ w := by rw [hinvt]
    _ = (L⁻¹)ᵀ *ᵥ (Lᵀ *ᵥ w) := (Matrix.mulVec_mulVec w (L⁻¹)ᵀ Lᵀ).symm
    _ = 0 := by rw [hzero, Matrix.mulVec_zero]

end CholeskyHelpers

/-! ### Ellipsoidal gauge and uncertainty sets -/

section EllipsoidSets

/-- Continuous linear equivalence identifying coordinate vectors `Fin d → ℝ` with
`EuclideanSpace ℝ (Fin d)`. -/
def toEuclidean {d : ℕ} : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm

@[simp]
theorem toEuclidean_ofLp {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) : toEuclidean u.ofLp = u :=
  rfl

@[simp]
theorem ofLp_toEuclidean {d : ℕ} (x : Fin d → ℝ) : (toEuclidean x).ofLp = x :=
  rfl

/-- The ellipsoidal gauge `s_L(u) = ‖L⁻¹ u‖₂` associated with a matrix `L`. -/
def ellipsoidGauge {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (L⁻¹ *ᵥ u.ofLp)‖

/-- Definitional unfolding of `ellipsoidGauge`. -/
theorem ellipsoidGauge_def {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    ellipsoidGauge L u = ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (L⁻¹ *ᵥ u.ofLp)‖ :=
  rfl

/-- The unit ellipsoidal uncertainty set `U_{L, 1} = {u | s_L(u) ≤ 1}`. -/
def ellipsoidUnitSet {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {u | ellipsoidGauge L u ≤ 1}

/-- Membership characterization for `ellipsoidUnitSet`. -/
@[simp]
theorem mem_ellipsoidUnitSet_iff {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    u ∈ ellipsoidUnitSet L ↔ ellipsoidGauge L u ≤ 1 :=
  Iff.rfl

/-- The scaled ellipsoidal uncertainty set `U_{L, ρ} = {u | s_L(u) ≤ ρ}`. -/
def ellipsoidSet {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) (ρ : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {u | ellipsoidGauge L u ≤ ρ}

/-- Membership characterization for `ellipsoidSet`. -/
@[simp]
theorem mem_ellipsoidSet_iff {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    u ∈ ellipsoidSet L ρ ↔ ellipsoidGauge L u ≤ ρ :=
  Iff.rfl

/-- At radius `1`, `ellipsoidSet L 1` coincides with `ellipsoidUnitSet L`. -/
@[simp]
theorem ellipsoidSet_one {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) :
    ellipsoidSet L 1 = ellipsoidUnitSet L :=
  rfl

/-- The ellipsoidal gauge is everywhere nonnegative. -/
theorem ellipsoidGauge_nonneg {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) : 0 ≤ ellipsoidGauge L u :=
  norm_nonneg _

/-- The ellipsoidal gauge vanishes at the origin. -/
@[simp]
theorem ellipsoidGauge_zero {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) :
    ellipsoidGauge L 0 = 0 := by
  simp [ellipsoidGauge]

private def mulVecLM {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun v := toEuclidean (A *ᵥ v.ofLp)
  map_add' x y := by
    change toEuclidean (A *ᵥ (x.ofLp + y.ofLp)) =
      toEuclidean (A *ᵥ x.ofLp) + toEuclidean (A *ᵥ y.ofLp)
    rw [Matrix.mulVec_add, map_add]
  map_smul' c x := by
    change toEuclidean (A *ᵥ (c • x.ofLp)) = c • toEuclidean (A *ᵥ x.ofLp)
    rw [Matrix.mulVec_smul, map_smul]

private def mulVecCLM {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap (mulVecLM A)

@[simp]
private theorem mulVecCLM_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    mulVecCLM A v = toEuclidean (A *ᵥ v.ofLp) :=
  rfl

/-- Positive homogeneity in absolute value for `ellipsoidGauge`. -/
theorem ellipsoidGauge_smul {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    ellipsoidGauge L (c • u) = |c| * ellipsoidGauge L u := by
  change ‖mulVecCLM L⁻¹ (c • u)‖ = |c| * ‖mulVecCLM L⁻¹ u‖
  rw [map_smul, norm_smul, Real.norm_eq_abs]

/-- Negation invariance of `ellipsoidGauge`. -/
theorem ellipsoidGauge_neg {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    ellipsoidGauge L (-u) = ellipsoidGauge L u := by
  simpa using ellipsoidGauge_smul L (-1) u

/-- For a Cholesky factor `L`, `ellipsoidGauge L u` is strictly positive if and only if
`u ≠ 0`. -/
theorem ellipsoidGauge_pos_iff {d : ℕ} {L : Matrix (Fin d) (Fin d) ℝ}
    (hL : L.IsPosDiagLowerTriangular) {u : EuclideanSpace ℝ (Fin d)} :
    0 < ellipsoidGauge L u ↔ u ≠ 0 := by
  rw [ellipsoidGauge_def, norm_pos_iff]
  refine ⟨fun h hu ↦ h (by simp [hu]), fun hu ↦ ?_⟩
  intro hzero
  have hofLp : L⁻¹ *ᵥ u.ofLp = 0 := by
    have h1 := congrArg WithLp.ofLp hzero
    simpa using h1
  have huofLp : u.ofLp ≠ 0 := fun h ↦ hu (by ext i; exact congrFun h i)
  exact inv_mulVec_ne_zero_of_isUnit hL.isUnit huofLp hofLp

/-- The unit ellipsoid contains the origin and is therefore nonempty. -/
theorem ellipsoidUnitSet_nonempty {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) :
    (ellipsoidUnitSet L).Nonempty :=
  ⟨0, by simp⟩

/-- The unit ellipsoid is convex. -/
theorem convex_ellipsoidUnitSet {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) :
    Convex ℝ (ellipsoidUnitSet L) := by
  have hpre : ellipsoidUnitSet L = mulVecLM L⁻¹ ⁻¹' Metric.closedBall 0 1 := by
    ext u
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    rfl
  rw [hpre]
  exact (convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).linear_preimage (mulVecLM L⁻¹)

/-- For a Cholesky factor `L`, the unit ellipsoid is the image of the closed Euclidean unit
ball under `v ↦ toEuclidean (L *ᵥ v.ofLp)` and is therefore compact. -/
theorem isCompact_ellipsoidUnitSet {d : ℕ} {L : Matrix (Fin d) (Fin d) ℝ}
    (hL : L.IsPosDiagLowerTriangular) : IsCompact (ellipsoidUnitSet L) := by
  have hmul : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L hL.isUnit_det
  have hinv : L⁻¹ * L = 1 := Matrix.nonsing_inv_mul L hL.isUnit_det
  have himg : ellipsoidUnitSet L = mulVecCLM L '' Metric.closedBall 0 1 := by
    ext u
    simp only [mem_ellipsoidUnitSet_iff, ellipsoidGauge_def, Set.mem_image,
      Metric.mem_closedBall, dist_zero_right, mulVecCLM_apply]
    constructor
    · intro hu
      refine ⟨toEuclidean (L⁻¹ *ᵥ u.ofLp), hu, ?_⟩
      simp [Matrix.mulVec_mulVec, hmul]
    · rintro ⟨v, hv, rfl⟩
      simpa [Matrix.mulVec_mulVec, hinv] using hv
  rw [himg]
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).image (mulVecCLM L).continuous

/-- The unit ellipsoid contains the origin in its interior. -/
theorem zero_mem_interior_ellipsoidUnitSet {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (ellipsoidUnitSet L) := by
  rw [mem_interior_iff_mem_nhds]
  have hpre : ellipsoidUnitSet L = mulVecCLM L⁻¹ ⁻¹' Metric.closedBall 0 1 := by
    ext u
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    rfl
  rw [hpre]
  refine (mulVecCLM L⁻¹).continuous.continuousAt.preimage_mem_nhds ?_
  simpa using Metric.closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one

/-- The Minkowski gauge of `ellipsoidUnitSet L` equals `ellipsoidGauge L`. -/
theorem gauge_ellipsoidUnitSet_eq {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    gauge (ellipsoidUnitSet L) u = ellipsoidGauge L u := by
  have hpre : ellipsoidUnitSet L = mulVecLM L⁻¹ ⁻¹' Metric.closedBall 0 1 := by
    ext x
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    rfl
  rw [hpre, LinearMap.gauge_preimage, gauge_closedBall zero_le_one, div_one]
  rfl

/-- For `0 < ρ`, the scaled ellipsoid `ellipsoidSet L ρ` equals `ρ • ellipsoidUnitSet L`. -/
theorem ellipsoidSet_eq_smul {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ellipsoidSet L ρ = ρ • ellipsoidUnitSet L := by
  ext u
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hρ.ne', mem_ellipsoidSet_iff,
    mem_ellipsoidUnitSet_iff, ellipsoidGauge_smul, abs_of_pos (inv_pos.mpr hρ),
    inv_mul_le_iff₀ hρ, mul_one]

/-- Every ellipsoidal uncertainty set is centrally symmetric (`-U = U`). -/
theorem centrallySymmetric_ellipsoidSet {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) (ρ : ℝ) :
    -ellipsoidSet L ρ = ellipsoidSet L ρ := by
  ext u
  rw [Set.mem_neg, mem_ellipsoidSet_iff, mem_ellipsoidSet_iff, ellipsoidGauge_neg]

/-- Combined origin-convex-body regularity of the unit ellipsoid for a Cholesky factor `L`. -/
theorem isOriginConvexBody_ellipsoidUnitSet {d : ℕ} {L : Matrix (Fin d) (Fin d) ℝ}
    (hL : L.IsPosDiagLowerTriangular) :
    Convex.IsOriginConvexBody (ellipsoidUnitSet L) :=
  ⟨isCompact_ellipsoidUnitSet hL, convex_ellipsoidUnitSet L, zero_mem_interior_ellipsoidUnitSet L⟩

end EllipsoidSets

/-! ### Ellipsoidal support function -/

section EllipsoidSupport

private lemma inner_toEuclidean_eq_dotProduct {d : ℕ} (x y : Fin d → ℝ) :
    ⟪toEuclidean x, toEuclidean y⟫_ℝ = x ⬝ᵥ y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct_comm]

/-- Support function formula for `ellipsoidSet M ρ` whenever `M` is an invertible matrix. -/
theorem ellipsoid_support_eq_of_isUnit {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : IsUnit M) {ρ : ℝ} (hρ : 0 < ρ) (w : EuclideanSpace ℝ (Fin d)) :
    Convex.supportFun (ellipsoidSet M ρ) w =
      ρ * ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (Mᵀ *ᵥ w.ofLp)‖ := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hmul_inv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  have hinv_mul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet
  set y : EuclideanSpace ℝ (Fin d) := toEuclidean (Mᵀ *ᵥ w.ofLp)
  have himg : (fun u ↦ ⟪u, w⟫_ℝ) '' ellipsoidSet M ρ =
      (fun v ↦ ⟪v, y⟫_ℝ) '' Metric.closedBall 0 ρ := by
    ext r
    simp only [Set.mem_image, mem_ellipsoidSet_iff, ellipsoidGauge_def,
      Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨toEuclidean (M⁻¹ *ᵥ u.ofLp), hu, ?_⟩
      dsimp only [y]
      change ⟪toEuclidean (M⁻¹ *ᵥ u.ofLp), toEuclidean (Mᵀ *ᵥ w.ofLp)⟫_ℝ =
        ⟪toEuclidean u.ofLp, toEuclidean w.ofLp⟫_ℝ
      rw [inner_toEuclidean_eq_dotProduct, inner_toEuclidean_eq_dotProduct,
        dotProduct_comm _ (Mᵀ *ᵥ w.ofLp), dotProduct_comm u.ofLp w.ofLp,
        Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        hmul_inv, Matrix.vecMul_one]
    · rintro ⟨v, hv, rfl⟩
      refine ⟨toEuclidean (M *ᵥ v.ofLp), ?_, ?_⟩
      · simpa [Matrix.mulVec_mulVec, hinv_mul] using hv
      · dsimp only [y]
        change ⟪toEuclidean (M *ᵥ v.ofLp), toEuclidean w.ofLp⟫_ℝ =
          ⟪toEuclidean v.ofLp, toEuclidean (Mᵀ *ᵥ w.ofLp)⟫_ℝ
        rw [inner_toEuclidean_eq_dotProduct, inner_toEuclidean_eq_dotProduct,
          dotProduct_comm _ w.ofLp, dotProduct_comm v.ofLp _,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [Convex.supportFun_def, himg, ← Convex.supportFun_def, Convex.supportFun_closedBall hρ.le y]
  rfl

/-- Closed-form support function of the ellipsoidal uncertainty set `U_{L, ρ}`:
`σ_{U_{L, ρ}}(w) = ρ ‖Lᵀ w‖₂`. -/
theorem ellipsoid_support_eq {d : ℕ} {L : Matrix (Fin d) (Fin d) ℝ}
    (hL : L.IsPosDiagLowerTriangular) {ρ : ℝ} (hρ : 0 < ρ)
    (w : EuclideanSpace ℝ (Fin d)) :
    Convex.supportFun (ellipsoidSet L ρ) w =
      ρ * ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (Lᵀ *ᵥ w.ofLp)‖ :=
  ellipsoid_support_eq_of_isUnit hL.isUnit hρ w

/-- Symmetry of the ellipsoidal support function under negation of the direction vector. -/
theorem ellipsoid_support_neg {d : ℕ} {L : Matrix (Fin d) (Fin d) ℝ}
    (hL : L.IsPosDiagLowerTriangular) {ρ : ℝ} (hρ : 0 < ρ)
    (w : EuclideanSpace ℝ (Fin d)) :
    Convex.supportFun (ellipsoidSet L ρ) (-w) = Convex.supportFun (ellipsoidSet L ρ) w := by
  rw [ellipsoid_support_eq hL hρ (-w), ellipsoid_support_eq hL hρ w]
  have hneg : (-w).ofLp = -w.ofLp := rfl
  rw [hneg, Matrix.mulVec_neg, map_neg, norm_neg]

end EllipsoidSupport


/-! ### Ellipsoidal matrix gradients -/

section EllipsoidGradients

open scoped Matrix.Norms.Frobenius

/-- Local Frobenius topological space instance for `d × d` real matrices. -/
local instance (priority := 1100) instTopMatrixFrobEllipsoids {d : ℕ} :
    TopologicalSpace (Matrix (Fin d) (Fin d) ℝ) :=
  Matrix.frobeniusSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

/-- Local Frobenius additive commutative monoid instance for `d × d` real matrices. -/
local instance (priority := 1100) instAddCommMonoidMatrixFrobEllipsoids {d : ℕ} :
    AddCommMonoid (Matrix (Fin d) (Fin d) ℝ) :=
  Matrix.frobeniusSeminormedAddCommGroup.toAddCommMonoid

/-- Local Frobenius normed space instance for `d × d` real matrices. -/
local instance (priority := 1100) instNormedSpaceMatrixFrobEllipsoids {d : ℕ} :
    NormedSpace ℝ (Matrix (Fin d) (Fin d) ℝ) :=
  @InnerProductSpace.toNormedSpace ℝ (Matrix (Fin d) (Fin d) ℝ) _
    Matrix.frobeniusSeminormedAddCommGroup Matrix.frobeniusInnerProductSpace

/-- Local Frobenius real module instance for `d × d` real matrices. -/
local instance (priority := 1100) instModuleMatrixFrobEllipsoids {d : ℕ} :
    Module ℝ (Matrix (Fin d) (Fin d) ℝ) :=
  (@InnerProductSpace.toNormedSpace ℝ (Matrix (Fin d) (Fin d) ℝ) _
    Matrix.frobeniusSeminormedAddCommGroup Matrix.frobeniusInnerProductSpace).toModule

/-- Local Frobenius completeness instance for `d × d` real matrices. -/
local instance (priority := 1100) instCompleteSpaceMatrixFrobEllipsoids {d : ℕ} :
    @CompleteSpace (Matrix (Fin d) (Fin d) ℝ)
      Matrix.frobeniusNormedAddCommGroup.toUniformSpace :=
  @complete_of_proper (Matrix (Fin d) (Fin d) ℝ)
    Matrix.frobeniusNormedAddCommGroup.toPseudoMetricSpace
    (@FiniteDimensional.proper ℝ _ (Matrix (Fin d) (Fin d) ℝ)
      Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace _
      Module.Finite.matrix)

private lemma frobenius_inner_vecMulVec {d : ℕ} (a b : Fin d → ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) :
    ⟪Matrix.vecMulVec a b, H⟫_ℝ = a ⬝ᵥ (H *ᵥ b) := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma vecMulVec_mul_right {d : ℕ} (w : Fin d → ℝ) (L : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.vecMulVec w w * L = Matrix.vecMulVec w (Lᵀ *ᵥ w) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma transpose_mul_vecMulVec {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) :
    Aᵀ * Matrix.vecMulVec z z = Matrix.vecMulVec (Aᵀ *ᵥ z) z := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.sum_mul, mul_assoc]

private lemma frobenius_inner_smul_left {d : ℕ} (c : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    ⟪c • A, B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_assoc]

private lemma frobenius_inner_smul_right {d : ℕ} (c : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    ⟪A, c • B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, frobenius_inner_smul_left, real_inner_comm]

private lemma frobenius_norm_sq_eq_sum_sq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin d, ∑ j : Fin d, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp_rw [sq]

private lemma norm_toEuclidean_transpose_mulVec_le {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℝ) :
    ‖toEuclidean (Mᵀ *ᵥ w)‖ ≤ ‖toEuclidean w‖ * ‖M‖ := by
  have hsq : ‖toEuclidean (Mᵀ *ᵥ w)‖ ^ 2 ≤ (‖toEuclidean w‖ * ‖M‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      frobenius_norm_sq_eq_sum_sq]
    simp only [Real.norm_eq_abs, sq_abs, ofLp_toEuclidean, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply]
    calc
      ∑ i : Fin d, (∑ j : Fin d, M j i * w j) ^ 2
          ≤ ∑ i : Fin d, (∑ j : Fin d, M j i ^ 2) * (∑ j : Fin d, w j ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M · i) w
      _ = (∑ j : Fin d, w j ^ 2) * ∑ i : Fin d, ∑ j : Fin d, M j i ^ 2 := by
        rw [← Finset.sum_mul, mul_comm]
      _ = (∑ j : Fin d, w j ^ 2) * ∑ i : Fin d, ∑ j : Fin d, M i j ^ 2 := by
        rw [Finset.sum_comm]
  exact abs_le_of_sq_le_sq' hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _)) |>.2

private def mkFrobeniusCLM {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Matrix (Fin d) (Fin d) ℝ → F)
    (hadd : ∀ A B : Matrix (Fin d) (Fin d) ℝ,
      f (Matrix.of fun i j ↦ A i j + B i j) = f A + f B)
    (hsmul : ∀ (c : ℝ) (A : Matrix (Fin d) (Fin d) ℝ),
      f (Matrix.of fun i j ↦ c * A i j) = c • f A)
    (C : ℝ) (hbound : ∀ A, ‖f A‖ ≤ C * ‖A‖) :=
  let fLM : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] F :=
    { toFun := f
      map_add' := fun A B ↦ by
        have hAB : (A + B : Matrix (Fin d) (Fin d) ℝ) =
            Matrix.of (fun i j ↦ A i j + B i j) := by
          ext i j; rfl
        rw [hAB]
        exact hadd A B
      map_smul' := fun c A ↦ by
        trans f (Matrix.of fun i j ↦ c * A i j)
        · congr 1
          refine ext_inner_right ℝ fun B ↦ ?_
          rw [inner_smul_left, conj_trivial, Matrix.frobenius_real_inner_eq_sum_mul,
            Matrix.frobenius_real_inner_eq_sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [mul_assoc]
        · exact hsmul c A }
  fLM.mkContinuous C hbound

private def transposeMulVecCLM {d : ℕ} (w : Fin d → ℝ) :=
  mkFrobeniusCLM (d := d) (F := EuclideanSpace ℝ (Fin d))
    (fun M ↦ toEuclidean (Mᵀ *ᵥ w))
    (fun A B ↦ by
      change toEuclidean ((A + B)ᵀ *ᵥ w) = toEuclidean (Aᵀ *ᵥ w) + toEuclidean (Bᵀ *ᵥ w)
      rw [Matrix.transpose_add, Matrix.add_mulVec, map_add])
    (fun c A ↦ by
      change toEuclidean ((c • A)ᵀ *ᵥ w) = c • toEuclidean (Aᵀ *ᵥ w)
      rw [Matrix.transpose_smul, Matrix.smul_mulVec, map_smul])
    ‖toEuclidean w‖
    (fun M ↦ norm_toEuclidean_transpose_mulVec_le M w)

/-- Frobenius gradient of the ellipsoidal support function `M ↦ ρ ‖Mᵀ w‖₂` at a Cholesky
factor `L` for `w ≠ 0`, expressed as `(ρ / ‖Lᵀ w‖₂) • (Matrix.vecMulVec w.ofLp (Lᵀ *ᵥ w.ofLp))`. -/
theorem hasGradientAt_ellipsoid_support' {d : ℕ} {L : Matrix (Fin d) (Fin d) ℝ}
    (hL : L.IsPosDiagLowerTriangular) {ρ : ℝ}
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ≠ 0) :
    HasGradientAt
      (fun M : Matrix (Fin d) (Fin d) ℝ ↦
        ρ * ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (Mᵀ *ᵥ w.ofLp)‖)
      ((ρ / ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (Lᵀ *ᵥ w.ofLp)‖) •
        Matrix.vecMulVec w.ofLp (Lᵀ *ᵥ w.ofLp))
      L := by
  let φ := transposeMulVecCLM w.ofLp
  set y : EuclideanSpace ℝ (Fin d) := φ L
  have hwofLp : w.ofLp ≠ 0 := fun h ↦ hw (by ext i; exact congrFun h i)
  have hy : y ≠ 0 := by
    intro hy0
    have h1 : Lᵀ *ᵥ w.ofLp = 0 :=
      funext fun i ↦ congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i) hy0
    exact transpose_mulVec_ne_zero_of_isUnit hL.isUnit hwofLp h1
  have hnorm : HasFDerivAt (norm : EuclideanSpace ℝ (Fin d) → ℝ)
      (‖y‖⁻¹ • innerSL ℝ y) y :=
    TauCeti.hasFDerivAt_norm_of_ne hy
  have hcomp : HasFDerivAt (fun M : Matrix (Fin d) (Fin d) ℝ ↦ ‖φ M‖)
      ((‖y‖⁻¹ • innerSL ℝ y).comp φ) L :=
    hnorm.comp L φ.hasFDerivAt
  have hscaled : HasFDerivAt (fun M : Matrix (Fin d) (Fin d) ℝ ↦ ρ * ‖φ M‖)
      (ρ • ((‖y‖⁻¹ • innerSL ℝ y).comp φ)) L :=
    hcomp.const_mul ρ
  have hdual : InnerProductSpace.toDual ℝ (Matrix (Fin d) (Fin d) ℝ)
      ((ρ / ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (Lᵀ *ᵥ w.ofLp)‖) •
        Matrix.vecMulVec w.ofLp (Lᵀ *ᵥ w.ofLp)) =
      ρ • ((‖y‖⁻¹ • innerSL ℝ y).comp φ) := by
    refine ContinuousLinearMap.ext fun H ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, smul_apply, coe_innerSL_apply, smul_eq_mul]
    change ⟪(ρ / ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (Lᵀ *ᵥ w.ofLp)‖) •
      Matrix.vecMulVec w.ofLp (Lᵀ *ᵥ w.ofLp), H⟫_ℝ = _
    rw [frobenius_inner_smul_left, frobenius_inner_vecMulVec]
    have hinner : ⟪toEuclidean (Lᵀ *ᵥ w.ofLp), toEuclidean (Hᵀ *ᵥ w.ofLp)⟫_ℝ =
        w.ofLp ⬝ᵥ (H *ᵥ (Lᵀ *ᵥ w.ofLp)) := by
      rw [inner_toEuclidean_eq_dotProduct, dotProduct_comm, Matrix.mulVec_transpose,
        ← Matrix.dotProduct_mulVec]
    change (ρ / ‖y‖) * (w.ofLp ⬝ᵥ (H *ᵥ (Lᵀ *ᵥ w.ofLp))) =
      ρ * (‖y‖⁻¹ * ⟪y, toEuclidean (Hᵀ *ᵥ w.ofLp)⟫_ℝ)
    rw [← hinner]
    change (ρ / ‖y‖) * ⟪y, toEuclidean (Hᵀ *ᵥ w.ofLp)⟫_ℝ =
      ρ * (‖y‖⁻¹ * ⟪y, toEuclidean (Hᵀ *ᵥ w.ofLp)⟫_ℝ)
    ring
  rw [hasGradientAt_iff_hasFDerivAt, hdual]
  exact hscaled

/-- Frobenius gradient of the ellipsoidal support function `M ↦ ρ ‖Mᵀ w‖₂` at a Cholesky
factor `L` for `w ≠ 0`, expressed as `(ρ / ‖Lᵀ w‖₂) • (Matrix.vecMulVec w.ofLp w.ofLp * L)`. -/
theorem hasGradientAt_ellipsoid_support {d : ℕ} {L : Matrix (Fin d) (Fin d) ℝ}
    (hL : L.IsPosDiagLowerTriangular) {ρ : ℝ}
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ≠ 0) :
    HasGradientAt
      (fun M : Matrix (Fin d) (Fin d) ℝ ↦
        ρ * ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (Mᵀ *ᵥ w.ofLp)‖)
      ((ρ / ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (Lᵀ *ᵥ w.ofLp)‖) •
        (Matrix.vecMulVec w.ofLp w.ofLp * L))
      L := by
  rw [vecMulVec_mul_right w.ofLp L]
  exact hasGradientAt_ellipsoid_support' hL hw

private lemma tendsto_finset_sum_real {ι α : Type*} (s : Finset ι)
    {l : Filter α} {f : ι → α → ℝ} {b : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (𝓝 (b i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_finset_prod_real {ι α : Type*} (s : Finset ι)
    {l : Filter α} {f : ι → α → ℝ} {b : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (𝓝 (b i))) :
    Filter.Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_matrix_apply {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    Filter.Tendsto (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i j) (𝓝 L) (𝓝 (L i j)) := by
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  refine ⟨ε, hε, fun {M} hM ↦ ?_⟩
  rw [Real.dist_eq, ← Matrix.sub_apply]
  exact (Matrix.norm_apply_le_frobenius_norm (M - L) i j).trans_lt
    (by simpa [dist_eq_norm] using hM)

private lemma tendsto_matrix_det {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) :
    Filter.Tendsto (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M.det) (𝓝 L) (𝓝 L.det) := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  refine tendsto_finset_sum_real Finset.univ fun σ _ ↦ Filter.Tendsto.const_mul _ ?_
  exact tendsto_finset_prod_real Finset.univ fun i _ ↦ tendsto_matrix_apply L (σ i) i

/-- Frobenius gradient of the actual support function `M ↦ Convex.supportFun (ellipsoidSet M ρ) w`
at a Cholesky factor `L` for `0 < ρ` and `w ≠ 0`. -/
theorem hasGradientAt_sSup_ellipsoidSet {d : ℕ} {L : Matrix (Fin d) (Fin d) ℝ}
    (hL : L.IsPosDiagLowerTriangular) {ρ : ℝ} (hρ : 0 < ρ)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ≠ 0) :
    HasGradientAt
      (fun M : Matrix (Fin d) (Fin d) ℝ ↦ Convex.supportFun (ellipsoidSet M ρ) w)
      ((ρ / ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (Lᵀ *ᵥ w.ofLp)‖) •
        (Matrix.vecMulVec w.ofLp w.ofLp * L))
      L := by
  refine (hasGradientAt_ellipsoid_support hL hw).congr_of_eventuallyEq ?_
  filter_upwards [(tendsto_matrix_det L).eventually_ne hL.det_pos.ne'] with M hM
  exact ellipsoid_support_eq_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hM)) hρ w

private lemma tendsto_matrix_adjugate_apply {d : ℕ}
    (L : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    Filter.Tendsto (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M.adjugate i j)
      (𝓝 L) (𝓝 (L.adjugate i j)) := by
  simp only [Matrix.adjugate_apply, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  refine tendsto_finset_sum_real Finset.univ fun σ _ ↦ Filter.Tendsto.const_mul _ ?_
  refine tendsto_finset_prod_real Finset.univ fun k _ ↦ ?_
  by_cases h : σ k = j
  · simp [Matrix.updateRow_apply, h]
  · simp only [Matrix.updateRow_apply, h, ↓reduceIte]
    exact tendsto_matrix_apply L (σ k) k

private lemma tendsto_norm_inv_sub_inv {d : ℕ} {L : Matrix (Fin d) (Fin d) ℝ}
    (hL : L.det ≠ 0) :
    Filter.Tendsto (fun H : Matrix (Fin d) (Fin d) ℝ ↦ ‖(L + H)⁻¹ - L⁻¹‖) (𝓝 0) (𝓝 0) := by
  have hadd : Filter.Tendsto (fun H : Matrix (Fin d) (Fin d) ℝ ↦ L + H) (𝓝 0) (𝓝 L) := by
    simpa using (tendsto_const_nhds (x := L)).add
      (Filter.tendsto_id (x := 𝓝 (0 : Matrix (Fin d) (Fin d) ℝ)))
  have hentry : ∀ i j : Fin d,
      Filter.Tendsto (fun H : Matrix (Fin d) (Fin d) ℝ ↦ ((L + H)⁻¹ - L⁻¹) i j)
        (𝓝 0) (𝓝 0) := by
    intro i j
    have hdet : Filter.Tendsto (fun H : Matrix (Fin d) (Fin d) ℝ ↦ ((L + H).det)⁻¹)
        (𝓝 0) (𝓝 (L.det)⁻¹) :=
      ((tendsto_matrix_det L).comp hadd).inv₀ hL
    have hadj : Filter.Tendsto (fun H : Matrix (Fin d) (Fin d) ℝ ↦ (L + H).adjugate i j)
        (𝓝 0) (𝓝 (L.adjugate i j)) :=
      (tendsto_matrix_adjugate_apply L i j).comp hadd
    have hinv_ij : ∀ M : Matrix (Fin d) (Fin d) ℝ, M⁻¹ i j = (M.det)⁻¹ * M.adjugate i j := by
      intro M
      simp [Matrix.inv_def, smul_eq_mul]
    simp_rw [Matrix.sub_apply, hinv_ij]
    simpa using (hdet.mul hadj).sub_const ((L.det)⁻¹ * L.adjugate i j)
  have hsq : Filter.Tendsto
      (fun H : Matrix (Fin d) (Fin d) ℝ ↦ ∑ i : Fin d, ∑ j : Fin d, ((L + H)⁻¹ - L⁻¹) i j ^ 2)
      (𝓝 0) (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _i : Fin d, ∑ _j : Fin d, (0 : ℝ) ^ 2 := by simp
    rw [h0]
    exact tendsto_finset_sum_real Finset.univ fun i _ ↦
      tendsto_finset_sum_real Finset.univ fun j _ ↦ (hentry i j).pow 2
  have hsqrt : Filter.Tendsto
      (fun H : Matrix (Fin d) (Fin d) ℝ ↦
        √(∑ i : Fin d, ∑ j : Fin d, ((L + H)⁻¹ - L⁻¹) i j ^ 2))
      (𝓝 0) (𝓝 0) := by
    simpa using hsq.sqrt
  refine hsqrt.congr fun H ↦ ?_
  rw [← Real.sqrt_sq (norm_nonneg ((L + H)⁻¹ - L⁻¹)), frobenius_norm_sq_eq_sum_sq]

private def leftRightMulCLM {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :=
  mkFrobeniusCLM (d := d) (F := Matrix (Fin d) (Fin d) ℝ)
    (fun H ↦ -(A * H * B))
    (fun X Y ↦ by
      change -(A * (X + Y) * B) = -(A * X * B) + -(A * Y * B)
      simp only [Matrix.mul_add, Matrix.add_mul, neg_add])
    (fun c X ↦ by
      refine ext_inner_right ℝ fun M ↦ ?_
      rw [inner_smul_left, conj_trivial, Matrix.frobenius_real_inner_eq_sum_mul,
        Matrix.frobenius_real_inner_eq_sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.of_apply,
        Finset.sum_mul, Finset.mul_sum, neg_mul, mul_neg]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      ring)
    (‖A‖ * ‖B‖)
    (fun H ↦ by
      rw [norm_neg]
      calc
        ‖A * H * B‖ ≤ ‖A * H‖ * ‖B‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ (‖A‖ * ‖H‖) * ‖B‖ :=
          mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
        _ = (‖A‖ * ‖B‖) * ‖H‖ := by ring)

private lemma hasFDerivAt_nonsing_inv {d : ℕ} {L : Matrix (Fin d) (Fin d) ℝ}
    (hL : L.IsPosDiagLowerTriangular) :
    HasFDerivAt (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M⁻¹)
      (leftRightMulCLM L⁻¹ L⁻¹) L := by
  refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  have hadd : Filter.Tendsto (fun H : Matrix (Fin d) (Fin d) ℝ ↦ L + H) (𝓝 0) (𝓝 L) := by
    simpa using (tendsto_const_nhds (x := L)).add
      (Filter.tendsto_id (x := 𝓝 (0 : Matrix (Fin d) (Fin d) ℝ)))
  have hmem_det : ∀ᶠ H in 𝓝 (0 : Matrix (Fin d) (Fin d) ℝ), (L + H).det ≠ 0 :=
    ((tendsto_matrix_det L).comp hadd).eventually_ne hL.det_pos.ne'
  have hnorm_tendsto : Filter.Tendsto
      (fun H : Matrix (Fin d) (Fin d) ℝ ↦ ‖(L + H)⁻¹ - L⁻¹‖ * ‖L⁻¹‖) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_norm_inv_sub_inv hL.det_pos.ne').mul_const ‖L⁻¹‖
  have hmem_bound : ∀ᶠ H in 𝓝 (0 : Matrix (Fin d) (Fin d) ℝ),
      ‖(L + H)⁻¹ - L⁻¹‖ * ‖L⁻¹‖ ≤ c := by
    filter_upwards [hnorm_tendsto.eventually (Metric.ball_mem_nhds 0 hc)] with H hH
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at hH
    exact hH.le
  filter_upwards [hmem_det, hmem_bound] with H hdet hbound
  have hLH_inv : (L + H)⁻¹ * (L + H) = 1 :=
    Matrix.nonsing_inv_mul (L + H) (isUnit_iff_ne_zero.mpr hdet)
  have hrem : (L + H)⁻¹ - L⁻¹ - leftRightMulCLM L⁻¹ L⁻¹ H =
      -(((L + H)⁻¹ - L⁻¹) * H * L⁻¹) := by
    change (L + H)⁻¹ - L⁻¹ - (-(L⁻¹ * H * L⁻¹)) = -(((L + H)⁻¹ - L⁻¹) * H * L⁻¹)
    rw [sub_neg_eq_add]
    calc
      (L + H)⁻¹ - L⁻¹ + L⁻¹ * H * L⁻¹
          = (L + H)⁻¹ * (L * L⁻¹) - (L + H)⁻¹ * ((L + H) * L⁻¹) + L⁻¹ * H * L⁻¹ := by
        rw [Matrix.mul_nonsing_inv L hL.isUnit_det, Matrix.mul_one, ← Matrix.mul_assoc,
          hLH_inv, Matrix.one_mul]
      _ = (L + H)⁻¹ * ((L - (L + H)) * L⁻¹) + L⁻¹ * H * L⁻¹ := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = -(((L + H)⁻¹ - L⁻¹) * H * L⁻¹) := by
        have hsub : L - (L + H) = -H := by abel
        rw [hsub]
        simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.sub_mul, Matrix.mul_assoc]
        abel
  rw [hrem, norm_neg]
  calc
    ‖((L + H)⁻¹ - L⁻¹) * H * L⁻¹‖
        ≤ ‖((L + H)⁻¹ - L⁻¹) * H‖ * ‖L⁻¹‖ := Matrix.frobenius_norm_mul _ _
    _ ≤ (‖(L + H)⁻¹ - L⁻¹‖ * ‖H‖) * ‖L⁻¹‖ :=
      mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
    _ = (‖(L + H)⁻¹ - L⁻¹‖ * ‖L⁻¹‖) * ‖H‖ := by ring
    _ ≤ c * ‖H‖ := mul_le_mul_of_nonneg_right hbound (norm_nonneg H)

private def rightMulVecCLM {d : ℕ} (u : Fin d → ℝ) :=
  mkFrobeniusCLM (d := d) (F := EuclideanSpace ℝ (Fin d))
    (fun A ↦ toEuclidean (A *ᵥ u))
    (fun A B ↦ by
      change toEuclidean ((A + B) *ᵥ u) = toEuclidean (A *ᵥ u) + toEuclidean (B *ᵥ u)
      rw [Matrix.add_mulVec, map_add])
    (fun c A ↦ by
      change toEuclidean ((c • A) *ᵥ u) = c • toEuclidean (A *ᵥ u)
      rw [Matrix.smul_mulVec, map_smul])
    ‖toEuclidean u‖
    (fun A ↦ by
      simpa [Matrix.transpose_transpose, Matrix.frobenius_norm_transpose] using
        norm_toEuclidean_transpose_mulVec_le Aᵀ u)

/-- Frobenius gradient of the ellipsoidal gauge `M ↦ ‖M⁻¹ u‖₂` at a Cholesky factor `L`
for `u ≠ 0`. -/
theorem hasGradientAt_ellipsoid_gauge {d : ℕ} {L : Matrix (Fin d) (Fin d) ℝ}
    (hL : L.IsPosDiagLowerTriangular) {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) :
    HasGradientAt
      (fun M : Matrix (Fin d) (Fin d) ℝ ↦ ellipsoidGauge M u)
      (-(1 / ellipsoidGauge L u) •
        ((L⁻¹)ᵀ * Matrix.vecMulVec (L⁻¹ *ᵥ u.ofLp) (L⁻¹ *ᵥ u.ofLp)))
      L := by
  set z : Fin d → ℝ := L⁻¹ *ᵥ u.ofLp
  set v : EuclideanSpace ℝ (Fin d) := toEuclidean z
  have huofLp : u.ofLp ≠ 0 := fun h ↦ hu (by ext i; exact congrFun h i)
  have hz : z ≠ 0 := inv_mulVec_ne_zero_of_isUnit hL.isUnit huofLp
  have hv : v ≠ 0 :=
    fun hv0 ↦ hz (funext fun i ↦ congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i) hv0)
  let ψ := rightMulVecCLM u.ofLp
  have hnorm : HasFDerivAt (norm : EuclideanSpace ℝ (Fin d) → ℝ)
      (‖v‖⁻¹ • innerSL ℝ v) (ψ L⁻¹) := by
    change HasFDerivAt (norm : EuclideanSpace ℝ (Fin d) → ℝ) (‖v‖⁻¹ • innerSL ℝ v) v
    exact TauCeti.hasFDerivAt_norm_of_ne hv
  have hlin : HasFDerivAt (fun M : Matrix (Fin d) (Fin d) ℝ ↦ ψ M⁻¹)
      (ψ.comp (leftRightMulCLM L⁻¹ L⁻¹)) L :=
    ψ.hasFDerivAt.comp L (hasFDerivAt_nonsing_inv hL)
  have hcomp : HasFDerivAt (fun M : Matrix (Fin d) (Fin d) ℝ ↦ ellipsoidGauge M u)
      ((‖v‖⁻¹ • innerSL ℝ v).comp (ψ.comp (leftRightMulCLM L⁻¹ L⁻¹))) L :=
    hnorm.comp L hlin
  have hdual : InnerProductSpace.toDual ℝ (Matrix (Fin d) (Fin d) ℝ)
      (-(1 / ellipsoidGauge L u) •
        ((L⁻¹)ᵀ * Matrix.vecMulVec (L⁻¹ *ᵥ u.ofLp) (L⁻¹ *ᵥ u.ofLp))) =
      (‖v‖⁻¹ • innerSL ℝ v).comp (ψ.comp (leftRightMulCLM L⁻¹ L⁻¹)) := by
    refine ContinuousLinearMap.ext fun H ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, smul_apply, coe_innerSL_apply, smul_eq_mul]
    change ⟪-(1 / ellipsoidGauge L u) •
      ((L⁻¹)ᵀ * Matrix.vecMulVec (L⁻¹ *ᵥ u.ofLp) (L⁻¹ *ᵥ u.ofLp)), H⟫_ℝ = _
    rw [frobenius_inner_smul_left, transpose_mul_vecMulVec, frobenius_inner_vecMulVec]
    have hinner : ⟪v, ψ (leftRightMulCLM L⁻¹ L⁻¹ H)⟫_ℝ =
        -(((L⁻¹)ᵀ *ᵥ z) ⬝ᵥ (H *ᵥ z)) := by
      change ⟪v, toEuclidean ((-(L⁻¹ * H * L⁻¹)) *ᵥ u.ofLp)⟫_ℝ =
        -(((L⁻¹)ᵀ *ᵥ z) ⬝ᵥ (H *ᵥ z))
      rw [Matrix.neg_mulVec, map_neg, inner_neg_right]
      congr 1
      change ⟪toEuclidean z, toEuclidean ((L⁻¹ * H * L⁻¹) *ᵥ u.ofLp)⟫_ℝ =
        ((L⁻¹)ᵀ *ᵥ z) ⬝ᵥ (H *ᵥ z)
      rw [inner_toEuclidean_eq_dotProduct, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec u.ofLp L⁻¹ (H * L⁻¹),
        ← Matrix.mulVec_mulVec u.ofLp H L⁻¹,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have hnorm_eq : ‖v‖ = ellipsoidGauge L u := rfl
    rw [hinner, hnorm_eq]
    ring
  rw [hasGradientAt_iff_hasFDerivAt, hdual]
  exact hcomp

end EllipsoidGradients

/-! ### Trace-normalized lower-triangular projection -/

section TraceNormalizedProjection

/-- A matrix `L` is a trace-normalized Cholesky factor when it is a lower-triangular Cholesky
factor satisfying `tr(L Lᵀ) = d`. -/
def IsTraceNormalizedCholesky {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  L.IsPosDiagLowerTriangular ∧ (L * Lᵀ).trace = d

/-- Definitional characterization of `IsTraceNormalizedCholesky`. -/
theorem isTraceNormalizedCholesky_def {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) :
    IsTraceNormalizedCholesky L ↔ L.IsPosDiagLowerTriangular ∧ (L * Lᵀ).trace = d :=
  Iff.rfl

/-- Simp and grind characterization of `IsTraceNormalizedCholesky`. -/
@[simp, grind =]
theorem isTraceNormalizedCholesky_iff {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) :
    IsTraceNormalizedCholesky L ↔ L.IsPosDiagLowerTriangular ∧ (L * Lᵀ).trace = d :=
  Iff.rfl

/-- Lower-triangular clamping of a matrix `M` with diagonal lower bound `ε_diag`:
sets strict upper-triangular entries (`i < j`) to `0`, diagonal entries to `max ε_diag (M i i)`,
and strict lower-triangular entries (`j < i`) to `M i j`. -/
def clampLowerTriangular {d : ℕ} (ε_diag : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j : Fin d ↦
    if i < j then 0
    else if i = j then max ε_diag (M i i)
    else M i j

/-- Entrywise evaluation of `clampLowerTriangular`. -/
@[simp]
theorem clampLowerTriangular_apply {d : ℕ} (ε_diag : ℝ) (M : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) :
    clampLowerTriangular ε_diag M i j =
      if i < j then 0 else if i = j then max ε_diag (M i i) else M i j :=
  rfl

/-- Projection of a square matrix `M` onto trace-normalized lower-triangular Cholesky factors:
applies lower-triangular clamping with diagonal floor `ε_diag` and rescales by
`√(d / tr(B Bᵀ))`. -/
def projectToCholesky {d : ℕ} (ε_diag : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  let B := clampLowerTriangular ε_diag M
  √((d : ℝ) / (B * Bᵀ).trace) • B

/-- Definitional unfolding of `projectToCholesky`. -/
theorem projectToCholesky_def {d : ℕ} (ε_diag : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    projectToCholesky ε_diag M =
      let B := clampLowerTriangular ε_diag M
      √((d : ℝ) / (B * Bᵀ).trace) • B :=
  rfl

/-- Clamping with `0 < ε_diag` always yields a positive-diagonal lower-triangular matrix. -/
theorem isPosDiagLowerTriangular_clampLowerTriangular {d : ℕ} {ε_diag : ℝ} (hε : 0 < ε_diag)
    (M : Matrix (Fin d) (Fin d) ℝ) :
    (clampLowerTriangular ε_diag M).IsPosDiagLowerTriangular := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hij' : i < j := hij
    simp [hij']
  · simp [lt_of_lt_of_le hε (le_max_left ε_diag (M i i))]

/-- For any positive-diagonal lower-triangular matrix `B` in positive dimension `0 < d`,
`tr(B Bᵀ) > 0`. -/
theorem trace_mul_transpose_pos {d : ℕ} (hd : 0 < d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsPosDiagLowerTriangular) :
    0 < (B * Bᵀ).trace := by
  have htrace : (B * Bᵀ).trace = ∑ i : Fin d, ∑ j : Fin d, B i j * B i j := by
    simp [Matrix.trace, Matrix.mul_apply]
  rw [htrace]
  let i₀ : Fin d := ⟨0, hd⟩
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      0 ≤ ∑ j : Fin d, B i j * B i j :=
    fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (B i j)
  have hpos_i₀ : 0 < ∑ j : Fin d, B i₀ j * B i₀ j := by
    have hle : B i₀ i₀ * B i₀ i₀ ≤ ∑ j : Fin d, B i₀ j * B i₀ j :=
      Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (B i₀ j)) (Finset.mem_univ i₀)
    exact lt_of_lt_of_le (mul_pos (hB.diag_pos i₀) (hB.diag_pos i₀)) hle
  exact lt_of_lt_of_le hpos_i₀ (Finset.single_le_sum hnonneg (Finset.mem_univ i₀))

/-- For `0 < d` and `0 < ε_diag`, `projectToCholesky ε_diag M` is a trace-normalized Cholesky
factor. -/
theorem projectToCholesky_isTraceNormalizedCholesky {d : ℕ} (hd : 0 < d)
    {ε_diag : ℝ} (hε : 0 < ε_diag) (M : Matrix (Fin d) (Fin d) ℝ) :
    IsTraceNormalizedCholesky (projectToCholesky ε_diag M) := by
  rw [projectToCholesky_def]
  set B : Matrix (Fin d) (Fin d) ℝ := clampLowerTriangular ε_diag M
  have hB : B.IsPosDiagLowerTriangular := isPosDiagLowerTriangular_clampLowerTriangular hε M
  have htr_pos : 0 < (B * Bᵀ).trace := trace_mul_transpose_pos hd hB
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  set c : ℝ := √((d : ℝ) / (B * Bᵀ).trace)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hd_pos htr_pos)
  refine ⟨hB.smul hc_pos, ?_⟩
  have hmul : (c • B) * (c • B)ᵀ = (c * c) • (B * Bᵀ) := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [hmul, Matrix.trace_smul, smul_eq_mul, Real.mul_self_sqrt (div_pos hd_pos htr_pos).le,
    div_mul_cancel₀ _ htr_pos.ne']

/-- Any trace-normalized Cholesky factor whose diagonal entries are at least `ε_diag` is a fixed
point of `projectToCholesky ε_diag`. -/
theorem projectToCholesky_eq_self {d : ℕ} (hd : 0 < d) {ε_diag : ℝ}
    {L : Matrix (Fin d) (Fin d) ℝ} (hL : IsTraceNormalizedCholesky L)
    (hdiag : ∀ i : Fin d, ε_diag ≤ L i i) :
    projectToCholesky ε_diag L = L := by
  have hclamp : clampLowerTriangular ε_diag L = L := by
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [hij, hL.1.isLowerTriangular hij]
    · simp [max_eq_right (hdiag i)]
    · simp [hij.not_gt, hij.ne']
  rw [projectToCholesky_def, hclamp]
  dsimp only
  rw [hL.2]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [div_self hd_ne, Real.sqrt_one, one_smul]

/-- The identity matrix is a trace-normalized Cholesky factor in every dimension `d`. -/
theorem isTraceNormalizedCholesky_one {d : ℕ} :
    IsTraceNormalizedCholesky (1 : Matrix (Fin d) (Fin d) ℝ) := by
  refine ⟨Matrix.isPosDiagLowerTriangular_one, ?_⟩
  simp

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_eq_trace {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖A‖ ^ 2 = (A * Aᵀ).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp [Matrix.trace, Matrix.mul_apply]

open scoped Matrix.Norms.Frobenius in
/-- `clampLowerTriangular 0 M` is the Frobenius-norm projection of `M` onto the closed convex
cone of lower-triangular matrices with nonnegative diagonal. -/
theorem norm_sub_clampLowerTriangular_zero_le {d : ℕ} (M L : Matrix (Fin d) (Fin d) ℝ)
    (hLtri : ∀ i j : Fin d, i < j → L i j = 0) (hLdiag : ∀ i : Fin d, 0 ≤ L i i) :
    ‖M - clampLowerTriangular 0 M‖ ^ 2 + ‖clampLowerTriangular 0 M - L‖ ^ 2 ≤
      ‖M - L‖ ^ 2 := by
  set B := clampLowerTriangular 0 M
  have hsq (A : Matrix (Fin d) (Fin d) ℝ) : ‖A‖ ^ 2 = ∑ i : Fin d, ∑ j : Fin d, A i j ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp_rw [sq]
  rw [hsq (M - B), hsq (B - L), hsq (M - L), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [Matrix.sub_apply]
  rcases lt_trichotomy i j with hij | rfl | hij
  · have hB0 : B i j = 0 := by simp [B, hij]
    have hL0 : L i j = 0 := hLtri i j hij
    rw [hB0, hL0]
    ring_nf
    exact le_rfl
  · have hBii : B i i = max 0 (M i i) := by simp [B]
    rw [hBii]
    rcases le_total 0 (M i i) with hm | hm
    · rw [max_eq_right hm]
      ring_nf
      exact le_rfl
    · rw [max_eq_left hm]
      have hprod : 0 ≤ -(M i i * L i i) :=
        neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hm (hLdiag i))
      nlinarith
  · have hBij : B i j = M i j := by simp [B, hij.not_gt, hij.ne']
    rw [hBij]
    ring_nf
    exact le_rfl

open scoped Matrix.Norms.Frobenius in
/-- When `clampLowerTriangular 0 M ≠ 0` and `0 < d`, `projectToCholesky 0 M` minimizes the
Frobenius distance `‖M - L‖` over all lower-triangular matrices `L` with nonnegative diagonal
satisfying `tr(L Lᵀ) = d`. -/
theorem norm_sub_projectToCholesky_zero_le {d : ℕ} (hd : 0 < d)
    (M L : Matrix (Fin d) (Fin d) ℝ)
    (hBne : clampLowerTriangular 0 M ≠ 0)
    (hLtri : ∀ i j : Fin d, i < j → L i j = 0)
    (hLdiag : ∀ i : Fin d, 0 ≤ L i i)
    (hLtr : (L * Lᵀ).trace = d) :
    ‖M - projectToCholesky 0 M‖ ≤ ‖M - L‖ := by
  set B : Matrix (Fin d) (Fin d) ℝ := clampLowerTriangular 0 M
  set P : Matrix (Fin d) (Fin d) ℝ := projectToCholesky 0 M
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hBnorm_pos : 0 < ‖B‖ := norm_pos_iff.mpr hBne
  have htrB : (B * Bᵀ).trace = ‖B‖ ^ 2 := (frobenius_norm_sq_eq_trace B).symm
  set c : ℝ := √((d : ℝ) / (B * Bᵀ).trace)
  have hP_eq : P = c • B := rfl
  have hc_eq : c = √d / ‖B‖ := by
    rw [show c = √((d : ℝ) / (B * Bᵀ).trace) from rfl, htrB,
      Real.sqrt_div hd_pos.le, Real.sqrt_sq hBnorm_pos.le]
  have hPnorm : ‖P‖ = √d := by
    rw [hP_eq, hc_eq, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (Real.sqrt_nonneg d) hBnorm_pos.le),
      div_mul_cancel₀ _ hBnorm_pos.ne']
  have hLnorm : ‖L‖ = √d := by
    have hsq : ‖L‖ ^ 2 = (d : ℝ) := (frobenius_norm_sq_eq_trace L).trans hLtr
    rw [← Real.sqrt_sq (norm_nonneg L), hsq]
  have horth : ⟪M - B, B - P⟫_ℝ = 0 := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    simp only [Matrix.sub_apply, hP_eq, Matrix.smul_apply, smul_eq_mul]
    rcases lt_trichotomy i j with hij | rfl | hij
    · have hB0 : B i j = 0 := by simp [B, hij]
      simp [hB0]
    · have hBii : B i i = max 0 (M i i) := by simp [B]
      rw [hBii]
      rcases le_total 0 (M i i) with hm | hm
      · rw [max_eq_right hm]
        ring
      · rw [max_eq_left hm]
        ring
    · have hBij : B i j = M i j := by simp [B, hij.not_gt, hij.ne']
      simp [hBij]
  have hMP_sq : ‖M - P‖ ^ 2 = ‖M - B‖ ^ 2 + ‖B - P‖ ^ 2 := by
    have hsplit : M - P = (M - B) + (B - P) := by abel
    rw [hsplit, norm_add_sq_real, horth]
    ring
  have hBP_le_BL : ‖B - P‖ ^ 2 ≤ ‖B - L‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, hPnorm, hLnorm]
    have hinner_P : ⟪B, P⟫_ℝ = ‖B‖ * √d := by
      rw [hP_eq, hc_eq, frobenius_inner_smul_right, real_inner_self_eq_norm_sq, sq]
      field_simp [hBnorm_pos.ne']
    have hinner_L : ⟪B, L⟫_ℝ ≤ ‖B‖ * √d := by
      simpa [hLnorm] using real_inner_le_norm B L
    linarith
  have hML_sq : ‖M - P‖ ^ 2 ≤ ‖M - L‖ ^ 2 := by
    have hcone := norm_sub_clampLowerTriangular_zero_le M L hLtri hLdiag
    linarith
  exact abs_le_of_sq_le_sq' hML_sq (norm_nonneg (M - L)) |>.2

end TraceNormalizedProjection

end Papers.arxiv_2604_05167
