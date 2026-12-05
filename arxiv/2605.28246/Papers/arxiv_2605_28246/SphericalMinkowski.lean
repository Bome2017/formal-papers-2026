module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Aarif A, Soumya Chakrabarti,
   "Conformal Symmetry and Non-Singular Scalar field Collapse", arXiv:2605.28246 (v1),
   https://arxiv.org/abs/2605.28246. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.Conformal.ConformalChange
public import PaperLib.Geometry.PseudoRiemannian.Soliton
public import PaperLib.Geometry.RobertsonWalker.WarpedProduct
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.LocalIsometry
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Flat Spherical Minkowski Geometry in West-Coast Signature

Constructs the open spherical coordinate chart `SphericalDom` (`r > 0, θ ∈ (0, π)`), the
west-coast `(1, 3)` flat Minkowski metric `westCoastMinkowskiMetric4` (`dt² - dx² - dy² - dz²`),
and the spherical Minkowski metric `sphericalMinkowskiMetric` (`dt² - dr² - r²(dθ² + sin²θ dφ²)`),
together with the local isometry `sphericalToCartesian` proving signature `(1, 3)`, vanishing
Riemann curvature, Ricci tensor, and scalar curvature, and explicit spherical Christoffel symbols.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Function LinearMap.BilinForm Manifold Metric Set
open TauCeti.Manifold TauCeti.Manifold.ContMDiffNondegenerateMetric TopologicalSpace VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2605_28246

/-! ### 1. Spherical Coordinate Domain and Coordinate Frame -/

/-- Construct a point `(t, r, θ, φ)` in `EuclideanSpace ℝ (Fin 4)`. -/
def mkSphericalPt (t r θ φ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm ![t, r, θ, φ]

lemma mkSphericalPt_def (t r θ φ : ℝ) :
    mkSphericalPt t r θ φ = (EuclideanSpace.equiv (Fin 4) ℝ).symm ![t, r, θ, φ] := by
  unfold mkSphericalPt; rfl

@[simp] lemma mkSphericalPt_zero (t r θ φ : ℝ) : mkSphericalPt t r θ φ 0 = t := by
  unfold mkSphericalPt; rfl

@[simp] lemma mkSphericalPt_one (t r θ φ : ℝ) : mkSphericalPt t r θ φ 1 = r := by
  unfold mkSphericalPt; rfl

@[simp] lemma mkSphericalPt_two (t r θ φ : ℝ) : mkSphericalPt t r θ φ 2 = θ := by
  unfold mkSphericalPt; rfl

@[simp] lemma mkSphericalPt_three (t r θ φ : ℝ) : mkSphericalPt t r θ φ 3 = φ := by
  unfold mkSphericalPt; rfl

@[simp] lemma mkSphericalPt_eta (x : EuclideanSpace ℝ (Fin 4)) :
    mkSphericalPt (x 0) (x 1) (x 2) (x 3) = x := by
  ext i; fin_cases i <;> simp

/-- The open spherical coordinate domain `{x ∈ ℝ⁴ | x₁ > 0 ∧ x₂ ∈ (0, π)}`. -/
def SphericalDom : Opens (EuclideanSpace ℝ (Fin 4)) where
  carrier := {x : EuclideanSpace ℝ (Fin 4) | 0 < x 1 ∧ x 2 ∈ Ioo 0 Real.pi}
  is_open' :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous)

@[simp] lemma mem_sphericalDom_iff {x : EuclideanSpace ℝ (Fin 4)} :
    x ∈ SphericalDom ↔ 0 < x 1 ∧ x 2 ∈ Ioo 0 Real.pi := by
  unfold SphericalDom; rfl

lemma mem_sphericalDom_mk {t r θ φ : ℝ} :
    mkSphericalPt t r θ φ ∈ SphericalDom ↔ 0 < r ∧ θ ∈ Ioo 0 Real.pi := by
  simp [mem_sphericalDom_iff]

/-- Construct an element of `SphericalDom` from `(t, r, θ, φ)` with `0 < r` and `θ ∈ (0, π)`. -/
def mkSphericalDom (t r θ φ : ℝ) (hr : 0 < r) (hθ : θ ∈ Ioo 0 Real.pi) : SphericalDom :=
  ⟨mkSphericalPt t r θ φ, mem_sphericalDom_mk.mpr ⟨hr, hθ⟩⟩

@[simp] lemma mkSphericalDom_coe (t r θ φ : ℝ) (hr : 0 < r) (hθ : θ ∈ Ioo 0 Real.pi) :
    ((mkSphericalDom t r θ φ hr hθ : SphericalDom) : EuclideanSpace ℝ (Fin 4)) =
      mkSphericalPt t r θ φ := by
  unfold mkSphericalDom; rfl

lemma sphericalDom_nonempty : Nonempty SphericalDom :=
  ⟨mkSphericalDom 0 1 (Real.pi / 2) 0 one_pos ⟨by positivity, by linarith [Real.pi_pos]⟩⟩

lemma convex_sphericalDom : Convex ℝ (SphericalDom : Set (EuclideanSpace ℝ (Fin 4))) := by
  intro x hx y hy a b ha hb hab
  simp only [SetLike.mem_coe, mem_sphericalDom_iff, mem_Ioo] at hx hy ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hr : 0 < a * x 1 + b * y 1 := by
    by_cases ha0 : a = 0
    · subst ha0; simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact hy.1
    · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hb1 : 0 ≤ b * y 1 := mul_nonneg hb hy.1.le
      nlinarith [mul_pos ha' hx.1]
  have hθ1 : 0 < a * x 2 + b * y 2 := by
    by_cases ha0 : a = 0
    · subst ha0; simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact hy.2.1
    · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hb1 : 0 ≤ b * y 2 := mul_nonneg hb hy.2.1.le
      nlinarith [mul_pos ha' hx.2.1]
  have hθ2 : a * x 2 + b * y 2 < Real.pi := by
    by_cases ha0 : a = 0
    · subst ha0; simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact hy.2.2
    · by_cases hb0 : b = 0
      · subst hb0; simp only [zero_mul, add_zero] at hab ⊢; rw [hab, one_mul]; exact hx.2.2
      · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        nlinarith [mul_lt_mul_of_pos_left hx.2.2 ha', mul_lt_mul_of_pos_left hy.2.2 hb']
  exact ⟨hr, hθ1, hθ2⟩

lemma connectedSpace_sphericalDom : ConnectedSpace SphericalDom :=
  let x₀ := mkSphericalPt 0 1 (Real.pi / 2) 0
  have hx₀ : x₀ ∈ (SphericalDom : Set (EuclideanSpace ℝ (Fin 4))) := by
    simp [x₀, Real.pi_pos]
  isConnected_iff_connectedSpace.mp (convex_sphericalDom.isConnected ⟨x₀, hx₀⟩)

lemma sin_pos_of_mem_sphericalDom (x : SphericalDom) : 0 < Real.sin (x.1 2) :=
  Real.sin_pos_of_pos_of_lt_pi x.2.2.1 x.2.2.2

/-- Canonical linear equivalence identifying `TangentSpace 𝓘(ℝ, ℝ⁴) x` on `SphericalDom`
with `EuclideanSpace ℝ (Fin 4)`. -/
def toSphericalVec (x : SphericalDom) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x).trans
    (NormedSpace.fromTangentSpace x.1)

lemma toSphericalVec_apply {x : SphericalDom}
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    toSphericalVec x v =
      NormedSpace.fromTangentSpace x.1
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x v) := by
  unfold toSphericalVec; rfl

lemma toSphericalVec_symm_apply {x : SphericalDom} (v : EuclideanSpace ℝ (Fin 4)) :
    (toSphericalVec x).symm v =
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x).symm
        ((NormedSpace.fromTangentSpace x.1).symm v) := by
  unfold toSphericalVec; rfl

lemma toSphericalVec_eq_coe {x : SphericalDom}
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    toSphericalVec x v = v := by
  rw [toSphericalVec_apply, NormedSpace.fromTangentSpace_apply, tangentSpaceOpenEquiv_apply]

/-- Standard coordinate basis vector `eᵢ` in `EuclideanSpace ℝ (Fin 4)`. -/
def coordVec (i : Fin 4) : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ i

lemma coordVec_def (i : Fin 4) : coordVec i = EuclideanSpace.basisFun (Fin 4) ℝ i := by
  unfold coordVec; rfl

@[simp] lemma coordVec_apply (i j : Fin 4) : coordVec i j = if j = i then 1 else 0 := by
  simp [coordVec_def, EuclideanSpace.basisFun_apply]

/-- Constant coordinate basis vector field `∂/∂xⁱ` on `SphericalDom`. -/
def coordField (i : Fin 4) :
    Π x : SphericalDom, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x :=
  fun x ↦ (toSphericalVec x).symm (coordVec i)

lemma coordField_def (i : Fin 4) (x : SphericalDom) :
    coordField i x = (toSphericalVec x).symm (coordVec i) := by
  unfold coordField; rfl

@[simp] lemma toSphericalVec_coordField (i : Fin 4) (x : SphericalDom) :
    toSphericalVec x (coordField i x) = coordVec i := by
  rw [coordField_def, ContinuousLinearEquiv.apply_symm_apply]

lemma coordField_eq_coordVec (i : Fin 4) (x : SphericalDom) :
    (coordField i x : EuclideanSpace ℝ (Fin 4)) = coordVec i :=
  (toSphericalVec_eq_coe (coordField i x)).symm.trans (toSphericalVec_coordField i x)

lemma contMDiff_coordField (i : Fin 4) :
    CMDiff ∞ (T% (coordField i)) := by
  let V : Π y : EuclideanSpace ℝ (Fin 4),
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y :=
    fun y ↦ (NormedSpace.fromTangentSpace y).symm (coordVec i)
  have hV_eq : (V : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) =
      fun _ ↦ coordVec i := by
    funext y
    exact (NormedSpace.fromTangentSpace_apply y (V y)).symm.trans
      ((NormedSpace.fromTangentSpace y).apply_symm_apply (coordVec i))
  have hV : CMDiff ∞ (T% V) := by
    rw [contMDiff_vectorSpace_iff_contDiff, hV_eq]
    exact contDiff_const
  have hmp : (coordField i : Π y : SphericalDom, _) =
      mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (Subtype.val : SphericalDom → EuclideanSpace ℝ (Fin 4)) V := by
    funext y
    rw [mpullback_apply, mfderiv_subtype_val]
    apply (toSphericalVec y).injective
    rw [toSphericalVec_coordField, toSphericalVec_apply]
    have hinv : (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) y)
        ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) y :
          TangentSpace _ y →L[ℝ] TangentSpace _ y.1).inverse (V y.1)) = V y.1 :=
      ContinuousLinearMap.IsInvertible.self_apply_inverse
        ⟨tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) y, rfl⟩ (V y.1)
    rw [hinv]
    exact ((NormedSpace.fromTangentSpace y.1).apply_symm_apply (coordVec i)).symm
  rw [hmp]
  exact hV.mpullback_vectorField
    (contMDiff_subtype_val (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (U := SphericalDom))
    (fun x ↦ ⟨tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x,
      (mfderiv_subtype_val x).symm⟩)
    (le_refl _)

lemma mdifferentiableAt_coordField (i : Fin 4) (x : SphericalDom) :
    MDiffAt (T% (coordField i)) x :=
  (contMDiff_coordField i x).mdifferentiableAt (by simp)

lemma mlieBracket_coordField (i j : Fin 4) (x : SphericalDom) :
    mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (coordField i) (coordField j) x = 0 := by
  have hext : extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x =
      (Subtype.val : SphericalDom → EuclideanSpace ℝ (Fin 4)) := by
    ext y
    simp [extChartAt, Opens.chartAt_eq, chartAt]
  refine (TauCeti.eq_mlieBracket_of_mvfderiv_extChartAt
    (mdifferentiableAt_coordField i x) (mdifferentiableAt_coordField j x) ?_).symm
  have hval (k : Fin 4) (y : SphericalDom) :
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) y (coordField k y) = coordVec k := by
    rw [hext, mvfderiv_subtype_val_apply]
    exact coordField_eq_coordVec k y
  simp_rw [hval]
  rw [hext, mvfderiv_subtype_val_apply, mvfderiv_const, mvfderiv_const]
  simp only [_root_.zero_apply, sub_self]
  rfl

/-! ### 2. West-Coast 4D Minkowski Metric -/

/-- West-coast continuous Minkowski bilinear form `g_M(u, v) = u₀ v₀ - u₁ v₁ - u₂ v₂ - u₃ v₃`
with signature `(1, 3)` (`+,-,-,-`). -/
def westCoastMinkowskiBilin4CLM :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  -minkowskiBilin4CLM

lemma westCoastMinkowskiBilin4CLM_def :
    westCoastMinkowskiBilin4CLM = -minkowskiBilin4CLM := by
  unfold westCoastMinkowskiBilin4CLM; rfl

@[simp] lemma westCoastMinkowskiBilin4CLM_apply (u v : EuclideanSpace ℝ (Fin 4)) :
    westCoastMinkowskiBilin4CLM u v = u 0 * v 0 - u 1 * v 1 - u 2 * v 2 - u 3 * v 3 := by
  simp only [westCoastMinkowskiBilin4CLM_def, _root_.neg_apply, minkowskiBilin4CLM_apply]
  ring

lemma westCoastMinkowskiBilin4CLM_isSymm : westCoastMinkowskiBilin4CLM.toBilinForm.IsSymm :=
  ⟨fun u v ↦ by simp only [ContinuousLinearMap.toBilinForm_apply,
    westCoastMinkowskiBilin4CLM_apply]; ring⟩

lemma westCoastMinkowskiBilin4CLM_nondegenerate :
    westCoastMinkowskiBilin4CLM.toBilinForm.Nondegenerate := by
  refine ⟨fun u hu ↦ minkowskiBilin4CLM_nondegenerate.1 u fun v ↦ ?_,
    fun v hv ↦ minkowskiBilin4CLM_nondegenerate.2 v fun u ↦ ?_⟩
  · have := hu v
    simp only [ContinuousLinearMap.toBilinForm_apply, westCoastMinkowskiBilin4CLM_def,
      _root_.neg_apply, neg_eq_zero] at this
    exact this
  · have := hv u
    simp only [ContinuousLinearMap.toBilinForm_apply, westCoastMinkowskiBilin4CLM_def,
      _root_.neg_apply, neg_eq_zero] at this
    exact this

/-- Four-dimensional smooth west-coast Minkowski metric `ds² = dt² - dx₁² - dx₂² - dx₃²`. -/
def westCoastMinkowskiMetric4 :
    ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := EuclideanSpace ℝ (Fin 4)) :=
  constNondegenerateMetric westCoastMinkowskiBilin4CLM westCoastMinkowskiBilin4CLM_isSymm
    westCoastMinkowskiBilin4CLM_nondegenerate

lemma westCoastMinkowskiMetric4_def :
    westCoastMinkowskiMetric4 =
      constNondegenerateMetric westCoastMinkowskiBilin4CLM westCoastMinkowskiBilin4CLM_isSymm
        westCoastMinkowskiBilin4CLM_nondegenerate := by
  unfold westCoastMinkowskiMetric4; rfl

@[simp] lemma westCoastMinkowskiMetric4_apply (x : EuclideanSpace ℝ (Fin 4))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    westCoastMinkowskiMetric4 x u v =
      westCoastMinkowskiBilin4CLM (NormedSpace.fromTangentSpace x u)
        (NormedSpace.fromTangentSpace x v) := by
  rw [westCoastMinkowskiMetric4_def]; rfl

lemma westCoastMinkowskiMetric4_eq_neg :
    westCoastMinkowskiMetric4 = negNondegenerateMetric minkowskiMetric4 := by
  ext x u v
  simp only [westCoastMinkowskiMetric4_apply, westCoastMinkowskiBilin4CLM_apply,
    negNondegenerateMetric_apply, minkowskiMetric4_apply, minkowskiBilin4CLM_apply]
  ring

@[simp] lemma signature_westCoastMinkowskiMetric4 (x : EuclideanSpace ℝ (Fin 4)) :
    westCoastMinkowskiMetric4.signature x = (1, 3) := by
  rw [westCoastMinkowskiMetric4_eq_neg, signature_negNondegenerateMetric]
  have hs := (isLorentzianMetric_iff 3 minkowskiMetric4).mp isLorentzianMetric_minkowskiMetric4 x
  rw [hs]

@[simp] lemma curvatureTensor_westCoastMinkowskiMetric4 (x : EuclideanSpace ℝ (Fin 4)) :
    westCoastMinkowskiMetric4.leviCivitaConnection.curvatureTensor x = 0 := by
  rw [westCoastMinkowskiMetric4_def]
  exact curvatureTensor_constNondegenerateMetric westCoastMinkowskiBilin4CLM
    westCoastMinkowskiBilin4CLM_isSymm westCoastMinkowskiBilin4CLM_nondegenerate x

lemma ricciTensor_westCoastMinkowskiMetric4 (x : EuclideanSpace ℝ (Fin 4)) :
    westCoastMinkowskiMetric4.leviCivitaConnection.ricciTensor x = 0 := by
  rw [westCoastMinkowskiMetric4_def]
  exact ricciTensor_constNondegenerateMetric westCoastMinkowskiBilin4CLM
    westCoastMinkowskiBilin4CLM_isSymm westCoastMinkowskiBilin4CLM_nondegenerate x

lemma scalarCurvature_westCoastMinkowskiMetric4 (x : EuclideanSpace ℝ (Fin 4)) :
    westCoastMinkowskiMetric4.scalarCurvature
      westCoastMinkowskiMetric4.leviCivitaConnection x = 0 := by
  rw [westCoastMinkowskiMetric4_def]
  exact scalarCurvature_constNondegenerateMetric westCoastMinkowskiBilin4CLM
    westCoastMinkowskiBilin4CLM_isSymm westCoastMinkowskiBilin4CLM_nondegenerate x

/-! ### 3. Spherical Minkowski Metric and Local Isometry -/

/-- Pointwise bilinear form `dt² - dr² - r²(dθ² + sin²θ dφ²)` on `ℝ⁴`. -/
def sphericalBilin4 (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  (EuclideanSpace.proj 0).smulRight (EuclideanSpace.proj 0) -
    (EuclideanSpace.proj 1).smulRight (EuclideanSpace.proj 1) -
    (x 1 ^ 2) • (EuclideanSpace.proj 2).smulRight (EuclideanSpace.proj 2) -
    (x 1 * Real.sin (x 2)) ^ 2 • (EuclideanSpace.proj 3).smulRight (EuclideanSpace.proj 3)

@[simp] lemma sphericalBilin4_apply (x u v : EuclideanSpace ℝ (Fin 4)) :
    sphericalBilin4 x u v =
      u 0 * v 0 - u 1 * v 1 - x 1 ^ 2 * (u 2 * v 2) -
        (x 1 * Real.sin (x 2)) ^ 2 * (u 3 * v 3) := by
  unfold sphericalBilin4
  simp only [_root_.sub_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.smulRight_apply,
    EuclideanSpace.proj, PiLp.proj_apply]

private lemma contDiff_sphericalBilin4 :
    ContDiff ℝ ∞ (sphericalBilin4 : EuclideanSpace ℝ (Fin 4) →
      EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) := by
  have hfun : sphericalBilin4 = fun x : EuclideanSpace ℝ (Fin 4) ↦
      (EuclideanSpace.proj 0).smulRight (EuclideanSpace.proj 0) -
        (EuclideanSpace.proj 1).smulRight (EuclideanSpace.proj 1) -
        (x 1 ^ 2) • (EuclideanSpace.proj 2).smulRight (EuclideanSpace.proj 2) -
        (x 1 * Real.sin (x 2)) ^ 2 • (EuclideanSpace.proj 3).smulRight (EuclideanSpace.proj 3) := by
    funext x; unfold sphericalBilin4; rfl
  rw [hfun]
  have hp1 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 1 ^ 2) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff).pow 2
  have hp2 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 4) ↦ (x 1 * Real.sin (x 2)) ^ 2) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff).mul
      (Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff)).pow 2
  exact ((contDiff_const.sub contDiff_const).sub (hp1.smul contDiff_const)).sub
    (hp2.smul contDiff_const)

private def sphericalBilin4Section (y : EuclideanSpace ℝ (Fin 4)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y →L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y →L[ℝ] ℝ :=
  (sphericalBilin4 y).bilinearComp
    (NormedSpace.fromTangentSpace y).toContinuousLinearMap
    (NormedSpace.fromTangentSpace y).toContinuousLinearMap

/-- The flat spherical Minkowski metric `ds₀² = dt² - dr² - r²(dθ² + sin²θ dφ²)` on
`SphericalDom`. -/
def sphericalMinkowskiMetric :
    ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := SphericalDom) where
  toContMDiffSection :=
    ⟨restrictOpenTangentSpaceBilinear sphericalBilin4Section SphericalDom, fun x ↦ by
      refine contMDiffAt_restrictOpenTangentSpaceBilinear ?_
      rw [contMDiffAt_section_iff]
      refine contDiff_sphericalBilin4.contDiffAt.contMDiffAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ ?_)
      ext v w
      rw [Bundle.trivializationAt_bilinearForm_apply (x₀ := x.1) (x := y) (by simp)]
      have hcc (z : EuclideanSpace ℝ (Fin 4)) :
          tangentCoordChange 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x.1 y y z = z :=
        tangentCoordChange_self (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (x := y) (by simp)
      rw [hcc v, hcc w]
      rfl⟩
  symm x := ⟨fun u v ↦ by
    change (restrictOpenTangentSpaceBilinear sphericalBilin4Section SphericalDom x u) v =
      (restrictOpenTangentSpaceBilinear sphericalBilin4Section SphericalDom x v) u
    simp only [restrictOpenTangentSpaceBilinear_apply, sphericalBilin4Section,
      ContinuousLinearMap.bilinearComp_apply, ContinuousLinearEquiv.coe_coe, sphericalBilin4_apply]
    ring⟩
  nondegenerate x := by
    have hr : x.1 1 ^ 2 ≠ 0 := pow_ne_zero 2 x.2.1.ne'
    have hrs : (x.1 1 * Real.sin (x.1 2)) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (mul_ne_zero x.2.1.ne' (sin_pos_of_mem_sphericalDom x).ne')
    have hsep : ∀ u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x,
        (∀ v, sphericalBilin4 x.1 (toSphericalVec x u) (toSphericalVec x v) = 0) → u = 0 := by
      intro u hu
      apply (toSphericalVec x).injective
      rw [map_zero]
      ext i
      have hi := hu ((toSphericalVec x).symm (coordVec i))
      rw [ContinuousLinearEquiv.apply_symm_apply] at hi
      fin_cases i
      · simpa [sphericalBilin4_apply] using hi
      · simpa [sphericalBilin4_apply] using hi
      · have : -(x.1 1 ^ 2 * (toSphericalVec x u 2)) = 0 := by
          simpa [sphericalBilin4_apply] using hi
        exact (mul_eq_zero.mp (neg_eq_zero.mp this)).resolve_left hr
      · have : -((x.1 1 * Real.sin (x.1 2)) ^ 2 * (toSphericalVec x u 3)) = 0 := by
          simpa [sphericalBilin4_apply] using hi
        exact (mul_eq_zero.mp (neg_eq_zero.mp this)).resolve_left hrs
    exact ⟨fun u hu ↦ hsep u fun v ↦ by
        have hv := hu v
        change (restrictOpenTangentSpaceBilinear sphericalBilin4Section SphericalDom x u) v = 0
          at hv
        rw [restrictOpenTangentSpaceBilinear_apply] at hv
        simp only [sphericalBilin4Section, ContinuousLinearMap.bilinearComp_apply,
          ContinuousLinearEquiv.coe_coe, ← toSphericalVec_apply, sphericalBilin4_apply] at hv
        exact hv,
      fun v hv ↦ hsep v fun u ↦ by
        have h := hv u
        change (restrictOpenTangentSpaceBilinear sphericalBilin4Section SphericalDom x u) v = 0 at h
        rw [restrictOpenTangentSpaceBilinear_apply] at h
        simp only [sphericalBilin4Section, ContinuousLinearMap.bilinearComp_apply,
          ContinuousLinearEquiv.coe_coe, ← toSphericalVec_apply] at h
        rw [show sphericalBilin4 x.1 (toSphericalVec x v) (toSphericalVec x u) =
          sphericalBilin4 x.1 (toSphericalVec x u) (toSphericalVec x v) by
            simp only [sphericalBilin4_apply]; ring]
        exact h⟩

@[simp] lemma sphericalMinkowskiMetric_apply (x : SphericalDom)
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    sphericalMinkowskiMetric x u v =
      toSphericalVec x u 0 * toSphericalVec x v 0 -
        toSphericalVec x u 1 * toSphericalVec x v 1 -
        x.1 1 ^ 2 * (toSphericalVec x u 2 * toSphericalVec x v 2) -
        (x.1 1 * Real.sin (x.1 2)) ^ 2 * (toSphericalVec x u 3 * toSphericalVec x v 3) := by
  change (restrictOpenTangentSpaceBilinear sphericalBilin4Section SphericalDom x u) v = _
  rw [restrictOpenTangentSpaceBilinear_apply]
  simp only [sphericalBilin4Section, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearEquiv.coe_coe, ← toSphericalVec_apply, sphericalBilin4_apply]

/-- Spherical-to-Cartesian embedding `(t, r, θ, φ) ↦ (t, r sinθ cosφ, r sinθ sinφ, r cosθ)`. -/
def sphericalToCartesian (x : SphericalDom) : EuclideanSpace ℝ (Fin 4) :=
  mkSphericalPt (x.1 0) (x.1 1 * Real.sin (x.1 2) * Real.cos (x.1 3))
    (x.1 1 * Real.sin (x.1 2) * Real.sin (x.1 3)) (x.1 1 * Real.cos (x.1 2))

private def sphericalToCartesianAmbient (y : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  mkSphericalPt (y 0) (y 1 * Real.sin (y 2) * Real.cos (y 3))
    (y 1 * Real.sin (y 2) * Real.sin (y 3)) (y 1 * Real.cos (y 2))

/-- Jacobian `D(sphericalToCartesian)(y)` as a continuous linear map on `ℝ⁴`. -/
def sphericalToCartesianJac (y : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ mkSphericalPt (v 0)
        (v 1 * Real.sin (y 2) * Real.cos (y 3) +
          v 2 * (y 1 * Real.cos (y 2) * Real.cos (y 3)) -
          v 3 * (y 1 * Real.sin (y 2) * Real.sin (y 3)))
        (v 1 * Real.sin (y 2) * Real.sin (y 3) +
          v 2 * (y 1 * Real.cos (y 2) * Real.sin (y 3)) +
          v 3 * (y 1 * Real.sin (y 2) * Real.cos (y 3)))
        (v 1 * Real.cos (y 2) - v 2 * (y 1 * Real.sin (y 2)))
      map_add' := fun u v ↦ by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun a v ↦ by
        ext i; fin_cases i <;> simp <;> ring }

lemma sphericalToCartesianJac_def (y v : EuclideanSpace ℝ (Fin 4)) :
    sphericalToCartesianJac y v = mkSphericalPt (v 0)
      (v 1 * Real.sin (y 2) * Real.cos (y 3) +
        v 2 * (y 1 * Real.cos (y 2) * Real.cos (y 3)) -
        v 3 * (y 1 * Real.sin (y 2) * Real.sin (y 3)))
      (v 1 * Real.sin (y 2) * Real.sin (y 3) +
        v 2 * (y 1 * Real.cos (y 2) * Real.sin (y 3)) +
        v 3 * (y 1 * Real.sin (y 2) * Real.cos (y 3)))
      (v 1 * Real.cos (y 2) - v 2 * (y 1 * Real.sin (y 2))) := by
  unfold sphericalToCartesianJac; rfl

@[simp] lemma sphericalToCartesianJac_apply_zero (y v : EuclideanSpace ℝ (Fin 4)) :
    sphericalToCartesianJac y v 0 = v 0 := by
  rw [sphericalToCartesianJac_def, mkSphericalPt_zero]

@[simp] lemma sphericalToCartesianJac_apply_one (y v : EuclideanSpace ℝ (Fin 4)) :
    sphericalToCartesianJac y v 1 =
      v 1 * Real.sin (y 2) * Real.cos (y 3) +
        v 2 * (y 1 * Real.cos (y 2) * Real.cos (y 3)) -
        v 3 * (y 1 * Real.sin (y 2) * Real.sin (y 3)) := by
  rw [sphericalToCartesianJac_def, mkSphericalPt_one]

@[simp] lemma sphericalToCartesianJac_apply_two (y v : EuclideanSpace ℝ (Fin 4)) :
    sphericalToCartesianJac y v 2 =
      v 1 * Real.sin (y 2) * Real.sin (y 3) +
        v 2 * (y 1 * Real.cos (y 2) * Real.sin (y 3)) +
        v 3 * (y 1 * Real.sin (y 2) * Real.cos (y 3)) := by
  rw [sphericalToCartesianJac_def, mkSphericalPt_two]

@[simp] lemma sphericalToCartesianJac_apply_three (y v : EuclideanSpace ℝ (Fin 4)) :
    sphericalToCartesianJac y v 3 = v 1 * Real.cos (y 2) - v 2 * (y 1 * Real.sin (y 2)) := by
  rw [sphericalToCartesianJac_def, mkSphericalPt_three]

private lemma hasFDerivAt_sphericalToCartesianAmbient (y : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt sphericalToCartesianAmbient (sphericalToCartesianJac y) y := by
  have hp (i : Fin 4) : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 4) ↦ z i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hs2 := (Real.hasDerivAt_sin (y 2)).comp_hasFDerivAt y (hp 2)
  have hc2 := (Real.hasDerivAt_cos (y 2)).comp_hasFDerivAt y (hp 2)
  have hs3 := (Real.hasDerivAt_sin (y 3)).comp_hasFDerivAt y (hp 3)
  have hc3 := (Real.hasDerivAt_cos (y 3)).comp_hasFDerivAt y (hp 3)
  have h1 := ((hp 1).mul hs2).mul hc3
  have h2 := ((hp 1).mul hs2).mul hs3
  have h3 := (hp 1).mul hc2
  have hpi : HasFDerivAt (fun z (i : Fin 4) ↦
      ![z 0, z 1 * Real.sin (z 2) * Real.cos (z 3),
        z 1 * Real.sin (z 2) * Real.sin (z 3), z 1 * Real.cos (z 2)] i)
      (ContinuousLinearMap.pi fun i ↦
        (EuclideanSpace.proj (𝕜 := ℝ) i).comp (sphericalToCartesianJac y)) y := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact (hp 0).congr_fderiv (by
        ext v; simp [EuclideanSpace.proj])
    · refine h1.congr_fderiv ?_
      ext v
      simp only [ContinuousLinearMap.comp_apply, _root_.add_apply, smul_apply, smul_eq_mul,
        Pi.mul_apply, Function.comp_apply, EuclideanSpace.proj, PiLp.proj_apply]
      change _ = sphericalToCartesianJac y v 1
      rw [sphericalToCartesianJac_apply_one]
      ring
    · refine h2.congr_fderiv ?_
      ext v
      simp only [ContinuousLinearMap.comp_apply, _root_.add_apply, smul_apply, smul_eq_mul,
        Pi.mul_apply, Function.comp_apply, EuclideanSpace.proj, PiLp.proj_apply]
      change _ = sphericalToCartesianJac y v 2
      rw [sphericalToCartesianJac_apply_two]
      ring
    · refine h3.congr_fderiv ?_
      ext v
      simp only [ContinuousLinearMap.comp_apply, _root_.add_apply, smul_apply, smul_eq_mul,
        Function.comp_apply, EuclideanSpace.proj, PiLp.proj_apply]
      change _ = sphericalToCartesianJac y v 3
      rw [sphericalToCartesianJac_apply_three]
      ring
  have hcle := ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt).comp
    y hpi
  have hfun : sphericalToCartesianAmbient =
      ⇑(EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap ∘
        fun z (i : Fin 4) ↦ ![z 0, z 1 * Real.sin (z 2) * Real.cos (z 3),
          z 1 * Real.sin (z 2) * Real.sin (z 3), z 1 * Real.cos (z 2)] i := by
    funext z; rfl
  rw [hfun]
  exact hcle.congr_fderiv (by ext v i; simp [EuclideanSpace.proj])

lemma contMDiff_sphericalToCartesian :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      sphericalToCartesian := by
  have hF : ContDiff ℝ ∞ sphericalToCartesianAmbient := by
    change ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 4) ↦
      (EuclideanSpace.equiv (Fin 4) ℝ).symm ![y 0, y 1 * Real.sin (y 2) * Real.cos (y 3),
        y 1 * Real.sin (y 2) * Real.sin (y 3), y 1 * Real.cos (y 2)])
    refine ((EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp ?_)
    rw [contDiff_pi]
    intro i; fin_cases i <;> dsimp
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
    · exact (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.mul
        (Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff)).mul
        (Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff))
    · exact (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.mul
        (Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff)).mul
        (Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff))
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.mul
        (Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff))
  have hcomp : sphericalToCartesian = sphericalToCartesianAmbient ∘ Subtype.val := by
    funext x; rfl
  rw [hcomp]
  exact hF.contMDiff.comp
    (contMDiff_subtype_val (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (U := SphericalDom))

lemma mfderiv_sphericalToCartesian (x : SphericalDom)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    NormedSpace.fromTangentSpace (sphericalToCartesian x)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        sphericalToCartesian x v) =
      sphericalToCartesianJac x.1 (toSphericalVec x v) := by
  have hcomp : sphericalToCartesian = sphericalToCartesianAmbient ∘ Subtype.val := by
    funext y; rfl
  have hamb : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) sphericalToCartesianAmbient x.1 :=
    (hasFDerivAt_sphericalToCartesianAmbient x.1).differentiableAt.mdifferentiableAt
  have hsub : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (Subtype.val : SphericalDom → _) x :=
    (contMDiff_subtype_val (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      (U := SphericalDom) (n := ∞)).mdifferentiableAt (by simp)
  rw [hcomp, mfderiv_comp_apply x hamb hsub v, mfderiv_subtype_val]
  have hmf : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      sphericalToCartesianAmbient x.1 =
      (NormedSpace.fromTangentSpace
          (sphericalToCartesianAmbient x.1)).symm.toContinuousLinearMap.comp
        ((sphericalToCartesianJac x.1).comp
          (NormedSpace.fromTangentSpace x.1).toContinuousLinearMap) := by
    ext w
    rw [mfderiv_eq_fderiv, (hasFDerivAt_sphericalToCartesianAmbient x.1).fderiv]
  rw [hmf]
  change NormedSpace.fromTangentSpace (sphericalToCartesianAmbient x.1)
    ((NormedSpace.fromTangentSpace (sphericalToCartesianAmbient x.1)).symm
      (sphericalToCartesianJac x.1 (NormedSpace.fromTangentSpace x.1
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x v)))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply, toSphericalVec_apply]

private lemma westCoast_sphericalToCartesianJac (y u v : EuclideanSpace ℝ (Fin 4)) :
    westCoastMinkowskiBilin4CLM (sphericalToCartesianJac y u) (sphericalToCartesianJac y v) =
      sphericalBilin4 y u v := by
  simp only [westCoastMinkowskiBilin4CLM_apply, sphericalBilin4_apply,
    sphericalToCartesianJac_apply_zero, sphericalToCartesianJac_apply_one,
    sphericalToCartesianJac_apply_two, sphericalToCartesianJac_apply_three]
  have htrig2 : Real.sin (y 2) ^ 2 + Real.cos (y 2) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (y 2)
  have htrig3 : Real.sin (y 3) ^ 2 + Real.cos (y 3) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (y 3)
  linear_combination
    -(u 1 * v 1 + y 1 ^ 2 * (u 2 * v 2)) * htrig2 -
      ((u 1 * Real.sin (y 2) + y 1 * u 2 * Real.cos (y 2)) *
          (v 1 * Real.sin (y 2) + y 1 * v 2 * Real.cos (y 2)) +
        y 1 ^ 2 * Real.sin (y 2) ^ 2 * (u 3 * v 3)) * htrig3

/-- `sphericalToCartesian` is a local isometry from `(SphericalDom, sphericalMinkowskiMetric)`
into flat west-coast 4D Minkowski space `(ℝ⁴, westCoastMinkowskiMetric4)`. -/
theorem isLocalIsometry_sphericalToCartesian :
    sphericalMinkowskiMetric.IsLocalIsometry westCoastMinkowskiMetric4 sphericalToCartesian where
  contMDiff := contMDiff_sphericalToCartesian
  apply_mfderiv x v w := by
    rw [westCoastMinkowskiMetric4_apply, mfderiv_sphericalToCartesian, mfderiv_sphericalToCartesian,
      westCoast_sphericalToCartesianJac]
    exact (sphericalMinkowskiMetric_apply x v w).symm
  isInvertible_mfderiv x := by
    let J := sphericalToCartesianJac x.1
    have hinjJ : Function.Injective J := by
      refine (injective_iff_map_eq_zero J).mpr fun v hv ↦ ?_
      have hsub : ∀ w : EuclideanSpace ℝ (Fin 4), sphericalBilin4 x.1 v w = 0 := by
        intro w
        rw [← westCoast_sphericalToCartesianJac x.1 v w]
        change westCoastMinkowskiBilin4CLM (J v) (J w) = 0
        rw [hv, map_zero, _root_.zero_apply]
      have hsep := (sphericalMinkowskiMetric.nondegenerate x).1 ((toSphericalVec x).symm v)
      have hv0 : (toSphericalVec x).symm v = 0 := by
        apply hsep
        intro w
        rw [ContinuousLinearMap.toBilinForm_apply, sphericalMinkowskiMetric_apply,
          ContinuousLinearEquiv.apply_symm_apply]
        exact hsub (toSphericalVec x w)
      exact (toSphericalVec x).symm.injective (hv0.trans (map_zero _).symm)
    have hsurjJ : Function.Surjective J :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinjJ
    let eJ : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      ContinuousLinearEquiv.ofBijective J
        (LinearMap.ker_eq_bot.mpr hinjJ) (LinearMap.range_eq_top.mpr hsurjJ)
    refine ⟨(toSphericalVec x).trans
      (eJ.trans (NormedSpace.fromTangentSpace (sphericalToCartesian x)).symm), ?_⟩
    ext v
    apply (NormedSpace.fromTangentSpace (sphericalToCartesian x)).injective
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.apply_symm_apply]
    exact (mfderiv_sphericalToCartesian x v).symm

@[simp] lemma signature_sphericalMinkowskiMetric (x : SphericalDom) :
    sphericalMinkowskiMetric.signature x = (1, 3) := by
  rw [signature_eq_of_isLocalIsometry isLocalIsometry_sphericalToCartesian x,
    signature_westCoastMinkowskiMetric4]

/-- Any 4D smooth nondegenerate metric admitting a local isometry into `westCoastMinkowskiMetric4`
has identically vanishing Riemann `(1, 3)` curvature tensor. -/
theorem curvatureTensor_eq_zero_of_isLocalIsometry_westCoast
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [T2Space M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ M]
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := M))
    {f : M → EuclideanSpace ℝ (Fin 4)}
    (hf : g.IsLocalIsometry westCoastMinkowskiMetric4 f) (x : M) :
    g.leviCivitaConnection.curvatureTensor x = 0 := by
  have hlc₀ := g.isLeviCivitaConnection_leviCivitaConnection
  have hlcM := westCoastMinkowskiMetric4.isLeviCivitaConnection_leviCivitaConnection
  have htf := (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).mpr hlc₀.torsion
  ext u v w
  let a : EuclideanSpace ℝ (Fin 4) :=
    NormedSpace.fromTangentSpace (f x) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) f x u)
  let b : EuclideanSpace ℝ (Fin 4) :=
    NormedSpace.fromTangentSpace (f x) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) f x v)
  let c : EuclideanSpace ℝ (Fin 4) :=
    NormedSpace.fromTangentSpace (f x) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) f x w)
  let mkConst (d : EuclideanSpace ℝ (Fin 4)) :
      Π y : EuclideanSpace ℝ (Fin 4), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y :=
    fun y ↦ (NormedSpace.fromTangentSpace y).symm d
  have hmkConst (d : EuclideanSpace ℝ (Fin 4)) : CMDiff ∞ (T% (mkConst d)) := by
    rw [contMDiff_vectorSpace_iff_contDiff]
    have hfun : (mkConst d : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) =
        fun _ ↦ d := by
      funext y
      exact (NormedSpace.fromTangentSpace_apply y (mkConst d y)).symm.trans
        ((NormedSpace.fromTangentSpace y).apply_symm_apply d)
    rw [hfun]
    exact contDiff_const
  let Ya := mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) f
    (mkConst a)
  let Yb := mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) f
    (mkConst b)
  let Yc := mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) f
    (mkConst c)
  have hYa : CMDiff ∞ (T% Ya) :=
    (hmkConst a).mpullback_vectorField hf.contMDiff hf.isInvertible_mfderiv (le_refl _)
  have hYb : CMDiff ∞ (T% Yb) :=
    (hmkConst b).mpullback_vectorField hf.contMDiff hf.isInvertible_mfderiv (le_refl _)
  have hYc : CMDiff ∞ (T% Yc) :=
    (hmkConst c).mpullback_vectorField hf.contMDiff hf.isInvertible_mfderiv (le_refl _)
  have heq_dir (d : EuclideanSpace ℝ (Fin 4)) (z : TangentSpace _ x)
      (hd : d = NormedSpace.fromTangentSpace (f x)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) f x z)) :
      mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) f (mkConst d) x =
        z := by
    apply (hf.isInvertible_mfderiv x).injective
    rw [hf.mfderiv_apply_mpullback]
    apply (NormedSpace.fromTangentSpace (f x)).injective
    rw [← hd]
    exact (NormedSpace.fromTangentSpace (f x)).apply_symm_apply d
  have hu : Ya x = u := heq_dir a u rfl
  have hv : Yb x = v := heq_dir b v rfl
  have hw : Yc x = w := heq_dir c w rfl
  have hpar (d₁ d₂ : EuclideanSpace ℝ (Fin 4)) :
      (fun y : M ↦ g.leviCivitaConnection
        (mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) f (mkConst d₂)) y
        (mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) f
          (mkConst d₁) y)) = 0 := by
    funext y
    rw [hf.mpullback_apply_mpullback_of_isLeviCivitaConnection hlc₀ hlcM
      ((hmkConst d₂ (f y)).mdifferentiableAt (by simp))]
    have h0 : westCoastMinkowskiMetric4.leviCivitaConnection (mkConst d₂) (f y)
        (mkConst d₁ (f y)) = 0 := by
      rw [westCoastMinkowskiMetric4_def,
        leviCivitaConnection_constNondegenerateMetric_apply _ _ _
          ((hmkConst d₂ (f y)).mdifferentiableAt (by simp))]
      have hmk₂ : mkConst d₂ = fun _ : EuclideanSpace ℝ (Fin 4) ↦ d₂ := by
        funext z
        exact (NormedSpace.fromTangentSpace_apply z (mkConst d₂ z)).symm.trans
          ((NormedSpace.fromTangentSpace z).apply_symm_apply d₂)
      change (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (EuclideanSpace ℝ (Fin 4)) (mkConst d₂) (f y)) (mkConst d₁ (f y)) = 0
      rw [hmk₂, TauCeti.Manifold.leviCivitaConnection_const_model_space]
      simp
    simp only [mpullback_apply, h0, map_zero, Pi.zero_apply]
  have hbr : mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Ya Yb x = 0 := by
    rw [← (CovariantDerivative.isTorsionFree_iff _).mp htf
      ((hYa x).mdifferentiableAt (by simp)) ((hYb x).mdifferentiableAt (by simp))]
    have h1 := congrFun (hpar a b) x
    have h2 := congrFun (hpar b a) x
    dsimp only [Pi.zero_apply] at h1 h2
    rw [h1, h2, sub_zero]
  rw [← hu, ← hv, ← hw, g.leviCivitaConnection.curvatureTensor_apply x hYa hYb hYc,
    curvatureOperator_apply, hpar b c, hpar a c, hbr]
  simp

/-- The flat spherical Minkowski metric has identically vanishing Riemann `(1, 3)` curvature. -/
@[simp] theorem curvatureTensor_sphericalMinkowskiMetric (x : SphericalDom) :
    sphericalMinkowskiMetric.leviCivitaConnection.curvatureTensor x = 0 :=
  curvatureTensor_eq_zero_of_isLocalIsometry_westCoast sphericalMinkowskiMetric
    isLocalIsometry_sphericalToCartesian x

theorem ricciTensor_sphericalMinkowskiMetric (x : SphericalDom) :
    sphericalMinkowskiMetric.leviCivitaConnection.ricciTensor x = 0 :=
  CovariantDerivative.ricciTensor_eq_zero_of_curvatureTensor_eq_zero _ x
    (curvatureTensor_sphericalMinkowskiMetric x)

theorem scalarCurvature_sphericalMinkowskiMetric (x : SphericalDom) :
    sphericalMinkowskiMetric.scalarCurvature
      sphericalMinkowskiMetric.leviCivitaConnection x = 0 :=
  sphericalMinkowskiMetric.scalarCurvature_eq_zero_of_curvatureTensor_eq_zero _ x
    (curvatureTensor_sphericalMinkowskiMetric x)

end Papers.arxiv_2605_28246

end
