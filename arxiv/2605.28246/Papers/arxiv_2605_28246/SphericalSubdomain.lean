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

public import Papers.arxiv_2605_28246.SphericalMinkowski
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Restriction

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Open Subdomain Frame and Restricted Spherical Minkowski Geometry

Develops the open-subdomain coordinate infrastructure on `U : Opens SphericalDom` (`r > 0`,
`θ ∈ (0, π)`):

1. Pointwise coordinates `openPt`, tangent identification `toOpenVec`, smooth coordinate frame
   `openCoordField`, coordinate basis `openCoordBasis`, vanishing Lie brackets, and multivariable
   `(t, r)` derivative helpers (`hasFDerivAt_radialTime`, `contMDiff_radialTime`,
   `contDiff_deriv_fst`, `contDiff_deriv_snd`).
2. Restricted flat west-coast spherical Minkowski metric `sphericalMinkowskiSub U`, signature
   `(1, 3)`, vanishing Riemann/Ricci/scalar curvature, and explicit spherical Christoffel symbols.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Function LinearMap.BilinForm Manifold Metric Set
open TauCeti TauCeti.Manifold TauCeti.Manifold.ContMDiffNondegenerateMetric TopologicalSpace
open VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2605_28246

private lemma fin4_elim {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (i : Fin 4) : P i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-! ### 1. Open-Subdomain Coordinate Frame and Smooth Radial-Time Calculus -/

section OpenSubdomain

variable {U : Opens SphericalDom}

/-- Pointwise coordinate projection from `U : Opens SphericalDom` into `ℝ⁴`. -/
def openPt (x : U) : EuclideanSpace ℝ (Fin 4) := x.1.1

lemma openPt_def (x : U) : openPt x = x.1.1 := by
  unfold openPt; rfl

lemma openPt_r_pos (x : U) : 0 < openPt x 1 := (mem_sphericalDom_iff.mp x.1.2).1

lemma openPt_theta_mem (x : U) : openPt x 2 ∈ Ioo 0 Real.pi := (mem_sphericalDom_iff.mp x.1.2).2

lemma openPt_sin_pos (x : U) : 0 < Real.sin (openPt x 2) :=
  sin_pos_of_mem_sphericalDom x.1

/-- Canonical identification `T_x U ≃L[ℝ] ℝ⁴` for `U : Opens SphericalDom`. -/
def toOpenVec (x : U) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x).trans (toSphericalVec x.1)

lemma toOpenVec_apply (x : U) (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    toOpenVec x v = toSphericalVec x.1 (tangentSpaceOpenEquiv x v) := by
  unfold toOpenVec; rfl

lemma toOpenVec_eq_coe (x : U) (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    toOpenVec x v = v := by
  rw [toOpenVec_apply, toSphericalVec_eq_coe, tangentSpaceOpenEquiv_apply]

/-- Standard coordinate vector field `∂/∂xⁱ` on `U : Opens SphericalDom`. -/
def openCoordField (U : Opens SphericalDom) (i : Fin 4) :
    Π x : U, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x :=
  fun x ↦ (toOpenVec x).symm (coordVec i)

lemma openCoordField_def (U : Opens SphericalDom) (i : Fin 4) (x : U) :
    openCoordField U i x = (toOpenVec x).symm (coordVec i) := by
  unfold openCoordField; rfl

@[simp] lemma toOpenVec_openCoordField (U : Opens SphericalDom) (i : Fin 4) (x : U) :
    toOpenVec x (openCoordField U i x) = coordVec i := by
  rw [openCoordField_def, ContinuousLinearEquiv.apply_symm_apply]

lemma openCoordField_eq_coordVec (U : Opens SphericalDom) (i : Fin 4) (x : U) :
    (openCoordField U i x : EuclideanSpace ℝ (Fin 4)) = coordVec i :=
  (toOpenVec_eq_coe x (openCoordField U i x)).symm.trans (toOpenVec_openCoordField U i x)

lemma openCoordField_eq_mpullback (U : Opens SphericalDom) (i : Fin 4) :
    openCoordField U i =
      mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (Subtype.val : U → SphericalDom) (coordField i) := by
  funext x
  apply (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x).injective
  apply (toSphericalVec x.1).injective
  rw [← toOpenVec_apply, toOpenVec_openCoordField, VectorField.mpullback_apply, mfderiv_subtype_val]
  have hinv : (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x)
      ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x :
        TangentSpace _ x →L[ℝ] TangentSpace _ x.1).inverse (coordField i x.1)) =
      coordField i x.1 :=
    ContinuousLinearMap.IsInvertible.self_apply_inverse
      ⟨tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x, rfl⟩ (coordField i x.1)
  rw [hinv, toSphericalVec_coordField]

lemma contMDiff_openCoordField (U : Opens SphericalDom) (i : Fin 4) :
    CMDiff ∞ (T% (openCoordField U i)) := by
  rw [openCoordField_eq_mpullback]
  exact (contMDiff_coordField i).mpullback_vectorField
    (contMDiff_subtype_val (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (U := U))
    (fun x ↦ ⟨tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x,
      (mfderiv_subtype_val x).symm⟩)
    (le_refl _)

lemma mdifferentiableAt_openCoordField (U : Opens SphericalDom) (i : Fin 4) (x : U) :
    MDiffAt (T% (openCoordField U i)) x :=
  (contMDiff_openCoordField U i x).mdifferentiableAt (by simp)

/-- Coordinate basis on `T_x U` induced by `openCoordField U i x`. -/
def openCoordBasis (U : Opens SphericalDom) (x : U) :
    Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map (toOpenVec x).symm.toLinearEquiv

@[simp] lemma openCoordBasis_apply (U : Opens SphericalDom) (x : U) (i : Fin 4) :
    openCoordBasis U x i = openCoordField U i x := by
  unfold openCoordBasis
  rw [openCoordField_def, coordVec_def]
  simp [Module.Basis.map_apply]

lemma contMDiff_openPt (U : Opens SphericalDom) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (openPt (U := U)) :=
  (contMDiff_subtype_val (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (U := SphericalDom)).comp
    (contMDiff_subtype_val (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (U := U))

lemma mdifferentiableAt_openPt (U : Opens SphericalDom) (x : U) :
    MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (openPt (U := U)) x :=
  (contMDiff_openPt U x).mdifferentiableAt (by simp)

lemma mvfderiv_openPt_apply (U : Opens SphericalDom) (x : U)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (openPt (U := U)) x v = toOpenVec x v := by
  have hcomp : (openPt (U := U)) =
      (Subtype.val : SphericalDom → EuclideanSpace ℝ (Fin 4)) ∘
        (Subtype.val : U → SphericalDom) := by
    funext y; exact openPt_def y
  rw [mvfderiv_apply_eq_mfderiv_apply, hcomp, mfderiv_comp_apply x
      ((contMDiff_subtype_val (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
        (U := SphericalDom) (n := ∞) x.1).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
        (U := U) (n := ∞) x).mdifferentiableAt (by simp)) v,
    mfderiv_subtype_val, mfderiv_subtype_val,
    ContinuousLinearEquiv.coe_coe, tangentSpaceOpenEquiv_apply,
    ContinuousLinearEquiv.coe_coe, tangentSpaceOpenEquiv_apply]
  exact (toOpenVec_eq_coe x v).symm

lemma mlieBracket_openCoordField (U : Opens SphericalDom) (i j : Fin 4) (x : U) :
    mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (openCoordField U i) (openCoordField U j) x =
      0 := by
  have hext : extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x = openPt (U := U) := by
    ext y
    simp [extChartAt, Opens.chartAt_eq, chartAt, openPt_def]
  refine (eq_mlieBracket_of_mvfderiv_extChartAt
    (mdifferentiableAt_openCoordField U i x) (mdifferentiableAt_openCoordField U j x) ?_).symm
  have hval (k : Fin 4) (y : U) :
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) y (openCoordField U k y) = coordVec k := by
    rw [hext, mvfderiv_openPt_apply, toOpenVec_openCoordField]
  simp_rw [hval]
  rw [hext, mvfderiv_openPt_apply, mvfderiv_const, mvfderiv_const]
  simp only [_root_.zero_apply, sub_self, map_zero]

lemma mvfderiv_ambient_apply {U : Opens SphericalDom}
    {F : EuclideanSpace ℝ (Fin 4) → ℝ} {x : U}
    (hF : DifferentiableAt ℝ F (openPt x))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (fun y : U ↦ F (openPt y)) x v =
      fderiv ℝ F (openPt x) (toOpenVec x v) := by
  change mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (F ∘ openPt (U := U)) x v = _
  rw [mvfderiv_comp_apply_of_differentiableAt (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      (φ := F) (g := openPt (U := U)) hF (mdifferentiableAt_openPt U x) v,
    mvfderiv_openPt_apply]

lemma mvfderiv_ambient_openCoordField {U : Opens SphericalDom}
    {F : EuclideanSpace ℝ (Fin 4) → ℝ} {x : U}
    (hF : DifferentiableAt ℝ F (openPt x)) (i : Fin 4) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (fun y : U ↦ F (openPt y)) x (openCoordField U i x) =
      fderiv ℝ F (openPt x) (coordVec i) := by
  rw [mvfderiv_ambient_apply hF, toOpenVec_openCoordField]

lemma hasDerivAt_pair_fst (t r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s, r)) (1, 0) t := by
  rw [hasDerivAt_iff_hasFDerivAt]
  exact ((hasFDerivAt_id t).prodMk (hasFDerivAt_const r t)).congr_fderiv (by ext <;> simp)

lemma hasDerivAt_pair_snd (t r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (t, s)) (0, 1) r := by
  rw [hasDerivAt_iff_hasFDerivAt]
  exact ((hasFDerivAt_const t r).prodMk (hasFDerivAt_id r)).congr_fderiv (by ext <;> simp)

lemma hasFDerivAt_radialTime {f : ℝ → ℝ → ℝ} {y : EuclideanSpace ℝ (Fin 4)}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 4) ↦ f (z 0) (z 1))
      (deriv (fun t ↦ f t (y 1)) (y 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) +
        deriv (fun r ↦ f (y 0) r) (y 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)) y := by
  have hp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 4) ↦ (z 0, z 1))
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).prod
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4))) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.prodMk
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt
  have hcomp := ((hf.differentiable (by simp)).differentiableAt (x := (y 0, y 1))).hasFDerivAt.comp
    y hp
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    _root_.add_apply, smul_apply, smul_eq_mul, EuclideanSpace.proj, PiLp.proj_apply]
  have hf_at : DifferentiableAt ℝ (Function.uncurry f) (y 0, y 1) :=
    (hf.differentiable (by simp)).differentiableAt
  have ht : HasDerivAt (fun t ↦ f t (y 1))
      (fderiv ℝ (Function.uncurry f) (y 0, y 1) (1, 0)) (y 0) := by
    simpa [Function.comp_def] using
      hf_at.hasFDerivAt.comp_hasDerivAt (y 0) (hasDerivAt_pair_fst (y 0) (y 1))
  have hr : HasDerivAt (fun r ↦ f (y 0) r)
      (fderiv ℝ (Function.uncurry f) (y 0, y 1) (0, 1)) (y 1) := by
    simpa [Function.comp_def] using
      hf_at.hasFDerivAt.comp_hasDerivAt (y 1) (hasDerivAt_pair_snd (y 0) (y 1))
  rw [ht.deriv, hr.deriv]
  have hvec : (v 0, v 1) = v 0 • (1, 0) + v 1 • (0, 1) := by ext <;> simp
  rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

lemma mvfderiv_radialTime_openCoordField (U : Opens SphericalDom) {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (x : U) (i : Fin 4) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (fun y : U ↦ f (openPt y 0) (openPt y 1)) x (openCoordField U i x) =
      match i with
      | 0 => deriv (fun t ↦ f t (openPt x 1)) (openPt x 0)
      | 1 => deriv (fun r ↦ f (openPt x 0) r) (openPt x 1)
      | 2 => 0
      | 3 => 0 := by
  have hfd := hasFDerivAt_radialTime (y := openPt x) hf
  rw [mvfderiv_ambient_openCoordField hfd.differentiableAt i, hfd.fderiv]
  fin_cases i <;> simp [EuclideanSpace.proj]

lemma contMDiff_radialTime (U : Opens SphericalDom) {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞
      (fun y : U ↦ f (openPt y 0) (openPt y 1)) := by
  have hpair : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 4) ↦ (z 0, z 1)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.prodMk
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
  exact (hf.comp hpair).contMDiff.comp (contMDiff_openPt U)

/-- Partial derivatives of a smooth `(t, r)` function are again smooth `(t, r)` functions. -/
lemma contDiff_deriv_fst {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (Function.uncurry fun t r ↦ deriv (fun s ↦ f s r) t) := by
  have heq : Function.uncurry (fun t r ↦ deriv (fun s ↦ f s r) t) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (1, 0) := by
    ext ⟨t, r⟩
    have h1 : HasDerivAt (fun s ↦ f s r)
        (fderiv ℝ (Function.uncurry f) (t, r) (1, 0)) t := by
      have hf_at := ((hf.differentiable (by simp)).differentiableAt (x := (t, r))).hasFDerivAt
      simpa [Function.comp_def] using
        hf_at.comp_hasDerivAt t (hasDerivAt_pair_fst t r)
    exact h1.deriv
  rw [heq]
  exact ((hf.fderiv_right (by simp)).clm_apply contDiff_const)

lemma contDiff_deriv_snd {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (Function.uncurry fun t r ↦ deriv (fun s ↦ f t s) r) := by
  have heq : Function.uncurry (fun t r ↦ deriv (fun s ↦ f t s) r) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (0, 1) := by
    ext ⟨t, r⟩
    have h1 : HasDerivAt (fun s ↦ f t s)
        (fderiv ℝ (Function.uncurry f) (t, r) (0, 1)) r := by
      have hf_at := ((hf.differentiable (by simp)).differentiableAt (x := (t, r))).hasFDerivAt
      simpa [Function.comp_def] using
        hf_at.comp_hasDerivAt r (hasDerivAt_pair_snd t r)
    exact h1.deriv
  rw [heq]
  exact ((hf.fderiv_right (by simp)).clm_apply contDiff_const)

end OpenSubdomain

/-! ### 2. Flat Spherical Minkowski Metric Restricted to `U` and Its Christoffel Symbols -/

section FlatSubdomain

variable (U : Opens SphericalDom)

/-- The flat spherical Minkowski metric restricted to `U : Opens SphericalDom`. -/
def sphericalMinkowskiSub :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) :=
  sphericalMinkowskiMetric.restrictOpenTangentSpace U

lemma sphericalMinkowskiSub_def :
    sphericalMinkowskiSub U = sphericalMinkowskiMetric.restrictOpenTangentSpace U := by
  unfold sphericalMinkowskiSub; rfl

@[simp] lemma sphericalMinkowskiSub_apply (x : U)
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    sphericalMinkowskiSub U x u v =
      toOpenVec x u 0 * toOpenVec x v 0 -
        toOpenVec x u 1 * toOpenVec x v 1 -
        openPt x 1 ^ 2 * (toOpenVec x u 2 * toOpenVec x v 2) -
        (openPt x 1 * Real.sin (openPt x 2)) ^ 2 * (toOpenVec x u 3 * toOpenVec x v 3) := by
  rw [sphericalMinkowskiSub_def, restrictOpenTangentSpace_apply, sphericalMinkowskiMetric_apply]
  rfl

theorem isLocalIsometry_sphericalMinkowskiSub_westCoast :
    (sphericalMinkowskiSub U).IsLocalIsometry westCoastMinkowskiMetric4
      (sphericalToCartesian ∘ Subtype.val) :=
  isLocalIsometry_sphericalToCartesian.comp
    (sphericalMinkowskiMetric.isLocalIsometry_subtype_val (U := U))

@[simp] lemma signature_sphericalMinkowskiSub (x : U) :
    (sphericalMinkowskiSub U).signature x = (1, 3) := by
  rw [signature_eq_of_isLocalIsometry (isLocalIsometry_sphericalMinkowskiSub_westCoast U) x,
    signature_westCoastMinkowskiMetric4]

@[simp] theorem curvatureTensor_sphericalMinkowskiSub (x : U) :
    (sphericalMinkowskiSub U).leviCivitaConnection.curvatureTensor x = 0 :=
  curvatureTensor_eq_zero_of_isLocalIsometry_westCoast (sphericalMinkowskiSub U)
    (isLocalIsometry_sphericalMinkowskiSub_westCoast U) x

theorem ricciTensor_sphericalMinkowskiSub (x : U) :
    (sphericalMinkowskiSub U).leviCivitaConnection.ricciTensor x = 0 :=
  CovariantDerivative.ricciTensor_eq_zero_of_curvatureTensor_eq_zero _ x
    (curvatureTensor_sphericalMinkowskiSub U x)

theorem scalarCurvature_sphericalMinkowskiSub (x : U) :
    (sphericalMinkowskiSub U).scalarCurvature
      (sphericalMinkowskiSub U).leviCivitaConnection x = 0 :=
  (sphericalMinkowskiSub U).scalarCurvature_eq_zero_of_curvatureTensor_eq_zero _ x
    (curvatureTensor_sphericalMinkowskiSub U x)

lemma sphericalMinkowskiSub_openCoordField (x : U) (i j : Fin 4) :
    sphericalMinkowskiSub U x (openCoordField U i x) (openCoordField U j x) =
      match i, j with
      | 0, 0 => 1
      | 1, 1 => -1
      | 2, 2 => -(openPt x 1 ^ 2)
      | 3, 3 => -((openPt x 1 * Real.sin (openPt x 2)) ^ 2)
      | _, _ => 0 := by
  simp only [sphericalMinkowskiSub_apply, toOpenVec_openCoordField, coordVec_apply]
  fin_cases i <;> fin_cases j <;> simp

private lemma mvfderiv_sphericalMinkowskiSub_coord (x : U) (i j k : Fin 4) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (fun y : U ↦ sphericalMinkowskiSub U y (openCoordField U j y) (openCoordField U k y))
        x (openCoordField U i x) =
      match j, k, i with
      | 2, 2, 1 => -2 * openPt x 1
      | 3, 3, 1 => -2 * openPt x 1 * Real.sin (openPt x 2) ^ 2
      | 3, 3, 2 => -2 * openPt x 1 ^ 2 * Real.sin (openPt x 2) * Real.cos (openPt x 2)
      | _, _, _ => 0 := by
  have hp1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)) (openPt x) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt
  have hp2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 2)
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)) (openPt x) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt
  have hzero (c : ℝ)
      (hc : (fun y : U ↦ sphericalMinkowskiSub U y (openCoordField U j y)
        (openCoordField U k y)) = fun _ : U ↦ c) :
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
          (fun y : U ↦ sphericalMinkowskiSub U y (openCoordField U j y) (openCoordField U k y))
          x (openCoordField U i x) = 0 := by
    rw [hc, mvfderiv_const]; rfl
  fin_cases j <;> fin_cases k <;> dsimp
  · exact hzero 1 (funext fun y ↦ sphericalMinkowskiSub_openCoordField U y 0 0) |>.trans
      (by fin_cases i <;> rfl)
  · exact hzero 0 (funext fun y ↦ sphericalMinkowskiSub_openCoordField U y 0 1) |>.trans
      (by fin_cases i <;> rfl)
  · exact hzero 0 (funext fun y ↦ sphericalMinkowskiSub_openCoordField U y 0 2) |>.trans
      (by fin_cases i <;> rfl)
  · exact hzero 0 (funext fun y ↦ sphericalMinkowskiSub_openCoordField U y 0 3) |>.trans
      (by fin_cases i <;> rfl)
  · exact hzero 0 (funext fun y ↦ sphericalMinkowskiSub_openCoordField U y 1 0) |>.trans
      (by fin_cases i <;> rfl)
  · exact hzero (-1) (funext fun y ↦ sphericalMinkowskiSub_openCoordField U y 1 1) |>.trans
      (by fin_cases i <;> rfl)
  · exact hzero 0 (funext fun y ↦ sphericalMinkowskiSub_openCoordField U y 1 2) |>.trans
      (by fin_cases i <;> rfl)
  · exact hzero 0 (funext fun y ↦ sphericalMinkowskiSub_openCoordField U y 1 3) |>.trans
      (by fin_cases i <;> rfl)
  · exact hzero 0 (funext fun y ↦ sphericalMinkowskiSub_openCoordField U y 2 0) |>.trans
      (by fin_cases i <;> rfl)
  · exact hzero 0 (funext fun y ↦ sphericalMinkowskiSub_openCoordField U y 2 1) |>.trans
      (by fin_cases i <;> rfl)
  · have hfun : (fun y : U ↦ sphericalMinkowskiSub U y (openCoordField U 2 y)
        (openCoordField U 2 y)) = fun y : U ↦ -(openPt y 1 ^ 2) :=
      funext fun y ↦ sphericalMinkowskiSub_openCoordField U y 2 2
    have hd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 4) ↦ -(z 1 ^ 2))
        (-((2 • openPt x 1 ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4))) (openPt x) :=
      (hp1.pow 2).neg
    rw [hfun, mvfderiv_ambient_openCoordField hd.differentiableAt i, hd.fderiv]
    fin_cases i <;> simp [EuclideanSpace.proj]
  · exact hzero 0 (funext fun y ↦ sphericalMinkowskiSub_openCoordField U y 2 3) |>.trans
      (by fin_cases i <;> rfl)
  · exact hzero 0 (funext fun y ↦ sphericalMinkowskiSub_openCoordField U y 3 0) |>.trans
      (by fin_cases i <;> rfl)
  · exact hzero 0 (funext fun y ↦ sphericalMinkowskiSub_openCoordField U y 3 1) |>.trans
      (by fin_cases i <;> rfl)
  · exact hzero 0 (funext fun y ↦ sphericalMinkowskiSub_openCoordField U y 3 2) |>.trans
      (by fin_cases i <;> rfl)
  · have hfun : (fun y : U ↦ sphericalMinkowskiSub U y (openCoordField U 3 y)
        (openCoordField U 3 y)) =
        fun y : U ↦ -((openPt y 1 * Real.sin (openPt y 2)) ^ 2) :=
      funext fun y ↦ sphericalMinkowskiSub_openCoordField U y 3 3
    have hs2 := (Real.hasDerivAt_sin (openPt x 2)).comp_hasFDerivAt (openPt x) hp2
    have hd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 4) ↦ -((z 1 * Real.sin (z 2)) ^ 2)) _
        (openPt x) :=
      ((hp1.mul hs2).pow 2).neg
    rw [hfun, mvfderiv_ambient_openCoordField hd.differentiableAt i, hd.fderiv]
    fin_cases i <;> simp [EuclideanSpace.proj] <;> ring

private lemma sphericalMinkowskiSub_koszul_val (x : U) (i j k : Fin 4) :
    2 * sphericalMinkowskiSub U x
        ((sphericalMinkowskiSub U).leviCivitaConnection (openCoordField U j) x
          (openCoordField U i x)) (openCoordField U k x) =
      match i, j, k with
      | 1, 2, 2 => -2 * openPt x 1
      | 2, 1, 2 => -2 * openPt x 1
      | 2, 2, 1 => 2 * openPt x 1
      | 1, 3, 3 => -2 * openPt x 1 * Real.sin (openPt x 2) ^ 2
      | 3, 1, 3 => -2 * openPt x 1 * Real.sin (openPt x 2) ^ 2
      | 3, 3, 1 => 2 * openPt x 1 * Real.sin (openPt x 2) ^ 2
      | 2, 3, 3 => -2 * openPt x 1 ^ 2 * Real.sin (openPt x 2) * Real.cos (openPt x 2)
      | 3, 2, 3 => -2 * openPt x 1 ^ 2 * Real.sin (openPt x 2) * Real.cos (openPt x 2)
      | 3, 3, 2 => 2 * openPt x 1 ^ 2 * Real.sin (openPt x 2) * Real.cos (openPt x 2)
      | _, _, _ => 0 := by
  have hkosz := (sphericalMinkowskiSub U).two_apply_leviCivitaConnection_eq_koszul
    (mdifferentiableAt_openCoordField U i x) (mdifferentiableAt_openCoordField U j x)
    (mdifferentiableAt_openCoordField U k x)
  rw [(sphericalMinkowskiSub U).koszul_apply] at hkosz
  simp only [mlieBracket_openCoordField, mvfderiv_sphericalMinkowskiSub_coord,
    map_zero, _root_.zero_apply, add_zero, sub_zero] at hkosz
  rw [hkosz]
  induction i using fin4_elim <;> induction j using fin4_elim <;>
    induction k using fin4_elim <;> simp

private lemma sphericalMinkowskiSub_expected_inner (x : U) (i j k : Fin 4) :
    2 * sphericalMinkowskiSub U x
        (match i, j with
        | 1, 2 => (openPt x 1)⁻¹ • openCoordField U 2 x
        | 2, 1 => (openPt x 1)⁻¹ • openCoordField U 2 x
        | 2, 2 => -(openPt x 1) • openCoordField U 1 x
        | 1, 3 => (openPt x 1)⁻¹ • openCoordField U 3 x
        | 3, 1 => (openPt x 1)⁻¹ • openCoordField U 3 x
        | 2, 3 => (Real.cos (openPt x 2) / Real.sin (openPt x 2)) • openCoordField U 3 x
        | 3, 2 => (Real.cos (openPt x 2) / Real.sin (openPt x 2)) • openCoordField U 3 x
        | 3, 3 => -(openPt x 1 * Real.sin (openPt x 2) ^ 2) • openCoordField U 1 x -
            (Real.sin (openPt x 2) * Real.cos (openPt x 2)) • openCoordField U 2 x
        | _, _ => 0) (openCoordField U k x) =
      match i, j, k with
      | 1, 2, 2 => -2 * openPt x 1
      | 2, 1, 2 => -2 * openPt x 1
      | 2, 2, 1 => 2 * openPt x 1
      | 1, 3, 3 => -2 * openPt x 1 * Real.sin (openPt x 2) ^ 2
      | 3, 1, 3 => -2 * openPt x 1 * Real.sin (openPt x 2) ^ 2
      | 3, 3, 1 => 2 * openPt x 1 * Real.sin (openPt x 2) ^ 2
      | 2, 3, 3 => -2 * openPt x 1 ^ 2 * Real.sin (openPt x 2) * Real.cos (openPt x 2)
      | 3, 2, 3 => -2 * openPt x 1 ^ 2 * Real.sin (openPt x 2) * Real.cos (openPt x 2)
      | 3, 3, 2 => 2 * openPt x 1 ^ 2 * Real.sin (openPt x 2) * Real.cos (openPt x 2)
      | _, _, _ => 0 := by
  have hr : openPt x 1 ≠ 0 := (openPt_r_pos x).ne'
  have hs : Real.sin (openPt x 2) ≠ 0 := (openPt_sin_pos x).ne'
  dsimp only at hr hs
  induction i using fin4_elim
  · induction j using fin4_elim <;> induction k using fin4_elim <;> dsimp only <;>
      simp only [map_zero, _root_.zero_apply, mul_zero]
  · induction j using fin4_elim <;> induction k using fin4_elim <;> dsimp only <;>
      simp only [map_smul, map_zero, _root_.zero_apply, smul_apply, smul_eq_mul,
        sphericalMinkowskiSub_openCoordField, mul_zero] <;>
      field_simp <;> norm_cast
  · induction j using fin4_elim <;> induction k using fin4_elim <;> dsimp only <;>
      simp only [map_smul, map_zero, _root_.zero_apply, smul_apply, smul_eq_mul,
        sphericalMinkowskiSub_openCoordField, mul_zero] <;>
      field_simp <;> norm_cast; ring
  · induction j using fin4_elim <;> induction k using fin4_elim <;> dsimp only <;>
      simp only [map_sub, map_smul, map_zero, _root_.zero_apply, smul_apply, _root_.sub_apply,
        smul_eq_mul, sphericalMinkowskiSub_openCoordField, mul_zero] <;>
      field_simp <;> norm_cast <;> ring

/-- Explicit Levi-Civita connection of the flat spherical Minkowski metric on `openCoordField`. -/
theorem leviCivitaConnection_sphericalMinkowskiSub_openCoordField (x : U) (i j : Fin 4) :
    (sphericalMinkowskiSub U).leviCivitaConnection (openCoordField U j) x (openCoordField U i x) =
      match i, j with
      | 1, 2 => (openPt x 1)⁻¹ • openCoordField U 2 x
      | 2, 1 => (openPt x 1)⁻¹ • openCoordField U 2 x
      | 2, 2 => -(openPt x 1) • openCoordField U 1 x
      | 1, 3 => (openPt x 1)⁻¹ • openCoordField U 3 x
      | 3, 1 => (openPt x 1)⁻¹ • openCoordField U 3 x
      | 2, 3 => (Real.cos (openPt x 2) / Real.sin (openPt x 2)) • openCoordField U 3 x
      | 3, 2 => (Real.cos (openPt x 2) / Real.sin (openPt x 2)) • openCoordField U 3 x
      | 3, 3 => -(openPt x 1 * Real.sin (openPt x 2) ^ 2) • openCoordField U 1 x -
          (Real.sin (openPt x 2) * Real.cos (openPt x 2)) • openCoordField U 2 x
      | _, _ => 0 := by
  rw [← sub_eq_zero]
  refine ((sphericalMinkowskiSub U).nondegenerate x).1 _ fun w ↦ ?_
  rw [ContinuousLinearMap.toBilinForm_apply, map_sub, _root_.sub_apply, sub_eq_zero]
  have hspan : w = ∑ k : Fin 4, toOpenVec x w k • openCoordField U k x := by
    apply (toOpenVec x).injective
    rw [map_sum]
    simp_rw [map_smul, toOpenVec_openCoordField]
    ext a
    fin_cases a <;> simp [Fin.sum_univ_four, coordVec_apply]
  rw [hspan, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [map_smul, smul_eq_mul]
  congr 1
  apply mul_left_cancel₀ (two_ne_zero' ℝ)
  rw [sphericalMinkowskiSub_koszul_val]
  exact (sphericalMinkowskiSub_expected_inner U x i j k).symm

end FlatSubdomain

end Papers.arxiv_2605_28246

end
