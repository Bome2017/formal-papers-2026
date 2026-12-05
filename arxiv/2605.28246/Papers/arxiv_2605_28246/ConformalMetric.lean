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

public import PaperLib.Geometry.PseudoRiemannian.Conformal.WeylCurvature
public import Papers.arxiv_2605_28246.SphericalSubdomain

import Mathlib.Analysis.Calculus.Deriv.Inv
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Conformally Flat Spherically Symmetric Spacetime Metric and Connection

Constructs the conformally flat spacetime geometry on `U : Opens SphericalDom` with line element
`ds² = A(t, r)⁻² (dt² - dr² - r²(dθ² + sin²θ dφ²))`:

1. General conformal metric `conformalMetric U Θ hΘ hΘ_pos`, Lorentzian signature `(1, 3)`, and
   vanishing Weyl tensor via `weylTensor_conformalScale`.
2. Radial-time specialization `invAbsRadialTime U A` and `radialTimeMetric U A hA hAne`,
   logarithmic derivative 1-form `logDerivForm_invAbsRadialTime`, dual basis `conformalDualVec`,
   `metricTrace_radialTimeMetric`, and explicit Christoffel symbols
   `leviCivitaConnection_radialTimeMetric_openCoordField`.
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

private lemma eq_coordVec_ext {v w : EuclideanSpace ℝ (Fin 4)}
    (h0 : v 0 = w 0) (h1 : v 1 = w 1) (h2 : v 2 = w 2) (h3 : v 3 = w 3) : v = w := by
  ext c; fin_cases c <;> assumption

section ConformalGeometry

variable (U : Opens SphericalDom)

/-- The conformally flat metric `g = Θ² g₀` on `U : Opens SphericalDom`. -/
def conformalMetric (Θ : U → ℝ)
    (hΘ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x : U, 0 < Θ x) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) :=
  (sphericalMinkowskiSub U).conformalScale Θ hΘ hΘ_pos

lemma conformalMetric_def (Θ : U → ℝ)
    (hΘ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x : U, 0 < Θ x) :
    conformalMetric U Θ hΘ hΘ_pos = (sphericalMinkowskiSub U).conformalScale Θ hΘ hΘ_pos := by
  unfold conformalMetric; rfl

@[simp] lemma conformalMetric_apply (Θ : U → ℝ)
    (hΘ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x : U, 0 < Θ x)
    (x : U) (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    conformalMetric U Θ hΘ hΘ_pos x u v = Θ x ^ 2 * sphericalMinkowskiSub U x u v := by
  rw [conformalMetric_def, conformalScale_apply]

/-- The conformally rescaled spherical metric always has west-coast Lorentzian signature
`(1, 3)`. -/
@[simp] theorem signature_conformalMetric (Θ : U → ℝ)
    (hΘ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x : U, 0 < Θ x)
    (x : U) :
    (conformalMetric U Θ hΘ hΘ_pos).signature x = (1, 3) := by
  let g := conformalMetric U Θ hΘ hΘ_pos
  let g₀ := sphericalMinkowskiSub U
  have hQ : (g x).toBilinForm.toQuadraticMap = (Θ x ^ 2) • (g₀ x).toBilinForm.toQuadraticMap := by
    ext v; simp [g, g₀, LinearMap.BilinMap.toQuadraticMap_apply]
  have hpos : 0 < Θ x ^ 2 := sq_pos_of_pos (hΘ_pos x)
  have hsig := signature_sphericalMinkowskiSub U x
  apply Prod.ext
  · rw [signature_fst, hQ, QuadraticForm.sigPos_smul_of_pos _ hpos, ← g₀.signature_fst, hsig]
  · rw [signature_snd, hQ, QuadraticForm.sigNeg_smul_of_pos _ hpos, ← g₀.signature_snd, hsig]

/-- Conformal flatness: the Weyl tensor of `conformalMetric U Θ hΘ hΘ_pos` vanishes identically. -/
@[simp] theorem weylTensor_conformalMetric (Θ : U → ℝ)
    (hΘ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x : U, 0 < Θ x)
    (x : U) :
    (conformalMetric U Θ hΘ hΘ_pos).weylTensor
      (conformalMetric U Θ hΘ hΘ_pos).leviCivitaConnection x = 0 := by
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) ≠ 2 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  rw [conformalMetric_def,
    (sphericalMinkowskiSub U).weylTensor_conformalScale Θ hΘ hΘ_pos hn x,
    (sphericalMinkowskiSub U).weylTensor_eq_zero_of_curvatureTensor_eq_zero _ x
      (curvatureTensor_sphericalMinkowskiSub U x),
    smul_zero]

/-- Radial-time conformal amplitude `Θ(x) = |A(t, r)|⁻¹` on `U : Opens SphericalDom`. -/
def invAbsRadialTime (A : ℝ → ℝ → ℝ) (x : U) : ℝ := |A (openPt x 0) (openPt x 1)|⁻¹

lemma invAbsRadialTime_def (A : ℝ → ℝ → ℝ) (x : U) :
    invAbsRadialTime U A x = |A (openPt x 0) (openPt x 1)|⁻¹ := by
  unfold invAbsRadialTime; rfl

@[simp] lemma invAbsRadialTime_apply (A : ℝ → ℝ → ℝ) (x : U) :
    invAbsRadialTime U A x = |A (openPt x 0) (openPt x 1)|⁻¹ := by
  unfold invAbsRadialTime; rfl

lemma invAbsRadialTime_pos (A : ℝ → ℝ → ℝ)
    (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0) (x : U) :
    0 < invAbsRadialTime U A x :=
  inv_pos.mpr (abs_pos.mpr (hAne x))

lemma invAbsRadialTime_sq (A : ℝ → ℝ → ℝ) (x : U) :
    invAbsRadialTime U A x ^ 2 = (A (openPt x 0) (openPt x 1))⁻¹ ^ 2 := by
  simp only [invAbsRadialTime_def, inv_pow, sq_abs]

lemma contMDiff_invAbsRadialTime (A : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞ (invAbsRadialTime U A) := by
  have hA_m := contMDiff_radialTime U hA
  intro x
  refine ContMDiffAt.inv₀ ?_ (abs_ne_zero.mpr (hAne x))
  rcases lt_or_gt_of_ne (hAne x) with hneg | hpos
  · have hev : (fun y : U ↦ |A (openPt y 0) (openPt y 1)|) =ᶠ[𝓝 x]
        fun y : U ↦ -(A (openPt y 0) (openPt y 1)) := by
      have hopen : IsOpen {y : U | A (openPt y 0) (openPt y 1) < 0} :=
        isOpen_lt hA_m.continuous continuous_const
      exact Filter.eventually_of_mem (hopen.mem_nhds hneg) fun y hy ↦ abs_of_neg hy
    exact (hA_m x).neg.congr_of_eventuallyEq hev
  · have hev : (fun y : U ↦ |A (openPt y 0) (openPt y 1)|) =ᶠ[𝓝 x]
        fun y : U ↦ A (openPt y 0) (openPt y 1) := by
      have hopen : IsOpen {y : U | 0 < A (openPt y 0) (openPt y 1)} :=
        isOpen_lt continuous_const hA_m.continuous
      exact Filter.eventually_of_mem (hopen.mem_nhds hpos) fun y hy ↦ abs_of_pos hy
    exact (hA_m x).congr_of_eventuallyEq hev

/-- Conformally flat metric `ds² = A(t, r)⁻² (dt² - dr² - r² dΩ²)` on `U : Opens SphericalDom`. -/
def radialTimeMetric (A : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) :=
  conformalMetric U (invAbsRadialTime U A) (contMDiff_invAbsRadialTime U A hA hAne)
    (invAbsRadialTime_pos U A hAne)

lemma radialTimeMetric_def (A : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0) :
    radialTimeMetric U A hA hAne =
      conformalMetric U (invAbsRadialTime U A) (contMDiff_invAbsRadialTime U A hA hAne)
        (invAbsRadialTime_pos U A hAne) := by
  unfold radialTimeMetric; rfl

lemma radialTimeMetric_eq_conformalScale (A : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0) :
    radialTimeMetric U A hA hAne =
      (sphericalMinkowskiSub U).conformalScale (invAbsRadialTime U A)
        (contMDiff_invAbsRadialTime U A hA hAne) (invAbsRadialTime_pos U A hAne) := by
  rw [radialTimeMetric_def, conformalMetric_def]

@[simp] lemma radialTimeMetric_apply (A : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0)
    (x : U) (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    radialTimeMetric U A hA hAne x u v =
      (A (openPt x 0) (openPt x 1))⁻¹ ^ 2 * sphericalMinkowskiSub U x u v := by
  rw [radialTimeMetric_def, conformalMetric_apply, invAbsRadialTime_sq]

lemma radialTimeMetric_openCoordField (A : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0) (x : U) (i j : Fin 4) :
    radialTimeMetric U A hA hAne x (openCoordField U i x) (openCoordField U j x) =
      match i, j with
      | 0, 0 => (A (openPt x 0) (openPt x 1))⁻¹ ^ 2
      | 1, 1 => -((A (openPt x 0) (openPt x 1))⁻¹ ^ 2)
      | 2, 2 => -(openPt x 1 ^ 2 * (A (openPt x 0) (openPt x 1))⁻¹ ^ 2)
      | 3, 3 => -((openPt x 1 * Real.sin (openPt x 2)) ^ 2 * (A (openPt x 0) (openPt x 1))⁻¹ ^ 2)
      | _, _ => 0 := by
  rw [radialTimeMetric_apply, sphericalMinkowskiSub_openCoordField]
  fin_cases i <;> fin_cases j <;> simp <;> ring

@[simp] theorem signature_radialTimeMetric (A : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0) (x : U) :
    (radialTimeMetric U A hA hAne).signature x = (1, 3) := by
  rw [radialTimeMetric_def]
  exact signature_conformalMetric U _ _ _ x

@[simp] theorem weylTensor_radialTimeMetric (A : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0) (x : U) :
    (radialTimeMetric U A hA hAne).weylTensor
      (radialTimeMetric U A hA hAne).leviCivitaConnection x = 0 := by
  rw [radialTimeMetric_def]
  exact weylTensor_conformalMetric U _ _ _ x

/-- The logarithmic derivative 1-form `Υ = Θ⁻¹ dΘ` for `Θ(x) = |A(t, r)|⁻¹` equals
`-(A(t, r))⁻¹ dA`. -/
lemma logDerivForm_invAbsRadialTime (A : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0) (x : U) :
    logDerivForm (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (invAbsRadialTime U A) x =
      -(A (openPt x 0) (openPt x 1))⁻¹ •
        mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
          (fun y : U ↦ A (openPt y 0) (openPt y 1)) x := by
  have hA_m := contMDiff_radialTime U hA
  have hA_diff : MDiffAt (fun y : U ↦ A (openPt y 0) (openPt y 1)) x :=
    (hA_m x).mdifferentiableAt (by simp)
  ext v
  simp only [logDerivForm_apply, invAbsRadialTime_apply, smul_apply, smul_eq_mul, neg_mul]
  rcases lt_or_gt_of_ne (hAne x) with hneg | hpos
  · have hopen : IsOpen {y : U | A (openPt y 0) (openPt y 1) < 0} :=
      isOpen_lt hA_m.continuous continuous_const
    have hev : invAbsRadialTime U A =ᶠ[𝓝 x]
        (fun t : ℝ ↦ (-t)⁻¹) ∘ (fun y : U ↦ A (openPt y 0) (openPt y 1)) :=
      Filter.eventually_of_mem (hopen.mem_nhds hneg) fun y hy ↦ by
        have hy' : A (openPt y 0) (openPt y 1) < 0 := hy
        simp [abs_of_neg hy']
    have hd : HasDerivAt (fun t : ℝ ↦ (-t)⁻¹)
        ((A (openPt x 0) (openPt x 1) ^ 2)⁻¹) (A (openPt x 0) (openPt x 1)) := by
      have h0 := (hasDerivAt_id (A (openPt x 0) (openPt x 1))).neg.inv (neg_ne_zero.mpr (hAne x))
      refine h0.congr_deriv ?_
      rw [Pi.neg_apply, id_eq]
      field_simp [hAne x]
    have hcomp := mvfderiv_comp_apply_of_differentiableAt
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (φ := fun t : ℝ ↦ (-t)⁻¹)
      (g := fun y : U ↦ A (openPt y 0) (openPt y 1)) hd.differentiableAt hA_diff v
    rw [hev.mvfderiv_eq, hcomp, hd.hasFDerivAt.fderiv]
    have hinv : (|A (openPt x 0) (openPt x 1)|⁻¹)⁻¹ = -A (openPt x 0) (openPt x 1) := by
      rw [inv_inv, abs_of_neg hneg]
    rw [hinv]
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    field_simp [hAne x]
  · have hopen : IsOpen {y : U | 0 < A (openPt y 0) (openPt y 1)} :=
      isOpen_lt continuous_const hA_m.continuous
    have hev : invAbsRadialTime U A =ᶠ[𝓝 x]
        (fun t : ℝ ↦ t⁻¹) ∘ (fun y : U ↦ A (openPt y 0) (openPt y 1)) :=
      Filter.eventually_of_mem (hopen.mem_nhds hpos) fun y hy ↦ by
        have hy' : 0 < A (openPt y 0) (openPt y 1) := hy
        simp [abs_of_pos hy']
    have hd : HasDerivAt (fun t : ℝ ↦ t⁻¹)
        (-(A (openPt x 0) (openPt x 1) ^ 2)⁻¹) (A (openPt x 0) (openPt x 1)) := by
      have h0 := hasDerivAt_inv (hAne x)
      have heqv : -(A (openPt x 0) (openPt x 1) ^ 2)⁻¹ = -((A (openPt x 0) (openPt x 1)) ^ 2)⁻¹ :=
        rfl
      rw [heqv]
      exact h0
    have hcomp := mvfderiv_comp_apply_of_differentiableAt
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (φ := fun t : ℝ ↦ t⁻¹)
      (g := fun y : U ↦ A (openPt y 0) (openPt y 1)) hd.differentiableAt hA_diff v
    rw [hev.mvfderiv_eq, hcomp, hd.hasFDerivAt.fderiv]
    have hinv : (|A (openPt x 0) (openPt x 1)|⁻¹)⁻¹ = A (openPt x 0) (openPt x 1) := by
      rw [inv_inv, abs_of_pos hpos]
    rw [hinv]
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    field_simp [hAne x]

lemma logDerivForm_invAbsRadialTime_openCoordField (A : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0) (x : U) (i : Fin 4) :
    logDerivForm (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (invAbsRadialTime U A) x
        (openCoordField U i x) =
      match i with
      | 0 => -(deriv (fun t ↦ A t (openPt x 1)) (openPt x 0)) / A (openPt x 0) (openPt x 1)
      | 1 => -(deriv (fun r ↦ A (openPt x 0) r) (openPt x 1)) / A (openPt x 0) (openPt x 1)
      | 2 => 0
      | 3 => 0 := by
  rw [logDerivForm_invAbsRadialTime U A hA hAne x, smul_apply, smul_eq_mul,
    mvfderiv_radialTime_openCoordField U hA x i]
  induction i using fin4_elim <;> simp [div_eq_mul_inv, mul_comm]

/-- Sharp musical isomorphism `(sphericalMinkowskiSub U).sharp` on a 1-form `η`. -/
lemma sharp_sphericalMinkowskiSub (x : U)
    (η : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x →L[ℝ] ℝ) :
    (sphericalMinkowskiSub U).sharp x η =
      η (openCoordField U 0 x) • openCoordField U 0 x -
        η (openCoordField U 1 x) • openCoordField U 1 x -
        (openPt x 1 ^ 2)⁻¹ • η (openCoordField U 2 x) • openCoordField U 2 x -
        ((openPt x 1 * Real.sin (openPt x 2)) ^ 2)⁻¹ •
          η (openCoordField U 3 x) • openCoordField U 3 x := by
  refine (((sphericalMinkowskiSub U).eq_sharp_iff x _ η).2 fun w ↦ ?_).symm
  have hspan : w = ∑ k : Fin 4, toOpenVec x w k • openCoordField U k x := by
    apply (toOpenVec x).injective
    rw [map_sum]; simp_rw [map_smul, toOpenVec_openCoordField]; ext a
    simp [Finset.sum_apply, coordVec_apply]
  conv_lhs => rw [hspan]
  conv_rhs => rw [hspan]
  have hr : openPt x 1 ^ 2 ≠ 0 := pow_ne_zero 2 (openPt_r_pos x).ne'
  have hrs : (openPt x 1 * Real.sin (openPt x 2)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero (openPt_r_pos x).ne' (openPt_sin_pos x).ne')
  have hr1 : openPt x 1 ≠ 0 := (openPt_r_pos x).ne'
  have hs1 : Real.sin (openPt x 2) ≠ 0 := (openPt_sin_pos x).ne'
  simp only [map_add, map_sub, map_smul, _root_.sub_apply, smul_apply, ContinuousLinearMap.coe_coe,
    smul_eq_mul, Fin.sum_univ_four, sphericalMinkowskiSub_openCoordField]
  field_simp [hr, hrs, hr1, hs1]; ring

/-- Metric dual basis `d_j` of `openCoordBasis U x` for `conformalMetric`. -/
def conformalDualVec (Θ : U → ℝ) (x : U) (j : Fin 4) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x :=
  match j with
  | 0 => (Θ x ^ 2)⁻¹ • openCoordField U 0 x
  | 1 => -((Θ x ^ 2)⁻¹ • openCoordField U 1 x)
  | 2 => -((Θ x ^ 2 * openPt x 1 ^ 2)⁻¹ • openCoordField U 2 x)
  | 3 => -((Θ x ^ 2 * (openPt x 1 * Real.sin (openPt x 2)) ^ 2)⁻¹ • openCoordField U 3 x)

lemma conformalMetric_openCoordBasis_conformalDualVec (Θ : U → ℝ)
    (hΘ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x : U, 0 < Θ x)
    (x : U) (i j : Fin 4) :
    conformalMetric U Θ hΘ hΘ_pos x (openCoordBasis U x i) (conformalDualVec U Θ x j) =
      if i = j then 1 else 0 := by
  have hΘ0 : Θ x ≠ 0 := (hΘ_pos x).ne'
  have hr0 : openPt x 1 ≠ 0 := (openPt_r_pos x).ne'
  have hs0 : Real.sin (openPt x 2) ≠ 0 := (openPt_sin_pos x).ne'
  simp only [openCoordBasis_apply, conformalMetric_apply]
  induction i using fin4_elim <;> induction j using fin4_elim <;>
    dsimp only [conformalDualVec] <;>
    simp only [map_neg, map_smul, smul_eq_mul, sphericalMinkowskiSub_openCoordField,
      mul_zero, neg_zero] <;>
    first | (simp; done) | (simp only [↓reduceIte]; field_simp [hΘ0, hr0, hs0])

/-- Explicit formula for the metric trace of any bilinear form `B` under `conformalMetric`. -/
theorem metricTrace_conformalMetric (Θ : U → ℝ)
    (hΘ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x : U, 0 < Θ x)
    (x : U) (B : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x)) :
    (conformalMetric U Θ hΘ hΘ_pos x).toBilinForm.metricTrace
        ((conformalMetric U Θ hΘ hΘ_pos).nondegenerate x) B =
      (Θ x ^ 2)⁻¹ * (B (openCoordField U 0 x) (openCoordField U 0 x) -
        B (openCoordField U 1 x) (openCoordField U 1 x) -
        (openPt x 1 ^ 2)⁻¹ * B (openCoordField U 2 x) (openCoordField U 2 x) -
        ((openPt x 1 * Real.sin (openPt x 2)) ^ 2)⁻¹ *
          B (openCoordField U 3 x) (openCoordField U 3 x)) := by
  let g := conformalMetric U Θ hΘ hΘ_pos
  rw [LinearMap.BilinForm.metricTrace_eq_sum_of_dual (g.symm x) (g.nondegenerate x) B
      (openCoordBasis U x) (conformalDualVec U Θ x)
      (fun i j ↦ conformalMetric_openCoordBasis_conformalDualVec U Θ hΘ hΘ_pos x i j)]
  simp only [Fin.sum_univ_four, openCoordBasis_apply, conformalDualVec, map_neg, map_smul,
    smul_eq_mul, mul_inv]
  ring

/-- Metric trace formula specialized to `radialTimeMetric U A hA hAne`. -/
theorem metricTrace_radialTimeMetric (A : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0)
    (x : U) (B : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x)) :
    (radialTimeMetric U A hA hAne x).toBilinForm.metricTrace
        ((radialTimeMetric U A hA hAne).nondegenerate x) B =
      A (openPt x 0) (openPt x 1) ^ 2 * (B (openCoordField U 0 x) (openCoordField U 0 x) -
        B (openCoordField U 1 x) (openCoordField U 1 x) -
        (openPt x 1 ^ 2)⁻¹ * B (openCoordField U 2 x) (openCoordField U 2 x) -
        ((openPt x 1 * Real.sin (openPt x 2)) ^ 2)⁻¹ *
          B (openCoordField U 3 x) (openCoordField U 3 x)) := by
  have htr := metricTrace_conformalMetric U (invAbsRadialTime U A)
    (contMDiff_invAbsRadialTime U A hA hAne) (invAbsRadialTime_pos U A hAne) x B
  simp only [invAbsRadialTime_sq, inv_pow, inv_inv] at htr
  rw [radialTimeMetric_def]
  exact htr

private lemma conformalScale_christoffel_prep (A : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0) (x : U) (i j : Fin 4) :
    let g := (sphericalMinkowskiSub U).conformalScale (invAbsRadialTime U A)
      (contMDiff_invAbsRadialTime U A hA hAne) (invAbsRadialTime_pos U A hAne)
    g.leviCivitaConnection (openCoordField U j) x (openCoordField U i x) =
      (sphericalMinkowskiSub U).leviCivitaConnection (openCoordField U j) x
          (openCoordField U i x) +
        (logDerivForm (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (invAbsRadialTime U A) x
            (openCoordField U j x) • openCoordField U i x +
          logDerivForm (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (invAbsRadialTime U A) x
            (openCoordField U i x) • openCoordField U j x -
          sphericalMinkowskiSub U x (openCoordField U i x) (openCoordField U j x) •
            ((-deriv (fun t ↦ A t (openPt x 1)) (openPt x 0) / A (openPt x 0) (openPt x 1)) •
                openCoordField U 0 x +
              (deriv (fun r ↦ A (openPt x 0) r) (openPt x 1) / A (openPt x 0) (openPt x 1)) •
                openCoordField U 1 x)) := by
  intro g
  let hΘ := contMDiff_invAbsRadialTime U A hA hAne
  let hΘ_pos := invAbsRadialTime_pos U A hAne
  have hlc := (sphericalMinkowskiSub U).leviCivitaConnection_of_conformalScale
    (invAbsRadialTime U A) hΘ hΘ_pos (mdifferentiableAt_openCoordField U j x)
    (openCoordField U i x)
  rw [weylConnection_apply] at hlc
  have hcon := eq_add_of_sub_eq hlc.symm
  dsimp only [g]
  have hcancel : ∀ (c : ℝ) (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x),
      (invAbsRadialTime U A x ^ 2 * c) • (invAbsRadialTime U A x ^ 2)⁻¹ • v = c • v :=
    fun c v ↦ by
      rw [smul_smul, mul_comm _ c, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 (hΘ_pos x).ne'),
        mul_one]
  have h0 := logDerivForm_invAbsRadialTime_openCoordField U A hA hAne x 0
  have h1 := logDerivForm_invAbsRadialTime_openCoordField U A hA hAne x 1
  have h2 := logDerivForm_invAbsRadialTime_openCoordField U A hA hAne x 2
  have h3 := logDerivForm_invAbsRadialTime_openCoordField U A hA hAne x 3
  dsimp only at h0 h1 h2 h3
  rw [hcon, conformalTransitionTensor_apply, sharp_conformalScale, conformalScale_apply,
    sharp_sphericalMinkowskiSub, hcancel,
    (sphericalMinkowskiSub U).apply_comm x (openCoordField U j x) (openCoordField U i x)]
  simp only [h0, h1, h2, h3, zero_smul, smul_zero, sub_zero, neg_div, neg_smul, sub_neg_eq_add]
  congr 2
  exact add_comm _ _

private lemma radialTime_christoffel_prep (A : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0) (x : U) (i j : Fin 4) :
    (radialTimeMetric U A hA hAne).leviCivitaConnection
        (openCoordField U j) x (openCoordField U i x) =
      (sphericalMinkowskiSub U).leviCivitaConnection (openCoordField U j) x
          (openCoordField U i x) +
        (logDerivForm (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (invAbsRadialTime U A) x
            (openCoordField U j x) • openCoordField U i x +
          logDerivForm (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (invAbsRadialTime U A) x
            (openCoordField U i x) • openCoordField U j x -
          sphericalMinkowskiSub U x (openCoordField U i x) (openCoordField U j x) •
            ((-deriv (fun t ↦ A t (openPt x 1)) (openPt x 0) / A (openPt x 0) (openPt x 1)) •
                openCoordField U 0 x +
              (deriv (fun r ↦ A (openPt x 0) r) (openPt x 1) / A (openPt x 0) (openPt x 1)) •
                openCoordField U 1 x)) := by
  have hcov : ∀ g', g' = (sphericalMinkowskiSub U).conformalScale (invAbsRadialTime U A)
      (contMDiff_invAbsRadialTime U A hA hAne) (invAbsRadialTime_pos U A hAne) →
      g'.leviCivitaConnection (openCoordField U j) x (openCoordField U i x) =
        (sphericalMinkowskiSub U).leviCivitaConnection (openCoordField U j) x
            (openCoordField U i x) +
          (logDerivForm (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (invAbsRadialTime U A) x
              (openCoordField U j x) • openCoordField U i x +
            logDerivForm (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (invAbsRadialTime U A) x
              (openCoordField U i x) • openCoordField U j x -
            sphericalMinkowskiSub U x (openCoordField U i x) (openCoordField U j x) •
              ((-deriv (fun t ↦ A t (openPt x 1)) (openPt x 0) / A (openPt x 0) (openPt x 1)) •
                  openCoordField U 0 x +
                (deriv (fun r ↦ A (openPt x 0) r) (openPt x 1) / A (openPt x 0) (openPt x 1)) •
                  openCoordField U 1 x)) := by
    rintro g' rfl
    exact conformalScale_christoffel_prep U A hA hAne x i j
  exact hcov (radialTimeMetric U A hA hAne) (radialTimeMetric_eq_conformalScale U A hA hAne)

private lemma radialTime_christoffel_01 (A : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0) (x : U) (b : Bool) (j : Fin 4) :
    let a := A (openPt x 0) (openPt x 1)
    let ad := deriv (fun t ↦ A t (openPt x 1)) (openPt x 0)
    let ap := deriv (fun r ↦ A (openPt x 0) r) (openPt x 1)
    let r := openPt x 1
    (radialTimeMetric U A hA hAne).leviCivitaConnection
        (openCoordField U j) x (openCoordField U (cond b 1 0) x) =
      match b, j with
      | false, 0 => (-ad / a) • openCoordField U 0 x - (ap / a) • openCoordField U 1 x
      | false, 1 => (-ap / a) • openCoordField U 0 x - (ad / a) • openCoordField U 1 x
      | false, 2 => (-ad / a) • openCoordField U 2 x
      | false, 3 => (-ad / a) • openCoordField U 3 x
      | true, 0 => (-ap / a) • openCoordField U 0 x - (ad / a) • openCoordField U 1 x
      | true, 1 => (-ad / a) • openCoordField U 0 x - (ap / a) • openCoordField U 1 x
      | true, 2 => (r⁻¹ - ap / a) • openCoordField U 2 x
      | true, 3 => (r⁻¹ - ap / a) • openCoordField U 3 x := by
  have hΥ (k : Fin 4) := logDerivForm_invAbsRadialTime_openCoordField U A hA hAne x k
  rw [radialTime_christoffel_prep, leviCivitaConnection_sphericalMinkowskiSub_openCoordField]
  apply (toOpenVec x).injective
  cases b <;> induction j using fin4_elim <;>
    simp only [Bool.cond_false, Bool.cond_true, hΥ 0, hΥ 1, hΥ 2, hΥ 3,
      sphericalMinkowskiSub_openCoordField, map_add, map_sub, map_smul, zero_smul, zero_add,
      sub_zero, toOpenVec_openCoordField] <;>
    refine eq_coordVec_ext ?_ ?_ ?_ ?_ <;>
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, coordVec_apply] <;>
    ring

private lemma radialTime_christoffel_23 (A : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0) (x : U) (b : Bool) (j : Fin 4) :
    let a := A (openPt x 0) (openPt x 1)
    let ad := deriv (fun t ↦ A t (openPt x 1)) (openPt x 0)
    let ap := deriv (fun r ↦ A (openPt x 0) r) (openPt x 1)
    let r := openPt x 1
    let θ := openPt x 2
    (radialTimeMetric U A hA hAne).leviCivitaConnection
        (openCoordField U j) x (openCoordField U (cond b 3 2) x) =
      match b, j with
      | false, 0 => (-ad / a) • openCoordField U 2 x
      | false, 1 => (r⁻¹ - ap / a) • openCoordField U 2 x
      | false, 2 => -(r ^ 2 * ad / a) • openCoordField U 0 x +
          (-r + r ^ 2 * ap / a) • openCoordField U 1 x
      | false, 3 => (Real.cos θ / Real.sin θ) • openCoordField U 3 x
      | true, 0 => (-ad / a) • openCoordField U 3 x
      | true, 1 => (r⁻¹ - ap / a) • openCoordField U 3 x
      | true, 2 => (Real.cos θ / Real.sin θ) • openCoordField U 3 x
      | true, 3 => -(r ^ 2 * Real.sin θ ^ 2 * ad / a) • openCoordField U 0 x +
          (-r * Real.sin θ ^ 2 + r ^ 2 * Real.sin θ ^ 2 * ap / a) • openCoordField U 1 x -
          (Real.sin θ * Real.cos θ) • openCoordField U 2 x := by
  have hΥ (k : Fin 4) := logDerivForm_invAbsRadialTime_openCoordField U A hA hAne x k
  rw [radialTime_christoffel_prep, leviCivitaConnection_sphericalMinkowskiSub_openCoordField]
  apply (toOpenVec x).injective
  cases b <;> induction j using fin4_elim <;>
    simp only [Bool.cond_false, Bool.cond_true, hΥ 0, hΥ 1, hΥ 2, hΥ 3,
      sphericalMinkowskiSub_openCoordField, map_add, map_sub, map_smul, map_zero, zero_smul,
      zero_add, sub_zero, toOpenVec_openCoordField] <;>
    refine eq_coordVec_ext ?_ ?_ ?_ ?_ <;>
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
      coordVec_apply] <;>
    ring

/-- Explicit Levi-Civita connection of `radialTimeMetric U A hA hAne` on `openCoordField`. -/
theorem leviCivitaConnection_radialTimeMetric_openCoordField (A : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0) (x : U) (i j : Fin 4) :
    let a := A (openPt x 0) (openPt x 1)
    let ad := deriv (fun t ↦ A t (openPt x 1)) (openPt x 0)
    let ap := deriv (fun r ↦ A (openPt x 0) r) (openPt x 1)
    let r := openPt x 1
    let θ := openPt x 2
    (radialTimeMetric U A hA hAne).leviCivitaConnection
        (openCoordField U j) x (openCoordField U i x) =
      match i, j with
      | 0, 0 => (-ad / a) • openCoordField U 0 x - (ap / a) • openCoordField U 1 x
      | 0, 1 => (-ap / a) • openCoordField U 0 x - (ad / a) • openCoordField U 1 x
      | 1, 0 => (-ap / a) • openCoordField U 0 x - (ad / a) • openCoordField U 1 x
      | 1, 1 => (-ad / a) • openCoordField U 0 x - (ap / a) • openCoordField U 1 x
      | 0, 2 => (-ad / a) • openCoordField U 2 x
      | 2, 0 => (-ad / a) • openCoordField U 2 x
      | 0, 3 => (-ad / a) • openCoordField U 3 x
      | 3, 0 => (-ad / a) • openCoordField U 3 x
      | 1, 2 => (r⁻¹ - ap / a) • openCoordField U 2 x
      | 2, 1 => (r⁻¹ - ap / a) • openCoordField U 2 x
      | 1, 3 => (r⁻¹ - ap / a) • openCoordField U 3 x
      | 3, 1 => (r⁻¹ - ap / a) • openCoordField U 3 x
      | 2, 2 => -(r ^ 2 * ad / a) • openCoordField U 0 x +
          (-r + r ^ 2 * ap / a) • openCoordField U 1 x
      | 2, 3 => (Real.cos θ / Real.sin θ) • openCoordField U 3 x
      | 3, 2 => (Real.cos θ / Real.sin θ) • openCoordField U 3 x
      | 3, 3 => -(r ^ 2 * Real.sin θ ^ 2 * ad / a) • openCoordField U 0 x +
          (-r * Real.sin θ ^ 2 + r ^ 2 * Real.sin θ ^ 2 * ap / a) • openCoordField U 1 x -
          (Real.sin θ * Real.cos θ) • openCoordField U 2 x := by
  induction i using fin4_elim
  · induction j using fin4_elim <;> exact radialTime_christoffel_01 U A hA hAne x false _
  · induction j using fin4_elim <;> exact radialTime_christoffel_01 U A hA hAne x true _
  · induction j using fin4_elim <;> exact radialTime_christoffel_23 U A hA hAne x false _
  · induction j using fin4_elim <;> exact radialTime_christoffel_23 U A hA hAne x true _

end ConformalGeometry

end Papers.arxiv_2605_28246

end
