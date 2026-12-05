module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Esteban-Casadevall, Jorge
   Carrasco-Pollo, Max Welling, Jan-Willem van de Meent, Erik J. Bekkers, Floor Eijkelboom,
   "Kernel-Gradient Drifting Models", arXiv:2605.10727 (v1), https://arxiv.org/abs/2605.10727.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Fisher–Rao Simplex Geometry and Geodesic Radial Drift Decomposition

This module formalizes two components of *Kernel-Gradient Drifting Models*
(`arXiv:2605.10727v1`) under standard Lean axioms:

1. **Discrete data via Fisher–Rao simplex geometry (Section 4.4 and Appendix B)**:
   - The relative interior `simplexInterior d` of the `d`-dimensional probability simplex
     `Convexity.StdSimplex ℝ (Fin (d + 1))` and the positive orthant `positiveSphereOrthant d r`
     of the Euclidean sphere of radius `r` in `EuclideanSpace ℝ (Fin (d + 1))`.
   - The Fisher–Rao Riemannian metric `fisherRaoInner` (and rescaled `rescaledFisherRaoInner`)
     together with the square-root diffeomorphisms `fisherRaoSqrtEquiv` (to radius `2`) and
     `unitFisherRaoSqrtEquiv` (to radius `1`).
   - Exact Fréchet differentiability (`hasFDerivAt_fisherRaoSqrt`), tangency to the sphere
     (`inner_fisherRaoSqrt_differential_eq_zero`), Riemannian isometry
     (`fisherRaoSqrtMap_isometry`, `unitFisherRaoSqrtMap_isometry`), product sequence space
     equivalence `(S_+^{K-1})^L` (`seqOrthantEquiv`), and invariance of `argmax` category
     decoding (`argmax_preserved_by_fisherRaoSqrt`).

2. **Original geodesic radial drift decomposition and erratum repair (Appendix C)**:
   - The covariance decomposition of the radial score `∇_x log \hat{p}(x)` into the original
     attraction/repulsion drift `originalAttractionDrift`, the radial derivative mean factor
     `radialMeanFactor`, and the covariance remainder `radialCovRemainder`.
   - Proof of the repaired score-ratio identity (`appendix_c_score_decomposition_repaired`) with
     prefactor `-2 / τ ^ 2` across both the drift and covariance terms, together with its
     Gaussian specialization (`appendix_c_gaussian_specialization`).
   - An explicit counterexample (`appendix_c_printed_formula_counterexample`) on `ℝ` with unit
     Dirac measures `δ₀` and `δ₁` showing that the printed Appendix C equation evaluates to
     `1 / 2` whereas the true smoothed score-ratio gradient equals `-1`.
-/

@[expose] public section

namespace Papers.arxiv_2605_10727

open MeasureTheory
open scoped RealInnerProductSpace

/-! ### Part 1: Fisher–Rao Simplex Geometry (Section 4.4 & Appendix B) -/

/-- The relative interior `\mathring{\Delta}^d` of the `d`-dimensional probability simplex
`Convexity.StdSimplex ℝ (Fin (d + 1))`, consisting of strictly positive probability vectors in
`Fin (d + 1) → ℝ`. -/
def simplexInterior (d : ℕ) : Set (Fin (d + 1) → ℝ) :=
  {x | x ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin (d + 1)) ↦
    (t.weights : Fin (d + 1) → ℝ)) ∧ ∀ i, 0 < x i}

/-- The positive orthant `S_+^d(r)` of the Euclidean sphere of radius `r` in
`EuclideanSpace ℝ (Fin (d + 1))`. -/
def positiveSphereOrthant (d : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  {z | z ∈ Metric.sphere 0 r ∧ ∀ i, 0 < z i}

/-- Characterization of membership in `simplexInterior d`. -/
theorem mem_simplexInterior_iff {d : ℕ} {x : Fin (d + 1) → ℝ} :
    x ∈ simplexInterior d ↔ (∀ i, 0 < x i) ∧ ∑ i, x i = 1 := by
  simp only [simplexInterior, Set.mem_ofPred_eq, Convexity.StdSimplex.range_toFun_comp_weights,
    Set.mem_inter_iff, Set.mem_iInter]
  exact ⟨fun ⟨⟨_, hsum⟩, hpos⟩ ↦ ⟨hpos, hsum⟩,
    fun ⟨hpos, hsum⟩ ↦ ⟨⟨fun i ↦ (hpos i).le, hsum⟩, hpos⟩⟩

/-- Canonical embedding of an interior point `x : simplexInterior d` into the Mathlib standard
simplex `Convexity.StdSimplex ℝ (Fin (d + 1))`. -/
noncomputable def simplexInteriorToStdSimplex (d : ℕ) (x : simplexInterior d) :
    Convexity.StdSimplex ℝ (Fin (d + 1)) where
  weights := Finsupp.equivFunOnFinite.symm x.1
  nonneg i := (x.2.2 i).le
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    exact (mem_simplexInterior_iff.mp x.2).2

/-- Every coordinate of a point in `simplexInterior d` is strictly positive. -/
theorem simplexInterior_pos {d : ℕ} (x : simplexInterior d) (i : Fin (d + 1)) : 0 < x.1 i :=
  x.2.2 i

/-- The coordinates of a point in `simplexInterior d` sum to `1`. -/
theorem simplexInterior_sum_eq_one {d : ℕ} (x : simplexInterior d) : ∑ i, x.1 i = 1 :=
  (mem_simplexInterior_iff.mp x.2).2

/-- Characterization of membership in `positiveSphereOrthant d r` for `0 ≤ r`. -/
theorem mem_positiveSphereOrthant_iff {d : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {z : EuclideanSpace ℝ (Fin (d + 1))} :
    z ∈ positiveSphereOrthant d r ↔ (∑ i, (z i) ^ 2 = r ^ 2) ∧ ∀ i, 0 < z i := by
  simp only [positiveSphereOrthant, Set.mem_ofPred_eq, mem_sphere_zero_iff_norm]
  rw [← sq_eq_sq₀ (norm_nonneg z) hr, EuclideanSpace.norm_sq_eq]
  simp_rw [Real.norm_eq_abs, sq_abs]

/-- Every coordinate of a point in `positiveSphereOrthant d r` is strictly positive. -/
theorem positiveSphereOrthant_pos {d : ℕ} {r : ℝ} (z : positiveSphereOrthant d r)
    (i : Fin (d + 1)) : 0 < z.1 i :=
  z.2.2 i

/-- The sum of squared coordinates of a point in `positiveSphereOrthant d r` equals `r ^ 2`. -/
theorem positiveSphereOrthant_sum_sq {d : ℕ} {r : ℝ} (z : positiveSphereOrthant d r) :
    ∑ i, (z.1 i) ^ 2 = r ^ 2 := by
  have hnorm : ‖z.1‖ = r := mem_sphere_zero_iff_norm.mp z.2.1
  calc ∑ i, (z.1 i) ^ 2
      = ∑ i, ‖z.1 i‖ ^ 2 := by simp [Real.norm_eq_abs]
    _ = ‖z.1‖ ^ 2 := (EuclideanSpace.norm_sq_eq z.1).symm
    _ = r ^ 2 := by rw [hnorm]

/-- The Fisher–Rao Riemannian inner product `g_x(u, v) = ∑_i u_i v_i / x_i` on
`\mathring{\Delta}^d`. -/
noncomputable def fisherRaoInner {d : ℕ} (x u v : Fin (d + 1) → ℝ) : ℝ :=
  ∑ i, u i * v i / x i

/-- The rescaled Fisher–Rao Riemannian inner product `(1 / 4) ∑_i u_i v_i / x_i`, under which
`x ↦ √x` maps `\mathring{\Delta}^d` isometrically onto the unit positive sphere orthant. -/
noncomputable def rescaledFisherRaoInner {d : ℕ} (x u v : Fin (d + 1) → ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ i, u i * v i / x i

theorem fisherRaoInner_symm {d : ℕ} (x u v : Fin (d + 1) → ℝ) :
    fisherRaoInner x u v = fisherRaoInner x v u := by
  simp only [fisherRaoInner, mul_comm]

theorem fisherRaoInner_self_nonneg {d : ℕ} {x : Fin (d + 1) → ℝ} (hx : ∀ i, 0 < x i)
    (u : Fin (d + 1) → ℝ) : 0 ≤ fisherRaoInner x u u :=
  Finset.sum_nonneg fun i _ ↦ div_nonneg (mul_self_nonneg (u i)) (hx i).le

theorem fisherRaoInner_self_eq_zero_iff {d : ℕ} {x : Fin (d + 1) → ℝ} (hx : ∀ i, 0 < x i)
    {u : Fin (d + 1) → ℝ} : fisherRaoInner x u u = 0 ↔ u = 0 := by
  rw [fisherRaoInner, Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ div_nonneg (mul_self_nonneg (u i)) (hx i).le)]
  simp only [Finset.mem_univ, forall_true_left, div_eq_zero_iff, mul_self_eq_zero]
  refine ⟨fun h ↦ funext fun i ↦ (h i).resolve_right (hx i).ne', fun h i ↦ Or.inl ?_⟩
  simp [h]

/-- The ambient square-root embedding `x ↦ 2 √x` into `EuclideanSpace ℝ (Fin (d + 1))`. -/
noncomputable def fisherRaoSqrtRaw (d : ℕ) (x : Fin (d + 1) → ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (fun i ↦ 2 * Real.sqrt (x i))

@[simp]
theorem fisherRaoSqrtRaw_apply (d : ℕ) (x : Fin (d + 1) → ℝ) (i : Fin (d + 1)) :
    fisherRaoSqrtRaw d x i = 2 * Real.sqrt (x i) :=
  rfl

/-- The square-root map `\phi : \mathring{\Delta}^d → S_+^d(2)` defined by `\phi(x)_i = 2 √{x_i}`.
-/
noncomputable def fisherRaoSqrtMap (d : ℕ) (x : simplexInterior d) : positiveSphereOrthant d 2 :=
  ⟨fisherRaoSqrtRaw d x.1, by
    rw [mem_positiveSphereOrthant_iff (by norm_num)]
    refine ⟨?_, fun i ↦ mul_pos (by norm_num) (Real.sqrt_pos.mpr (simplexInterior_pos x i))⟩
    calc ∑ i, (2 * Real.sqrt (x.1 i)) ^ 2
        = ∑ i, 4 * x.1 i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_pow, Real.sq_sqrt (simplexInterior_pos x i).le]
          norm_num
      _ = 4 * ∑ i, x.1 i := by rw [← Finset.mul_sum]
      _ = 2 ^ 2 := by rw [simplexInterior_sum_eq_one x]; norm_num⟩

/-- The unit square-root map `x ↦ (√{x_0}, ..., √{x_d})` from `\mathring{\Delta}^d` to
`S_+^d(1)`. -/
noncomputable def unitFisherRaoSqrtMap (d : ℕ) (x : simplexInterior d) :
    positiveSphereOrthant d 1 :=
  ⟨WithLp.toLp 2 (fun i ↦ Real.sqrt (x.1 i)), by
    rw [mem_positiveSphereOrthant_iff zero_le_one]
    refine ⟨?_, fun i ↦ Real.sqrt_pos.mpr (simplexInterior_pos x i)⟩
    calc ∑ i, (Real.sqrt (x.1 i)) ^ 2
        = ∑ i, x.1 i := Finset.sum_congr rfl fun i _ ↦
          Real.sq_sqrt (simplexInterior_pos x i).le
      _ = 1 ^ 2 := by rw [simplexInterior_sum_eq_one x]; norm_num⟩

/-- Inverse of `fisherRaoSqrtMap d`, sending `z ∈ S_+^d(2)` to `i ↦ z_i ^ 2 / 4`. -/
noncomputable def fisherRaoSqrtInv (d : ℕ) (z : positiveSphereOrthant d 2) : simplexInterior d :=
  ⟨fun i ↦ (z.1 i) ^ 2 / 4, by
    rw [mem_simplexInterior_iff]
    refine ⟨fun i ↦ div_pos (sq_pos_of_pos (positiveSphereOrthant_pos z i)) (by norm_num), ?_⟩
    calc ∑ i, (z.1 i) ^ 2 / 4
        = (∑ i, (z.1 i) ^ 2) / 4 := (Finset.sum_div ..).symm
      _ = 1 := by rw [positiveSphereOrthant_sum_sq z]; norm_num⟩

/-- Inverse of `unitFisherRaoSqrtMap d`, sending `z ∈ S_+^d(1)` to `i ↦ z_i ^ 2`. -/
noncomputable def unitFisherRaoSqrtInv (d : ℕ) (z : positiveSphereOrthant d 1) :
    simplexInterior d :=
  ⟨fun i ↦ (z.1 i) ^ 2, by
    rw [mem_simplexInterior_iff]
    refine ⟨fun i ↦ sq_pos_of_pos (positiveSphereOrthant_pos z i), ?_⟩
    rw [positiveSphereOrthant_sum_sq z]
    norm_num⟩

/-- The bijection `\phi : \mathring{\Delta}^d ≃ S_+^d(2)` given by `\phi(x)_i = 2 √{x_i}`. -/
noncomputable def fisherRaoSqrtEquiv (d : ℕ) : simplexInterior d ≃ positiveSphereOrthant d 2 where
  toFun := fisherRaoSqrtMap d
  invFun := fisherRaoSqrtInv d
  left_inv x := by
    ext i
    dsimp [fisherRaoSqrtInv, fisherRaoSqrtMap, fisherRaoSqrtRaw]
    rw [mul_pow, Real.sq_sqrt (simplexInterior_pos x i).le]
    ring
  right_inv z := by
    ext i
    dsimp [fisherRaoSqrtMap, fisherRaoSqrtInv, fisherRaoSqrtRaw]
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [Real.sqrt_div (sq_nonneg (z.1 i)), Real.sqrt_sq (positiveSphereOrthant_pos z i).le, h4]
    ring

@[simp]
theorem fisherRaoSqrtEquiv_apply (d : ℕ) (x : simplexInterior d) (i : Fin (d + 1)) :
    (fisherRaoSqrtEquiv d x).1 i = 2 * Real.sqrt (x.1 i) :=
  rfl

@[simp]
theorem fisherRaoSqrtEquiv_symm_apply (d : ℕ) (z : positiveSphereOrthant d 2) (i : Fin (d + 1)) :
    ((fisherRaoSqrtEquiv d).symm z).1 i = (z.1 i) ^ 2 / 4 :=
  rfl

/-- The bijection `\mathring{\Delta}^d ≃ S_+^d(1)` given by `x ↦ (√{x_0}, ..., √{x_d})`. -/
noncomputable def unitFisherRaoSqrtEquiv (d : ℕ) :
    simplexInterior d ≃ positiveSphereOrthant d 1 where
  toFun := unitFisherRaoSqrtMap d
  invFun := unitFisherRaoSqrtInv d
  left_inv x := by
    ext i
    dsimp [unitFisherRaoSqrtInv, unitFisherRaoSqrtMap]
    exact Real.sq_sqrt (simplexInterior_pos x i).le
  right_inv z := by
    ext i
    dsimp [unitFisherRaoSqrtMap, unitFisherRaoSqrtInv]
    exact Real.sqrt_sq (positiveSphereOrthant_pos z i).le

@[simp]
theorem unitFisherRaoSqrtEquiv_apply (d : ℕ) (x : simplexInterior d) (i : Fin (d + 1)) :
    (unitFisherRaoSqrtEquiv d x).1 i = Real.sqrt (x.1 i) :=
  rfl

@[simp]
theorem unitFisherRaoSqrtEquiv_symm_apply (d : ℕ) (z : positiveSphereOrthant d 1)
    (i : Fin (d + 1)) : ((unitFisherRaoSqrtEquiv d).symm z).1 i = (z.1 i) ^ 2 :=
  rfl

/-- The differential `d\phi_x(u)_i = u_i / √{x_i}` of the square-root map `\phi(x)_i = 2 √{x_i}`.
-/
noncomputable def fisherRaoSqrtDifferential {d : ℕ} (x u : Fin (d + 1) → ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (fun i ↦ u i / Real.sqrt (x i))

/-- The differential `u_i / (2 √{x_i})` of the unit square-root map `x ↦ √x`. -/
noncomputable def unitFisherRaoSqrtDifferential {d : ℕ} (x u : Fin (d + 1) → ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (fun i ↦ u i / (2 * Real.sqrt (x i)))

/-- The continuous linear map representing the Fréchet derivative of `fisherRaoSqrtRaw d` at `x`.
-/
noncomputable def fisherRaoSqrtFDeriv {d : ℕ} (x : Fin (d + 1) → ℝ) :
    (Fin (d + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦
      (Real.sqrt (x i))⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ) i)

theorem fisherRaoSqrtFDeriv_apply {d : ℕ} (x u : Fin (d + 1) → ℝ) :
    fisherRaoSqrtFDeriv x u = fisherRaoSqrtDifferential x u := by
  ext i
  simp [fisherRaoSqrtFDeriv, fisherRaoSqrtDifferential, div_eq_inv_mul]

/-- Fréchet differentiability of `x ↦ (2 √{x_0}, ..., 2 √{x_d})` at any strictly positive point
(in particular on `simplexInterior d`). -/
theorem hasFDerivAt_fisherRaoSqrt {d : ℕ} {x : Fin (d + 1) → ℝ} (hx : ∀ i, 0 < x i) :
    HasFDerivAt (fisherRaoSqrtRaw d) (fisherRaoSqrtFDeriv x) x := by
  have hcoord : HasFDerivAt (fun y : Fin (d + 1) → ℝ ↦ fun i ↦ 2 * Real.sqrt (y i))
      (ContinuousLinearMap.pi fun i ↦
        (Real.sqrt (x i))⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ) i)
      x := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    have hsqrt : HasDerivAt (fun t ↦ Real.sqrt t) (1 / (2 * Real.sqrt (x i))) (x i) :=
      Real.hasDerivAt_sqrt (hx i).ne'
    have hmul : HasDerivAt (fun t ↦ 2 * Real.sqrt t) (2 * (1 / (2 * Real.sqrt (x i)))) (x i) :=
      hsqrt.const_mul 2
    have hcoeff : 2 * (1 / (2 * Real.sqrt (x i))) = (Real.sqrt (x i))⁻¹ := by
      have hpos : Real.sqrt (x i) ≠ 0 := (Real.sqrt_pos.mpr (hx i)).ne'
      field_simp [hpos]
    have hcomp := hmul.hasFDerivAt.comp (𝕜 := ℝ) x (hasFDerivAt_apply i x)
    rw [hcoeff] at hcomp
    have hsmul :
        (ContinuousLinearMap.toSpanSingleton ℝ (Real.sqrt (x i))⁻¹).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ) i) =
        (Real.sqrt (x i))⁻¹ •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ) i := by
      ext y
      simp [smul_eq_mul, mul_comm]
    rwa [hsmul] at hcomp
  exact (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp x hcoord

/-- Tangency to the sphere `S^d(2)`: for `u` tangent to the simplex (`∑ i, u i = 0`),
`d\phi_x(u)` is orthogonal to `\phi(x)`. -/
theorem inner_fisherRaoSqrt_differential_eq_zero {d : ℕ} (x : simplexInterior d)
    {u : Fin (d + 1) → ℝ} (hu : ∑ i, u i = 0) :
    ⟪(fisherRaoSqrtMap d x).1, fisherRaoSqrtDifferential x.1 u⟫ = 0 := by
  rw [PiLp.inner_apply]
  have hterm : ∀ i : Fin (d + 1),
      ⟪fisherRaoSqrtDifferential x.1 u i, (fisherRaoSqrtMap d x).1 i⟫ = 2 * u i := by
    intro i
    have hpos : Real.sqrt (x.1 i) ≠ 0 := (Real.sqrt_pos.mpr (simplexInterior_pos x i)).ne'
    simp only [fisherRaoSqrtDifferential, fisherRaoSqrtMap, fisherRaoSqrtRaw, RCLike.inner_apply,
      conj_trivial]
    field_simp [hpos]
  calc ∑ i, ⟪(fisherRaoSqrtMap d x).1 i, fisherRaoSqrtDifferential x.1 u i⟫
      = ∑ i, 2 * u i := Finset.sum_congr rfl fun i _ ↦ (real_inner_comm _ _).trans (hterm i)
    _ = 2 * ∑ i, u i := (Finset.mul_sum ..).symm
    _ = 0 := by rw [hu, mul_zero]

/-- Riemannian isometry of `\phi : \mathring{\Delta}^d → S_+^d(2)` (Appendix B):
`⟪d\phi_x(u), d\phi_x(v)⟫_{ℝ^{d+1}} = g_x(u, v)`. -/
theorem fisherRaoSqrtMap_isometry {d : ℕ} (x : simplexInterior d) (u v : Fin (d + 1) → ℝ) :
    ⟪fisherRaoSqrtDifferential x.1 u, fisherRaoSqrtDifferential x.1 v⟫ =
      fisherRaoInner x.1 u v := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsq : Real.sqrt (x.1 i) * Real.sqrt (x.1 i) = x.1 i :=
    Real.mul_self_sqrt (simplexInterior_pos x i).le
  simp only [fisherRaoSqrtDifferential, RCLike.inner_apply, conj_trivial]
  calc (v i / Real.sqrt (x.1 i)) * (u i / Real.sqrt (x.1 i))
      = (u i * v i) / (Real.sqrt (x.1 i) * Real.sqrt (x.1 i)) := by ring
    _ = u i * v i / x.1 i := by rw [hsq]

/-- Riemannian isometry of `x ↦ √x` from `\mathring{\Delta}^d` with the rescaled Fisher–Rao
metric `(1 / 4) g_x` onto `S_+^d(1)`. -/
theorem unitFisherRaoSqrtMap_isometry {d : ℕ} (x : simplexInterior d) (u v : Fin (d + 1) → ℝ) :
    ⟪unitFisherRaoSqrtDifferential x.1 u, unitFisherRaoSqrtDifferential x.1 v⟫ =
      rescaledFisherRaoInner x.1 u v := by
  rw [PiLp.inner_apply, rescaledFisherRaoInner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsq : Real.sqrt (x.1 i) * Real.sqrt (x.1 i) = x.1 i :=
    Real.mul_self_sqrt (simplexInterior_pos x i).le
  simp only [unitFisherRaoSqrtDifferential, RCLike.inner_apply, conj_trivial]
  calc (v i / (2 * Real.sqrt (x.1 i))) * (u i / (2 * Real.sqrt (x.1 i)))
      = (1 / 4 : ℝ) * ((u i * v i) / (Real.sqrt (x.1 i) * Real.sqrt (x.1 i))) := by ring
    _ = (1 / 4 : ℝ) * (u i * v i / x.1 i) := by rw [hsq]

/-- Product-manifold equivalence `( \mathring{\Delta}^K )^L ≃ ( S_+^K(1) )^L` for sequences of
length `L` over categorical distributions (Appendix B, Eq. (13)). -/
noncomputable def seqOrthantEquiv (K L : ℕ) :
    (Fin L → simplexInterior K) ≃ (Fin L → positiveSphereOrthant K 1) :=
  Equiv.piCongrRight fun _ ↦ unitFisherRaoSqrtEquiv K

/-- Monotonicity of `t ↦ 2 √t` preserves strict coordinate ordering, so `argmax` category
decoding is invariant under the Fisher–Rao square-root embedding `\phi`. -/
theorem argmax_preserved_by_fisherRaoSqrt {d : ℕ} (x : simplexInterior d) (i j : Fin (d + 1)) :
    x.1 i < x.1 j ↔ (fisherRaoSqrtMap d x).1 i < (fisherRaoSqrtMap d x).1 j := by
  simp only [fisherRaoSqrtMap, fisherRaoSqrtRaw, mul_lt_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)]
  exact (Real.sqrt_lt_sqrt_iff (simplexInterior_pos x i).le).symm

/-- Non-strict coordinate ordering (and hence maximizer sets) is preserved by `\phi`. -/
theorem maximizer_preserved_by_fisherRaoSqrt {d : ℕ} (x : simplexInterior d) (i : Fin (d + 1)) :
    (∀ j, x.1 j ≤ x.1 i) ↔ ∀ j, (fisherRaoSqrtMap d x).1 j ≤ (fisherRaoSqrtMap d x).1 i := by
  refine ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
  · by_cases hij : x.1 i < x.1 j
    · exact absurd (h j) (not_le_of_gt hij)
    · exact not_lt.mp fun hlt ↦ hij ((argmax_preserved_by_fisherRaoSqrt x i j).mpr hlt)
  · by_cases hij : x.1 i < x.1 j
    · exact absurd (h j) (not_le_of_gt ((argmax_preserved_by_fisherRaoSqrt x i j).mp hij))
    · exact le_of_not_gt hij

/-! ### Part 2: Appendix C — Radial Geodesic Drift Decomposition & Erratum Repair -/

section AppendixC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Exponential radial kernel `k(x, y) = exp(φ(‖x - y‖² / τ²))` of Appendix C. -/
noncomputable def radialKernel (φ : ℝ → ℝ) (τ : ℝ) (x y : E) : ℝ :=
  Real.exp (φ (‖x - y‖ ^ 2 / τ ^ 2))

/-- Original attraction/repulsion displacement drift `V_p^+(x) = ∫ k(x, y)(y - x) dμ / ∫ k(x, y) dμ`
(Eq. (4) and Appendix C). -/
noncomputable def originalAttractionDrift (k : E → E → ℝ) (μ : Measure E) (x : E) : E :=
  (∫ y, k x y ∂μ)⁻¹ • ∫ y, k x y • (y - x) ∂μ

/-- Original drifting field `V_{p,q}(x) = V_p^+(x) - V_q^-(x)`. -/
noncomputable def originalDrift (k : E → E → ℝ) (μ ν : Measure E) (x : E) : E :=
  originalAttractionDrift k μ x - originalAttractionDrift k ν x

/-- The kernel-weighted radial derivative mean factor
`A_p(x) = (∫ k(x, y) φ'(‖x - y‖² / τ²) dμ) / (∫ k(x, y) dμ)` of Appendix C. -/
noncomputable def radialMeanFactor (φ' : ℝ → ℝ) (τ : ℝ) (k : E → E → ℝ) (μ : Measure E)
    (x : E) : ℝ :=
  (∫ y, k x y * φ' (‖x - y‖ ^ 2 / τ ^ 2) ∂μ) / (∫ y, k x y ∂μ)

/-- The kernel-weighted covariance remainder
`δ_p(x) = Cov_{k·μ}(φ'(‖x - y‖² / τ²), y - x)` of Appendix C. -/
noncomputable def radialCovRemainder (φ' : ℝ → ℝ) (τ : ℝ) (k : E → E → ℝ) (μ : Measure E)
    (x : E) : E :=
  (∫ y, k x y ∂μ)⁻¹ •
    ((∫ y, (k x y * φ' (‖x - y‖ ^ 2 / τ ^ 2)) • (y - x) ∂μ) -
      radialMeanFactor φ' τ k μ x • (∫ y, k x y • (y - x) ∂μ))

/-- The unnormalized smoothed density `\hat{p}(x) = ∫ k(x, y) dμ(y)`. -/
noncomputable def radialSmoothedDensity (φ : ℝ → ℝ) (τ : ℝ) (μ : Measure E) (x : E) : ℝ :=
  ∫ y, radialKernel φ τ x y ∂μ

/-- Exact algebraic covariance decomposition of the radial-weighted displacement integral:
`A_p(x) • V_p^+(x) + δ_p(x) = (∫ k(x, y) dμ)⁻¹ • ∫ k(x, y) φ'(‖x - y‖² / τ²) • (y - x) dμ`. -/
theorem radial_covariance_identity (φ' : ℝ → ℝ) (τ : ℝ) (k : E → E → ℝ) (μ : Measure E)
    (x : E) :
    radialMeanFactor φ' τ k μ x • originalAttractionDrift k μ x +
        radialCovRemainder φ' τ k μ x =
      (∫ y, k x y ∂μ)⁻¹ • ∫ y, (k x y * φ' (‖x - y‖ ^ 2 / τ ^ 2)) • (y - x) ∂μ := by
  simp only [radialCovRemainder, originalAttractionDrift, smul_sub, smul_smul,
    mul_comm (radialMeanFactor φ' τ k μ x)]
  exact add_sub_cancel _ _

omit [MeasurableSpace E] in
/-- Pointwise gradient of `z ↦ radialKernel φ τ z y` at `z`. -/
private theorem hasGradientAt_radialKernel [CompleteSpace E] {φ φ' : ℝ → ℝ} (τ : ℝ) (hτ : τ ≠ 0)
    (hφ : ∀ s, HasDerivAt φ (φ' s) s) (z y : E) :
    HasGradientAt (fun w ↦ radialKernel φ τ w y)
      ((-2 / τ ^ 2) •
        ((radialKernel φ τ z y * φ' (‖z - y‖ ^ 2 / τ ^ 2)) • (y - z))) z := by
  have hsub : HasFDerivAt (fun w : E ↦ w - y) (ContinuousLinearMap.id ℝ E) z :=
    (hasFDerivAt_id z).sub_const y
  have hnorm := (hasStrictFDerivAt_norm_sq (z - y)).hasFDerivAt
  have hsq : HasFDerivAt (fun w : E ↦ ‖w - y‖ ^ 2 / τ ^ 2)
      ((τ ^ 2)⁻¹ • ((2 : ℕ) • innerSL ℝ (z - y))) z := by
    simpa [div_eq_inv_mul] using ((hnorm.comp z hsub).const_mul (τ ^ 2)⁻¹)
  have hcomp : HasFDerivAt (fun w : E ↦ φ (‖w - y‖ ^ 2 / τ ^ 2))
      (φ' (‖z - y‖ ^ 2 / τ ^ 2) • ((τ ^ 2)⁻¹ • ((2 : ℕ) • innerSL ℝ (z - y)))) z :=
    (hφ (‖z - y‖ ^ 2 / τ ^ 2)).comp_hasFDerivAt z hsq
  have hexp : HasFDerivAt (fun w : E ↦ radialKernel φ τ w y)
      (radialKernel φ τ z y •
        (φ' (‖z - y‖ ^ 2 / τ ^ 2) • ((τ ^ 2)⁻¹ • ((2 : ℕ) • innerSL ℝ (z - y))))) z := by
    simpa [radialKernel] using hcomp.exp
  rw [hasGradientAt_iff_hasFDerivAt]
  have heq :
      InnerProductSpace.toDual ℝ E
        ((-2 / τ ^ 2) • ((radialKernel φ τ z y * φ' (‖z - y‖ ^ 2 / τ ^ 2)) • (y - z))) =
      radialKernel φ τ z y •
        (φ' (‖z - y‖ ^ 2 / τ ^ 2) • ((τ ^ 2)⁻¹ • ((2 : ℕ) • innerSL ℝ (z - y)))) := by
    ext v
    have hinner : ⟪y - z, v⟫ = -⟪z - y, v⟫ := by
      rw [← neg_sub z y, inner_neg_left]
    simp only [InnerProductSpace.toDual_apply_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, inner_smul_left, RCLike.conj_to_real, hinner]
    change (-2 / τ ^ 2) * (radialKernel φ τ z y * φ' (‖z - y‖ ^ 2 / τ ^ 2) * -⟪z - y, v⟫) =
      radialKernel φ τ z y * (φ' (‖z - y‖ ^ 2 / τ ^ 2) * ((τ ^ 2)⁻¹ * (2 * ⟪z - y, v⟫)))
    have hτ2 : τ ^ 2 ≠ 0 := pow_ne_zero 2 hτ
    field_simp [hτ2]
  rwa [heq]

/-- Differentiating the smoothed density `\hat{p}(z) = ∫ radialKernel φ τ z y dμ(y)` under the
integral sign yields the exact radial score vector. -/
private theorem hasGradientAt_radialSmoothedDensity [CompleteSpace E] [BorelSpace E]
    [SecondCountableTopology E] {φ φ' : ℝ → ℝ} (τ : ℝ) (hτ : τ ≠ 0)
    (hφ : ∀ s, HasDerivAt φ (φ' s) s) (hφ'_cont : Continuous φ') {μ : Measure E} {x : E}
    {s : Set E} (hs : s ∈ nhds x) (hint : Integrable (fun y ↦ radialKernel φ τ x y) μ)
    {bound : E → ℝ} (hbound_int : Integrable bound μ)
    (hbound : ∀ᵐ y ∂μ, ∀ z ∈ s,
      ‖(-2 / τ ^ 2) •
        ((radialKernel φ τ z y * φ' (‖z - y‖ ^ 2 / τ ^ 2)) • (y - z))‖ ≤ bound y) :
    HasGradientAt (radialSmoothedDensity φ τ μ)
      ((-2 / τ ^ 2) •
        ∫ y, (radialKernel φ τ x y * φ' (‖x - y‖ ^ 2 / τ ^ 2)) • (y - x) ∂μ) x := by
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun s₀ ↦ (hφ s₀).continuousAt
  let G : E → E → E := fun z y ↦
    (-2 / τ ^ 2) • ((radialKernel φ τ z y * φ' (‖z - y‖ ^ 2 / τ ^ 2)) • (y - z))
  let toDualCLM : E →L[ℝ] (E →L[ℝ] ℝ) :=
    (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
  have hF_meas : ∀ᶠ z in nhds x, AEStronglyMeasurable (fun y ↦ radialKernel φ τ z y) μ := by
    refine Filter.Eventually.of_forall fun z ↦ Continuous.aestronglyMeasurable ?_
    unfold radialKernel
    fun_prop
  have hG_cont : ∀ z, Continuous (G z) := by
    intro z
    dsimp [G, radialKernel]
    fun_prop
  have hF'_meas : AEStronglyMeasurable (fun y ↦ toDualCLM (G x y)) μ :=
    (toDualCLM.continuous.comp (hG_cont x)).aestronglyMeasurable
  have hbound' : ∀ᵐ y ∂μ, ∀ z ∈ s, ‖toDualCLM (G z y)‖ ≤ bound y := by
    refine hbound.mono fun y hy z hz ↦ ?_
    have hnorm : ‖toDualCLM (G z y)‖ = ‖G z y‖ :=
      (InnerProductSpace.toDual ℝ E).norm_map (G z y)
    rw [hnorm]
    exact hy z hz
  have hdiff : ∀ᵐ y ∂μ, ∀ z ∈ s, HasFDerivAt (fun w ↦ radialKernel φ τ w y)
      (toDualCLM (G z y)) z :=
    Filter.Eventually.of_forall fun y z _ ↦
      (hasGradientAt_radialKernel τ hτ hφ z y).hasFDerivAt
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le hs hF_meas hint hF'_meas
    hbound' hbound_int hdiff
  have hG_int : Integrable (G x) μ := by
    refine ⟨(hG_cont x).aestronglyMeasurable, ?_⟩
    have hself : ∀ᵐ y ∂μ, ‖G x y‖ ≤ bound y :=
      hbound.mono fun y hy ↦ hy x (mem_of_mem_nhds hs)
    have hle : (∫⁻ y, ‖G x y‖ₑ ∂μ) ≤ ∫⁻ y, ENNReal.ofReal (bound y) ∂μ := by
      refine lintegral_mono_ae (hself.mono fun y hy ↦ ?_)
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hy
    have hfin : (∫⁻ y, ENNReal.ofReal (bound y) ∂μ) < ⊤ := by
      calc (∫⁻ y, ENNReal.ofReal (bound y) ∂μ)
          ≤ ∫⁻ y, ‖bound y‖ₑ ∂μ := lintegral_mono fun y ↦ by
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (le_abs_self _)
        _ < ⊤ := hbound_int.2
    exact hle.trans_lt hfin
  have hcomm : (∫ y, toDualCLM (G x y) ∂μ) = toDualCLM (∫ y, G x y ∂μ) :=
    toDualCLM.integral_comp_comm hG_int
  rw [hcomm] at hderiv
  have hderiv' : HasGradientAt (radialSmoothedDensity φ τ μ) (∫ y, G x y ∂μ) x :=
    hasGradientAt_iff_hasFDerivAt.mpr hderiv
  have hint_smul : (∫ y, G x y ∂μ) =
      (-2 / τ ^ 2) • ∫ y, (radialKernel φ τ x y * φ' (‖x - y‖ ^ 2 / τ ^ 2)) • (y - x) ∂μ := by
    simpa [G] using
      (integral_smul (-2 / τ ^ 2)
        (fun y ↦ (radialKernel φ τ x y * φ' (‖x - y‖ ^ 2 / τ ^ 2)) • (y - x)))
  rwa [hint_smul] at hderiv'

/-- **Repaired Appendix C score-ratio decomposition**: for any radial kernel
`k(x, y) = exp(φ(‖x - y‖² / τ²))`, the smoothed score-ratio gradient is
`∇_x log (\hat{p}(x) / \hat{q}(x)) = (-2 / τ²) • (A_p(x) • V_p^+(x) - A_q(x) • V_q^-(x) +
δ_p(x) - δ_q(x))`.

This corrects the printed equation in Appendix C of `arXiv:2605.10727v1`, which dropped the
factor `-2` and inverted `1 / τ²` to `τ²` (while omitting it on `δ_p - δ_q`). -/
theorem appendix_c_score_decomposition_repaired [CompleteSpace E] [BorelSpace E]
    [SecondCountableTopology E] {φ φ' : ℝ → ℝ} (τ : ℝ) (hτ : τ ≠ 0)
    (hφ : ∀ s, HasDerivAt φ (φ' s) s) (hφ'_cont : Continuous φ') {μ ν : Measure E} {x : E}
    {s : Set E} (hs : s ∈ nhds x)
    (hμ_int : Integrable (fun y ↦ radialKernel φ τ x y) μ)
    (hν_int : Integrable (fun y ↦ radialKernel φ τ x y) ν)
    (hμ_ne : ∫ y, radialKernel φ τ x y ∂μ ≠ 0)
    (hν_ne : ∫ y, radialKernel φ τ x y ∂ν ≠ 0)
    {bound : E → ℝ} (hbound_μ_int : Integrable bound μ) (hbound_ν_int : Integrable bound ν)
    (hbound_μ : ∀ᵐ y ∂μ, ∀ z ∈ s,
      ‖(-2 / τ ^ 2) •
        ((radialKernel φ τ z y * φ' (‖z - y‖ ^ 2 / τ ^ 2)) • (y - z))‖ ≤ bound y)
    (hbound_ν : ∀ᵐ y ∂ν, ∀ z ∈ s,
      ‖(-2 / τ ^ 2) •
        ((radialKernel φ τ z y * φ' (‖z - y‖ ^ 2 / τ ^ 2)) • (y - z))‖ ≤ bound y) :
    gradient (fun z ↦
      Real.log ((∫ y, radialKernel φ τ z y ∂μ) / (∫ y, radialKernel φ τ z y ∂ν))) x =
        (-2 / τ ^ 2) •
          (radialMeanFactor φ' τ (radialKernel φ τ) μ x •
              originalAttractionDrift (radialKernel φ τ) μ x -
            radialMeanFactor φ' τ (radialKernel φ τ) ν x •
              originalAttractionDrift (radialKernel φ τ) ν x +
            radialCovRemainder φ' τ (radialKernel φ τ) μ x -
            radialCovRemainder φ' τ (radialKernel φ τ) ν x) := by
  have hp := hasGradientAt_radialSmoothedDensity τ hτ hφ hφ'_cont hs hμ_int hbound_μ_int hbound_μ
  have hq := hasGradientAt_radialSmoothedDensity τ hτ hφ hφ'_cont hs hν_int hbound_ν_int hbound_ν
  have hp_fderiv := hasGradientAt_iff_hasFDerivAt.mp hp
  have hq_fderiv := hasGradientAt_iff_hasFDerivAt.mp hq
  have hlog_p := hp_fderiv.log hμ_ne
  have hlog_q := hq_fderiv.log hν_ne
  have hdiv_fderiv : HasFDerivAt
      (fun z ↦ Real.log (radialSmoothedDensity φ τ μ z / radialSmoothedDensity φ τ ν z))
      (InnerProductSpace.toDual ℝ E
        (((radialSmoothedDensity φ τ μ x)⁻¹ •
            ((-2 / τ ^ 2) •
              ∫ y, (radialKernel φ τ x y * φ' (‖x - y‖ ^ 2 / τ ^ 2)) • (y - x) ∂μ)) -
          ((radialSmoothedDensity φ τ ν x)⁻¹ •
            ((-2 / τ ^ 2) •
              ∫ y, (radialKernel φ τ x y * φ' (‖x - y‖ ^ 2 / τ ^ 2)) • (y - x) ∂ν)))) x := by
    have hcont_p : ContinuousAt (radialSmoothedDensity φ τ μ) x := hp.continuousAt
    have hcont_q : ContinuousAt (radialSmoothedDensity φ τ ν) x := hq.continuousAt
    have hev : (fun z ↦ Real.log (radialSmoothedDensity φ τ μ z / radialSmoothedDensity φ τ ν z))
        =ᶠ[nhds x]
        fun z ↦ Real.log (radialSmoothedDensity φ τ μ z) -
          Real.log (radialSmoothedDensity φ τ ν z) := by
      filter_upwards [hcont_p.eventually_ne hμ_ne, hcont_q.eventually_ne hν_ne] with z hzp hzq
      exact Real.log_div hzp hzq
    have hsub := (hlog_p.sub hlog_q).congr_of_eventuallyEq hev
    convert hsub using 1
    simp only [map_sub, map_smul]
  have hdiv : HasGradientAt
      (fun z ↦ Real.log (radialSmoothedDensity φ τ μ z / radialSmoothedDensity φ τ ν z))
      (((radialSmoothedDensity φ τ μ x)⁻¹ •
          ((-2 / τ ^ 2) •
            ∫ y, (radialKernel φ τ x y * φ' (‖x - y‖ ^ 2 / τ ^ 2)) • (y - x) ∂μ)) -
        ((radialSmoothedDensity φ τ ν x)⁻¹ •
          ((-2 / τ ^ 2) •
            ∫ y, (radialKernel φ τ x y * φ' (‖x - y‖ ^ 2 / τ ^ 2)) • (y - x) ∂ν))) x :=
    hasGradientAt_iff_hasFDerivAt.mpr hdiv_fderiv
  have hμ_id : (radialSmoothedDensity φ τ μ x)⁻¹ •
      ((-2 / τ ^ 2) •
        ∫ y, (radialKernel φ τ x y * φ' (‖x - y‖ ^ 2 / τ ^ 2)) • (y - x) ∂μ) =
      (-2 / τ ^ 2) •
        (radialMeanFactor φ' τ (radialKernel φ τ) μ x •
            originalAttractionDrift (radialKernel φ τ) μ x +
          radialCovRemainder φ' τ (radialKernel φ τ) μ x) := by
    rw [smul_comm, radial_covariance_identity]
    rfl
  have hν_id : (radialSmoothedDensity φ τ ν x)⁻¹ •
      ((-2 / τ ^ 2) •
        ∫ y, (radialKernel φ τ x y * φ' (‖x - y‖ ^ 2 / τ ^ 2)) • (y - x) ∂ν) =
      (-2 / τ ^ 2) •
        (radialMeanFactor φ' τ (radialKernel φ τ) ν x •
            originalAttractionDrift (radialKernel φ τ) ν x +
          radialCovRemainder φ' τ (radialKernel φ τ) ν x) := by
    rw [smul_comm, radial_covariance_identity]
    rfl
  have hgoal : ((radialSmoothedDensity φ τ μ x)⁻¹ •
        ((-2 / τ ^ 2) •
          ∫ y, (radialKernel φ τ x y * φ' (‖x - y‖ ^ 2 / τ ^ 2)) • (y - x) ∂μ)) -
      ((radialSmoothedDensity φ τ ν x)⁻¹ •
        ((-2 / τ ^ 2) •
          ∫ y, (radialKernel φ τ x y * φ' (‖x - y‖ ^ 2 / τ ^ 2)) • (y - x) ∂ν)) =
      (-2 / τ ^ 2) •
        (radialMeanFactor φ' τ (radialKernel φ τ) μ x •
            originalAttractionDrift (radialKernel φ τ) μ x -
          radialMeanFactor φ' τ (radialKernel φ τ) ν x •
            originalAttractionDrift (radialKernel φ τ) ν x +
          radialCovRemainder φ' τ (radialKernel φ τ) μ x -
          radialCovRemainder φ' τ (radialKernel φ τ) ν x) := by
    rw [hμ_id, hν_id, ← smul_sub]
    congr 1
    module
  exact hdiv.gradient.trans hgoal

/-- **Gaussian specialization of the repaired Appendix C decomposition**: for `φ(s) = -s / 2`
(`φ'(s) = -1 / 2`), we have `A_p(x) = A_q(x) = -1 / 2` and `δ_p(x) = δ_q(x) = 0`, so the
repaired score-ratio formula recovers `(1 / τ²) • V_{p,q}(x)` (matching Section 2). -/
theorem appendix_c_gaussian_specialization (τ : ℝ) (μ ν : Measure E) (x : E)
    (hμ_ne : ∫ y, radialKernel (fun s ↦ -s / 2) τ x y ∂μ ≠ 0)
    (hν_ne : ∫ y, radialKernel (fun s ↦ -s / 2) τ x y ∂ν ≠ 0) :
    let φ : ℝ → ℝ := fun s ↦ -s / 2
    let φ' : ℝ → ℝ := fun _ ↦ -(1 / 2 : ℝ)
    (-2 / τ ^ 2) •
        (radialMeanFactor φ' τ (radialKernel φ τ) μ x •
            originalAttractionDrift (radialKernel φ τ) μ x -
          radialMeanFactor φ' τ (radialKernel φ τ) ν x •
            originalAttractionDrift (radialKernel φ τ) ν x +
          radialCovRemainder φ' τ (radialKernel φ τ) μ x -
          radialCovRemainder φ' τ (radialKernel φ τ) ν x) =
      (1 / τ ^ 2) • originalDrift (radialKernel φ τ) μ ν x := by
  intro φ φ'
  have hAμ : radialMeanFactor φ' τ (radialKernel φ τ) μ x = -(1 / 2 : ℝ) := by
    dsimp only [radialMeanFactor, φ']
    rw [integral_mul_const, mul_div_cancel_left₀ _ hμ_ne]
  have hAν : radialMeanFactor φ' τ (radialKernel φ τ) ν x = -(1 / 2 : ℝ) := by
    dsimp only [radialMeanFactor, φ']
    rw [integral_mul_const, mul_div_cancel_left₀ _ hν_ne]
  have hδμ : radialCovRemainder φ' τ (radialKernel φ τ) μ x = 0 := by
    have hlin : (∫ y, (radialKernel φ τ x y * (-(1 / 2 : ℝ))) • (y - x) ∂μ) =
        (-(1 / 2 : ℝ)) • ∫ y, radialKernel φ τ x y • (y - x) ∂μ := by
      have heq : (fun y ↦ (radialKernel φ τ x y * (-(1 / 2 : ℝ))) • (y - x)) =
          fun y ↦ (-(1 / 2 : ℝ)) • (radialKernel φ τ x y • (y - x)) := by
        ext y
        rw [smul_smul, mul_comm]
      rw [heq, integral_smul]
    dsimp only [radialCovRemainder, φ']
    rw [hlin, hAμ, sub_self, smul_zero]
  have hδν : radialCovRemainder φ' τ (radialKernel φ τ) ν x = 0 := by
    have hlin : (∫ y, (radialKernel φ τ x y * (-(1 / 2 : ℝ))) • (y - x) ∂ν) =
        (-(1 / 2 : ℝ)) • ∫ y, radialKernel φ τ x y • (y - x) ∂ν := by
      have heq : (fun y ↦ (radialKernel φ τ x y * (-(1 / 2 : ℝ))) • (y - x)) =
          fun y ↦ (-(1 / 2 : ℝ)) • (radialKernel φ τ x y • (y - x)) := by
        ext y
        rw [smul_smul, mul_comm]
      rw [heq, integral_smul]
    dsimp only [radialCovRemainder, φ']
    rw [hlin, hAν, sub_self, smul_zero]
  rw [hAμ, hAν, hδμ, hδν, add_zero, sub_zero, ← smul_sub, smul_smul]
  dsimp only [originalDrift]
  congr 1
  ring

/-- The expression printed in Appendix C of `arXiv:2605.10727v1` for
`∇ log (\hat{p}(x) / \hat{q}(x))`:
`τ² • (A_p(x) • V_p^+(x) - A_q(x) • V_q^-(x)) + δ_p(x) - δ_q(x)`. -/
noncomputable def printedAppendixCFormula (φ' : ℝ → ℝ) (τ : ℝ) (k : E → E → ℝ)
    (μ ν : Measure E) (x : E) : E :=
  τ ^ 2 •
    (radialMeanFactor φ' τ k μ x • originalAttractionDrift k μ x -
      radialMeanFactor φ' τ k ν x • originalAttractionDrift k ν x) +
    radialCovRemainder φ' τ k μ x - radialCovRemainder φ' τ k ν x

/-- **Erratum counterexample for Appendix C of `arXiv:2605.10727v1`**:
on `E = ℝ`, `τ = 1`, `φ(s) = -s / 2` (unit-bandwidth Gaussian kernel), `μ = δ₀`, `ν = δ₁`, and
`x = 0`, the printed Appendix C formula evaluates to `1 / 2`, whereas the true smoothed
score-ratio derivative equals `-1` (and `(1 / 2 : ℝ) ≠ -1`). -/
theorem appendix_c_printed_formula_counterexample :
    let φ : ℝ → ℝ := fun s ↦ -s / 2
    let φ' : ℝ → ℝ := fun _ ↦ -(1 / 2 : ℝ)
    let μ : Measure ℝ := Measure.dirac (0 : ℝ)
    let ν : Measure ℝ := Measure.dirac (1 : ℝ)
    printedAppendixCFormula φ' 1 (radialKernel φ 1) μ ν 0 = (1 / 2 : ℝ) ∧
      gradient (fun z : ℝ ↦
        Real.log ((∫ y, radialKernel φ 1 z y ∂μ) / (∫ y, radialKernel φ 1 z y ∂ν))) 0 = -1 ∧
      printedAppendixCFormula φ' 1 (radialKernel φ 1) μ ν 0 ≠
        gradient (fun z : ℝ ↦
          Real.log ((∫ y, radialKernel φ 1 z y ∂μ) / (∫ y, radialKernel φ 1 z y ∂ν))) 0 := by
  intro φ φ' μ ν
  dsimp only [φ, φ', μ, ν]
  have hVp : originalAttractionDrift (radialKernel (fun s ↦ -s / 2) 1) (Measure.dirac (0 : ℝ)) 0 =
      (0 : ℝ) := by
    simp [originalAttractionDrift, integral_dirac]
  have hVq : originalAttractionDrift (radialKernel (fun s ↦ -s / 2) 1) (Measure.dirac (1 : ℝ)) 0 =
      (1 : ℝ) := by
    simp only [originalAttractionDrift, integral_dirac, sub_zero, smul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (Real.exp_ne_zero _)
  have hAp : radialMeanFactor (fun _ ↦ -(1 / 2 : ℝ)) 1
      (radialKernel (fun s ↦ -s / 2) 1) (Measure.dirac (0 : ℝ)) 0 = -(1 / 2 : ℝ) := by
    simp only [radialMeanFactor, integral_dirac]
    exact mul_div_cancel_left₀ _ (Real.exp_ne_zero _)
  have hAq : radialMeanFactor (fun _ ↦ -(1 / 2 : ℝ)) 1
      (radialKernel (fun s ↦ -s / 2) 1) (Measure.dirac (1 : ℝ)) 0 = -(1 / 2 : ℝ) := by
    simp only [radialMeanFactor, integral_dirac]
    exact mul_div_cancel_left₀ _ (Real.exp_ne_zero _)
  have hδp : radialCovRemainder (fun _ ↦ -(1 / 2 : ℝ)) 1
      (radialKernel (fun s ↦ -s / 2) 1) (Measure.dirac (0 : ℝ)) 0 = (0 : ℝ) := by
    simp [radialCovRemainder, integral_dirac]
  have hδq : radialCovRemainder (fun _ ↦ -(1 / 2 : ℝ)) 1
      (radialKernel (fun s ↦ -s / 2) 1) (Measure.dirac (1 : ℝ)) 0 = (0 : ℝ) := by
    rw [radialCovRemainder, hAq]
    simp only [integral_dirac, sub_zero, smul_eq_mul, mul_one]
    ring
  have hprinted : printedAppendixCFormula (fun _ ↦ -(1 / 2 : ℝ)) 1
      (radialKernel (fun s ↦ -s / 2) 1) (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) 0 =
      (1 / 2 : ℝ) := by
    rw [printedAppendixCFormula, hVp, hVq, hAp, hAq, hδp, hδq]
    norm_num
  have htrue_fn : (fun z : ℝ ↦
      Real.log ((∫ y, radialKernel (fun s ↦ -s / 2) 1 z y ∂Measure.dirac (0 : ℝ)) /
        (∫ y, radialKernel (fun s ↦ -s / 2) 1 z y ∂Measure.dirac (1 : ℝ)))) =
      fun z : ℝ ↦ -z + (1 / 2 : ℝ) := by
    ext z
    simp only [integral_dirac, radialKernel, Real.norm_eq_abs, sq_abs, one_pow, div_one,
      ← Real.exp_sub, Real.log_exp]
    ring
  have hgrad : gradient (fun z : ℝ ↦
      Real.log ((∫ y, radialKernel (fun s ↦ -s / 2) 1 z y ∂Measure.dirac (0 : ℝ)) /
        (∫ y, radialKernel (fun s ↦ -s / 2) 1 z y ∂Measure.dirac (1 : ℝ)))) 0 = -1 := by
    rw [htrue_fn]
    have hd : HasDerivAt (fun z : ℝ ↦ -z + (1 / 2 : ℝ)) (-1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg.add_const (1 / 2 : ℝ))
    exact hd.hasGradientAt.gradient
  refine ⟨hprinted, hgrad, ?_⟩
  rw [hprinted, hgrad]
  norm_num

end AppendixC

end Papers.arxiv_2605_10727
