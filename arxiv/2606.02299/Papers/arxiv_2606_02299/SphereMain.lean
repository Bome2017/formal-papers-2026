module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tolibjon Ismoilov, "Sharp sign uncertainty
   for trigonometric polynomials", arXiv:2606.02299, https://arxiv.org/abs/2606.02299. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros
public import PaperLib.Geometry.Sphere.Cap
public import Papers.arxiv_2606_02299.CircleMain
public import Papers.arxiv_2606_02299.PolynomialProblem
public import Papers.arxiv_2606_02299.SphereSymmetrization
public import TauCeti.Probability.Distributions.Beta.Reflection
public import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Sharp Sign Uncertainty on Spheres, Jacobi Zeros, and Yudin's Problem

This module formalizes the spherical dimension-reduction theorem and its applications from
Tolibjon Ismoilov, *Sharp sign uncertainty for trigonometric polynomials* (`arXiv:2606.02299v1`):

* **Problem `(P2)` and Theorem 2** (`thm:reduction-to-dimension-one`, Sections 1.4.2 and 2.2):
  `sphereSignUncertaintyClass`, `sphereBestSignRadius`, `sphereExtremizer`,
  `sphereBestSignRadius_eq_two_pi_mul_circleBestSignRadius`, and
  `sphereExtremizer_mem_and_attains`.
* **Corollary 4** (`cor:uniform-measures-on-spheres`, Sections 1.6.2 and 4.2): identification of
  the polar part of `uniformSphereMeasure` with `betaMeasure (α + 1) (α + 1)` and of
  `oprlSmallestZero` with `(1 - jacobiLargestZero α β n) / 2`, yielding exact expressions for
  `sphereBestSignRadius` on `S^d` in odd and even degrees in terms of Jacobi zeros.
* **Corollary 5** (`cor:yudins-problem`, Section 1.6.3): the harmonic mean value theorem
  `integral_sphereEval_eq_eval_zero_of_laplacian_eq_zero`, non-vacuity of `yudinPositivityClass`,
  and upper bounds `yudinPositivityInfimum_two_mul_sub_one_le` and
  `yudinPositivityInfimum_two_mul_le`.

## Source correspondence

* Section 1.4.2 and Section 2.2 (`thm:reduction-to-dimension-one`, lines 335–366 and 634–669):
  `sphereSignUncertaintyClass`, `sphereBestSignRadius`, `sphereExtremizer`,
  `sphereBestSignRadius_eq_two_pi_mul_circleBestSignRadius`, `sphereExtremizer_mem_and_attains`.
* Section 1.6.2 and Section 4.2 (`cor:uniform-measures-on-spheres`, lines 456–463 and 1054–1084):
  `sphereBestSignRadius_uniformSphereMeasure_two_mul_sub_one`,
  `sphereBestSignRadius_uniformSphereMeasure_two_mul`.
* Section 1.6.3 (`cor:yudins-problem`, lines 468–490): `yudinPositivityClass`,
  `yudinPositivityInfimum`, `integral_sphereEval_eq_eval_zero_of_laplacian_eq_zero`,
  `yudinPositivityInfimum_two_mul_sub_one_le`, `yudinPositivityInfimum_two_mul_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_02299

open Set Metric MeasureTheory Polynomial ProbabilityTheory TauCeti TauCeti.Probability
open scoped Convex ENNReal ProbabilityTheory RealInnerProductSpace

/-! ### Problem `(P2)` on the unit sphere and basic API -/

section SphereSetup

/-- Extremal spherical harmonic class `𝒯(d, μ, N)` on `S^d` with pole `v`. -/
def sphereSignUncertaintyClass (d : ℕ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) (N : ℕ) :
    Set (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ) :=
  {f | SphereHarmonicPoly d N f ∧ IsEventuallyNonnegOnSphere v f ∧ ∫ x, f x ∂μ ≤ 0}

theorem sphereSignUncertaintyClass_def (d : ℕ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) (N : ℕ) :
    sphereSignUncertaintyClass d v μ N =
      {f | SphereHarmonicPoly d N f ∧ IsEventuallyNonnegOnSphere v f ∧ ∫ x, f x ∂μ ≤ 0} := by
  unfold sphereSignUncertaintyClass; rfl

theorem mem_sphereSignUncertaintyClass_iff {d : ℕ}
    {v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1}
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)} {N : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ} :
    f ∈ sphereSignUncertaintyClass d v μ N ↔
      SphereHarmonicPoly d N f ∧ IsEventuallyNonnegOnSphere v f ∧ ∫ x, f x ∂μ ≤ 0 := by
  rw [sphereSignUncertaintyClass_def]; rfl

theorem mem_sphereSignUncertaintyClass_iff_of_sphere {d : ℕ}
    {v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1}
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)} {N : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ} :
    f ∈ sphereSignUncertaintyClass d v μ N ↔
      SphereHarmonicPoly d N f ∧ ∫ x, f x ∂μ ≤ 0 := by
  rw [mem_sphereSignUncertaintyClass_iff]
  exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, isEventuallyNonnegOnSphere_always v f, h.2⟩⟩

/-- Best geodesic sign-change radius `ρ(d, μ, N)` among nonzero functions in `𝒯(d, μ, N)`. -/
def sphereBestSignRadius (d : ℕ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) (N : ℕ) : ℝ :=
  sInf (sphereLastSignChangeRadius v '' {f ∈ sphereSignUncertaintyClass d v μ N | f ≠ 0})

theorem sphereBestSignRadius_def (d : ℕ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) (N : ℕ) :
    sphereBestSignRadius d v μ N =
      sInf (sphereLastSignChangeRadius v '' {f ∈ sphereSignUncertaintyClass d v μ N | f ≠ 0}) := by
  unfold sphereBestSignRadius; rfl

/-- Lifted spherical extremizer `f̃(x) = f(arccos(⟪x, v⟫) / (2π))` for `(P2)`. -/
def sphereExtremizer {d : ℕ}
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) (N : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) : ℝ :=
  circleExtremizer (spherePolarMeasure v μ) N ((spherePolarAngle v x : ℝ) : AddCircle (1 : ℝ))

theorem sphereExtremizer_def {d : ℕ}
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) (N : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    sphereExtremizer v μ N x =
      circleExtremizer (spherePolarMeasure v μ) N
        ((spherePolarAngle v x : ℝ) : AddCircle (1 : ℝ)) := by
  unfold sphereExtremizer; rfl

theorem const_neg_one_mem_sphereSignUncertaintyClass (d : ℕ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) (N : ℕ) :
    (fun _ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦ (-1 : ℝ)) ∈
      sphereSignUncertaintyClass d v μ N := by
  rw [mem_sphereSignUncertaintyClass_iff_of_sphere]
  refine ⟨?_, ?_⟩
  · simpa using sphereHarmonicPoly_of_poly_inner v (P := C (-1 : ℝ)) (by simp)
  · rw [integral_const]; simp [Measure.real_def]

theorem nonempty_sphereSignUncertaintyClass_ne_zero (d : ℕ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) (N : ℕ) :
    {f ∈ sphereSignUncertaintyClass d v μ N | f ≠ 0}.Nonempty :=
  ⟨fun _ ↦ -1, const_neg_one_mem_sphereSignUncertaintyClass d v μ N,
    fun h ↦ by have h0 := congrFun h v; norm_num at h0⟩

theorem bddBelow_image_sphereSignUncertaintyClass (d : ℕ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) (N : ℕ) :
    BddBelow (sphereLastSignChangeRadius v '' {f ∈ sphereSignUncertaintyClass d v μ N | f ≠ 0}) :=
  ⟨0, by rintro _ ⟨f, _, rfl⟩; exact sphereLastSignChangeRadius_nonneg v f⟩

theorem sphereBestSignRadius_nonneg (d : ℕ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) (N : ℕ) :
    0 ≤ sphereBestSignRadius d v μ N :=
  Real.sInf_nonneg (by rintro _ ⟨f, _, rfl⟩; exact sphereLastSignChangeRadius_nonneg v f)

theorem sphereBestSignRadius_le {d : ℕ}
    {v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1}
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)} {N : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ}
    (hf : f ∈ sphereSignUncertaintyClass d v μ N) (hne : f ≠ 0) :
    sphereBestSignRadius d v μ N ≤ sphereLastSignChangeRadius v f :=
  csInf_le (bddBelow_image_sphereSignUncertaintyClass d v μ N) ⟨f, ⟨hf, hne⟩, rfl⟩

theorem sphereBestSignRadius_le_pi (d : ℕ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) (N : ℕ) :
    sphereBestSignRadius d v μ N ≤ Real.pi := by
  obtain ⟨f, hf, hne⟩ := nonempty_sphereSignUncertaintyClass_ne_zero d v μ N
  exact (sphereBestSignRadius_le hf hne).trans (sphereLastSignChangeRadius_le_pi v f)

theorem le_sphereBestSignRadius_iff {d : ℕ}
    {v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1}
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)} {N : ℕ} {r : ℝ} :
    r ≤ sphereBestSignRadius d v μ N ↔
      ∀ f ∈ sphereSignUncertaintyClass d v μ N, f ≠ 0 → r ≤ sphereLastSignChangeRadius v f := by
  rw [sphereBestSignRadius_def,
    le_csInf_iff (bddBelow_image_sphereSignUncertaintyClass d v μ N)
      ((nonempty_sphereSignUncertaintyClass_ne_zero d v μ N).image _)]
  exact ⟨fun h f hf hne ↦ h _ ⟨f, ⟨hf, hne⟩, rfl⟩,
    fun h _ ⟨f, ⟨hf, hne⟩, hfx⟩ ↦ hfx ▸ h f hf hne⟩

end SphereSetup

/-! ### Polar bridge, `circleExtremizer` parity, and Theorem 2 -/

section TheoremTwo

private lemma cos_two_pi_mul_norm_addCircle (θ : ℝ) :
    Real.cos (2 * Real.pi * ‖(θ : AddCircle (1 : ℝ))‖) = Real.cos (2 * Real.pi * θ) := by
  have h := halfArcToUnitInterval_norm_eq θ
  rw [halfArcToUnitInterval_def, halfArcToUnitInterval_def] at h
  linarith

private lemma spherePolarAngle_sphereLatitudeLift_coe_addCircle {d : ℕ}
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    {g : AddCircle (1 : ℝ) → ℝ} (hg_even : ∀ t, g (-t) = g t)
    (θ : ℝ) (x' : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    g (spherePolarAngle v (sphereLatitudeLift v θ x') : AddCircle (1 : ℝ)) =
      g (θ : AddCircle (1 : ℝ)) := by
  let t : ℝ := spherePolarAngle v (sphereLatitudeLift v θ x')
  have hcos : Real.cos (2 * Real.pi * t) =
      Real.cos (2 * Real.pi * ‖(θ : AddCircle (1 : ℝ))‖) := by
    rw [cos_two_pi_mul_spherePolarAngle, inner_sphereLatitudeLift_pole,
      cos_two_pi_mul_norm_addCircle]
  have ht_mem := spherePolarAngle_mem_Icc v (sphereLatitudeLift v θ x')
  have h2pi_eq := congrArg Real.arccos hcos
  rw [Real.arccos_cos (mul_nonneg (by positivity) ht_mem.1)
        (by nlinarith [Real.pi_pos, ht_mem.2]),
      Real.arccos_cos (mul_nonneg (by positivity) (norm_nonneg _))
        (by nlinarith [Real.pi_pos, norm_le_half (θ : AddCircle (1 : ℝ))])] at h2pi_eq
  have ht_eq : t = ‖(θ : AddCircle (1 : ℝ))‖ :=
    mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) h2pi_eq
  change g (t : AddCircle (1 : ℝ)) = g (θ : AddCircle (1 : ℝ))
  rw [ht_eq]
  rcases coe_norm_eq_or_eq_neg (θ : AddCircle (1 : ℝ)) with h | h
  exacts [congrArg g h, (congrArg g h).trans (hg_even _)]

private lemma sphereLatitudeAvgCircle_comp_spherePolarAngle {d : ℕ} (hd : 2 ≤ d)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    {g : AddCircle (1 : ℝ) → ℝ} (hg_even : ∀ t, g (-t) = g t) (t : AddCircle (1 : ℝ)) :
    sphereLatitudeAvgCircle v (fun x ↦ g (spherePolarAngle v x : AddCircle (1 : ℝ))) t = g t := by
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective t
  rw [sphereLatitudeAvgCircle_coe]
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have hfun : (fun x' : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      g (spherePolarAngle v (sphereLatitudeLift v θ x') : AddCircle (1 : ℝ))) =
      fun _ ↦ g (θ : AddCircle (1 : ℝ)) :=
    funext fun x' ↦ spherePolarAngle_sphereLatitudeLift_coe_addCircle v hg_even θ x'
  rw [hfun, integral_const, probReal_univ, one_smul]

private lemma integral_comp_spherePolarAngle_eq_half {d : ℕ} (hd : 2 ≤ d)
    {v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1}
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)}
    [IsFiniteMeasure μ] (hμ : IsPolarSphereMeasure v μ)
    {g : AddCircle (1 : ℝ) → ℝ} (hg_cont : Continuous g) (hg_even : ∀ t, g (-t) = g t) :
    ∫ x, g (spherePolarAngle v x : AddCircle (1 : ℝ)) ∂μ =
      (1 / 2 : ℝ) * ∫ t : AddCircle (1 : ℝ), g t ∂(spherePolarMeasure v μ) := by
  have hf_cont : Continuous (fun x ↦ g (spherePolarAngle v x : AddCircle (1 : ℝ))) :=
    hg_cont.comp ((AddCircle.continuous_mk' 1).comp (continuous_spherePolarAngle v))
  rw [integral_eq_half_integral_spherePolarMeasure hd v μ hμ hf_cont]
  exact congrArg ((1 / 2 : ℝ) * ·) (integral_congr_ae (ae_of_all _ fun t ↦
    sphereLatitudeAvgCircle_comp_spherePolarAngle hd v hg_even t))

private lemma isRealTrigPoly_mul {M N : ℕ} {f g : AddCircle (1 : ℝ) → ℝ}
    (hf : IsRealTrigPoly M f) (hg : IsRealTrigPoly N g) :
    IsRealTrigPoly (M + N) (fun x ↦ f x * g x) := by
  rcases hf with ⟨cf, hcf⟩; rcases hg with ⟨cg, hcg⟩
  let sM := Finset.Icc (-(M : ℤ)) (M : ℤ)
  let sN := Finset.Icc (-(N : ℤ)) (N : ℤ)
  refine ⟨fun k ↦ ∑ m ∈ sM, ∑ n ∈ sN, if m + n = k then cf m * cg n else 0, fun x ↦ ?_⟩
  push_cast; rw [hcf x, hcg x, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  have hterm : ∀ m ∈ sM, ∀ n ∈ sN, cf m * fourier m x * (cg n * fourier n x) =
      ∑ k ∈ Finset.Icc (-((M : ℤ) + (N : ℤ))) ((M : ℤ) + (N : ℤ)),
        (if m + n = k then cf m * cg n else 0) * fourier k x := fun m hm n hn ↦ by
    rw [Finset.mem_Icc] at hm hn
    simp_rw [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
      fourier_add]; ring
  rw [Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun n hn ↦ hterm m hm n hn]
  simp_rw [Finset.sum_mul, Finset.sum_comm (s := sN)]
  rw [Finset.sum_comm]

private lemma circleExtremizer_props {μ : Measure (AddCircle (1 : ℝ))} [IsFiniteMeasure μ]
    (hμ : IsSymmetricCircleMeasure μ) {N : ℕ} (hN : 1 ≤ N)
    (hn : ((N + 1 : ℕ) : ℕ∞) ≤ (addCircleToCircleMeasure μ).support.encard) :
    circleExtremizer μ N ∈ circleSignUncertaintyClass μ N ∧
      circleExtremizer μ N ≠ 0 ∧
      lastSignChangeRadius (0 : AddCircle (1 : ℝ)) (circleExtremizer μ N) =
        circleFirstZeroRadius μ N ∧
      ∫ x, circleExtremizer μ N x ∂μ = 0 ∧
      ∀ x : AddCircle (1 : ℝ), circleExtremizer μ N (-x) = circleExtremizer μ N x := by
  obtain ⟨hθ₁_pos, hθ₁_half, hA_z1, hA_z2, hA_ne⟩ := circleFirstZeroRadius_spec hμ hN hn
  let ν := addCircleToCircleMeasure μ
  let A := opucAuxA ν (N + 1)
  let θ₁ := circleFirstZeroRadius μ N
  let z₁ : ℂ := Complex.exp (2 * Real.pi * Complex.I * θ₁)
  let z₂ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (-θ₁))
  let D₂ : ℂ[X] := (X - C z₁) * (X - C z₂)
  let Q₀ : ℂ[X] := A /ₘ D₂
  have hre : ∀ t : ℝ, (Complex.exp (2 * Real.pi * Complex.I * t)).re =
      Real.cos (2 * Real.pi * t) := fun t ↦ by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) =
        ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]
  have hz12 : z₁ ≠ z₂ := fun h ↦ by
    have hcoe : ((θ₁ : ℝ) : AddCircle (1 : ℝ)) = ((-θ₁ : ℝ) : AddCircle (1 : ℝ)) := by
      apply AddCircle.injective_toCircle one_ne_zero; ext1
      rw [coe_toCircle_coe_eq_exp, coe_toCircle_coe_eq_exp]
      dsimp only [z₁, z₂] at h; push_cast; exact h
    linarith [(AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := -(1 / 2 : ℝ))
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩).mp hcoe]
  have hD₂_monic : D₂.Monic := (monic_X_sub_C z₁).mul (monic_X_sub_C z₂)
  have hA_fac : A = D₂ * Q₀ := by
    have hD₂_dvd : D₂ ∣ A :=
      (isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hz12))).mul_dvd
        (dvd_iff_isRoot.mpr hA_z1) (dvd_iff_isRoot.mpr hA_z2)
    have hdiv := modByMonic_add_div A D₂
    rwa [(modByMonic_eq_zero_iff_dvd hD₂_monic).mpr hD₂_dvd, zero_add, eq_comm] at hdiv
  have hA_1 : A.eval 1 ≠ 0 := by simpa using hA_ne 0 ⟨by linarith, hθ₁_pos⟩
  have hQ₀_ne0 : Q₀ ≠ 0 := fun h0 ↦ hA_1 (by rw [hA_fac, h0, mul_zero, eval_zero])
  have hQ₀_deg : Q₀.natDegree ≤ N - 1 := by
    have hA_deg : A.degree ≤ ((N + 1 : ℕ) : WithBot ℕ) := by
      dsimp only [A]; rw [opucAuxA_succ_eq_of_le_encard hn]
      refine (degree_mul_le _ _).trans ?_
      rw [degree_C (by norm_num : (1 / 2 : ℂ) ≠ 0), zero_add]
      exact (degree_add_le _ _).trans
        (max_le (degree_opucRKHSPoly_le ν N) (degree_circleStar_le (N + 1) _))
    have hD₂_deg : D₂.natDegree = 2 := by
      rw [natDegree_mul (X_sub_C_ne_zero z₁) (X_sub_C_ne_zero z₂), natDegree_X_sub_C,
        natDegree_X_sub_C]
    have hA_ndeg := natDegree_le_of_degree_le hA_deg
    have hmul : A.natDegree = D₂.natDegree + Q₀.natDegree := by
      rw [hA_fac, natDegree_mul hD₂_monic.ne_zero hQ₀_ne0]
    omega
  let g₀ : AddCircle (1 : ℝ) → ℝ := fun x ↦
    4 * (Real.cos (2 * Real.pi * θ₁) - (homeomorphCircleOne x : ℂ).re) *
      ‖Q₀.eval (homeomorphCircleOne x : ℂ)‖ ^ 2
  have hg₀_trig : IsRealTrigPoly N g₀ := by
    have hlin : IsRealTrigPoly 1 (fun x : AddCircle (1 : ℝ) ↦
        4 * (Real.cos (2 * Real.pi * θ₁) - (homeomorphCircleOne x : ℂ).re)) := by
      rw [show (fun x : AddCircle (1 : ℝ) ↦ 4 * (Real.cos (2 * Real.pi * θ₁) -
          (homeomorphCircleOne x : ℂ).re)) =
          fun x ↦ 4 * (Real.cos (2 * Real.pi * θ₁) - (fourier (1 : ℤ) x).re) from
          funext fun x ↦ by rw [homeomorphCircleOne_apply, coe_toCircle_eq_fourier_one]]
      exact ((IsRealTrigPoly.const 1 _).sub (isRealTrigPoly_re_fourier le_rfl)).const_mul 4
    have hmul := isRealTrigPoly_mul hlin ((isRealTrigPoly_norm_sq_eval Q₀).mono hQ₀_deg)
    rwa [show 1 + (N - 1) = N by omega] at hmul
  have hg₀_int : ∫ x : AddCircle (1 : ℝ), g₀ x ∂μ = 0 := by
    rw [trigPoly_quadrature_formula hn (Real.pi / 2) hg₀_trig]
    refine Finset.sum_eq_zero fun ξ _ ↦ ?_
    have hP := isHermiteBiehlerPoly_opucRKHSPoly hn
    have hξ_r := (mem_roots (hP.rkhsParaOrthog_ne_zero (Real.pi / 2))).mp
      (Multiset.mem_toFinset.mp ξ.2)
    let zc : Circle := ⟨ξ.1, mem_sphere_zero_iff_norm.mpr
      (hP.norm_eq_one_of_eval_rkhsParaOrthog_eq_zero hξ_r)⟩
    have hxξ_coe : (homeomorphCircleOne (homeomorphCircleOne.symm zc) : ℂ) = ξ.1 :=
      congrArg (fun c : Circle ↦ (c : ℂ)) (homeomorphCircleOne.apply_symm_apply zc)
    have hA_ξ : A.eval ξ.1 = 0 := (opucAuxA_eval_eq_zero_iff hn ξ.1).mpr hξ_r
    rw [hA_fac, eval_mul, mul_eq_zero] at hA_ξ
    have hg₀_xξ : g₀ (homeomorphCircleOne.symm zc) = 0 := by
      dsimp only [g₀]; rw [hxξ_coe]
      rcases hA_ξ with hD0 | hQ0
      · simp only [D₂, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at hD0
        rcases hD0 with h1 | h2
        · rw [h1]; dsimp only [z₁, θ₁]; rw [hre]; ring
        · rw [h2]; dsimp only [z₂, θ₁]; rw [← Complex.ofReal_neg, hre, mul_neg, Real.cos_neg]; ring
      · rw [hQ0, norm_zero]; ring
    change g₀ (homeomorphCircleOne.symm zc) / _ = 0; rw [hg₀_xξ, zero_div]
  have hg₀_mem : g₀ ∈ circleSignUncertaintyClass μ N :=
    ⟨hg₀_trig, isEventuallyNonneg_addCircle _, hg₀_int.le⟩
  have hg₀_0 : g₀ 0 < 0 := by
    have hQ1 : Q₀.eval 1 ≠ 0 := fun h0 ↦ hA_1 (by rw [hA_fac, eval_mul, h0, mul_zero])
    have hcos_lt : Real.cos (2 * Real.pi * θ₁) < 1 := Real.cos_zero ▸
      Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by nlinarith [Real.pi_pos])
        (mul_pos (by positivity) hθ₁_pos)
    dsimp only [g₀]
    rw [homeomorphCircleOne_apply, AddCircle.toCircle_zero, Circle.coe_one, Complex.one_re]
    have hpos_q : 0 < ‖Q₀.eval 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hQ1)
    nlinarith
  have hg₀_ne : g₀ ≠ 0 := fun h0 ↦ lt_irrefl _ (h0 ▸ hg₀_0)
  have hg₀_rad : lastSignChangeRadius 0 g₀ = θ₁ := by
    refine le_antisymm (lastSignChangeRadius_le_of_lt hθ₁_pos.le fun x hx ↦ ?_)
      (circleFirstZeroRadius_le_lastSignChangeRadius hμ hN hn hg₀_mem hg₀_ne)
    rw [dist_zero_left] at hx
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    have hre_t : (homeomorphCircleOne (t : AddCircle (1 : ℝ)) : ℂ).re =
        Real.cos (2 * Real.pi * ‖(t : AddCircle (1 : ℝ))‖) := by
      rw [homeomorphCircleOne_apply, coe_toCircle_coe_eq_exp, hre, cos_two_pi_mul_norm_addCircle]
    have hcos : (homeomorphCircleOne (t : AddCircle (1 : ℝ)) : ℂ).re ≤
        Real.cos (2 * Real.pi * θ₁) := by
      rw [hre_t]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
        (by nlinarith [Real.pi_pos, norm_le_half (t : AddCircle (1 : ℝ))])
        (by nlinarith [Real.pi_pos])
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)
  let g₀Even : AddCircle (1 : ℝ) → ℝ := fun x ↦ (g₀ x + g₀ (-x)) / 2
  have hge_mem : g₀Even ∈ circleSignUncertaintyClass μ N :=
    evenPart_mem_circleSignUncertaintyClass hμ hg₀_mem
  have hge_ne : g₀Even ≠ 0 :=
    evenPart_ne_zero_of_lastSignChangeRadius_lt_half hg₀_trig hg₀_ne (hg₀_rad ▸ hθ₁_half)
  have hge_rad : lastSignChangeRadius 0 g₀Even = θ₁ :=
    le_antisymm ((lastSignChangeRadius_evenPart_le g₀).trans_eq hg₀_rad)
      (circleFirstZeroRadius_le_lastSignChangeRadius hμ hN hn hge_mem hge_ne)
  have hge_int : ∫ x, g₀Even x ∂μ = 0 := by
    have h1 : ∫ x, g₀Even x ∂μ = ∫ x, g₀ x ∂μ := by
      dsimp only [g₀Even]
      rw [integral_div 2, integral_add (hg₀_trig.integrable μ) (hg₀_trig.comp_neg.integrable μ),
        hμ.integral_neg g₀]; ring
    rw [h1, hg₀_int]
  obtain ⟨C, hC_pos, hC_eq⟩ := circleExtremizer_unique hμ hN hn hge_mem hge_ne hge_rad
  have hce_eq : circleExtremizer μ N = C⁻¹ • g₀Even := by
    ext x; have hx := congrFun hC_eq x
    rw [Pi.smul_apply, smul_eq_mul] at hx
    rw [Pi.smul_apply, smul_eq_mul, hx, inv_mul_cancel_left₀ hC_pos.ne']
  have hce_int : ∫ x, circleExtremizer μ N x ∂μ = 0 := by
    rw [hce_eq, show (C⁻¹ • g₀Even : AddCircle (1 : ℝ) → ℝ) = fun x ↦ C⁻¹ * g₀Even x from rfl,
      integral_const_mul, hge_int, mul_zero]
  refine ⟨⟨by rw [hce_eq]; exact hge_mem.1.smul C⁻¹, isEventuallyNonneg_addCircle _, hce_int.le⟩,
    fun h0 ↦ hge_ne (by rw [hC_eq, h0, smul_zero]), ?_, hce_int, fun x ↦ ?_⟩
  · have h : lastSignChangeRadius 0 g₀Even = lastSignChangeRadius 0 (circleExtremizer μ N) := by
      rw [hC_eq, show (C • circleExtremizer μ N : AddCircle (1 : ℝ) → ℝ) =
        fun x ↦ C * circleExtremizer μ N x from rfl]
      exact lastSignChangeRadius_const_mul_of_pos 0 _ hC_pos
    exact h.symm.trans hge_rad
  · rw [hce_eq, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    congr 1; dsimp only [g₀Even]; rw [neg_neg, add_comm]

/-- For any symmetric finite measure `μ` with `#supp(μ) ≥ N + 1` (`N ≥ 1`), the extremizer
`circleExtremizer μ N` is an even function on `AddCircle (1 : ℝ)`. -/
theorem circleExtremizer_even {μ : Measure (AddCircle (1 : ℝ))} [IsFiniteMeasure μ]
    (hμ : IsSymmetricCircleMeasure μ) {N : ℕ} (hN : 1 ≤ N)
    (hn : ((N + 1 : ℕ) : ℕ∞) ≤ (addCircleToCircleMeasure μ).support.encard)
    (x : AddCircle (1 : ℝ)) :
    circleExtremizer μ N (-x) = circleExtremizer μ N x :=
  (circleExtremizer_props hμ hN hn).2.2.2.2 x

private lemma lift_even_circle_to_sphere {d N : ℕ} (hd : 2 ≤ d)
    {v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1}
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)}
    [IsFiniteMeasure μ] (hμ : IsPolarSphereMeasure v μ)
    {g : AddCircle (1 : ℝ) → ℝ} (hg : g ∈ circleSignUncertaintyClass (spherePolarMeasure v μ) N)
    (hg_ne : g ≠ 0) (hg_even : ∀ t, g (-t) = g t) :
    let f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ :=
      fun x ↦ g (spherePolarAngle v x : AddCircle (1 : ℝ))
    f ∈ sphereSignUncertaintyClass d v μ N ∧ f ≠ 0 ∧
      sphereLastSignChangeRadius v f ≤ 2 * Real.pi * lastSignChangeRadius 0 g ∧
      ∫ x, f x ∂μ = (1 / 2 : ℝ) * ∫ t, g t ∂(spherePolarMeasure v μ) := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let f : sphere (0 : E) 1 → ℝ := fun x ↦ g (spherePolarAngle v x : AddCircle (1 : ℝ))
  obtain ⟨q, hq_deg, hq_eq⟩ := even_real_trigPoly_eq_chebyshev_sum hg.1 hg_even
  let P : ℝ[X] := q.comp (C (1 / 2 : ℝ) * (1 - X))
  have hP_deg : P.natDegree ≤ N := by
    have hlin : (C (1 / 2 : ℝ) * (1 - X)).natDegree ≤ 1 := by compute_degree!
    exact natDegree_comp_le.trans (by nlinarith)
  have hf_poly : SphereHarmonicPoly d N f := by
    have hf_eq : f = fun x : sphere (0 : E) 1 ↦ P.eval ⟪(x : E), (v : E)⟫ := funext fun x ↦ by
      have hhalf : (C (1 / 2 : ℝ) * (1 - X)).eval ⟪(x : E), (v : E)⟫ =
          halfArcToUnitInterval (spherePolarAngle v x) := by
        simp only [eval_mul, eval_C, eval_sub, eval_one, eval_X, halfArcToUnitInterval_def,
          cos_two_pi_mul_spherePolarAngle]; ring
      dsimp only [f, P]; rw [eval_comp, hhalf, hq_eq]
    rw [hf_eq]; exact sphereHarmonicPoly_of_poly_inner v hP_deg
  have hf_int : ∫ x, f x ∂μ = (1 / 2 : ℝ) * ∫ t, g t ∂(spherePolarMeasure v μ) :=
    integral_comp_spherePolarAngle_eq_half hd hμ hg.1.continuous hg_even
  have hf_ne : f ≠ 0 := fun hf0 ↦ hg_ne (funext fun y ↦ by
    have hy_norm : g (‖y‖ : AddCircle (1 : ℝ)) = g y := by
      rcases coe_norm_eq_or_eq_neg y with h | h
      exacts [congrArg g h, (congrArg g h).trans (hg_even _)]
    let x₀ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩
    have hfx0 := congrFun hf0 (sphereLatitudeLift v ‖y‖ x₀)
    dsimp only [f, Pi.zero_apply] at hfx0 ⊢
    rw [spherePolarAngle_sphereLatitudeLift v (norm_nonneg y) (norm_le_half y) x₀] at hfx0
    rw [← hy_norm, hfx0])
  have hf_rad : sphereLastSignChangeRadius v f ≤ 2 * Real.pi * lastSignChangeRadius 0 g := by
    refine sphereLastSignChangeRadius_le_of_lt
      (mul_nonneg (by positivity) (lastSignChangeRadius_nonneg 0 g)) fun x hx ↦ ?_
    have hgeod : sphereGeodesicDist v x = 2 * Real.pi * spherePolarAngle v x := by
      rw [sphereGeodesicDist_def, real_inner_comm, spherePolarAngle_def,
        mul_div_cancel₀ _ (by positivity)]
    have hlt : lastSignChangeRadius 0 g < spherePolarAngle v x := by
      rw [hgeod] at hx; nlinarith [Real.pi_pos]
    have hm := spherePolarAngle_mem_Icc v x
    have hnorm : ‖(spherePolarAngle v x : AddCircle (1 : ℝ))‖ = spherePolarAngle v x := by
      rw [norm_coe_eq_abs_of_abs_le_half (abs_le.mpr ⟨by linarith [hm.1], hm.2⟩),
        abs_of_nonneg hm.1]
    exact nonneg_of_lastSignChangeRadius_lt (isEventuallyNonneg_addCircle g)
      (by simpa [dist_zero_left, hnorm] using hlt)
  exact ⟨mem_sphereSignUncertaintyClass_iff_of_sphere.mpr
    ⟨hf_poly, by rw [hf_int]; linarith [hg.2.2]⟩, hf_ne, hf_rad, hf_int⟩

private lemma exists_poly_inner_of_sphereSymmetrize_harmonic {d N : ℕ} (hd : 2 ≤ d)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ} (hf : SphereHarmonicPoly d N f) :
    ∃ Q : ℝ[X], Q.natDegree ≤ N ∧
      ∀ x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        sphereSymmetrize v f x = Q.eval ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
          (v : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let S := sphere (0 : E) 1
  rcases hf with ⟨Y, hY⟩
  choose P c hP_deg hc_eq using fun k : ℕ ↦ zonalHarmonic_eq_poly_inner hd k v
  let coeff (k : ℕ) : ℝ := ((Y k : C(S, ℝ)) v /
    (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ k) : ℝ)) * c k
  refine ⟨∑ k ∈ Finset.range (N + 1), C (coeff k) * P k,
    natDegree_sum_le_of_forall_le _ _ fun k hk ↦ (natDegree_C_mul_le _ _).trans
      ((hP_deg k).le.trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))), fun x ↦ ?_⟩
  let H := isClosedOrthogonalSubgroup_poleStabilizerSubgroup v
  have : CompactSpace (poleStabilizerSubgroup v) := H.compactSpace
  have : IsProbabilityMeasure H.haarMeasure := H.isProbabilityMeasure_haarMeasure
  have hint_k : ∀ k ∈ Finset.range (N + 1), Integrable
      (fun g : poleStabilizerSubgroup v ↦ (Y k : C(S, ℝ)) (Convex.toHomeomorphSphere g.1 x))
      H.haarMeasure := fun k _ ↦
    ((Y k : C(S, ℝ)).continuous.comp (Convex.continuous_toHomeomorphSphere_prod.comp
      (continuous_subtype_val.prodMk continuous_const))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [sphereSymmetrize_apply]
  simp_rw [hY]
  rw [integral_finsetSum (Finset.range (N + 1)) hint_k, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change sphereSymmetrize v (Y k : C(S, ℝ)) x = _
  rw [sphereSymmetrize_harmonic_eq_zonal hd k v (Y k) x, hc_eq k x, eval_mul, eval_C]
  dsimp only [coeff]; ring

/-- **Theorem 2** (`thm:reduction-to-dimension-one`): for any finite polar measure `μ` on `S^d`
(`d ≥ 2`) with pole `v` and any `N ≥ 1`, `ρ(d, μ, N) = 2π ρ(μ_p, N)`. -/
theorem sphereBestSignRadius_eq_two_pi_mul_circleBestSignRadius {d : ℕ} (hd : 2 ≤ d)
    {v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1}
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)}
    [IsFiniteMeasure μ] (hμ : IsPolarSphereMeasure v μ) {N : ℕ} (_hN : 1 ≤ N) :
    sphereBestSignRadius d v μ N =
      2 * Real.pi * circleBestSignRadius (spherePolarMeasure v μ) N := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let μp := spherePolarMeasure v μ
  have hμp_symm := isSymmetricCircleMeasure_spherePolarMeasure v μ
  refine le_antisymm ?_ ?_
  · rw [← div_le_iff₀' (by positivity : (0 : ℝ) < 2 * Real.pi), le_circleBestSignRadius_iff]
    intro g hg hg_ne
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi), mul_comm]
    rcases eq_or_lt_of_le (lastSignChangeRadius_addCircle_le_half g) with hr_half | hr_lt
    · rw [hr_half, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring]
      exact sphereBestSignRadius_le_pi d v μ N
    · let gEven : AddCircle (1 : ℝ) → ℝ := fun x ↦ (g x + g (-x)) / 2
      have hge_mem := evenPart_mem_circleSignUncertaintyClass hμp_symm hg
      have hge_ne := evenPart_ne_zero_of_lastSignChangeRadius_lt_half hg.1 hg_ne hr_lt
      obtain ⟨hf_mem, hf_ne, hf_rad, _⟩ :=
        lift_even_circle_to_sphere hd hμ hge_mem hge_ne (fun t ↦ by rw [neg_neg, add_comm])
      calc sphereBestSignRadius d v μ N
          ≤ sphereLastSignChangeRadius v _ := sphereBestSignRadius_le hf_mem hf_ne
        _ ≤ 2 * Real.pi * lastSignChangeRadius 0 gEven := hf_rad
        _ ≤ 2 * Real.pi * lastSignChangeRadius 0 g :=
            mul_le_mul_of_nonneg_left (lastSignChangeRadius_evenPart_le g) (by positivity)
  · rw [le_sphereBestSignRadius_iff]
    intro f hf hf_ne
    rcases eq_or_lt_of_le (sphereLastSignChangeRadius_le_pi v f) with hr_pi | hr_lt
    · rw [hr_pi]; nlinarith [circleBestSignRadius_le_half μp N, Real.pi_pos]
    · have hsymm := sphereSymmetrize_mem_and_radius_le hd hμ hf.1 hf.2.2
      have hft_ne : sphereSymmetrize v f ≠ 0 := fun h0 ↦
        hf_ne (eq_zero_of_sphereSymmetrize_eq_zero hd hf.1 hr_lt h0)
      obtain ⟨Q, hQ_deg, hQ_eq⟩ := exists_poly_inner_of_sphereSymmetrize_harmonic hd v hf.1
      let g : AddCircle (1 : ℝ) → ℝ := fun t ↦
        (Q.comp (1 - 2 * X)).eval (halfArcToUnitInterval ‖t‖)
      have hg_even : ∀ t, g (-t) = g t := fun t ↦ by simp [g]
      have hg_trig : IsRealTrigPoly N g := by
        refine (isRealTrigPoly_comp_halfArcToUnitInterval (Q.comp (1 - 2 * X))).mono ?_
        have h12 : (1 - 2 * X : ℝ[X]).natDegree ≤ 1 := by compute_degree!
        exact natDegree_comp_le.trans (by nlinarith)
      have hg_lift : ∀ x : sphere (0 : E) 1,
          g (spherePolarAngle v x : AddCircle (1 : ℝ)) = sphereSymmetrize v f x := fun x ↦ by
        dsimp only [g]; rw [halfArcToUnitInterval_norm_eq, eval_comp, hQ_eq x]; congr 1
        simp only [eval_sub, eval_one, eval_mul, eval_ofNat, eval_X, halfArcToUnitInterval_def,
          cos_two_pi_mul_spherePolarAngle]; ring
      have hg_ne : g ≠ 0 := fun hg0 ↦ hft_ne (funext fun x ↦ by
        rw [← hg_lift x, hg0, Pi.zero_apply, Pi.zero_apply])
      have hg_int : ∫ t, g t ∂μp ≤ 0 := by
        have hbr := integral_comp_spherePolarAngle_eq_half hd hμ hg_trig.continuous hg_even
        rw [show (fun x ↦ g (spherePolarAngle v x : AddCircle (1 : ℝ))) = sphereSymmetrize v f
          from funext hg_lift] at hbr
        linarith [hsymm.2.2.2]
      have hg_rad : 2 * Real.pi * lastSignChangeRadius 0 g ≤
          sphereLastSignChangeRadius v (sphereSymmetrize v f) := by
        rw [← le_div_iff₀' (by positivity : (0 : ℝ) < 2 * Real.pi)]
        refine lastSignChangeRadius_le_of_lt
          (div_nonneg (sphereLastSignChangeRadius_nonneg v _) (by positivity)) fun t ht ↦ ?_
        rw [dist_zero_left] at ht
        have hge : g t = g (‖t‖ : AddCircle (1 : ℝ)) := by
          rcases coe_norm_eq_or_eq_neg t with h | h
          exacts [(congrArg g h).symm, (hg_even t).symm.trans (congrArg g h.symm)]
        let x₀ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
          ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩
        have hx_ang := spherePolarAngle_sphereLatitudeLift v (norm_nonneg t) (norm_le_half t) x₀
        have hx_dist : sphereLastSignChangeRadius v (sphereSymmetrize v f) <
            sphereGeodesicDist v (sphereLatitudeLift v ‖t‖ x₀) := by
          rw [sphereGeodesicDist_def, real_inner_comm, inner_sphereLatitudeLift_pole,
            Real.arccos_cos (by positivity) (by nlinarith [Real.pi_pos, norm_le_half t])]
          exact (div_lt_iff₀' (by positivity : (0 : ℝ) < 2 * Real.pi)).mp ht
        rw [hge, ← hx_ang, hg_lift _]
        exact nonneg_of_sphereLastSignChangeRadius_lt hx_dist
      calc 2 * Real.pi * circleBestSignRadius μp N
          ≤ 2 * Real.pi * lastSignChangeRadius 0 g :=
              mul_le_mul_of_nonneg_left
                (circleBestSignRadius_le ⟨hg_trig, isEventuallyNonneg_addCircle _, hg_int⟩ hg_ne)
                (by positivity)
        _ ≤ sphereLastSignChangeRadius v (sphereSymmetrize v f) := hg_rad
        _ ≤ sphereLastSignChangeRadius v f := hsymm.2.2.1

private lemma sphereExtremizer_props {d : ℕ} (hd : 2 ≤ d)
    {v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1}
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)}
    [IsFiniteMeasure μ] (hμ : IsPolarSphereMeasure v μ) {N : ℕ} (hN : 1 ≤ N)
    (hn : ((N + 1 : ℕ) : ℕ∞) ≤ (addCircleToCircleMeasure (spherePolarMeasure v μ)).support.encard) :
    sphereExtremizer v μ N ∈ sphereSignUncertaintyClass d v μ N ∧
      sphereExtremizer v μ N ≠ 0 ∧
      sphereLastSignChangeRadius v (sphereExtremizer v μ N) = sphereBestSignRadius d v μ N ∧
      ∫ x, sphereExtremizer v μ N x ∂μ = 0 := by
  have hsymm := isSymmetricCircleMeasure_spherePolarMeasure v μ
  obtain ⟨hg_mem, hg_ne, hg_rad, hg_int, hg_even⟩ := circleExtremizer_props hsymm hN hn
  obtain ⟨hf_mem, hf_ne, hf_rad, hf_int⟩ := lift_even_circle_to_sphere hd hμ hg_mem hg_ne hg_even
  have hfun : sphereExtremizer v μ N =
      fun x ↦ circleExtremizer (spherePolarMeasure v μ) N
        (spherePolarAngle v x : AddCircle (1 : ℝ)) := funext (sphereExtremizer_def v μ N)
  rw [← hfun] at hf_mem hf_ne hf_rad hf_int
  have hbest : sphereBestSignRadius d v μ N =
      2 * Real.pi * lastSignChangeRadius 0 (circleExtremizer (spherePolarMeasure v μ) N) := by
    rw [sphereBestSignRadius_eq_two_pi_mul_circleBestSignRadius hd hμ hN,
      circleBestSignRadius_eq_circleFirstZeroRadius hsymm hN hn, hg_rad]
  refine ⟨hf_mem, hf_ne, le_antisymm (hf_rad.trans_eq hbest.symm)
    (sphereBestSignRadius_le hf_mem hf_ne), by rw [hf_int, hg_int, mul_zero]⟩

/-- **Theorem 2 (extremizer)** (`thm:reduction-to-dimension-one`): when `#supp(μ_p) ≥ N + 1`
(`d ≥ 2`, `N ≥ 1`), `sphereExtremizer v μ N` lies in `𝒯(d, μ, N)`, is nonzero, and attains
`sphereBestSignRadius d v μ N`. -/
theorem sphereExtremizer_mem_and_attains {d : ℕ} (hd : 2 ≤ d)
    {v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1}
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)}
    [IsFiniteMeasure μ] (hμ : IsPolarSphereMeasure v μ) {N : ℕ} (hN : 1 ≤ N)
    (hn : ((N + 1 : ℕ) : ℕ∞) ≤ (addCircleToCircleMeasure (spherePolarMeasure v μ)).support.encard) :
    sphereExtremizer v μ N ∈ sphereSignUncertaintyClass d v μ N ∧
      sphereExtremizer v μ N ≠ 0 ∧
      sphereLastSignChangeRadius v (sphereExtremizer v μ N) = sphereBestSignRadius d v μ N :=
  let h := sphereExtremizer_props hd hμ hN hn
  ⟨h.1, h.2.1, h.2.2.1⟩

end TheoremTwo

/-! ### Beta–Jacobi OPRL identification and Corollary 4 (`cor:uniform-measures-on-spheres`) -/

section CorollaryFour

theorem isUnitIntervalMeasure_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsUnitIntervalMeasure (betaMeasure a b) := by
  have : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  exact isUnitIntervalMeasure_iff.mpr ⟨inferInstance, ae_iff.mp (ae_mem_Icc_betaMeasure a b)⟩

private lemma support_infinite_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (betaMeasure a b).support.Infinite := by
  rw [support_betaMeasure ha hb]; exact Set.Icc_infinite zero_lt_one

theorem muMulOneSubX_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    muMulOneSubX (betaMeasure a b) =
      ENNReal.ofReal (b / (a + b)) • betaMeasure a (b + 1) := by
  rw [muMulOneSubX_def, betaMeasure_eq_withDensity_ofReal, betaMeasure_eq_withDensity_ofReal,
    ← withDensity_mul _ (measurable_betaPDFReal a b).ennreal_ofReal (by fun_prop),
    ← withDensity_smul _ (measurable_betaPDFReal a (b + 1)).ennreal_ofReal]
  congr 1; ext x
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  have hpdf : betaPDFReal a (b + 1) x = (1 - x) * ((a + b) / b) * betaPDFReal a b x := by
    rw [← betaPDFReal_one_sub (b + 1) a x,
      betaPDFReal_add_one_left hb.ne' (by linarith : b + a ≠ 0) (1 - x),
      betaPDFReal_one_sub b a x, add_comm b a]
  by_cases hx : 0 < x ∧ x < 1
  · rw [← ENNReal.ofReal_mul (betaPDFReal_nonneg ha hb x),
      ← ENNReal.ofReal_mul (div_nonneg hb.le (by linarith)), hpdf]
    congr 1; field_simp [(by linarith : a + b ≠ 0), hb.ne']
  · have h0 : betaPDFReal a b x = 0 := by
      unfold betaPDFReal; exact ite_eq_right_iff.mpr fun h ↦ absurd h hx
    have h1 : betaPDFReal a (b + 1) x = 0 := by
      unfold betaPDFReal; exact ite_eq_right_iff.mpr fun h ↦ absurd h hx
    rw [h0, h1, ENNReal.ofReal_zero, zero_mul, mul_zero]

private lemma oprlPsi_smul_ofReal {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) {c : ℝ} (hc : 0 < c) (n : ℕ) :
    oprlPsi (ENNReal.ofReal c • μ) n = oprlPsi μ n := by
  have hμ_smul : IsUnitIntervalMeasure (ENNReal.ofReal c • μ) := by
    have : IsFiniteMeasure μ := hμ.isFiniteMeasure
    refine isUnitIntervalMeasure_iff.mpr ⟨⟨?_⟩, ?_⟩
    · rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
    · rw [smul_apply, hμ.measure_compl_Icc_eq_zero, smul_zero]
  refine (oprlPsi_unique hμ_smul (by rwa [Measure.support_smul_measure _ _
      (ENNReal.ofReal_pos.mpr hc).ne']) (oprlPsi_monic μ n) (degree_oprlPsi μ n)
    fun Q hQ ↦ ?_).symm
  rw [polyInner_def, integral_smul_measure, ENNReal.toReal_ofReal hc.le, smul_eq_mul,
    ← polyInner_def, oprlPsi_orthog hμ hsupp n hQ, mul_zero]

private lemma oprlSmallestZero_smul_ofReal {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) {c : ℝ} (hc : 0 < c) (n : ℕ) :
    oprlSmallestZero (ENNReal.ofReal c • μ) n = oprlSmallestZero μ n := by
  by_cases hn : 0 < n
  · rw [oprlSmallestZero_def, oprlSmallestZero_def, dite_eq_left hn, dite_eq_left hn,
      oprlZero_def, oprlZero_def, oprlPsi_smul_ofReal hμ hsupp hc]
  · rw [oprlSmallestZero_def, oprlSmallestZero_def, dite_eq_right hn, dite_eq_right hn]

private lemma jacobi_comp_ne_zero {α : ℝ} (hα : -1 < α) (β : ℝ) (n : ℕ) :
    (jacobiPoly ℝ α β n).comp (1 - 2 * X) ≠ 0 := fun h0 ↦ by
  have hev := congrArg (eval 0) h0
  simp only [eval_comp, eval_sub, eval_one, eval_mul, eval_ofNat, eval_X, mul_zero, sub_zero,
    eval_zero] at hev
  exact (eval_one_jacobiPoly_pos hα β n).ne' hev

private lemma oprlPsi_betaMeasure_eq {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    let P := (jacobiPoly ℝ α β n).comp (1 - 2 * X)
    oprlPsi (betaMeasure (α + 1) (β + 1)) n = C P.leadingCoeff⁻¹ * P := by
  intro P
  have hα1 : 0 < α + 1 := by linarith
  have hβ1 : 0 < β + 1 := by linarith
  have h12_deg : (1 - 2 * X : ℝ[X]).natDegree = 1 := by compute_degree!
  have hP_deg : P.natDegree = n := by
    dsimp only [P]
    rw [natDegree_comp, natDegree_jacobiPoly_of_gt_neg_one hα hβ n, h12_deg, mul_one]
  have hP_ne : P ≠ 0 := jacobi_comp_ne_zero hα β n
  let M : ℝ[X] := C P.leadingCoeff⁻¹ * P
  have hM_mon : M.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hP_ne)]
  have hM_deg : M.degree = (n : WithBot ℕ) := by
    rw [degree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hP_ne)),
      degree_eq_natDegree hP_ne, hP_deg]
  refine (oprlPsi_unique (isUnitIntervalMeasure_betaMeasure hα1 hβ1)
    (support_infinite_betaMeasure hα1 hβ1) hM_mon hM_deg fun Q hQ ↦ ?_).symm
  rw [polyInner_def, integral_betaMeasure_eq_one_div_beta_smul hα1 hβ1]
  let Q₀ : ℝ[X] := Q.comp (C (1 / 2 : ℝ) * (1 - X))
  have hQ₀_deg : Q₀.degree < (n : WithBot ℕ) := by
    by_cases hQ0 : Q = 0
    · simp [Q₀, hQ0]
    · have hnd : Q.natDegree < n := by rwa [natDegree_lt_iff_degree_lt hQ0]
      have h12' : (C (1 / 2 : ℝ) * (1 - X)).natDegree ≤ 1 := by compute_degree!
      exact degree_le_natDegree.trans_lt
        (WithBot.coe_lt_coe.mpr (natDegree_comp_le.trans_lt (by nlinarith)))
  have hjac_int : ∫ u in (-1 : ℝ)..1,
      (1 - u) ^ α * (1 + u) ^ β * (jacobiPoly ℝ α β n).eval u * Q₀.eval u = 0 :=
    Eq.trans (intervalIntegral.integral_congr_ae (ae_of_all _ fun u _ ↦ by ring))
      (integral_jacobiWeight_mul_poly_eq_zero hα hβ n hQ₀_deg)
  have hsub := intervalIntegral.integral_comp_sub_mul
    (f := fun u ↦ (1 - u) ^ α * (1 + u) ^ β * (jacobiPoly ℝ α β n).eval u * Q₀.eval u)
    (a := (0 : ℝ)) (b := 1) (by norm_num : (2 : ℝ) ≠ 0) 1
  rw [mul_one, mul_zero, sub_zero, show (1 : ℝ) - 2 = -1 by norm_num, smul_eq_mul,
    hjac_int, mul_zero] at hsub
  have hIoo_eq : (∫ x in Ioo (0 : ℝ) 1,
      (x ^ ((α + 1) - 1) * (1 - x) ^ ((β + 1) - 1)) • (M.eval x * Q.eval x)) =
      (P.leadingCoeff⁻¹ / 2 ^ (α + β)) * ∫ x in (0 : ℝ)..1,
        (1 - (1 - 2 * x)) ^ α * (1 + (1 - 2 * x)) ^ β *
          (jacobiPoly ℝ α β n).eval (1 - 2 * x) * Q₀.eval (1 - 2 * x) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx ↦ ?_)
    rw [Set.uIoc_of_le zero_le_one] at hx
    have hpow1 : (1 - (1 - 2 * x)) ^ α = 2 ^ α * x ^ α := by
      rw [show (1 : ℝ) - (1 - 2 * x) = 2 * x by ring, Real.mul_rpow (by norm_num) hx.1.le]
    have hpow2 : (1 + (1 - 2 * x)) ^ β = 2 ^ β * (1 - x) ^ β := by
      rw [show (1 : ℝ) + (1 - 2 * x) = 2 * (1 - x) by ring,
        Real.mul_rpow (by norm_num) (sub_nonneg.mpr hx.2)]
    have hQev : Q₀.eval (1 - 2 * x) = Q.eval x := by
      dsimp only [Q₀]; rw [eval_comp, eval_mul, eval_C, eval_sub, eval_one, eval_X]; congr 1; ring
    have hMev : M.eval x = P.leadingCoeff⁻¹ * (jacobiPoly ℝ α β n).eval (1 - 2 * x) := by
      dsimp only [M, P]; rw [eval_mul, eval_C, eval_comp, eval_sub, eval_one, eval_mul, eval_ofNat,
        eval_X]
    simp only [smul_eq_mul, add_sub_cancel_right]
    rw [hpow1, hpow2, hQev, hMev, Real.rpow_add two_pos α β]; field_simp
  rw [smul_eq_mul, hIoo_eq, hsub, mul_zero, mul_zero]

theorem oprlSmallestZero_betaMeasure_eq {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {n : ℕ} (hn : 1 ≤ n) :
    oprlSmallestZero (betaMeasure (α + 1) (β + 1)) n =
      (1 - jacobiLargestZero α β n) / 2 := by
  have hα1 : 0 < α + 1 := by linarith
  have hβ1 : 0 < β + 1 := by linarith
  have hμ := isUnitIntervalMeasure_betaMeasure hα1 hβ1
  have hsupp := support_infinite_betaMeasure hα1 hβ1
  let μB := betaMeasure (α + 1) (β + 1)
  have hlc_ne : ((jacobiPoly ℝ α β n).comp (1 - 2 * X)).leadingCoeff⁻¹ ≠ 0 :=
    inv_ne_zero (leadingCoeff_ne_zero.mpr (jacobi_comp_ne_zero hα β n))
  have hψ := oprlPsi_betaMeasure_eq hα hβ n
  have hr₀_root : (oprlPsi μB n).eval ((1 - jacobiLargestZero α β n) / 2) = 0 := by
    rw [hψ, eval_mul, eval_C, eval_comp, eval_sub, eval_one, eval_mul, eval_ofNat, eval_X,
      show 1 - 2 * ((1 - jacobiLargestZero α β n) / 2) = jacobiLargestZero α β n by ring,
      eval_jacobiLargestZero hα hβ hn, mul_zero]
  refine le_antisymm ?_ ?_
  · obtain ⟨k, hk⟩ := (mem_roots_oprlPsi_iff_exists_oprlZero hμ hsupp).mp
      ((mem_roots (oprlPsi_ne_zero μB n)).mpr hr₀_root)
    exact (oprlSmallestZero_le_oprlZero hμ hsupp k).trans_eq hk
  · have hx := eval_oprlSmallestZero hμ hsupp hn
    rw [hψ, eval_mul, eval_C, mul_eq_zero, or_iff_right_of_imp (fun h ↦ absurd h hlc_ne),
      eval_comp, eval_sub, eval_one, eval_mul, eval_ofNat, eval_X] at hx
    obtain ⟨k, hk⟩ := (mem_roots_jacobiPoly_iff_exists_jacobiZero hα hβ).mp
      ((mem_roots (jacobiPoly_ne_zero_of_gt_neg_one hα β n)).mpr hx)
    linarith [jacobiZero_le_jacobiLargestZero hα hβ k]

private lemma measurable_halfArcToUnitInterval : Measurable halfArcToUnitInterval := by
  rw [show halfArcToUnitInterval = fun t ↦ (1 - Real.cos (2 * Real.pi * t)) / 2 from
    funext halfArcToUnitInterval_def]
  fun_prop

theorem spherePolarUpperHalf_uniformSphereMeasure_map {d : ℕ} (hd : 2 ≤ d)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    (spherePolarUpperHalf v (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))).map
        halfArcToUnitInterval =
      betaMeasure (((d : ℝ) - 2) / 2 + 1) (((d : ℝ) - 2) / 2 + 1) := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  have hdim : 2 ≤ Module.finrank ℝ E := by rw [finrank_euclideanSpace_fin]; omega
  have halpha : (((Module.finrank ℝ E : ℝ) - 1) / 2) = ((d : ℝ) - 2) / 2 + 1 := by
    rw [finrank_euclideanSpace_fin]; push_cast; ring
  have hmap := congrArg (Measure.map fun y : ℝ ↦ (1 - y) / 2)
    (TauCeti.Probability.map_inner_uniformSphereMeasure hdim (v : E))
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)] at hmap
  dsimp only [Function.comp_def] at hmap
  have hcomp_lhs : (fun u : sphere (0 : E) 1 ↦ (1 - ⟪(v : E), (u : E)⟫) / 2) =
      halfArcToUnitInterval ∘ spherePolarAngle v := funext fun u ↦ by
    simp only [Function.comp_apply, halfArcToUnitInterval_def, cos_two_pi_mul_spherePolarAngle,
      real_inner_comm]
  have hcomp_rhs : (fun x : ℝ ↦ (1 - ‖(v : E)‖ * (-1 + 2 * x)) / 2) = fun x ↦ 1 - x :=
    funext fun x ↦ by rw [norm_eq_of_mem_sphere v]; ring
  change ((uniformSphereMeasure E).map (spherePolarAngle v)).map halfArcToUnitInterval = _
  rw [Measure.map_map measurable_halfArcToUnitInterval (measurable_spherePolarAngle v),
    ← hcomp_lhs, hmap, hcomp_rhs, halpha, TauCeti.Probability.betaMeasure_map_one_sub]

theorem circleUpperHalfMeasure_spherePolarMeasure_uniformSphereMeasure {d : ℕ} (hd : 2 ≤ d)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    circleUpperHalfMeasure
        (spherePolarMeasure v (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) =
      (betaMeasure (((d : ℝ) - 2) / 2 + 1) (((d : ℝ) - 2) / 2 + 1)).map
        unitIntervalToHalfArc := by
  let σ := uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))
  have hm_unit : Measurable unitIntervalToHalfArc := by
    rw [show unitIntervalToHalfArc = fun x ↦ (1 / (2 * Real.pi)) * Real.arccos (1 - 2 * x) from
      funext unitIntervalToHalfArc_def]
    fun_prop
  have hcomp := congrArg (Measure.map unitIntervalToHalfArc)
    (spherePolarUpperHalf_uniformSphereMeasure_map hd v)
  rw [Measure.map_map hm_unit measurable_halfArcToUnitInterval] at hcomp
  have hae : (unitIntervalToHalfArc ∘ halfArcToUnitInterval) =ᵐ[spherePolarUpperHalf v σ] id := by
    filter_upwards [ae_iff.mpr (spherePolarUpperHalf_compl_Icc v σ)] with t ht
    exact unitIntervalToHalfArc_halfArcToUnitInterval ht
  rw [Measure.map_congr hae, Measure.map_id] at hcomp
  rw [circleUpperHalfMeasure_spherePolarMeasure, hcomp]

theorem spherePolarMeasure_uniformSphereMeasure_support_infinite {d : ℕ} (hd : 2 ≤ d)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    (addCircleToCircleMeasure (spherePolarMeasure v
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))).support.Infinite := by
  rw [addCircleToCircleMeasure_support_infinite_iff]
  let σ := uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))
  let μp := spherePolarMeasure v σ
  let α : ℝ := ((d : ℝ) - 2) / 2
  have hα1 : 0 < α + 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp only [α]; linarith
  intro hfin
  let T : Set ℝ := halfArcToUnitInterval '' (norm '' μp.support)
  have hT_fin : T.Finite := (hfin.image norm).image halfArcToUnitInterval
  obtain ⟨y, hy_Ioo, hy_not⟩ := ((Set.Ioo_infinite zero_lt_one).sdiff hT_fin).nonempty
  have hy_supp : y ∈ (betaMeasure (α + 1) (α + 1)).support := by
    rw [support_betaMeasure hα1 hα1]; exact ⟨hy_Ioo.1.le, hy_Ioo.2.le⟩
  have hpos : 0 < betaMeasure (α + 1) (α + 1) Tᶜ :=
    (Measure.mem_support_iff_forall y).mp hy_supp Tᶜ
      (hT_fin.isClosed.isOpen_compl.mem_nhds hy_not)
  have hupper_zero : spherePolarUpperHalf v σ (halfArcToUnitInterval ⁻¹' Tᶜ) = 0 := by
    have hpre : norm ⁻¹' (halfArcToUnitInterval ⁻¹' Tᶜ) ⊆ μp.supportᶜ := fun x hx hxF ↦
      hx (Set.mem_image_of_mem _ (Set.mem_image_of_mem _ hxF))
    rw [← circleUpperHalfMeasure_spherePolarMeasure v σ,
      (isSymmetricCircleMeasure_spherePolarMeasure v σ).circleUpperHalfMeasure_eq,
      smul_apply, smul_eq_mul, Measure.map_apply continuous_norm.measurable
        (hT_fin.measurableSet.compl.preimage measurable_halfArcToUnitInterval),
      measure_mono_null hpre (Measure.measure_compl_support (μ := μp)), mul_zero]
  rw [← spherePolarUpperHalf_uniformSphereMeasure_map hd v,
    Measure.map_apply measurable_halfArcToUnitInterval hT_fin.measurableSet.compl,
    hupper_zero] at hpos
  exact lt_irrefl 0 hpos

private lemma neg_one_lt_sub_two_div_two {d : ℕ} (hd : 2 ≤ d) : -1 < ((d : ℝ) - 2) / 2 := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

private lemma two_pi_mul_circleBestSignRadius_eq_arccos {d N : ℕ} (hd : 2 ≤ d)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) {t₀ : ℝ}
    (hpoly : polyBestSignRadius
        (betaMeasure (((d : ℝ) - 2) / 2 + 1) (((d : ℝ) - 2) / 2 + 1)) N = (1 - t₀) / 2) :
    2 * Real.pi * circleBestSignRadius (spherePolarMeasure v
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) N =
      Real.arccos t₀ := by
  let σ := uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))
  have hα1 : 0 < ((d : ℝ) - 2) / 2 + 1 := by linarith [neg_one_lt_sub_two_div_two hd]
  have hred := polyBestSignRadius_eq_halfArcToUnitInterval_circleBestSignRadius
    (isUnitIntervalMeasure_betaMeasure hα1 hα1) (isSymmetricCircleMeasure_spherePolarMeasure v σ)
    (circleUpperHalfMeasure_spherePolarMeasure_uniformSphereMeasure hd v) N
  rw [hpoly] at hred
  rw [show t₀ = Real.cos (2 * Real.pi * circleBestSignRadius (spherePolarMeasure v σ) N) by
      linarith,
    Real.arccos_cos (mul_nonneg (by positivity) (circleBestSignRadius_nonneg _ _))
      (by nlinarith [Real.pi_pos, circleBestSignRadius_le_half (spherePolarMeasure v σ) N])]

/-- **Corollary 4, part (i)** (`cor:uniform-measures-on-spheres`): for `d ≥ 2`, `n ≥ 1`, and
`α = (d - 2) / 2`, `ρ(d, σ_d, 2n - 1) = 2π ρ(μ_{d-1}, 2n - 1) = arccos(x_{n, n})`, where `x_{n, n}`
is the largest zero of `P_n^{(α, α)}`. -/
theorem sphereBestSignRadius_uniformSphereMeasure_two_mul_sub_one {d n : ℕ} (hd : 2 ≤ d)
    (hn : 1 ≤ n) (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    let α : ℝ := ((d : ℝ) - 2) / 2
    let σ := uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))
    sphereBestSignRadius d v σ (2 * n - 1) =
        2 * Real.pi * circleBestSignRadius (spherePolarMeasure v σ) (2 * n - 1) ∧
      sphereBestSignRadius d v σ (2 * n - 1) = Real.arccos (jacobiLargestZero α α n) := by
  intro α σ
  have hα : -1 < α := neg_one_lt_sub_two_div_two hd
  have hα1 : 0 < α + 1 := by linarith
  have h1 := sphereBestSignRadius_eq_two_pi_mul_circleBestSignRadius hd
    (isPolarSphereMeasure_uniformSphereMeasure v) (μ := σ) (by omega : 1 ≤ 2 * n - 1)
  have hpoly := (polyBestSignRadius_two_mul_sub_one (isUnitIntervalMeasure_betaMeasure hα1 hα1)
    (support_infinite_betaMeasure hα1 hα1) hn).1
  rw [oprlSmallestZero_betaMeasure_eq hα hα hn] at hpoly
  exact ⟨h1, h1.trans (two_pi_mul_circleBestSignRadius_eq_arccos hd v hpoly)⟩

/-- **Corollary 4, part (ii)** (`cor:uniform-measures-on-spheres`): for `d ≥ 2`, `n ≥ 1`, and
`α = (d - 2) / 2`, `ρ(d, σ_d, 2n) = 2π ρ(μ_{d-1}, 2n) = arccos(ξ_{n, n})`, where `ξ_{n, n}`
is the largest zero of `P_n^{(α, α + 1)}`. -/
theorem sphereBestSignRadius_uniformSphereMeasure_two_mul {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    let α : ℝ := ((d : ℝ) - 2) / 2
    let σ := uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))
    sphereBestSignRadius d v σ (2 * n) =
        2 * Real.pi * circleBestSignRadius (spherePolarMeasure v σ) (2 * n) ∧
      sphereBestSignRadius d v σ (2 * n) = Real.arccos (jacobiLargestZero α (α + 1) n) := by
  intro α σ
  have hα : -1 < α := neg_one_lt_sub_two_div_two hd
  have hα1 : 0 < α + 1 := by linarith
  have hα2 : 0 < (α + 1) + 1 := by linarith
  have h1 := sphereBestSignRadius_eq_two_pi_mul_circleBestSignRadius hd
    (isPolarSphereMeasure_uniformSphereMeasure v) (μ := σ) (by omega : 1 ≤ 2 * n)
  have hpoly := (polyBestSignRadius_two_mul (isUnitIntervalMeasure_betaMeasure hα1 hα1)
    (support_infinite_betaMeasure hα1 hα1) hn).1
  rw [muMulOneSubX_betaMeasure hα1 hα1,
    oprlSmallestZero_smul_ofReal (isUnitIntervalMeasure_betaMeasure hα1 hα2)
      (support_infinite_betaMeasure hα1 hα2) (div_pos hα1 (by linarith)),
    oprlSmallestZero_betaMeasure_eq hα (by linarith : -1 < α + 1) hn] at hpoly
  exact ⟨h1, h1.trans (two_pi_mul_circleBestSignRadius_eq_arccos hd v hpoly)⟩

end CorollaryFour

/-! ### Yudin's problem, harmonic mean value theorem, and Corollary 5 -/

section CorollaryFive

/-- Class of nonzero harmonic polynomials `p : ℝ[X₀, ..., X_d]` of total degree at most `k`
with `p(0) = 0` that do not vanish identically on `S^d`. -/
def yudinPositivityClass (d k : ℕ) : Set (MvPolynomial (Fin (d + 1)) ℝ) :=
  {p | p.totalDegree ≤ k ∧ MvPolynomial.laplacian p = 0 ∧ MvPolynomial.eval 0 p = 0 ∧
    MvPolynomial.sphereEval p ≠ 0}

theorem yudinPositivityClass_def (d k : ℕ) :
    yudinPositivityClass d k =
      {p | p.totalDegree ≤ k ∧ MvPolynomial.laplacian p = 0 ∧ MvPolynomial.eval 0 p = 0 ∧
        MvPolynomial.sphereEval p ≠ 0} := by
  unfold yudinPositivityClass; rfl

theorem mem_yudinPositivityClass_iff {d k : ℕ} {p : MvPolynomial (Fin (d + 1)) ℝ} :
    p ∈ yudinPositivityClass d k ↔
      p.totalDegree ≤ k ∧ MvPolynomial.laplacian p = 0 ∧ MvPolynomial.eval 0 p = 0 ∧
        MvPolynomial.sphereEval p ≠ 0 := by
  rw [yudinPositivityClass_def]; rfl

/-- Yudin's extremal constant `τ_k(d)` for the measure of `{x ∈ S^d | p(x) > 0}`. -/
def yudinPositivityInfimum (d k : ℕ) : ℝ :=
  sInf ((fun p ↦ (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))
    {x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 |
      0 < MvPolynomial.sphereEval p x}).toReal) '' yudinPositivityClass d k)

theorem yudinPositivityInfimum_def (d k : ℕ) :
    yudinPositivityInfimum d k =
      sInf ((fun p ↦ (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))
        {x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 |
          0 < MvPolynomial.sphereEval p x}).toReal) '' yudinPositivityClass d k) := by
  unfold yudinPositivityInfimum; rfl

private lemma coeff_zero_eq_eval_zero {σ : Type*} (p : MvPolynomial σ ℝ) :
    p.coeff 0 = MvPolynomial.eval 0 p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [MvPolynomial.coeff_monomial, MvPolynomial.eval_monomial]
    by_cases hs : s = 0
    · subst hs; simp
    · obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hs
      have him : i ∈ s.support := Finsupp.mem_support_iff.mpr (by simpa using hi)
      rw [ite_eq_right fun h ↦ absurd h hs, Finsupp.prod,
        Finset.prod_eq_zero him (zero_pow (Finsupp.mem_support_iff.mp him)), mul_zero]
  | add q₁ q₂ h₁ h₂ => simp [h₁, h₂]

/-- **Harmonic Mean Value Theorem on `S^d`**: for any harmonic polynomial `p` on `ℝ^{d+1}`,
`∫_{S^d} p(x) dσ_d(x) = p(0)`. -/
theorem integral_sphereEval_eq_eval_zero_of_laplacian_eq_zero {d : ℕ}
    {p : MvPolynomial (Fin (d + 1)) ℝ} (hp : MvPolynomial.laplacian p = 0) :
    ∫ x, MvPolynomial.sphereEval p x ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) =
      MvPolynomial.eval 0 p := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let S := sphere (0 : E) 1
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ 1)
  have hsum := p.sum_homogeneousComponent
  have hcomp_harm : ∀ m : ℕ,
      p.homogeneousComponent m ∈ MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m := by
    intro m
    refine MvPolynomial.mem_harmonicSubmodule_iff.mpr ⟨p.homogeneousComponent_isHomogeneous m, ?_⟩
    rcases le_or_gt m 1 with hm | hm
    · exact (p.homogeneousComponent_isHomogeneous m).laplacian_eq_zero_of_le_one hm
    · ext s
      rw [show (0 : MvPolynomial (Fin (d + 1)) ℝ).coeff s = 0 from by simp]
      by_cases hs : s.degree = m - 2
      · have h0 : (MvPolynomial.laplacian (∑ j ∈ Finset.range (p.totalDegree + 1),
            p.homogeneousComponent j)).coeff s = 0 := by simp [hsum, hp]
        rw [map_sum, MvPolynomial.coeff_sum] at h0
        rcases le_or_gt m p.totalDegree with hle | hgt
        · rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))] at h0
          have hother : ∑ j ∈ (Finset.range (p.totalDegree + 1)).erase m,
              (MvPolynomial.laplacian (p.homogeneousComponent j)).coeff s = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              have hj_ne := Finset.ne_of_mem_erase hj
              rcases le_or_gt j 1 with hj1 | hj1
              · rw [(p.homogeneousComponent_isHomogeneous j).laplacian_eq_zero_of_le_one hj1]; simp
              · exact (p.homogeneousComponent_isHomogeneous j).laplacian.coeff_eq_zero (by omega)
          rwa [hother, add_zero] at h0
        · rw [MvPolynomial.homogeneousComponent_eq_zero _ _ hgt, map_zero]; simp
      · exact (p.homogeneousComponent_isHomogeneous m).laplacian.coeff_eq_zero hs
  have hdecomp : (fun x : S ↦ MvPolynomial.sphereEval p x) =
      fun x ↦ ∑ m ∈ Finset.range (p.totalDegree + 1),
        MvPolynomial.sphereEval (p.homogeneousComponent m) x := funext fun x ↦ by
    conv_lhs => rw [← hsum]
    rw [MvPolynomial.sphereEval_apply, map_sum]
    exact Finset.sum_congr rfl fun m _ ↦ (MvPolynomial.sphereEval_apply _ x).symm
  have hint_m : ∀ m ∈ Finset.range (p.totalDegree + 1),
      Integrable (fun x : S ↦ MvPolynomial.sphereEval (p.homogeneousComponent m) x)
        (uniformSphereMeasure E) := fun m _ ↦
    (MvPolynomial.sphereEval (p.homogeneousComponent m)).continuous.integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [hdecomp, integral_finsetSum (Finset.range (p.totalDegree + 1)) hint_m,
    ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.zero_lt_succ p.totalDegree))]
  have h0_term : ∫ x : S, MvPolynomial.sphereEval (p.homogeneousComponent 0) x
      ∂uniformSphereMeasure E = MvPolynomial.eval 0 p := by
    rw [show (fun x : S ↦ MvPolynomial.sphereEval (p.homogeneousComponent 0) x) =
        fun _ ↦ MvPolynomial.eval 0 p from funext fun x ↦ by
          rw [MvPolynomial.homogeneousComponent_zero, coeff_zero_eq_eval_zero,
            MvPolynomial.sphereEval_apply, MvPolynomial.eval_C],
      integral_const, probReal_univ, one_smul]
  have hpos_terms : ∑ m ∈ (Finset.range (p.totalDegree + 1)).erase 0,
      ∫ x : S, MvPolynomial.sphereEval (p.homogeneousComponent m) x
        ∂uniformSphereMeasure E = 0 := Finset.sum_eq_zero fun m hm ↦ by
    have h1 : (1 : MvPolynomial (Fin (d + 1)) ℝ) ∈
        MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ 0 :=
      MvPolynomial.mem_harmonicSubmodule_iff.mpr
        ⟨MvPolynomial.isHomogeneous_one _ _, by simpa using MvPolynomial.laplacian_C (1 : ℝ)⟩
    simpa [MvPolynomial.sphereEval_apply] using
      MvPolynomial.integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne
        (hcomp_harm m) h1 (Finset.ne_of_mem_erase hm)
  rw [h0_term, hpos_terms, add_zero]

theorem yudinPositivityInfimum_nonneg (d k : ℕ) : 0 ≤ yudinPositivityInfimum d k :=
  Real.sInf_nonneg (by rintro _ ⟨p, _, rfl⟩; exact ENNReal.toReal_nonneg)

theorem mem_yudinPositivityClass_X_zero {d k : ℕ} (hk : 1 ≤ k) :
    (MvPolynomial.X 0 : MvPolynomial (Fin (d + 1)) ℝ) ∈ yudinPositivityClass d k := by
  rw [mem_yudinPositivityClass_iff]
  refine ⟨(MvPolynomial.totalDegree_X (R := ℝ) (0 : Fin (d + 1))).trans_le hk,
    MvPolynomial.laplacian_X 0, MvPolynomial.eval_X 0, fun h0 ↦ ?_⟩
  let u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hev := congrArg (fun φ ↦ φ u) h0
  simp [u, MvPolynomial.sphereEval_apply] at hev

theorem measure_pos_of_mem_yudinPositivityClass {d k : ℕ}
    {p : MvPolynomial (Fin (d + 1)) ℝ} (hp : p ∈ yudinPositivityClass d k) :
    0 < (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))
      {x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 |
        0 < MvPolynomial.sphereEval p x}).toReal := by
  rw [mem_yudinPositivityClass_iff] at hp
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let S := sphere (0 : E) 1
  let σ := uniformSphereMeasure E
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ 1)
  have : σ.IsOpenPosMeasure := MvPolynomial.instIsOpenPosMeasureUniformSphereMeasure
  have hint0 : ∫ x : S, MvPolynomial.sphereEval p x ∂σ = 0 :=
    (integral_sphereEval_eq_eval_zero_of_laplacian_eq_zero hp.2.1).trans hp.2.2.1
  have hpos_ne : {x : S | 0 < MvPolynomial.sphereEval p x}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hle0 : ∀ x : S, MvPolynomial.sphereEval p x ≤ 0 := fun x ↦
      by_contra fun hlt ↦ (Set.eq_empty_iff_forall_notMem.mp hemp x) (not_le.mp hlt)
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : S, MvPolynomial.sphereEval p x₀ < 0 := by
      by_contra hall; push Not at hall
      exact hp.2.2.2 (ContinuousMap.ext fun x ↦ le_antisymm (hle0 x) (hall x))
    have hcont : Continuous (fun x : S ↦ -MvPolynomial.sphereEval p x) :=
      (MvPolynomial.sphereEval p).continuous.neg
    have hpos_int : 0 < ∫ x : S, -MvPolynomial.sphereEval p x ∂σ := by
      rw [integral_pos_iff_support_of_nonneg (fun x ↦ neg_nonneg.mpr (hle0 x))
        (hcont.integrable_of_hasCompactSupport (.of_compactSpace _))]
      exact hcont.isOpen_support.measure_pos σ ⟨x₀, neg_ne_zero.mpr hx₀.ne⟩
    rw [integral_neg, hint0, neg_zero] at hpos_int; exact lt_irrefl 0 hpos_int
  have hmeas_pos : 0 < σ {x : S | 0 < MvPolynomial.sphereEval p x} :=
    (isOpen_lt continuous_const (MvPolynomial.sphereEval p).continuous).measure_pos σ hpos_ne
  exact ENNReal.toReal_pos hmeas_pos.ne' (measure_ne_top _ _)

private lemma yudinPositivityInfimum_le_of_arccos {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (-1 : ℝ) 1)
    (hrad : sphereBestSignRadius d v (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) k =
      Real.arccos t₀) :
    yudinPositivityInfimum d k ≤
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))
        (closedSphericalCap (v : EuclideanSpace ℝ (Fin (d + 1))) t₀)).toReal := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let S := sphere (0 : E) 1
  let σ := uniformSphereMeasure E
  have hn_enc : ((k + 1 : ℕ) : ℕ∞) ≤
      (addCircleToCircleMeasure (spherePolarMeasure v σ)).support.encard := by
    rw [(spherePolarMeasure_uniformSphereMeasure_support_infinite hd v).encard_eq]; exact le_top
  obtain ⟨hf_mem, hf_ne, hf_rad, hf_int⟩ := sphereExtremizer_props hd
    (isPolarSphereMeasure_uniformSphereMeasure v) hk hn_enc
  let f : S → ℝ := sphereExtremizer v σ k
  rcases hf_mem.1 with ⟨Y, hY⟩
  have hp_exists : ∀ m : ℕ, ∃ pm ∈ MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m,
      MvPolynomial.sphereEval pm = -(Y m : C(S, ℝ)) := fun m ↦
    MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp (-(Y m)).2
  choose pm hpm_harm hpm_eq using hp_exists
  let p : MvPolynomial (Fin (d + 1)) ℝ := ∑ m ∈ Finset.range (k + 1), pm m
  have hp_lap : MvPolynomial.laplacian p = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun m _ ↦ (MvPolynomial.mem_harmonicSubmodule_iff.mp (hpm_harm m)).2
  have hp_eval : ∀ x : S, MvPolynomial.sphereEval p x = -f x := fun x ↦ by
    change MvPolynomial.sphereEval (∑ m ∈ Finset.range (k + 1), pm m) x = _
    rw [map_sum, ContinuousMap.sum_apply]
    simp_rw [hpm_eq, ContinuousMap.neg_apply, Finset.sum_neg_distrib]
    exact congrArg Neg.neg (hY x).symm
  have hp_mem : p ∈ yudinPositivityClass d k :=
    mem_yudinPositivityClass_iff.mpr
      ⟨MvPolynomial.totalDegree_finsetSum_le fun m hm ↦
          (MvPolynomial.mem_harmonicSubmodule_iff.mp (hpm_harm m)).1.totalDegree_le.trans
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)),
        hp_lap,
        by rw [← integral_sphereEval_eq_eval_zero_of_laplacian_eq_zero hp_lap,
             show (fun x : S ↦ MvPolynomial.sphereEval p x) = fun x ↦ -f x from funext hp_eval,
             integral_neg, hf_int, neg_zero],
        fun h0 ↦ hf_ne (funext fun x ↦ by
          have hx := congrArg (fun φ : C(S, ℝ) ↦ φ x) h0
          rw [hp_eval x, ContinuousMap.zero_apply, neg_eq_zero] at hx; exact hx)⟩
  have hsub : {x : S | 0 < MvPolynomial.sphereEval p x} ⊆ closedSphericalCap (v : E) t₀ := by
    intro x hx; rw [mem_closedSphericalCap]; by_contra! hlt
    have hinner_mem : ⟪(x : E), (v : E)⟫ ∈ Icc (-1 : ℝ) 1 := by
      rw [mem_Icc, ← abs_le]
      simpa only [norm_eq_of_mem_sphere, mul_one] using abs_real_inner_le_norm (x : E) (v : E)
    have hgeod : sphereLastSignChangeRadius v f < sphereGeodesicDist v x := by
      rw [hf_rad, hrad, sphereGeodesicDist_def, real_inner_comm]
      exact Real.strictAntiOn_arccos hinner_mem ht₀ hlt
    have hnn := nonneg_of_sphereLastSignChangeRadius_lt hgeod
    rw [Set.mem_ofPred_eq, hp_eval x] at hx; linarith
  have hinf_le : yudinPositivityInfimum d k ≤
      (σ {x : S | 0 < MvPolynomial.sphereEval p x}).toReal := by
    rw [yudinPositivityInfimum_def]
    exact csInf_le ⟨0, by rintro _ ⟨q, _, rfl⟩; exact ENNReal.toReal_nonneg⟩ ⟨p, hp_mem, rfl⟩
  exact hinf_le.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub))

/-- **Corollary 5, odd degree** (`cor:yudins-problem`): for `d ≥ 2`, `n ≥ 1`, and `α = (d - 2) / 2`,
`τ_{2n - 1}(d) ≤ σ_d(𝒞(x_{n, n}))` where `x_{n, n}` is the largest zero of `P_n^{(α, α)}`. -/
theorem yudinPositivityInfimum_two_mul_sub_one_le {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    let α : ℝ := ((d : ℝ) - 2) / 2
    yudinPositivityInfimum d (2 * n - 1) ≤
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))
        (closedSphericalCap (v : EuclideanSpace ℝ (Fin (d + 1)))
          (jacobiLargestZero α α n))).toReal := by
  intro α
  have hα : -1 < α := neg_one_lt_sub_two_div_two hd
  have hmem := jacobiLargestZero_mem_Ioo hα hα hn
  exact yudinPositivityInfimum_le_of_arccos hd (by omega) v ⟨hmem.1.le, hmem.2.le⟩
    (sphereBestSignRadius_uniformSphereMeasure_two_mul_sub_one hd hn v).2

/-- **Corollary 5, even degree** (`cor:yudins-problem`): for `d ≥ 2`, `n ≥ 1`, and
`α = (d - 2) / 2`, `τ_{2n}(d) ≤ σ_d(𝒞(ξ_{n, n}))` where `ξ_{n, n}` is the largest zero of
`P_n^{(α, α + 1)}`. -/
theorem yudinPositivityInfimum_two_mul_le {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    let α : ℝ := ((d : ℝ) - 2) / 2
    yudinPositivityInfimum d (2 * n) ≤
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))
        (closedSphericalCap (v : EuclideanSpace ℝ (Fin (d + 1)))
          (jacobiLargestZero α (α + 1) n))).toReal := by
  intro α
  have hα : -1 < α := neg_one_lt_sub_two_div_two hd
  have hmem := jacobiLargestZero_mem_Ioo hα (by linarith : -1 < α + 1) hn
  exact yudinPositivityInfimum_le_of_arccos hd (by omega) v ⟨hmem.1.le, hmem.2.le⟩
    (sphereBestSignRadius_uniformSphereMeasure_two_mul hd hn v).2

end CorollaryFive

end Papers.arxiv_2606_02299
