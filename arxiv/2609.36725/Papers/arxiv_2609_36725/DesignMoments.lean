module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zili Xu, "Arithmetic Nonexistence
   Conditions for Tight Spherical $5$-Designs", arXiv:2609.36725,
   https://arxiv.org/abs/2609.36725. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied.
-/

public import PaperLib.NumericalAnalysis.SphericalDesign.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Geometry.Riemannian.SphereMoments
import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Tight Spherical $5$-Designs, Spherical Moments, and the Delsarte–Goethals–Seidel Reduction

Formalizes the parameter family, tight spherical $5$-designs, spherical moment identities,
antipodality, and the Delsarte–Goethals–Seidel scaled half-design reduction from Sections 1
and 3 (`\label{eq:parameters}`–`\label{eq:S4}`) of Zili Xu, *Arithmetic Nonexistence Conditions
for Tight Spherical $5$-Designs* (`arXiv:2609.36725`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2609.36725».paramD`, `Papers.«arxiv-2609.36725».paramN`:
  the parameter family $d = 2m + 1$ and $n = (2m + 1)^2 - 2$.
* `Papers.«arxiv-2609.36725».IsTightSphericalFiveDesign`:
  injective spherical $5$-design of cardinality $n(n + 1)$ on $S^{n - 1}$.
* `Papers.«arxiv-2609.36725».IsScaledHalfDesign`:
  scaled half-design $X \subset \mathbb{R}^n$ of cardinality $n(n + 1)/2$ with squared norms $d$,
  off-diagonal inner products in $\{1, -1\}$, and quadratic/quartic spherical moment identities.
* `Papers.«arxiv-2609.36725».integral_inner_sq_sphereProbMeasure`,
  `Papers.«arxiv-2609.36725».integral_inner_pow_four_sphereProbMeasure`:
  isotropic quadratic and quartic moments of linear functionals on $S^d$.
* `Papers.«arxiv-2609.36725».exists_isScaledHalfDesign_of_isTightSphericalFiveDesign`:
  existence of a scaled half-design $X$ from any tight spherical $5$-design in dimension
  $n = (2m + 1)^2 - 2$ ($m > 0$).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Metric MvPolynomial Set TauCeti TauCeti.Manifold TauCeti.Probability
open scoped RealInnerProductSpace

namespace Papers.arxiv_2609_36725

/-! ### 1. Parameter Family and Tight Spherical $5$-Designs -/

/-- The odd integer parameter $d = 2m + 1$ associated to $m \in \mathbb{N}$. -/
def paramD (m : ℕ) : ℕ := 2 * m + 1

/-- Definitional unfolding of `paramD`. -/
theorem paramD_def (m : ℕ) : paramD m = 2 * m + 1 := rfl

/-- The ambient dimension parameter $n = (2m + 1)^2 - 2$ associated to $m \in \mathbb{N}$. -/
def paramN (m : ℕ) : ℕ := (2 * m + 1) ^ 2 - 2

/-- Definitional unfolding of `paramN`. -/
theorem paramN_def (m : ℕ) : paramN m = (2 * m + 1) ^ 2 - 2 := rfl

/-- For $m > 0$, $n + 1 = 4m(m + 1)$. -/
theorem paramN_add_one {m : ℕ} (hm : 0 < m) : paramN m + 1 = 4 * m * (m + 1) := by
  unfold paramN
  have h2 : 2 ≤ (2 * m + 1) ^ 2 := by nlinarith
  zify [h2]
  ring

/-- For $m > 0$, $n + 2 = d^2$. -/
theorem paramN_add_two {m : ℕ} (hm : 0 < m) : paramN m + 2 = (paramD m) ^ 2 := by
  unfold paramN paramD
  have h2 : 2 ≤ (2 * m + 1) ^ 2 := by nlinarith
  omega

/-- For $m > 0$, $3 \le d$. -/
theorem three_le_paramD {m : ℕ} (hm : 0 < m) : 3 ≤ paramD m := by
  unfold paramD
  omega

/-- For $m > 0$, $7 \le n$. -/
theorem seven_le_paramN {m : ℕ} (hm : 0 < m) : 7 ≤ paramN m := by
  unfold paramN
  have h9 : 9 ≤ (2 * m + 1) ^ 2 := by nlinarith
  omega

/-- A **tight spherical $5$-design** on $S^{n - 1} \subset \mathbb{R}^n$: an injective family of
$n(n + 1)$ points on $S^{n - 1}$ forming a spherical $5$-design. -/
def IsTightSphericalFiveDesign (n : ℕ)
    (x : Fin (n * (n + 1)) → Quadrature.UnitSphere (n - 1)) : Prop :=
  Function.Injective x ∧ Quadrature.IsSphericalDesign (n - 1) 5 x

/-- Definitional unfolding of `IsTightSphericalFiveDesign`. -/
theorem isTightSphericalFiveDesign_def (n : ℕ)
    (x : Fin (n * (n + 1)) → Quadrature.UnitSphere (n - 1)) :
    IsTightSphericalFiveDesign n x =
      (Function.Injective x ∧ Quadrature.IsSphericalDesign (n - 1) 5 x) := rfl

/-- Equivalence characterization of `IsTightSphericalFiveDesign`. -/
@[simp, grind =]
theorem isTightSphericalFiveDesign_iff (n : ℕ)
    (x : Fin (n * (n + 1)) → Quadrature.UnitSphere (n - 1)) :
    IsTightSphericalFiveDesign n x ↔
      Function.Injective x ∧ Quadrature.IsSphericalDesign (n - 1) 5 x := Iff.rfl

/-- A **scaled half-design** $X \subset \mathbb{R}^n$ of cardinality $n(n + 1)/2$ on the sphere of
squared radius $d = 2m + 1$ with off-diagonal inner products in $\{1, -1\}$ and isotropic
quadratic and quartic moment sums. -/
def IsScaledHalfDesign (m : ℕ)
    (X : Finset (EuclideanSpace ℝ (Fin (paramN m)))) : Prop :=
  X.card = paramN m * (paramN m + 1) / 2 ∧
    (∀ x ∈ X, ⟪x, x⟫ = (paramD m : ℝ)) ∧
    (∀ x ∈ X, ∀ y ∈ X, x ≠ y → ⟪x, y⟫ = 1 ∨ ⟪x, y⟫ = -1) ∧
    (∀ α : EuclideanSpace ℝ (Fin (paramN m)),
      ∑ x ∈ X, ⟪x, α⟫ ^ 2 = 2 * (m : ℝ) * (m + 1) * (paramD m : ℝ) * ⟪α, α⟫) ∧
    (∀ α : EuclideanSpace ℝ (Fin (paramN m)),
      ∑ x ∈ X, ⟪x, α⟫ ^ 4 = 6 * (m : ℝ) * (m + 1) * ⟪α, α⟫ ^ 2)

/-- Definitional unfolding of `IsScaledHalfDesign`. -/
theorem isScaledHalfDesign_def (m : ℕ)
    (X : Finset (EuclideanSpace ℝ (Fin (paramN m)))) :
    IsScaledHalfDesign m X =
      (X.card = paramN m * (paramN m + 1) / 2 ∧
        (∀ x ∈ X, ⟪x, x⟫ = (paramD m : ℝ)) ∧
        (∀ x ∈ X, ∀ y ∈ X, x ≠ y → ⟪x, y⟫ = 1 ∨ ⟪x, y⟫ = -1) ∧
        (∀ α : EuclideanSpace ℝ (Fin (paramN m)),
          ∑ x ∈ X, ⟪x, α⟫ ^ 2 = 2 * (m : ℝ) * (m + 1) * (paramD m : ℝ) * ⟪α, α⟫) ∧
        (∀ α : EuclideanSpace ℝ (Fin (paramN m)),
          ∑ x ∈ X, ⟪x, α⟫ ^ 4 = 6 * (m : ℝ) * (m + 1) * ⟪α, α⟫ ^ 2)) := rfl

/-- Equivalence characterization of `IsScaledHalfDesign`. -/
@[grind =]
theorem isScaledHalfDesign_iff (m : ℕ)
    (X : Finset (EuclideanSpace ℝ (Fin (paramN m)))) :
    IsScaledHalfDesign m X ↔
      X.card = paramN m * (paramN m + 1) / 2 ∧
        (∀ x ∈ X, ⟪x, x⟫ = (paramD m : ℝ)) ∧
        (∀ x ∈ X, ∀ y ∈ X, x ≠ y → ⟪x, y⟫ = 1 ∨ ⟪x, y⟫ = -1) ∧
        (∀ α : EuclideanSpace ℝ (Fin (paramN m)),
          ∑ x ∈ X, ⟪x, α⟫ ^ 2 = 2 * (m : ℝ) * (m + 1) * (paramD m : ℝ) * ⟪α, α⟫) ∧
        (∀ α : EuclideanSpace ℝ (Fin (paramN m)),
          ∑ x ∈ X, ⟪x, α⟫ ^ 4 = 6 * (m : ℝ) * (m + 1) * ⟪α, α⟫ ^ 2) := Iff.rfl

/-! ### 2. Isotropic Moments on $S^d$ -/

private def negSphere {d : ℕ} (y : Quadrature.UnitSphere d) : Quadrature.UnitSphere d :=
  ⟨-(y : EuclideanSpace ℝ (Fin (d + 1))),
    mem_sphere_zero_iff_norm.mpr (by simp [mem_sphere_zero_iff_norm.mp y.2])⟩

private lemma negSphere_negSphere {d : ℕ} (y : Quadrature.UnitSphere d) :
    negSphere (negSphere y) = y := by
  ext i
  simp [negSphere]

private lemma odd_pow_integral_sphereProbMeasure {d k : ℕ} (hk : Odd k)
    (α : EuclideanSpace ℝ (Fin (d + 1))) :
    ∫ y : Quadrature.UnitSphere d,
      ⟪(y : EuclideanSpace ℝ (Fin (d + 1))), α⟫ ^ k ∂(Quadrature.sphereProbMeasure d) = 0 := by
  let f : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    LinearIsometryEquiv.neg ℝ
  have hmap : (Quadrature.sphereProbMeasure d).map negSphere = Quadrature.sphereProbMeasure d := by
    rw [Quadrature.sphereProbMeasure_def]
    exact f.map_uniformSphereMeasure
  have hmeas : AEMeasurable negSphere (Quadrature.sphereProbMeasure d) :=
    (continuous_subtype_val.neg.subtype_mk _).measurable.aemeasurable
  have hcont : Continuous (fun y : Quadrature.UnitSphere d ↦
      ⟪(y : EuclideanSpace ℝ (Fin (d + 1))), α⟫ ^ k) :=
    ((continuous_subtype_val.inner continuous_const).pow k)
  have hint : Integrable (fun y : Quadrature.UnitSphere d ↦
      ⟪(y : EuclideanSpace ℝ (Fin (d + 1))), α⟫ ^ k)
      ((Quadrature.sphereProbMeasure d).map negSphere) := by
    rw [hmap]
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcomp := integral_map hmeas hint.aestronglyMeasurable
  rw [hmap] at hcomp
  have hneg : ∀ y : Quadrature.UnitSphere d,
      ⟪(negSphere y : EuclideanSpace ℝ (Fin (d + 1))), α⟫ ^ k =
        -(⟪(y : EuclideanSpace ℝ (Fin (d + 1))), α⟫ ^ k) := by
    intro y
    simp only [negSphere, inner_neg_left]
    exact hk.neg_pow _
  simp_rw [hneg, integral_neg] at hcomp
  linarith

private lemma exists_linearIsometryEquiv_map_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ∃ U : E ≃ₗᵢ[ℝ] E, U a = b := by
  by_cases hab : a = b
  · subst hab
    exact ⟨LinearIsometryEquiv.refl ℝ E, rfl⟩
  · set w : E := a - b
    have hw : w ≠ 0 := sub_ne_zero.mpr hab
    have hww_ne : ⟪w, w⟫ ≠ 0 := by
      rwa [ne_eq, inner_self_eq_zero]
    have haa : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
    have hbb : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
    have hww : ⟪w, w⟫ = 2 * (1 - ⟪a, b⟫) := by
      dsimp only [w]
      rw [inner_sub_left, inner_sub_right, inner_sub_right, haa, hbb, real_inner_comm b a]
      ring
    have hwa : ⟪w, a⟫ = 1 - ⟪a, b⟫ := by
      dsimp only [w]
      rw [inner_sub_left, haa, real_inner_comm b a]
    let refl : E →ₗ[ℝ] E :=
      { toFun := fun x ↦ x - (2 * ⟪w, x⟫ / ⟪w, w⟫) • w
        map_add' := fun x y ↦ by
          rw [inner_add_right]
          have hc : 2 * (⟪w, x⟫ + ⟪w, y⟫) / ⟪w, w⟫ =
              2 * ⟪w, x⟫ / ⟪w, w⟫ + 2 * ⟪w, y⟫ / ⟪w, w⟫ := by ring
          rw [hc, add_smul]
          abel
        map_smul' := fun c x ↦ by
          simp only [RingHom.id_apply, inner_smul_right, smul_sub, smul_smul]
          congr 2
          ring }
    have hrefl_inv : Function.Involutive refl := by
      intro x
      dsimp only [refl, LinearMap.coe_mk, AddHom.coe_mk]
      have hinner : ⟪w, x - (2 * ⟪w, x⟫ / ⟪w, w⟫) • w⟫ = -⟪w, x⟫ := by
        rw [inner_sub_right, inner_smul_right]
        field_simp [hww_ne]
        ring
      rw [hinner]
      have hc : 2 * -⟪w, x⟫ / ⟪w, w⟫ = -(2 * ⟪w, x⟫ / ⟪w, w⟫) := by ring
      rw [hc, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hrefl_norm : ∀ x : E, ‖refl x‖ = ‖x‖ := by
      intro x
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      dsimp only [refl, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        conj_trivial, real_inner_comm x w]
      field_simp [hww_ne]
      ring
    refine ⟨{ LinearEquiv.ofInvolutive refl hrefl_inv with
      norm_map' := hrefl_norm }, ?_⟩
    change refl a = b
    dsimp only [refl, LinearMap.coe_mk, AddHom.coe_mk]
    have hcoeff : 2 * ⟪w, a⟫ / ⟪w, w⟫ = 1 := by
      rw [hwa, hww]
      field_simp [show 1 - ⟪a, b⟫ ≠ 0 by
        intro h0
        have : ⟪w, w⟫ = 0 := by rw [hww, h0, mul_zero]
        exact hww_ne this]
    rw [hcoeff, one_smul]
    dsimp only [w]
    abel

/-- Quadratic isotropic moment on $S^d$:
$\int_{S^d} \langle y, \alpha \rangle^2 \, d\mu_d(y) =
\frac{1}{d + 1} \langle \alpha, \alpha \rangle$. -/
theorem integral_inner_sq_sphereProbMeasure (d : ℕ) (α : EuclideanSpace ℝ (Fin (d + 1))) :
    ∫ y : Quadrature.UnitSphere d,
        ⟪(y : EuclideanSpace ℝ (Fin (d + 1))), α⟫ ^ 2 ∂(Quadrature.sphereProbMeasure d) =
      (1 / (d + 1 : ℝ)) * ⟪α, α⟫ := by
  have h := integral_inner_mul_inner_uniformSphereMeasure α α
  rw [← Quadrature.sphereProbMeasure_def] at h
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) : ℝ) = (d + 1 : ℝ) := by
    simp
  have hcongr : (fun y : Quadrature.UnitSphere d ↦
      ⟪(y : EuclideanSpace ℝ (Fin (d + 1))), α⟫ ^ 2) =
      fun y : Quadrature.UnitSphere d ↦
        ⟪α, (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ *
          ⟪α, (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
    ext y
    rw [real_inner_comm, sq]
  rw [hcongr, h, hfin]
  ring

/-- Quartic isotropic moment on $S^d$:
$\int_{S^d} \langle y, \alpha \rangle^4 \, d\mu_d(y) =
\frac{3}{(d + 1)(d + 3)} \langle \alpha, \alpha \rangle^2$. -/
theorem integral_inner_pow_four_sphereProbMeasure (d : ℕ) (α : EuclideanSpace ℝ (Fin (d + 1))) :
    ∫ y : Quadrature.UnitSphere d,
        ⟪(y : EuclideanSpace ℝ (Fin (d + 1))), α⟫ ^ 4 ∂(Quadrature.sphereProbMeasure d) =
      (3 / ((d + 1 : ℝ) * (d + 3 : ℝ))) * ⟪α, α⟫ ^ 2 := by
  by_cases hα : α = 0
  · subst hα
    simp
  · set r : ℝ := ‖α‖
    have hr : 0 < r := norm_pos_iff.mpr hα
    set u : EuclideanSpace ℝ (Fin (d + 1)) := r⁻¹ • α
    have hu : ‖u‖ = 1 := norm_smul_inv_norm hα
    set e₀ : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_map_eq he₀ hu
    let φS : Quadrature.UnitSphere d → Quadrature.UnitSphere d :=
      Subtype.map U fun y hy ↦ by simpa using hy
    have hmap : (Quadrature.sphereProbMeasure d).map φS = Quadrature.sphereProbMeasure d := by
      rw [Quadrature.sphereProbMeasure_def]
      exact U.map_uniformSphereMeasure
    have hmeas : AEMeasurable φS (Quadrature.sphereProbMeasure d) :=
      (U.continuous.measurable.subtype_map _).aemeasurable
    have hcont : Continuous (fun y : Quadrature.UnitSphere d ↦
        ⟪(y : EuclideanSpace ℝ (Fin (d + 1))), α⟫ ^ 4) :=
      ((continuous_subtype_val.inner continuous_const).pow 4)
    have hint : Integrable (fun y : Quadrature.UnitSphere d ↦
        ⟪(y : EuclideanSpace ℝ (Fin (d + 1))), α⟫ ^ 4)
        ((Quadrature.sphereProbMeasure d).map φS) := by
      rw [hmap]
      exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hcomp := integral_map hmeas hint.aestronglyMeasurable
    rw [hmap] at hcomp
    have hα_eq : α = r • u := by
      dsimp only [u]
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    have hval : ∀ y : Quadrature.UnitSphere d,
        ⟪(φS y : EuclideanSpace ℝ (Fin (d + 1))), α⟫ ^ 4 =
          r ^ 4 * (y : EuclideanSpace ℝ (Fin (d + 1))) 0 ^ 4 := by
      intro y
      have h1 : (φS y : EuclideanSpace ℝ (Fin (d + 1))) = U (y : EuclideanSpace ℝ (Fin (d + 1))) :=
        rfl
      rw [h1, hα_eq, inner_smul_right, ← hU, U.inner_map_map]
      have he₀_inner : ⟪(y : EuclideanSpace ℝ (Fin (d + 1))), e₀⟫ =
          (y : EuclideanSpace ℝ (Fin (d + 1))) 0 := by
        simp [e₀, EuclideanSpace.inner_single_right]
      rw [he₀_inner]
      ring
    rw [hcomp]
    simp_rw [hval, integral_const_mul]
    rw [Quadrature.sphereProbMeasure_def, integral_coord_pow_four_uniformSphereMeasure 0]
    have hr4 : r ^ 4 = ⟪α, α⟫ ^ 2 := by
      rw [real_inner_self_eq_norm_sq]
      dsimp only [r]
      ring
    rw [hr4]
    ring

/-! ### 3. Polynomial Test Method, Antipodality, and Scaled Half-Design Reduction -/

private noncomputable def linearInnerPoly {d : ℕ} (β : EuclideanSpace ℝ (Fin (d + 1))) :
    MvPolynomial (Fin (d + 1)) ℝ :=
  ∑ k : Fin (d + 1), MvPolynomial.C (β k) * MvPolynomial.X k

private lemma totalDegree_linearInnerPoly_le_one {d : ℕ} (β : EuclideanSpace ℝ (Fin (d + 1))) :
    (linearInnerPoly β).totalDegree ≤ 1 := by
  dsimp only [linearInnerPoly]
  induction (Finset.univ : Finset (Fin (d + 1))) using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    refine (totalDegree_add _ _).trans (max_le ?_ ih)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, totalDegree_X]

private lemma sphereEval_linearInnerPoly {d : ℕ} (β : EuclideanSpace ℝ (Fin (d + 1)))
    (y : Quadrature.UnitSphere d) :
    MvPolynomial.sphereEval (linearInnerPoly β) y =
      ⟪(y : EuclideanSpace ℝ (Fin (d + 1))), β⟫ := by
  rw [linearInnerPoly, map_sum, ContinuousMap.sum_apply]
  simp only [map_mul, ContinuousMap.mul_apply, sphereEval_apply, eval_C, eval_X]
  rw [real_inner_comm, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [mul_comm]

private lemma sum_inner_eq_zero_of_design {d N : ℕ} {x : Fin N → Quadrature.UnitSphere d}
    (hx : Quadrature.IsSphericalDesign d 5 x) (β : EuclideanSpace ℝ (Fin (d + 1))) :
    ∑ j : Fin N, ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))), β⟫ = 0 := by
  have hx' := (Quadrature.isSphericalDesign_iff d 5 x).mp hx
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hx'.1; omega)
  have hdes := hx'.2 (linearInnerPoly β) ((totalDegree_linearInnerPoly_le_one β).trans (by omega))
  simp_rw [sphereEval_linearInnerPoly] at hdes
  have h1 := odd_pow_integral_sphereProbMeasure (by decide : Odd 1) β
  simp only [pow_one] at h1
  rw [h1] at hdes
  exact (mul_eq_zero.mp hdes.symm).resolve_left (inv_ne_zero hN_ne)

private lemma sum_inner_pow_two_of_design {d N : ℕ} {x : Fin N → Quadrature.UnitSphere d}
    (hx : Quadrature.IsSphericalDesign d 5 x) (β : EuclideanSpace ℝ (Fin (d + 1))) :
    ∑ j : Fin N, ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))), β⟫ ^ 2 =
      (N : ℝ) * (1 / (d + 1 : ℝ)) * ⟪β, β⟫ := by
  have hx' := (Quadrature.isSphericalDesign_iff d 5 x).mp hx
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hx'.1; omega)
  have hdeg : ((linearInnerPoly β) ^ 2).totalDegree ≤ 5 := by
    refine (totalDegree_pow _ 2).trans ?_
    have := totalDegree_linearInnerPoly_le_one β
    omega
  have hdes := hx'.2 ((linearInnerPoly β) ^ 2) hdeg
  simp only [map_pow, ContinuousMap.pow_apply, sphereEval_linearInnerPoly] at hdes
  rw [integral_inner_sq_sphereProbMeasure] at hdes
  have hmul := congrArg (fun z : ℝ ↦ (N : ℝ) * z) hdes
  rw [← mul_assoc (N : ℝ) ((N : ℝ)⁻¹), mul_inv_cancel₀ hN_ne, one_mul] at hmul
  linarith [hmul]

private lemma sum_inner_pow_three_eq_zero_of_design {d N : ℕ} {x : Fin N → Quadrature.UnitSphere d}
    (hx : Quadrature.IsSphericalDesign d 5 x) (β : EuclideanSpace ℝ (Fin (d + 1))) :
    ∑ j : Fin N, ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))), β⟫ ^ 3 = 0 := by
  have hx' := (Quadrature.isSphericalDesign_iff d 5 x).mp hx
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hx'.1; omega)
  have hdeg : ((linearInnerPoly β) ^ 3).totalDegree ≤ 5 := by
    refine (totalDegree_pow _ 3).trans ?_
    have := totalDegree_linearInnerPoly_le_one β
    omega
  have hdes := hx'.2 ((linearInnerPoly β) ^ 3) hdeg
  simp only [map_pow, ContinuousMap.pow_apply, sphereEval_linearInnerPoly] at hdes
  rw [odd_pow_integral_sphereProbMeasure (by decide : Odd 3)] at hdes
  exact (mul_eq_zero.mp hdes.symm).resolve_left (inv_ne_zero hN_ne)

private lemma sum_inner_pow_four_of_design {d N : ℕ} {x : Fin N → Quadrature.UnitSphere d}
    (hx : Quadrature.IsSphericalDesign d 5 x) (β : EuclideanSpace ℝ (Fin (d + 1))) :
    ∑ j : Fin N, ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))), β⟫ ^ 4 =
      (N : ℝ) * (3 / ((d + 1 : ℝ) * (d + 3 : ℝ))) * ⟪β, β⟫ ^ 2 := by
  have hx' := (Quadrature.isSphericalDesign_iff d 5 x).mp hx
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hx'.1; omega)
  have hdeg : ((linearInnerPoly β) ^ 4).totalDegree ≤ 5 := by
    refine (totalDegree_pow _ 4).trans ?_
    have := totalDegree_linearInnerPoly_le_one β
    omega
  have hdes := hx'.2 ((linearInnerPoly β) ^ 4) hdeg
  simp only [map_pow, ContinuousMap.pow_apply, sphereEval_linearInnerPoly] at hdes
  rw [integral_inner_pow_four_sphereProbMeasure] at hdes
  have hmul := congrArg (fun z : ℝ ↦ (N : ℝ) * z) hdes
  rw [← mul_assoc (N : ℝ) ((N : ℝ)⁻¹), mul_inv_cancel₀ hN_ne, one_mul] at hmul
  linarith [hmul]

private lemma inner_cases_of_tight_five_design {n : ℕ} (hn : 2 ≤ n)
    (x : Fin (n * (n + 1)) → Quadrature.UnitSphere (n - 1))
    (hx : IsTightSphericalFiveDesign n x) (i j : Fin (n * (n + 1))) (hij : i ≠ j) :
    ⟪(x j : EuclideanSpace ℝ (Fin ((n - 1) + 1))),
        (x i : EuclideanSpace ℝ (Fin ((n - 1) + 1)))⟫ = -1 ∨
      ⟪(x j : EuclideanSpace ℝ (Fin ((n - 1) + 1))),
        (x i : EuclideanSpace ℝ (Fin ((n - 1) + 1)))⟫ ^ 2 = 1 / (n + 2 : ℝ) := by
  let d := n - 1
  have hd1 : (d : ℝ) + 1 = (n : ℝ) := by
    have : d + 1 = n := Nat.sub_add_cancel (by omega)
    exact_mod_cast this
  have hd3 : (d : ℝ) + 3 = (n : ℝ) + 2 := by linarith
  let c : ℝ := 1 / ((n : ℝ) + 2)
  let L := linearInnerPoly (x i : EuclideanSpace ℝ (Fin (d + 1)))
  let P : MvPolynomial (Fin (d + 1)) ℝ := (L + C 1) * (L ^ 2 - C c) ^ 2
  have hdeg : P.totalDegree ≤ 5 := by
    dsimp only [P]
    refine (totalDegree_mul _ _).trans ?_
    have hL : L.totalDegree ≤ 1 :=
      totalDegree_linearInnerPoly_le_one (x i : EuclideanSpace ℝ (Fin (d + 1)))
    have h1 : (L + C 1).totalDegree ≤ 1 :=
      (totalDegree_add _ _).trans (max_le hL (by rw [totalDegree_C]; omega))
    have h2 : (L ^ 2 - C c).totalDegree ≤ 2 := by
      rw [sub_eq_add_neg, ← map_neg]
      refine (totalDegree_add _ _).trans (max_le ((totalDegree_pow _ 2).trans (by omega)) ?_)
      rw [totalDegree_C]; omega
    have h3 : ((L ^ 2 - C c) ^ 2).totalDegree ≤ 4 :=
      (totalDegree_pow _ 2).trans (by omega)
    omega
  have heval : ∀ y : Quadrature.UnitSphere d,
      MvPolynomial.sphereEval P y =
        (⟪(y : EuclideanSpace ℝ (Fin (d + 1))), (x i : EuclideanSpace ℝ (Fin (d + 1)))⟫ + 1) *
          (⟪(y : EuclideanSpace ℝ (Fin (d + 1))),
            (x i : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ 2 - c) ^ 2 := by
    intro y
    simp only [P, L, map_mul, map_add, map_sub, map_pow,
      ContinuousMap.mul_apply, ContinuousMap.add_apply, ContinuousMap.sub_apply,
      ContinuousMap.pow_apply, sphereEval_linearInnerPoly]
    rw [sphereEval_apply, eval_C, sphereEval_apply, eval_C]
  have hintP : ∫ y, MvPolynomial.sphereEval P y ∂(Quadrature.sphereProbMeasure d) =
      2 * ((n : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) + 2) ^ 2) := by
    let f5 : Quadrature.UnitSphere d → ℝ := fun y ↦
      ⟪(y : EuclideanSpace ℝ (Fin (d + 1))), (x i : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ 5
    let f4 : Quadrature.UnitSphere d → ℝ := fun y ↦
      ⟪(y : EuclideanSpace ℝ (Fin (d + 1))), (x i : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ 4
    let f3 : Quadrature.UnitSphere d → ℝ := fun y ↦
      (-2 * c) * ⟪(y : EuclideanSpace ℝ (Fin (d + 1))), (x i : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ 3
    let f2 : Quadrature.UnitSphere d → ℝ := fun y ↦
      (-2 * c) * ⟪(y : EuclideanSpace ℝ (Fin (d + 1))), (x i : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ 2
    let f1 : Quadrature.UnitSphere d → ℝ := fun y ↦
      c ^ 2 * ⟪(y : EuclideanSpace ℝ (Fin (d + 1))), (x i : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ 1
    let f0 : Quadrature.UnitSphere d → ℝ := fun _ ↦ c ^ 2
    have hexp : (fun y : Quadrature.UnitSphere d ↦ MvPolynomial.sphereEval P y) =
        fun y : Quadrature.UnitSphere d ↦
          f5 y + (f4 y + (f3 y + (f2 y + (f1 y + f0 y)))) := by
      ext y
      simp only [f5, f4, f3, f2, f1, f0]
      rw [heval]
      ring
    have hint_pow : ∀ k : ℕ, Integrable (fun y : Quadrature.UnitSphere d ↦
        ⟪(y : EuclideanSpace ℝ (Fin (d + 1))),
          (x i : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ k) (Quadrature.sphereProbMeasure d) :=
      fun k ↦
        ((continuous_subtype_val.inner continuous_const).pow k).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hf5 : Integrable f5 (Quadrature.sphereProbMeasure d) := hint_pow 5
    have hf4 : Integrable f4 (Quadrature.sphereProbMeasure d) := hint_pow 4
    have hf3 : Integrable f3 (Quadrature.sphereProbMeasure d) := (hint_pow 3).const_mul _
    have hf2 : Integrable f2 (Quadrature.sphereProbMeasure d) := (hint_pow 2).const_mul _
    have hf1 : Integrable f1 (Quadrature.sphereProbMeasure d) := (hint_pow 1).const_mul _
    have hf0 : Integrable f0 (Quadrature.sphereProbMeasure d) := integrable_const _
    have h_int_add : ∀ (f g : Quadrature.UnitSphere d → ℝ),
        Integrable f (Quadrature.sphereProbMeasure d) →
        Integrable g (Quadrature.sphereProbMeasure d) →
        ∫ y, (f y + g y) ∂(Quadrature.sphereProbMeasure d) =
          (∫ y, f y ∂(Quadrature.sphereProbMeasure d)) +
            ∫ y, g y ∂(Quadrature.sphereProbMeasure d) :=
      fun f g hf hg ↦ integral_add hf hg
    rw [hexp,
      h_int_add f5 (fun y ↦ f4 y + (f3 y + (f2 y + (f1 y + f0 y)))) hf5
        (hf4.add (hf3.add (hf2.add (hf1.add hf0)))),
      h_int_add f4 (fun y ↦ f3 y + (f2 y + (f1 y + f0 y))) hf4
        (hf3.add (hf2.add (hf1.add hf0))),
      h_int_add f3 (fun y ↦ f2 y + (f1 y + f0 y)) hf3
        (hf2.add (hf1.add hf0)),
      h_int_add f2 (fun y ↦ f1 y + f0 y) hf2 (hf1.add hf0),
      h_int_add f1 f0 hf1 hf0]
    dsimp only [f5, f4, f3, f2, f1, f0]
    rw [integral_const_mul, integral_const_mul, integral_const_mul,
      odd_pow_integral_sphereProbMeasure (by decide : Odd 5),
      odd_pow_integral_sphereProbMeasure (by decide : Odd 3),
      odd_pow_integral_sphereProbMeasure (by decide : Odd 1),
      integral_inner_pow_four_sphereProbMeasure,
      integral_inner_sq_sphereProbMeasure, integral_const]
    have hself : ⟪(x i : EuclideanSpace ℝ (Fin (d + 1))),
        (x i : EuclideanSpace ℝ (Fin (d + 1)))⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (x i), one_pow]
    rw [hself, hd1, hd3]
    simp only [probReal_univ, smul_eq_mul, mul_zero, zero_add, mul_one, one_pow]
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    dsimp only [c]
    field_simp [hn0, hn2]
    ring
  have hdes := ((Quadrature.isSphericalDesign_iff _ _ _).mp hx.2).2 P hdeg
  rw [hintP] at hdes
  have hN_ne : ((n * (n + 1) : ℕ) : ℝ) ≠ 0 := by positivity
  have hsum : ∑ k : Fin (n * (n + 1)), MvPolynomial.sphereEval P (x k) =
      2 * ((n : ℝ) + 1) ^ 2 / ((n : ℝ) + 2) ^ 2 := by
    have hmul := congrArg (fun z : ℝ ↦ ((n * (n + 1) : ℕ) : ℝ) * z) hdes
    rw [← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul] at hmul
    rw [← hmul]
    push_cast
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hn0, hn2]
  have hself_eval : MvPolynomial.sphereEval P (x i) =
      2 * ((n : ℝ) + 1) ^ 2 / ((n : ℝ) + 2) ^ 2 := by
    rw [heval]
    have hself : ⟪(x i : EuclideanSpace ℝ (Fin (d + 1))),
        (x i : EuclideanSpace ℝ (Fin (d + 1)))⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (x i), one_pow]
    rw [hself]
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    dsimp only [c]
    field_simp [hn2]
    ring
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hself_eval] at hsum
  have herase_zero : ∑ k ∈ Finset.univ.erase i, MvPolynomial.sphereEval P (x k) = 0 := by
    linarith
  have hnonneg : ∀ k ∈ Finset.univ.erase i, 0 ≤ MvPolynomial.sphereEval P (x k) := by
    intro k _
    rw [heval]
    have habs : |⟪(x k : EuclideanSpace ℝ (Fin (d + 1))),
        (x i : EuclideanSpace ℝ (Fin (d + 1)))⟫| ≤ 1 := by
      calc |⟪(x k : EuclideanSpace ℝ (Fin (d + 1))),
              (x i : EuclideanSpace ℝ (Fin (d + 1)))⟫|
          ≤ ‖(x k : EuclideanSpace ℝ (Fin (d + 1)))‖ *
              ‖(x i : EuclideanSpace ℝ (Fin (d + 1)))‖ := abs_real_inner_le_norm _ _
        _ = 1 := by simp [norm_eq_of_mem_sphere]
    have hlow : 0 ≤ ⟪(x k : EuclideanSpace ℝ (Fin (d + 1))),
        (x i : EuclideanSpace ℝ (Fin (d + 1)))⟫ + 1 := by
      linarith [(abs_le.mp habs).1]
    exact mul_nonneg hlow (sq_nonneg _)
  have hj_zero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp herase_zero j
    (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
  rw [heval, mul_eq_zero, sq_eq_zero_iff] at hj_zero
  rcases hj_zero with h1 | h2
  · left; linarith
  · right; linarith

private lemma eq_negSphere_of_inner_eq_neg_one {d : ℕ} {u v : Quadrature.UnitSphere d}
    (h : ⟪(u : EuclideanSpace ℝ (Fin (d + 1))), (v : EuclideanSpace ℝ (Fin (d + 1)))⟫ = -1) :
    u = negSphere v := by
  have hnorm_sq : ‖(u : EuclideanSpace ℝ (Fin (d + 1))) +
      (v : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere v,
      real_inner_comm (u : EuclideanSpace ℝ (Fin (d + 1)))
        (v : EuclideanSpace ℝ (Fin (d + 1))), h]
    ring
  have hadd : (u : EuclideanSpace ℝ (Fin (d + 1))) + (v : EuclideanSpace ℝ (Fin (d + 1))) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)
  apply Subtype.ext
  exact eq_neg_of_add_eq_zero_left hadd

private lemma antipodal_of_tight_five_design {m : ℕ} (hm : 0 < m)
    (x : Fin (paramN m * (paramN m + 1)) → Quadrature.UnitSphere (paramN m - 1))
    (hx : IsTightSphericalFiveDesign (paramN m) x) (i : Fin (paramN m * (paramN m + 1))) :
    ∃ j : Fin (paramN m * (paramN m + 1)), x j = negSphere (x i) := by
  by_contra! hno
  let n := paramN m
  let d := paramD m
  have hn7 : 7 ≤ n := seven_le_paramN hm
  have hd3 : 3 ≤ d := three_le_paramD hm
  have hn2_eq : (n : ℝ) + 2 = (d : ℝ) ^ 2 := by exact_mod_cast paramN_add_two hm
  have hcube : ∀ j : Fin (n * (n + 1)),
      ⟪(x j : EuclideanSpace ℝ (Fin ((n - 1) + 1))),
        (x i : EuclideanSpace ℝ (Fin ((n - 1) + 1)))⟫ ^ 3 =
      (1 / (d : ℝ) ^ 2) *
        ⟪(x j : EuclideanSpace ℝ (Fin ((n - 1) + 1))),
          (x i : EuclideanSpace ℝ (Fin ((n - 1) + 1)))⟫ +
      (if j = i then 1 - 1 / (d : ℝ) ^ 2 else 0) := by
    intro j
    by_cases hji : j = i
    · subst hji
      simp
    · simp only [hji, ite_false, add_zero]
      rcases inner_cases_of_tight_five_design (by omega) x hx i j (Ne.symm hji) with hneg1 | hsq
      · exfalso
        exact hno j (eq_negSphere_of_inner_eq_neg_one hneg1)
      · rw [hn2_eq] at hsq
        calc ⟪(x j : EuclideanSpace ℝ (Fin ((n - 1) + 1))),
                (x i : EuclideanSpace ℝ (Fin ((n - 1) + 1)))⟫ ^ 3
            = ⟪(x j : EuclideanSpace ℝ (Fin ((n - 1) + 1))),
                (x i : EuclideanSpace ℝ (Fin ((n - 1) + 1)))⟫ ^ 2 *
              ⟪(x j : EuclideanSpace ℝ (Fin ((n - 1) + 1))),
                (x i : EuclideanSpace ℝ (Fin ((n - 1) + 1)))⟫ := by ring
          _ = (1 / (d : ℝ) ^ 2) *
              ⟪(x j : EuclideanSpace ℝ (Fin ((n - 1) + 1))),
                (x i : EuclideanSpace ℝ (Fin ((n - 1) + 1)))⟫ := by rw [hsq]
  have hsum3 := sum_inner_pow_three_eq_zero_of_design hx.2
    (x i : EuclideanSpace ℝ (Fin ((n - 1) + 1)))
  have hsum1 := sum_inner_eq_zero_of_design hx.2
    (x i : EuclideanSpace ℝ (Fin ((n - 1) + 1)))
  simp_rw [hcube, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at hsum3
  rw [hsum1, mul_zero, zero_add] at hsum3
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd_sq_eq : (d : ℝ) ^ 2 = 1 := by
    have : 1 / (d : ℝ) ^ 2 = 1 := by linarith
    field_simp [hd_pos.ne'] at this
    linarith
  have hd_le_one : (d : ℝ) ≤ 1 := by nlinarith
  have hd_ge_three : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  linarith

private noncomputable def castSphereVec {n : ℕ} (hn : 1 ≤ n)
    (v : EuclideanSpace ℝ (Fin ((n - 1) + 1))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun k : Fin n ↦ v ((finCongr (Nat.sub_add_cancel hn)).symm k))

private noncomputable def uncastSphereVec {n : ℕ} (hn : 1 ≤ n)
    (w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin ((n - 1) + 1)) :=
  WithLp.toLp 2 (fun k : Fin ((n - 1) + 1) ↦ w (finCongr (Nat.sub_add_cancel hn) k))

private lemma inner_castSphereVec {n : ℕ} (hn : 1 ≤ n)
    (v : EuclideanSpace ℝ (Fin ((n - 1) + 1))) (w : EuclideanSpace ℝ (Fin n)) :
    ⟪castSphereVec hn v, w⟫ = ⟪v, uncastSphereVec hn w⟫ := by
  simp only [castSphereVec, uncastSphereVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Equiv.sum_comp (finCongr (Nat.sub_add_cancel hn)).symm
    (fun k : Fin ((n - 1) + 1) ↦ w (finCongr (Nat.sub_add_cancel hn) k) * v k) |>.trans ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

private lemma inner_uncastSphereVec_self {n : ℕ} (hn : 1 ≤ n)
    (w : EuclideanSpace ℝ (Fin n)) :
    ⟪uncastSphereVec hn w, uncastSphereVec hn w⟫ = ⟪w, w⟫ := by
  simp only [uncastSphereVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Equiv.sum_comp (finCongr (Nat.sub_add_cancel hn)) (fun k : Fin n ↦ w k * w k)

private lemma inner_castSphereVec_left {n : ℕ} (hn : 1 ≤ n)
    (u v : EuclideanSpace ℝ (Fin ((n - 1) + 1))) :
    ⟪castSphereVec hn u, castSphereVec hn v⟫ = ⟪u, v⟫ := by
  simp only [castSphereVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Equiv.sum_comp (finCongr (Nat.sub_add_cancel hn)).symm
    (fun k : Fin ((n - 1) + 1) ↦ v k * u k)

private lemma castSphereVec_neg {n : ℕ} (hn : 1 ≤ n)
    (v : EuclideanSpace ℝ (Fin ((n - 1) + 1))) :
    castSphereVec hn (-v) = -castSphereVec hn v := by
  ext k
  simp [castSphereVec]

/-- **Delsarte–Goethals–Seidel Scaled Half-Design Reduction**: every tight spherical $5$-design on
$S^{n - 1}$ in dimension $n = (2m + 1)^2 - 2$ ($m > 0$) yields a scaled half-design $X \subset
\mathbb{R}^n$ of cardinality $n(n + 1)/2$ on the sphere of squared radius $d = 2m + 1$ with
off-diagonal inner products in $\{1, -1\}$ and isotropic quadratic and quartic moment sums. -/
theorem exists_isScaledHalfDesign_of_isTightSphericalFiveDesign {m : ℕ} (hm : 0 < m)
    (x : Fin (paramN m * (paramN m + 1)) → Quadrature.UnitSphere (paramN m - 1))
    (hx : IsTightSphericalFiveDesign (paramN m) x) :
    ∃ X : Finset (EuclideanSpace ℝ (Fin (paramN m))), IsScaledHalfDesign m X := by
  let n := paramN m
  let d := paramD m
  have hn7 : 7 ≤ n := seven_le_paramN hm
  have hd3 : 3 ≤ d := three_le_paramD hm
  have hn1 : 1 ≤ n := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn2_eq : (n : ℝ) + 2 = (d : ℝ) ^ 2 := by exact_mod_cast paramN_add_two hm
  have hn1_eq : (n : ℝ) + 1 = 4 * (m : ℝ) * ((m : ℝ) + 1) := by
    exact_mod_cast paramN_add_one hm
  have hdn_eq : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    have : (n - 1) + 1 = n := Nat.sub_add_cancel hn1
    exact_mod_cast this
  have hdn3_eq : ((n - 1 : ℕ) : ℝ) + 3 = (n : ℝ) + 2 := by linarith
  let φ : Fin (n * (n + 1)) → EuclideanSpace ℝ (Fin n) := fun i ↦
    Real.sqrt (d : ℝ) • castSphereVec hn1 (x i : EuclideanSpace ℝ (Fin ((n - 1) + 1)))
  have hφ_inner : ∀ i j : Fin (n * (n + 1)),
      ⟪φ i, φ j⟫ = (d : ℝ) *
        ⟪(x i : EuclideanSpace ℝ (Fin ((n - 1) + 1))),
          (x j : EuclideanSpace ℝ (Fin ((n - 1) + 1)))⟫ := by
    intro i j
    dsimp only [φ]
    rw [inner_smul_left, inner_smul_right, inner_castSphereVec_left]
    simp only [conj_trivial, ← mul_assoc, Real.mul_self_sqrt hd_pos.le]
  have hφ_inj : Function.Injective φ := by
    intro i j hij
    apply hx.1
    apply Subtype.ext
    ext k
    have hsmul : castSphereVec hn1 (x i : EuclideanSpace ℝ (Fin ((n - 1) + 1))) =
        castSphereVec hn1 (x j : EuclideanSpace ℝ (Fin ((n - 1) + 1))) :=
      smul_right_injective _ (Real.sqrt_pos.mpr hd_pos).ne' hij
    have hcoord := congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦
      w (finCongr (Nat.sub_add_cancel hn1) k)) hsmul
    simpa [castSphereVec] using hcoord
  let σ : Fin (n * (n + 1)) → Fin (n * (n + 1)) := fun i ↦
    (antipodal_of_tight_five_design hm x hx i).choose
  have hσ_spec : ∀ i, x (σ i) = negSphere (x i) := fun i ↦
    (antipodal_of_tight_five_design hm x hx i).choose_spec
  have hσ_inv : ∀ i, σ (σ i) = i := fun i ↦
    hx.1 ((hσ_spec (σ i)).trans ((congrArg negSphere (hσ_spec i)).trans (negSphere_negSphere _)))
  have hφ_σ : ∀ i, φ (σ i) = -φ i := by
    intro i
    dsimp only [φ]
    have hcoe : (x (σ i) : EuclideanSpace ℝ (Fin ((n - 1) + 1))) =
        -(x i : EuclideanSpace ℝ (Fin ((n - 1) + 1))) := by
      rw [hσ_spec i]
      rfl
    rw [hcoe, castSphereVec_neg, smul_neg]
  have hσ_ne : ∀ i, σ i ≠ i := by
    intro i hi
    have hneg : φ (σ i) = -φ i := hφ_σ i
    rw [hi] at hneg
    have hzero : φ i = 0 := by
      have h2 : (2 : ℝ) • φ i = 0 := by
        rw [two_smul]
        nth_rewrite 1 [hneg]
        exact neg_add_cancel _
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    have hnorm : ⟪φ i, φ i⟫ = 0 := by rw [hzero, inner_zero_left]
    rw [hφ_inner, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (x i),
      one_pow, mul_one] at hnorm
    exact hd_pos.ne' hnorm
  let Ipos : Finset (Fin (n * (n + 1))) := Finset.univ.filter (fun i ↦ i < σ i)
  let Ineg : Finset (Fin (n * (n + 1))) := Finset.univ.filter (fun i ↦ σ i < i)
  have hcard_eq : Ineg.card = Ipos.card := by
    refine Finset.card_bij (fun i _ ↦ σ i) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa [hσ_inv i] using hi.2
    · intro i _ j _ hij
      calc i = σ (σ i) := (hσ_inv i).symm
        _ = σ (σ j) := congrArg σ hij
        _ = j := hσ_inv j
    · intro j hj
      rw [Finset.mem_filter] at hj
      refine ⟨σ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hσ_inv j⟩
      simpa [hσ_inv j] using hj.2
  have hdisj : Disjoint Ipos Ineg := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    exact lt_asymm h1 h2
  have hunion : Ipos ∪ Ineg = Finset.univ := by
    ext i
    simp only [Ipos, Ineg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy i (σ i) with hlt | heq | hgt
    · exact Or.inl hlt
    · exact absurd heq.symm (hσ_ne i)
    · exact Or.inr hgt
  have hIpos_card : Ipos.card = n * (n + 1) / 2 := by
    have htot : Ipos.card + Ineg.card = n * (n + 1) := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    omega
  have htot_even : ∀ (k : ℕ) (hk : Even k) (α : EuclideanSpace ℝ (Fin n)),
      2 * ∑ i ∈ Ipos, ⟪φ i, α⟫ ^ k = ∑ i : Fin (n * (n + 1)), ⟪φ i, α⟫ ^ k := by
    intro k hk α
    have hsum_neg : ∑ i ∈ Ineg, ⟪φ i, α⟫ ^ k = ∑ i ∈ Ipos, ⟪φ i, α⟫ ^ k := by
      refine Finset.sum_bij (fun i _ ↦ σ i) ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_filter] at hi ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        simpa [hσ_inv i] using hi.2
      · intro i _ j _ hij
        calc i = σ (σ i) := (hσ_inv i).symm
          _ = σ (σ j) := congrArg σ hij
          _ = j := hσ_inv j
      · intro j hj
        rw [Finset.mem_filter] at hj
        refine ⟨σ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hσ_inv j⟩
        simpa [hσ_inv j] using hj.2
      · intro i _
        rw [hφ_σ i, inner_neg_left, hk.neg_pow]
    calc 2 * ∑ i ∈ Ipos, ⟪φ i, α⟫ ^ k
        = ∑ i ∈ Ipos, ⟪φ i, α⟫ ^ k + ∑ i ∈ Ineg, ⟪φ i, α⟫ ^ k := by
          rw [hsum_neg, two_mul]
      _ = ∑ i ∈ Ipos ∪ Ineg, ⟪φ i, α⟫ ^ k :=
          (Finset.sum_union hdisj).symm
      _ = ∑ i : Fin (n * (n + 1)), ⟪φ i, α⟫ ^ k := by rw [hunion]
  refine ⟨Ipos.image φ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hφ_inj, hIpos_card]
  · intro v hv
    rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
    rw [hφ_inner, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (x i), one_pow, mul_one]
  · intro v hv w hw hvw
    rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hw with ⟨j, hj, rfl⟩
    have hij : i ≠ j := fun h ↦ hvw (congrArg φ h)
    rw [Finset.mem_filter] at hi hj
    rw [hφ_inner]
    rcases inner_cases_of_tight_five_design (by omega) x hx i j hij with hneg1 | hsq
    · exfalso
      have hxj : x j = negSphere (x i) := eq_negSphere_of_inner_eq_neg_one hneg1
      have hjσ : j = σ i := hx.1 (hxj.trans (hσ_spec i).symm)
      have h1 : i < j := hjσ ▸ hi.2
      have h2 : j < i := by simpa [hjσ, hσ_inv i] using hj.2
      exact lt_asymm h1 h2
    · rw [hn2_eq] at hsq
      have hdiff : ((d : ℝ) * ⟪(x i : EuclideanSpace ℝ (Fin ((n - 1) + 1))),
          (x j : EuclideanSpace ℝ (Fin ((n - 1) + 1)))⟫) ^ 2 - 1 = 0 := by
        rw [real_inner_comm (x j : EuclideanSpace ℝ (Fin ((n - 1) + 1)))
          (x i : EuclideanSpace ℝ (Fin ((n - 1) + 1))), mul_pow, hsq]
        field_simp [hd_pos.ne']
        ring
      have hprod : ((d : ℝ) * ⟪(x i : EuclideanSpace ℝ (Fin ((n - 1) + 1))),
          (x j : EuclideanSpace ℝ (Fin ((n - 1) + 1)))⟫ - 1) *
          ((d : ℝ) * ⟪(x i : EuclideanSpace ℝ (Fin ((n - 1) + 1))),
          (x j : EuclideanSpace ℝ (Fin ((n - 1) + 1)))⟫ + 1) = 0 := by
        linarith [show ((d : ℝ) * ⟪(x i : EuclideanSpace ℝ (Fin ((n - 1) + 1))),
            (x j : EuclideanSpace ℝ (Fin ((n - 1) + 1)))⟫ - 1) *
            ((d : ℝ) * ⟪(x i : EuclideanSpace ℝ (Fin ((n - 1) + 1))),
            (x j : EuclideanSpace ℝ (Fin ((n - 1) + 1)))⟫ + 1) =
            ((d : ℝ) * ⟪(x i : EuclideanSpace ℝ (Fin ((n - 1) + 1))),
            (x j : EuclideanSpace ℝ (Fin ((n - 1) + 1)))⟫) ^ 2 - 1 by ring]
      rcases mul_eq_zero.mp hprod with h1 | h2
      · left; linarith
      · right; linarith
  · intro α
    rw [Finset.sum_image (fun i _ j _ h ↦ hφ_inj h)]
    set β := uncastSphereVec hn1 α
    have hφ_α : ∀ i : Fin (n * (n + 1)),
        ⟪φ i, α⟫ ^ 2 = (d : ℝ) *
          ⟪(x i : EuclideanSpace ℝ (Fin ((n - 1) + 1))), β⟫ ^ 2 := by
      intro i
      dsimp only [φ, β]
      rw [inner_smul_left, inner_castSphereVec]
      simp only [conj_trivial, mul_pow, Real.sq_sqrt hd_pos.le]
    simp_rw [hφ_α, ← Finset.mul_sum]
    have hdes2 := sum_inner_pow_two_of_design hx.2 β
    rw [hdn_eq, inner_uncastSphereVec_self] at hdes2
    have htot := htot_even 2 (by decide : Even 2) α
    simp_rw [hφ_α, ← Finset.mul_sum] at htot
    rw [hdes2] at htot
    have hcancel : ((n * (n + 1) : ℕ) : ℝ) * (1 / (n : ℝ)) * ⟪α, α⟫ =
        ((n : ℝ) + 1) * ⟪α, α⟫ := by
      push_cast
      field_simp [hn_pos.ne']
    rw [hcancel, hn1_eq] at htot
    linarith
  · intro α
    rw [Finset.sum_image (fun i _ j _ h ↦ hφ_inj h)]
    set β := uncastSphereVec hn1 α
    have hφ_α : ∀ i : Fin (n * (n + 1)),
        ⟪φ i, α⟫ ^ 4 = (d : ℝ) ^ 2 *
          ⟪(x i : EuclideanSpace ℝ (Fin ((n - 1) + 1))), β⟫ ^ 4 := by
      intro i
      dsimp only [φ, β]
      rw [inner_smul_left, inner_castSphereVec]
      simp only [conj_trivial, mul_pow]
      have hsq : Real.sqrt (d : ℝ) ^ 4 = (d : ℝ) ^ 2 := by
        calc Real.sqrt (d : ℝ) ^ 4 = (Real.sqrt (d : ℝ) ^ 2) ^ 2 := by ring
          _ = (d : ℝ) ^ 2 := by rw [Real.sq_sqrt hd_pos.le]
      rw [hsq]
    simp_rw [hφ_α, ← Finset.mul_sum]
    have hdes4 := sum_inner_pow_four_of_design hx.2 β
    rw [hdn_eq, hdn3_eq, inner_uncastSphereVec_self] at hdes4
    have htot := htot_even 4 (by decide : Even 4) α
    simp_rw [hφ_α, ← Finset.mul_sum] at htot
    rw [hdes4] at htot
    have hcancel : (d : ℝ) ^ 2 *
        (((n * (n + 1) : ℕ) : ℝ) * (3 / ((n : ℝ) * ((n : ℝ) + 2))) * ⟪α, α⟫ ^ 2) =
        3 * ((n : ℝ) + 1) * ⟪α, α⟫ ^ 2 := by
      push_cast
      rw [hn2_eq]
      have hd2_ne : (d : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hd_pos.ne'
      field_simp [hn_pos.ne', hd2_ne]
    rw [hcancel, hn1_eq] at htot
    linarith

end Papers.arxiv_2609_36725

end
