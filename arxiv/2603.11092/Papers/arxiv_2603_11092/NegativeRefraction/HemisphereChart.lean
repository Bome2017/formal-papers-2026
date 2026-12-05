module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haokun Sui, Feida Jiang, "Far field refraction problem with loss of energy in negative
refractive index material", arXiv:2603.11092 (v1), https://arxiv.org/abs/2603.11092v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2603_11092.NegativeRefraction.ShermanMorrison
public import Papers.arxiv_2603_11092.NegativeRefraction.SnellLaw
public import Papers.arxiv_2603_11092.NegativeRefraction.SphereMeasure

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Upper Hemisphere Chart, Surface Parametrization, and Outward Unit Normal

Differential calculus helpers on `Fin m → ℝ`, the signed and upper hemisphere charts into
`EuclideanSpace ℝ (Fin (m + 1))` and `UnitSphere (m + 1)`, the star-shaped refractor surface
parametrization `Γ(x) = ρ(x) X(x)`, and uniqueness of the outward unit normal from Section 5 of
Haokun Sui and Feida Jiang, *Far field refraction problem with loss of energy in negative refractive
index material* (`arXiv:2603.11092v1`).

## Main declarations

* **Coordinate calculus helpers**: `dotProductCLM`, `coordGrad`, `coordHessian`, `vecJacobian`,
  `fderiv_eq_dotProductCLM`, `hasFDerivAt_dotProduct_self`, `det_fderiv_eq_vecJacobian_det`,
  `continuousAt_dotProduct`.
* **Hemisphere charts**: `liftVec`, `liftVecCLM`, `hemisphereLift`, `upperSphereLift`,
  `hemisphereUnit`, `upperSphereUnit`, `hemisphereLift_one`, `hemisphereLift_ne_zero`,
  `hemisphereLift_norm_eq_one`, `upperSphereLift_norm_eq_one`, `continuous_hemisphereLift`,
  `continuous_hemisphereUnit`, `hasFDerivAt_hemisphereLift`.
* **Refractor surface and outward normal**: `refractorSurface`, `hasFDerivAt_refractorSurface`,
  `fderiv_refractorSurface_single`, `normalRadicand`, `normalRadicand_pos_of_ne_zero`,
  `refractorOuterNormal`, `norm_refractorOuterNormal_eq_one`,
  `inner_upperSphereLift_refractorOuterNormal`, `orthog_tangent_refractorOuterNormal`,
  `tangent_normal_system_of_orthog`, `refractorOuterNormal_unique`.

## Source correspondence

Formalizes `manuscript.tex` (`arXiv:2603.11092v1`), Section 5
(`\label{5.7}`–`\label{5.13}`).

## Source notes

None in the chart or outward-normal formulas formalized here (the typographical sign slip in
`\label{5.13}` is noted in `ShermanMorrison.lean`).
-/

@[expose] public section

open Metric
open scoped InnerProductSpace Matrix

noncomputable section

namespace Papers.arxiv_2603_11092

/-! ### 1. Differential Calculus Helpers on `Fin m → ℝ` -/

/-- The continuous linear functional `w ↦ v ⬝ᵥ w` on `Fin m → ℝ`. -/
def dotProductCLM {m : ℕ} (v : Fin m → ℝ) : (Fin m → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin m, v i • ContinuousLinearMap.proj i

@[simp] theorem dotProductCLM_apply {m : ℕ} (v w : Fin m → ℝ) :
    dotProductCLM v w = v ⬝ᵥ w := by
  simp [dotProductCLM, dotProduct]

/-- Coordinate gradient `i ↦ ∂_i f(x)` of `f : (Fin m → ℝ) → ℝ`. -/
def coordGrad {m : ℕ} (f : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ fderiv ℝ f x (Pi.single i 1)

/-- Coordinate evaluation of `coordGrad`. -/
theorem coordGrad_apply {m : ℕ} (f : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) (i : Fin m) :
    coordGrad f x i = fderiv ℝ f x (Pi.single i 1) :=
  rfl

/-- Coordinate Hessian `(i, j) ↦ ∂_j (∂_i f)(x)` of `f : (Fin m → ℝ) → ℝ`. -/
def coordHessian {m : ℕ} (f : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun u ↦ coordGrad f u i) x (Pi.single j 1)

/-- Entry evaluation of `coordHessian`. -/
theorem coordHessian_apply {m : ℕ} (f : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) (i j : Fin m) :
    coordHessian f x i j = fderiv ℝ (fun u ↦ coordGrad f u i) x (Pi.single j 1) :=
  rfl

/-- Coordinate Jacobian matrix `(i, j) ↦ ∂_j (F_i)(x)` of `F : (Fin m → ℝ) → (Fin k → ℝ)`. -/
def vecJacobian {m k : ℕ} (F : (Fin m → ℝ) → (Fin k → ℝ)) (x : Fin m → ℝ) :
    Matrix (Fin k) (Fin m) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun u ↦ F u i) x (Pi.single j 1)

/-- Entry evaluation of `vecJacobian`. -/
theorem vecJacobian_apply {m k : ℕ} (F : (Fin m → ℝ) → (Fin k → ℝ)) (x : Fin m → ℝ)
    (i : Fin k) (j : Fin m) :
    vecJacobian F x i j = fderiv ℝ (fun u ↦ F u i) x (Pi.single j 1) :=
  rfl

/-- Fréchet derivative of `f : (Fin m → ℝ) → ℝ` expressed as `dotProductCLM (coordGrad f x)`. -/
theorem fderiv_eq_dotProductCLM {m : ℕ} (f : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) :
    fderiv ℝ f x = dotProductCLM (coordGrad f x) := by
  ext v
  conv_lhs =>
    rw [show v = ∑ j : Fin m, v j • Pi.single j (1 : ℝ) from by ext i; simp [Pi.single_apply],
      map_sum]
  simp [coordGrad, dotProductCLM, mul_comm]

/-- Fréchet derivative of `u ↦ u ⬝ᵥ u` at `x : Fin m → ℝ`. -/
theorem hasFDerivAt_dotProduct_self {m : ℕ} (x : Fin m → ℝ) :
    HasFDerivAt (fun u : Fin m → ℝ ↦ u ⬝ᵥ u) (dotProductCLM ((2 : ℝ) • x)) x := by
  have hsum : HasFDerivAt (∑ i : Fin m, fun u : Fin m → ℝ ↦ u i * u i)
      (∑ i : Fin m, ((2 : ℝ) * x i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i) x :=
    HasFDerivAt.sum fun i _ ↦ by
      have hi := (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin m ↦ ℝ) i).hasFDerivAt (x := x)
      have h2 := hi.mul hi
      rw [show ((2 : ℝ) * x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i =
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i) x •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i +
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i) x •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i from by
        ext w; simp; ring]
      exact h2
  convert hsum using 1
  · ext u; simp [dotProduct]
  · ext w; simp [dotProductCLM, mul_assoc]

/-- Determinant of the Fréchet derivative equals the coordinate Jacobian determinant. -/
theorem det_fderiv_eq_vecJacobian_det {m : ℕ} {F : (Fin m → ℝ) → (Fin m → ℝ)}
    {x : Fin m → ℝ} (hF : DifferentiableAt ℝ F x) :
    (fderiv ℝ F x).det = (vecJacobian F x).det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
  congr 1
  ext i j
  rw [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, vecJacobian, Matrix.of_apply,
    fderiv_apply hF i]
  rfl

/-- Pointwise continuity at `x₀` of the dot product of two functions into `Fin m → ℝ`. -/
theorem continuousAt_dotProduct {m : ℕ} {f g : (Fin m → ℝ) → (Fin m → ℝ)} {x₀ : Fin m → ℝ}
    (hf : ContinuousAt f x₀) (hg : ContinuousAt g x₀) :
    ContinuousAt (fun x ↦ f x ⬝ᵥ g x) x₀ :=
  tendsto_finsetSum _ fun j _ ↦ (continuousAt_pi.mp hf j).mul (continuousAt_pi.mp hg j)

/-! ### 2. Hemisphere Chart Lifts and Sphere Embeddings -/

/-- Appends scalar `s` to `x : Fin m → ℝ` in `EuclideanSpace ℝ (Fin (m + 1))`. -/
def liftVec {m : ℕ} (x : Fin m → ℝ) (s : ℝ) : EuclideanSpace ℝ (Fin (m + 1)) :=
  (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.snoc x s)

/-- Equivalence evaluation of `liftVec`. -/
theorem liftVec_apply_equiv {m : ℕ} (x : Fin m → ℝ) (s : ℝ) :
    (EuclideanSpace.equiv (Fin (m + 1)) ℝ) (liftVec x s) = Fin.snoc x s :=
  rfl

@[simp] theorem liftVec_castSucc {m : ℕ} (x : Fin m → ℝ) (s : ℝ) (i : Fin m) :
    liftVec x s (Fin.castSucc i) = x i := by
  simp [liftVec, Fin.snoc_castSucc]

@[simp] theorem liftVec_last {m : ℕ} (x : Fin m → ℝ) (s : ℝ) :
    liftVec x s (Fin.last m) = s := by
  simp [liftVec, Fin.snoc_last]

@[simp] theorem liftVec_inner {m : ℕ} (x₁ x₂ : Fin m → ℝ) (s₁ s₂ : ℝ) :
    ⟪liftVec x₁ s₁, liftVec x₂ s₂⟫_ℝ = x₁ ⬝ᵥ x₂ + s₁ * s₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
  simp [dotProduct, mul_comm]

/-- Squared Euclidean norm of `liftVec x s`. -/
theorem liftVec_norm_sq {m : ℕ} (x : Fin m → ℝ) (s : ℝ) :
    ‖liftVec x s‖ ^ 2 = x ⬝ᵥ x + s ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, liftVec_inner, sq]

/-- Continuous linear map lifting `(v, s) : (Fin m → ℝ) × ℝ` to
`EuclideanSpace ℝ (Fin (m + 1))`. -/
def liftVecCLM (m : ℕ) : (Fin m → ℝ) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm.toContinuousLinearMap.comp
    ({ toFun := fun p ↦ Fin.snoc p.1 p.2
       map_add' := fun p q ↦ by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
       map_smul' := fun a p ↦ by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
       cont := continuous_pi fun i ↦ Fin.lastCases
         (by simp_rw [Fin.snoc_last]; exact continuous_snd)
         (fun j ↦ by simp_rw [Fin.snoc_castSucc]; exact (continuous_apply j).comp continuous_fst)
           i } : (Fin m → ℝ) × ℝ →L[ℝ] (Fin (m + 1) → ℝ))

@[simp] theorem liftVecCLM_apply {m : ℕ} (p : (Fin m → ℝ) × ℝ) :
    liftVecCLM m p = liftVec p.1 p.2 := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [liftVecCLM, liftVec]

/-- Signed hemisphere lift `x ↦ (x, sgn * √(1 - x ⬝ᵥ x))` into `EuclideanSpace ℝ (Fin (m + 1))`. -/
def hemisphereLift {m : ℕ} (sgn : ℝ) (x : Fin m → ℝ) : EuclideanSpace ℝ (Fin (m + 1)) :=
  liftVec x (sgn * Real.sqrt (1 - x ⬝ᵥ x))

/-- Unfolding formula for `hemisphereLift`. -/
theorem hemisphereLift_def {m : ℕ} (sgn : ℝ) (x : Fin m → ℝ) :
    hemisphereLift sgn x = liftVec x (sgn * Real.sqrt (1 - x ⬝ᵥ x)) :=
  rfl

@[simp] theorem hemisphereLift_castSucc {m : ℕ} (sgn : ℝ) (x : Fin m → ℝ) (i : Fin m) :
    hemisphereLift sgn x (Fin.castSucc i) = x i :=
  liftVec_castSucc x _ i

@[simp] theorem hemisphereLift_last {m : ℕ} (sgn : ℝ) (x : Fin m → ℝ) :
    hemisphereLift sgn x (Fin.last m) = sgn * Real.sqrt (1 - x ⬝ᵥ x) :=
  liftVec_last x _

/-- Upper hemisphere lift `x ↦ (x, √(1 - x ⬝ᵥ x))` into `EuclideanSpace ℝ (Fin (m + 1))`. -/
def upperSphereLift {m : ℕ} (x : Fin m → ℝ) : EuclideanSpace ℝ (Fin (m + 1)) :=
  liftVec x (Real.sqrt (1 - x ⬝ᵥ x))

/-- Unfolding formula for `upperSphereLift`. -/
theorem upperSphereLift_def {m : ℕ} (x : Fin m → ℝ) :
    upperSphereLift x = liftVec x (Real.sqrt (1 - x ⬝ᵥ x)) :=
  rfl

/-- Agreement of `hemisphereLift 1` with `upperSphereLift`. -/
theorem hemisphereLift_one {m : ℕ} (x : Fin m → ℝ) :
    hemisphereLift 1 x = upperSphereLift x := by
  simp [hemisphereLift, upperSphereLift]

@[simp] theorem upperSphereLift_castSucc {m : ℕ} (x : Fin m → ℝ) (i : Fin m) :
    upperSphereLift x (Fin.castSucc i) = x i :=
  liftVec_castSucc x _ i

@[simp] theorem upperSphereLift_last {m : ℕ} (x : Fin m → ℝ) :
    upperSphereLift x (Fin.last m) = Real.sqrt (1 - x ⬝ᵥ x) :=
  liftVec_last x _

/-- Nonvanishing of `hemisphereLift sgn x` whenever `sgn ^ 2 = 1`. -/
theorem hemisphereLift_ne_zero {m : ℕ} {sgn : ℝ} (hsgn : sgn ^ 2 = 1) (x : Fin m → ℝ) :
    hemisphereLift sgn x ≠ 0 := fun h0 ↦ by
  have h1 : 1 ≤ ‖hemisphereLift sgn x‖ ^ 2 := by
    rw [hemisphereLift, liftVec_norm_sq, mul_pow, hsgn, one_mul]
    rcases le_or_gt (x ⬝ᵥ x) 1 with hx | hx
    · rw [Real.sq_sqrt (sub_nonneg.mpr hx)]; linarith
    · rw [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hx.le), zero_pow (by norm_num), add_zero]
      exact hx.le
  rw [h0, norm_zero, zero_pow (by norm_num)] at h1
  linarith

/-- Unit-sphere norm-one property of `hemisphereLift sgn` when `sgn ^ 2 = 1` and `x ⬝ᵥ x ≤ 1`. -/
theorem hemisphereLift_norm_eq_one {m : ℕ} {sgn : ℝ} (hsgn : sgn ^ 2 = 1) {x : Fin m → ℝ}
    (hx : x ⬝ᵥ x ≤ 1) : ‖hemisphereLift sgn x‖ = 1 := by
  have hsq : ‖hemisphereLift sgn x‖ ^ 2 = 1 := by
    rw [hemisphereLift, liftVec_norm_sq, mul_pow, hsgn, one_mul, Real.sq_sqrt (sub_nonneg.mpr hx)]
    ring
  nlinarith [norm_nonneg (hemisphereLift sgn x)]

/-- Unit-sphere norm-one property of `upperSphereLift` when `x ⬝ᵥ x ≤ 1`. -/
theorem upperSphereLift_norm_eq_one {m : ℕ} {x : Fin m → ℝ} (hx : x ⬝ᵥ x ≤ 1) :
    ‖upperSphereLift x‖ = 1 := by
  simpa [hemisphereLift_one] using hemisphereLift_norm_eq_one (sgn := 1) (by norm_num) hx

/-- Globally continuous normalization of `hemisphereLift sgn` into `UnitSphere (m + 1)`. -/
def hemisphereUnit {m : ℕ} (sgn : ℝ) (hsgn : sgn ^ 2 = 1) (x : Fin m → ℝ) : UnitSphere (m + 1) :=
  ⟨‖hemisphereLift sgn x‖⁻¹ • hemisphereLift sgn x, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hemisphereLift_ne_zero hsgn x))])⟩

/-- Globally continuous normalization of `upperSphereLift` into `UnitSphere (m + 1)`. -/
def upperSphereUnit {m : ℕ} (x : Fin m → ℝ) : UnitSphere (m + 1) :=
  hemisphereUnit 1 (by norm_num) x

/-- Characterization of `upperSphereUnit` as `hemisphereUnit 1`. -/
theorem upperSphereUnit_eq {m : ℕ} (x : Fin m → ℝ) :
    upperSphereUnit x = hemisphereUnit 1 (by norm_num) x :=
  rfl

@[simp] theorem hemisphereUnit_coe_of_le {m : ℕ} {sgn : ℝ} (hsgn : sgn ^ 2 = 1) {x : Fin m → ℝ}
    (hx : x ⬝ᵥ x ≤ 1) :
    (hemisphereUnit sgn hsgn x : EuclideanSpace ℝ (Fin (m + 1))) = hemisphereLift sgn x := by
  simp [hemisphereUnit, hemisphereLift_norm_eq_one hsgn hx]

@[simp] theorem upperSphereUnit_coe_of_le {m : ℕ} {x : Fin m → ℝ} (hx : x ⬝ᵥ x ≤ 1) :
    (upperSphereUnit x : EuclideanSpace ℝ (Fin (m + 1))) = upperSphereLift x := by
  simpa [upperSphereUnit, hemisphereLift_one] using
    hemisphereUnit_coe_of_le (sgn := 1) (by norm_num) hx

/-- Global continuity of `hemisphereLift sgn` on `Fin m → ℝ`. -/
theorem continuous_hemisphereLift {m : ℕ} (sgn : ℝ) :
    Continuous (hemisphereLift (m := m) sgn) := by
  unfold hemisphereLift liftVec
  refine (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i)
  · simp_rw [Fin.snoc_last]
    exact continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub
      (continuous_iff_continuousAt.mpr fun _ ↦
        continuousAt_dotProduct continuousAt_id continuousAt_id)))
  · simp_rw [Fin.snoc_castSucc]
    exact continuous_apply j

/-- Global continuity of `hemisphereUnit sgn hsgn` into `UnitSphere (m + 1)`. -/
theorem continuous_hemisphereUnit {m : ℕ} (sgn : ℝ) (hsgn : sgn ^ 2 = 1) :
    Continuous (hemisphereUnit (m := m) sgn hsgn) :=
  let hc := continuous_hemisphereLift (m := m) sgn
  ((hc.norm.inv₀ fun x ↦ norm_ne_zero_iff.mpr (hemisphereLift_ne_zero hsgn x)).smul hc).subtype_mk _

/-- Fréchet derivative of `hemisphereLift sgn` at any `x : Fin m → ℝ` with `x ⬝ᵥ x < 1`. -/
theorem hasFDerivAt_hemisphereLift {m : ℕ} (sgn : ℝ) {x : Fin m → ℝ} (hx : x ⬝ᵥ x < 1) :
    HasFDerivAt (hemisphereLift sgn)
      ((liftVecCLM m).comp ((ContinuousLinearMap.id ℝ (Fin m → ℝ)).prod
        ((-sgn / Real.sqrt (1 - x ⬝ᵥ x)) • dotProductCLM x))) x := by
  have hpos : 0 < 1 - x ⬝ᵥ x := sub_pos.mpr hx
  have hsqrt := (Real.hasDerivAt_sqrt hpos.ne').hasFDerivAt.comp x
    ((hasFDerivAt_dotProduct_self x).const_sub 1)
  have hlast : HasFDerivAt (fun u : Fin m → ℝ ↦ sgn * Real.sqrt (1 - u ⬝ᵥ u))
      ((-sgn / Real.sqrt (1 - x ⬝ᵥ x)) • dotProductCLM x) x := by
    convert hsqrt.const_mul sgn using 1
    · rfl
    · ext v
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, neg_apply,
        dotProductCLM_apply, smul_dotProduct, smul_eq_mul, one_div]
      field_simp [(Real.sqrt_pos.mpr hpos).ne']
  convert (liftVecCLM m).hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk hlast) using 1
  ext u i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [hemisphereLift]

/-! ### 3. Refractor Surface Parametrization and Outward Unit Normal (`(5.7)`–`(5.13)`) -/

/-- Surface parametrization `Γ(x) = ρ(x) • upperSphereLift x` on `Fin m → ℝ`. -/
def refractorSurface {m : ℕ} (ρ : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  ρ x • upperSphereLift x

/-- Unfolding formula for `refractorSurface`. -/
theorem refractorSurface_def {m : ℕ} (ρ : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) :
    refractorSurface ρ x = ρ x • upperSphereLift x :=
  rfl

/-- Fréchet derivative of `refractorSurface ρ` at `x` when `x ⬝ᵥ x < 1` and `ρ` is differentiable
at `x`. -/
theorem hasFDerivAt_refractorSurface {m : ℕ} {ρ : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ}
    (hx : x ⬝ᵥ x < 1) (hρ : DifferentiableAt ℝ ρ x) :
    HasFDerivAt (refractorSurface ρ)
      (ρ x • ((liftVecCLM m).comp ((ContinuousLinearMap.id ℝ (Fin m → ℝ)).prod
          ((-1 / Real.sqrt (1 - x ⬝ᵥ x)) • dotProductCLM x))) +
        (dotProductCLM (coordGrad ρ x)).smulRight (upperSphereLift x)) x := by
  have h1 := hρ.hasFDerivAt
  rw [fderiv_eq_dotProductCLM ρ x] at h1
  exact h1.smul (by simpa only [← funext hemisphereLift_one] using hasFDerivAt_hemisphereLift 1 hx)

/-- Partial derivative `∂_k (refractorSurface ρ)(x)` along coordinate vector `Pi.single k 1`. -/
theorem fderiv_refractorSurface_single {m : ℕ} {ρ : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ}
    (hx : x ⬝ᵥ x < 1) (hρ : DifferentiableAt ℝ ρ x) (k : Fin m) :
    fderiv ℝ (refractorSurface ρ) x (Pi.single k 1) =
      liftVec (ρ x • Pi.single k 1 + coordGrad ρ x k • x)
        (coordGrad ρ x k * Real.sqrt (1 - x ⬝ᵥ x) - ρ x * x k / Real.sqrt (1 - x ⬝ᵥ x)) := by
  rw [(hasFDerivAt_refractorSurface hx hρ).fderiv]
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
    simp [add_comm, div_eq_mul_inv, dotProduct_single]
  ring

/-- Normal-normalization radicand `Q(x, z, p) = z ^ 2 + p ⬝ᵥ p - (p ⬝ᵥ x) ^ 2`. -/
def normalRadicand {m : ℕ} (x : Fin m → ℝ) (z : ℝ) (p : Fin m → ℝ) : ℝ :=
  z ^ 2 + p ⬝ᵥ p - (p ⬝ᵥ x) ^ 2

/-- Definitional unfolding of `normalRadicand`. -/
theorem normalRadicand_def {m : ℕ} (x : Fin m → ℝ) (z : ℝ) (p : Fin m → ℝ) :
    normalRadicand x z p = z ^ 2 + p ⬝ᵥ p - (p ⬝ᵥ x) ^ 2 :=
  rfl

/-- Strict positivity of `normalRadicand x z p` when `x ⬝ᵥ x < 1` and `z ≠ 0`. -/
theorem normalRadicand_pos_of_ne_zero {m : ℕ} {x : Fin m → ℝ} (p : Fin m → ℝ) {z : ℝ}
    (hx : x ⬝ᵥ x < 1) (hz : z ≠ 0) : 0 < normalRadicand x z p := by
  rw [show normalRadicand x z p = z ^ 2 - (x ⬝ᵥ p) ^ 2 + p ⬝ᵥ p by
    rw [normalRadicand_def, dotProduct_comm x p]; ring]
  exact normalRadicand_pos p hx hz

/-- Explicit outward unit normal `ν` to `Γ(x) = ρ(x) X(x)` with slope `p = Dρ(x)`. -/
def refractorOuterNormal {m : ℕ} (x p : Fin m → ℝ) (ρ : ℝ) : EuclideanSpace ℝ (Fin (m + 1)) :=
  (Real.sqrt (normalRadicand x ρ p))⁻¹ •
    liftVec ((ρ + p ⬝ᵥ x) • x - p) (Real.sqrt (1 - x ⬝ᵥ x) * (ρ + p ⬝ᵥ x))

/-- Unfolding formula for `refractorOuterNormal`. -/
theorem refractorOuterNormal_def {m : ℕ} (x p : Fin m → ℝ) (ρ : ℝ) :
    refractorOuterNormal x p ρ =
      (Real.sqrt (normalRadicand x ρ p))⁻¹ •
        liftVec ((ρ + p ⬝ᵥ x) • x - p) (Real.sqrt (1 - x ⬝ᵥ x) * (ρ + p ⬝ᵥ x)) :=
  rfl

@[simp] theorem refractorOuterNormal_castSucc {m : ℕ} (x p : Fin m → ℝ) (ρ : ℝ) (i : Fin m) :
    refractorOuterNormal x p ρ (Fin.castSucc i) =
      ((ρ + p ⬝ᵥ x) * x i - p i) / Real.sqrt (normalRadicand x ρ p) := by
  simp [refractorOuterNormal, div_eq_inv_mul]

@[simp] theorem refractorOuterNormal_last {m : ℕ} (x p : Fin m → ℝ) (ρ : ℝ) :
    refractorOuterNormal x p ρ (Fin.last m) =
      Real.sqrt (1 - x ⬝ᵥ x) * (ρ + p ⬝ᵥ x) / Real.sqrt (normalRadicand x ρ p) := by
  simp [refractorOuterNormal, div_eq_inv_mul]

/-- The explicit outward normal `refractorOuterNormal x p ρ` has Euclidean norm `1`. -/
theorem norm_refractorOuterNormal_eq_one {m : ℕ} {x : Fin m → ℝ} (p : Fin m → ℝ) {ρ : ℝ}
    (hx : x ⬝ᵥ x < 1) (hρ : ρ ≠ 0) : ‖refractorOuterNormal x p ρ‖ = 1 := by
  have hrad := normalRadicand_pos_of_ne_zero p hx hρ
  have hvec_sq :
      ‖liftVec ((ρ + p ⬝ᵥ x) • x - p) (Real.sqrt (1 - x ⬝ᵥ x) * (ρ + p ⬝ᵥ x))‖ ^ 2 =
        normalRadicand x ρ p := by
    rw [liftVec_norm_sq, mul_pow, Real.sq_sqrt (sub_pos.mpr hx).le]
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm x p, normalRadicand_def]
    ring
  have hsq : ‖refractorOuterNormal x p ρ‖ ^ 2 = 1 := by
    rw [refractorOuterNormal, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
      Real.sq_sqrt hrad.le, hvec_sq, inv_mul_cancel₀ hrad.ne']
  nlinarith [norm_nonneg (refractorOuterNormal x p ρ)]

/-- Exact pairing `⟪upperSphereLift x, refractorOuterNormal x p ρ⟫_ℝ = ρ / √Q` (Eq. `(5.10)`). -/
theorem inner_upperSphereLift_refractorOuterNormal {m : ℕ} {x : Fin m → ℝ} (p : Fin m → ℝ)
    (ρ : ℝ) (hx : x ⬝ᵥ x ≤ 1) :
    ⟪upperSphereLift x, refractorOuterNormal x p ρ⟫_ℝ = ρ / Real.sqrt (normalRadicand x ρ p) := by
  rw [upperSphereLift, refractorOuterNormal, real_inner_smul_right, liftVec_inner, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, dotProduct_comm x p, ← mul_assoc, ← sq,
    Real.sq_sqrt (sub_nonneg.mpr hx), div_eq_inv_mul]
  congr 1
  ring

/-- Tangential orthogonality `∂_k Γ(x) · ν = 0` for `refractorOuterNormal` (`(5.7)`–`(5.8)`). -/
theorem orthog_tangent_refractorOuterNormal {m : ℕ} {ρ : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ}
    (hx : x ⬝ᵥ x < 1) (hρ : DifferentiableAt ℝ ρ x) (k : Fin m) :
    ⟪fderiv ℝ (refractorSurface ρ) x (Pi.single k 1),
      refractorOuterNormal x (coordGrad ρ x) (ρ x)⟫_ℝ = 0 := by
  set p := coordGrad ρ x
  have h1x : 0 < 1 - x ⬝ᵥ x := sub_pos.mpr hx
  rw [fderiv_refractorSurface_single hx hρ k, refractorOuterNormal, real_inner_smul_right,
    liftVec_inner]
  have hdot : (ρ x • Pi.single k 1 + p k • x) ⬝ᵥ ((ρ x + p ⬝ᵥ x) • x - p) +
      (p k * Real.sqrt (1 - x ⬝ᵥ x) - ρ x * x k / Real.sqrt (1 - x ⬝ᵥ x)) *
        (Real.sqrt (1 - x ⬝ᵥ x) * (ρ x + p ⬝ᵥ x)) = 0 := by
    simp only [add_dotProduct, smul_dotProduct, dotProduct_sub, dotProduct_smul, single_dotProduct,
      smul_eq_mul, one_mul]
    field_simp [(Real.sqrt_pos.mpr h1x).ne']
    rw [Real.sq_sqrt h1x.le, dotProduct_comm x p]
    ring
  rw [hdot, mul_zero]

/-- Any vector `ν` orthogonal to all tangent vectors `∂_k (refractorSurface ρ)(x)` satisfies the
linear system `(ρ I + Dρ ⊗ x) ν' = ((ρ / s) x - s Dρ) ν_n` (Eq. `(5.8)`). -/
theorem tangent_normal_system_of_orthog {m : ℕ} {ρ : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ}
    (hx : x ⬝ᵥ x < 1) (hρ : DifferentiableAt ℝ ρ x) {ν : EuclideanSpace ℝ (Fin (m + 1))}
    (hOrtho : ∀ k : Fin m, ⟪fderiv ℝ (refractorSurface ρ) x (Pi.single k 1), ν⟫_ℝ = 0) :
    (ρ x • (1 : Matrix (Fin m) (Fin m) ℝ) + Matrix.vecMulVec (coordGrad ρ x) x) *ᵥ
        (fun i ↦ ν (Fin.castSucc i)) =
      ν (Fin.last m) •
        ((ρ x / Real.sqrt (1 - x ⬝ᵥ x)) • x - Real.sqrt (1 - x ⬝ᵥ x) • coordGrad ρ x) := by
  set p := coordGrad ρ x
  set ν' : Fin m → ℝ := fun i ↦ ν (Fin.castSucc i)
  ext k
  have hk := hOrtho k
  rw [fderiv_refractorSurface_single hx hρ k, PiLp.inner_apply, Fin.sum_univ_castSucc] at hk
  simp only [liftVec_castSucc, liftVec_last, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    RCLike.inner_apply, conj_trivial] at hk
  have hsum : ∑ i : Fin m,
      ν (Fin.castSucc i) * (ρ x * (Pi.single k (1 : ℝ) : Fin m → ℝ) i + p k * x i) =
      ρ x * ν' k + (x ⬝ᵥ ν') * p k := by
    simp only [mul_add, Finset.sum_add_distrib, dotProduct]
    congr 1
    · rw [Finset.sum_congr rfl fun i _ ↦ show ν.ofLp i.castSucc * (ρ x * (Pi.single k (1 : ℝ) :
        Fin m → ℝ) i) = ρ x * (ν' i * (Pi.single k (1 : ℝ) : Fin m → ℝ) i) from by ring,
        ← Finset.mul_sum]
      simp [Pi.single_apply]
    · rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp [ν']; ring
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, vecMulVec_mulVec,
    Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  change ∑ i : Fin m,
      ν (Fin.castSucc i) * (ρ x * (Pi.single k (1 : ℝ) : Fin m → ℝ) i + p k * x i) +
    ν (Fin.last m) * (p k * Real.sqrt (1 - x ⬝ᵥ x) - ρ x * x k / Real.sqrt (1 - x ⬝ᵥ x)) = 0
    at hk
  rw [hsum] at hk
  rw [div_mul_eq_mul_div, mul_comm (Real.sqrt _)]
  linarith

/-- Uniqueness of the outward unit normal to `Γ(x) = ρ(x) X(x)`. -/
theorem refractorOuterNormal_unique {m : ℕ} {ρ : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ}
    (hx : x ⬝ᵥ x < 1) (hρ_pos : 0 < ρ x) (hρ : DifferentiableAt ℝ ρ x)
    {ν : EuclideanSpace ℝ (Fin (m + 1))} (hν_norm : ‖ν‖ = 1)
    (hOrtho : ∀ k : Fin m, ⟪fderiv ℝ (refractorSurface ρ) x (Pi.single k 1), ν⟫_ℝ = 0)
    (hOut : 0 < ⟪upperSphereLift x, ν⟫_ℝ) :
    ν = refractorOuterNormal x (coordGrad ρ x) (ρ x) := by
  set p := coordGrad ρ x
  set ν' : Fin m → ℝ := fun i ↦ ν (Fin.castSucc i)
  set νn : ℝ := ν (Fin.last m)
  have hsys := tangent_normal_system_of_orthog hx hρ hOrtho
  change (ρ x • (1 : Matrix (Fin m) (Fin m) ℝ) + Matrix.vecMulVec p x) *ᵥ ν' =
    νn • ((ρ x / Real.sqrt (1 - x ⬝ᵥ x)) • x - Real.sqrt (1 - x ⬝ᵥ x) • p) at hsys
  have h1x : 0 < 1 - x ⬝ᵥ x := sub_pos.mpr hx
  have hs_pos : 0 < Real.sqrt (1 - x ⬝ᵥ x) := Real.sqrt_pos.mpr h1x
  have hunit : ν' ⬝ᵥ ν' + νn ^ 2 = 1 := by
    have hns : ‖ν‖ ^ 2 = 1 := by rw [hν_norm, one_pow]
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_castSucc] at hns
    simpa [dotProduct, sq, ν', νn] using hns
  have hinnerX : ⟪upperSphereLift x, ν⟫_ℝ = x ⬝ᵥ ν' + Real.sqrt (1 - x ⬝ᵥ x) * νn := by
    rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
    simp [upperSphereLift, dotProduct, mul_comm, ν', νn]
  have hrad := normalRadicand_pos_of_ne_zero p hx hρ_pos.ne'
  by_cases hden : ρ x + p ⬝ᵥ x = 0
  · have hdot_x := congrArg (fun v : Fin m → ℝ ↦ x ⬝ᵥ v) hsys
    rw [show x ⬝ᵥ ((ρ x • (1 : Matrix (Fin m) (Fin m) ℝ) + Matrix.vecMulVec p x) *ᵥ ν') =
        (ρ x + p ⬝ᵥ x) * (x ⬝ᵥ ν') by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, vecMulVec_mulVec,
        dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        dotProduct_comm x p]
      ring,
      show x ⬝ᵥ (νn • ((ρ x / Real.sqrt (1 - x ⬝ᵥ x)) • x - Real.sqrt (1 - x ⬝ᵥ x) • p)) =
        νn * (ρ x / Real.sqrt (1 - x ⬝ᵥ x)) by
      rw [dotProduct_smul, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, dotProduct_comm x p]
      field_simp [hs_pos.ne']
      rw [Real.sq_sqrt h1x.le, show p ⬝ᵥ x = -ρ x by linarith]
      ring,
      hden, zero_mul] at hdot_x
    have hνn0 : νn = 0 := (mul_eq_zero.mp hdot_x.symm).resolve_right (div_pos hρ_pos hs_pos).ne'
    have hν'_eq : ν' = (-(x ⬝ᵥ ν') / ρ x) • p := by
      have h1 : ρ x • ν' + (x ⬝ᵥ ν') • p = 0 := by
        simpa [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, vecMulVec_mulVec, hνn0]
          using hsys
      ext i
      have hi := congrFun h1 i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
      field_simp [hρ_pos.ne']
      linarith
    have hnorm_p_sq : (-(x ⬝ᵥ ν') / ρ x) ^ 2 * (p ⬝ᵥ p) = 1 := by
      rw [hνn0, zero_pow (by norm_num), add_zero] at hunit
      rwa [hν'_eq, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        ← sq] at hunit
    have hp_pos : 0 < p ⬝ᵥ p := lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (p i))
      (Ne.symm (fun h0 ↦ by rw [h0, mul_zero] at hnorm_p_sq; norm_num at hnorm_p_sq))
    have hxν' : 0 < x ⬝ᵥ ν' := by rw [hνn0, mul_zero, add_zero] at hinnerX; linarith
    have hc_eq : -(x ⬝ᵥ ν') / ρ x = -(Real.sqrt (normalRadicand x (ρ x) p))⁻¹ := by
      rw [show normalRadicand x (ρ x) p = p ⬝ᵥ p by
        rw [normalRadicand_def, show p ⬝ᵥ x = -ρ x by linarith]; ring]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (-(x ⬝ᵥ ν') / ρ x) ^ 2 =
          ((Real.sqrt (p ⬝ᵥ p))⁻¹) ^ 2 by
        rw [inv_pow, Real.sq_sqrt hp_pos.le]; exact eq_inv_of_mul_eq_one_left hnorm_p_sq) with h | h
      · exfalso
        linarith [div_neg_of_neg_of_pos (neg_lt_zero.mpr hxν') hρ_pos,
          inv_pos.mpr (Real.sqrt_pos.mpr hp_pos)]
      · exact h
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [νn] at hνn0 ⊢; simp [hden, hνn0]
    · change ν' j = _
      rw [show ν' j = (-(x ⬝ᵥ ν') / ρ x) * p j by
          simpa [Pi.smul_apply, smul_eq_mul] using congrFun hν'_eq j,
        hc_eq, refractorOuterNormal_castSucc, hden]
      ring
  · have hν' := tangent_normal_solve hx hρ_pos.ne' hden hsys
    have hdot := spherePoint_dot_normal hx hden hν'
    have hsign_pos : 0 < νn / (ρ x + p ⬝ᵥ x) := pos_of_mul_pos_left
      (by convert (by linarith [hOut, hinnerX, hdot] :
        0 < (νn / Real.sqrt (1 - x ⬝ᵥ x)) * (ρ x / (ρ x + p ⬝ᵥ x))) using 1; ring)
      (div_pos hρ_pos hs_pos).le
    have hratio : νn / (ρ x + p ⬝ᵥ x) =
        Real.sqrt (1 - x ⬝ᵥ x) / Real.sqrt (normalRadicand x (ρ x) p) := by
      rw [← abs_of_pos hsign_pos, abs_div, normal_last_abs_eq hx hρ_pos.ne' hden hν' hunit,
        mul_div_cancel_left₀ _ (abs_ne_zero.mpr hden),
        show normalRadicand x (ρ x) p = ρ x ^ 2 - (x ⬝ᵥ p) ^ 2 + p ⬝ᵥ p by
          rw [normalRadicand_def, dotProduct_comm x p]; ring, Real.sqrt_div h1x.le]
    have hνn_eq : νn = Real.sqrt (1 - x ⬝ᵥ x) * (ρ x + p ⬝ᵥ x) /
        Real.sqrt (normalRadicand x (ρ x) p) := by
      rw [mul_div_right_comm, ← hratio]; field_simp [hden]
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · change νn = _; rw [hνn_eq, refractorOuterNormal_last]
    · change ν' j = _
      rw [congrFun hν' j, hνn_eq, refractorOuterNormal_castSucc]
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp [hs_pos.ne', hden, (Real.sqrt_pos.mpr hrad).ne']

end Papers.arxiv_2603_11092
