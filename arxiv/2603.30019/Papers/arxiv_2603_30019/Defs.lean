module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Reich, "A McKean-Pontrygin
   maximum principle for entropic-regularized optimal transport", arXiv:2603.30019,
   https://arxiv.org/abs/2603.30019v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.HasLaw
public import TauCeti.Analysis.Calculus.Morse.Linearization
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Core Definitions for the McKean--Pontryagin Formulation of Entropic Optimal Transport

This module establishes the shared mathematical definitions, differential operators, and
functionals used throughout the formalization of Sebastian Reich, *"A McKean--Pontrygin maximum
principle for entropic-regularized optimal transport"* (`arXiv:2603.30019`, Sections 1--2).

## Main declarations

- `frobeniusInner` and `frobeniusNormSq`: matrix Frobenius inner product `A : B = tr(Aᵀ B)` and
  squared Frobenius norm `‖A‖_F² = A : A`.
- `weightedNormSq`: weighted squared norm `‖u‖_R² = uᵀ R⁻¹ u` for a matrix `R` on
  `EuclideanSpace ℝ (Fin d)`, together with its Frobenius rank-one identity
  `‖u‖_R² = R⁻¹ : u uᵀ`.
- `spatialGrad`, `spatialHessian`, and `spatialDiv`: spatial gradient `∇_x`, Hessian matrix
  `D_x²`, and divergence `∇_x ·` on `EuclideanSpace ℝ (Fin d)`.
- `HasPushforwardLaw`: weak marginal constraint `(X)_* ρ₀ = μ` equating test-function
  integrals against `ρ₀` and `μ`.
- `controlCost`, `actionFunctional`, `hamiltonian`, and `energyFunctional`: the control cost
  `𝒥(U)`, McKean--Pontryagin action `𝒮(X, P, U, β, ψ)`, Hamiltonian `ℋ(X, P, U, β, ψ)`, and
  conserved energy `ℰ`.

## Source correspondence

- Equations (1)--(3): `controlCost`, `weightedNormSq`, `weightedNormSq_eq_frobeniusInner`.
- Equations (6)--(10): `HasPushforwardLaw`, `actionFunctional`, `hamiltonian`.
- Equation (16): `energyFunctional`.
-/

public section

namespace Papers.arxiv_2603_30019

open MeasureTheory ProbabilityTheory Matrix
open scoped InnerProductSpace Gradient Interval

section MatrixOps

variable {d : ℕ}

/-- Matrix Frobenius inner product `A : B = tr(Aᵀ B)` on `d × d` real matrices. -/
noncomputable def frobeniusInner (A B : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  Matrix.trace (Aᵀ * B)

theorem frobeniusInner_def (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusInner A B = Matrix.trace (Aᵀ * B) := by
  unfold frobeniusInner
  rfl

@[simp]
theorem frobeniusInner_apply (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusInner A B = ∑ i : Fin d, ∑ j : Fin d, A i j * B i j := by
  rw [frobeniusInner_def, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

theorem frobeniusInner_comm (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusInner A B = frobeniusInner B A := by
  simp only [frobeniusInner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

theorem frobeniusInner_zero_left (B : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusInner 0 B = 0 := by
  simp

theorem frobeniusInner_zero_right (A : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusInner A 0 = 0 := by
  simp

theorem frobeniusInner_add_left (A₁ A₂ B : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusInner (A₁ + A₂) B = frobeniusInner A₁ B + frobeniusInner A₂ B := by
  simp only [frobeniusInner_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

theorem frobeniusInner_add_right (A B₁ B₂ : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusInner A (B₁ + B₂) = frobeniusInner A B₁ + frobeniusInner A B₂ := by
  simp only [frobeniusInner_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

theorem frobeniusInner_sub_left (A₁ A₂ B : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusInner (A₁ - A₂) B = frobeniusInner A₁ B - frobeniusInner A₂ B := by
  simp only [frobeniusInner_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem frobeniusInner_sub_right (A B₁ B₂ : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusInner A (B₁ - B₂) = frobeniusInner A B₁ - frobeniusInner A B₂ := by
  simp only [frobeniusInner_apply, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem frobeniusInner_smul_left (c : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusInner (c • A) B = c * frobeniusInner A B := by
  simp only [frobeniusInner_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem frobeniusInner_smul_right (c : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusInner A (c • B) = c * frobeniusInner A B := by
  simp only [frobeniusInner_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Squared Frobenius norm `‖A‖_F² = A : A` of a `d × d` real matrix. -/
noncomputable def frobeniusNormSq (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  frobeniusInner A A

theorem frobeniusNormSq_def (A : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusNormSq A = frobeniusInner A A := by
  unfold frobeniusNormSq
  rfl

@[simp]
theorem frobeniusNormSq_apply (A : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusNormSq A = ∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2 := by
  simp [frobeniusNormSq_def, sq]

theorem frobeniusNormSq_nonneg (A : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ frobeniusNormSq A := by
  rw [frobeniusNormSq_apply]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _

theorem frobeniusNormSq_eq_zero_iff (A : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusNormSq A = 0 ↔ A = 0 := by
  rw [frobeniusNormSq_apply]
  constructor
  · intro h
    ext i j
    have hi : ∑ j' : Fin d, (A i j') ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ Finset.sum_nonneg fun l _ ↦ sq_nonneg _)).mp h i
        (Finset.mem_univ i)
    have hij : (A i j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun l _ ↦ sq_nonneg _)).mp hi j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hij
  · rintro rfl
    simp

/-- Weighted squared norm `‖u‖_R² = uᵀ R⁻¹ u` for `u ∈ EuclideanSpace ℝ (Fin d)`. -/
noncomputable def weightedNormSq (R : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, u i * R⁻¹ i j * u j

theorem weightedNormSq_def (R : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    weightedNormSq R u = ∑ i : Fin d, ∑ j : Fin d, u i * R⁻¹ i j * u j := by
  unfold weightedNormSq
  rfl

@[simp]
theorem weightedNormSq_zero (R : Matrix (Fin d) (Fin d) ℝ) :
    weightedNormSq R 0 = 0 := by
  simp [weightedNormSq_def]

@[simp]
theorem weightedNormSq_one (u : EuclideanSpace ℝ (Fin d)) :
    weightedNormSq (1 : Matrix (Fin d) (Fin d) ℝ) u = ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [weightedNormSq_def, Matrix.one_apply, sq]

/-- Equation (3): for a symmetric matrix `R`, `‖u‖_R² = uᵀ R⁻¹ u = R⁻¹ : u uᵀ`. -/
theorem weightedNormSq_eq_frobeniusInner {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.IsSymm)
    (u : EuclideanSpace ℝ (Fin d)) :
    weightedNormSq R u = frobeniusInner R⁻¹ (Matrix.vecMulVec u u) := by
  have hRinv : R⁻¹.IsSymm := hR.inv
  simp only [weightedNormSq_def, frobeniusInner_apply, Matrix.vecMulVec_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : R⁻¹ i j = R⁻¹ j i := by
    have := congr_fun (congr_fun hRinv i) j
    simpa [Matrix.transpose_apply] using this.symm
  rw [hij]
  ring

/-- Action of a matrix `A` on a vector `u ∈ EuclideanSpace ℝ (Fin d)`. -/
noncomputable def matVec (A : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (A *ᵥ u.ofLp)

theorem matVec_def (A : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    matVec A u = WithLp.toLp 2 (A *ᵥ u.ofLp) := by
  unfold matVec
  rfl

@[simp]
theorem matVec_apply (A : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    matVec A u i = ∑ j : Fin d, A i j * u j := by
  simp [matVec_def, Matrix.mulVec, dotProduct]

@[simp]
theorem matVec_one (u : EuclideanSpace ℝ (Fin d)) :
    matVec (1 : Matrix (Fin d) (Fin d) ℝ) u = u := by
  ext i
  simp [matVec_apply, Matrix.one_apply]

@[simp]
theorem matVec_zero (u : EuclideanSpace ℝ (Fin d)) :
    matVec (0 : Matrix (Fin d) (Fin d) ℝ) u = 0 := by
  ext i
  simp [matVec_apply]

theorem weightedNormSq_eq_inner (R : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    weightedNormSq R u = inner ℝ u (matVec R⁻¹ u) := by
  simp only [weightedNormSq_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, matVec_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem weightedNormSq_pos {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.PosDef)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) :
    0 < weightedNormSq R u := by
  have hRinv : R⁻¹.PosDef := hR.inv
  let x : Fin d →₀ ℝ := Finsupp.equivFunOnFinite.symm u.ofLp
  have hx : x ≠ 0 := by
    intro h0
    apply hu
    ext i
    have hi : x i = 0 := by simp [h0]
    simpa [x] using hi
  have hpos := hRinv.2 hx
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hpos
  have hsum : (∑ i : Fin d, x.sum fun j xj ↦ star (x i) * R⁻¹ i j * xj) =
      weightedNormSq R u := by
    rw [weightedNormSq_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [x]
  rwa [hsum] at hpos

theorem weightedNormSq_nonneg {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.PosDef)
    (u : EuclideanSpace ℝ (Fin d)) :
    0 ≤ weightedNormSq R u := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · exact (weightedNormSq_pos hR hu).le

/-- Directional derivative of `u ↦ (1 / 2) * ‖u‖_R²` for symmetric `R` is `v ↦ ⟨R⁻¹ u, v⟩`. -/
theorem hasFDerivAt_half_weightedNormSq {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.IsSymm)
    (u : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun w ↦ (1 / 2 : ℝ) * weightedNormSq R w)
      (innerSL ℝ (matVec R⁻¹ u)) u := by
  have h_eq : (fun w ↦ (1 / 2 : ℝ) * weightedNormSq R w) =
      fun w ↦ (1 / 2 : ℝ) * inner ℝ w (matVec R⁻¹ w) := by
    ext w
    rw [weightedNormSq_eq_inner]
  rw [h_eq]
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap ∘L
      (Matrix.toLin' R⁻¹).toContinuousLinearMap ∘L
      (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap
  have hL : ∀ w, L w = matVec R⁻¹ w := fun w ↦ rfl
  have hd : HasFDerivAt (fun w ↦ inner ℝ w (L w))
      (fderivInnerCLM ℝ (u, L u) ∘L (ContinuousLinearMap.id ℝ _).prod L) u :=
    (hasFDerivAt_id u).inner ℝ L.hasFDerivAt
  have hd' : HasFDerivAt (fun w ↦ (1 / 2 : ℝ) * inner ℝ w (L w))
      ((1 / 2 : ℝ) • (fderivInnerCLM ℝ (u, L u) ∘L (ContinuousLinearMap.id ℝ _).prod L)) u :=
    hd.const_smul (1 / 2 : ℝ)
  refine hd'.congr_fderiv ?_
  ext v
  have hsymm : inner ℝ (matVec R⁻¹ v) u = inner ℝ (matVec R⁻¹ u) v := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, matVec_apply]
    have hl : ∑ x : Fin d, u.ofLp x * ∑ j : Fin d, R⁻¹ x j * v.ofLp j =
        ∑ x : Fin d, ∑ j : Fin d, u.ofLp x * (R⁻¹ x j * v.ofLp j) :=
      Finset.sum_congr rfl fun x _ ↦ Finset.mul_sum _ _ _
    have hr : ∑ x : Fin d, v.ofLp x * ∑ j : Fin d, R⁻¹ x j * u.ofLp j =
        ∑ x : Fin d, ∑ j : Fin d, v.ofLp x * (R⁻¹ x j * u.ofLp j) :=
      Finset.sum_congr rfl fun x _ ↦ Finset.mul_sum _ _ _
    rw [hl, hr, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hij : R⁻¹ j i = R⁻¹ i j := by
      have := congr_fun (congr_fun hR.inv j) i
      simpa [Matrix.transpose_apply] using this.symm
    rw [hij]
    ring
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, hL, innerSL_apply_apply]
  have hc1 : inner ℝ u (matVec R⁻¹ v) = inner ℝ (matVec R⁻¹ v) u := real_inner_comm _ _
  have hc2 : inner ℝ v (matVec R⁻¹ u) = inner ℝ (matVec R⁻¹ u) v := real_inner_comm _ _
  rw [hc1, hc2, hsymm]
  simp only [smul_eq_mul]
  ring

end MatrixOps

section DifferentialOps

variable {d : ℕ}

/-- Spatial gradient `∇_x f` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def spatialGrad (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  gradient f

theorem spatialGrad_def (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    spatialGrad f = gradient f := by
  unfold spatialGrad
  rfl

@[simp]
theorem spatialGrad_apply (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    spatialGrad f x i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  rw [spatialGrad_def, gradient,
    ← EuclideanSpace.basisFun_repr (𝕜 := ℝ) (ι := Fin d)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ f x)) i,
    OrthonormalBasis.repr_apply_apply, EuclideanSpace.basisFun_apply,
    real_inner_comm, InnerProductSpace.toDual_symm_apply]

/-- Spatial Hessian matrix `D_x² f(x)` with `(i, j)`-entry `∂_i ∂_j f(x)`. -/
noncomputable def spatialHessian (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j : Fin d ↦
    fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)

theorem spatialHessian_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialHessian f x = Matrix.of fun i j : Fin d ↦
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
  unfold spatialHessian
  rfl

@[simp]
theorem spatialHessian_apply (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    spatialHessian f x i j =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
  simp [spatialHessian_def]

/-- Symmetry of the spatial Hessian `D_x² f(x)` for `C²` functions. -/
theorem spatialHessian_isSymm {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f x) :
    (spatialHessian f x).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, spatialHessian_apply]
  have h1 : fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      inner ℝ (TauCeti.hessianOperator f x (EuclideanSpace.single i 1))
        (EuclideanSpace.single j 1) :=
    (TauCeti.inner_hessianOperator_left f x _ _).symm
  have h2 : fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) =
      inner ℝ (TauCeti.hessianOperator f x (EuclideanSpace.single j 1))
        (EuclideanSpace.single i 1) :=
    (TauCeti.inner_hessianOperator_left f x _ _).symm
  have hadj : ContinuousLinearMap.adjoint (TauCeti.hessianOperator f x) =
      TauCeti.hessianOperator f x := hf.isSelfAdjoint_hessianOperator.adjoint_eq
  rw [h1, h2, ← ContinuousLinearMap.adjoint_inner_right, hadj, real_inner_comm]

theorem matVec_spatialHessian_eq_hessianOperator {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (x : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    matVec (spatialHessian f x) v = TauCeti.hessianOperator f x v := by
  ext i
  rw [matVec_apply]
  have hv : v = ∑ j : Fin d, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext k
    simp [Pi.single_apply]
  calc
    ∑ j : Fin d, spatialHessian f x i j * v j
        = ∑ j : Fin d, v j *
            fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [spatialHessian_apply, mul_comm]
    _ = fderiv ℝ (fderiv ℝ f) x
          (∑ j : Fin d, v j • EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
          simp [map_sum, map_smul, smul_eq_mul]
    _ = fderiv ℝ (fderiv ℝ f) x v (EuclideanSpace.single i 1) := by rw [← hv]
    _ = inner ℝ (TauCeti.hessianOperator f x v) (EuclideanSpace.single i 1) := by
          rw [TauCeti.inner_hessianOperator_left]
    _ = TauCeti.hessianOperator f x v i := by
          simp [PiLp.inner_apply, PiLp.single_apply]

/-- Spatial divergence `∇_x · v(x) = ∑_i ∂_{x_i} v_i(x)` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def spatialDiv (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, fderiv ℝ (fun y ↦ v y i) x (EuclideanSpace.single i 1)

theorem spatialDiv_def (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv v x = ∑ i : Fin d, fderiv ℝ (fun y ↦ v y i) x (EuclideanSpace.single i 1) := by
  unfold spatialDiv
  rfl

private noncomputable def coordCLM (d : ℕ) (i : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i ∘L
    (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap

theorem spatialDiv_add {v w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x) :
    spatialDiv (fun y ↦ v y + w y) x = spatialDiv v x + spatialDiv w x := by
  simp only [spatialDiv_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hvi : DifferentiableAt ℝ (fun y ↦ v y i) x := (coordCLM d i).differentiableAt.comp x hv
  have hwi : DifferentiableAt ℝ (fun y ↦ w y i) x := (coordCLM d i).differentiableAt.comp x hw
  have hsum : (fun y ↦ (v y + w y) i) = (fun y ↦ v y i) + (fun y ↦ w y i) := rfl
  rw [hsum, fderiv_add hvi hwi, add_apply]

/-- Product rule `∇_x · (ρ v) = ⟨∇_x ρ, v⟩ + ρ (∇_x · v)`. -/
theorem spatialDiv_smul {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hρ : DifferentiableAt ℝ ρ x) (hv : DifferentiableAt ℝ v x) :
    spatialDiv (fun y ↦ ρ y • v y) x =
      inner ℝ (spatialGrad ρ x) (v x) + ρ x * spatialDiv v x := by
  simp only [spatialDiv_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, spatialGrad_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hvi : DifferentiableAt ℝ (fun y ↦ v y i) x := (coordCLM d i).differentiableAt.comp x hv
  have hprod : (fun y ↦ (ρ y • v y) i) = ρ * fun y ↦ v y i := rfl
  rw [hprod, fderiv_mul hρ hvi, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- Identity `ρ(x) ∇_x log ρ(x) = ∇_x ρ(x)` at points where `ρ(x) > 0`. -/
theorem smul_spatialGrad_log {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hρ : DifferentiableAt ℝ ρ x) (hpos : 0 < ρ x) :
    ρ x • spatialGrad (fun y ↦ Real.log (ρ y)) x = spatialGrad ρ x := by
  ext i
  simp only [PiLp.smul_apply, smul_eq_mul, spatialGrad_apply]
  have hlog : HasFDerivAt (fun y ↦ Real.log (ρ y)) ((ρ x)⁻¹ • fderiv ℝ ρ x) x :=
    (Real.hasDerivAt_log hpos.ne').comp_hasFDerivAt x hρ.hasFDerivAt
  rw [hlog.fderiv, smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

end DifferentialOps

section VariationalDefinitions

variable {d : ℕ} [MeasurableSpace (EuclideanSpace ℝ (Fin d))]

/-- Weak marginal constraint `(X)_* ρ₀ = μ`, corresponding to equations (7)--(8). -/
def HasPushforwardLaw (X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ₀ μ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  Measure.map X ρ₀ = μ

theorem hasPushforwardLaw_iff (X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ₀ μ : Measure (EuclideanSpace ℝ (Fin d))) :
    HasPushforwardLaw X ρ₀ μ ↔ Measure.map X ρ₀ = μ := by
  unfold HasPushforwardLaw
  rfl

/-- Test-function expectation identity `∫ f(X(a)) dρ₀(a) = ∫ f(x) dμ(x)` from (7)--(8). -/
theorem HasPushforwardLaw.integral_comp
    {X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ₀ μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hlaw : HasPushforwardLaw X ρ₀ μ) (hX : AEMeasurable X ρ₀)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : AEStronglyMeasurable f μ) :
    ∫ a, f (X a) ∂ρ₀ = ∫ x, f x ∂μ := by
  rw [hasPushforwardLaw_iff] at hlaw
  rw [← hlaw] at hf ⊢
  exact (integral_map hX hf).symm

/-- Control cost functional `𝒥(U) = (1 / 2) ∫_0^T ∫ ‖U_t(a)‖_R² dρ₀(a) dt` (equation (2)). -/
noncomputable def controlCost (T : ℝ) (R : Matrix (Fin d) (Fin d) ℝ)
    (ρ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (U : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, ∫ a, weightedNormSq R (U t a) ∂ρ₀

theorem controlCost_def (T : ℝ) (R : Matrix (Fin d) (Fin d) ℝ)
    (ρ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (U : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    controlCost T R ρ₀ U =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, ∫ a, weightedNormSq R (U t a) ∂ρ₀ := by
  unfold controlCost
  rfl

/-- McKean--Pontryagin Hamiltonian `ℋ(X, P, U, β, ψ)` (equation (10)). -/
noncomputable def hamiltonian (R S : Matrix (Fin d) (Fin d) ℝ)
    (ρ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (X P U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ a, (inner ℝ (P a) (U a) + frobeniusInner S (spatialHessian ψ (X a)) -
    (1 / 2 : ℝ) * weightedNormSq R (U a) +
    inner ℝ (β (X a)) (P a - spatialGrad ψ (X a))) ∂ρ₀

theorem hamiltonian_def (R S : Matrix (Fin d) (Fin d) ℝ)
    (ρ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (X P U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    hamiltonian R S ρ₀ X P U β ψ =
      ∫ a, (inner ℝ (P a) (U a) + frobeniusInner S (spatialHessian ψ (X a)) -
        (1 / 2 : ℝ) * weightedNormSq R (U a) +
        inner ℝ (β (X a)) (P a - spatialGrad ψ (X a))) ∂ρ₀ := by
  unfold hamiltonian
  rfl

/-- McKean--Pontryagin action functional `𝒮(X, P, U, β, ψ)` (equation (9)). -/
noncomputable def actionFunctional (T : ℝ) (R S : Matrix (Fin d) (Fin d) ℝ)
    (ρ₀ π₀ πT : Measure (EuclideanSpace ℝ (Fin d)))
    (X Xdot P U : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T, ∫ a,
    (inner ℝ (P t a) (Xdot t a - U t a) - frobeniusInner S (spatialHessian (ψ t) (X t a)) +
      (1 / 2 : ℝ) * weightedNormSq R (U t a) -
      inner ℝ (P t a - spatialGrad (ψ t) (X t a)) (β t (X t a))) ∂ρ₀) -
    ∫ a, ψ T (X T a) ∂ρ₀ + ∫ x, ψ T x ∂πT +
    ∫ a, ψ 0 (X 0 a) ∂ρ₀ - ∫ x, ψ 0 x ∂π₀

theorem actionFunctional_def (T : ℝ) (R S : Matrix (Fin d) (Fin d) ℝ)
    (ρ₀ π₀ πT : Measure (EuclideanSpace ℝ (Fin d)))
    (X Xdot P U : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    actionFunctional T R S ρ₀ π₀ πT X Xdot P U β ψ =
      (∫ t in (0 : ℝ)..T, ∫ a,
        (inner ℝ (P t a) (Xdot t a - U t a) - frobeniusInner S (spatialHessian (ψ t) (X t a)) +
          (1 / 2 : ℝ) * weightedNormSq R (U t a) -
          inner ℝ (P t a - spatialGrad (ψ t) (X t a)) (β t (X t a))) ∂ρ₀) -
        ∫ a, ψ T (X T a) ∂ρ₀ + ∫ x, ψ T x ∂πT +
        ∫ a, ψ 0 (X 0 a) ∂ρ₀ - ∫ x, ψ 0 x ∂π₀ := by
  unfold actionFunctional
  rfl

/-- Conserved energy functional `ℰ = ∫ ((1 / 2) ‖U_t‖_R² + Σ : D_x² ψ_t(X_t)) dρ₀` (eq. (16)). -/
noncomputable def energyFunctional (R S : Matrix (Fin d) (Fin d) ℝ)
    (ρ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (X U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ a, ((1 / 2 : ℝ) * weightedNormSq R (U a) +
    frobeniusInner S (spatialHessian ψ (X a))) ∂ρ₀

theorem energyFunctional_def (R S : Matrix (Fin d) (Fin d) ℝ)
    (ρ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (X U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    energyFunctional R S ρ₀ X U ψ =
      ∫ a, ((1 / 2 : ℝ) * weightedNormSq R (U a) +
        frobeniusInner S (spatialHessian ψ (X a))) ∂ρ₀ := by
  unfold energyFunctional
  rfl

end VariationalDefinitions

end Papers.arxiv_2603_30019
