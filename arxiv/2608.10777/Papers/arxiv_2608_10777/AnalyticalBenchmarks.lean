module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bangyan Liao, Chenglei Yu, Yuchen Yang,
   Chuanrui Wang, Zhisheng Song, Peidong Liu, Tailin Wu, "Path Integral Value Matching for
   Linear Quadratic Stochastic Optimal Control", arXiv:2608.10777 (v1),
   https://arxiv.org/abs/2608.10777. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2608_10777.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytical Benchmark Solutions for SOC and Sampling Tasks

This module formalizes the four analytical benchmark settings used to validate Path Integral Value
Matching in `arXiv:2608.10777v1` under standard Lean axioms:

1. **Quadratic Ornstein–Uhlenbeck (OU)**: linear drift, constant diffusion, quadratic running and
   terminal costs, Riccati value function, closed-form linear optimal control, HJB verification
   for any symmetric `C¹` Riccati solution, and an explicit global isotropic Riccati solution.
2. **Linear Ornstein–Uhlenbeck (OU)**: linear drift, constant diffusion, zero running cost, linear
   terminal cost, matrix-exponential costate `ψ(t) = exp((1 - t) Aᵀ) γ`, closed-form open-loop
   optimal control, and unconditional HJB verification.
3. **Cosine Diffusivity Schedule & Gaussian Mixture Model (GMM) Sampling**: exact closed-form
   schedule integral, time-varying GMM marginal parameters, Gaussian component densities,
   posterior responsibilities (nonnegativity and partition of unity), prior Gaussian log-density
   and score, GMM value function, and score-matching optimal control identity.
4. **Many Well Sampling**: double-well/Gaussian terminal potential and exact coordinatewise
   gradient formulas for Many Well and Gaussian coordinates.

## Main declarations

* `Papers.arxiv_2608_10777.quadOUControl`, `quadOUValue`, `quadOU_optimalControl_eq`,
  `isHJBSolution_quadOUValue`, `isotropicRiccatiScalar`, `isHJBSolution_quadOUValue_isotropic`.
* `Papers.arxiv_2608_10777.linearOUControl`, `linearOUPsi`, `linearOUBeta`, `linearOUValue`,
  `hasDerivAt_linearOUPsi`, `linearOU_optimalControl_eq`, `isHJBSolution_linearOUValue`.
* `Papers.arxiv_2608_10777.cosineDiffusivity`, `samplingNoiseCoeff`,
  `intervalIntegral_cosineDiffusivity`, `gmmScaleFactor`, `gmmMeanAt`, `gmmCovAt`,
  `gaussianDensity`, `gmmDensity`, `gmmResponsibility`, `priorGaussianLogProb`,
  `gmmTerminalCost`, `gmmValue`, `gmmControl`, `gmm_optimalControl_eq`.
* `Papers.arxiv_2608_10777.manyWellTerminalCost`, `manyWellControl`,
  `spaceGrad_manyWellTerminalCost_lt`, `spaceGrad_manyWellTerminalCost_ge`.

## Source correspondence

* `chapters/5_appendix.tex`: Problem 1 (Quadratic OU) and Problem 2 (Linear OU).
* `chapters/5_appendix.tex`: Cosine diffusivity schedule, Problem 3 (GMM), and
  Problem 4 (Many Well).

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2608_10777

/-! ### Section 1: Private Euclidean Calculus Helpers -/

section PrivateCalculusHelpers

private def coordCLM {d : ℕ} (i : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
private theorem coordCLM_apply {d : ℕ} (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordCLM i x = x i := rfl
private theorem hasFDerivAt_coord {d : ℕ} (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) (coordCLM i) x := (coordCLM i).hasFDerivAt

private theorem cont_sum {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem euclidean_sum_apply {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) (i : Fin d) : (∑ k ∈ s, f k) i = ∑ k ∈ s, f k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem clm_sum_apply {ι E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι) (f : ι → E →L[ℝ] F) (v : E) :
    (∑ k ∈ s, f k) v = ∑ k ∈ s, f k v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem euclidean_single_apply {d : ℕ} (k i : Fin d) :
    EuclideanSpace.single k (1 : ℝ) i = if i = k then 1 else 0 := by simp [eq_comm]

private theorem continuous_euclidean_of_coord {α : Type*} [TopologicalSpace α] {d : ℕ}
    {f : α → EuclideanSpace ℝ (Fin d)} (hf : ∀ i : Fin d, Continuous (fun a ↦ f a i)) :
    Continuous f := by
  have heq : f = fun a ↦ ∑ i : Fin d, f a i • EuclideanSpace.single i (1 : ℝ) := by
    ext a j; rw [euclidean_sum_apply]; simp
  rw [heq]; exact cont_sum Finset.univ fun i _ ↦ (hf i).smul continuous_const

private def quadFormFDeriv {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, M i j • (x j • coordCLM i + x i • coordCLM j)

private theorem quadFormFDeriv_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    quadFormFDeriv M x v = ∑ i : Fin d, ∑ j : Fin d, M i j * (x j * v i + x i * v j) := by
  unfold quadFormFDeriv; rw [clm_sum_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [clm_sum_apply]; exact Finset.sum_congr rfl fun j _ ↦ by simp [coordCLM_apply, mul_add]

private theorem hasFDerivAt_quadForm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin d) ↦ dotProduct y.ofLp (M *ᵥ y.ofLp))
      (quadFormFDeriv M x) x := by
  have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ dotProduct y.ofLp (M *ᵥ y.ofLp)) =
      fun y ↦ ∑ i : Fin d, ∑ j : Fin d, M i j * (y i * y j) := by
    ext y; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq]; refine HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ ?_
  have hmul : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y i * y j)
      (x j • coordCLM i + x i • coordCLM j) x := by
    convert (hasFDerivAt_coord i x).fun_mul (hasFDerivAt_coord j x) using 1
    ext v; simp [coordCLM_apply, add_comm]
  exact hmul.const_mul (M i j)

private theorem fderiv_quadForm_add_const {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ dotProduct y.ofLp (M *ᵥ y.ofLp) + c) x =
      quadFormFDeriv M x := by
  simpa using ((hasFDerivAt_quadForm M x).fun_add (hasFDerivAt_const c x)).fderiv

private theorem quadFormFDeriv_symm_single {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : Mᵀ = M) (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    quadFormFDeriv M x (EuclideanSpace.single k (1 : ℝ)) = 2 * diffusionAction M x k := by
  rw [quadFormFDeriv_apply]
  have h1 (i j : Fin d) : M i j * (x j * EuclideanSpace.single k (1 : ℝ) i +
        x i * EuclideanSpace.single k (1 : ℝ) j) =
      (if i = k then M i j * x j else 0) + (if j = k then M i j * x i else 0) := by
    rw [euclidean_single_apply k i, euclidean_single_apply k j]; split_ifs <;> ring
  simp_rw [h1, Finset.sum_add_distrib]
  have ha : ∑ i : Fin d, ∑ j : Fin d, (if i = k then M i j * x j else 0) =
      ∑ j : Fin d, M k j * x j := by
    have hinner (i : Fin d) : (∑ j : Fin d, if i = k then M i j * x j else 0) =
        if i = k then ∑ j : Fin d, M i j * x j else 0 := by split_ifs <;> simp
    simp_rw [hinner]; simp
  have hb : ∑ i : Fin d, ∑ j : Fin d, (if j = k then M i j * x i else 0) =
      ∑ i : Fin d, M k i * x i := Finset.sum_congr rfl fun i _ ↦ by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hij : M i k = M k i := by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hM k) i
    rw [hij]
  rw [ha, hb, diffusionAction_apply]; ring

private def quadFormFDeriv2 {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, M i j •
    ((coordCLM j).smulRight (coordCLM i) + (coordCLM i).smulRight (coordCLM j))

private theorem hasFDerivAt_quadFormFDeriv {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : HasFDerivAt (quadFormFDeriv M) (quadFormFDeriv2 M) x := by
  unfold quadFormFDeriv quadFormFDeriv2
  exact HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦
    (((hasFDerivAt_coord j x).smul_const (coordCLM i)).fun_add
      ((hasFDerivAt_coord i x).smul_const (coordCLM j))).const_smul (M i j)

private theorem contDiff_quadForm_add_const {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) :
    ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ dotProduct y.ofLp (M *ᵥ y.ofLp) + c) := by
  have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ dotProduct y.ofLp (M *ᵥ y.ofLp) + c) =
      fun y ↦ (∑ i : Fin d, ∑ j : Fin d, M i j * (coordCLM i y * coordCLM j y)) + c := by
    ext y; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, coordCLM_apply]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq]; refine (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_).add contDiff_const
  exact contDiff_const.mul ((coordCLM i).contDiff.mul (coordCLM j).contDiff)

private theorem hasFDerivAt_quadForm_shift {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (μ x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ dotProduct (y - μ).ofLp (M *ᵥ (y - μ).ofLp))
      (quadFormFDeriv M (x - μ)) x := by
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y - μ)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x := by
    simpa using (hasFDerivAt_id x).fun_sub (hasFDerivAt_const μ x)
  simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
    (hasFDerivAt_quadForm M (x - μ)).comp x hsub

private theorem fderiv_inner_add_const {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪w, y⟫_ℝ + c) x = innerSL ℝ w := by
  simpa using ((innerSL ℝ w).hasFDerivAt.fun_add (hasFDerivAt_const c x)).fderiv

private theorem diffusionAction_one {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    diffusionAction (1 : Matrix (Fin d) (Fin d) ℝ) v = v := by ext i; simp [Matrix.one_apply]
private theorem diffusionAdjointAction_smul_one {d : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    diffusionAdjointAction (c • (1 : Matrix (Fin d) (Fin d) ℝ)) v = c • v := by
  ext i; simp [Matrix.one_apply, eq_comm]
private theorem diffusionAdjointAction_smul {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℝ)
    (c : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    diffusionAdjointAction M (c • v) = c • diffusionAdjointAction M v := by
  ext r; simp [Finset.mul_sum, mul_left_comm]
private theorem ofLp_diffusionAction {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) : (diffusionAction M u).ofLp = M *ᵥ u.ofLp := by
  ext i; simp [diffusionAction_apply, Matrix.mulVec, dotProduct]

private theorem norm_sq_diffusionAdjointAction {d m : ℕ} (σ₀ : Matrix (Fin d) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖diffusionAdjointAction σ₀ v‖ ^ 2 = dotProduct v.ofLp ((σ₀ * σ₀ᵀ) *ᵥ v.ofLp) := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs, diffusionAdjointAction_apply, dotProduct, Matrix.mulVec,
    Matrix.mul_apply, Matrix.transpose_apply]
  have hL : ∑ r : Fin m, (∑ i : Fin d, σ₀ i r * v i) ^ 2 =
      ∑ r : Fin m, ∑ i : Fin d, ∑ j : Fin d, v i * (σ₀ i r * σ₀ j r * v j) :=
    Finset.sum_congr rfl fun r _ ↦ by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hR : ∑ i : Fin d, v i * ∑ j : Fin d, (∑ r : Fin m, σ₀ i r * σ₀ j r) * v j =
      ∑ i : Fin d, ∑ j : Fin d, ∑ r : Fin m, v i * (σ₀ i r * σ₀ j r * v j) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul, Finset.mul_sum]
  rw [hL, hR, Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private theorem fderiv_diffusionAction {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℝ)
    (x v : EuclideanSpace ℝ (Fin m)) : fderiv ℝ (diffusionAction M) x v = diffusionAction M v := by
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ∑ i : Fin d, (∑ r : Fin m, M i r • coordCLM r).smulRight (EuclideanSpace.single i (1 : ℝ))
  have hL_eq : (L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)) = diffusionAction M := by
    ext u k; simp only [L]; rw [clm_sum_apply, euclidean_sum_apply]
    simp only [ContinuousLinearMap.smulRight_apply, PiLp.smul_apply, smul_eq_mul]
    have hstep (i : Fin d) : (∑ r : Fin m, M i r • coordCLM r) u *
        EuclideanSpace.single i (1 : ℝ) k = if k = i then ∑ r : Fin m, M i r * u r else 0 := by
      rw [clm_sum_apply, euclidean_single_apply i k]
      simp only [smul_apply, coordCLM_apply, smul_eq_mul]; split_ifs <;> ring
    simp_rw [hstep]; simp [diffusionAction_apply]
  rw [← hL_eq, L.fderiv]

private theorem fderiv_smul_id {d : ℕ} (c : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ c • y) x v = c • v := by
  have hL := (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).fderiv (x := x)
  exact congr_arg (fun L ↦ L v) hL
private theorem spaceGrad_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    spaceGrad (fun (_ : EuclideanSpace ℝ (Fin d)) (_ : ℝ) ↦ (0 : ℝ)) x t = 0 := by
  ext i; rw [spaceGrad_apply, (hasFDerivAt_const (0 : ℝ) x).fderiv]; simp

end PrivateCalculusHelpers

/-! ### Section 2: Quadratic Ornstein–Uhlenbeck Benchmark -/

section QuadraticOU

variable {d m : ℕ}

/-- Quadratic Ornstein–Uhlenbeck LQ-SOC problem with linear drift `b(x, t) = A x`, constant
diffusion `σ(t) = σ₀`, quadratic running cost `f(x, t) = xᵀ P x`, and quadratic terminal cost
`g(x) = xᵀ Q x`. -/
def quadOUControl (d m : ℕ) (A P Q : Matrix (Fin d) (Fin d) ℝ)
    (σ₀ : Matrix (Fin d) (Fin m) ℝ) : LQOptimalControl d m :=
  { b := fun x _ ↦ diffusionAction A x, σ := fun _ ↦ σ₀,
    f := fun x _ ↦ dotProduct x.ofLp (P *ᵥ x.ofLp), g := fun x ↦ dotProduct x.ofLp (Q *ᵥ x.ofLp) }
/-- Function-level unfolding of `quadOUControl`. -/
theorem quadOUControl_def (d m : ℕ) (A P Q : Matrix (Fin d) (Fin d) ℝ)
    (σ₀ : Matrix (Fin d) (Fin m) ℝ) : quadOUControl d m A P Q σ₀ =
      { b := fun x _ ↦ diffusionAction A x, σ := fun _ ↦ σ₀,
        f := fun x _ ↦ dotProduct x.ofLp (P *ᵥ x.ofLp),
        g := fun x ↦ dotProduct x.ofLp (Q *ᵥ x.ofLp) } := by rfl
/-- Drift evaluation for `quadOUControl`. -/
@[simp, grind =] theorem quadOUControl_b (A P Q : Matrix (Fin d) (Fin d) ℝ)
    (σ₀ : Matrix (Fin d) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (quadOUControl d m A P Q σ₀).b x t = diffusionAction A x := by rfl
/-- Diffusion evaluation for `quadOUControl`. -/
@[simp, grind =] theorem quadOUControl_σ (A P Q : Matrix (Fin d) (Fin d) ℝ)
    (σ₀ : Matrix (Fin d) (Fin m) ℝ) (t : ℝ) : (quadOUControl d m A P Q σ₀).σ t = σ₀ := by rfl
/-- Running cost evaluation for `quadOUControl`. -/
@[simp, grind =] theorem quadOUControl_f (A P Q : Matrix (Fin d) (Fin d) ℝ)
    (σ₀ : Matrix (Fin d) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (quadOUControl d m A P Q σ₀).f x t = dotProduct x.ofLp (P *ᵥ x.ofLp) := by rfl
/-- Terminal cost evaluation for `quadOUControl`. -/
@[simp, grind =] theorem quadOUControl_g (A P Q : Matrix (Fin d) (Fin d) ℝ)
    (σ₀ : Matrix (Fin d) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (quadOUControl d m A P Q σ₀).g x = dotProduct x.ofLp (Q *ᵥ x.ofLp) := by rfl

/-- Spatial Fréchet derivative `∇_x b(x, t) v = A v` of the Quadratic OU base drift. -/
theorem fderiv_quadOUControl_b (A P Q : Matrix (Fin d) (Fin d) ℝ) (σ₀ : Matrix (Fin d) (Fin m) ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    fderiv ℝ (fun y ↦ (quadOUControl d m A P Q σ₀).b y t) x v = diffusionAction A v :=
  fderiv_diffusionAction A x v

/-- Spatial gradient of the quadratic running cost `f(x, t) = xᵀ P x` for symmetric `P`. -/
theorem spaceGrad_quadOUControl_f (A P Q : Matrix (Fin d) (Fin d) ℝ)
    (σ₀ : Matrix (Fin d) (Fin m) ℝ) (hP : Pᵀ = P) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    spaceGrad (quadOUControl d m A P Q σ₀).f x t = (2 : ℝ) • diffusionAction P x := by
  ext k; rw [spaceGrad_apply, PiLp.smul_apply, smul_eq_mul]
  change fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ dotProduct y.ofLp (P *ᵥ y.ofLp)) x
    (EuclideanSpace.single k (1 : ℝ)) = 2 * diffusionAction P x k
  rw [(hasFDerivAt_quadForm P x).fderiv, quadFormFDeriv_symm_single hP]

/-- Spatial gradient of the quadratic terminal cost `g(x) = xᵀ Q x` for symmetric `Q`. -/
theorem spaceGrad_quadOUControl_g (A P Q : Matrix (Fin d) (Fin d) ℝ)
    (σ₀ : Matrix (Fin d) (Fin m) ℝ) (hQ : Qᵀ = Q) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    spaceGrad (fun y _ ↦ (quadOUControl d m A P Q σ₀).g y) x t =
      (2 : ℝ) • diffusionAction Q x := by
  ext k; rw [spaceGrad_apply, PiLp.smul_apply, smul_eq_mul]
  change fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ dotProduct y.ofLp (Q *ᵥ y.ofLp)) x
    (EuclideanSpace.single k (1 : ℝ)) = 2 * diffusionAction Q x k
  rw [(hasFDerivAt_quadForm Q x).fderiv, quadFormFDeriv_symm_single hQ]

/-- Quadratic OU analytical value function `V(x, t) = xᵀ F_t x + ∫_t^1 tr(σ₀ σ₀ᵀ F_s) ds`. -/
def quadOUValue (F : ℝ → Matrix (Fin d) (Fin d) ℝ) (σ₀ : Matrix (Fin d) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  dotProduct x.ofLp (F t *ᵥ x.ofLp) + ∫ s in t..(1 : ℝ), Matrix.trace (σ₀ * σ₀ᵀ * F s)
/-- Function-level unfolding of `quadOUValue`. -/
theorem quadOUValue_def (F : ℝ → Matrix (Fin d) (Fin d) ℝ) (σ₀ : Matrix (Fin d) (Fin m) ℝ) :
    quadOUValue F σ₀ = fun x t ↦ dotProduct x.ofLp (F t *ᵥ x.ofLp) +
      ∫ s in t..(1 : ℝ), Matrix.trace (σ₀ * σ₀ᵀ * F s) := by rfl
/-- Pointwise evaluation of `quadOUValue`. -/
@[simp, grind =] theorem quadOUValue_apply (F : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (σ₀ : Matrix (Fin d) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    quadOUValue F σ₀ x t = dotProduct x.ofLp (F t *ᵥ x.ofLp) +
      ∫ s in t..(1 : ℝ), Matrix.trace (σ₀ * σ₀ᵀ * F s) := by rfl

/-- Spatial gradient `∇_x V(x, t) = 2 F_t x` of `quadOUValue` when `F t` is symmetric. -/
theorem spaceGrad_quadOUValue (F : ℝ → Matrix (Fin d) (Fin d) ℝ) (σ₀ : Matrix (Fin d) (Fin m) ℝ)
    {t : ℝ} (hF : (F t)ᵀ = F t) (x : EuclideanSpace ℝ (Fin d)) :
    spaceGrad (quadOUValue F σ₀) x t = (2 : ℝ) • diffusionAction (F t) x := by
  ext k; rw [spaceGrad_apply, PiLp.smul_apply, smul_eq_mul]
  change fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ dotProduct y.ofLp (F t *ᵥ y.ofLp) +
      ∫ s in t..(1 : ℝ), Matrix.trace (σ₀ * σ₀ᵀ * F s)) x
    (EuclideanSpace.single k (1 : ℝ)) = 2 * diffusionAction (F t) x k
  rw [fderiv_quadForm_add_const, quadFormFDeriv_symm_single hF]

/-- Analytical optimal feedback control `u*(x, t) = -2 σ₀ᵀ F_t x` for Quadratic OU. -/
theorem quadOU_optimalControl_eq (A P Q : Matrix (Fin d) (Fin d) ℝ)
    (σ₀ : Matrix (Fin d) (Fin m) ℝ) (F : ℝ → Matrix (Fin d) (Fin d) ℝ) {t : ℝ} (hF : (F t)ᵀ = F t)
    (x : EuclideanSpace ℝ (Fin d)) :
    optimalControl (quadOUControl d m A P Q σ₀).σ (quadOUValue F σ₀) x t =
      -(2 : ℝ) • diffusionAdjointAction σ₀ (diffusionAction (F t) x) := by
  ext r; rw [optimalControl_def]
  simp [quadOUControl_σ, spaceGrad_quadOUValue F σ₀ hF x, diffusionAdjointAction_smul, neg_smul]

/-- Diffusion Hessian trace `tr(σ₀ σ₀ᵀ ∇²_x V(x, t)) = 2 tr(σ₀ σ₀ᵀ F_t)` for symmetric `F t`. -/
theorem diffusionHessianTrace_quadOUValue (σ₀ : Matrix (Fin d) (Fin m) ℝ)
    (F : ℝ → Matrix (Fin d) (Fin d) ℝ) {t : ℝ} (hF : (F t)ᵀ = F t)
    (x : EuclideanSpace ℝ (Fin d)) :
    diffusionHessianTrace (fun _ ↦ σ₀) (quadOUValue F σ₀) x t =
      2 * Matrix.trace (σ₀ * σ₀ᵀ * F t) := by
  rw [diffusionHessianTrace_apply]
  have hhess (i j : Fin d) :
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ quadOUValue F σ₀ z t) y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single j 1) = 2 * F t i j := by
    have hgrad : (fun y ↦ fderiv ℝ (fun z ↦ quadOUValue F σ₀ z t) y (EuclideanSpace.single i 1)) =
        fun y ↦ 2 * diffusionAction (F t) y i := by
      ext y
      change fderiv ℝ (fun z ↦ dotProduct z.ofLp (F t *ᵥ z.ofLp) +
          ∫ s in t..(1 : ℝ), Matrix.trace (σ₀ * σ₀ᵀ * F s)) y
        (EuclideanSpace.single i 1) = 2 * diffusionAction (F t) y i
      rw [fderiv_quadForm_add_const, quadFormFDeriv_symm_single hF]
    rw [hgrad]
    have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ 2 * diffusionAction (F t) y i)
        ((2 : ℝ) • ∑ k : Fin d, F t i k • coordCLM k) x := by
      simp_rw [diffusionAction_apply]
      exact (HasFDerivAt.fun_sum fun k _ ↦ (hasFDerivAt_coord k x).const_mul (F t i k)).const_mul 2
    rw [hd.fderiv]; simp only [smul_apply, smul_eq_mul]; rw [clm_sum_apply]
    simp [coordCLM_apply]
  simp_rw [hhess, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : F t i j = F t j i := by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hF j) i
  rw [hij]; ring

private theorem hasDerivAt_quadOUValue {F F' : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (σ₀ : Matrix (Fin d) (Fin m) ℝ) (hF_deriv : ∀ t i j, HasDerivAt (fun s ↦ F s i j) (F' t i j) t)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s ↦ quadOUValue F σ₀ x s)
      (dotProduct x.ofLp (F' t *ᵥ x.ofLp) - Matrix.trace (σ₀ * σ₀ᵀ * F t)) t := by
  have hF_cont : ∀ i j, Continuous (fun s ↦ F s i j) :=
    fun i j ↦ continuous_iff_continuousAt.mpr fun s ↦ (hF_deriv s i j).continuousAt
  have hquad : HasDerivAt (fun s ↦ dotProduct x.ofLp (F s *ᵥ x.ofLp))
      (dotProduct x.ofLp (F' t *ᵥ x.ofLp)) t := by
    have h1 : (fun s ↦ dotProduct x.ofLp (F s *ᵥ x.ofLp)) =
        fun s ↦ ∑ i : Fin d, ∑ j : Fin d, x i * (F s i j * x j) := by
      ext s; simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
    have h2 : dotProduct x.ofLp (F' t *ᵥ x.ofLp) =
        ∑ i : Fin d, ∑ j : Fin d, x i * (F' t i j * x j) := by
      simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [h1, h2]; exact HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      ((hF_deriv t i j).mul_const (x j)).const_mul (x i)
  have htr_cont : Continuous (fun s ↦ Matrix.trace (σ₀ * σ₀ᵀ * F s)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact cont_sum Finset.univ fun i _ ↦ cont_sum Finset.univ fun j _ ↦
      continuous_const.mul (hF_cont j i)
  have hint := intervalIntegral.integral_hasDerivAt_left (htr_cont.intervalIntegrable t 1)
    (htr_cont.stronglyMeasurableAtFilter volume (𝓝 t)) htr_cont.continuousAt
  simpa [quadOUValue_apply, sub_eq_add_neg] using hquad.fun_add hint

/-- **Quadratic OU Riccati HJB Theorem**: if `F` is a continuously differentiable symmetric
matrix-valued solution to the backward matrix Riccati differential equation on `[0, 1]` with
terminal condition `F 1 = Q`, then `quadOUValue F σ₀` is a classical `C^{1,2}` HJB solution for
`quadOUControl d m A P Q σ₀`. -/
theorem isHJBSolution_quadOUValue (A P Q : Matrix (Fin d) (Fin d) ℝ)
    (σ₀ : Matrix (Fin d) (Fin m) ℝ) (F F' : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hF_deriv : ∀ t i j, HasDerivAt (fun s ↦ F s i j) (F' t i j) t)
    (hF'_cont : ∀ i j, Continuous (fun t ↦ F' t i j)) (hF_symm : ∀ t, (F t)ᵀ = F t)
    (hF_one : F 1 = Q) (hRiccati : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      F' t + Aᵀ * F t + F t * A - (2 : ℝ) • (F t * σ₀ * σ₀ᵀ * F t) + P = 0) :
    IsHJBSolution (quadOUControl d m A P Q σ₀) (quadOUValue F σ₀) := by
  have hF_cont : ∀ i j, Continuous (fun t ↦ F t i j) :=
    fun i j ↦ continuous_iff_continuousAt.mpr fun t ↦ (hF_deriv t i j).continuousAt
  rw [isHJBSolution_iff]; refine ⟨⟨fun x t ↦
    (hasDerivAt_quadOUValue σ₀ hF_deriv x t).differentiableAt, ?_,
    fun t ↦ contDiff_quadForm_add_const (F t) _, ?_, ?_⟩,
    fun x ↦ by simp [quadOUValue_apply, quadOUControl_g, hF_one], ?_⟩
  · have heq : (Function.uncurry fun t x ↦ deriv (fun s ↦ quadOUValue F σ₀ x s) t) =
        fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          (∑ i : Fin d, ∑ j : Fin d, p.2 i * (F' p.1 i j * p.2 j)) -
            Matrix.trace (σ₀ * σ₀ᵀ * F p.1) := by
      ext ⟨t, x⟩; rw [Function.uncurry_apply_pair, (hasDerivAt_quadOUValue σ₀ hF_deriv x t).deriv]
      simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [heq]; refine (cont_sum Finset.univ fun i _ ↦ cont_sum Finset.univ fun j _ ↦ ?_).sub ?_
    · exact ((coordCLM i).continuous.comp continuous_snd).mul
        (((hF'_cont i j).comp continuous_fst).mul ((coordCLM j).continuous.comp continuous_snd))
    · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      exact cont_sum Finset.univ fun i _ ↦ cont_sum Finset.univ fun j _ ↦
        continuous_const.mul ((hF_cont j i).comp continuous_fst)
  · have heq : (Function.uncurry fun t x ↦ fderiv ℝ (fun y ↦ quadOUValue F σ₀ y t) x) =
        fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ quadFormFDeriv (F p.1) p.2 :=
      funext fun ⟨t, x⟩ ↦ fderiv_quadForm_add_const (F t) _ x
    rw [heq]; unfold quadFormFDeriv
    exact cont_sum Finset.univ fun i _ ↦ cont_sum Finset.univ fun j _ ↦
      ((hF_cont i j).comp continuous_fst).smul
        ((((coordCLM j).continuous.comp continuous_snd).smul continuous_const).add
          (((coordCLM i).continuous.comp continuous_snd).smul continuous_const))
  · have heq : (Function.uncurry fun t x ↦
          fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ quadOUValue F σ₀ z t) y) x) =
        fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ quadFormFDeriv2 (F p.1) := by
      funext ⟨t, x⟩
      have h1 : (fun y ↦ fderiv ℝ (fun z ↦ quadOUValue F σ₀ z t) y) = quadFormFDeriv (F t) :=
        funext fun y ↦ fderiv_quadForm_add_const (F t) _ y
      rw [Function.uncurry_apply_pair, h1, (hasFDerivAt_quadFormFDeriv (F t) x).fderiv]
    rw [heq]; unfold quadFormFDeriv2
    exact cont_sum Finset.univ fun i _ ↦ cont_sum Finset.univ fun j _ ↦
      ((hF_cont i j).comp continuous_fst).smul continuous_const
  · intro x t ht
    rw [timeDeriv_apply, (hasDerivAt_quadOUValue σ₀ hF_deriv x t).deriv,
      spaceGrad_quadOUValue F σ₀ (hF_symm t) x, quadOUControl_b, quadOUControl_f,
      quadOU_optimalControl_eq A P Q σ₀ F (hF_symm t) x]
    have hhess : diffusionHessianTrace (quadOUControl d m A P Q σ₀).σ (quadOUValue F σ₀) x t =
        2 * Matrix.trace (σ₀ * σ₀ᵀ * F t) :=
      diffusionHessianTrace_quadOUValue σ₀ F (hF_symm t) x
    have hFt : F t *ᵥ x.ofLp = x.ofLp ᵥ* F t := by
      conv_lhs => rw [← hF_symm t]
      exact Matrix.mulVec_transpose (F t) x.ofLp
    have hdrift : ⟪(2 : ℝ) • diffusionAction (F t) x, diffusionAction A x⟫_ℝ =
        dotProduct x.ofLp ((Aᵀ * F t) *ᵥ x.ofLp) + dotProduct x.ofLp ((F t * A) *ᵥ x.ofLp) := by
      have hinner : ⟪diffusionAction (F t) x, diffusionAction A x⟫_ℝ =
          dotProduct (A *ᵥ x.ofLp) (F t *ᵥ x.ofLp) := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        change ∑ i : Fin d, (diffusionAction A x).ofLp i * (diffusionAction (F t) x).ofLp i = _
        rw [ofLp_diffusionAction, ofLp_diffusionAction]; rfl
      have h1 : dotProduct (A *ᵥ x.ofLp) (F t *ᵥ x.ofLp) =
          dotProduct x.ofLp ((Aᵀ * F t) *ᵥ x.ofLp) := by
        have hAt : A *ᵥ x.ofLp = x.ofLp ᵥ* Aᵀ := by
          rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
        rw [hAt, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      have h2 : dotProduct (A *ᵥ x.ofLp) (F t *ᵥ x.ofLp) =
          dotProduct x.ofLp ((F t * A) *ᵥ x.ofLp) := by
        rw [dotProduct_comm, hFt, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      rw [inner_smul_left, conj_trivial, hinner]; linarith
    have hctrl : ‖-(2 : ℝ) • diffusionAdjointAction σ₀ (diffusionAction (F t) x)‖ ^ 2 =
        4 * dotProduct x.ofLp ((F t * σ₀ * σ₀ᵀ * F t) *ᵥ x.ofLp) := by
      rw [neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
        norm_sq_diffusionAdjointAction, ofLp_diffusionAction, hFt, ← Matrix.dotProduct_mulVec,
        ← hFt]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]; ring
    rw [hhess, hdrift, hctrl]
    have hric := congr_arg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ dotProduct x.ofLp (M *ᵥ x.ofLp))
      (hRiccati t ht)
    simp only [Matrix.zero_mulVec, dotProduct_zero, Matrix.add_mulVec, Matrix.sub_mulVec,
      Matrix.smul_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hric
    linarith

/-- Closed-form scalar Riccati solution `r(t)` solving `r'(t) + 2 a r(t) - 2 r(t)^2 + p = 0`
with `r(1) = q` on all of `ℝ` whenever `0 < p` and `q` is between `(a ± √(a^2 + 2 p)) / 2`. -/
def isotropicRiccatiScalar (a p q t : ℝ) : ℝ :=
  let Δ := Real.sqrt (a ^ 2 + 2 * p)
  let rPlus := (a + Δ) / 2
  let rMinus := (a - Δ) / 2
  let u := (q - rMinus) / (rPlus - q) * Real.exp (2 * Δ * (1 - t))
  (rMinus + rPlus * u) / (1 + u)
/-- Function-level unfolding of `isotropicRiccatiScalar`. -/
theorem isotropicRiccatiScalar_def (a p q : ℝ) : isotropicRiccatiScalar a p q = fun t ↦
    let Δ := Real.sqrt (a ^ 2 + 2 * p); let rPlus := (a + Δ) / 2; let rMinus := (a - Δ) / 2
    let u := (q - rMinus) / (rPlus - q) * Real.exp (2 * Δ * (1 - t))
    (rMinus + rPlus * u) / (1 + u) := by rfl
/-- Pointwise evaluation of `isotropicRiccatiScalar`. -/
@[simp, grind =] theorem isotropicRiccatiScalar_apply (a p q t : ℝ) :
    isotropicRiccatiScalar a p q t =
      let Δ := Real.sqrt (a ^ 2 + 2 * p); let rPlus := (a + Δ) / 2; let rMinus := (a - Δ) / 2
      let u := (q - rMinus) / (rPlus - q) * Real.exp (2 * Δ * (1 - t))
      (rMinus + rPlus * u) / (1 + u) := by rfl

private theorem riccati_frac_identity {a p Δ rPlus rMinus u : ℝ} (hsum : rPlus + rMinus = a)
    (hdiff : rPlus - rMinus = Δ) (hprod : 2 * rPlus * rMinus = -p) (hu : 1 + u ≠ 0) :
    (rPlus * (-2 * Δ * u) * (1 + u) - (rMinus + rPlus * u) * (-2 * Δ * u)) / (1 + u) ^ 2 =
      2 * ((rMinus + rPlus * u) / (1 + u)) ^ 2 -
        2 * a * ((rMinus + rPlus * u) / (1 + u)) - p := by
  have hp_eq : p = -(2 * rPlus * rMinus) := by linarith
  rw [← hsum, ← hdiff, hp_eq]; field_simp [hu]; ring

/-- Global HJB verification for the isotropic Quadratic OU benchmark
(`A = a I`, `P = p I`, `Q = q I`, `σ₀ = I`), covering both Easy and Hard parameter regimes. -/
theorem isHJBSolution_quadOUValue_isotropic (d : ℕ) {a p q : ℝ} (hp : 0 < p)
    (hq_lo : (a - Real.sqrt (a ^ 2 + 2 * p)) / 2 < q)
    (hq_hi : q < (a + Real.sqrt (a ^ 2 + 2 * p)) / 2) :
    IsHJBSolution
      (quadOUControl d d (a • (1 : Matrix (Fin d) (Fin d) ℝ)) (p • (1 : Matrix (Fin d) (Fin d) ℝ))
        (q • (1 : Matrix (Fin d) (Fin d) ℝ)) (1 : Matrix (Fin d) (Fin d) ℝ))
      (quadOUValue (fun t ↦ isotropicRiccatiScalar a p q t • (1 : Matrix (Fin d) (Fin d) ℝ))
        (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  set Δ := Real.sqrt (a ^ 2 + 2 * p)
  set rPlus := (a + Δ) / 2
  set rMinus := (a - Δ) / 2
  set c := (q - rMinus) / (rPlus - q)
  have hΔsq : Δ ^ 2 = a ^ 2 + 2 * p := Real.sq_sqrt (by nlinarith)
  have hsum_r : rPlus + rMinus = a := by dsimp [rPlus, rMinus]; ring
  have hdiff_r : rPlus - rMinus = Δ := by dsimp [rPlus, rMinus]; ring
  have hprod_r : 2 * rPlus * rMinus = -p := by
    have hmul : 2 * rPlus * rMinus = (a ^ 2 - Δ ^ 2) / 2 := by dsimp [rPlus, rMinus]; ring
    linarith [hΔsq]
  have hcpos : 0 < c := div_pos (sub_pos.mpr hq_lo) (sub_pos.mpr hq_hi)
  have hden_pos (t : ℝ) : 0 < 1 + c * Real.exp (2 * Δ * (1 - t)) := by
    linarith [mul_pos hcpos (Real.exp_pos (2 * Δ * (1 - t)))]
  have hr_deriv (t : ℝ) : HasDerivAt (isotropicRiccatiScalar a p q)
      (2 * isotropicRiccatiScalar a p q t ^ 2 - 2 * a * isotropicRiccatiScalar a p q t - p) t := by
    have hu : HasDerivAt (fun s ↦ c * Real.exp (2 * Δ * (1 - s)))
        (-2 * Δ * (c * Real.exp (2 * Δ * (1 - t)))) t := by
      have h1 : HasDerivAt (fun s ↦ 1 - s) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      have hlin : HasDerivAt (fun s ↦ 2 * Δ * (1 - s)) (-2 * Δ) t := by
        simpa [mul_neg, mul_one] using h1.const_mul (2 * Δ)
      convert hlin.exp.const_mul c using 1; ring
    have hnum : HasDerivAt (fun s ↦ rMinus + rPlus * (c * Real.exp (2 * Δ * (1 - s))))
        (rPlus * (-2 * Δ * (c * Real.exp (2 * Δ * (1 - t))))) t := by
      simpa using (hasDerivAt_const t rMinus).fun_add (hu.const_mul rPlus)
    have hden : HasDerivAt (fun s ↦ 1 + c * Real.exp (2 * Δ * (1 - s)))
        (-2 * Δ * (c * Real.exp (2 * Δ * (1 - t)))) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_add hu
    have hq := hnum.fun_div hden (ne_of_gt (hden_pos t))
    have hval := riccati_frac_identity hsum_r hdiff_r hprod_r (ne_of_gt (hden_pos t))
    have hiso : (rMinus + rPlus * (c * Real.exp (2 * Δ * (1 - t)))) /
        (1 + c * Real.exp (2 * Δ * (1 - t))) = isotropicRiccatiScalar a p q t := rfl
    rw [hiso] at hval; simpa only [isotropicRiccatiScalar_def, hval] using hq
  have hr_cont : Continuous (isotropicRiccatiScalar a p q) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hr_deriv t).continuousAt
  refine isHJBSolution_quadOUValue (a • 1) (p • 1) (q • 1) 1
    (fun t ↦ isotropicRiccatiScalar a p q t • 1)
    (fun t ↦ (2 * isotropicRiccatiScalar a p q t ^ 2 -
      2 * a * isotropicRiccatiScalar a p q t - p) • 1)
    (fun t i j ↦ by simp only [Matrix.smul_apply, smul_eq_mul]; exact (hr_deriv t).mul_const _)
    (fun i j ↦ by
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact (((continuous_const.mul (hr_cont.pow 2)).sub
        (continuous_const.mul hr_cont)).sub continuous_const).mul continuous_const)
    (fun t ↦ by ext i j; simp [Matrix.one_apply, eq_comm]) ?_
    (fun t _ ↦ by
      ext i j; simp [Matrix.one_apply, Matrix.transpose_smul, Matrix.transpose_one]
      split_ifs <;> ring)
  have hr1 : isotropicRiccatiScalar a p q 1 = q := by
    change (rMinus + rPlus * (c * Real.exp (2 * Δ * (1 - 1)))) /
      (1 + c * Real.exp (2 * Δ * (1 - 1))) = q
    rw [sub_self, mul_zero, Real.exp_zero, mul_one]
    have hsub : rPlus - q ≠ 0 := ne_of_gt (sub_pos.mpr hq_hi)
    have hden1 : 1 + c ≠ 0 := by linarith
    dsimp [c] at hden1 ⊢; field_simp [hsub, hden1]; ring
  rw [hr1]

end QuadraticOU

/-! ### Section 3: Linear Ornstein–Uhlenbeck Benchmark -/

section LinearOU
variable {d m : ℕ}

/-- Linear Ornstein–Uhlenbeck LQ-SOC problem with linear drift `b(x, t) = A x`, constant diffusion
`σ(t) = σ₀`, zero running cost `f(x, t) = 0`, and linear terminal cost `g(x) = ⟪γ, x⟫`. -/
def linearOUControl (d m : ℕ) (A : Matrix (Fin d) (Fin d) ℝ)
    (σ₀ : Matrix (Fin d) (Fin m) ℝ) (γ : EuclideanSpace ℝ (Fin d)) : LQOptimalControl d m :=
  { b := fun x _ ↦ diffusionAction A x, σ := fun _ ↦ σ₀, f := fun _ _ ↦ 0, g := fun x ↦ ⟪γ, x⟫_ℝ }
/-- Function-level unfolding of `linearOUControl`. -/
theorem linearOUControl_def (d m : ℕ) (A : Matrix (Fin d) (Fin d) ℝ)
    (σ₀ : Matrix (Fin d) (Fin m) ℝ) (γ : EuclideanSpace ℝ (Fin d)) :
    linearOUControl d m A σ₀ γ =
      { b := fun x _ ↦ diffusionAction A x, σ := fun _ ↦ σ₀,
        f := fun _ _ ↦ 0, g := fun x ↦ ⟪γ, x⟫_ℝ } := by rfl
/-- Drift evaluation for `linearOUControl`. -/
@[simp, grind =] theorem linearOUControl_b (A : Matrix (Fin d) (Fin d) ℝ)
    (σ₀ : Matrix (Fin d) (Fin m) ℝ) (γ x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (linearOUControl d m A σ₀ γ).b x t = diffusionAction A x := by rfl
/-- Diffusion evaluation for `linearOUControl`. -/
@[simp, grind =] theorem linearOUControl_σ (A : Matrix (Fin d) (Fin d) ℝ)
    (σ₀ : Matrix (Fin d) (Fin m) ℝ) (γ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (linearOUControl d m A σ₀ γ).σ t = σ₀ := by rfl
/-- Running cost evaluation for `linearOUControl`. -/
@[simp, grind =] theorem linearOUControl_f (A : Matrix (Fin d) (Fin d) ℝ)
    (σ₀ : Matrix (Fin d) (Fin m) ℝ) (γ x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (linearOUControl d m A σ₀ γ).f x t = 0 := by rfl
/-- Terminal cost evaluation for `linearOUControl`. -/
@[simp, grind =] theorem linearOUControl_g (A : Matrix (Fin d) (Fin d) ℝ)
    (σ₀ : Matrix (Fin d) (Fin m) ℝ) (γ x : EuclideanSpace ℝ (Fin d)) :
    (linearOUControl d m A σ₀ γ).g x = ⟪γ, x⟫_ℝ := by rfl

/-- Spatial Fréchet derivative `∇_x b(x, t) v = A v` of the Linear OU base drift. -/
theorem fderiv_linearOUControl_b (A : Matrix (Fin d) (Fin d) ℝ) (σ₀ : Matrix (Fin d) (Fin m) ℝ)
    (γ x v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    fderiv ℝ (fun y ↦ (linearOUControl d m A σ₀ γ).b y t) x v = diffusionAction A v :=
  fderiv_diffusionAction A x v

/-- Spatial gradient `∇_x f(x, t) = 0` of the zero running cost in Linear OU. -/
@[simp] theorem spaceGrad_linearOUControl_f (A : Matrix (Fin d) (Fin d) ℝ)
    (σ₀ : Matrix (Fin d) (Fin m) ℝ) (γ x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    spaceGrad (linearOUControl d m A σ₀ γ).f x t = 0 := spaceGrad_zero x t

/-- Spatial gradient of the linear terminal cost `g(x) = ⟪γ, x⟫`. -/
theorem spaceGrad_linearOUControl_g (A : Matrix (Fin d) (Fin d) ℝ) (σ₀ : Matrix (Fin d) (Fin m) ℝ)
    (γ x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    spaceGrad (fun y _ ↦ (linearOUControl d m A σ₀ γ).g y) x t = γ := by
  ext i; rw [spaceGrad_apply]
  have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪γ, y⟫_ℝ) (innerSL ℝ γ) x :=
    (innerSL ℝ γ).hasFDerivAt
  change fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪γ, y⟫_ℝ) x
    (EuclideanSpace.single i (1 : ℝ)) = γ i
  rw [hd.fderiv]; simp [innerSL_apply_apply, PiLp.inner_apply]

/-- Linear OU costate trajectory `ψ(t) = exp((1 - t) Aᵀ) γ`. -/
def linearOUPsi (A : Matrix (Fin d) (Fin d) ℝ) (γ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) := diffusionAction (NormedSpace.exp ((1 - t) • Aᵀ)) γ
/-- Function-level unfolding of `linearOUPsi`. -/
theorem linearOUPsi_def (A : Matrix (Fin d) (Fin d) ℝ) (γ : EuclideanSpace ℝ (Fin d)) :
    linearOUPsi A γ = fun t ↦ diffusionAction (NormedSpace.exp ((1 - t) • Aᵀ)) γ := by rfl
/-- Pointwise evaluation of `linearOUPsi`. -/
@[simp, grind =] theorem linearOUPsi_apply (A : Matrix (Fin d) (Fin d) ℝ)
    (γ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    linearOUPsi A γ t = diffusionAction (NormedSpace.exp ((1 - t) • Aᵀ)) γ := by rfl
/-- Terminal value `ψ(1) = γ` of the Linear OU costate. -/
theorem linearOUPsi_one (A : Matrix (Fin d) (Fin d) ℝ) (γ : EuclideanSpace ℝ (Fin d)) :
    linearOUPsi A γ 1 = γ := by
  ext i; simp [linearOUPsi_apply, NormedSpace.exp_zero, diffusionAction_one]

private def frobExp (M : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  open scoped Matrix.Norms.Frobenius in NormedSpace.exp M

private theorem hasSum_frobExp_entry (M : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d) :
    HasSum (fun n : ℕ ↦ ((n.factorial⁻¹ : ℝ) • M ^ n) a b) (frobExp M a b) := by
  open scoped Matrix.Norms.Frobenius in
  let hproj : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun X ↦ X a b, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1
      fun X ↦ by change ‖X a b‖ ≤ 1 * ‖X‖; simpa using Matrix.norm_apply_le_frobenius_norm X a b
  open scoped Matrix.Norms.Frobenius in
  exact hproj.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) M)

private theorem frobExp_eq (M : Matrix (Fin d) (Fin d) ℝ) : frobExp M = NormedSpace.exp M := by
  have hsum : HasSum (fun n : ℕ ↦ (n.factorial⁻¹ : ℝ) • M ^ n) (frobExp M) :=
    Pi.hasSum.mpr fun a ↦ Pi.hasSum.mpr fun b ↦ hasSum_frobExp_entry M a b
  rw [NormedSpace.exp_eq_tsum ℝ]; dsimp only; exact hsum.tsum_eq.symm

private theorem hasDerivAt_matrix_exp_one_sub (A : Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) (i j : Fin d) : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((1 - s) • Aᵀ) i j)
      (-(Aᵀ * NormedSpace.exp ((1 - t) • Aᵀ)) i j) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1 : ℝ) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
  have hd_frob : HasDerivAt (fun s : ℝ ↦ frobExp ((1 - s) • Aᵀ) i j)
      ((-1 : ℝ) * (Aᵀ * frobExp ((1 - t) • Aᵀ)) i j) t := by
    unfold frobExp
    open scoped Matrix.Norms.Frobenius in
    let hproj : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1
        fun M ↦ by change ‖M i j‖ ≤ 1 * ‖M‖; simpa using Matrix.norm_apply_le_frobenius_norm M i j
    open scoped Matrix.Norms.Frobenius in
    exact hproj.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_exp_smul_const' Aᵀ (1 - t)).scomp t hlin)
  simp_rw [frobExp_eq] at hd_frob; simpa using hd_frob

/-- Unconditional costate ODE `ψ'(t) = -Aᵀ ψ(t)` for the Linear OU costate trajectory. -/
theorem hasDerivAt_linearOUPsi (A : Matrix (Fin d) (Fin d) ℝ)
    (γ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (linearOUPsi A γ) (-diffusionAdjointAction A (linearOUPsi A γ t)) t := by
  have hcoord (i : Fin d) : HasDerivAt (fun s ↦ linearOUPsi A γ s i)
      ((-diffusionAdjointAction A (linearOUPsi A γ t)) i) t := by
    have hfun : (fun s ↦ linearOUPsi A γ s i) =
        fun s ↦ ∑ j : Fin d, NormedSpace.exp ((1 - s) • Aᵀ) i j * γ j := by
      ext s; simp [linearOUPsi_apply]
    rw [hfun]
    have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      (hasDerivAt_matrix_exp_one_sub A t i j).mul_const (γ j)
    have hrhs : ∑ j : Fin d, (-(Aᵀ * NormedSpace.exp ((1 - t) • Aᵀ)) i j) * γ j =
        (-diffusionAdjointAction A (linearOUPsi A γ t)) i := by
      simp only [PiLp.neg_apply, diffusionAdjointAction_apply, linearOUPsi_apply,
        diffusionAction_apply, Matrix.mul_apply, Matrix.transpose_apply, neg_mul,
        Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum]
      congr 1; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rwa [hrhs] at hsum
  have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    (hcoord i).smul_const (EuclideanSpace.single i (1 : ℝ))
  have heq : (fun s ↦ ∑ i : Fin d, linearOUPsi A γ s i • EuclideanSpace.single i (1 : ℝ)) =
      linearOUPsi A γ := by ext s j; rw [euclidean_sum_apply]; simp
  have hrhs_eq : (∑ i : Fin d, (-diffusionAdjointAction A (linearOUPsi A γ t)) i •
      EuclideanSpace.single i (1 : ℝ)) = -diffusionAdjointAction A (linearOUPsi A γ t) := by
    ext j; rw [euclidean_sum_apply]; simp
  rwa [heq, hrhs_eq] at hsum

/-- Derivative identity `deriv (linearOUPsi A γ) t = -Aᵀ ψ(t)` for Linear OU. -/
theorem deriv_linearOUPsi (A : Matrix (Fin d) (Fin d) ℝ) (γ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    deriv (linearOUPsi A γ) t = -diffusionAdjointAction A (linearOUPsi A γ t) :=
  (hasDerivAt_linearOUPsi A γ t).deriv

/-- Algebraic equivalence `ψᵀ σ₀ σ₀ᵀ ψ = ‖σ₀ᵀ ψ‖²` linking the Linear OU scalar offset forms. -/
theorem quadForm_sigma_eq_norm_sq (σ₀ : Matrix (Fin d) (Fin m) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    dotProduct v.ofLp ((σ₀ * σ₀ᵀ) *ᵥ v.ofLp) = ‖diffusionAdjointAction σ₀ v‖ ^ 2 :=
  (norm_sq_diffusionAdjointAction σ₀ v).symm

/-- Linear OU scalar offset `β(t) = -(1 / 2) ∫_t^1 ‖σ₀ᵀ ψ(s)‖² ds`. -/
def linearOUBeta (A : Matrix (Fin d) (Fin d) ℝ) (σ₀ : Matrix (Fin d) (Fin m) ℝ)
    (γ : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  -(1 / 2) * ∫ s in t..(1 : ℝ), ‖diffusionAdjointAction σ₀ (linearOUPsi A γ s)‖ ^ 2
/-- Function-level unfolding of `linearOUBeta`. -/
theorem linearOUBeta_def (A : Matrix (Fin d) (Fin d) ℝ) (σ₀ : Matrix (Fin d) (Fin m) ℝ)
    (γ : EuclideanSpace ℝ (Fin d)) : linearOUBeta A σ₀ γ = fun t ↦
      -(1 / 2) * ∫ s in t..(1 : ℝ), ‖diffusionAdjointAction σ₀ (linearOUPsi A γ s)‖ ^ 2 := by rfl
/-- Pointwise evaluation of `linearOUBeta`. -/
@[simp, grind =] theorem linearOUBeta_apply (A : Matrix (Fin d) (Fin d) ℝ)
    (σ₀ : Matrix (Fin d) (Fin m) ℝ) (γ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    linearOUBeta A σ₀ γ t =
      -(1 / 2) * ∫ s in t..(1 : ℝ), ‖diffusionAdjointAction σ₀ (linearOUPsi A γ s)‖ ^ 2 := by rfl
/-- Terminal value `β(1) = 0` of the Linear OU scalar offset. -/
theorem linearOUBeta_one (A : Matrix (Fin d) (Fin d) ℝ)
    (σ₀ : Matrix (Fin d) (Fin m) ℝ) (γ : EuclideanSpace ℝ (Fin d)) :
    linearOUBeta A σ₀ γ 1 = 0 := by simp [linearOUBeta_apply]

/-- Derivative `β'(t) = (1 / 2) ‖σ₀ᵀ ψ(t)‖²` of the Linear OU scalar offset. -/
theorem hasDerivAt_linearOUBeta (A : Matrix (Fin d) (Fin d) ℝ) (σ₀ : Matrix (Fin d) (Fin m) ℝ)
    (γ : EuclideanSpace ℝ (Fin d)) (t : ℝ) : HasDerivAt (linearOUBeta A σ₀ γ)
      ((1 / 2) * ‖diffusionAdjointAction σ₀ (linearOUPsi A γ t)‖ ^ 2) t := by
  have hpsi_cont : Continuous (linearOUPsi A γ) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_linearOUPsi A γ s).continuousAt
  have hadj_cont : Continuous (fun s ↦ diffusionAdjointAction σ₀ (linearOUPsi A γ s)) := by
    refine continuous_euclidean_of_coord fun r ↦ ?_
    have heq : (fun s ↦ diffusionAdjointAction σ₀ (linearOUPsi A γ s) r) =
        fun s ↦ ∑ i : Fin d, σ₀ i r * coordCLM i (linearOUPsi A γ s) := by
      ext s; simp [diffusionAdjointAction_apply, coordCLM_apply]
    rw [heq]; exact cont_sum Finset.univ fun i _ ↦
      continuous_const.mul ((coordCLM i).continuous.comp hpsi_cont)
  have hnorm_cont : Continuous (fun s ↦ ‖diffusionAdjointAction σ₀ (linearOUPsi A γ s)‖ ^ 2) :=
    (hadj_cont.norm).pow 2
  have hint := intervalIntegral.integral_hasDerivAt_left (hnorm_cont.intervalIntegrable t 1)
    (hnorm_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hnorm_cont.continuousAt
  simpa [linearOUBeta_def, mul_neg, neg_mul] using hint.const_mul (-(1 / 2 : ℝ))

/-- Analytical value function `V(x, t) = ⟪ψ(t), x⟫ + β(t)` for Linear OU. -/
def linearOUValue (A : Matrix (Fin d) (Fin d) ℝ) (σ₀ : Matrix (Fin d) (Fin m) ℝ)
    (γ : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  ⟪linearOUPsi A γ t, x⟫_ℝ + linearOUBeta A σ₀ γ t
/-- Function-level unfolding of `linearOUValue`. -/
theorem linearOUValue_def (A : Matrix (Fin d) (Fin d) ℝ) (σ₀ : Matrix (Fin d) (Fin m) ℝ)
    (γ : EuclideanSpace ℝ (Fin d)) :
    linearOUValue A σ₀ γ = fun x t ↦ ⟪linearOUPsi A γ t, x⟫_ℝ + linearOUBeta A σ₀ γ t := by rfl
/-- Pointwise evaluation of `linearOUValue`. -/
@[simp, grind =] theorem linearOUValue_apply (A : Matrix (Fin d) (Fin d) ℝ)
    (σ₀ : Matrix (Fin d) (Fin m) ℝ) (γ x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    linearOUValue A σ₀ γ x t = ⟪linearOUPsi A γ t, x⟫_ℝ + linearOUBeta A σ₀ γ t := by rfl

/-- Spatial gradient `∇_x V(x, t) = ψ(t)` of the Linear OU value function. -/
theorem spaceGrad_linearOUValue (A : Matrix (Fin d) (Fin d) ℝ) (σ₀ : Matrix (Fin d) (Fin m) ℝ)
    (γ x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    spaceGrad (linearOUValue A σ₀ γ) x t = linearOUPsi A γ t := by
  ext i; rw [spaceGrad_apply]
  change fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦
      ⟪linearOUPsi A γ t, y⟫_ℝ + linearOUBeta A σ₀ γ t) x
    (EuclideanSpace.single i (1 : ℝ)) = linearOUPsi A γ t i
  rw [fderiv_inner_add_const]; simp [innerSL_apply_apply, PiLp.inner_apply]

/-- Analytical optimal control `u*(x, t) = -σ₀ᵀ exp((1 - t) Aᵀ) γ` for Linear OU. -/
theorem linearOU_optimalControl_eq (A : Matrix (Fin d) (Fin d) ℝ) (σ₀ : Matrix (Fin d) (Fin m) ℝ)
    (γ x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    optimalControl (linearOUControl d m A σ₀ γ).σ (linearOUValue A σ₀ γ) x t =
      -diffusionAdjointAction σ₀ (linearOUPsi A γ t) := by
  rw [optimalControl_def]; simp [linearOUControl_σ, spaceGrad_linearOUValue]

/-- **Linear OU HJB Theorem**: unconditionally for all `A`, `σ₀`, and `γ`, `linearOUValue A σ₀ γ`
is a classical `C^{1,2}` HJB solution for `linearOUControl d m A σ₀ γ`. -/
theorem isHJBSolution_linearOUValue (A : Matrix (Fin d) (Fin d) ℝ)
    (σ₀ : Matrix (Fin d) (Fin m) ℝ) (γ : EuclideanSpace ℝ (Fin d)) :
    IsHJBSolution (linearOUControl d m A σ₀ γ) (linearOUValue A σ₀ γ) := by
  have hpsi_cont : Continuous (linearOUPsi A γ) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_linearOUPsi A γ t).continuousAt
  have hdt (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
      HasDerivAt (fun s ↦ linearOUValue A σ₀ γ x s)
        (⟪-diffusionAdjointAction A (linearOUPsi A γ t), x⟫_ℝ +
          (1 / 2) * ‖diffusionAdjointAction σ₀ (linearOUPsi A γ t)‖ ^ 2) t := by
    have h1 : HasDerivAt (fun s ↦ ⟪linearOUPsi A γ s, x⟫_ℝ)
        ⟪-diffusionAdjointAction A (linearOUPsi A γ t), x⟫_ℝ t := by
      have hmap := (innerSL ℝ x).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_linearOUPsi A γ t)
      have heq : (fun s ↦ ⟪linearOUPsi A γ s, x⟫_ℝ) = fun s ↦ innerSL ℝ x (linearOUPsi A γ s) := by
        ext s; exact real_inner_comm _ _
      rw [heq]; simpa [Function.comp_def, innerSL_apply_apply, real_inner_comm] using hmap
    exact h1.fun_add (hasDerivAt_linearOUBeta A σ₀ γ t)
  rw [isHJBSolution_iff]
  refine ⟨⟨fun x t ↦ (hdt x t).differentiableAt, ?_,
    fun t ↦ (innerSL ℝ (linearOUPsi A γ t)).contDiff.add contDiff_const, ?_, ?_⟩,
    fun x ↦ by rw [linearOUValue_apply, linearOUPsi_one, linearOUBeta_one, linearOUControl_g,
      add_zero], ?_⟩
  · have heq : (Function.uncurry fun t x ↦ deriv (fun s ↦ linearOUValue A σ₀ γ x s) t) =
        fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          ⟪-diffusionAdjointAction A (linearOUPsi A γ p.1), p.2⟫_ℝ +
            (1 / 2) * ‖diffusionAdjointAction σ₀ (linearOUPsi A γ p.1)‖ ^ 2 := by
      ext ⟨t, x⟩; exact (hdt x t).deriv
    rw [heq]
    have hadjA : Continuous (fun t ↦ -diffusionAdjointAction A (linearOUPsi A γ t)) := by
      refine Continuous.neg (continuous_euclidean_of_coord fun r ↦ ?_)
      have hf : (fun t ↦ diffusionAdjointAction A (linearOUPsi A γ t) r) =
          fun t ↦ ∑ i : Fin d, A i r * coordCLM i (linearOUPsi A γ t) := by
        ext t; simp [diffusionAdjointAction_apply, coordCLM_apply]
      rw [hf]; exact cont_sum Finset.univ fun i _ ↦
        continuous_const.mul ((coordCLM i).continuous.comp hpsi_cont)
    have hadjσ : Continuous (fun t ↦ diffusionAdjointAction σ₀ (linearOUPsi A γ t)) := by
      refine continuous_euclidean_of_coord fun r ↦ ?_
      have hf : (fun t ↦ diffusionAdjointAction σ₀ (linearOUPsi A γ t) r) =
          fun t ↦ ∑ i : Fin d, σ₀ i r * coordCLM i (linearOUPsi A γ t) := by
        ext t; simp [diffusionAdjointAction_apply, coordCLM_apply]
      rw [hf]; exact cont_sum Finset.univ fun i _ ↦
        continuous_const.mul ((coordCLM i).continuous.comp hpsi_cont)
    exact (hadjA.comp continuous_fst).inner continuous_snd |>.add
      (continuous_const.mul ((hadjσ.comp continuous_fst).norm.pow 2))
  · have heq : (Function.uncurry fun t x ↦ fderiv ℝ (fun y ↦ linearOUValue A σ₀ γ y t) x) =
        fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ innerSL ℝ (linearOUPsi A γ p.1) :=
      funext fun ⟨t, x⟩ ↦ fderiv_inner_add_const (linearOUPsi A γ t) (linearOUBeta A σ₀ γ t) x
    rw [heq]; exact (innerSL ℝ).continuous.comp (hpsi_cont.comp continuous_fst)
  · have heq : (Function.uncurry fun t x ↦
          fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ linearOUValue A σ₀ γ z t) y) x) =
        fun _ : ℝ × EuclideanSpace ℝ (Fin d) ↦ 0 := by
      funext ⟨t, x⟩
      have h1 : (fun y ↦ fderiv ℝ (fun z ↦ linearOUValue A σ₀ γ z t) y) =
          fun _ ↦ innerSL ℝ (linearOUPsi A γ t) :=
        funext fun y ↦ fderiv_inner_add_const (linearOUPsi A γ t) (linearOUBeta A σ₀ γ t) y
      rw [Function.uncurry_apply_pair, h1, (hasFDerivAt_const _ x).fderiv]
    rw [heq]; exact continuous_const
  · intro x t _
    rw [timeDeriv_apply, (hdt x t).deriv, spaceGrad_linearOUValue, linearOUControl_b,
      linearOUControl_f, linearOU_optimalControl_eq, norm_neg]
    have hhess : diffusionHessianTrace (linearOUControl d m A σ₀ γ).σ
        (linearOUValue A σ₀ γ) x t = 0 := by
      rw [diffusionHessianTrace_apply]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      have hconst : (fun y ↦ fderiv ℝ (fun z ↦ linearOUValue A σ₀ γ z t) y
          (EuclideanSpace.single i 1)) =
          fun _ ↦ innerSL ℝ (linearOUPsi A γ t) (EuclideanSpace.single i 1) := by
        ext y; simp only [linearOUValue_apply]; rw [fderiv_inner_add_const]
      rw [hconst, (hasFDerivAt_const _ x).fderiv]; simp
    rw [hhess, inner_neg_left, ← inner_diffusionAction_eq]; ring

end LinearOU

/-! ### Section 4: Cosine Diffusivity Schedule and GMM Sampling Benchmark -/

section SamplingScheduleAndGMM

/-- Cosine diffusivity schedule `ζ(t) = (C_max - C_min) cos²(t π / (2 T)) + C_min`. -/
def cosineDiffusivity (C_max C_min T t : ℝ) : ℝ :=
  (C_max - C_min) * (Real.cos (t * Real.pi / (2 * T))) ^ 2 + C_min
/-- Function-level unfolding of `cosineDiffusivity`. -/
theorem cosineDiffusivity_def (C_max C_min T : ℝ) : cosineDiffusivity C_max C_min T =
    fun t ↦ (C_max - C_min) * (Real.cos (t * Real.pi / (2 * T))) ^ 2 + C_min := by rfl
/-- Pointwise evaluation of `cosineDiffusivity`. -/
@[simp, grind =] theorem cosineDiffusivity_apply (C_max C_min T t : ℝ) :
    cosineDiffusivity C_max C_min T t =
      (C_max - C_min) * (Real.cos (t * Real.pi / (2 * T))) ^ 2 + C_min := by rfl

/-- Sampling noise coefficient `σ(t) = η √(2 ζ(t))` under the cosine diffusivity schedule. -/
def samplingNoiseCoeff (η C_max C_min T t : ℝ) : ℝ :=
  η * Real.sqrt (2 * cosineDiffusivity C_max C_min T t)
/-- Function-level unfolding of `samplingNoiseCoeff`. -/
theorem samplingNoiseCoeff_def (η C_max C_min T : ℝ) : samplingNoiseCoeff η C_max C_min T =
    fun t ↦ η * Real.sqrt (2 * cosineDiffusivity C_max C_min T t) := by rfl
/-- Pointwise evaluation of `samplingNoiseCoeff`. -/
@[simp, grind =] theorem samplingNoiseCoeff_apply (η C_max C_min T t : ℝ) :
    samplingNoiseCoeff η C_max C_min T t =
      η * Real.sqrt (2 * cosineDiffusivity C_max C_min T t) := by rfl

/-- Exact closed-form integral of the cosine diffusivity schedule over `[t, s]` for `T ≠ 0`. -/
theorem intervalIntegral_cosineDiffusivity (C_max C_min T t s : ℝ) (hT : T ≠ 0) :
    ∫ τ in t..s, cosineDiffusivity C_max C_min T τ =
      (C_max + C_min) / 2 * (s - t) + (C_max - C_min) * T / (2 * Real.pi) *
        (Real.sin (Real.pi * s / T) - Real.sin (Real.pi * t / T)) := by
  let F : ℝ → ℝ := fun τ ↦
    (C_max + C_min) / 2 * τ + (C_max - C_min) * T / (2 * Real.pi) * Real.sin (Real.pi * τ / T)
  have hF_deriv : ∀ τ ∈ Set.uIcc t s, HasDerivAt F (cosineDiffusivity C_max C_min T τ) τ := by
    intro τ _
    have h1 : HasDerivAt (fun u ↦ (C_max + C_min) / 2 * u) ((C_max + C_min) / 2) τ := by
      simpa using (hasDerivAt_id τ).const_mul ((C_max + C_min) / 2)
    have harg : HasDerivAt (fun u ↦ Real.pi * u / T) (Real.pi / T) τ := by
      simpa [mul_div_assoc] using ((hasDerivAt_id τ).const_mul Real.pi).div_const T
    have h2 := ((Real.hasDerivAt_sin (Real.pi * τ / T)).comp τ harg).const_mul
      ((C_max - C_min) * T / (2 * Real.pi))
    have hval : (C_max + C_min) / 2 +
        (C_max - C_min) * T / (2 * Real.pi) * (Real.cos (Real.pi * τ / T) * (Real.pi / T)) =
        cosineDiffusivity C_max C_min T τ := by
      have harg2 : Real.pi * τ / T = 2 * (τ * Real.pi / (2 * T)) := by field_simp [hT]
      rw [harg2, Real.cos_two_mul, cosineDiffusivity_apply]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp [hT, hpi]; ring
    simpa [F, hval] using h1.fun_add h2
  have hcont : Continuous (cosineDiffusivity C_max C_min T) := by
    unfold cosineDiffusivity
    exact (continuous_const.mul
      ((Real.continuous_cos.comp ((continuous_id.mul continuous_const).div_const _)).pow 2)).add
      continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hcont.intervalIntegrable t s)]
  dsimp only [F]; ring

/-- Time-reversal OU scale factor `E(t) = exp(-∫_t^T ζ(τ) dτ)`. -/
def gmmScaleFactor (C_max C_min T t : ℝ) : ℝ :=
  Real.exp (-∫ τ in t..T, cosineDiffusivity C_max C_min T τ)
/-- Function-level unfolding of `gmmScaleFactor`. -/
theorem gmmScaleFactor_def (C_max C_min T : ℝ) : gmmScaleFactor C_max C_min T =
    fun t ↦ Real.exp (-∫ τ in t..T, cosineDiffusivity C_max C_min T τ) := by rfl
/-- Pointwise evaluation of `gmmScaleFactor`. -/
@[simp, grind =] theorem gmmScaleFactor_apply (C_max C_min T t : ℝ) :
    gmmScaleFactor C_max C_min T t =
      Real.exp (-∫ τ in t..T, cosineDiffusivity C_max C_min T τ) := by rfl
/-- At terminal time `t = T`, `E(T) = 1`. -/
theorem gmmScaleFactor_self (C_max C_min T : ℝ) :
    gmmScaleFactor C_max C_min T T = 1 := by simp [gmmScaleFactor_apply]

/-- Time-dependent GMM component mean `μ_k(t) = E(t) μ_k`. -/
def gmmMeanAt {d : ℕ} (C_max C_min T : ℝ) (μ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) := gmmScaleFactor C_max C_min T t • μ
/-- Function-level unfolding of `gmmMeanAt`. -/
theorem gmmMeanAt_def {d : ℕ} (C_max C_min T : ℝ) (μ : EuclideanSpace ℝ (Fin d)) :
    gmmMeanAt C_max C_min T μ = fun t ↦ gmmScaleFactor C_max C_min T t • μ := by rfl
/-- Pointwise evaluation of `gmmMeanAt`. -/
@[simp, grind =] theorem gmmMeanAt_apply {d : ℕ} (C_max C_min T : ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    gmmMeanAt C_max C_min T μ t = gmmScaleFactor C_max C_min T t • μ := by rfl

/-- Time-dependent GMM component covariance `cov_k(t) = E(t)² cov₀ + η² (1 - E(t)²) I`. -/
def gmmCovAt {d : ℕ} (η C_max C_min T : ℝ) (cov₀ : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (gmmScaleFactor C_max C_min T t ^ 2) • cov₀ +
    (η ^ 2 * (1 - gmmScaleFactor C_max C_min T t ^ 2)) • (1 : Matrix (Fin d) (Fin d) ℝ)
/-- Function-level unfolding of `gmmCovAt`. -/
theorem gmmCovAt_def {d : ℕ} (η C_max C_min T : ℝ) (cov₀ : Matrix (Fin d) (Fin d) ℝ) :
    gmmCovAt η C_max C_min T cov₀ = fun t ↦ (gmmScaleFactor C_max C_min T t ^ 2) • cov₀ +
      (η ^ 2 * (1 - gmmScaleFactor C_max C_min T t ^ 2)) •
        (1 : Matrix (Fin d) (Fin d) ℝ) := by rfl
/-- Pointwise evaluation of `gmmCovAt`. -/
@[simp, grind =] theorem gmmCovAt_apply {d : ℕ} (η C_max C_min T : ℝ)
    (cov₀ : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    gmmCovAt η C_max C_min T cov₀ t = (gmmScaleFactor C_max C_min T t ^ 2) • cov₀ +
      (η ^ 2 * (1 - gmmScaleFactor C_max C_min T t ^ 2)) •
        (1 : Matrix (Fin d) (Fin d) ℝ) := by rfl

/-- Multivariate Gaussian component density `c · exp(-(1 / 2) (x - μ)ᵀ prec (x - μ))`. -/
def gaussianDensity (d : ℕ) (μ : EuclideanSpace ℝ (Fin d)) (prec : Matrix (Fin d) (Fin d) ℝ)
    (normConst : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  normConst * Real.exp (-(1 / 2) * dotProduct (x - μ).ofLp (prec *ᵥ (x - μ).ofLp))
/-- Function-level unfolding of `gaussianDensity`. -/
theorem gaussianDensity_def (d : ℕ) (μ : EuclideanSpace ℝ (Fin d)) (prec : Matrix (Fin d) (Fin d) ℝ)
    (normConst : ℝ) : gaussianDensity d μ prec normConst = fun x ↦
      normConst * Real.exp (-(1 / 2) * dotProduct (x - μ).ofLp (prec *ᵥ (x - μ).ofLp)) := by rfl
/-- Pointwise evaluation of `gaussianDensity`. -/
@[simp, grind =] theorem gaussianDensity_apply (d : ℕ) (μ : EuclideanSpace ℝ (Fin d))
    (prec : Matrix (Fin d) (Fin d) ℝ) (normConst : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianDensity d μ prec normConst x =
      normConst * Real.exp (-(1 / 2) * dotProduct (x - μ).ofLp (prec *ᵥ (x - μ).ofLp)) := by rfl

/-- Normalizing constant `1 / √((2 π)^d detCov)` of a `d`-dimensional Gaussian with covariance
determinant `detCov`. -/
def gaussianNormConst (d : ℕ) (detCov : ℝ) : ℝ := 1 / Real.sqrt ((2 * Real.pi) ^ d * detCov)
/-- Function-level unfolding of `gaussianNormConst`. -/
theorem gaussianNormConst_def (d : ℕ) :
    gaussianNormConst d = fun detCov ↦ 1 / Real.sqrt ((2 * Real.pi) ^ d * detCov) := by rfl
/-- Pointwise evaluation of `gaussianNormConst`. -/
@[simp, grind =] theorem gaussianNormConst_apply (d : ℕ) (detCov : ℝ) :
    gaussianNormConst d detCov = 1 / Real.sqrt ((2 * Real.pi) ^ d * detCov) := by rfl

/-- Equivalence between normalized Gaussian density and its log-determinant exponential form when
`0 < detCov`. -/
theorem gaussianDensity_gaussianNormConst_eq (d : ℕ) (μ : EuclideanSpace ℝ (Fin d))
    (prec : Matrix (Fin d) (Fin d) ℝ) {detCov : ℝ} (hdet : 0 < detCov)
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianDensity d μ prec (gaussianNormConst d detCov) x =
      Real.exp (-(1 / 2) * dotProduct (x - μ).ofLp (prec *ᵥ (x - μ).ofLp) -
        (1 / 2) * Real.log ((2 * Real.pi) ^ d * detCov)) := by
  have hM : 0 < (2 * Real.pi) ^ d * detCov :=
    mul_pos (pow_pos (mul_pos zero_lt_two Real.pi_pos) d) hdet
  have hsqrt : 0 < Real.sqrt ((2 * Real.pi) ^ d * detCov) := Real.sqrt_pos.mpr hM
  have hconst : gaussianNormConst d detCov =
      Real.exp (-((1 / 2) * Real.log ((2 * Real.pi) ^ d * detCov))) := by
    rw [gaussianNormConst_apply, one_div, ← Real.exp_log hsqrt, ← Real.exp_neg, Real.log_sqrt hM.le]
    ring_nf
  rw [gaussianDensity_apply, hconst, ← Real.exp_add]; ring_nf

/-- Gaussian mixture density `∑ k, π_k 𝒩(x | μ_k, prec_k⁻¹)`. -/
def gmmDensity (K d : ℕ) (π_w : Fin K → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (prec : Fin K → Matrix (Fin d) (Fin d) ℝ) (normConst : Fin K → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin K, π_w k * gaussianDensity d (μ k) (prec k) (normConst k) x
/-- Function-level unfolding of `gmmDensity`. -/
theorem gmmDensity_def (K d : ℕ) (π_w : Fin K → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (prec : Fin K → Matrix (Fin d) (Fin d) ℝ) (normConst : Fin K → ℝ) :
    gmmDensity K d π_w μ prec normConst = fun x ↦
      ∑ k : Fin K, π_w k * gaussianDensity d (μ k) (prec k) (normConst k) x := by rfl
/-- Pointwise evaluation of `gmmDensity`. -/
@[simp, grind =] theorem gmmDensity_apply (K d : ℕ) (π_w : Fin K → ℝ)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (prec : Fin K → Matrix (Fin d) (Fin d) ℝ)
    (normConst : Fin K → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gmmDensity K d π_w μ prec normConst x =
      ∑ k : Fin K, π_w k * gaussianDensity d (μ k) (prec k) (normConst k) x := by rfl

/-- Posterior responsibility `γ_k(x) = π_k 𝒩(x | μ_k, prec_k⁻¹) / ∑_j π_j 𝒩(x | μ_j, prec_j⁻¹)`. -/
def gmmResponsibility (K d : ℕ) (π_w : Fin K → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (prec : Fin K → Matrix (Fin d) (Fin d) ℝ) (normConst : Fin K → ℝ)
    (k : Fin K) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (π_w k * gaussianDensity d (μ k) (prec k) (normConst k) x) /
    gmmDensity K d π_w μ prec normConst x
/-- Function-level unfolding of `gmmResponsibility`. -/
theorem gmmResponsibility_def (K d : ℕ) (π_w : Fin K → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (prec : Fin K → Matrix (Fin d) (Fin d) ℝ) (normConst : Fin K → ℝ) (k : Fin K) :
    gmmResponsibility K d π_w μ prec normConst k = fun x ↦
      (π_w k * gaussianDensity d (μ k) (prec k) (normConst k) x) /
        gmmDensity K d π_w μ prec normConst x := by rfl
/-- Pointwise evaluation of `gmmResponsibility`. -/
@[simp, grind =] theorem gmmResponsibility_apply (K d : ℕ) (π_w : Fin K → ℝ)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (prec : Fin K → Matrix (Fin d) (Fin d) ℝ)
    (normConst : Fin K → ℝ) (k : Fin K) (x : EuclideanSpace ℝ (Fin d)) :
    gmmResponsibility K d π_w μ prec normConst k x =
      (π_w k * gaussianDensity d (μ k) (prec k) (normConst k) x) /
        gmmDensity K d π_w μ prec normConst x := by rfl

/-- Posterior responsibilities are nonnegative when component weight, normalizing constant, and
mixture density are positive/nonnegative. -/
theorem gmmResponsibility_nonneg {K d : ℕ} {π_w : Fin K → ℝ}
    {μ : Fin K → EuclideanSpace ℝ (Fin d)} {prec : Fin K → Matrix (Fin d) (Fin d) ℝ}
    {normConst : Fin K → ℝ} {k : Fin K} {x : EuclideanSpace ℝ (Fin d)}
    (hπ : 0 ≤ π_w k) (hc : 0 ≤ normConst k) (hden : 0 < gmmDensity K d π_w μ prec normConst x) :
    0 ≤ gmmResponsibility K d π_w μ prec normConst k x := by
  rw [gmmResponsibility_apply]
  exact div_nonneg (mul_nonneg hπ (mul_nonneg hc (le_of_lt (Real.exp_pos _)))) (le_of_lt hden)

/-- Posterior responsibilities form a partition of unity `∑ k, γ_k(x) = 1` whenever the mixture
density is strictly positive. -/
theorem sum_gmmResponsibility {K d : ℕ} {π_w : Fin K → ℝ} {μ : Fin K → EuclideanSpace ℝ (Fin d)}
    {prec : Fin K → Matrix (Fin d) (Fin d) ℝ} {normConst : Fin K → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hden : 0 < gmmDensity K d π_w μ prec normConst x) :
    ∑ k : Fin K, gmmResponsibility K d π_w μ prec normConst k x = 1 := by
  simp only [gmmResponsibility_apply]
  rw [← Finset.sum_div, ← gmmDensity_apply, div_self (ne_of_gt hden)]

/-- Stationary prior Gaussian log-density
`log 𝒩(x | 0, η² I) = -((d / 2) log(2 π η²) + ‖x‖² / (2 η²))`. -/
def priorGaussianLogProb (d : ℕ) (η : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -((d : ℝ) / 2 * Real.log (2 * Real.pi * η ^ 2) + ‖x‖ ^ 2 / (2 * η ^ 2))
/-- Function-level unfolding of `priorGaussianLogProb`. -/
theorem priorGaussianLogProb_def (d : ℕ) (η : ℝ) : priorGaussianLogProb d η = fun x ↦
    -((d : ℝ) / 2 * Real.log (2 * Real.pi * η ^ 2) + ‖x‖ ^ 2 / (2 * η ^ 2)) := by rfl
/-- Pointwise evaluation of `priorGaussianLogProb`. -/
@[simp, grind =] theorem priorGaussianLogProb_apply (d : ℕ) (η : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : priorGaussianLogProb d η x =
      -((d : ℝ) / 2 * Real.log (2 * Real.pi * η ^ 2) + ‖x‖ ^ 2 / (2 * η ^ 2)) := by rfl

private theorem hasFDerivAt_priorGaussianLogProb {d : ℕ} {η : ℝ} (hη : η ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (priorGaussianLogProb d η) ((-(1 / η ^ 2)) • innerSL ℝ x) x := by
  have hnorm_sq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ x) x := by
    have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) = fun y ↦ ∑ i : Fin d, y i ^ 2 := by
      ext y; rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
    rw [heq]
    have hsum : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, y i ^ 2)
        (∑ i : Fin d, (2 * x i) • coordCLM i) x := by
      refine HasFDerivAt.fun_sum fun i _ ↦ ?_
      convert (hasFDerivAt_coord i x).pow 2 using 1; ext v; simp [coordCLM_apply]
    convert hsum using 1; ext v; rw [clm_sum_apply]
    simp only [smul_apply, coordCLM_apply, innerSL_apply_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hdiv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2 / (2 * η ^ 2))
      ((1 / η ^ 2) • innerSL ℝ x) x := by
    have h := hnorm_sq.const_mul (2 * η ^ 2)⁻¹
    have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ (2 * η ^ 2)⁻¹ * ‖y‖ ^ 2) =
        fun y ↦ ‖y‖ ^ 2 / (2 * η ^ 2) := by ext y; rw [div_eq_inv_mul]
    rw [hfun] at h; convert h using 1; ext v
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]; field_simp [hη]
  simpa [priorGaussianLogProb_def, neg_smul] using
    ((hasFDerivAt_const ((d : ℝ) / 2 * Real.log (2 * Real.pi * η ^ 2)) x).fun_add hdiv).fun_neg

/-- Exact spatial gradient `∇_x log ℙ_t(x) = -(1 / η²) x` of the stationary Gaussian prior. -/
theorem spaceGrad_priorGaussianLogProb {d : ℕ} {η : ℝ} (hη : η ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    spaceGrad (fun y _ ↦ priorGaussianLogProb d η y) x t = -(1 / η ^ 2) • x := by
  ext i; rw [spaceGrad_apply, (hasFDerivAt_priorGaussianLogProb hη x).fderiv]
  simp [innerSL_apply_apply, PiLp.inner_apply, smul_eq_mul]

/-- GMM terminal cost `g(x) = log ℙ_T(x) - log ρ_target(x)`. -/
def gmmTerminalCost (K d : ℕ) (η : ℝ) (π_w : Fin K → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (prec : Fin K → Matrix (Fin d) (Fin d) ℝ) (normConst : Fin K → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  priorGaussianLogProb d η x - Real.log (gmmDensity K d π_w μ prec normConst x)
/-- Function-level unfolding of `gmmTerminalCost`. -/
theorem gmmTerminalCost_def (K d : ℕ) (η : ℝ) (π_w : Fin K → ℝ)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (prec : Fin K → Matrix (Fin d) (Fin d) ℝ)
    (normConst : Fin K → ℝ) : gmmTerminalCost K d η π_w μ prec normConst = fun x ↦
      priorGaussianLogProb d η x - Real.log (gmmDensity K d π_w μ prec normConst x) := by rfl
/-- Pointwise evaluation of `gmmTerminalCost`. -/
@[simp, grind =] theorem gmmTerminalCost_apply (K d : ℕ) (η : ℝ) (π_w : Fin K → ℝ)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (prec : Fin K → Matrix (Fin d) (Fin d) ℝ)
    (normConst : Fin K → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gmmTerminalCost K d η π_w μ prec normConst x =
      priorGaussianLogProb d η x - Real.log (gmmDensity K d π_w μ prec normConst x) := by rfl

/-- Analytical GMM value function `V(x, t) = log ℙ_t(x) - log ℚ_t(x)`. -/
def gmmValue (K d : ℕ) (η : ℝ) (π_w : Fin K → ℝ) (μ : Fin K → ℝ → EuclideanSpace ℝ (Fin d))
    (prec : Fin K → ℝ → Matrix (Fin d) (Fin d) ℝ) (normConst : Fin K → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ := priorGaussianLogProb d η x -
  Real.log (gmmDensity K d π_w (fun k ↦ μ k t) (fun k ↦ prec k t) (fun k ↦ normConst k t) x)
/-- Function-level unfolding of `gmmValue`. -/
theorem gmmValue_def (K d : ℕ) (η : ℝ) (π_w : Fin K → ℝ)
    (μ : Fin K → ℝ → EuclideanSpace ℝ (Fin d)) (prec : Fin K → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (normConst : Fin K → ℝ → ℝ) : gmmValue K d η π_w μ prec normConst = fun x t ↦
      priorGaussianLogProb d η x - Real.log (gmmDensity K d π_w (fun k ↦ μ k t)
        (fun k ↦ prec k t) (fun k ↦ normConst k t) x) := by rfl
/-- Pointwise evaluation of `gmmValue`. -/
@[simp, grind =] theorem gmmValue_apply (K d : ℕ) (η : ℝ) (π_w : Fin K → ℝ)
    (μ : Fin K → ℝ → EuclideanSpace ℝ (Fin d)) (prec : Fin K → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (normConst : Fin K → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    gmmValue K d η π_w μ prec normConst x t = priorGaussianLogProb d η x -
      Real.log (gmmDensity K d π_w (fun k ↦ μ k t) (fun k ↦ prec k t)
        (fun k ↦ normConst k t) x) := by rfl

/-- GMM sampling LQ-SOC problem with mean-reverting drift `b(x, t) = -ζ(t) x`, cosine noise
`σ(t) = η √(2 ζ(t)) I`, zero running cost, and terminal cost `gmmTerminalCost`. -/
def gmmControl (K d : ℕ) (η C_max C_min T : ℝ) (π_w : Fin K → ℝ)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (prec : Fin K → Matrix (Fin d) (Fin d) ℝ)
    (normConst : Fin K → ℝ) : LQOptimalControl d d :=
  { b := fun x t ↦ -cosineDiffusivity C_max C_min T t • x,
    σ := fun t ↦ samplingNoiseCoeff η C_max C_min T t • (1 : Matrix (Fin d) (Fin d) ℝ),
    f := fun _ _ ↦ 0, g := fun x ↦ gmmTerminalCost K d η π_w μ prec normConst x }
/-- Function-level unfolding of `gmmControl`. -/
theorem gmmControl_def (K d : ℕ) (η C_max C_min T : ℝ) (π_w : Fin K → ℝ)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (prec : Fin K → Matrix (Fin d) (Fin d) ℝ)
    (normConst : Fin K → ℝ) : gmmControl K d η C_max C_min T π_w μ prec normConst =
      { b := fun x t ↦ -cosineDiffusivity C_max C_min T t • x,
        σ := fun t ↦ samplingNoiseCoeff η C_max C_min T t • (1 : Matrix (Fin d) (Fin d) ℝ),
        f := fun _ _ ↦ 0, g := fun x ↦ gmmTerminalCost K d η π_w μ prec normConst x } := by rfl
/-- Drift evaluation for `gmmControl`. -/
@[simp, grind =] theorem gmmControl_b (K d : ℕ) (η C_max C_min T : ℝ) (π_w : Fin K → ℝ)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (prec : Fin K → Matrix (Fin d) (Fin d) ℝ)
    (normConst : Fin K → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (gmmControl K d η C_max C_min T π_w μ prec normConst).b x t =
      -cosineDiffusivity C_max C_min T t • x := by rfl
/-- Diffusion evaluation for `gmmControl`. -/
@[simp, grind =] theorem gmmControl_σ (K d : ℕ) (η C_max C_min T : ℝ) (π_w : Fin K → ℝ)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (prec : Fin K → Matrix (Fin d) (Fin d) ℝ)
    (normConst : Fin K → ℝ) (t : ℝ) :
    (gmmControl K d η C_max C_min T π_w μ prec normConst).σ t =
      samplingNoiseCoeff η C_max C_min T t • (1 : Matrix (Fin d) (Fin d) ℝ) := by rfl
/-- Running cost evaluation for `gmmControl`. -/
@[simp, grind =] theorem gmmControl_f (K d : ℕ) (η C_max C_min T : ℝ) (π_w : Fin K → ℝ)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (prec : Fin K → Matrix (Fin d) (Fin d) ℝ)
    (normConst : Fin K → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (gmmControl K d η C_max C_min T π_w μ prec normConst).f x t = 0 := by rfl

/-- Spatial Fréchet derivative `∇_x b(x, t) v = -ζ(t) v` of the GMM base drift. -/
theorem fderiv_gmmControl_b (K d : ℕ) (η C_max C_min T : ℝ) (π_w : Fin K → ℝ)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (prec : Fin K → Matrix (Fin d) (Fin d) ℝ)
    (normConst : Fin K → ℝ) (x v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    fderiv ℝ (fun y ↦ (gmmControl K d η C_max C_min T π_w μ prec normConst).b y t) x v =
      -cosineDiffusivity C_max C_min T t • v := by
  simpa [gmmControl_b, neg_smul] using fderiv_smul_id (-cosineDiffusivity C_max C_min T t) x v

/-- Spatial gradient `∇_x f(x, t) = 0` of the zero running cost in GMM sampling. -/
@[simp] theorem spaceGrad_gmmControl_f (K d : ℕ) (η C_max C_min T : ℝ) (π_w : Fin K → ℝ)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (prec : Fin K → Matrix (Fin d) (Fin d) ℝ)
    (normConst : Fin K → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    spaceGrad (gmmControl K d η C_max C_min T π_w μ prec normConst).f x t = 0 := spaceGrad_zero x t

private theorem hasFDerivAt_log_gmmDensity {K d : ℕ} (π_w : Fin K → ℝ)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (prec : Fin K → Matrix (Fin d) (Fin d) ℝ)
    (normConst : Fin K → ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hden : 0 < gmmDensity K d π_w μ prec normConst x) :
    HasFDerivAt (fun y ↦ Real.log (gmmDensity K d π_w μ prec normConst y))
      ((gmmDensity K d π_w μ prec normConst x)⁻¹ • ∑ k : Fin K,
        (π_w k * gaussianDensity d (μ k) (prec k) (normConst k) x) •
          ((-(1 / 2 : ℝ)) • quadFormFDeriv (prec k) (x - μ k))) x := by
  have hcomp (k : Fin K) :
      HasFDerivAt (fun y ↦ π_w k * gaussianDensity d (μ k) (prec k) (normConst k) y)
        ((π_w k * gaussianDensity d (μ k) (prec k) (normConst k) x) •
          ((-(1 / 2 : ℝ)) • quadFormFDeriv (prec k) (x - μ k))) x := by
    have hq := (hasFDerivAt_quadForm_shift (prec k) (μ k) x).const_mul (-(1 / 2 : ℝ))
    have hmul := (hq.exp.const_mul (normConst k)).const_mul (π_w k)
    have hfun : (fun y ↦ π_w k * (normConst k *
        Real.exp (-(1 / 2 : ℝ) * dotProduct (y - μ k).ofLp (prec k *ᵥ (y - μ k).ofLp)))) =
        fun y ↦ π_w k * gaussianDensity d (μ k) (prec k) (normConst k) y := rfl
    have hclm : π_w k • (normConst k •
        (Real.exp (-(1 / 2 : ℝ) * dotProduct (x - μ k).ofLp (prec k *ᵥ (x - μ k).ofLp)) •
          ((-(1 / 2 : ℝ)) • quadFormFDeriv (prec k) (x - μ k)))) =
        (π_w k * gaussianDensity d (μ k) (prec k) (normConst k) x) •
          ((-(1 / 2 : ℝ)) • quadFormFDeriv (prec k) (x - μ k)) := by
      ext v; simp only [gaussianDensity_apply, smul_apply, smul_eq_mul]; ring
    rw [hfun, hclm] at hmul; exact hmul
  exact (HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ hcomp k).log (ne_of_gt hden)

/-- Spatial score `∇_x log gmmDensity` of a Gaussian mixture with symmetric precision matrices. -/
theorem spaceGrad_log_gmmDensity {K d : ℕ} (π_w : Fin K → ℝ)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (prec : Fin K → Matrix (Fin d) (Fin d) ℝ)
    (normConst : Fin K → ℝ) {x : EuclideanSpace ℝ (Fin d)} (t : ℝ)
    (hprec : ∀ k, (prec k)ᵀ = prec k) (hden : 0 < gmmDensity K d π_w μ prec normConst x) :
    spaceGrad (fun y _ ↦ Real.log (gmmDensity K d π_w μ prec normConst y)) x t =
      ∑ k : Fin K, gmmResponsibility K d π_w μ prec normConst k x •
        diffusionAction (prec k) (μ k - x) := by
  ext i
  rw [spaceGrad_apply, (hasFDerivAt_log_gmmDensity π_w μ prec normConst hden).fderiv,
    euclidean_sum_apply]
  simp only [smul_apply, smul_eq_mul]; rw [clm_sum_apply]
  simp only [smul_apply, PiLp.smul_apply, smul_eq_mul, quadFormFDeriv_symm_single (hprec _),
    gmmResponsibility_apply]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hneg : diffusionAction (prec k) (μ k - x) i = -diffusionAction (prec k) (x - μ k) i := by
    rw [← neg_sub x (μ k), diffusionAction_neg, PiLp.neg_apply]
  rw [hneg, div_eq_inv_mul]; ring

/-- Spatial gradient of `gmmTerminalCost` in terms of posterior responsibilities. -/
theorem spaceGrad_gmmTerminalCost {K d : ℕ} {η : ℝ} (hη : η ≠ 0) (π_w : Fin K → ℝ)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (prec : Fin K → Matrix (Fin d) (Fin d) ℝ)
    (normConst : Fin K → ℝ) {x : EuclideanSpace ℝ (Fin d)} (t : ℝ)
    (hprec : ∀ k, (prec k)ᵀ = prec k) (hden : 0 < gmmDensity K d π_w μ prec normConst x) :
    spaceGrad (fun y _ ↦ gmmTerminalCost K d η π_w μ prec normConst y) x t =
      -(1 / η ^ 2) • x + ∑ k : Fin K, gmmResponsibility K d π_w μ prec normConst k x •
        diffusionAction (prec k) (x - μ k) := by
  ext i
  have hd := (hasFDerivAt_priorGaussianLogProb hη x).fun_sub
    (hasFDerivAt_log_gmmDensity π_w μ prec normConst hden)
  rw [spaceGrad_apply]
  change fderiv ℝ (gmmTerminalCost K d η π_w μ prec normConst) x
    (EuclideanSpace.single i (1 : ℝ)) = _
  rw [gmmTerminalCost_def, hd.fderiv]
  simp only [sub_apply, smul_apply, innerSL_apply_apply, PiLp.inner_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  rw [clm_sum_apply, euclidean_sum_apply]
  simp only [smul_apply, PiLp.smul_apply, smul_eq_mul, quadFormFDeriv_symm_single (hprec _),
    gmmResponsibility_apply]
  have hfirst : -(1 / η ^ 2) * ∑ j : Fin d, ⟪x.ofLp j, (EuclideanSpace.single i (1 : ℝ)).ofLp j⟫_ℝ =
      -(1 / η ^ 2) * x i := by simp
  have hsecond : -(gmmDensity K d π_w μ prec normConst x)⁻¹ *
      ∑ k : Fin K, π_w k * gaussianDensity d (μ k) (prec k) (normConst k) x *
        (-(1 / 2) * (2 * diffusionAction (prec k) (x - μ k) i)) =
      ∑ k : Fin K, π_w k * gaussianDensity d (μ k) (prec k) (normConst k) x /
        gmmDensity K d π_w μ prec normConst x * diffusionAction (prec k) (x - μ k) i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by rw [div_eq_inv_mul]; ring
  linarith

/-- Spatial gradient of the time-dependent GMM value function `gmmValue`. -/
theorem spaceGrad_gmmValue {K d : ℕ} {η : ℝ} (hη : η ≠ 0) (π_w : Fin K → ℝ)
    (μ : Fin K → ℝ → EuclideanSpace ℝ (Fin d)) (prec : Fin K → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (normConst : Fin K → ℝ → ℝ) {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hprec : ∀ k, (prec k t)ᵀ = prec k t) (hden : 0 < gmmDensity K d π_w (fun k ↦ μ k t)
      (fun k ↦ prec k t) (fun k ↦ normConst k t) x) :
    spaceGrad (gmmValue K d η π_w μ prec normConst) x t = -(1 / η ^ 2) • x + ∑ k : Fin K,
      gmmResponsibility K d π_w (fun k ↦ μ k t) (fun k ↦ prec k t) (fun k ↦ normConst k t) k x •
        diffusionAction (prec k t) (x - μ k t) := by
  have hgrad := spaceGrad_gmmTerminalCost hη π_w (fun k ↦ μ k t) (fun k ↦ prec k t)
    (fun k ↦ normConst k t) t hprec hden
  ext i
  have heq : spaceGrad (gmmValue K d η π_w μ prec normConst) x t i =
      spaceGrad (fun y _ ↦ gmmTerminalCost K d η π_w (fun k ↦ μ k t) (fun k ↦ prec k t)
        (fun k ↦ normConst k t) y) x t i := by rw [spaceGrad_apply, spaceGrad_apply]; rfl
  rw [heq, hgrad]

/-- **GMM Score-Matching Optimal Control Identity**: under symmetric precision matrices and
positive mixture density, the optimal feedback control induced by `gmmValue` equals
`η √(2 ζ(t)) ((∑_k γ_k(x, t) prec_k(t) (μ_k(t) - x)) + (1 / η²) x)`. -/
theorem gmm_optimalControl_eq {K d : ℕ} {η C_max C_min T : ℝ} (hη : η ≠ 0) (π_w : Fin K → ℝ)
    (μ : Fin K → ℝ → EuclideanSpace ℝ (Fin d)) (prec : Fin K → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (normConst : Fin K → ℝ → ℝ) {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hprec : ∀ k, (prec k t)ᵀ = prec k t) (hden : 0 < gmmDensity K d π_w (fun k ↦ μ k t)
      (fun k ↦ prec k t) (fun k ↦ normConst k t) x) :
    optimalControl (fun s ↦ samplingNoiseCoeff η C_max C_min T s • (1 : Matrix (Fin d) (Fin d) ℝ))
        (gmmValue K d η π_w μ prec normConst) x t =
      samplingNoiseCoeff η C_max C_min T t • ((∑ k : Fin K, gmmResponsibility K d π_w
        (fun k ↦ μ k t) (fun k ↦ prec k t) (fun k ↦ normConst k t) k x •
          diffusionAction (prec k t) (μ k t - x)) + (1 / η ^ 2) • x) := by
  rw [optimalControl_def]
  simp only [diffusionAdjointAction_smul_one, spaceGrad_gmmValue hη π_w μ prec normConst hprec hden]
  ext i; simp only [PiLp.neg_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, neg_smul]
  rw [euclidean_sum_apply, euclidean_sum_apply]; simp only [PiLp.smul_apply, smul_eq_mul]
  have hflip : ∑ k : Fin K, gmmResponsibility K d π_w (fun k ↦ μ k t) (fun k ↦ prec k t)
        (fun k ↦ normConst k t) k x * diffusionAction (prec k t) (μ k t - x) i =
      -∑ k : Fin K, gmmResponsibility K d π_w (fun k ↦ μ k t) (fun k ↦ prec k t)
        (fun k ↦ normConst k t) k x * diffusionAction (prec k t) (x - μ k t) i := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hneg : diffusionAction (prec k t) (μ k t - x) i =
        -diffusionAction (prec k t) (x - μ k t) i := by
      rw [← neg_sub x (μ k t), diffusionAction_neg, PiLp.neg_apply]
    rw [hneg]; ring
  rw [hflip]; ring

end SamplingScheduleAndGMM

/-! ### Section 5: Many Well Sampling Benchmark -/

section ManyWell

/-- Many Well terminal cost
`g(x) = ∑_{i < m_modes} (x_i² - δ)² + (1 / 2) ∑_{i ≥ m_modes} x_i² - (1 / (2 η²)) ∑_k x_k²`. -/
def manyWellTerminalCost (d m_modes : ℕ) (δ η : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ i : Fin d, if i.1 < m_modes then (x i ^ 2 - δ) ^ 2 else (1 / 2) * x i ^ 2) -
    (1 / (2 * η ^ 2)) * ∑ k : Fin d, x k ^ 2
/-- Function-level unfolding of `manyWellTerminalCost`. -/
theorem manyWellTerminalCost_def (d m_modes : ℕ) (δ η : ℝ) :
    manyWellTerminalCost d m_modes δ η = fun x ↦
      (∑ i : Fin d, if i.1 < m_modes then (x i ^ 2 - δ) ^ 2 else (1 / 2) * x i ^ 2) -
        (1 / (2 * η ^ 2)) * ∑ k : Fin d, x k ^ 2 := by rfl
/-- Pointwise evaluation of `manyWellTerminalCost`. -/
@[simp, grind =] theorem manyWellTerminalCost_apply (d m_modes : ℕ) (δ η : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : manyWellTerminalCost d m_modes δ η x =
      (∑ i : Fin d, if i.1 < m_modes then (x i ^ 2 - δ) ^ 2 else (1 / 2) * x i ^ 2) -
        (1 / (2 * η ^ 2)) * ∑ k : Fin d, x k ^ 2 := by rfl

/-- Many Well sampling LQ-SOC problem with mean-reverting drift `b(x, t) = -ζ(t) x`, cosine noise
`σ(t) = η √(2 ζ(t)) I`, zero running cost, and terminal cost `manyWellTerminalCost`. -/
def manyWellControl (d m_modes : ℕ) (δ η C_max C_min T : ℝ) : LQOptimalControl d d :=
  { b := fun x t ↦ -cosineDiffusivity C_max C_min T t • x,
    σ := fun t ↦ samplingNoiseCoeff η C_max C_min T t • (1 : Matrix (Fin d) (Fin d) ℝ),
    f := fun _ _ ↦ 0, g := fun x ↦ manyWellTerminalCost d m_modes δ η x }
/-- Function-level unfolding of `manyWellControl`. -/
theorem manyWellControl_def (d m_modes : ℕ) (δ η C_max C_min T : ℝ) :
    manyWellControl d m_modes δ η C_max C_min T =
      { b := fun x t ↦ -cosineDiffusivity C_max C_min T t • x,
        σ := fun t ↦ samplingNoiseCoeff η C_max C_min T t • (1 : Matrix (Fin d) (Fin d) ℝ),
        f := fun _ _ ↦ 0, g := fun x ↦ manyWellTerminalCost d m_modes δ η x } := by rfl
/-- Drift evaluation for `manyWellControl`. -/
@[simp, grind =] theorem manyWellControl_b (d m_modes : ℕ) (δ η C_max C_min T : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (manyWellControl d m_modes δ η C_max C_min T).b x t =
      -cosineDiffusivity C_max C_min T t • x := by rfl
/-- Diffusion evaluation for `manyWellControl`. -/
@[simp, grind =] theorem manyWellControl_σ (d m_modes : ℕ) (δ η C_max C_min T : ℝ) (t : ℝ) :
    (manyWellControl d m_modes δ η C_max C_min T).σ t =
      samplingNoiseCoeff η C_max C_min T t • (1 : Matrix (Fin d) (Fin d) ℝ) := by rfl
/-- Running cost evaluation for `manyWellControl`. -/
@[simp, grind =] theorem manyWellControl_f (d m_modes : ℕ) (δ η C_max C_min T : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (manyWellControl d m_modes δ η C_max C_min T).f x t = 0 := by rfl
/-- Terminal cost evaluation for `manyWellControl`. -/
@[simp, grind =] theorem manyWellControl_g (d m_modes : ℕ) (δ η C_max C_min T : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (manyWellControl d m_modes δ η C_max C_min T).g x =
      manyWellTerminalCost d m_modes δ η x := by rfl

/-- Spatial Fréchet derivative `∇_x b(x, t) v = -ζ(t) v` of the Many Well base drift. -/
theorem fderiv_manyWellControl_b (d m_modes : ℕ) (δ η C_max C_min T : ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    fderiv ℝ (fun y ↦ (manyWellControl d m_modes δ η C_max C_min T).b y t) x v =
      -cosineDiffusivity C_max C_min T t • v := by
  simpa [manyWellControl_b, neg_smul] using fderiv_smul_id (-cosineDiffusivity C_max C_min T t) x v

/-- Spatial gradient `∇_x f(x, t) = 0` of the zero running cost in Many Well sampling. -/
@[simp] theorem spaceGrad_manyWellControl_f (d m_modes : ℕ) (δ η C_max C_min T : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    spaceGrad (manyWellControl d m_modes δ η C_max C_min T).f x t = 0 := spaceGrad_zero x t

private theorem hasFDerivAt_manyWellTerminalCost {d m_modes : ℕ} (δ η : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : HasFDerivAt (manyWellTerminalCost d m_modes δ η)
      ((∑ j : Fin d, (if j.1 < m_modes then 4 * x j * (x j ^ 2 - δ) else x j) • coordCLM j) -
        (1 / (2 * η ^ 2)) • ∑ k : Fin d, (2 * x k) • coordCLM k) x := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦
        ∑ j : Fin d, if j.1 < m_modes then (y j ^ 2 - δ) ^ 2 else (1 / 2) * y j ^ 2)
      (∑ j : Fin d, (if j.1 < m_modes then 4 * x j * (x j ^ 2 - δ) else x j) • coordCLM j) x := by
    refine HasFDerivAt.fun_sum fun j _ ↦ ?_
    split_ifs with hlt
    · have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y j ^ 2 - δ)
          ((2 * x j) • coordCLM j) x := by
        convert ((hasFDerivAt_coord j x).pow 2).fun_sub (hasFDerivAt_const δ x) using 1
        ext v; simp [coordCLM_apply]
      convert hsq.pow 2 using 1; ext v; simp [coordCLM_apply]; ring
    · convert ((hasFDerivAt_coord j x).pow 2).const_mul (1 / 2 : ℝ) using 1
      ext v; simp [coordCLM_apply]; ring
  have h2 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / (2 * η ^ 2)) * ∑ k : Fin d, y k ^ 2)
      ((1 / (2 * η ^ 2)) • ∑ k : Fin d, (2 * x k) • coordCLM k) x := by
    have hs : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ k : Fin d, y k ^ 2)
        (∑ k : Fin d, (2 * x k) • coordCLM k) x := by
      refine HasFDerivAt.fun_sum fun k _ ↦ ?_
      convert (hasFDerivAt_coord k x).pow 2 using 1; ext v; simp [coordCLM_apply]
    exact hs.const_mul (1 / (2 * η ^ 2))
  simpa [manyWellTerminalCost_def] using h1.fun_sub h2

/-- Coordinatewise gradient of `manyWellTerminalCost` on the Many Well coordinates `i < m_modes`. -/
theorem spaceGrad_manyWellTerminalCost_lt {d m_modes : ℕ} {δ η : ℝ} (hη : η ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) {i : Fin d} (hi : i.1 < m_modes) :
    spaceGrad (fun y _ ↦ manyWellTerminalCost d m_modes δ η y) x t i =
      4 * x i * (x i ^ 2 - δ) - x i / η ^ 2 := by
  rw [spaceGrad_apply, (hasFDerivAt_manyWellTerminalCost δ η x).fderiv]
  simp only [sub_apply, smul_apply, smul_eq_mul]; rw [clm_sum_apply, clm_sum_apply]
  simp only [smul_apply, coordCLM_apply, smul_eq_mul, euclidean_single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hi]
  field_simp [hη]

/-- Coordinatewise gradient of `manyWellTerminalCost` on the Gaussian coordinates `m_modes ≤ i`. -/
theorem spaceGrad_manyWellTerminalCost_ge {d m_modes : ℕ} {δ η : ℝ} (hη : η ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) {i : Fin d} (hi : m_modes ≤ i.1) :
    spaceGrad (fun y _ ↦ manyWellTerminalCost d m_modes δ η y) x t i = x i - x i / η ^ 2 := by
  have hnot : ¬i.1 < m_modes := not_lt.mpr hi
  rw [spaceGrad_apply, (hasFDerivAt_manyWellTerminalCost δ η x).fderiv]
  simp only [sub_apply, smul_apply, smul_eq_mul]; rw [clm_sum_apply, clm_sum_apply]
  simp only [smul_apply, coordCLM_apply, smul_eq_mul, euclidean_single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hnot]
  field_simp [hη]

end ManyWell

end Papers.arxiv_2608_10777
