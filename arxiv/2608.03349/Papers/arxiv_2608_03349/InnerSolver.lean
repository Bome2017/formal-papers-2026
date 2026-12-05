module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Bertolazzi, Alberto De Marchi,
   Davide Stocco, "Dynamic Proximal Point Method for Unconstrained Minimization",
   arXiv:2608.03349, https://arxiv.org/abs/2608.03349v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03349.MeritAndScaling
public import Papers.arxiv_2608_03349.WeightUpdate
public import PaperLib.Optimization.NonlinearProgramming.MeritFunction
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Inner Newton Solver, Line Search, Diagnostics, and Stopping Criteria

This module formalizes the inner Newton iteration, scaled-gradient fallback, Armijo backtracking
line search, diagnostic early-exit tests, stopping criteria, and inner solver loop from Sections
3.1, 3.2, Algorithm 2, and Table 1 of Enrico Bertolazzi, Alberto De Marchi, and Davide Stocco,
"Dynamic Proximal Point Method for Unconstrained Minimization" (`arXiv:2608.03349v1`), on
`EuclideanSpace ℝ (Fin n)` and `Matrix (Fin n) (Fin n) ℝ`:

1. **Inner residual, Hessian, and Newton step**: `innerResidual`, `innerHessian`, `newtonStep`,
   and descent theorems (`inner_newtonStep_eq_neg_quadratic`, `inner_newtonStep_neg_of_posDef`,
   `inner_innerResidual_newtonStep_neg`).
2. **Fallback direction and Algorithm 2 checks**: `matrixInftyNorm`, `scaledGradDiag`,
   `scaledGradMatrix`, `scaledGradStep`, `selectSearchDirection`, `alg2QuadCheck`,
   `alg2FallbackTrigger`, and sign-inversion theorems.
3. **Armijo backtracking line search**: `satisfiesArmijo`, `hasDerivAt_proximalMerit_line`,
   `exists_armijo_backtrack_proximalMerit`, `backtrackLineSearch`, and soundness/completeness.
4. **Vector norms, diagnostics, and stopping**: `l1VecNorm`, `linftyVecNorm`, `stagnationScale`,
   `unscaledResidual`, `scaledResidual`, `isStalled`, `isProductiveStep`, `isSmallStep`,
   `convScale`, `innerUnscaledConverged`, and `innerScaledConverged`.
5. **Inner solver loop and witnesses**: `InnerParams`, `InnerParams.WellFormed`,
   `table1InnerParams`, `InnerStatus`, `InnerResult`, `innerSolveStep`, `innerSolve`,
   `innerSolve_merit_le`, `innerSolve_merit_lt`, and concrete `Fin 2` witnesses
   (`alg2_posDef_counterexample_witness`, `alg2_indefinite_ascent_witness`).

## Main declarations

- `Papers.arxiv_2608_03349.innerResidual`, `Papers.arxiv_2608_03349.innerHessian`,
  `Papers.arxiv_2608_03349.newtonStep`, `Papers.arxiv_2608_03349.newtonStep_eq_of_mulVec`,
  `Papers.arxiv_2608_03349.inner_newtonStep_neg_of_posDef`.
- `Papers.arxiv_2608_03349.matrixInftyNorm`, `Papers.arxiv_2608_03349.scaledGradDiag`,
  `Papers.arxiv_2608_03349.scaledGradMatrix`, `Papers.arxiv_2608_03349.scaledGradStep`,
  `Papers.arxiv_2608_03349.selectSearchDirection`, `Papers.arxiv_2608_03349.alg2QuadCheck`,
  `Papers.arxiv_2608_03349.alg2FallbackTrigger`.
- `Papers.arxiv_2608_03349.satisfiesArmijo`, `Papers.arxiv_2608_03349.backtrackLineSearch`,
  `Papers.arxiv_2608_03349.backtrackLineSearch_spec`.
- `Papers.arxiv_2608_03349.l1VecNorm`, `Papers.arxiv_2608_03349.linftyVecNorm`,
  `Papers.arxiv_2608_03349.stagnationScale`, `Papers.arxiv_2608_03349.unscaledResidual`,
  `Papers.arxiv_2608_03349.scaledResidual`, `Papers.arxiv_2608_03349.isStalled`,
  `Papers.arxiv_2608_03349.isProductiveStep`, `Papers.arxiv_2608_03349.isSmallStep`,
  `Papers.arxiv_2608_03349.convScale`, `Papers.arxiv_2608_03349.innerUnscaledConverged`,
  `Papers.arxiv_2608_03349.innerScaledConverged`.
- `Papers.arxiv_2608_03349.InnerParams`, `Papers.arxiv_2608_03349.table1InnerParams`,
  `Papers.arxiv_2608_03349.InnerStatus`, `Papers.arxiv_2608_03349.InnerResult`,
  `Papers.arxiv_2608_03349.innerSolveStep`, `Papers.arxiv_2608_03349.innerSolve`,
  `Papers.arxiv_2608_03349.innerSolve_merit_le`,
  `Papers.arxiv_2608_03349.innerSolve_merit_lt`.

## Source correspondence

- `arxiv_v1.tex`, Section 3.1 (`eq:inner-residual`,
  `eq:inner-newton-system`, `eq:descent-property`, `eq:scaled-gradient-fallback`,
  `eq:scaled-gradient-matrix`, `eq:armijo`, `eq:stagnation-scaling`, `eq:raw-and-scaled-residuals`,
  `eq:stalled-scaled-residual`, `eq:productive-residual-reduction`,
  `eq:stagnation-scaled-residual`, `eq:small-step-test`), Section 3.2, Algorithm 2
  (`alg:algo-inner`), and Table 1 (`tab:values`).

## Formalization Notes

- `arxiv_v1.tex` (`arXiv:2608.03349v1`), Algorithm 2
  (`alg:algo-inner`), lines 396 and 398:
  1. Line 396 writes the descent test as `\delta z^\top (\nabla^2 f(z_k) + c_x D_x) \delta z < 0`
     (`alg2QuadCheck`), reversing `eq:descent-property`. Formalized in
     `alg2QuadCheck_newtonStep_iff` and `not_alg2QuadCheck_of_posDef`.
  2. Line 398 triggers the fallback when `F_\ell(z_k) \cdot \delta z \le 0`
     (`alg2FallbackTrigger`), triggering on strict descent and missing strict ascent. Formalized in
     `alg2FallbackTrigger_of_newtonStep_posDef` and `not_alg2FallbackTrigger_of_ascent`, with
     `Fin 2` witnesses `alg2_posDef_counterexample_witness` and `alg2_indefinite_ascent_witness`.
-/

@[expose] public section

open Matrix Filter Set
open scoped BigOperators ContDiff Gradient InnerProductSpace Topology

namespace Papers.arxiv_2608_03349

/-! ### 1. Inner residual, Hessian, and Newton step -/

section InnerNewton

/-- Inner optimality residual `F(x) = ∇ M(x)` for `proximalMerit f xBar w cx`. -/
noncomputable def innerResidual {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) (w : Fin n → ℝ) (cx : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  gradient (proximalMerit f xBar w cx) x

/-- Definitional unfolding of `innerResidual`. -/
theorem innerResidual_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) (w : Fin n → ℝ) (cx : ℝ) :
    innerResidual f xBar w cx = fun x ↦ gradient (proximalMerit f xBar w cx) x := rfl

/-- Pointwise evaluation formula for `innerResidual`. -/
@[simp, grind =] theorem innerResidual_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) (w : Fin n → ℝ) (cx : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    innerResidual f xBar w cx x = gradient (proximalMerit f xBar w cx) x := rfl

/-- Expansion `innerResidual f xBar w cx x = ∇ f(x) + cx • Dx (x - xBar)` at differentiable `x`. -/
theorem innerResidual_eq {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar x : EuclideanSpace ℝ (Fin n)} {w : Fin n → ℝ} {cx : ℝ}
    (hf : DifferentiableAt ℝ f x) :
    innerResidual f xBar w cx x =
      gradient f x + cx • WithLp.toLp 2 (diagWeightMatrix w *ᵥ (x - xBar).ofLp) :=
  gradient_proximalMerit w cx hf

/-- Regularized inner Hessian `J(x) = ∇² f(x) + cx • diagWeightMatrix w`. -/
noncomputable def innerHessian {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (w : Fin n → ℝ) (cx : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  regHessian (Optimization.hessianMatrix f x) w cx

/-- Definitional unfolding of `innerHessian`. -/
theorem innerHessian_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (w : Fin n → ℝ) (cx : ℝ) :
    innerHessian f w cx = fun x ↦ regHessian (Optimization.hessianMatrix f x) w cx := rfl

/-- Pointwise evaluation formula for `innerHessian`. -/
@[simp, grind =] theorem innerHessian_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (w : Fin n → ℝ) (cx : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    innerHessian f w cx x = regHessian (Optimization.hessianMatrix f x) w cx := rfl

/-- Identification of `innerHessian` with `hessianMatrix (proximalMerit f xBar w cx) x`. -/
theorem innerHessian_eq_hessianMatrix_proximalMerit {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xBar x : EuclideanSpace ℝ (Fin n)}
    {w : Fin n → ℝ} {cx : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    innerHessian f w cx x = Optimization.hessianMatrix (proximalMerit f xBar w cx) x :=
  (hessianMatrix_proximalMerit_eq_regHessian w cx hf).symm

/-- Symmetry of `innerHessian f w cx x` whenever `f` is $C^2$ at `x`. -/
theorem innerHessian_isSymm {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (w : Fin n → ℝ) (cx : ℝ) (hf : ContDiffAt ℝ 2 f x) :
    (innerHessian f w cx x).IsSymm :=
  regHessian_isSymm w cx (Optimization.hessianMatrix_isSymm hf)

/-- Positive definiteness of `innerHessian` under $C^2$ regularity and `StrictDiagDomCond`. -/
theorem innerHessian_posDef {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {w : Fin n → ℝ} {cx : ℝ} (hf : ContDiffAt ℝ 2 f x)
    (hdom : StrictDiagDomCond (Optimization.hessianMatrix f x) w cx) :
    (innerHessian f w cx x).PosDef :=
  regHessian_posDef (Optimization.hessianMatrix_isSymm hf) hdom

/-- Invertibility of `innerHessian` under `StrictDiagDomCond`. -/
theorem innerHessian_isUnit {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (x : EuclideanSpace ℝ (Fin n)) {w : Fin n → ℝ} {cx : ℝ}
    (hdom : StrictDiagDomCond (Optimization.hessianMatrix f x) w cx) :
    IsUnit (innerHessian f w cx x) :=
  regHessian_isUnit hdom

/-- Inner Newton step `-(J⁻¹ *ᵥ F)` solving `J *ᵥ d = -F` when `J` is invertible. -/
noncomputable def newtonStep {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (F : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  - WithLp.toLp 2 (J⁻¹ *ᵥ F.ofLp)

/-- Definitional unfolding of `newtonStep`. -/
theorem newtonStep_def {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (F : EuclideanSpace ℝ (Fin n)) :
    newtonStep J F = - WithLp.toLp 2 (J⁻¹ *ᵥ F.ofLp) := rfl

/-- At zero residual `F = 0`, the Newton step vanishes. -/
@[simp, grind =] theorem newtonStep_zero_right {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) :
    newtonStep J (0 : EuclideanSpace ℝ (Fin n)) = 0 := by simp [newtonStep_def]

/-- When `IsUnit J`, `newtonStep J F` solves `J *ᵥ d = -F`. -/
theorem newtonStep_mulVec {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    {F : EuclideanSpace ℝ (Fin n)} (hJ : IsUnit J) :
    J *ᵥ (newtonStep J F).ofLp = -F.ofLp := by
  have hdet : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det J).mp hJ
  rw [newtonStep_def, WithLp.ofLp_neg, WithLp.ofLp_toLp, Matrix.mulVec_neg,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv J hdet, Matrix.one_mulVec]

/-- Uniqueness of the Newton step: if `IsUnit J` and `J *ᵥ d.ofLp = -F.ofLp`, then
`newtonStep J F = d`. -/
theorem newtonStep_eq_of_mulVec {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    {F d : EuclideanSpace ℝ (Fin n)} (hJ : IsUnit J) (hd : J *ᵥ d.ofLp = -F.ofLp) :
    newtonStep J F = d := by
  have hdet : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det J).mp hJ
  have hmul : J⁻¹ *ᵥ (J *ᵥ (newtonStep J F).ofLp) = J⁻¹ *ᵥ (J *ᵥ d.ofLp) :=
    congrArg (J⁻¹ *ᵥ ·) ((newtonStep_mulVec hJ).trans hd.symm)
  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul J hdet, Matrix.one_mulVec] at hmul
  exact PiLp.ext fun i ↦ congr_fun hmul i

/-- For an invertible matrix `J` and nonzero residual `F`, `newtonStep J F` is nonzero. -/
theorem newtonStep_ne_zero {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    {F : EuclideanSpace ℝ (Fin n)} (hJ : IsUnit J) (hF : F ≠ 0) : newtonStep J F ≠ 0 := by
  intro h0
  have hmul := newtonStep_mulVec (F := F) hJ
  rw [h0, WithLp.ofLp_zero, Matrix.mulVec_zero] at hmul
  exact hF (PiLp.ext fun i ↦ congr_fun (neg_eq_zero.mp hmul.symm) i)

/-- Quadratic directional-derivative identity `⟪F, newtonStep J F⟫_ℝ = -(dᵀ J d)` for unit `J`. -/
theorem inner_newtonStep_eq_neg_quadratic {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    {F : EuclideanSpace ℝ (Fin n)} (hJ : IsUnit J) :
    ⟪F, newtonStep J F⟫_ℝ = -((newtonStep J F).ofLp ⬝ᵥ (J *ᵥ (newtonStep J F).ofLp)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hmul : F.ofLp = -(J *ᵥ (newtonStep J F).ofLp) := by rw [newtonStep_mulVec hJ, neg_neg]
  rw [dotProduct_comm, hmul, neg_dotProduct, dotProduct_comm]

/-- Newton descent property: if `J.PosDef` and `F ≠ 0`, then `⟪F, newtonStep J F⟫_ℝ < 0`. -/
theorem inner_newtonStep_neg_of_posDef {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    {F : EuclideanSpace ℝ (Fin n)} (hJ : J.PosDef) (hF : F ≠ 0) :
    ⟪F, newtonStep J F⟫_ℝ < 0 := by
  have hne : (newtonStep J F).ofLp ≠ 0 := fun h0 ↦
    newtonStep_ne_zero hJ.isUnit hF (PiLp.ext fun i ↦ congr_fun h0 i)
  have hpos : 0 < (newtonStep J F).ofLp ⬝ᵥ (J *ᵥ (newtonStep J F).ofLp) := by
    simpa [star_trivial] using hJ.dotProduct_mulVec_pos hne
  rw [inner_newtonStep_eq_neg_quadratic hJ.isUnit]; linarith

/-- Under $C^2$ regularity and `StrictDiagDomCond`, the Newton step on `proximalMerit` is a
strict descent direction whenever `innerResidual ≠ 0`. -/
theorem inner_innerResidual_newtonStep_neg {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar x : EuclideanSpace ℝ (Fin n)} {w : Fin n → ℝ} {cx : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hdom : StrictDiagDomCond (Optimization.hessianMatrix f x) w cx)
    (hF : innerResidual f xBar w cx x ≠ 0) :
    ⟪innerResidual f xBar w cx x,
      newtonStep (innerHessian f w cx x) (innerResidual f xBar w cx x)⟫_ℝ < 0 :=
  inner_newtonStep_neg_of_posDef (innerHessian_posDef hf hdom) hF

end InnerNewton

/-! ### 2. Scaled gradient fallback, direction selection, and Algorithm 2 checks -/

section FallbackAndDirection

/-- Matrix infinity norm `max_i ∑_j |J i j|` (returning `0` when `n = 0`). -/
def matrixInftyNorm {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if h : 0 < n then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i ↦ ∑ j : Fin n, |J i j|)
  else 0

/-- Definitional unfolding of `matrixInftyNorm`. -/
theorem matrixInftyNorm_def {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) :
    matrixInftyNorm J = if h : 0 < n then
      Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i ↦ ∑ j : Fin n, |J i j|) else 0 := rfl

/-- Nonnegativity of `matrixInftyNorm`. -/
theorem matrixInftyNorm_nonneg {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ matrixInftyNorm J := by
  rw [matrixInftyNorm_def]
  split_ifs with h
  · exact le_trans (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.le_sup' (fun i : Fin n ↦ ∑ j : Fin n, |J i j|) (Finset.mem_univ ⟨0, h⟩))
  · exact le_rfl

/-- The matrix infinity norm of `0` vanishes. -/
@[simp, grind =] theorem matrixInftyNorm_zero {n : ℕ} :
    matrixInftyNorm (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  refine le_antisymm ?_ (matrixInftyNorm_nonneg _)
  rw [matrixInftyNorm_def]; split_ifs
  · exact Finset.sup'_le _ _ fun _ _ ↦ by simp
  · exact le_rfl

/-- Every row absolute sum is bounded above by `matrixInftyNorm J`. -/
theorem row_abs_sum_le_matrixInftyNorm {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    ∑ j : Fin n, |J i j| ≤ matrixInftyNorm J := by
  have h : 0 < n := Fin.pos i
  rw [matrixInftyNorm_def]; split_ifs
  exact Finset.le_sup' (fun k : Fin n ↦ ∑ j : Fin n, |J k j|) (Finset.mem_univ i)

/-- Every entry magnitude `|J i j|` is bounded above by `matrixInftyNorm J`. -/
theorem abs_entry_le_matrixInftyNorm {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |J i j| ≤ matrixInftyNorm J :=
  (Finset.single_le_sum (f := fun k : Fin n ↦ |J i k|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ j)).trans (row_abs_sum_le_matrixInftyNorm J i)

/-- Characterization `matrixInftyNorm J = 0 ↔ J = 0`. -/
theorem matrixInftyNorm_eq_zero_iff {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) :
    matrixInftyNorm J = 0 ↔ J = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0]⟩
  ext i j
  exact abs_eq_zero.mp (le_antisymm (h0 ▸ abs_entry_le_matrixInftyNorm J i j) (abs_nonneg _))

/-- Positivity characterization `0 < matrixInftyNorm J ↔ J ≠ 0`. -/
theorem matrixInftyNorm_pos_iff {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) :
    0 < matrixInftyNorm J ↔ J ≠ 0 := by
  rw [lt_iff_le_and_ne]
  refine ⟨fun ⟨_, hne⟩ h0 ↦ hne.symm ((matrixInftyNorm_eq_zero_iff J).mpr h0),
    fun hne ↦ ⟨matrixInftyNorm_nonneg J, fun h0 ↦
      hne ((matrixInftyNorm_eq_zero_iff J).mp h0.symm)⟩⟩

/-- Fallback diagonal scaling entry `(max |J i i| (eps * ‖J‖_∞))⁻¹`. -/
noncomputable def scaledGradDiag {n : ℕ} (eps : ℝ) (J : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    ℝ := (max |J i i| (eps * matrixInftyNorm J))⁻¹

/-- Definitional unfolding of `scaledGradDiag`. -/
theorem scaledGradDiag_def {n : ℕ} (eps : ℝ) (J : Matrix (Fin n) (Fin n) ℝ) :
    scaledGradDiag eps J = fun i ↦ (max |J i i| (eps * matrixInftyNorm J))⁻¹ := rfl

/-- Pointwise evaluation formula for `scaledGradDiag`. -/
@[simp, grind =] theorem scaledGradDiag_apply {n : ℕ} (eps : ℝ) (J : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) : scaledGradDiag eps J i = (max |J i i| (eps * matrixInftyNorm J))⁻¹ := rfl

/-- Nonnegativity of `scaledGradDiag` entries. -/
theorem scaledGradDiag_nonneg {n : ℕ} (eps : ℝ) (J : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    0 ≤ scaledGradDiag eps J i :=
  inv_nonneg.mpr ((abs_nonneg _).trans (le_max_left _ _))

/-- Strict positivity of `scaledGradDiag` entries when `0 < eps` and `J ≠ 0`. -/
theorem scaledGradDiag_pos {n : ℕ} {eps : ℝ} {J : Matrix (Fin n) (Fin n) ℝ}
    (heps : 0 < eps) (hJ : J ≠ 0) (i : Fin n) : 0 < scaledGradDiag eps J i :=
  inv_pos.mpr ((mul_pos heps ((matrixInftyNorm_pos_iff J).mpr hJ)).trans_le (le_max_right _ _))

/-- Diagonal scaling matrix `diagWeightMatrix (scaledGradDiag eps J)`. -/
noncomputable def scaledGradMatrix {n : ℕ} (eps : ℝ) (J : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := diagWeightMatrix (scaledGradDiag eps J)

/-- Definitional unfolding of `scaledGradMatrix`. -/
theorem scaledGradMatrix_def {n : ℕ} (eps : ℝ) (J : Matrix (Fin n) (Fin n) ℝ) :
    scaledGradMatrix eps J = diagWeightMatrix (scaledGradDiag eps J) := rfl

/-- Positive definiteness of `scaledGradMatrix eps J` when `0 < eps` and `J ≠ 0`. -/
theorem scaledGradMatrix_posDef {n : ℕ} {eps : ℝ} {J : Matrix (Fin n) (Fin n) ℝ}
    (heps : 0 < eps) (hJ : J ≠ 0) : (scaledGradMatrix eps J).PosDef :=
  (diagWeightMatrix_posDef _).mpr (scaledGradDiag_pos heps hJ)

/-- Scaled-gradient fallback step `-(scaledGradMatrix eps J *ᵥ F)`. -/
noncomputable def scaledGradStep {n : ℕ} (eps : ℝ) (J : Matrix (Fin n) (Fin n) ℝ)
    (F : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  - WithLp.toLp 2 (scaledGradMatrix eps J *ᵥ F.ofLp)

/-- Definitional unfolding of `scaledGradStep`. -/
theorem scaledGradStep_def {n : ℕ} (eps : ℝ) (J : Matrix (Fin n) (Fin n) ℝ)
    (F : EuclideanSpace ℝ (Fin n)) :
    scaledGradStep eps J F = - WithLp.toLp 2 (scaledGradMatrix eps J *ᵥ F.ofLp) := rfl

/-- At `F = 0`, the scaled-gradient fallback step vanishes. -/
@[simp, grind =] theorem scaledGradStep_zero_right {n : ℕ} (eps : ℝ)
    (J : Matrix (Fin n) (Fin n) ℝ) :
    scaledGradStep eps J (0 : EuclideanSpace ℝ (Fin n)) = 0 := by simp [scaledGradStep_def]

/-- Exact inner-product formula for `scaledGradStep`. -/
theorem inner_scaledGradStep_eq {n : ℕ} (eps : ℝ) (J : Matrix (Fin n) (Fin n) ℝ)
    (F : EuclideanSpace ℝ (Fin n)) :
    ⟪F, scaledGradStep eps J F⟫_ℝ = - ∑ i : Fin n, scaledGradDiag eps J i * (F.ofLp i) ^ 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, scaledGradStep_def,
    WithLp.ofLp_neg, WithLp.ofLp_toLp, neg_dotProduct, scaledGradMatrix_def,
    diagWeightMatrix_def, dotProduct]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Matrix.mulVec_diagonal]; ring

/-- Unconditional nonpositivity of `⟪F, scaledGradStep eps J F⟫_ℝ`. -/
theorem inner_scaledGradStep_nonpos {n : ℕ} (eps : ℝ) (J : Matrix (Fin n) (Fin n) ℝ)
    (F : EuclideanSpace ℝ (Fin n)) : ⟪F, scaledGradStep eps J F⟫_ℝ ≤ 0 := by
  rw [inner_scaledGradStep_eq]
  exact neg_nonpos.mpr
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (scaledGradDiag_nonneg eps J i) (sq_nonneg _))

/-- Strict descent of `scaledGradStep` whenever `0 < eps`, `J ≠ 0`, and `F ≠ 0`. -/
theorem inner_scaledGradStep_neg {n : ℕ} {eps : ℝ} {J : Matrix (Fin n) (Fin n) ℝ}
    {F : EuclideanSpace ℝ (Fin n)} (heps : 0 < eps) (hJ : J ≠ 0) (hF : F ≠ 0) :
    ⟪F, scaledGradStep eps J F⟫_ℝ < 0 := by
  have hcoord : ∃ i : Fin n, F.ofLp i ≠ 0 := by by_contra! h0; exact hF (PiLp.ext h0)
  obtain ⟨i₀, hi₀⟩ := hcoord
  rw [inner_scaledGradStep_eq, neg_lt_zero]
  exact Finset.sum_pos'
    (fun i _ ↦ mul_nonneg (scaledGradDiag_nonneg eps J i) (sq_nonneg _))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (scaledGradDiag_pos heps hJ i₀) (sq_pos_of_ne_zero hi₀)⟩

/-- Search-direction selector: uses `newtonStep J F` when `J` is invertible and
`⟪F, newtonStep J F⟫_ℝ < 0`, falling back to `scaledGradStep eps J F` otherwise. -/
noncomputable def selectSearchDirection {n : ℕ} (eps : ℝ) (J : Matrix (Fin n) (Fin n) ℝ)
    (F : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := by
  classical
  exact if IsUnit J ∧ ⟪F, newtonStep J F⟫_ℝ < 0 then newtonStep J F else scaledGradStep eps J F

/-- Definitional unfolding of `selectSearchDirection`. -/
theorem selectSearchDirection_def {n : ℕ} (eps : ℝ) (J : Matrix (Fin n) (Fin n) ℝ)
    (F : EuclideanSpace ℝ (Fin n)) :
    selectSearchDirection eps J F = by
      classical
      exact if IsUnit J ∧ ⟪F, newtonStep J F⟫_ℝ < 0 then newtonStep J F
        else scaledGradStep eps J F := rfl

/-- When `IsUnit J` and `⟪F, newtonStep J F⟫_ℝ < 0`, `selectSearchDirection` returns
`newtonStep J F`. -/
theorem selectSearchDirection_eq_newtonStep {n : ℕ} (eps : ℝ)
    {J : Matrix (Fin n) (Fin n) ℝ} {F : EuclideanSpace ℝ (Fin n)}
    (hJ : IsUnit J) (hdesc : ⟪F, newtonStep J F⟫_ℝ < 0) :
    selectSearchDirection eps J F = newtonStep J F := by
  classical
  simp only [selectSearchDirection_def, hJ, hdesc, and_self, ↓reduceIte]

/-- Otherwise `selectSearchDirection` returns `scaledGradStep eps J F`. -/
theorem selectSearchDirection_eq_scaledGradStep {n : ℕ} (eps : ℝ)
    {J : Matrix (Fin n) (Fin n) ℝ} {F : EuclideanSpace ℝ (Fin n)}
    (hnot : ¬ (IsUnit J ∧ ⟪F, newtonStep J F⟫_ℝ < 0)) :
    selectSearchDirection eps J F = scaledGradStep eps J F := by
  classical
  simp only [selectSearchDirection_def, hnot, ↓reduceIte]

/-- When `J.PosDef` and `F ≠ 0`, `selectSearchDirection` selects `newtonStep J F`. -/
theorem selectSearchDirection_eq_newtonStep_of_posDef {n : ℕ} (eps : ℝ)
    {J : Matrix (Fin n) (Fin n) ℝ} {F : EuclideanSpace ℝ (Fin n)}
    (hJ : J.PosDef) (hF : F ≠ 0) : selectSearchDirection eps J F = newtonStep J F :=
  selectSearchDirection_eq_newtonStep eps hJ.isUnit (inner_newtonStep_neg_of_posDef hJ hF)

/-- Unconditional nonpositivity of `⟪F, selectSearchDirection eps J F⟫_ℝ`. -/
theorem inner_selectSearchDirection_nonpos {n : ℕ} (eps : ℝ) (J : Matrix (Fin n) (Fin n) ℝ)
    (F : EuclideanSpace ℝ (Fin n)) : ⟪F, selectSearchDirection eps J F⟫_ℝ ≤ 0 := by
  classical
  rw [selectSearchDirection_def]; split_ifs with h
  · exact h.2.le
  · exact inner_scaledGradStep_nonpos eps J F

/-- Strict descent guarantee: `0 < eps → J ≠ 0 → F ≠ 0` implies
`⟪F, selectSearchDirection eps J F⟫_ℝ < 0`. -/
theorem inner_selectSearchDirection_neg {n : ℕ} {eps : ℝ} {J : Matrix (Fin n) (Fin n) ℝ}
    {F : EuclideanSpace ℝ (Fin n)} (heps : 0 < eps) (hJ : J ≠ 0) (hF : F ≠ 0) :
    ⟪F, selectSearchDirection eps J F⟫_ℝ < 0 := by
  classical
  rw [selectSearchDirection_def]; split_ifs with h
  · exact h.2
  · exact inner_scaledGradStep_neg heps hJ hF

/-- Under $C^2$ regularity and `StrictDiagDomCond`, `selectSearchDirection` picks `newtonStep`. -/
theorem selectSearchDirection_proximalMerit_newton {n : ℕ} (eps : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xBar x : EuclideanSpace ℝ (Fin n)}
    {w : Fin n → ℝ} {cx : ℝ} (hf : ContDiffAt ℝ 2 f x)
    (hdom : StrictDiagDomCond (Optimization.hessianMatrix f x) w cx)
    (hF : innerResidual f xBar w cx x ≠ 0) :
    selectSearchDirection eps (innerHessian f w cx x) (innerResidual f xBar w cx x) =
      newtonStep (innerHessian f w cx x) (innerResidual f xBar w cx x) :=
  selectSearchDirection_eq_newtonStep_of_posDef eps (innerHessian_posDef hf hdom) hF

/-- Literal quadratic sign check `dzᵀ J dz < 0` appearing in the inner-loop pseudocode. -/
def alg2QuadCheck {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (dz : EuclideanSpace ℝ (Fin n)) : Prop := dz.ofLp ⬝ᵥ (J *ᵥ dz.ofLp) < 0

/-- Definitional unfolding of `alg2QuadCheck`. -/
theorem alg2QuadCheck_def {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (dz : EuclideanSpace ℝ (Fin n)) :
    alg2QuadCheck J dz = (dz.ofLp ⬝ᵥ (J *ᵥ dz.ofLp) < 0) := rfl

/-- Logical equivalence characterization of `alg2QuadCheck`. -/
@[simp, grind =] theorem alg2QuadCheck_iff {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (dz : EuclideanSpace ℝ (Fin n)) :
    alg2QuadCheck J dz ↔ dz.ofLp ⬝ᵥ (J *ᵥ dz.ofLp) < 0 := Iff.rfl

/-- Literal fallback trigger `⟪F, dz⟫_ℝ ≤ 0` appearing in the inner-loop pseudocode. -/
def alg2FallbackTrigger {n : ℕ} (F dz : EuclideanSpace ℝ (Fin n)) : Prop := ⟪F, dz⟫_ℝ ≤ 0

/-- Definitional unfolding of `alg2FallbackTrigger`. -/
theorem alg2FallbackTrigger_def {n : ℕ} (F dz : EuclideanSpace ℝ (Fin n)) :
    alg2FallbackTrigger F dz = (⟪F, dz⟫_ℝ ≤ 0) := rfl

/-- Logical equivalence characterization of `alg2FallbackTrigger`. -/
@[simp, grind =] theorem alg2FallbackTrigger_iff {n : ℕ} (F dz : EuclideanSpace ℝ (Fin n)) :
    alg2FallbackTrigger F dz ↔ ⟪F, dz⟫_ℝ ≤ 0 := Iff.rfl

/-- For unit `J`, `alg2QuadCheck J (newtonStep J F)` holds iff `newtonStep J F` is strict ascent. -/
theorem alg2QuadCheck_newtonStep_iff {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (F : EuclideanSpace ℝ (Fin n)) (hJ : IsUnit J) :
    alg2QuadCheck J (newtonStep J F) ↔ 0 < ⟪F, newtonStep J F⟫_ℝ := by
  rw [alg2QuadCheck_iff, inner_newtonStep_eq_neg_quadratic hJ]; exact neg_pos.symm

/-- For positive definite `J`, `alg2QuadCheck J dz` never holds for any vector `dz`. -/
theorem not_alg2QuadCheck_of_posDef {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.PosDef) (dz : EuclideanSpace ℝ (Fin n)) : ¬ alg2QuadCheck J dz := by
  rw [alg2QuadCheck_iff]
  by_cases hdz : dz.ofLp = 0
  · simp [hdz]
  · have hpos : 0 < dz.ofLp ⬝ᵥ (J *ᵥ dz.ofLp) := by
      simpa [star_trivial] using hJ.dotProduct_mulVec_pos hdz
    exact not_lt_of_ge hpos.le

/-- When `J.PosDef` and `F ≠ 0`, `newtonStep J F` is strict descent yet triggers
`alg2FallbackTrigger`. -/
theorem alg2FallbackTrigger_of_newtonStep_posDef {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    {F : EuclideanSpace ℝ (Fin n)} (hJ : J.PosDef) (hF : F ≠ 0) :
    alg2FallbackTrigger F (newtonStep J F) := (inner_newtonStep_neg_of_posDef hJ hF).le

/-- Any strict ascent direction fails to trigger `alg2FallbackTrigger`. -/
theorem not_alg2FallbackTrigger_of_ascent {n : ℕ} {F dz : EuclideanSpace ℝ (Fin n)}
    (hasc : 0 < ⟪F, dz⟫_ℝ) : ¬ alg2FallbackTrigger F dz := not_le_of_gt hasc

end FallbackAndDirection

/-! ### 3. Armijo backtracking line search -/

section ArmijoLineSearch

/-- Armijo sufficient-decrease condition `M (x + s • d) ≤ M x + c1 * s * ⟪gradM, d⟫_ℝ`. -/
def satisfiesArmijo {n : ℕ} (M : EuclideanSpace ℝ (Fin n) → ℝ)
    (gradM x d : EuclideanSpace ℝ (Fin n)) (c1 s : ℝ) : Prop :=
  M (x + s • d) ≤ M x + c1 * s * ⟪gradM, d⟫_ℝ

/-- Definitional unfolding of `satisfiesArmijo`. -/
theorem satisfiesArmijo_def {n : ℕ} (M : EuclideanSpace ℝ (Fin n) → ℝ)
    (gradM x d : EuclideanSpace ℝ (Fin n)) (c1 s : ℝ) :
    satisfiesArmijo M gradM x d c1 s = (M (x + s • d) ≤ M x + c1 * s * ⟪gradM, d⟫_ℝ) := rfl

/-- Logical equivalence characterization of `satisfiesArmijo`. -/
@[simp, grind =] theorem satisfiesArmijo_iff {n : ℕ} (M : EuclideanSpace ℝ (Fin n) → ℝ)
    (gradM x d : EuclideanSpace ℝ (Fin n)) (c1 s : ℝ) :
    satisfiesArmijo M gradM x d c1 s ↔ M (x + s • d) ≤ M x + c1 * s * ⟪gradM, d⟫_ℝ := Iff.rfl

/-- Strict merit decrease from `satisfiesArmijo` when `0 < c1`, `0 < s`, and `⟪gradM, d⟫_ℝ < 0`. -/
theorem lt_of_satisfiesArmijo {n : ℕ} {M : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradM x d : EuclideanSpace ℝ (Fin n)} {c1 s : ℝ}
    (harm : satisfiesArmijo M gradM x d c1 s) (hc1 : 0 < c1) (hs : 0 < s)
    (hdesc : ⟪gradM, d⟫_ℝ < 0) : M (x + s • d) < M x := by
  have hneg : c1 * s * ⟪gradM, d⟫_ℝ < 0 := mul_neg_of_pos_of_neg (mul_pos hc1 hs) hdesc
  linarith [(satisfiesArmijo_iff M gradM x d c1 s).mp harm]

/-- Monotone merit bound from `satisfiesArmijo` when `0 ≤ c1`, `0 ≤ s`, and `⟪gradM, d⟫_ℝ ≤ 0`. -/
theorem le_of_satisfiesArmijo {n : ℕ} {M : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradM x d : EuclideanSpace ℝ (Fin n)} {c1 s : ℝ}
    (harm : satisfiesArmijo M gradM x d c1 s) (hc1 : 0 ≤ c1) (hs : 0 ≤ s)
    (hdesc : ⟪gradM, d⟫_ℝ ≤ 0) : M (x + s • d) ≤ M x := by
  have hnonpos : c1 * s * ⟪gradM, d⟫_ℝ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc1 hs) hdesc
  linarith [(satisfiesArmijo_iff M gradM x d c1 s).mp harm]

private lemma hasDerivAt_line_normed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : E → ℝ} {M' : StrongDual ℝ E} {x d : E} (hM : HasFDerivAt M M' x) :
    HasDerivAt (fun s : ℝ ↦ M (x + s • d)) (M' d) 0 :=
  (by simpa using hM : HasFDerivAt M M' (x + (0 : ℝ) • d)).comp_hasDerivAt 0
    (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x)

/-- Directional derivative of `s ↦ proximalMerit f xBar w cx (x + s • d)` at `s = 0`. -/
theorem hasDerivAt_proximalMerit_line {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar x d : EuclideanSpace ℝ (Fin n)} (w : Fin n → ℝ) (cx : ℝ)
    (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun s : ℝ ↦ proximalMerit f xBar w cx (x + s • d))
      ⟪innerResidual f xBar w cx x, d⟫_ℝ 0 := by
  have hgrad := (hasGradientAt_proximalMerit (xBar := xBar) w cx hf).hasFDerivAt
  have hline := (hasDerivAt_line_normed (d := d) hgrad).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ congrArg _ (PiLp.ext fun _ ↦ rfl))
  simpa only [InnerProductSpace.toDual_apply_apply, ← innerResidual_eq hf] using hline

/-- Finite termination of geometric Armijo backtracking for `proximalMerit` along a descent ray. -/
theorem exists_armijo_backtrack_proximalMerit {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar x d : EuclideanSpace ℝ (Fin n)} {w : Fin n → ℝ} {cx c1 beta : ℝ}
    (hf : DifferentiableAt ℝ f x) (hdesc : ⟪innerResidual f xBar w cx x, d⟫_ℝ < 0)
    (hc1 : c1 < 1) (hbeta0 : 0 < beta) (hbeta1 : beta < 1) :
    ∃ j : ℕ, satisfiesArmijo (proximalMerit f xBar w cx) (innerResidual f xBar w cx x)
      x d c1 (beta ^ j) := by
  have hderiv : HasDerivWithinAt (fun s : ℝ ↦ proximalMerit f xBar w cx (x + s • d))
      ⟪innerResidual f xBar w cx x, d⟫_ℝ (Ici 0) 0 :=
    (hasDerivAt_proximalMerit_line w cx hf).hasDerivWithinAt
  obtain ⟨j, hj⟩ := Optimization.exists_armijo_backtrack_of_hasDerivWithinAt
    hderiv hdesc hc1 hbeta0 hbeta1
  refine ⟨j, ?_⟩; rw [satisfiesArmijo_iff]; simpa only [zero_smul, add_zero] using hj

/-- Recursive helper for `backtrackLineSearch` maintaining remaining step count and trial `s`. -/
noncomputable def backtrackLineSearchAux {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n) → ℝ) (gradM x d : EuclideanSpace ℝ (Fin n))
    (c1 beta sMin : ℝ) : ℕ → ℝ → Option ℝ
  | 0, _ => none
  | rem + 1, s => by
      classical
      exact if s < sMin then none
        else if satisfiesArmijo M gradM x d c1 s then some s
        else backtrackLineSearchAux M gradM x d c1 beta sMin rem (beta * s)

/-- Single-step unfolding of `backtrackLineSearchAux` at `rem + 1`. -/
theorem backtrackLineSearchAux_succ {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n) → ℝ) (gradM x d : EuclideanSpace ℝ (Fin n))
    (c1 beta sMin : ℝ) (rem : ℕ) (s : ℝ) :
    backtrackLineSearchAux M gradM x d c1 beta sMin (rem + 1) s = by
      classical
      exact if s < sMin then none
        else if satisfiesArmijo M gradM x d c1 s then some s
        else backtrackLineSearchAux M gradM x d c1 beta sMin rem (beta * s) := rfl

/-- Backtracking Armijo line search from `s = 1`, checking `sMin ≤ s` and `satisfiesArmijo`,
reducing `s ← beta * s` for up to `jMax` trials. -/
noncomputable def backtrackLineSearch {n : ℕ} (M : EuclideanSpace ℝ (Fin n) → ℝ)
    (gradM x d : EuclideanSpace ℝ (Fin n)) (c1 beta sMin : ℝ) (jMax : ℕ) : Option ℝ :=
  backtrackLineSearchAux M gradM x d c1 beta sMin jMax 1

/-- Definitional unfolding of `backtrackLineSearch`. -/
theorem backtrackLineSearch_def {n : ℕ} (M : EuclideanSpace ℝ (Fin n) → ℝ)
    (gradM x d : EuclideanSpace ℝ (Fin n)) (c1 beta sMin : ℝ) (jMax : ℕ) :
    backtrackLineSearch M gradM x d c1 beta sMin jMax =
      backtrackLineSearchAux M gradM x d c1 beta sMin jMax 1 := rfl

/-- With budget `jMax = 0`, `backtrackLineSearch` returns `none`. -/
@[simp] theorem backtrackLineSearch_zero {n : ℕ} (M : EuclideanSpace ℝ (Fin n) → ℝ)
    (gradM x d : EuclideanSpace ℝ (Fin n)) (c1 beta sMin : ℝ) :
    backtrackLineSearch M gradM x d c1 beta sMin 0 = none := rfl

private lemma backtrackLineSearchAux_spec {n : ℕ} (M : EuclideanSpace ℝ (Fin n) → ℝ)
    (gradM x d : EuclideanSpace ℝ (Fin n)) {c1 beta sMin : ℝ}
    (hbeta0 : 0 < beta) (hbeta1 : beta ≤ 1) (hsMin : 0 < sMin) :
    ∀ (rem : ℕ) (s0 s : ℝ), 0 < s0 → s0 ≤ 1 →
      backtrackLineSearchAux M gradM x d c1 beta sMin rem s0 = some s →
      sMin ≤ s ∧ 0 < s ∧ s ≤ 1 ∧ satisfiesArmijo M gradM x d c1 s
  | 0, _, _, _, _, hres => by simp [backtrackLineSearchAux] at hres
  | rem + 1, s0, s, hs0_pos, hs0_le, hres => by
      classical
      rw [backtrackLineSearchAux_succ] at hres
      by_cases hs0_min : s0 < sMin
      · simp only [hs0_min, ↓reduceIte] at hres; cases hres
      · simp only [hs0_min, ↓reduceIte] at hres
        by_cases harm : satisfiesArmijo M gradM x d c1 s0
        · simp only [harm, ↓reduceIte, Option.some.injEq] at hres; subst hres
          exact ⟨not_lt.mp hs0_min, hs0_pos, hs0_le, harm⟩
        · simp only [harm, ↓reduceIte] at hres
          exact backtrackLineSearchAux_spec M gradM x d hbeta0 hbeta1 hsMin rem (beta * s0) s
            (mul_pos hbeta0 hs0_pos) ((mul_le_of_le_one_left hs0_pos.le hbeta1).trans hs0_le) hres

/-- Soundness of `backtrackLineSearch`: any returned step length `s` satisfies
`sMin ≤ s ∧ 0 < s ∧ s ≤ 1 ∧ satisfiesArmijo M gradM x d c1 s`. -/
theorem backtrackLineSearch_spec {n : ℕ} {M : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradM x d : EuclideanSpace ℝ (Fin n)} {c1 beta sMin : ℝ} {jMax : ℕ} {s : ℝ}
    (hres : backtrackLineSearch M gradM x d c1 beta sMin jMax = some s)
    (hbeta0 : 0 < beta) (hbeta1 : beta ≤ 1) (hsMin : 0 < sMin) :
    sMin ≤ s ∧ 0 < s ∧ s ≤ 1 ∧ satisfiesArmijo M gradM x d c1 s :=
  backtrackLineSearchAux_spec M gradM x d hbeta0 hbeta1 hsMin jMax 1 s zero_lt_one le_rfl hres

/-- Strict merit decrease for any step accepted by `backtrackLineSearch` when `0 < c1` and
`⟪gradM, d⟫_ℝ < 0`. -/
theorem backtrackLineSearch_lt {n : ℕ} {M : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradM x d : EuclideanSpace ℝ (Fin n)} {c1 beta sMin : ℝ} {jMax : ℕ} {s : ℝ}
    (hres : backtrackLineSearch M gradM x d c1 beta sMin jMax = some s)
    (hbeta0 : 0 < beta) (hbeta1 : beta ≤ 1) (hsMin : 0 < sMin)
    (hc1 : 0 < c1) (hdesc : ⟪gradM, d⟫_ℝ < 0) : M (x + s • d) < M x :=
  have h := backtrackLineSearch_spec hres hbeta0 hbeta1 hsMin
  lt_of_satisfiesArmijo h.2.2.2 hc1 h.2.1 hdesc

private lemma backtrackLineSearchAux_isSome_of_exists {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n) → ℝ) (gradM x d : EuclideanSpace ℝ (Fin n))
    {c1 beta sMin : ℝ} (hbeta0 : 0 < beta) (hbeta1 : beta ≤ 1) :
    ∀ (j rem : ℕ) (s0 : ℝ), 0 < s0 → j < rem → sMin ≤ beta ^ j * s0 →
      satisfiesArmijo M gradM x d c1 (beta ^ j * s0) →
      ∃ s, backtrackLineSearchAux M gradM x d c1 beta sMin rem s0 = some s
  | _, 0, _, _, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | j, rem + 1, s0, hs0, hj, hsMin_le, harm => by
      classical
      have hs0_ge : sMin ≤ s0 :=
        hsMin_le.trans (mul_le_of_le_one_left hs0.le (pow_le_one₀ hbeta0.le hbeta1))
      rw [backtrackLineSearchAux_succ]; simp only [not_lt.mpr hs0_ge, ↓reduceIte]
      by_cases harm0 : satisfiesArmijo M gradM x d c1 s0
      · exact ⟨s0, by simp only [harm0, ↓reduceIte]⟩
      · simp only [harm0, ↓reduceIte]
        cases j with
        | zero => simp only [pow_zero, one_mul] at harm; exact absurd harm harm0
        | succ k =>
            have hpow_eq : beta ^ k * (beta * s0) = beta ^ (k + 1) * s0 := by rw [pow_succ']; ring
            exact backtrackLineSearchAux_isSome_of_exists M gradM x d hbeta0 hbeta1 k rem
              (beta * s0) (mul_pos hbeta0 hs0) (Nat.succ_lt_succ_iff.mp hj)
              (hpow_eq ▸ hsMin_le) (hpow_eq ▸ harm)

/-- Completeness of `backtrackLineSearch` whenever an admissible step `sMin ≤ beta ^ j` exists
within `jMax` trials. -/
theorem backtrackLineSearch_isSome_of_exists {n : ℕ} {M : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradM x d : EuclideanSpace ℝ (Fin n)} {c1 beta sMin : ℝ} {jMax : ℕ}
    (hbeta0 : 0 < beta) (hbeta1 : beta ≤ 1)
    (hex : ∃ j : ℕ, j < jMax ∧ sMin ≤ beta ^ j ∧ satisfiesArmijo M gradM x d c1 (beta ^ j)) :
    ∃ s, backtrackLineSearch M gradM x d c1 beta sMin jMax = some s := by
  obtain ⟨j, hj, hsMin_le, harm⟩ := hex
  exact backtrackLineSearchAux_isSome_of_exists M gradM x d hbeta0 hbeta1 j jMax 1
    zero_lt_one hj (by simpa only [mul_one] using hsMin_le) (by simpa only [mul_one] using harm)

end ArmijoLineSearch

/-! ### 4. Vector norms, diagnostics, and stopping criteria -/

section DiagnosticsAndStopping

/-- Vector $\ell_1$ norm `∑ i, |v.ofLp i|`. -/
def l1VecNorm {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : ℝ := ∑ i : Fin n, |v.ofLp i|

/-- Definitional unfolding of `l1VecNorm`. -/
theorem l1VecNorm_def {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    l1VecNorm v = ∑ i : Fin n, |v.ofLp i| := rfl

/-- Evaluation formula for `l1VecNorm`. -/
@[grind =] theorem l1VecNorm_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    l1VecNorm v = ∑ i : Fin n, |v.ofLp i| := rfl

/-- The $\ell_1$ norm of `0` is `0`. -/
@[simp, grind =] theorem l1VecNorm_zero {n : ℕ} :
    l1VecNorm (0 : EuclideanSpace ℝ (Fin n)) = 0 := by simp [l1VecNorm_apply]

/-- Nonnegativity of `l1VecNorm`. -/
theorem l1VecNorm_nonneg {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : 0 ≤ l1VecNorm v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Characterization `l1VecNorm v = 0 ↔ v = 0`. -/
theorem l1VecNorm_eq_zero_iff {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    l1VecNorm v = 0 ↔ v = 0 := by
  refine ⟨fun h0 ↦ PiLp.ext fun i ↦ ?_, fun h0 ↦ by simp [h0]⟩
  rw [l1VecNorm_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)] at h0
  exact abs_eq_zero.mp (h0 i (Finset.mem_univ i))

/-- Strict positivity `0 < l1VecNorm v ↔ v ≠ 0`. -/
theorem l1VecNorm_pos_iff {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : 0 < l1VecNorm v ↔ v ≠ 0 := by
  rw [lt_iff_le_and_ne]
  refine ⟨fun ⟨_, hne⟩ h0 ↦ hne.symm ((l1VecNorm_eq_zero_iff v).mpr h0),
    fun hne ↦ ⟨l1VecNorm_nonneg v, fun h0 ↦ hne ((l1VecNorm_eq_zero_iff v).mp h0.symm)⟩⟩

/-- Vector $\ell_\infty$ norm `max_i |v.ofLp i|` (returning `0` when `n = 0`). -/
def linftyVecNorm {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if h : 0 < n then Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i ↦ |v.ofLp i|) else 0

/-- Definitional unfolding of `linftyVecNorm`. -/
theorem linftyVecNorm_def {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    linftyVecNorm v = if h : 0 < n then
      Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i ↦ |v.ofLp i|) else 0 := rfl

/-- Nonnegativity of `linftyVecNorm`. -/
theorem linftyVecNorm_nonneg {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : 0 ≤ linftyVecNorm v := by
  rw [linftyVecNorm_def]; split_ifs with h
  · exact le_trans (abs_nonneg _)
      (Finset.le_sup' (fun i : Fin n ↦ |v.ofLp i|) (Finset.mem_univ ⟨0, h⟩))
  · exact le_rfl

/-- The $\ell_\infty$ norm of `0` is `0`. -/
@[simp, grind =] theorem linftyVecNorm_zero {n : ℕ} :
    linftyVecNorm (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  refine le_antisymm ?_ (linftyVecNorm_nonneg _)
  rw [linftyVecNorm_def]; split_ifs
  · exact Finset.sup'_le _ _ fun _ _ ↦ by simp
  · exact le_rfl

/-- Coordinatewise bound `|v.ofLp i| ≤ linftyVecNorm v`. -/
theorem abs_ofLp_le_linftyVecNorm {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |v.ofLp i| ≤ linftyVecNorm v := by
  have h : 0 < n := Fin.pos i
  rw [linftyVecNorm_def]; split_ifs
  exact Finset.le_sup' (fun k : Fin n ↦ |v.ofLp k|) (Finset.mem_univ i)

/-- Characterization `linftyVecNorm v = 0 ↔ v = 0`. -/
theorem linftyVecNorm_eq_zero_iff {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    linftyVecNorm v = 0 ↔ v = 0 := by
  refine ⟨fun h0 ↦ PiLp.ext fun i ↦ ?_, fun h0 ↦ by simp [h0]⟩
  exact abs_eq_zero.mp (le_antisymm (h0 ▸ abs_ofLp_le_linftyVecNorm v i) (abs_nonneg _))

/-- Strict positivity `0 < linftyVecNorm v ↔ v ≠ 0`. -/
theorem linftyVecNorm_pos_iff {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    0 < linftyVecNorm v ↔ v ≠ 0 := by
  rw [lt_iff_le_and_ne]
  refine ⟨fun ⟨_, hne⟩ h0 ↦ hne.symm ((linftyVecNorm_eq_zero_iff v).mpr h0),
    fun hne ↦ ⟨linftyVecNorm_nonneg v, fun h0 ↦ hne ((linftyVecNorm_eq_zero_iff v).mp h0.symm)⟩⟩

/-- Componentwise stagnation scale `max 1 (∑ j, |J i j| * max 1 |x.ofLp j|)`. -/
def stagnationScale {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : ℝ := max 1 (∑ j : Fin n, |J i j| * max 1 |x.ofLp j|)

/-- Definitional unfolding of `stagnationScale`. -/
theorem stagnationScale_def {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    stagnationScale J x = fun i ↦ max 1 (∑ j : Fin n, |J i j| * max 1 |x.ofLp j|) := rfl

/-- Pointwise evaluation formula for `stagnationScale`. -/
@[simp, grind =] theorem stagnationScale_apply {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    stagnationScale J x i = max 1 (∑ j : Fin n, |J i j| * max 1 |x.ofLp j|) := rfl

/-- Lower bound `1 ≤ stagnationScale J x i`. -/
theorem one_le_stagnationScale {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) : 1 ≤ stagnationScale J x i := le_max_left _ _

/-- Strict positivity `0 < stagnationScale J x i`. -/
theorem stagnationScale_pos {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) : 0 < stagnationScale J x i :=
  zero_lt_one.trans_le (one_le_stagnationScale J x i)

/-- Unscaled $\ell_1$ stationarity residual `‖F‖₁`. -/
def unscaledResidual {n : ℕ} (F : EuclideanSpace ℝ (Fin n)) : ℝ := l1VecNorm F

/-- Definitional unfolding of `unscaledResidual`. -/
theorem unscaledResidual_def {n : ℕ} (F : EuclideanSpace ℝ (Fin n)) :
    unscaledResidual F = l1VecNorm F := rfl

/-- Nonnegativity of `unscaledResidual`. -/
theorem unscaledResidual_nonneg {n : ℕ} (F : EuclideanSpace ℝ (Fin n)) :
    0 ≤ unscaledResidual F := l1VecNorm_nonneg F

/-- Characterization `unscaledResidual F = 0 ↔ F = 0`. -/
theorem unscaledResidual_eq_zero_iff {n : ℕ} (F : EuclideanSpace ℝ (Fin n)) :
    unscaledResidual F = 0 ↔ F = 0 := l1VecNorm_eq_zero_iff F

/-- Scaled $\ell_1$ residual `∑ i, |F.ofLp i| / stagnationScale J x i`. -/
noncomputable def scaledResidual {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (x F : EuclideanSpace ℝ (Fin n)) : ℝ := ∑ i : Fin n, |F.ofLp i| / stagnationScale J x i

/-- Definitional unfolding of `scaledResidual`. -/
theorem scaledResidual_def {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (x F : EuclideanSpace ℝ (Fin n)) :
    scaledResidual J x F = ∑ i : Fin n, |F.ofLp i| / stagnationScale J x i := rfl

/-- Identification `scaledResidual J x F = ‖(diagWeightMatrix (stagnationScale J x))⁻¹ *ᵥ F‖₁`. -/
theorem scaledResidual_eq_l1VecNorm_inv_mulVec {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (x F : EuclideanSpace ℝ (Fin n)) :
    scaledResidual J x F =
      l1VecNorm (WithLp.toLp 2 ((diagWeightMatrix (stagnationScale J x))⁻¹ *ᵥ F.ofLp)) := by
  have hinv : (diagWeightMatrix (stagnationScale J x))⁻¹ =
      diagWeightMatrix (fun i ↦ (stagnationScale J x i)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [diagWeightMatrix_def, diagWeightMatrix_def, Matrix.diagonal_mul_diagonal]
    have hones : (fun i ↦ stagnationScale J x i * (stagnationScale J x i)⁻¹) = fun _ ↦ (1 : ℝ) :=
      funext fun i ↦ mul_inv_cancel₀ (stagnationScale_pos J x i).ne'
    rw [hones, Matrix.diagonal_one]
  rw [scaledResidual_def, l1VecNorm_def, hinv, diagWeightMatrix_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change |F.ofLp i| / stagnationScale J x i =
    |(Matrix.diagonal (fun j ↦ (stagnationScale J x j)⁻¹) *ᵥ F.ofLp) i|
  rw [Matrix.mulVec_diagonal, abs_mul,
    abs_of_pos (inv_pos.mpr (stagnationScale_pos J x i)), div_eq_inv_mul]

/-- Nonnegativity of `scaledResidual`. -/
theorem scaledResidual_nonneg {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (x F : EuclideanSpace ℝ (Fin n)) : 0 ≤ scaledResidual J x F :=
  Finset.sum_nonneg fun i _ ↦ div_nonneg (abs_nonneg _) (stagnationScale_pos J x i).le

/-- Upper bound `scaledResidual J x F ≤ unscaledResidual F`. -/
theorem scaledResidual_le_unscaledResidual {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (x F : EuclideanSpace ℝ (Fin n)) : scaledResidual J x F ≤ unscaledResidual F := by
  rw [scaledResidual_def, unscaledResidual_def, l1VecNorm_def]
  exact Finset.sum_le_sum fun i _ ↦ div_le_self (abs_nonneg _) (one_le_stagnationScale J x i)

/-- Characterization `scaledResidual J x F = 0 ↔ F = 0`. -/
theorem scaledResidual_eq_zero_iff {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (x F : EuclideanSpace ℝ (Fin n)) : scaledResidual J x F = 0 ↔ F = 0 := by
  refine ⟨fun h0 ↦ PiLp.ext fun i ↦ ?_, fun h0 ↦ by simp [scaledResidual_def, h0]⟩
  rw [scaledResidual_def, Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ ↦ div_nonneg (abs_nonneg _) (stagnationScale_pos J x j).le)] at h0
  exact abs_eq_zero.mp ((div_eq_zero_iff.mp (h0 i (Finset.mem_univ i))).resolve_right
    (stagnationScale_pos J x i).ne')

/-- Stalled-iteration diagnostic `scaledResidual J x F ≤ tauRaw ∧ |⟪F, dz⟫_ℝ| ≤ tauSlope`. -/
def isStalled {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (x F dz : EuclideanSpace ℝ (Fin n))
    (tauRaw tauSlope : ℝ) : Prop := scaledResidual J x F ≤ tauRaw ∧ |⟪F, dz⟫_ℝ| ≤ tauSlope

/-- Definitional unfolding of `isStalled`. -/
theorem isStalled_def {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (x F dz : EuclideanSpace ℝ (Fin n))
    (tauRaw tauSlope : ℝ) : isStalled J x F dz tauRaw tauSlope =
      (scaledResidual J x F ≤ tauRaw ∧ |⟪F, dz⟫_ℝ| ≤ tauSlope) := rfl

/-- Logical equivalence characterization of `isStalled`. -/
@[simp, grind =] theorem isStalled_iff {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (x F dz : EuclideanSpace ℝ (Fin n)) (tauRaw tauSlope : ℝ) :
    isStalled J x F dz tauRaw tauSlope ↔
      scaledResidual J x F ≤ tauRaw ∧ |⟪F, dz⟫_ℝ| ≤ tauSlope := Iff.rfl

/-- Productive-step reduction test `unscaledResidual FNext ≤ gamma * unscaledResidual FCurr`. -/
def isProductiveStep {n : ℕ} (FNext FCurr : EuclideanSpace ℝ (Fin n)) (gamma : ℝ) : Prop :=
  unscaledResidual FNext ≤ gamma * unscaledResidual FCurr

/-- Definitional unfolding of `isProductiveStep`. -/
theorem isProductiveStep_def {n : ℕ} (FNext FCurr : EuclideanSpace ℝ (Fin n)) (gamma : ℝ) :
    isProductiveStep FNext FCurr gamma =
      (unscaledResidual FNext ≤ gamma * unscaledResidual FCurr) := rfl

/-- Logical equivalence characterization of `isProductiveStep`. -/
@[simp, grind =] theorem isProductiveStep_iff {n : ℕ} (FNext FCurr : EuclideanSpace ℝ (Fin n))
    (gamma : ℝ) : isProductiveStep FNext FCurr gamma ↔
      unscaledResidual FNext ≤ gamma * unscaledResidual FCurr := Iff.rfl

/-- Under `gamma < 1` and `FCurr ≠ 0`, a productive step strictly decreases `unscaledResidual`. -/
theorem unscaledResidual_lt_of_isProductiveStep {n : ℕ}
    {FNext FCurr : EuclideanSpace ℝ (Fin n)} {gamma : ℝ}
    (hprod : isProductiveStep FNext FCurr gamma) (hgamma : gamma < 1) (hF : FCurr ≠ 0) :
    unscaledResidual FNext < unscaledResidual FCurr := by
  have hr : 0 < unscaledResidual FCurr := (l1VecNorm_pos_iff FCurr).mpr hF
  have hlt : gamma * unscaledResidual FCurr < 1 * unscaledResidual FCurr :=
    mul_lt_mul_of_pos_right hgamma hr
  rw [one_mul] at hlt
  exact ((isProductiveStep_iff FNext FCurr gamma).mp hprod).trans_lt hlt

/-- Small-step test `linftyVecNorm step ≤ tauSmall * max 1 (linftyVecNorm x)`. -/
def isSmallStep {n : ℕ} (x step : EuclideanSpace ℝ (Fin n)) (tauSmall : ℝ) : Prop :=
  linftyVecNorm step ≤ tauSmall * max 1 (linftyVecNorm x)

/-- Definitional unfolding of `isSmallStep`. -/
theorem isSmallStep_def {n : ℕ} (x step : EuclideanSpace ℝ (Fin n)) (tauSmall : ℝ) :
    isSmallStep x step tauSmall = (linftyVecNorm step ≤ tauSmall * max 1 (linftyVecNorm x)) := rfl

/-- Logical equivalence characterization of `isSmallStep`. -/
@[simp, grind =] theorem isSmallStep_iff {n : ℕ} (x step : EuclideanSpace ℝ (Fin n))
    (tauSmall : ℝ) : isSmallStep x step tauSmall ↔
      linftyVecNorm step ≤ tauSmall * max 1 (linftyVecNorm x) := Iff.rfl

/-- A zero step satisfies `isSmallStep` whenever `0 ≤ tauSmall`. -/
theorem isSmallStep_zero {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {tauSmall : ℝ}
    (htau : 0 ≤ tauSmall) : isSmallStep x 0 tauSmall := by
  rw [isSmallStep_iff, linftyVecNorm_zero]
  exact mul_nonneg htau (zero_le_one.trans (le_max_left 1 _))

/-- Curvature-based diagonal factor `(max 1 |(J *ᵥ x.ofLp) i|)⁻¹` for scaled stationarity. -/
noncomputable def convScale {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℝ := (max 1 |(J *ᵥ x.ofLp) i|)⁻¹

/-- Definitional unfolding of `convScale`. -/
theorem convScale_def {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    convScale J x = fun i ↦ (max 1 |(J *ᵥ x.ofLp) i|)⁻¹ := rfl

/-- Pointwise evaluation formula for `convScale`. -/
@[simp, grind =] theorem convScale_apply {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    convScale J x i = (max 1 |(J *ᵥ x.ofLp) i|)⁻¹ := rfl

/-- Every component of `convScale` is strictly positive. -/
theorem convScale_pos {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : 0 < convScale J x i := inv_pos.mpr (zero_lt_one.trans_le (le_max_left 1 _))

/-- Every component of `convScale` is at most `1`. -/
theorem convScale_le_one {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : convScale J x i ≤ 1 := inv_le_one_of_one_le₀ (le_max_left 1 _)

/-- Unscaled inner convergence criterion `0 < n ∧ l1VecNorm F / n < tauInner`. -/
def innerUnscaledConverged {n : ℕ} (F : EuclideanSpace ℝ (Fin n)) (tauInner : ℝ) : Prop :=
  0 < n ∧ l1VecNorm F / (n : ℝ) < tauInner

/-- Definitional unfolding of `innerUnscaledConverged`. -/
theorem innerUnscaledConverged_def {n : ℕ} (F : EuclideanSpace ℝ (Fin n)) (tauInner : ℝ) :
    innerUnscaledConverged F tauInner = (0 < n ∧ l1VecNorm F / (n : ℝ) < tauInner) := rfl

/-- Logical equivalence characterization of `innerUnscaledConverged`. -/
@[simp, grind =] theorem innerUnscaledConverged_iff {n : ℕ} (F : EuclideanSpace ℝ (Fin n))
    (tauInner : ℝ) :
    innerUnscaledConverged F tauInner ↔ 0 < n ∧ l1VecNorm F / (n : ℝ) < tauInner := Iff.rfl

/-- At `F = 0`, `innerUnscaledConverged` holds whenever `0 < n` and `0 < tauInner`. -/
theorem innerUnscaledConverged_zero {n : ℕ} {tauInner : ℝ} (hn : 0 < n) (htau : 0 < tauInner) :
    innerUnscaledConverged (0 : EuclideanSpace ℝ (Fin n)) tauInner := by
  rw [innerUnscaledConverged_iff, l1VecNorm_zero, zero_div]; exact ⟨hn, htau⟩

/-- If `0 < n`, `0 < tauInner`, and `innerUnscaledConverged F tauInner` fails, then `F ≠ 0`. -/
theorem ne_zero_of_not_innerUnscaledConverged {n : ℕ} {F : EuclideanSpace ℝ (Fin n)}
    {tauInner : ℝ} (hn : 0 < n) (htau : 0 < tauInner)
    (hnot : ¬ innerUnscaledConverged F tauInner) : F ≠ 0 := by
  intro h0; subst h0; exact hnot (innerUnscaledConverged_zero hn htau)

/-- Scaled inner convergence criterion
`0 < n ∧ (∑ i, convScale J x i * |F.ofLp i|) / n < tauScaled`. -/
def innerScaledConverged {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (x F : EuclideanSpace ℝ (Fin n)) (tauScaled : ℝ) : Prop :=
  0 < n ∧ (∑ i : Fin n, convScale J x i * |F.ofLp i|) / (n : ℝ) < tauScaled

/-- Definitional unfolding of `innerScaledConverged`. -/
theorem innerScaledConverged_def {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (x F : EuclideanSpace ℝ (Fin n)) (tauScaled : ℝ) : innerScaledConverged J x F tauScaled =
      (0 < n ∧ (∑ i : Fin n, convScale J x i * |F.ofLp i|) / (n : ℝ) < tauScaled) := rfl

/-- Logical equivalence characterization of `innerScaledConverged`. -/
@[simp, grind =] theorem innerScaledConverged_iff {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (x F : EuclideanSpace ℝ (Fin n)) (tauScaled : ℝ) : innerScaledConverged J x F tauScaled ↔
      0 < n ∧ (∑ i : Fin n, convScale J x i * |F.ofLp i|) / (n : ℝ) < tauScaled := Iff.rfl

/-- At `F = 0`, `innerScaledConverged` holds whenever `0 < n` and `0 < tauScaled`. -/
theorem innerScaledConverged_zero {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) {tauScaled : ℝ} (hn : 0 < n) (htau : 0 < tauScaled) :
    innerScaledConverged J x 0 tauScaled := by
  rw [innerScaledConverged_iff]; simpa using ⟨hn, htau⟩

/-- Since `convScale J x i ≤ 1`, unscaled convergence with `tauInner ≤ tauScaled` implies scaled. -/
theorem innerScaledConverged_of_innerUnscaledConverged {n : ℕ}
    (J : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n))
    {F : EuclideanSpace ℝ (Fin n)} {tauInner tauScaled : ℝ}
    (hle : tauInner ≤ tauScaled) (hconv : innerUnscaledConverged F tauInner) :
    innerScaledConverged J x F tauScaled := by
  rw [innerUnscaledConverged_iff] at hconv; rw [innerScaledConverged_iff]; refine ⟨hconv.1, ?_⟩
  have hsum : ∑ i : Fin n, convScale J x i * |F.ofLp i| ≤ l1VecNorm F := by
    rw [l1VecNorm_def]; refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (convScale_le_one J x i) (abs_nonneg _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hconv.1
  exact ((div_le_div_of_nonneg_right hsum hn_pos.le).trans_lt hconv.2).trans_le hle

end DiagnosticsAndStopping

/-! ### 5. Inner solver parameters, loop, merit monotonicity, and witnesses -/

section InnerSolverLoop

/-- Algorithmic tolerances, line-search constants, and iteration limits for `innerSolve`. -/
structure InnerParams where
  /-- Strict unscaled inner stationarity tolerance. -/ tauInner : ℝ
  /-- Scaled inner stationarity tolerance. -/ tauScaled : ℝ
  /-- Scaled residual threshold recorded for stagnation diagnostics. -/ tauStagnation : ℝ
  /-- Scaled residual threshold for stalled-iteration detection. -/ tauRaw : ℝ
  /-- Directional-slope threshold for stalled-iteration detection. -/ tauSlope : ℝ
  /-- Relative step-size threshold for small-step detection. -/ tauSmall : ℝ
  /-- Productive residual-reduction factor in `(0, 1)`. -/ gamma : ℝ
  /-- Safeguarding coefficient in the scaled-gradient fallback matrix. -/ epsGrad : ℝ
  /-- Armijo sufficient-decrease constant in `(0, 1)`. -/ c1 : ℝ
  /-- Armijo backtracking contraction factor in `(0, 1)`. -/ beta : ℝ
  /-- Minimum admissible Armijo step length in `(0, 1]`. -/ sMin : ℝ
  /-- Maximum number of inner iterations. -/ nMax : ℕ
  /-- Maximum number of Armijo backtracking trials per inner iteration. -/ jMax : ℕ
  /-- Number of consecutive unproductive iterations triggering stagnation. -/ nStagnation : ℕ
  /-- Number of consecutive small steps triggering early termination. -/ nSmall : ℕ

/-- Admissibility conditions on an `InnerParams` configuration. -/
def InnerParams.WellFormed (p : InnerParams) : Prop :=
  0 < p.tauInner ∧ 0 < p.tauScaled ∧ 0 < p.tauStagnation ∧ 0 < p.tauRaw ∧
    0 < p.tauSlope ∧ 0 < p.tauSmall ∧ 0 < p.gamma ∧ p.gamma < 1 ∧
    0 < p.epsGrad ∧ 0 < p.c1 ∧ p.c1 < 1 ∧ 0 < p.beta ∧ p.beta < 1 ∧
    0 < p.sMin ∧ p.sMin ≤ 1 ∧ 0 < p.nMax ∧ 0 < p.jMax ∧ 0 < p.nStagnation ∧ 0 < p.nSmall

/-- Equivalence characterization of `InnerParams.WellFormed`. -/
theorem InnerParams.WellFormed_def (p : InnerParams) :
    p.WellFormed ↔ 0 < p.tauInner ∧ 0 < p.tauScaled ∧ 0 < p.tauStagnation ∧ 0 < p.tauRaw ∧
      0 < p.tauSlope ∧ 0 < p.tauSmall ∧ 0 < p.gamma ∧ p.gamma < 1 ∧ 0 < p.epsGrad ∧
      0 < p.c1 ∧ p.c1 < 1 ∧ 0 < p.beta ∧ p.beta < 1 ∧ 0 < p.sMin ∧ p.sMin ≤ 1 ∧
      0 < p.nMax ∧ 0 < p.jMax ∧ 0 < p.nStagnation ∧ 0 < p.nSmall := Iff.rfl

namespace InnerParams.WellFormed
/-- Positivity of `tauInner`. -/
theorem tauInner_pos {p : InnerParams} (hp : p.WellFormed) : 0 < p.tauInner := hp.1
/-- Positivity of `tauScaled`. -/
theorem tauScaled_pos {p : InnerParams} (hp : p.WellFormed) : 0 < p.tauScaled := hp.2.1
/-- Positivity of `gamma`. -/
theorem gamma_pos {p : InnerParams} (hp : p.WellFormed) : 0 < p.gamma := hp.2.2.2.2.2.2.1
/-- Upper bound `gamma < 1`. -/
theorem gamma_lt_one {p : InnerParams} (hp : p.WellFormed) : p.gamma < 1 := hp.2.2.2.2.2.2.2.1
/-- Positivity of `epsGrad`. -/
theorem epsGrad_pos {p : InnerParams} (hp : p.WellFormed) : 0 < p.epsGrad :=
  hp.2.2.2.2.2.2.2.2.1
/-- Positivity of `c1`. -/
theorem c1_pos {p : InnerParams} (hp : p.WellFormed) : 0 < p.c1 := hp.2.2.2.2.2.2.2.2.2.1
/-- Upper bound `c1 < 1`. -/
theorem c1_lt_one {p : InnerParams} (hp : p.WellFormed) : p.c1 < 1 := hp.2.2.2.2.2.2.2.2.2.2.1
/-- Positivity of `beta`. -/
theorem beta_pos {p : InnerParams} (hp : p.WellFormed) : 0 < p.beta :=
  hp.2.2.2.2.2.2.2.2.2.2.2.1
/-- Upper bound `beta < 1`. -/
theorem beta_lt_one {p : InnerParams} (hp : p.WellFormed) : p.beta < 1 :=
  hp.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- Positivity of `sMin`. -/
theorem sMin_pos {p : InnerParams} (hp : p.WellFormed) : 0 < p.sMin :=
  hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- Upper bound `sMin ≤ 1`. -/
theorem sMin_le_one {p : InnerParams} (hp : p.WellFormed) : p.sMin ≤ 1 :=
  hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- Positivity of `nMax`. -/
theorem nMax_pos {p : InnerParams} (hp : p.WellFormed) : 0 < p.nMax :=
  hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- Positivity of `jMax`. -/
theorem jMax_pos {p : InnerParams} (hp : p.WellFormed) : 0 < p.jMax :=
  hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
end InnerParams.WellFormed

/-- Benchmark configuration from the experimental table (`tauInner = 10^-12`, `tauScaled = 10^-16`,
`tauStagnation = 10^-12`, `tauRaw = 10^-6`, `gamma = 0.5`, `c1 = 10^-4`, `beta = 0.75`,
`sMin = 10^-20`, `nMax = 20`, `nStagnation = 3`) and `epsGrad = 1.5e-8`, paired with representative
non-tabulated thresholds (`tauSlope = 10^-12`, `tauSmall = 10^-12`, `jMax = 200`, `nSmall = 3`). -/
noncomputable def table1InnerParams : InnerParams where
  tauInner := (1e-12 : ℝ); tauScaled := (1e-16 : ℝ); tauStagnation := (1e-12 : ℝ)
  tauRaw := (1e-6 : ℝ); tauSlope := (1e-12 : ℝ); tauSmall := (1e-12 : ℝ)
  gamma := 0.5; epsGrad := (1.5e-8 : ℝ); c1 := (1e-4 : ℝ); beta := 0.75; sMin := (1e-20 : ℝ)
  nMax := 20; jMax := 200; nStagnation := 3; nSmall := 3

/-- The benchmark configuration `table1InnerParams` satisfies `InnerParams.WellFormed`. -/
theorem table1InnerParams_wellFormed : table1InnerParams.WellFormed := by
  dsimp [InnerParams.WellFormed, table1InnerParams]; norm_num

/-- Termination status returned by `innerSolve`. -/
inductive InnerStatus where
  /-- Terminated by the strict unscaled inner stationarity test. -/ | unscaledConverged
  /-- Terminated by the curvature-scaled inner stationarity test. -/ | scaledConverged
  /-- Early exit after a stalled line search (returning the last accepted iterate). -/ | stalled
  /-- Early exit after consecutive unproductive steps. -/ | stagnated
  /-- Early exit after consecutive small accepted steps. -/ | smallSteps
  /-- Reached the maximum inner iteration limit. -/ | maxIterations
  /-- Failed due to an unacceptable line search or non-descent direction. -/ | lineSearchFailed
  deriving DecidableEq, Repr

/-- Whether an `InnerStatus` represents successful convergence. -/
def InnerStatus.isConverged : InnerStatus → Bool
  | .unscaledConverged | .scaledConverged => true
  | _ => false

/-- Whether an `InnerStatus` represents an accepted or interrupted inner outcome (not failure). -/
def InnerStatus.isAccepted : InnerStatus → Bool
  | .lineSearchFailed => false
  | _ => true

/-- Result returned by `innerSolve`. -/
structure InnerResult (n : ℕ) where
  /-- Last accepted inner iterate. -/ iterate : EuclideanSpace ℝ (Fin n)
  /-- Termination status of the inner solver. -/ status : InnerStatus
  /-- Number of accepted line-search steps taken. -/ acceptedSteps : ℕ

/-- Single inner-loop transition step given continuation `cont`. -/
noncomputable def innerSolveStep {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) (w : Fin n → ℝ) (cx : ℝ) (p : InnerParams)
    (cont : EuclideanSpace ℝ (Fin n) → ℕ → ℕ → ℕ → InnerResult n)
    (z : EuclideanSpace ℝ (Fin n)) (k stagnCount smallCount : ℕ) : InnerResult n := by
  classical
  let F := innerResidual f xBar w cx z
  let J := innerHessian f w cx z
  exact if innerUnscaledConverged F p.tauInner then ⟨z, .unscaledConverged, k⟩
    else if innerScaledConverged J z F p.tauScaled then ⟨z, .scaledConverged, k⟩
    else
      let d := selectSearchDirection p.epsGrad J F
      if ⟪F, d⟫_ℝ < 0 then
        match backtrackLineSearch (proximalMerit f xBar w cx) F z d
            p.c1 p.beta p.sMin p.jMax with
        | none =>
            if isStalled J z F d p.tauRaw p.tauSlope then ⟨z, .stalled, k⟩
            else ⟨z, .lineSearchFailed, k⟩
        | some s =>
            let step := s • d
            let zNext := z + step
            let FNext := innerResidual f xBar w cx zNext
            let stagnNext := if ¬ isProductiveStep FNext F p.gamma ∧
                scaledResidual J z F ≤ p.tauScaled then stagnCount + 1 else 0
            let smallNext := if isSmallStep z step p.tauSmall then smallCount + 1 else 0
            if p.nStagnation ≤ stagnNext then ⟨zNext, .stagnated, k + 1⟩
            else if p.nSmall ≤ smallNext then ⟨zNext, .smallSteps, k + 1⟩
            else cont zNext (k + 1) stagnNext smallNext
      else ⟨z, .lineSearchFailed, k⟩

/-- Definitional unfolding of `innerSolveStep`. -/
theorem innerSolveStep_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) (w : Fin n → ℝ) (cx : ℝ) (p : InnerParams)
    (cont : EuclideanSpace ℝ (Fin n) → ℕ → ℕ → ℕ → InnerResult n)
    (z : EuclideanSpace ℝ (Fin n)) (k stagnCount smallCount : ℕ) :
    innerSolveStep f xBar w cx p cont z k stagnCount smallCount = by
      classical
      let F := innerResidual f xBar w cx z
      let J := innerHessian f w cx z
      exact if innerUnscaledConverged F p.tauInner then ⟨z, .unscaledConverged, k⟩
        else if innerScaledConverged J z F p.tauScaled then ⟨z, .scaledConverged, k⟩
        else
          let d := selectSearchDirection p.epsGrad J F
          if ⟪F, d⟫_ℝ < 0 then
            match backtrackLineSearch (proximalMerit f xBar w cx) F z d
                p.c1 p.beta p.sMin p.jMax with
            | none =>
                if isStalled J z F d p.tauRaw p.tauSlope then ⟨z, .stalled, k⟩
                else ⟨z, .lineSearchFailed, k⟩
            | some s =>
                let step := s • d
                let zNext := z + step
                let FNext := innerResidual f xBar w cx zNext
                let stagnNext := if ¬ isProductiveStep FNext F p.gamma ∧
                    scaledResidual J z F ≤ p.tauScaled then stagnCount + 1 else 0
                let smallNext := if isSmallStep z step p.tauSmall then smallCount + 1 else 0
                if p.nStagnation ≤ stagnNext then ⟨zNext, .stagnated, k + 1⟩
                else if p.nSmall ≤ smallNext then ⟨zNext, .smallSteps, k + 1⟩
                else cont zNext (k + 1) stagnNext smallNext
          else ⟨z, .lineSearchFailed, k⟩ := rfl

/-- Early exit of `innerSolveStep` when `innerUnscaledConverged` holds. -/
theorem innerSolveStep_of_unscaledConverged {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xBar : EuclideanSpace ℝ (Fin n)) (w : Fin n → ℝ)
    (cx : ℝ) (p : InnerParams)
    (cont : EuclideanSpace ℝ (Fin n) → ℕ → ℕ → ℕ → InnerResult n)
    (z : EuclideanSpace ℝ (Fin n)) (k stagnCount smallCount : ℕ)
    (hconv : innerUnscaledConverged (innerResidual f xBar w cx z) p.tauInner) :
    innerSolveStep f xBar w cx p cont z k stagnCount smallCount =
      ⟨z, .unscaledConverged, k⟩ := by
  classical
  rw [innerSolveStep_def]
  simp only [hconv, ↓reduceIte]

/-- Single accepted backtracking line-search step of `innerSolveStep` advancing to `cont`. -/
theorem innerSolveStep_of_lineSearch {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xBar : EuclideanSpace ℝ (Fin n)) (w : Fin n → ℝ)
    (cx : ℝ) (p : InnerParams)
    (cont : EuclideanSpace ℝ (Fin n) → ℕ → ℕ → ℕ → InnerResult n)
    (z : EuclideanSpace ℝ (Fin n)) (k stagnCount smallCount : ℕ)
    (hnot1 : ¬ innerUnscaledConverged (innerResidual f xBar w cx z) p.tauInner)
    (hnot2 : ¬ innerScaledConverged (innerHessian f w cx z) z
      (innerResidual f xBar w cx z) p.tauScaled)
    {s : ℝ}
    (hdesc : ⟪innerResidual f xBar w cx z,
      selectSearchDirection p.epsGrad (innerHessian f w cx z)
        (innerResidual f xBar w cx z)⟫_ℝ < 0)
    (hls : backtrackLineSearch (proximalMerit f xBar w cx) (innerResidual f xBar w cx z) z
      (selectSearchDirection p.epsGrad (innerHessian f w cx z)
        (innerResidual f xBar w cx z))
      p.c1 p.beta p.sMin p.jMax = some s)
    (hprod : isProductiveStep
      (innerResidual f xBar w cx (z + s • selectSearchDirection p.epsGrad
        (innerHessian f w cx z) (innerResidual f xBar w cx z)))
      (innerResidual f xBar w cx z) p.gamma)
    (hnotsmall : ¬ isSmallStep z (s • selectSearchDirection p.epsGrad
      (innerHessian f w cx z) (innerResidual f xBar w cx z)) p.tauSmall)
    (hstag_lt : ¬ p.nStagnation ≤ 0) (hsmall_lt : ¬ p.nSmall ≤ 0) :
    innerSolveStep f xBar w cx p cont z k stagnCount smallCount =
      cont (z + s • selectSearchDirection p.epsGrad (innerHessian f w cx z)
        (innerResidual f xBar w cx z)) (k + 1) 0 0 := by
  classical
  rw [innerSolveStep_def]
  dsimp only
  simp only [hnot1, hnot2, hdesc, hls, hprod, not_true_eq_false, false_and, hnotsmall,
    hstag_lt, hsmall_lt, ↓reduceIte]

/-- Recursive loop helper for `innerSolve`. -/
noncomputable def innerSolveAux {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) (w : Fin n → ℝ) (cx : ℝ) (p : InnerParams) :
    ℕ → EuclideanSpace ℝ (Fin n) → ℕ → ℕ → ℕ → InnerResult n
  | 0, z, k, _, _ => ⟨z, .maxIterations, k⟩
  | rem + 1, z, k, stagnCount, smallCount =>
      innerSolveStep f xBar w cx p (innerSolveAux f xBar w cx p rem) z k stagnCount smallCount

/-- Single-step unfolding of `innerSolveAux` at `rem + 1`. -/
theorem innerSolveAux_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) (w : Fin n → ℝ) (cx : ℝ) (p : InnerParams)
    (rem : ℕ) (z : EuclideanSpace ℝ (Fin n)) (k stagnCount smallCount : ℕ) :
    innerSolveAux f xBar w cx p (rem + 1) z k stagnCount smallCount =
      innerSolveStep f xBar w cx p (innerSolveAux f xBar w cx p rem) z k stagnCount smallCount :=
  rfl

/-- Noncomputable inner Newton solver running at most `p.nMax` iterations. -/
noncomputable def innerSolve {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) (w : Fin n → ℝ) (cx : ℝ) (p : InnerParams)
    (z0 : EuclideanSpace ℝ (Fin n)) : InnerResult n :=
  innerSolveAux f xBar w cx p p.nMax z0 0 0 0

/-- Definitional unfolding of `innerSolve`. -/
theorem innerSolve_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) (w : Fin n → ℝ) (cx : ℝ) (p : InnerParams)
    (z0 : EuclideanSpace ℝ (Fin n)) :
    innerSolve f xBar w cx p z0 = innerSolveAux f xBar w cx p p.nMax z0 0 0 0 := rfl

private lemma innerSolveAux_spec {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) (w : Fin n → ℝ) (cx : ℝ) {p : InnerParams}
    (hp : p.WellFormed) :
    ∀ (rem : ℕ) (z : EuclideanSpace ℝ (Fin n)) (k stagnCount smallCount : ℕ),
      let res := innerSolveAux f xBar w cx p rem z k stagnCount smallCount
      k ≤ res.acceptedSteps ∧ res.acceptedSteps ≤ k + rem ∧
      proximalMerit f xBar w cx res.iterate ≤ proximalMerit f xBar w cx z ∧
      (k < res.acceptedSteps →
        proximalMerit f xBar w cx res.iterate < proximalMerit f xBar w cx z)
  | 0, z, k, _, _ => by
      dsimp [innerSolveAux]; exact ⟨le_rfl, le_rfl, le_rfl, fun hlt ↦ absurd hlt (lt_irrefl k)⟩
  | rem + 1, z, k, stagnCount, smallCount => by
      classical
      rw [innerSolveAux_succ, innerSolveStep_def]; dsimp only
      set F := innerResidual f xBar w cx z
      set J := innerHessian f w cx z
      set d := selectSearchDirection p.epsGrad J F
      have hnoop : k ≤ k ∧ k ≤ k + (rem + 1) ∧
          proximalMerit f xBar w cx z ≤ proximalMerit f xBar w cx z ∧
          (k < k → proximalMerit f xBar w cx z < proximalMerit f xBar w cx z) :=
        ⟨le_rfl, Nat.le_add_right k (rem + 1), le_rfl, fun hlt ↦ absurd hlt (lt_irrefl k)⟩
      by_cases hconv1 : innerUnscaledConverged F p.tauInner
      · simp only [hconv1, ↓reduceIte]; exact hnoop
      · simp only [hconv1, ↓reduceIte]
        by_cases hconv2 : innerScaledConverged J z F p.tauScaled
        · simp only [hconv2, ↓reduceIte]; exact hnoop
        · simp only [hconv2, ↓reduceIte]
          by_cases hdesc : ⟪F, d⟫_ℝ < 0
          · simp only [hdesc, ↓reduceIte]
            cases hls : backtrackLineSearch (proximalMerit f xBar w cx) F z d
                p.c1 p.beta p.sMin p.jMax with
            | none => dsimp only; split_ifs <;> exact hnoop
            | some s =>
                dsimp only
                have hstep_lt : proximalMerit f xBar w cx (z + s • d) <
                    proximalMerit f xBar w cx z :=
                  backtrackLineSearch_lt hls hp.beta_pos hp.beta_lt_one.le hp.sMin_pos
                    hp.c1_pos hdesc
                let stagnNext := if ¬ isProductiveStep (innerResidual f xBar w cx (z + s • d))
                    F p.gamma ∧ scaledResidual J z F ≤ p.tauScaled then stagnCount + 1 else 0
                let smallNext := if isSmallStep z (s • d) p.tauSmall then smallCount + 1 else 0
                by_cases hstag : p.nStagnation ≤ stagnNext
                · dsimp only [stagnNext] at hstag; simp only [hstag, ↓reduceIte]
                  exact ⟨Nat.le_succ k, by omega, hstep_lt.le, fun _ ↦ hstep_lt⟩
                · dsimp only [stagnNext] at hstag; simp only [hstag, ↓reduceIte]
                  by_cases hsmall : p.nSmall ≤ smallNext
                  · dsimp only [smallNext] at hsmall; simp only [hsmall, ↓reduceIte]
                    exact ⟨Nat.le_succ k, by omega, hstep_lt.le, fun _ ↦ hstep_lt⟩
                  · dsimp only [smallNext] at hsmall; simp only [hsmall, ↓reduceIte]
                    have ih := innerSolveAux_spec f xBar w cx hp rem (z + s • d)
                      (k + 1) stagnNext smallNext
                    dsimp only [stagnNext, smallNext] at ih
                    refine ⟨(Nat.le_succ k).trans ih.1, by omega,
                      ih.2.2.1.trans hstep_lt.le, fun _ ↦ ih.2.2.1.trans_lt hstep_lt⟩
          · simp only [hdesc, ↓reduceIte]; exact hnoop

/-- `innerSolve` takes at most `p.nMax` accepted steps whenever `p.WellFormed`. -/
theorem innerSolve_acceptedSteps_le {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) (w : Fin n → ℝ) (cx : ℝ) {p : InnerParams}
    (hp : p.WellFormed) (z0 : EuclideanSpace ℝ (Fin n)) :
    (innerSolve f xBar w cx p z0).acceptedSteps ≤ p.nMax := by
  simpa [innerSolve_def] using (innerSolveAux_spec f xBar w cx hp p.nMax z0 0 0 0).2.1

/-- Nonincreasing merit guarantee for `innerSolve` whenever `p.WellFormed`. -/
theorem innerSolve_merit_le {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) (w : Fin n → ℝ) (cx : ℝ) {p : InnerParams}
    (hp : p.WellFormed) (z0 : EuclideanSpace ℝ (Fin n)) :
    proximalMerit f xBar w cx (innerSolve f xBar w cx p z0).iterate ≤
      proximalMerit f xBar w cx z0 := by
  simpa [innerSolve_def] using (innerSolveAux_spec f xBar w cx hp p.nMax z0 0 0 0).2.2.1

/-- Strict merit decrease guarantee for `innerSolve` whenever `p.WellFormed` and at least one
step was accepted. -/
theorem innerSolve_merit_lt {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) (w : Fin n → ℝ) (cx : ℝ) {p : InnerParams}
    (hp : p.WellFormed) (z0 : EuclideanSpace ℝ (Fin n))
    (hsteps : 0 < (innerSolve f xBar w cx p z0).acceptedSteps) :
    proximalMerit f xBar w cx (innerSolve f xBar w cx p z0).iterate <
      proximalMerit f xBar w cx z0 := by
  rw [innerSolve_def] at hsteps ⊢
  exact (innerSolveAux_spec f xBar w cx hp p.nMax z0 0 0 0).2.2.2 hsteps

/-- Forward progress for `innerSolve` when both convergence tests fail, `innerHessian ≠ 0`, and
an admissible Armijo step length exists within `p.jMax` trials. -/
theorem innerSolve_pos_acceptedSteps_of_exists {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) (w : Fin n → ℝ) (cx : ℝ) {p : InnerParams}
    (hp : p.WellFormed) (hn : 0 < n) (z0 : EuclideanSpace ℝ (Fin n))
    (hnot1 : ¬ innerUnscaledConverged (innerResidual f xBar w cx z0) p.tauInner)
    (hnot2 : ¬ innerScaledConverged (innerHessian f w cx z0) z0
      (innerResidual f xBar w cx z0) p.tauScaled)
    (hJ : innerHessian f w cx z0 ≠ 0)
    (hex : ∃ j : ℕ, j < p.jMax ∧ p.sMin ≤ p.beta ^ j ∧
      satisfiesArmijo (proximalMerit f xBar w cx) (innerResidual f xBar w cx z0) z0
        (selectSearchDirection p.epsGrad (innerHessian f w cx z0)
          (innerResidual f xBar w cx z0)) p.c1 (p.beta ^ j)) :
    0 < (innerSolve f xBar w cx p z0).acceptedSteps ∧
      proximalMerit f xBar w cx (innerSolve f xBar w cx p z0).iterate <
        proximalMerit f xBar w cx z0 := by
  classical
  have hF0 : innerResidual f xBar w cx z0 ≠ 0 :=
    ne_zero_of_not_innerUnscaledConverged hn hp.tauInner_pos hnot1
  have hdesc := inner_selectSearchDirection_neg hp.epsGrad_pos hJ hF0
  obtain ⟨s, hs⟩ := backtrackLineSearch_isSome_of_exists hp.beta_pos hp.beta_lt_one.le hex
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hp.nMax_pos.ne'
  have hpos : 0 < (innerSolve f xBar w cx p z0).acceptedSteps := by
    rw [innerSolve_def, hm, innerSolveAux_succ, innerSolveStep_def]; dsimp only
    simp only [hnot1, hnot2, hdesc, hs, ↓reduceIte]
    set F0 := innerResidual f xBar w cx z0
    set J0 := innerHessian f w cx z0
    set d0 := selectSearchDirection p.epsGrad J0 F0
    by_cases hstag : p.nStagnation ≤ if ¬ isProductiveStep (innerResidual f xBar w cx (z0 + s • d0))
        F0 p.gamma ∧ scaledResidual J0 z0 F0 ≤ p.tauScaled then 1 else 0
    · simp only [hstag, ↓reduceIte]; exact zero_lt_one
    · simp only [hstag, ↓reduceIte]
      by_cases hsmall : p.nSmall ≤ if isSmallStep z0 (s • d0) p.tauSmall then 1 else 0
      · simp only [hsmall, ↓reduceIte]; exact zero_lt_one
      · simp only [hsmall, ↓reduceIte]
        exact Nat.lt_of_lt_of_le zero_lt_one (innerSolveAux_spec f xBar w cx hp m _ 1 _ _).1
  exact ⟨hpos, innerSolve_merit_lt f xBar w cx hp z0 hpos⟩

end InnerSolverLoop

/-! ### 6. Concrete `Fin 2` witnesses -/

section Witnesses

/-- Concrete `Fin 2` counterexample on SPD `J = !![2, 0; 0, 3]` and `F = (2, 3)`: `newtonStep` is
strict descent (`⟪F, dz⟫_ℝ < 0`), yet `¬ alg2QuadCheck J dz` and `alg2FallbackTrigger F dz`. -/
theorem alg2_posDef_counterexample_witness :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 0], ![0, 3]]
    let F : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 3]
    let dz : EuclideanSpace ℝ (Fin 2) := newtonStep J F
    J.PosDef ∧ F ≠ 0 ∧ ⟪F, dz⟫_ℝ < 0 ∧ ¬ alg2QuadCheck J dz ∧ alg2FallbackTrigger F dz := by
  dsimp only
  set J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 0], ![0, 3]]
  set F : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 3]
  have hdiag : J = Matrix.diagonal ![2, 3] := by ext i j; fin_cases i <;> fin_cases j <;> simp [J]
  have hJ : J.PosDef := by
    rw [hdiag, Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hF : F ≠ 0 := fun h0 ↦ by
    have h0' := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0; simp [F] at h0'
  exact ⟨hJ, hF, inner_newtonStep_neg_of_posDef hJ hF,
    not_alg2QuadCheck_of_posDef hJ (newtonStep J F),
    alg2FallbackTrigger_of_newtonStep_posDef hJ hF⟩

/-- Concrete `Fin 2` counterexample on indefinite `J = !![-1, 0; 0, 2]` and `F = (1, 0)`:
`newtonStep` is strict ascent (`0 < ⟪F, dz⟫_ℝ`), satisfying `alg2QuadCheck` yet failing to trigger
`alg2FallbackTrigger`. -/
theorem alg2_indefinite_ascent_witness :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-1 : ℝ), 0], ![0, 2]]
    let F : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let dz : EuclideanSpace ℝ (Fin 2) := newtonStep J F
    IsUnit J ∧ 0 < ⟪F, dz⟫_ℝ ∧ alg2QuadCheck J dz ∧ ¬ alg2FallbackTrigger F dz := by
  dsimp only
  set J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-1 : ℝ), 0], ![0, 2]]
  set F : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hdiag : J = Matrix.diagonal ![-1, 2] := by ext i j; fin_cases i <;> fin_cases j <;> simp [J]
  have hJ : IsUnit J := by
    rw [hdiag, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
      Fin.prod_univ_two]; norm_num
  have hdz_eq : newtonStep J F = F :=
    newtonStep_eq_of_mulVec hJ
      (by ext i; fin_cases i <;> simp [J, F, Matrix.mulVec, dotProduct])
  have hasc : 0 < ⟪F, newtonStep J F⟫_ℝ := by
    rw [hdz_eq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
    simp [F]
  exact ⟨hJ, hasc, (alg2QuadCheck_newtonStep_iff F hJ).mpr hasc,
    not_alg2FallbackTrigger_of_ascent hasc⟩

end Witnesses

end Papers.arxiv_2608_03349
