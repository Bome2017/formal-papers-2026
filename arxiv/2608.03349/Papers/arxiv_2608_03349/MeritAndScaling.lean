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

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.LinearAlgebra.Matrix.GershgorinDisc
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Proximal Merit Function, Weighted Norm, and Adaptive Diagonal Scaling

This module formalizes the mathematical foundations of the dynamic proximal point method
from Section 2 (Problem Formulation and Adaptive Diagonal Scaling) and Section 3 (Inner Newton
System and Descent Property) of Enrico Bertolazzi, Alberto De Marchi, and Davide Stocco,
"Dynamic Proximal Point Method for Unconstrained Minimization" (`arXiv:2608.03349v1`), working
directly on `EuclideanSpace ℝ (Fin n)` and `Matrix (Fin n) (Fin n) ℝ`:

1. **Weighted Euclidean norm and diagonal scaling matrix**: `diagWeightMatrix` and
   `weightedNormSq`, algebraic identities (`weightedNormSq_eq_dotProduct_mulVec`,
   `weightedNormSq_zero`, `weightedNormSq_neg`, `weightedNormSq_smul`), positivity, and positive
   definiteness and invertibility characterizations (`diagWeightMatrix_posDef`,
   `diagWeightMatrix_isUnit`).
2. **Proximal merit function and exact calculus**: `proximalMerit`, anchor identity and lower
   bounds (`proximalMerit_anchor`, `le_proximalMerit`, `lt_proximalMerit_of_ne`), exact Fréchet
   derivative and gradient formulas (`hasFDerivAt_weightedNormSq`, `hasGradientAt_weightedNormSq`,
   `hasGradientAt_proximalMerit`, `gradient_proximalMerit`), $C^2$ regularity, and the exact
   regularized Hessian identity (`hessianMatrix_proximalMerit`).
3. **Adaptive diagonal scaling, Gershgorin localization, and SPD guarantee**: `diagEntry`,
   `rowAbsSum`, `adaptiveWeight`, `adaptiveDiagMatrix`, `regHessian`, and `StrictDiagDomCond`;
   Gershgorin eigenvalue localization (`regHessian_eigenvalue_mem_gershgorinDisc`,
   `re_pos_of_strictDiagDom`); strict row diagonal dominance and SPD guarantees
   (`regHessian_isStrictlyRowDiagDominant`, `regHessian_posDef`,
   `hessianMatrix_proximalMerit_posDef`); existence of a stabilizing parameter `cx > 0` for any
   uniformly positive weights (`exists_cx_strictDiagDom`); and unconditional strict diagonal
   dominance and SPD of the adaptively scaled regularized Hessian whenever `0 < epsMin` and
   `1 < cx` (`adaptive_strictDiagDom_of_one_lt`, `regHessian_adaptive_posDef`).

## Main declarations

- `Papers.arxiv_2608_03349.diagWeightMatrix`, `Papers.arxiv_2608_03349.weightedNormSq`,
  `Papers.arxiv_2608_03349.diagWeightMatrix_posDef`.
- `Papers.arxiv_2608_03349.proximalMerit`,
  `Papers.arxiv_2608_03349.hasGradientAt_proximalMerit`,
  `Papers.arxiv_2608_03349.gradient_proximalMerit`,
  `Papers.arxiv_2608_03349.hessianMatrix_proximalMerit`.
- `Papers.arxiv_2608_03349.adaptiveWeight`, `Papers.arxiv_2608_03349.adaptiveDiagMatrix`,
  `Papers.arxiv_2608_03349.regHessian`, `Papers.arxiv_2608_03349.StrictDiagDomCond`,
  `Papers.arxiv_2608_03349.regHessian_eigenvalue_mem_gershgorinDisc`,
  `Papers.arxiv_2608_03349.re_pos_of_strictDiagDom`,
  `Papers.arxiv_2608_03349.regHessian_posDef`,
  `Papers.arxiv_2608_03349.exists_cx_strictDiagDom`,
  `Papers.arxiv_2608_03349.adaptive_strictDiagDom_of_one_lt`,
  `Papers.arxiv_2608_03349.regHessian_adaptive_posDef`.

## Source correspondence

- `arxiv_v1.tex`, Section 2 (`Problem Formulation`, `Adaptive
  Diagonal Scaling and Convergence Properties`) and Section 3 (`Inner Newton Iteration`):
  - Weighted norm and diagonal scaling (`eq:weighted-norm`): `diagWeightMatrix`, `weightedNormSq`,
    `weightedNormSq_eq_dotProduct_mulVec`, `diagWeightMatrix_posDef`, `diagWeightMatrix_isUnit`.
  - Proximal merit function and optimality derivatives (`eq:original-problem`, `eq:proximal-merit`,
    `eq:inner-residual`, `eq:inner-newton-system`, `eq:descent-property`): `proximalMerit`,
    `proximalMerit_anchor`, `le_proximalMerit`, `lt_proximalMerit_of_ne`,
    `hasGradientAt_proximalMerit`, `gradient_proximalMerit`, `hessianMatrix_proximalMerit`,
    `inner_gradient_newton_neg_of_posDef`.
  - Adaptive diagonal scaling, Gershgorin localization, and SPD regularized Hessian (`sec:Dx`,
    `eq:adaptive-diagonal-scaling`, `eq:row-sum-scaling`, `eq:strict-diagonal-dominance`):
    `diagEntry`, `rowAbsSum`, `adaptiveWeight`, `adaptiveDiagMatrix`, `regHessian`,
    `StrictDiagDomCond`, `regHessian_eigenvalue_mem_gershgorinDisc`, `re_pos_of_strictDiagDom`,
    `regHessian_isStrictlyRowDiagDominant`, `regHessian_posDef`,
    `hessianMatrix_proximalMerit_posDef`, `exists_cx_strictDiagDom`,
    `adaptive_strictDiagDom_of_one_lt`, `regHessian_adaptive_posDef`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix
open scoped BigOperators ContDiff Gradient InnerProductSpace Topology

namespace Papers.arxiv_2608_03349

/-! ### 1. Weighted norm and diagonal scaling -/

section WeightedNorm

/-- The diagonal scaling matrix `Matrix.diagonal w` determined by weight vector `w : Fin n → ℝ`. -/
def diagWeightMatrix {n : ℕ} (w : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal w

/-- Definitional unfolding of `diagWeightMatrix`. -/
theorem diagWeightMatrix_def {n : ℕ} (w : Fin n → ℝ) :
    diagWeightMatrix w = Matrix.diagonal w := rfl

/-- Entrywise formula for `diagWeightMatrix`. -/
theorem diagWeightMatrix_apply {n : ℕ} (w : Fin n → ℝ) (i j : Fin n) :
    diagWeightMatrix w i j = if i = j then w i else 0 := rfl

/-- Diagonal entries of `diagWeightMatrix`. -/
@[simp, grind =] theorem diagWeightMatrix_apply_eq {n : ℕ} (w : Fin n → ℝ) (i : Fin n) :
    diagWeightMatrix w i i = w i := by
  simp [diagWeightMatrix_def]

/-- Off-diagonal entries of `diagWeightMatrix` vanish. -/
@[simp, grind =] theorem diagWeightMatrix_apply_ne {n : ℕ} (w : Fin n → ℝ) {i j : Fin n}
    (h : i ≠ j) : diagWeightMatrix w i j = 0 := by
  simp [diagWeightMatrix_def, h]

/-- Squared weighted Euclidean norm `∑ i, w i * (x.ofLp i) ^ 2` on `EuclideanSpace ℝ (Fin n)`. -/
def weightedNormSq {n : ℕ} (w : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, w i * (x.ofLp i) ^ 2

/-- Definitional unfolding of `weightedNormSq` as a function on `EuclideanSpace ℝ (Fin n)`. -/
theorem weightedNormSq_def {n : ℕ} (w : Fin n → ℝ) :
    weightedNormSq w = fun x ↦ ∑ i : Fin n, w i * (x.ofLp i) ^ 2 := rfl

/-- Coordinate expansion of `weightedNormSq w x`. -/
theorem weightedNormSq_apply {n : ℕ} (w : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    weightedNormSq w x = ∑ i : Fin n, w i * (x.ofLp i) ^ 2 := rfl

/-- Quadratic-form identity `weightedNormSq w x = xᵀ (diagWeightMatrix w) x`. -/
theorem weightedNormSq_eq_dotProduct_mulVec {n : ℕ} (w : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    weightedNormSq w x = x.ofLp ⬝ᵥ (diagWeightMatrix w *ᵥ x.ofLp) := by
  rw [weightedNormSq_apply, diagWeightMatrix_def, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec_diagonal]
  ring

/-- The squared weighted norm of `0` is `0`. -/
@[simp, grind =] theorem weightedNormSq_zero {n : ℕ} (w : Fin n → ℝ) :
    weightedNormSq w (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [weightedNormSq_apply]

/-- Negation invariance of `weightedNormSq`. -/
@[simp, grind =] theorem weightedNormSq_neg {n : ℕ} (w : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    weightedNormSq w (-x) = weightedNormSq w x := by
  simp [weightedNormSq_apply]

/-- Quadratic homogeneity of `weightedNormSq` under scalar multiplication. -/
@[simp, grind =] theorem weightedNormSq_smul {n : ℕ} (w : Fin n → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    weightedNormSq w (c • x) = c ^ 2 * weightedNormSq w x := by
  simp only [weightedNormSq_apply, PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Value of `weightedNormSq` on a coordinate basis multiple `EuclideanSpace.single i c`. -/
@[simp, grind =] theorem weightedNormSq_single {n : ℕ} (w : Fin n → ℝ) (i : Fin n) (c : ℝ) :
    weightedNormSq w (EuclideanSpace.single i c) = w i * c ^ 2 := by
  rw [weightedNormSq_apply]
  refine (Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans
    ?_
  · simp [hji]
  · simp

/-- Nonnegativity of `weightedNormSq` when all weights are nonnegative. -/
theorem weightedNormSq_nonneg {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ weightedNormSq w x :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)

/-- Strict positivity of `weightedNormSq w x` for `x ≠ 0` when all weights are positive. -/
theorem weightedNormSq_pos_of_ne_zero {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) : 0 < weightedNormSq w x := by
  have hx_coord : ∃ i : Fin n, x.ofLp i ≠ 0 := by
    by_contra! h0
    exact hx (PiLp.ext h0)
  obtain ⟨i₀, hi₀⟩ := hx_coord
  rw [weightedNormSq_apply]
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hw i).le (sq_nonneg _))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (hw i₀) (sq_pos_of_ne_zero hi₀)⟩

/-- Under strictly positive weights, `weightedNormSq w x = 0` holds if and only if `x = 0`. -/
theorem weightedNormSq_eq_zero_iff {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    {x : EuclideanSpace ℝ (Fin n)} : weightedNormSq w x = 0 ↔ x = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0]⟩
  by_contra hx
  exact (weightedNormSq_pos_of_ne_zero hw hx).ne' h0

/-- The diagonal scaling matrix `diagWeightMatrix w` is symmetric. -/
theorem diagWeightMatrix_isSymm {n : ℕ} (w : Fin n → ℝ) :
    (diagWeightMatrix w).IsSymm :=
  diagWeightMatrix_def w ▸ Matrix.diagonal_transpose w

/-- `diagWeightMatrix w` is positive definite if and only if every weight `w i` is positive. -/
theorem diagWeightMatrix_posDef {n : ℕ} (w : Fin n → ℝ) :
    (diagWeightMatrix w).PosDef ↔ ∀ i, 0 < w i := by
  rw [diagWeightMatrix_def, Matrix.posDef_diagonal_iff]

/-- Invertibility characterization of `diagWeightMatrix w`: unit iff all weights are nonzero. -/
theorem diagWeightMatrix_isUnit_iff {n : ℕ} (w : Fin n → ℝ) :
    IsUnit (diagWeightMatrix w) ↔ ∀ i, w i ≠ 0 := by
  rw [diagWeightMatrix_def, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal,
    isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  simp

/-- When all weights are positive, `diagWeightMatrix w` is invertible (`IsUnit`). -/
theorem diagWeightMatrix_isUnit {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) :
    IsUnit (diagWeightMatrix w) :=
  ((diagWeightMatrix_posDef w).mpr hw).isUnit

end WeightedNorm

/-! ### 2. Proximal merit function and its calculus -/

section ProximalMerit

/-- The proximal merit function `M(x) = f x + (cx / 2) * weightedNormSq w (x - xBar)` around
anchor `xBar` with diagonal weight vector `w` and scalar regularization parameter `cx`. -/
noncomputable def proximalMerit {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) (w : Fin n → ℝ) (cx : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f x + (cx / 2) * weightedNormSq w (x - xBar)

/-- Definitional unfolding of `proximalMerit` as a function of `x`. -/
theorem proximalMerit_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) (w : Fin n → ℝ) (cx : ℝ) :
    proximalMerit f xBar w cx = fun x ↦ f x + (cx / 2) * weightedNormSq w (x - xBar) := rfl

/-- Pointwise evaluation formula for `proximalMerit`. -/
@[simp, grind =] theorem proximalMerit_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) (w : Fin n → ℝ) (cx : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    proximalMerit f xBar w cx x = f x + (cx / 2) * weightedNormSq w (x - xBar) := rfl

/-- At the anchor point `xBar`, the proximal penalty vanishes and `proximalMerit` equals
`f xBar`. -/
theorem proximalMerit_anchor {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) (w : Fin n → ℝ) (cx : ℝ) :
    proximalMerit f xBar w cx xBar = f xBar := by
  simp

/-- Nonnegativity of `cx` and `w` ensures `f x ≤ proximalMerit f xBar w cx x` everywhere. -/
theorem le_proximalMerit {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) {w : Fin n → ℝ} {cx : ℝ}
    (hcx : 0 ≤ cx) (hw : ∀ i, 0 ≤ w i) (x : EuclideanSpace ℝ (Fin n)) :
    f x ≤ proximalMerit f xBar w cx x := by
  rw [proximalMerit_apply]
  have hpen : 0 ≤ (cx / 2) * weightedNormSq w (x - xBar) :=
    mul_nonneg (div_nonneg hcx (by norm_num)) (weightedNormSq_nonneg hw _)
  linarith

/-- Positivity of `cx` and `w` gives strict dominance `f x < proximalMerit f xBar w cx x` away
from the anchor `xBar`. -/
theorem lt_proximalMerit_of_ne {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) {w : Fin n → ℝ} {cx : ℝ}
    (hcx : 0 < cx) (hw : ∀ i, 0 < w i) {x : EuclideanSpace ℝ (Fin n)} (hne : x ≠ xBar) :
    f x < proximalMerit f xBar w cx x := by
  rw [proximalMerit_apply]
  have hpen : 0 < (cx / 2) * weightedNormSq w (x - xBar) :=
    mul_pos (half_pos hcx) (weightedNormSq_pos_of_ne_zero hw (sub_ne_zero.mpr hne))
  linarith

private lemma toDual_toLp_diagWeightMatrix_mulVec {n : ℕ} (w : Fin n → ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (WithLp.toLp 2 (diagWeightMatrix w *ᵥ u.ofLp)) v =
      ∑ i : Fin n, w i * u.ofLp i * v.ofLp i := by
  rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, diagWeightMatrix_def, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Exact Fréchet derivative of the quadratic form `weightedNormSq w` at `x`. -/
theorem hasFDerivAt_weightedNormSq {n : ℕ} (w : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (weightedNormSq w)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        ((2 : ℝ) • WithLp.toLp 2 (diagWeightMatrix w *ᵥ x.ofLp))) x := by
  have hcoord : ∀ i : Fin n,
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ w i * (y.ofLp i) ^ 2)
        ((2 * w i * x.ofLp i) • EuclideanSpace.proj i) x := fun i ↦ by
    let pi : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := EuclideanSpace.proj i
    have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (pi y) ^ 2)
        (((2 : ℕ) • (pi x) ^ (2 - 1)) • pi) x :=
      pi.hasFDerivAt.pow 2
    refine (hp.const_mul (w i)).congr_fderiv ?_
    rw [smul_smul]
    congr 1
    simp only [pi, EuclideanSpace.coe_proj, nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one,
      pow_one]
    ring
  have hsum : HasFDerivAt (weightedNormSq w)
      (∑ i : Fin n, (2 * w i * x.ofLp i) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
    simpa [weightedNormSq_def] using HasFDerivAt.fun_sum fun i _ ↦ hcoord i
  refine hsum.congr_fderiv ?_
  ext v
  rw [map_smul, smul_apply, toDual_toLp_diagWeightMatrix_mulVec]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, EuclideanSpace.coe_proj,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Exact gradient of the half-weighted squared distance
`(1 / 2) * weightedNormSq w (· - xBar)`. -/
theorem hasGradientAt_weightedNormSq {n : ℕ} (w : Fin n → ℝ)
    (xBar x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y ↦ (1 / 2 : ℝ) * weightedNormSq w (y - xBar))
      (WithLp.toLp 2 (diagWeightMatrix w *ᵥ (x - xBar).ofLp)) x := by
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y - xBar)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
    (hasFDerivAt_id x).sub_const xBar
  have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ weightedNormSq w (y - xBar))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          ((2 : ℝ) • WithLp.toLp 2 (diagWeightMatrix w *ᵥ (x - xBar).ofLp))).comp
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) x := by
    simpa only [Function.comp_def] using (hasFDerivAt_weightedNormSq w (x - xBar)).comp x hsub
  have hscaled := hcomp.const_mul (1 / 2 : ℝ)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hscaled.congr_fderiv ?_
  ext v
  simp [map_smul]

/-- Exact gradient of the scaled proximal penalty `(cx / 2) * weightedNormSq w (· - xBar)`. -/
theorem hasGradientAt_scaled_weightedNormSq {n : ℕ} (w : Fin n → ℝ) (cx : ℝ)
    (xBar x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y ↦ (cx / 2) * weightedNormSq w (y - xBar))
      (cx • WithLp.toLp 2 (diagWeightMatrix w *ᵥ (x - xBar).ofLp)) x := by
  have h1 := (hasGradientAt_weightedNormSq w xBar x).hasFDerivAt.const_mul cx
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (h1.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by dsimp; ring)).congr_fderiv ?_
  ext v
  simp [map_smul]

/-- Exact gradient relation for `proximalMerit` at a differentiable point of `f`. -/
theorem hasGradientAt_proximalMerit {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar x : EuclideanSpace ℝ (Fin n)} (w : Fin n → ℝ) (cx : ℝ)
    (hf : DifferentiableAt ℝ f x) :
    HasGradientAt (proximalMerit f xBar w cx)
      (gradient f x + cx • WithLp.toLp 2 (diagWeightMatrix w *ᵥ (x - xBar).ofLp)) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  simpa only [proximalMerit_def] using
    hf.hasGradientAt.hasFDerivAt.fun_add
      (hasGradientAt_scaled_weightedNormSq w cx xBar x).hasFDerivAt

/-- Gradient formula `∇ M(x) = ∇ f(x) + cx • Dx (x - xBar)` for `proximalMerit`. -/
theorem gradient_proximalMerit {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar x : EuclideanSpace ℝ (Fin n)} (w : Fin n → ℝ) (cx : ℝ)
    (hf : DifferentiableAt ℝ f x) :
    gradient (proximalMerit f xBar w cx) x =
      gradient f x + cx • WithLp.toLp 2 (diagWeightMatrix w *ᵥ (x - xBar).ofLp) :=
  (hasGradientAt_proximalMerit w cx hf).gradient

/-- Global smoothness (`ContDiff ℝ ⊤`) of the quadratic form `weightedNormSq w`. -/
theorem contDiff_weightedNormSq {n : ℕ} (w : Fin n → ℝ) :
    ContDiff ℝ ⊤ (weightedNormSq w) := by
  rw [weightedNormSq_def]
  refine ContDiff.sum fun i _ ↦ ?_
  let pi : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := EuclideanSpace.proj i
  exact contDiff_const.mul ((pi.contDiff (n := (⊤ : WithTop ℕ∞))).pow 2)

/-- $C^2$ regularity of `weightedNormSq w` at every point `x`. -/
theorem contDiffAt_weightedNormSq {n : ℕ} (w : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ContDiffAt ℝ 2 (weightedNormSq w) x :=
  ((contDiff_weightedNormSq w).of_le le_top).contDiffAt

/-- $C^2$ regularity of `proximalMerit f xBar w cx` at `x` whenever `f` is $C^2$ at `x`. -/
theorem contDiffAt_proximalMerit {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar x : EuclideanSpace ℝ (Fin n)} (w : Fin n → ℝ) (cx : ℝ)
    (hf : ContDiffAt ℝ 2 f x) :
    ContDiffAt ℝ 2 (proximalMerit f xBar w cx) x := by
  rw [proximalMerit_def]
  have hsub : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ y - xBar) x :=
    contDiffAt_id.sub contDiffAt_const
  have hcomp :
      ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ weightedNormSq w (y - xBar)) x := by
    simpa only [Function.comp_def] using (contDiffAt_weightedNormSq w (x - xBar)).comp x hsub
  exact hf.add (contDiffAt_const.mul hcomp)

/-- Exact regularized Hessian formula `∇² M(x) = ∇² f(x) + cx • diagWeightMatrix w`. -/
theorem hessianMatrix_proximalMerit {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar x : EuclideanSpace ℝ (Fin n)} (w : Fin n → ℝ) (cx : ℝ)
    (hf : ContDiffAt ℝ 2 f x) :
    Optimization.hessianMatrix (proximalMerit f xBar w cx) x =
      Optimization.hessianMatrix f x + cx • diagWeightMatrix w := by
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (cx / 2) * weightedNormSq w (y - xBar)
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
    ∑ i : Fin n, (cx * w i) •
      (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.proj (𝕜 := ℝ) i)
  have hL_apply : ∀ p : EuclideanSpace ℝ (Fin n),
      L p = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (cx • WithLp.toLp 2 (diagWeightMatrix w *ᵥ p.ofLp)) := fun p ↦ by
    ext v
    rw [map_smul, smul_apply, toDual_toLp_diagWeightMatrix_mulVec]
    simp only [L, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hq_fderiv : ∀ y : EuclideanSpace ℝ (Fin n), fderiv ℝ q y = L y - L xBar := fun y ↦ by
    have hg := (hasGradientAt_scaled_weightedNormSq w cx xBar y).hasFDerivAt.fderiv
    rw [hg, hL_apply y, hL_apply xBar, ← map_sub, ← smul_sub]
    congr 2
    ext i
    simp [Matrix.mulVec_sub]
  have hq_snd : HasFDerivAt (fderiv ℝ q) L x := by
    have hfun : fderiv ℝ q = fun y ↦ L y - L xBar := funext hq_fderiv
    rw [hfun]
    simpa using L.hasFDerivAt.sub_const (L xBar)
  have hf_diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  have hq_diff : ∀ y, DifferentiableAt ℝ q y :=
    fun y ↦ (hasGradientAt_scaled_weightedNormSq w cx xBar y).differentiableAt
  have hev_fderiv : fderiv ℝ (proximalMerit f xBar w cx) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ f y + fderiv ℝ q y := by
    filter_upwards [hf_diff] with y hyf
    change fderiv ℝ (fun z ↦ f z + q z) y = fderiv ℝ f y + fderiv ℝ q y
    exact fderiv_add hyf (hq_diff y)
  have hf_snd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hm_snd : fderiv ℝ (fderiv ℝ (proximalMerit f xBar w cx)) x =
      fderiv ℝ (fderiv ℝ f) x + L := by
    rw [hev_fderiv.fderiv_eq]
    exact (hf_snd.hasFDerivAt.fun_add hq_snd).fderiv
  ext j k
  rw [Optimization.hessianMatrix_apply, hm_snd, add_apply, add_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Optimization.hessianMatrix_apply, hL_apply, map_smul,
    smul_apply, smul_eq_mul, toDual_toLp_diagWeightMatrix_mulVec]
  congr 1
  by_cases hjk : j = k
  · subst hjk
    simp [PiLp.single_apply, Finset.sum_ite_eq']
  · simp [PiLp.single_apply, hjk, Ne.symm hjk]

/-- Newton descent property: if `J = ∇² M(x)` is positive definite and `J *ᵥ dx = -∇ M(x)` with
`dx ≠ 0`, then `⟪∇ M(x), dx⟫_ℝ < 0`. -/
theorem inner_gradient_newton_neg_of_posDef {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar x dx : EuclideanSpace ℝ (Fin n)} {w : Fin n → ℝ} {cx : ℝ}
    (hJ_pd : (Optimization.hessianMatrix (proximalMerit f xBar w cx) x).PosDef)
    (hnewton : Optimization.hessianMatrix (proximalMerit f xBar w cx) x *ᵥ dx.ofLp =
      -(gradient (proximalMerit f xBar w cx) x).ofLp)
    (hdx : dx ≠ 0) :
    ⟪gradient (proximalMerit f xBar w cx) x, dx⟫_ℝ < 0 := by
  have hdx_lp : dx.ofLp ≠ 0 := fun h0 ↦ hdx (PiLp.ext fun i ↦ congr_fun h0 i)
  have hpos := hJ_pd.dotProduct_mulVec_pos hdx_lp
  rw [star_trivial, hnewton, dotProduct_neg, neg_pos, dotProduct_comm] at hpos
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  exact hpos

end ProximalMerit

/-! ### 3. Adaptive diagonal scaling, Gershgorin discs, and SPD regularized Hessian -/

section AdaptiveScaling

/-- The `i`-th diagonal entry `H i i` of a real square matrix `H`. -/
def diagEntry {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ := H i i

/-- Definitional unfolding of `diagEntry` as a function of the row index. -/
theorem diagEntry_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) :
    diagEntry H = fun i ↦ H i i := rfl

/-- Evaluation formula `diagEntry H i = H i i`. -/
@[simp, grind =] theorem diagEntry_apply {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    diagEntry H i = H i i := rfl

/-- The `i`-th full row `ℓ₁` sum `∑ j, |H i j|` of a real square matrix `H`. -/
def rowAbsSum {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, |H i j|

/-- Definitional unfolding of `rowAbsSum` as a function of the row index. -/
theorem rowAbsSum_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) :
    rowAbsSum H = fun i ↦ ∑ j : Fin n, |H i j| := rfl

/-- Evaluation formula `rowAbsSum H i = ∑ j, |H i j|`. -/
@[simp, grind =] theorem rowAbsSum_apply {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    rowAbsSum H i = ∑ j : Fin n, |H i j| := rfl

/-- Adaptive diagonal scaling weight `max (rowAbsSum H i - diagEntry H i) epsMin`. -/
def adaptiveWeight {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (epsMin : ℝ) (i : Fin n) : ℝ :=
  max (rowAbsSum H i - diagEntry H i) epsMin

/-- Definitional unfolding of `adaptiveWeight` as a weight function on `Fin n`. -/
theorem adaptiveWeight_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (epsMin : ℝ) :
    adaptiveWeight H epsMin = fun i ↦ max (rowAbsSum H i - diagEntry H i) epsMin := rfl

/-- Evaluation formula `adaptiveWeight H epsMin i = max (rowAbsSum H i - diagEntry H i) epsMin`. -/
@[simp, grind =] theorem adaptiveWeight_apply {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (epsMin : ℝ) (i : Fin n) :
    adaptiveWeight H epsMin i = max (rowAbsSum H i - diagEntry H i) epsMin := rfl

/-- Adaptive diagonal scaling matrix `diagWeightMatrix (adaptiveWeight H epsMin)`. -/
def adaptiveDiagMatrix {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (epsMin : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  diagWeightMatrix (adaptiveWeight H epsMin)

/-- Definitional unfolding of `adaptiveDiagMatrix`. -/
theorem adaptiveDiagMatrix_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (epsMin : ℝ) :
    adaptiveDiagMatrix H epsMin = diagWeightMatrix (adaptiveWeight H epsMin) := rfl

/-- Entrywise formula for `adaptiveDiagMatrix`. -/
theorem adaptiveDiagMatrix_apply {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (epsMin : ℝ)
    (i j : Fin n) :
    adaptiveDiagMatrix H epsMin i j = if i = j then adaptiveWeight H epsMin i else 0 := rfl

/-- Diagonal entries of `adaptiveDiagMatrix`. -/
@[simp, grind =] theorem adaptiveDiagMatrix_apply_eq {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (epsMin : ℝ) (i : Fin n) :
    adaptiveDiagMatrix H epsMin i i = adaptiveWeight H epsMin i := by
  simp [adaptiveDiagMatrix_def]

/-- Off-diagonal entries of `adaptiveDiagMatrix` vanish. -/
@[simp, grind =] theorem adaptiveDiagMatrix_apply_ne {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (epsMin : ℝ) {i j : Fin n} (h : i ≠ j) :
    adaptiveDiagMatrix H epsMin i j = 0 := by
  simp [adaptiveDiagMatrix_def, h]

/-- Decomposition `rowAbsSum H i - diagEntry H i = (|H i i| - H i i) + H.offDiagRowSum i`. -/
theorem rowAbsSum_sub_diagEntry_eq {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    rowAbsSum H i - diagEntry H i = (|H i i| - H i i) + H.offDiagRowSum i := by
  rw [rowAbsSum_apply, diagEntry_apply, Matrix.offDiagRowSum_def]
  have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin n ↦ |H i j|) (Finset.mem_univ i)
  have hoff : (∑ j ∈ Finset.univ.erase i, ‖H i j‖) = ∑ j ∈ Finset.univ.erase i, |H i j| :=
    Finset.sum_congr rfl fun j _ ↦ Real.norm_eq_abs _
  linarith

/-- Lower bound `epsMin ≤ adaptiveWeight H epsMin i`. -/
theorem le_adaptiveWeight_epsMin {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (epsMin : ℝ)
    (i : Fin n) : epsMin ≤ adaptiveWeight H epsMin i :=
  le_max_right _ _

/-- Strict positivity of every adaptive weight whenever `0 < epsMin`. -/
theorem adaptiveWeight_pos {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) {epsMin : ℝ}
    (hEps : 0 < epsMin) (i : Fin n) : 0 < adaptiveWeight H epsMin i :=
  hEps.trans_le (le_adaptiveWeight_epsMin H epsMin i)

/-- Positive definiteness of `adaptiveDiagMatrix H epsMin` whenever `0 < epsMin`. -/
theorem adaptiveDiagMatrix_posDef {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) {epsMin : ℝ}
    (hEps : 0 < epsMin) : (adaptiveDiagMatrix H epsMin).PosDef :=
  (diagWeightMatrix_posDef _).mpr (fun i ↦ adaptiveWeight_pos H hEps i)

/-- The regularized Hessian matrix `J = H + cx • diagWeightMatrix w`. -/
def regHessian {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) (cx : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  H + cx • diagWeightMatrix w

/-- Definitional unfolding of `regHessian`. -/
theorem regHessian_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) (cx : ℝ) :
    regHessian H w cx = H + cx • diagWeightMatrix w := rfl

/-- Entrywise formula for `regHessian`. -/
theorem regHessian_apply {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) (cx : ℝ)
    (i j : Fin n) :
    regHessian H w cx i j = H i j + if i = j then cx * w i else 0 := by
  by_cases h : i = j
  · subst h
    simp [regHessian_def]
  · simp [regHessian_def, h]

/-- Diagonal entries of `regHessian` are shifted by `cx * w i`. -/
@[simp, grind =] theorem regHessian_apply_eq {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n → ℝ) (cx : ℝ) (i : Fin n) :
    regHessian H w cx i i = H i i + cx * w i := by
  simp [regHessian_def]

/-- Off-diagonal entries of `regHessian` coincide with those of `H`. -/
@[simp, grind =] theorem regHessian_apply_ne {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n → ℝ) (cx : ℝ) {i j : Fin n} (h : i ≠ j) :
    regHessian H w cx i j = H i j := by
  simp [regHessian_def, h]

/-- Off-diagonal row sums are unchanged under diagonal regularization. -/
theorem regHessian_offDiagRowSum {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ)
    (cx : ℝ) (i : Fin n) :
    (regHessian H w cx).offDiagRowSum i = H.offDiagRowSum i := by
  rw [Matrix.offDiagRowSum_def, Matrix.offDiagRowSum_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [regHessian_apply_ne H w cx (Finset.mem_erase.mp hj).1.symm]

/-- Symmetry is preserved by `regHessian`. -/
theorem regHessian_isSymm {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (w : Fin n → ℝ) (cx : ℝ)
    (hH : H.IsSymm) : (regHessian H w cx).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, regHessian_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, add_zero]
    exact hH.apply i j

/-- Identification of `Optimization.hessianMatrix (proximalMerit f xBar w cx) x` with
`regHessian (Optimization.hessianMatrix f x) w cx` for $C^2$ objectives. -/
theorem hessianMatrix_proximalMerit_eq_regHessian {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar x : EuclideanSpace ℝ (Fin n)} (w : Fin n → ℝ) (cx : ℝ)
    (hf : ContDiffAt ℝ 2 f x) :
    Optimization.hessianMatrix (proximalMerit f xBar w cx) x =
      regHessian (Optimization.hessianMatrix f x) w cx :=
  hessianMatrix_proximalMerit w cx hf

/-- Strict positive diagonal dominance condition `H.offDiagRowSum i < H i i + cx * w i` for all
rows `i`. -/
def StrictDiagDomCond {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) (cx : ℝ) : Prop :=
  ∀ i : Fin n, H.offDiagRowSum i < H i i + cx * w i

/-- Definitional unfolding of `StrictDiagDomCond`. -/
theorem strictDiagDomCond_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) (cx : ℝ) :
    StrictDiagDomCond H w cx = (∀ i : Fin n, H.offDiagRowSum i < H i i + cx * w i) := rfl

/-- Logical equivalence characterization of `StrictDiagDomCond`. -/
@[grind =] theorem strictDiagDomCond_iff {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} {w : Fin n → ℝ}
    {cx : ℝ} :
    StrictDiagDomCond H w cx ↔ ∀ i : Fin n, H.offDiagRowSum i < H i i + cx * w i :=
  Iff.rfl

private lemma offDiagRowSum_map_ofReal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (A.map Complex.ofReal).offDiagRowSum i = A.offDiagRowSum i := by
  simp [Matrix.offDiagRowSum_def, Complex.norm_real]

/-- **Gershgorin localization for `regHessian`**: every complex eigenvalue of the regularized
Hessian lies in at least one row Gershgorin disc centered at `H i i + cx * w i` of radius
`H.offDiagRowSum i`. -/
theorem regHessian_eigenvalue_mem_gershgorinDisc {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n → ℝ) (cx : ℝ) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' ((regHessian H w cx).map Complex.ofReal)) μ) :
    ∃ i : Fin n, μ ∈ Metric.closedBall ((H i i + cx * w i : ℝ) : ℂ) (H.offDiagRowSum i) := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (Matrix.eigenvalue_mem_iUnion_gershgorinDisc hμ)
  refine ⟨i, ?_⟩
  rw [Matrix.gershgorinDisc_def, offDiagRowSum_map_ofReal, regHessian_offDiagRowSum] at hi
  simpa [Matrix.map_apply, regHessian_apply_eq] using hi

/-- Under `StrictDiagDomCond H w cx`, every complex eigenvalue of `regHessian H w cx` has
strictly positive real part. -/
theorem re_pos_of_strictDiagDom {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} {w : Fin n → ℝ}
    {cx : ℝ} (hdom : StrictDiagDomCond H w cx) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' ((regHessian H w cx).map Complex.ofReal)) μ) :
    0 < μ.re := by
  obtain ⟨i, hi⟩ := regHessian_eigenvalue_mem_gershgorinDisc H w cx hμ
  rw [Metric.mem_closedBall, dist_eq_norm] at hi
  have hre : (H i i + cx * w i) - μ.re ≤ ‖μ - ((H i i + cx * w i : ℝ) : ℂ)‖ := by
    have hneg : -((μ - ((H i i + cx * w i : ℝ) : ℂ)).re) ≤
        |(μ - ((H i i + cx * w i : ℝ) : ℂ)).re| := neg_le_abs _
    have habs : |(μ - ((H i i + cx * w i : ℝ) : ℂ)).re| ≤
        ‖μ - ((H i i + cx * w i : ℝ) : ℂ)‖ := Complex.abs_re_le_norm _
    simpa [Complex.sub_re, Complex.ofReal_re] using hneg.trans habs
  linarith [hdom i]

/-- Under `StrictDiagDomCond H w cx`, every real eigenvalue of `regHessian H w cx` is strictly
positive. -/
theorem eigenvalue_pos_of_strictDiagDom {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} {w : Fin n → ℝ}
    {cx : ℝ} (hdom : StrictDiagDomCond H w cx) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (regHessian H w cx)) μ) :
    0 < μ := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (Matrix.eigenvalue_mem_iUnion_gershgorinDisc hμ)
  rw [Matrix.gershgorinDisc_def, regHessian_offDiagRowSum, regHessian_apply_eq,
    Metric.mem_closedBall, Real.dist_eq] at hi
  have hle : H i i + cx * w i - μ ≤ |μ - (H i i + cx * w i)| := by
    rw [← neg_sub μ]; exact neg_le_abs _
  linarith [hdom i]

/-- Every diagonal entry of `regHessian H w cx` is strictly positive under `StrictDiagDomCond`. -/
theorem regHessian_diag_pos {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} {w : Fin n → ℝ} {cx : ℝ}
    (hdom : StrictDiagDomCond H w cx) (i : Fin n) :
    0 < regHessian H w cx i i := by
  rw [regHessian_apply_eq]
  exact (H.offDiagRowSum_nonneg i).trans_lt (hdom i)

/-- `StrictDiagDomCond H w cx` implies strict row diagonal dominance of `regHessian H w cx`. -/
theorem regHessian_isStrictlyRowDiagDominant {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    {w : Fin n → ℝ} {cx : ℝ} (hdom : StrictDiagDomCond H w cx) :
    (regHessian H w cx).IsStrictlyRowDiagDominant := by
  intro i
  rw [regHessian_offDiagRowSum, Real.norm_of_nonneg (regHessian_diag_pos hdom i).le,
    regHessian_apply_eq]
  exact hdom i

/-- **SPD regularized Hessian theorem**: if `H` is symmetric and `StrictDiagDomCond H w cx` holds,
then `regHessian H w cx` is symmetric positive definite. -/
theorem regHessian_posDef {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} {w : Fin n → ℝ} {cx : ℝ}
    (hH : H.IsSymm) (hdom : StrictDiagDomCond H w cx) :
    (regHessian H w cx).PosDef := by
  have hHerm : (regHessian H w cx).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (regHessian_isSymm w cx hH)
  have hdiag : ∀ i : Fin n, 0 ≤ RCLike.re (regHessian H w cx i i) := fun i ↦
    (regHessian_diag_pos hdom i).le
  exact hHerm.posDef_of_isStrictlyRowDiagDominant hdiag
    (regHessian_isStrictlyRowDiagDominant hdom)

/-- Invertibility of `regHessian H w cx` under `StrictDiagDomCond H w cx`. -/
theorem regHessian_isUnit {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} {w : Fin n → ℝ} {cx : ℝ}
    (hdom : StrictDiagDomCond H w cx) :
    IsUnit (regHessian H w cx) :=
  (regHessian_isStrictlyRowDiagDominant hdom).isUnit

/-- For any $C^2$ objective `f` at `x`, `StrictDiagDomCond (hessianMatrix f x) w cx` guarantees
that `hessianMatrix (proximalMerit f xBar w cx) x` is positive definite. -/
theorem hessianMatrix_proximalMerit_posDef {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar x : EuclideanSpace ℝ (Fin n)} {w : Fin n → ℝ} {cx : ℝ}
    (hf : ContDiffAt ℝ 2 f x)
    (hdom : StrictDiagDomCond (Optimization.hessianMatrix f x) w cx) :
    (Optimization.hessianMatrix (proximalMerit f xBar w cx) x).PosDef := by
  rw [hessianMatrix_proximalMerit_eq_regHessian w cx hf]
  exact regHessian_posDef (Optimization.hessianMatrix_isSymm hf) hdom

/-- For any matrix `H` and weights uniformly bounded below by `epsMin > 0`, there exists a
regularization parameter `cx > 0` satisfying `StrictDiagDomCond H w cx`. -/
theorem exists_cx_strictDiagDom {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) {w : Fin n → ℝ}
    {epsMin : ℝ} (hEps : 0 < epsMin) (hw : ∀ i, epsMin ≤ w i) :
    ∃ cx > 0, StrictDiagDomCond H w cx := by
  let B : ℝ := ∑ i : Fin n, max (0 : ℝ) (H.offDiagRowSum i - H i i)
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ le_max_left (0 : ℝ) _
  let cx : ℝ := (B + 1) / epsMin
  have hcx_pos : 0 < cx := div_pos (by linarith) hEps
  refine ⟨cx, hcx_pos, fun i ↦ ?_⟩
  have hi_le : H.offDiagRowSum i - H i i ≤ B :=
    (le_max_right (0 : ℝ) _).trans
      (Finset.single_le_sum (f := fun j : Fin n ↦ max (0 : ℝ) (H.offDiagRowSum j - H j j))
        (fun j _ ↦ le_max_left (0 : ℝ) _) (Finset.mem_univ i))
  have hmul : B + 1 ≤ cx * w i := by
    calc
      B + 1 = cx * epsMin := by simp only [cx]; field_simp [hEps.ne']
      _ ≤ cx * w i := mul_le_mul_of_nonneg_left (hw i) hcx_pos.le
  linarith

/-- **Unconditional adaptive strict diagonal dominance**: for ANY matrix `H`, if `0 < epsMin` and
`1 < cx`, then `StrictDiagDomCond H (adaptiveWeight H epsMin) cx` holds unconditionally. -/
theorem adaptive_strictDiagDom_of_one_lt {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    {epsMin cx : ℝ} (hEps : 0 < epsMin) (hcx : 1 < cx) :
    StrictDiagDomCond H (adaptiveWeight H epsMin) cx := by
  intro i
  have hw_pos : 0 < adaptiveWeight H epsMin i := adaptiveWeight_pos H hEps i
  have hcx_lt : adaptiveWeight H epsMin i < cx * adaptiveWeight H epsMin i := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hcx hw_pos
  have hdiff_le : (|H i i| - H i i) + H.offDiagRowSum i ≤ adaptiveWeight H epsMin i := by
    rw [← rowAbsSum_sub_diagEntry_eq]
    exact le_max_left _ _
  have habs : 0 ≤ |H i i| := abs_nonneg _
  linarith

/-- Symmetric matrix form of the adaptive SPD guarantee: for any symmetric `H`, `0 < epsMin`, and
`1 < cx`, `regHessian H (adaptiveWeight H epsMin) cx` is positive definite. -/
theorem regHessian_adaptive_posDef_of_isSymm {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) {epsMin cx : ℝ} (hEps : 0 < epsMin) (hcx : 1 < cx) :
    (regHessian H (adaptiveWeight H epsMin) cx).PosDef :=
  regHessian_posDef hH (adaptive_strictDiagDom_of_one_lt H hEps hcx)

/-- **Adaptive SPD guarantee for $C^2$ objectives**: for any $C^2$ objective `f` at `x`,
`0 < epsMin`, and `1 < cx`, the adaptively regularized Hessian of `f` at `x` is positive
definite. -/
theorem regHessian_adaptive_posDef {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) {epsMin cx : ℝ}
    (hEps : 0 < epsMin) (hcx : 1 < cx) :
    (regHessian (Optimization.hessianMatrix f x)
      (adaptiveWeight (Optimization.hessianMatrix f x) epsMin) cx).PosDef :=
  regHessian_adaptive_posDef_of_isSymm (Optimization.hessianMatrix_isSymm hf) hEps hcx

/-- **Adaptive SPD guarantee for `proximalMerit`**: for any $C^2$ objective `f` at `x`,
`0 < epsMin`, and `1 < cx`, the Hessian of `proximalMerit` with adaptive diagonal weights at `x`
is positive definite. -/
theorem hessianMatrix_proximalMerit_adaptive_posDef {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) {epsMin cx : ℝ}
    (hEps : 0 < epsMin) (hcx : 1 < cx) :
    (Optimization.hessianMatrix
      (proximalMerit f xBar (adaptiveWeight (Optimization.hessianMatrix f x) epsMin) cx)
      x).PosDef :=
  hessianMatrix_proximalMerit_posDef hf
    (adaptive_strictDiagDom_of_one_lt (Optimization.hessianMatrix f x) hEps hcx)

end AdaptiveScaling

/-! ### 4. Concrete `2 × 2` witnesses -/

section Witnesses

/-- Concrete `2 × 2` indefinite Hessian witness: `H = !![-2, 3; 3, -1]` is symmetric and
indefinite (`¬ H.PosDef`), yet its adaptively scaled regularized Hessian at `epsMin = 1/10` and
`cx = 2` is positive definite. -/
theorem indefinite_hessian_adaptive_posDef_witness :
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-2 : ℝ), 3], ![3, -1]]
    H.IsSymm ∧ ¬ H.PosDef ∧
      (regHessian H (adaptiveWeight H (1 / 10)) 2).PosDef := by
  dsimp only
  set H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-2 : ℝ), 3], ![3, -1]]
  have hsymm : H.IsSymm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [H]
  have hnot : ¬ H.PosDef := fun hpd ↦ by
    have h0 : 0 < H 0 0 := hpd.diag_pos
    simp only [H, Matrix.of_apply, Matrix.cons_val_zero] at h0
    norm_num at h0
  exact ⟨hsymm, hnot, regHessian_adaptive_posDef_of_isSymm hsymm (by norm_num) (by norm_num)⟩

/-- Sharpness witness for `adaptive_strictDiagDom_of_one_lt`: at the threshold `cx = 1`, the
symmetric matrix `H = !![0, 1; 1, 0]` with `epsMin = 1/2` fails `StrictDiagDomCond` and yields
a singular regularized Hessian. -/
theorem adaptive_strictDiagDom_threshold_one_witness :
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
    ¬ StrictDiagDomCond H (adaptiveWeight H (1 / 2)) 1 ∧
      (regHessian H (adaptiveWeight H (1 / 2)) 1).det = 0 := by
  dsimp only
  set H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
  have hw0 : adaptiveWeight H (1 / 2) 0 = 1 := by
    simp [adaptiveWeight_apply, rowAbsSum_apply, diagEntry_apply, Fin.sum_univ_two, H]
    norm_num
  have hw1 : adaptiveWeight H (1 / 2) 1 = 1 := by
    simp [adaptiveWeight_apply, rowAbsSum_apply, diagEntry_apply, Fin.sum_univ_two, H]
    norm_num
  have hnot : ¬ StrictDiagDomCond H (adaptiveWeight H (1 / 2)) 1 := fun hdom ↦ by
    have h0 := hdom 0
    have hsum := Finset.add_sum_erase Finset.univ (fun j : Fin 2 ↦ ‖H 0 j‖) (Finset.mem_univ 0)
    rw [Fin.sum_univ_two, ← Matrix.offDiagRowSum_def] at hsum
    simp only [H, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero,
      norm_one, zero_add] at hsum
    rw [hw0] at h0
    simp only [H, Matrix.of_apply, Matrix.cons_val_zero] at h0
    linarith
  have hdet : (regHessian H (adaptiveWeight H (1 / 2)) 1).det = 0 := by
    rw [Matrix.det_fin_two, regHessian_apply_eq, regHessian_apply_eq,
      regHessian_apply_ne H _ 1 (by decide : (0 : Fin 2) ≠ 1),
      regHessian_apply_ne H _ 1 (by decide : (1 : Fin 2) ≠ 0), hw0, hw1]
    simp [H]
  exact ⟨hnot, hdet⟩

end Witnesses

end Papers.arxiv_2608_03349
