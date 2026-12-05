module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clark Taylor, "Improved Representation of
   Matrix Lie Group Operations through Tensor Notation", arXiv:2606.10289 (v1),
   https://arxiv.org/abs/2606.10289. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_10289.LieGroupEstimation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Factor-Graph Optimization and Gauss–Newton Estimation on Matrix Lie Groups

Formalizes Section V of Clark N. Taylor, *Improved Representation of Matrix
Lie Group Operations through Tensor Notation* (`arXiv:2606.10289v1`), under standard Lean axioms:
1. **Algorithm 1**: `gaussNewtonStep`, normal equations, optimality, uniqueness,
   `Matrix.pinv` equivalence, and `gaussNewtonIter`.
2. **Section V.A (Point-Cloud Alignment)**: single and stacked residuals, Jacobians, and
derivatives.
3. **Section V.B (Attitude Factor Graph, Figures 3–4, Eq. (31))**: `factorGraphJ`/`G`/`H`,
   analytic $\mathrm{Log}$ chain-rule theorems, stacked residual, sparse block Jacobian, and
   witness.
-/

public section

noncomputable section

open NormedSpace
open scoped ContDiff Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2606_10289

/-! ### 1. Algorithm 1: Gauss–Newton Normal-Equation Step, Optimality, and Pseudoinverse -/

section GaussNewton

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Linearized Gauss–Newton squared-residual objective `‖r + L Δx‖₂²`. -/
def gaussNewtonLinearObj (L : Matrix m n ℝ) (r : m → ℝ) (Δx : n → ℝ) : ℝ :=
  ∑ i : m, (r i + (L *ᵥ Δx) i) ^ 2
theorem gaussNewtonLinearObj_def (L : Matrix m n ℝ) (r : m → ℝ) :
    gaussNewtonLinearObj L r = fun Δx : n → ℝ ↦ ∑ i : m, (r i + (L *ᵥ Δx) i) ^ 2 := by rfl
@[simp, grind =] theorem gaussNewtonLinearObj_apply (L : Matrix m n ℝ) (r : m → ℝ) (Δx : n → ℝ) :
    gaussNewtonLinearObj L r Δx = ∑ i : m, (r i + (L *ᵥ Δx) i) ^ 2 := by rfl

private lemma dotProduct_transpose_mul_self_mulVec (L : Matrix m n ℝ) (w : n → ℝ) :
    w ⬝ᵥ ((Lᵀ * L) *ᵥ w) = ∑ i : m, (L *ᵥ w) i ^ 2 := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [dotProduct, sq]

/-- When `L.mulVec` is injective, `Lᵀ * L` is positive definite. -/
private lemma posDef_transpose_mul_self_of_injective {L : Matrix m n ℝ}
    (hL : Function.Injective L.mulVec) : (Lᵀ * L).PosDef :=
  Matrix.PosDef.conjTranspose_mul_self L hL

variable [DecidableEq n]

/-- Gauss–Newton normal-equation step `Δx = -((Lᵀ * L)⁻¹ * Lᵀ) *ᵥ r`. -/
def gaussNewtonStep (L : Matrix m n ℝ) (r : m → ℝ) : n → ℝ := -((Lᵀ * L)⁻¹ * Lᵀ) *ᵥ r
theorem gaussNewtonStep_def (L : Matrix m n ℝ) (r : m → ℝ) :
    gaussNewtonStep L r = -((Lᵀ * L)⁻¹ * Lᵀ) *ᵥ r := by rfl
@[simp, grind =] theorem gaussNewtonStep_apply (L : Matrix m n ℝ) (r : m → ℝ) (i : n) :
    gaussNewtonStep L r i = (-((Lᵀ * L)⁻¹ * Lᵀ) *ᵥ r) i := by rfl
@[simp] theorem gaussNewtonStep_zero (L : Matrix m n ℝ) : gaussNewtonStep L 0 = 0 := by ext i; simp

/-- **Gauss–Newton normal equations.** When `IsUnit (Lᵀ * L)`, `(Lᵀ * L) *ᵥ Δx = -(Lᵀ *ᵥ r)`. -/
theorem gaussNewtonStep_normal_eq {L : Matrix m n ℝ} (hP : IsUnit (Lᵀ * L)) (r : m → ℝ) :
    (Lᵀ * L) *ᵥ gaussNewtonStep L r = -(Lᵀ *ᵥ r) := by
  rw [gaussNewtonStep_def, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hP),
    Matrix.one_mul]

/-- **Pythagorean / completed-square decomposition of `gaussNewtonLinearObj`.** -/
theorem gaussNewtonLinearObj_eq_add_quadForm {L : Matrix m n ℝ} (hP : IsUnit (Lᵀ * L))
    (r : m → ℝ) (Δx : n → ℝ) :
    gaussNewtonLinearObj L r Δx = gaussNewtonLinearObj L r (gaussNewtonStep L r) +
      (Δx - gaussNewtonStep L r) ⬝ᵥ ((Lᵀ * L) *ᵥ (Δx - gaussNewtonStep L r)) := by
  let ΔxStar := gaussNewtonStep L r; let w := Δx - ΔxStar
  have horth : (r + L *ᵥ ΔxStar) ⬝ᵥ (L *ᵥ w) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose L (r + L *ᵥ ΔxStar),
      Matrix.mulVec_add, Matrix.mulVec_mulVec, gaussNewtonStep_normal_eq hP r, add_neg_cancel,
      zero_dotProduct]
  rw [dotProduct_transpose_mul_self_mulVec, gaussNewtonLinearObj_apply, gaussNewtonLinearObj_apply]
  have hpoint : (∑ i : m, (r i + (L *ᵥ Δx) i) ^ 2) = (∑ i : m, (r i + (L *ᵥ ΔxStar) i) ^ 2) +
      (∑ i : m, (L *ᵥ w) i ^ 2) + 2 * ((r + L *ᵥ ΔxStar) ⬝ᵥ (L *ᵥ w)) := by
    have hmul : L *ᵥ Δx = L *ᵥ ΔxStar + L *ᵥ w := by rw [← Matrix.mulVec_add, add_sub_cancel]
    simp only [hmul, dotProduct, Pi.add_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hpoint, horth, mul_zero, add_zero]

/-- **Global optimality of `gaussNewtonStep L r`.** -/
theorem gaussNewtonLinearObj_gaussNewtonStep_le {L : Matrix m n ℝ} (hP : IsUnit (Lᵀ * L))
    (r : m → ℝ) (Δx : n → ℝ) :
    gaussNewtonLinearObj L r (gaussNewtonStep L r) ≤ gaussNewtonLinearObj L r Δx := by
  rw [gaussNewtonLinearObj_eq_add_quadForm hP r Δx, dotProduct_transpose_mul_self_mulVec]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

/-- When `L.mulVec` is injective, `Lᵀ * L` is invertible. -/
private lemma isUnit_transpose_mul_self_of_injective {L : Matrix m n ℝ}
    (hL : Function.Injective L.mulVec) : IsUnit (Lᵀ * L) :=
  (posDef_transpose_mul_self_of_injective hL).isUnit

/-- **Uniqueness of the Gauss–Newton minimizer under positive-definite `Lᵀ * L`.** -/
theorem gaussNewtonLinearObj_eq_min_iff_of_posDef {L : Matrix m n ℝ} (hPos : (Lᵀ * L).PosDef)
    (r : m → ℝ) (Δx : n → ℝ) :
    gaussNewtonLinearObj L r Δx = gaussNewtonLinearObj L r (gaussNewtonStep L r) ↔
      Δx = gaussNewtonStep L r := by
  rw [gaussNewtonLinearObj_eq_add_quadForm hPos.isUnit r Δx, add_eq_left]
  refine ⟨fun h0 ↦ by_contra fun hne ↦ ?_, fun h ↦ by simp [h]⟩
  have hpos := hPos.dotProduct_mulVec_pos (sub_ne_zero_of_ne hne)
  simp only [star_trivial] at hpos; linarith

/-- **Uniqueness of the Gauss–Newton minimizer under full column rank.** -/
theorem gaussNewtonLinearObj_eq_min_iff {L : Matrix m n ℝ} (hL : Function.Injective L.mulVec)
    (r : m → ℝ) (Δx : n → ℝ) :
    gaussNewtonLinearObj L r Δx = gaussNewtonLinearObj L r (gaussNewtonStep L r) ↔
      Δx = gaussNewtonStep L r :=
  gaussNewtonLinearObj_eq_min_iff_of_posDef (posDef_transpose_mul_self_of_injective hL) r Δx

/-- **Moore–Penrose pseudoinverse equivalence.** When `L.mulVec` is injective,
`gaussNewtonStep L r = -(L.pinv *ᵥ r)`. -/
theorem gaussNewtonStep_eq_neg_pinv_mulVec {L : Matrix m n ℝ} (hL : Function.Injective L.mulVec)
    (r : m → ℝ) : gaussNewtonStep L r = -(L.pinv *ᵥ r) := by
  rw [gaussNewtonStep_def, show L.pinv = (Lᵀ * L)⁻¹ * Lᵀ from
    Matrix.pinv_eq_of_mulVec_injective hL, Matrix.neg_mulVec]

/-- Single iteration of Algorithm 1 (Gauss–Newton optimization). -/
def gaussNewtonIter {State : Type*} (r : State → (m → ℝ)) (J : State → Matrix m n ℝ)
    (update : State → (n → ℝ) → State) (X : State) : State :=
  update X (gaussNewtonStep (J X) (r X))
theorem gaussNewtonIter_def {State : Type*} (r : State → (m → ℝ)) (J : State → Matrix m n ℝ)
    (update : State → (n → ℝ) → State) :
    gaussNewtonIter r J update = fun X ↦ update X (gaussNewtonStep (J X) (r X)) := by rfl
@[simp, grind =] theorem gaussNewtonIter_apply {State : Type*} (r : State → (m → ℝ))
    (J : State → Matrix m n ℝ) (update : State → (n → ℝ) → State) (X : State) :
    gaussNewtonIter r J update X = update X (gaussNewtonStep (J X) (r X)) := by rfl

/-- Fixed-point property of Algorithm 1: when `r X = 0` and `update X 0 = X`, one step fixes `X`. -/
theorem gaussNewtonIter_eq_self_of_residual_zero {State : Type*} {r : State → (m → ℝ)}
    (J : State → Matrix m n ℝ) {update : State → (n → ℝ) → State} {X : State} (hr : r X = 0)
    (hupd : update X 0 = X) : gaussNewtonIter r J update X = X := by
  simp [hr, hupd]

end GaussNewton

/-! ### 2. Section V.A: Point-Cloud Alignment on Matrix Lie Groups -/

section PointCloudAlignment

variable {ι n κ : Type*} [Fintype n]

/-- Point-cloud alignment residual `r(X, u, v) = X *ᵥ u - v` for a single point pair `(u, v)`. -/
def pointAlignResidual (X : Matrix n n ℝ) (u v : n → ℝ) : n → ℝ := X *ᵥ u - v
theorem pointAlignResidual_def (X : Matrix n n ℝ) (u v : n → ℝ) :
    pointAlignResidual X u v = X *ᵥ u - v := by rfl
@[simp, grind =] theorem pointAlignResidual_apply (X : Matrix n n ℝ) (u v : n → ℝ) (i : n) :
    pointAlignResidual X u v i = (X *ᵥ u) i - v i := by rfl

/-- Point-cloud alignment Jacobian block `L_{i,l} = ∑_j ∑_k X_{ij} B_{ljk} u_k`. -/
def pointAlignJacobian (B : ι → Matrix n n ℝ) (X : Matrix n n ℝ) (u : n → ℝ) : Matrix n ι ℝ :=
  Matrix.of fun i l ↦ ∑ j : n, ∑ k : n, X i j * B l j k * u k
theorem pointAlignJacobian_def (B : ι → Matrix n n ℝ) (X : Matrix n n ℝ) (u : n → ℝ) :
    pointAlignJacobian B X u = Matrix.of fun i l ↦ ∑ j : n, ∑ k : n, X i j * B l j k * u k :=
  by rfl
@[simp, grind =] theorem pointAlignJacobian_apply (B : ι → Matrix n n ℝ) (X : Matrix n n ℝ)
    (u : n → ℝ) (i : n) (l : ι) :
    pointAlignJacobian B X u i l = ∑ j : n, ∑ k : n, X i j * B l j k * u k := by rfl

/-- Stacked point-cloud alignment residual over an indexed family `(u_p, v_p)_{p : κ}`. -/
def stackedPointAlignResidual (X : Matrix n n ℝ) (u v : κ → n → ℝ) : κ × n → ℝ :=
  fun p ↦ pointAlignResidual X (u p.1) (v p.1) p.2
theorem stackedPointAlignResidual_def (X : Matrix n n ℝ) (u v : κ → n → ℝ) :
    stackedPointAlignResidual X u v = fun p ↦ pointAlignResidual X (u p.1) (v p.1) p.2 := by rfl
@[simp, grind =] theorem stackedPointAlignResidual_apply (X : Matrix n n ℝ) (u v : κ → n → ℝ)
    (p : κ × n) : stackedPointAlignResidual X u v p = pointAlignResidual X (u p.1) (v p.1) p.2 :=
  by rfl

/-- Stacked point-cloud alignment Jacobian matrix `L : Matrix (κ × n) ι ℝ`. -/
def stackedPointAlignJacobian (B : ι → Matrix n n ℝ) (X : Matrix n n ℝ) (u : κ → n → ℝ) :
    Matrix (κ × n) ι ℝ := Matrix.of fun p l ↦ pointAlignJacobian B X (u p.1) p.2 l
theorem stackedPointAlignJacobian_def (B : ι → Matrix n n ℝ) (X : Matrix n n ℝ) (u : κ → n → ℝ) :
    stackedPointAlignJacobian B X u = Matrix.of fun p l ↦ pointAlignJacobian B X (u p.1) p.2 l :=
  by rfl
@[simp, grind =] theorem stackedPointAlignJacobian_apply (B : ι → Matrix n n ℝ)
    (X : Matrix n n ℝ) (u : κ → n → ℝ) (p : κ × n) (l : ι) :
    stackedPointAlignJacobian B X u p l = pointAlignJacobian B X (u p.1) p.2 l := by rfl

/-- Coordinate derivative of the single-point alignment residual at `Δx = 0`. -/
theorem hasDerivAt_pointAlignResidual_zero [Fintype ι] [DecidableEq ι] [DecidableEq n]
    (B : ι → Matrix n n ℝ) (X : Matrix n n ℝ) (u v : n → ℝ) (i : n) (l : ι) :
    HasDerivAt (fun t : ℝ ↦ pointAlignResidual (X * lieExp B (t • Pi.single l 1)) u v i)
      (pointAlignJacobian B X u i l) 0 := by
  have hmain := (hasDerivAt_mul_lieExp_mulVec_zero B 1 X u i l).sub_const (v i)
  have hsum : (∑ p : n, ∑ j : n, ∑ k : n, (1 : Matrix n n ℝ) i p * X p j * B l j k * u k) =
      pointAlignJacobian B X u i l := by simp [Matrix.one_apply]
  simpa [hsum] using hmain

/-- Coordinate derivative of the stacked point-cloud alignment residual at `Δx = 0`. -/
theorem hasDerivAt_stackedPointAlignResidual_zero [Fintype ι] [DecidableEq ι] [DecidableEq n]
    (B : ι → Matrix n n ℝ) (X : Matrix n n ℝ) (u v : κ → n → ℝ) (p : κ × n) (l : ι) :
    HasDerivAt (fun t : ℝ ↦ stackedPointAlignResidual (X * lieExp B (t • Pi.single l 1)) u v p)
      (stackedPointAlignJacobian B X u p l) 0 :=
  hasDerivAt_pointAlignResidual_zero B X (u p.1) (v p.1) p.2 l

/-- **Full Fréchet derivative of the stacked point-cloud alignment residual at `Δx = 0`.** -/
theorem hasFDerivAt_stackedPointAlignResidual_zero [Fintype ι] [DecidableEq n]
    (B : ι → Matrix n n ℝ) (X : Matrix n n ℝ) (u v : κ → n → ℝ) :
    HasFDerivAt (fun Δx : ι → ℝ ↦ stackedPointAlignResidual (X * lieExp B Δx) u v)
      (stackedPointAlignJacobian B X u).mulVecLin.toContinuousLinearMap 0 := by
  classical
  refine hasFDerivAt_pi'.mpr fun p ↦ ?_
  let lin : Matrix n n ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ ((X * M) *ᵥ u p.1) p.2
      map_add' := fun _ _ ↦ by simp [Matrix.mul_add, Matrix.add_mulVec]
      map_smul' := fun _ _ ↦ by simp [Matrix.smul_mulVec] }
  let clin : Matrix n n ℝ →L[ℝ] ℝ := lin.toContinuousLinearMap
  have hlin : clin.comp (tensorSynthesizeLinear B).toContinuousLinearMap =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ × n ↦ ℝ) p).comp
        (stackedPointAlignJacobian B X u).mulVecLin.toContinuousLinearMap := by
    ext Δx
    simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      ContinuousLinearMap.proj_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      stackedPointAlignJacobian_apply, pointAlignJacobian_apply, clin, lin, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.mul_apply, tensorSynthesizeLinear_apply, tensorSynthesize_apply,
      Finset.sum_mul, Finset.mul_sum]
    conv_lhs => enter [2, k]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  exact hlin ▸ (HasFDerivAt.comp (0 : ι → ℝ) clin.hasFDerivAt
    (hasFDerivAt_lieExp_zero B)).sub_const (v p.1 p.2)

end PointCloudAlignment

/-! ### 3. Section V.B: Factor-Graph Attitude Estimation with Manifold Measurements -/

section FactorGraphAttitude

variable {ι m n : Type*}

section InnerDerivatives

variable [Fintype n] (B : ι → Matrix n n ℝ)

/-- Inner derivative tensor for `Mᵀ * X`: `∑_l ∑_m M_{lj} X_{lm} B_{imk}`. -/
def absMeasInnerDeriv (M X : Matrix n n ℝ) (i : ι) (j k : n) : ℝ :=
  ∑ l : n, ∑ m : n, M l j * X l m * B i m k
theorem absMeasInnerDeriv_def (M X : Matrix n n ℝ) :
    absMeasInnerDeriv B M X = fun i j k ↦ ∑ l : n, ∑ m : n, M l j * X l m * B i m k := by rfl
@[simp, grind =] theorem absMeasInnerDeriv_apply (M X : Matrix n n ℝ) (i : ι) (j k : n) :
    absMeasInnerDeriv B M X i j k = ∑ l : n, ∑ m : n, M l j * X l m * B i m k := by rfl

/-- Left inner derivative tensor for `X_αᵀ * X_{α+1}` perturbed at `X_α`. -/
def relMeasLeftInnerDeriv (Xα Xnext : Matrix n n ℝ) (i : ι) (j k : n) : ℝ :=
  ∑ l : n, ∑ m : n, B i l j * Xα m l * Xnext m k
theorem relMeasLeftInnerDeriv_def (Xα Xnext : Matrix n n ℝ) :
    relMeasLeftInnerDeriv B Xα Xnext =
      fun i j k ↦ ∑ l : n, ∑ m : n, B i l j * Xα m l * Xnext m k := by rfl
@[simp, grind =] theorem relMeasLeftInnerDeriv_apply (Xα Xnext : Matrix n n ℝ) (i : ι) (j k : n) :
    relMeasLeftInnerDeriv B Xα Xnext i j k =
      ∑ l : n, ∑ m : n, B i l j * Xα m l * Xnext m k := by rfl

/-- Right inner derivative tensor for `X_αᵀ * X_{α+1}` perturbed at `X_{α+1}`. -/
def relMeasRightInnerDeriv (Xα Xnext : Matrix n n ℝ) (i : ι) (j k : n) : ℝ :=
  ∑ l : n, ∑ m : n, Xα l j * Xnext l m * B i m k
theorem relMeasRightInnerDeriv_def (Xα Xnext : Matrix n n ℝ) :
    relMeasRightInnerDeriv B Xα Xnext =
      fun i j k ↦ ∑ l : n, ∑ m : n, Xα l j * Xnext l m * B i m k := by rfl
@[simp, grind =] theorem relMeasRightInnerDeriv_apply (Xα Xnext : Matrix n n ℝ)
    (i : ι) (j k : n) :
    relMeasRightInnerDeriv B Xα Xnext i j k =
      ∑ l : n, ∑ m : n, Xα l j * Xnext l m * B i m k := by rfl

/-- Entrywise derivative of `t ↦ (Mᵀ * (X * Exp(t • e_i)))_{jk}` at `t = 0`. -/
theorem hasDerivAt_absMeasInner_zero [Fintype ι] [DecidableEq ι] [DecidableEq n]
    (M X : Matrix n n ℝ) (i : ι) (j k : n) :
    HasDerivAt (fun t : ℝ ↦ (Mᵀ * (X * lieExp B (t • Pi.single i 1))) j k)
      (absMeasInnerDeriv B M X i j k) 0 := by
  have hexpand : (fun t : ℝ ↦ (Mᵀ * (X * lieExp B (t • Pi.single i 1))) j k) =
      fun t : ℝ ↦ ∑ l : n, ∑ m : n, M l j * X l m * lieExp B (t • Pi.single i 1) m k := by
    ext t; simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, mul_assoc]
  rw [hexpand, absMeasInnerDeriv_apply]
  refine HasDerivAt.fun_sum fun l _ ↦ HasDerivAt.fun_sum fun m _ ↦ ?_
  simpa only [mul_assoc] using (hasDerivAt_lieExp_zero B i m k).const_mul (M l j * X l m)

/-- Entrywise derivative of `t ↦ ((X_α * Exp(t • e_i))ᵀ * X_{α+1})_{jk}` at `t = 0`. -/
theorem hasDerivAt_relMeasLeftInner_zero [Fintype ι] [DecidableEq ι] [DecidableEq n]
    (Xα Xnext : Matrix n n ℝ) (i : ι) (j k : n) :
    HasDerivAt (fun t : ℝ ↦ ((Xα * lieExp B (t • Pi.single i 1))ᵀ * Xnext) j k)
      (relMeasLeftInnerDeriv B Xα Xnext i j k) 0 := by
  have hexpand : (fun t : ℝ ↦ ((Xα * lieExp B (t • Pi.single i 1))ᵀ * Xnext) j k) =
      fun t : ℝ ↦ ∑ l : n, ∑ m : n, lieExp B (t • Pi.single i 1) l j * (Xα m l * Xnext m k) := by
    ext t; simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]; simp only [mul_comm, mul_left_comm, mul_assoc]
  rw [hexpand, relMeasLeftInnerDeriv_apply]
  refine HasDerivAt.fun_sum fun l _ ↦ HasDerivAt.fun_sum fun m _ ↦ ?_
  simpa only [mul_assoc] using (hasDerivAt_lieExp_zero B i l j).mul_const (Xα m l * Xnext m k)

/-- Entrywise derivative of `t ↦ (X_αᵀ * (X_{α+1} * Exp(t • e_i)))_{jk}` at `t = 0`. -/
theorem hasDerivAt_relMeasRightInner_zero [Fintype ι] [DecidableEq ι] [DecidableEq n]
    (Xα Xnext : Matrix n n ℝ) (i : ι) (j k : n) :
    HasDerivAt (fun t : ℝ ↦ (Xαᵀ * (Xnext * lieExp B (t • Pi.single i 1))) j k)
      (relMeasRightInnerDeriv B Xα Xnext i j k) 0 := by
  simpa only [relMeasRightInnerDeriv_apply, absMeasInnerDeriv_apply] using
    hasDerivAt_absMeasInner_zero B Xα Xnext i j k

end InnerDerivatives

private lemma hasDerivAt_matrix_of_entry {r c : Type*} [Finite r] [Finite c]
    {F : ℝ → Matrix r c ℝ} {F' : Matrix r c ℝ} {t₀ : ℝ}
    (h : ∀ (j : r) (k : c), HasDerivAt (fun t : ℝ ↦ F t j k) (F' j k) t₀) :
    HasDerivAt F F' t₀ := by
  have := Fintype.ofFinite r; have := Fintype.ofFinite c; classical
  have hsum : HasDerivAt (fun t : ℝ ↦ ∑ j : r, ∑ k : c, F t j k • Matrix.single j k (1 : ℝ))
      (∑ j : r, ∑ k : c, F' j k • Matrix.single j k (1 : ℝ)) t₀ :=
    HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun k _ ↦
      (h j k).smul_const (Matrix.single j k (1 : ℝ))
  have hG : ∀ G : Matrix r c ℝ, (∑ j : r, ∑ k : c, G j k • Matrix.single j k (1 : ℝ)) = G :=
    fun G ↦ by ext j₀ k₀; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  simp_rw [hG] at hsum; exact hsum

section FactorGraphBlocks

variable [Fintype ι] [DecidableEq ι] [Fintype n] (dExp B : ι → Matrix n n ℝ)

/-- Factor-graph absolute measurement Jacobian block `J` (Equation (31)). -/
def factorGraphJ (M X : Matrix n n ℝ) : Matrix ι ι ℝ := Matrix.of fun i l ↦
  ∑ j : n, ∑ k : n, logDerivPseudoInverse dExp i j k * absMeasInnerDeriv B M X l j k
theorem factorGraphJ_def (M X : Matrix n n ℝ) : factorGraphJ dExp B M X = Matrix.of fun i l ↦
    ∑ j : n, ∑ k : n, logDerivPseudoInverse dExp i j k * absMeasInnerDeriv B M X l j k := by rfl
@[simp, grind =] theorem factorGraphJ_apply (M X : Matrix n n ℝ) (i l : ι) :
    factorGraphJ dExp B M X i l = ∑ j : n, ∑ k : n,
      logDerivPseudoInverse dExp i j k * absMeasInnerDeriv B M X l j k := by rfl
theorem factorGraphJ_eq_tensorProject (M X : Matrix n n ℝ) (i l : ι) :
    factorGraphJ dExp B M X i l = tensorProject dExp (absMeasInnerDeriv B M X l) i :=
  sum_logDerivPseudoInverse_mul dExp (absMeasInnerDeriv B M X l) i

/-- Factor-graph relative measurement left Jacobian block `G` (Equation (31)). -/
def factorGraphG (Xα Xnext : Matrix n n ℝ) : Matrix ι ι ℝ := Matrix.of fun i l ↦
  ∑ j : n, ∑ k : n, logDerivPseudoInverse dExp i j k * relMeasLeftInnerDeriv B Xα Xnext l j k
theorem factorGraphG_def (Xα Xnext : Matrix n n ℝ) : factorGraphG dExp B Xα Xnext =
    Matrix.of fun i l ↦ ∑ j : n, ∑ k : n,
      logDerivPseudoInverse dExp i j k * relMeasLeftInnerDeriv B Xα Xnext l j k := by rfl
@[simp, grind =] theorem factorGraphG_apply (Xα Xnext : Matrix n n ℝ) (i l : ι) :
    factorGraphG dExp B Xα Xnext i l = ∑ j : n, ∑ k : n,
      logDerivPseudoInverse dExp i j k * relMeasLeftInnerDeriv B Xα Xnext l j k := by rfl
theorem factorGraphG_eq_tensorProject (Xα Xnext : Matrix n n ℝ) (i l : ι) :
    factorGraphG dExp B Xα Xnext i l = tensorProject dExp (relMeasLeftInnerDeriv B Xα Xnext l) i :=
  sum_logDerivPseudoInverse_mul dExp (relMeasLeftInnerDeriv B Xα Xnext l) i

/-- Factor-graph relative measurement right Jacobian block `H` (Equation (31)). -/
def factorGraphH (Xα Xnext : Matrix n n ℝ) : Matrix ι ι ℝ := Matrix.of fun i l ↦
  ∑ j : n, ∑ k : n, logDerivPseudoInverse dExp i j k * relMeasRightInnerDeriv B Xα Xnext l j k
theorem factorGraphH_def (Xα Xnext : Matrix n n ℝ) : factorGraphH dExp B Xα Xnext =
    Matrix.of fun i l ↦ ∑ j : n, ∑ k : n,
      logDerivPseudoInverse dExp i j k * relMeasRightInnerDeriv B Xα Xnext l j k := by rfl
@[simp, grind =] theorem factorGraphH_apply (Xα Xnext : Matrix n n ℝ) (i l : ι) :
    factorGraphH dExp B Xα Xnext i l = ∑ j : n, ∑ k : n,
      logDerivPseudoInverse dExp i j k * relMeasRightInnerDeriv B Xα Xnext l j k := by rfl
theorem factorGraphH_eq_tensorProject (Xα Xnext : Matrix n n ℝ) (i l : ι) :
    factorGraphH dExp B Xα Xnext i l = tensorProject dExp (relMeasRightInnerDeriv B Xα Xnext l) i :=
  sum_logDerivPseudoInverse_mul dExp (relMeasRightInnerDeriv B Xα Xnext l) i

end FactorGraphBlocks

section LogChainRule

variable [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
  {Exp : (ι → ℝ) → Matrix n n ℝ} {Log : Matrix n n ℝ → (ι → ℝ)}
  {dExp : ι → Matrix n n ℝ} {d : ι → ℝ} {γ : ℝ → (ι → ℝ)} {γ' : ι → ℝ}
  (B : ι → Matrix n n ℝ)

/-- **Analytic chain-rule justification for `factorGraphJ` (Equation (31)).** -/
theorem hasDerivAt_absMeasLog_eq_factorGraphJ (M X : Matrix n n ℝ)
    (hExp : HasFDerivAt Exp (tensorSynthesizeLinear dExp).toContinuousLinearMap d)
    (hP : IsUnit (derivGramMatrix dExp)) (hLogExp : ∀ᶠ v in nhds d, Log (Exp v) = v)
    (hγ0 : γ 0 = d) (hγ : HasDerivAt γ γ' 0) (i l : ι)
    (hCurve : ∀ᶠ t in nhds (0 : ℝ), Mᵀ * (X * lieExp B (t • Pi.single l 1)) = Exp (γ t)) :
    HasDerivAt (fun t : ℝ ↦ Log (Mᵀ * (X * lieExp B (t • Pi.single l 1))) i)
      (factorGraphJ dExp B M X i l) 0 :=
  hasDerivAt_log_comp_curve_of_hasDerivAt hExp hP hLogExp hγ0 hγ hCurve
    (hasDerivAt_matrix_of_entry fun j k ↦ hasDerivAt_absMeasInner_zero B M X l j k) i

/-- **Analytic chain-rule justification for `factorGraphG` (Equation (31)).** -/
theorem hasDerivAt_relMeasLeftLog_eq_factorGraphG (Xα Xnext : Matrix n n ℝ)
    (hExp : HasFDerivAt Exp (tensorSynthesizeLinear dExp).toContinuousLinearMap d)
    (hP : IsUnit (derivGramMatrix dExp)) (hLogExp : ∀ᶠ v in nhds d, Log (Exp v) = v)
    (hγ0 : γ 0 = d) (hγ : HasDerivAt γ γ' 0) (i l : ι)
    (hCurve : ∀ᶠ t in nhds (0 : ℝ), (Xα * lieExp B (t • Pi.single l 1))ᵀ * Xnext = Exp (γ t)) :
    HasDerivAt (fun t : ℝ ↦ Log ((Xα * lieExp B (t • Pi.single l 1))ᵀ * Xnext) i)
      (factorGraphG dExp B Xα Xnext i l) 0 :=
  hasDerivAt_log_comp_curve_of_hasDerivAt hExp hP hLogExp hγ0 hγ hCurve
    (hasDerivAt_matrix_of_entry fun j k ↦ hasDerivAt_relMeasLeftInner_zero B Xα Xnext l j k) i

/-- Shifted relative-measurement residual derivative with respect to `Δx_α`. -/
theorem hasDerivAt_relMeasLeftResidual_eq_factorGraphG (Xα Xnext : Matrix n n ℝ) (gα : ι → ℝ)
    (hExp : HasFDerivAt Exp (tensorSynthesizeLinear dExp).toContinuousLinearMap d)
    (hP : IsUnit (derivGramMatrix dExp)) (hLogExp : ∀ᶠ v in nhds d, Log (Exp v) = v)
    (hγ0 : γ 0 = d) (hγ : HasDerivAt γ γ' 0) (i l : ι)
    (hCurve : ∀ᶠ t in nhds (0 : ℝ), (Xα * lieExp B (t • Pi.single l 1))ᵀ * Xnext = Exp (γ t)) :
    HasDerivAt (fun t : ℝ ↦ Log ((Xα * lieExp B (t • Pi.single l 1))ᵀ * Xnext) i - gα i)
      (factorGraphG dExp B Xα Xnext i l) 0 :=
  (hasDerivAt_relMeasLeftLog_eq_factorGraphG
    B Xα Xnext hExp hP hLogExp hγ0 hγ i l hCurve).sub_const _

/-- **Analytic chain-rule justification for `factorGraphH` (Equation (31)).** -/
theorem hasDerivAt_relMeasRightLog_eq_factorGraphH (Xα Xnext : Matrix n n ℝ)
    (hExp : HasFDerivAt Exp (tensorSynthesizeLinear dExp).toContinuousLinearMap d)
    (hP : IsUnit (derivGramMatrix dExp)) (hLogExp : ∀ᶠ v in nhds d, Log (Exp v) = v)
    (hγ0 : γ 0 = d) (hγ : HasDerivAt γ γ' 0) (i l : ι)
    (hCurve : ∀ᶠ t in nhds (0 : ℝ), Xαᵀ * (Xnext * lieExp B (t • Pi.single l 1)) = Exp (γ t)) :
    HasDerivAt (fun t : ℝ ↦ Log (Xαᵀ * (Xnext * lieExp B (t • Pi.single l 1))) i)
      (factorGraphH dExp B Xα Xnext i l) 0 :=
  hasDerivAt_log_comp_curve_of_hasDerivAt hExp hP hLogExp hγ0 hγ hCurve
    (hasDerivAt_matrix_of_entry fun j k ↦ hasDerivAt_relMeasRightInner_zero B Xα Xnext l j k) i

/-- Shifted relative-measurement residual derivative with respect to `Δx_{α+1}`. -/
theorem hasDerivAt_relMeasRightResidual_eq_factorGraphH (Xα Xnext : Matrix n n ℝ) (gα : ι → ℝ)
    (hExp : HasFDerivAt Exp (tensorSynthesizeLinear dExp).toContinuousLinearMap d)
    (hP : IsUnit (derivGramMatrix dExp)) (hLogExp : ∀ᶠ v in nhds d, Log (Exp v) = v)
    (hγ0 : γ 0 = d) (hγ : HasDerivAt γ γ' 0) (i l : ι)
    (hCurve : ∀ᶠ t in nhds (0 : ℝ), Xαᵀ * (Xnext * lieExp B (t • Pi.single l 1)) = Exp (γ t)) :
    HasDerivAt (fun t : ℝ ↦ Log (Xαᵀ * (Xnext * lieExp B (t • Pi.single l 1))) i - gα i)
      (factorGraphH dExp B Xα Xnext i l) 0 :=
  (hasDerivAt_relMeasRightLog_eq_factorGraphH
    B Xα Xnext hExp hP hLogExp hγ0 hγ i l hCurve).sub_const _

end LogChainRule

/-- Multi-node factor-graph retraction update `[X_α * Exp(Δx_α)]_α` (Figure 4). -/
def factorGraphStateUpdate [Fintype ι] [Fintype m] [DecidableEq m] {N : ℕ}
    (B : ι → Matrix m m ℝ) (X : Fin N → Matrix m m ℝ)
    (Δx : Fin N → ι → ℝ) (α : Fin N) : Matrix m m ℝ := X α * lieExp B (Δx α)
theorem factorGraphStateUpdate_def [Fintype ι] [Fintype m] [DecidableEq m] {N : ℕ}
    (B : ι → Matrix m m ℝ) (X : Fin N → Matrix m m ℝ) (Δx : Fin N → ι → ℝ) :
    factorGraphStateUpdate B X Δx = fun α ↦ X α * lieExp B (Δx α) := by rfl
@[simp, grind =] theorem factorGraphStateUpdate_apply [Fintype ι] [Fintype m] [DecidableEq m]
    {N : ℕ} (B : ι → Matrix m m ℝ) (X : Fin N → Matrix m m ℝ) (Δx : Fin N → ι → ℝ) (α : Fin N) :
    factorGraphStateUpdate B X Δx α = X α * lieExp B (Δx α) := by rfl
@[simp] theorem factorGraphStateUpdate_zero [Fintype ι] [Fintype m] [DecidableEq m] {N : ℕ}
    (B : ι → Matrix m m ℝ) (X : Fin N → Matrix m m ℝ) :
    factorGraphStateUpdate B X 0 = X := by ext α j k; simp

/-- Stacked factor-graph residual vector `r(X, Y)` (Figure 4). -/
def factorGraphResidual [Fintype m] {N : ℕ}
    (Log : Matrix m m ℝ → (ι → ℝ)) (M : Fin N → Matrix m m ℝ)
    (g : Fin (N - 1) → ι → ℝ) (X : Fin N → Matrix m m ℝ) :
    (Fin N × ι) ⊕ (Fin (N - 1) × ι) → ℝ :=
  Sum.elim (fun p ↦ Log ((M p.1)ᵀ * X p.1) p.2)
    (fun p ↦ Log ((X ⟨p.1.val, by omega⟩)ᵀ * X ⟨p.1.val + 1, by omega⟩) p.2 - g p.1 p.2)
theorem factorGraphResidual_def [Fintype m] {N : ℕ}
    (Log : Matrix m m ℝ → (ι → ℝ)) (M : Fin N → Matrix m m ℝ)
    (g : Fin (N - 1) → ι → ℝ) (X : Fin N → Matrix m m ℝ) :
    factorGraphResidual Log M g X = Sum.elim (fun p ↦ Log ((M p.1)ᵀ * X p.1) p.2)
      (fun p ↦ Log ((X ⟨p.1.val, by omega⟩)ᵀ * X ⟨p.1.val + 1, by omega⟩) p.2 - g p.1 p.2) := by
  rfl
@[simp, grind =] theorem factorGraphResidual_apply [Fintype m] {N : ℕ}
    (Log : Matrix m m ℝ → (ι → ℝ)) (M : Fin N → Matrix m m ℝ)
    (g : Fin (N - 1) → ι → ℝ) (X : Fin N → Matrix m m ℝ)
    (row : (Fin N × ι) ⊕ (Fin (N - 1) × ι)) :
    factorGraphResidual Log M g X row = Sum.elim (fun p ↦ Log ((M p.1)ᵀ * X p.1) p.2)
      (fun p ↦ Log ((X ⟨p.1.val, by omega⟩)ᵀ * X ⟨p.1.val + 1, by omega⟩) p.2 - g p.1 p.2)
      row := by rfl

section MultiNodeFactorGraph

variable [Fintype ι] [DecidableEq ι] [Fintype m] {N : ℕ}
  (dExpAbs : Fin N → ι → Matrix m m ℝ) (dExpRel : Fin (N - 1) → ι → Matrix m m ℝ)
  (B : ι → Matrix m m ℝ) (M X : Fin N → Matrix m m ℝ)

/-- Sparse block Jacobian matrix `L` of the factor-graph optimization problem (Figure 4). -/
def factorGraphJacobian : Matrix ((Fin N × ι) ⊕ (Fin (N - 1) × ι)) (Fin N × ι) ℝ :=
  Matrix.of fun row col ↦ Sum.elim
    (fun p ↦ if p.1 = col.1 then factorGraphJ (dExpAbs p.1) B (M p.1) (X p.1) p.2 col.2 else 0)
    (fun p ↦ if col.1.val = p.1.val then factorGraphG (dExpRel p.1) B
        (X ⟨p.1.val, by omega⟩) (X ⟨p.1.val + 1, by omega⟩) p.2 col.2
      else if col.1.val = p.1.val + 1 then factorGraphH (dExpRel p.1) B
        (X ⟨p.1.val, by omega⟩) (X ⟨p.1.val + 1, by omega⟩) p.2 col.2 else 0) row
theorem factorGraphJacobian_def : factorGraphJacobian dExpAbs dExpRel B M X =
    Matrix.of fun row col ↦ Sum.elim
      (fun p ↦ if p.1 = col.1 then factorGraphJ (dExpAbs p.1) B (M p.1) (X p.1) p.2 col.2 else 0)
      (fun p ↦ if col.1.val = p.1.val then factorGraphG (dExpRel p.1) B
          (X ⟨p.1.val, by omega⟩) (X ⟨p.1.val + 1, by omega⟩) p.2 col.2
        else if col.1.val = p.1.val + 1 then factorGraphH (dExpRel p.1) B
          (X ⟨p.1.val, by omega⟩) (X ⟨p.1.val + 1, by omega⟩) p.2 col.2 else 0) row := by rfl
@[simp, grind =] theorem factorGraphJacobian_apply
    (row : (Fin N × ι) ⊕ (Fin (N - 1) × ι)) (col : Fin N × ι) :
    factorGraphJacobian dExpAbs dExpRel B M X row col = Sum.elim
      (fun p ↦ if p.1 = col.1 then factorGraphJ (dExpAbs p.1) B (M p.1) (X p.1) p.2 col.2 else 0)
      (fun p ↦ if col.1.val = p.1.val then factorGraphG (dExpRel p.1) B
          (X ⟨p.1.val, by omega⟩) (X ⟨p.1.val + 1, by omega⟩) p.2 col.2
        else if col.1.val = p.1.val + 1 then factorGraphH (dExpRel p.1) B
          (X ⟨p.1.val, by omega⟩) (X ⟨p.1.val + 1, by omega⟩) p.2 col.2 else 0) row := by rfl

theorem factorGraphJacobian_abs_same (α : Fin N) (i l : ι) :
    factorGraphJacobian dExpAbs dExpRel B M X (Sum.inl (α, i)) (α, l) =
      factorGraphJ (dExpAbs α) B (M α) (X α) i l := by simp
theorem factorGraphJacobian_abs_ne {α β : Fin N} (h : α ≠ β) (i l : ι) :
    factorGraphJacobian dExpAbs dExpRel B M X (Sum.inl (α, i)) (β, l) = 0 := by simp [h]
theorem factorGraphJacobian_rel_left (α : Fin (N - 1)) (i l : ι) :
    factorGraphJacobian dExpAbs dExpRel B M X (Sum.inr (α, i)) (⟨α.val, by omega⟩, l) =
      factorGraphG (dExpRel α) B (X ⟨α.val, by omega⟩) (X ⟨α.val + 1, by omega⟩) i l := by simp
theorem factorGraphJacobian_rel_right (α : Fin (N - 1)) (i l : ι) :
    factorGraphJacobian dExpAbs dExpRel B M X (Sum.inr (α, i)) (⟨α.val + 1, by omega⟩, l) =
      factorGraphH (dExpRel α) B (X ⟨α.val, by omega⟩) (X ⟨α.val + 1, by omega⟩) i l := by simp
theorem factorGraphJacobian_rel_other (α : Fin (N - 1)) (β : Fin N)
    (h1 : β.val ≠ α.val) (h2 : β.val ≠ α.val + 1) (i l : ι) :
    factorGraphJacobian dExpAbs dExpRel B M X (Sum.inr (α, i)) (β, l) = 0 := by simp [h1, h2]

/-- **End-to-end coordinate derivative of the stacked factor-graph residual (Figure 4).** -/
theorem hasDerivAt_factorGraphResidual_zero [DecidableEq m] {Exp : (ι → ℝ) → Matrix m m ℝ}
    {Log : Matrix m m ℝ → (ι → ℝ)} (g : Fin (N - 1) → ι → ℝ) (dAbs : Fin N → ι → ℝ)
    (dRel : Fin (N - 1) → ι → ℝ)
    (hExpAbs : ∀ α, HasFDerivAt Exp
      (tensorSynthesizeLinear (dExpAbs α)).toContinuousLinearMap (dAbs α))
    (hPAbs : ∀ α, IsUnit (derivGramMatrix (dExpAbs α)))
    (hLogAbs : ∀ α, ∀ᶠ v in nhds (dAbs α), Log (Exp v) = v)
    (γAbs : Fin N → ι → ℝ → (ι → ℝ)) (γAbs' : Fin N → ι → (ι → ℝ))
    (hγAbs0 : ∀ α l, γAbs α l 0 = dAbs α) (hγAbs : ∀ α l, HasDerivAt (γAbs α l) (γAbs' α l) 0)
    (hCurveAbs : ∀ α l, ∀ᶠ t in nhds (0 : ℝ),
      (M α)ᵀ * (X α * lieExp B (t • Pi.single l 1)) = Exp (γAbs α l t))
    (hExpRel : ∀ α, HasFDerivAt Exp
      (tensorSynthesizeLinear (dExpRel α)).toContinuousLinearMap (dRel α))
    (hPRel : ∀ α, IsUnit (derivGramMatrix (dExpRel α)))
    (hLogRel : ∀ α, ∀ᶠ v in nhds (dRel α), Log (Exp v) = v)
    (γRelL γRelR : Fin (N - 1) → ι → ℝ → (ι → ℝ)) (γRelL' γRelR' : Fin (N - 1) → ι → (ι → ℝ))
    (hγRelL0 : ∀ α l, γRelL α l 0 = dRel α) (hγRelL : ∀ α l, HasDerivAt (γRelL α l) (γRelL' α l) 0)
    (hCurveRelL : ∀ α l, ∀ᶠ t in nhds (0 : ℝ), (X ⟨α.val, by omega⟩ *
      lieExp B (t • Pi.single l 1))ᵀ * X ⟨α.val + 1, by omega⟩ = Exp (γRelL α l t))
    (hγRelR0 : ∀ α l, γRelR α l 0 = dRel α) (hγRelR : ∀ α l, HasDerivAt (γRelR α l) (γRelR' α l) 0)
    (hCurveRelR : ∀ α l, ∀ᶠ t in nhds (0 : ℝ), (X ⟨α.val, by omega⟩)ᵀ *
      (X ⟨α.val + 1, by omega⟩ * lieExp B (t • Pi.single l 1)) = Exp (γRelR α l t))
    (row : (Fin N × ι) ⊕ (Fin (N - 1) × ι)) (β : Fin N) (l : ι) :
    HasDerivAt (fun t : ℝ ↦ factorGraphResidual Log M g
        (factorGraphStateUpdate B X (Pi.single β (t • Pi.single l 1))) row)
      (factorGraphJacobian dExpAbs dExpRel B M X row (β, l)) 0 := by
  rcases row with ⟨α, i⟩ | ⟨α, i⟩
  · by_cases hα : α = β
    · subst hα; rw [factorGraphJacobian_abs_same]
      exact (hasDerivAt_absMeasLog_eq_factorGraphJ B (M α) (X α) (hExpAbs α) (hPAbs α)
        (hLogAbs α) (hγAbs0 α l) (hγAbs α l) i l (hCurveAbs α l))
        |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by simp)
    · rw [factorGraphJacobian_abs_ne _ _ _ _ _ hα]
      exact (hasDerivAt_const 0 (Log ((M α)ᵀ * X α) i))
        |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by simp [hα])
  · let αL : Fin N := ⟨α.val, by omega⟩; let αR : Fin N := ⟨α.val + 1, by omega⟩
    by_cases hL : β.val = α.val
    · obtain rfl : β = αL := Fin.ext hL; rw [factorGraphJacobian_rel_left]
      exact (hasDerivAt_relMeasLeftResidual_eq_factorGraphG B (X αL) (X αR) (g α) (hExpRel α)
        (hPRel α) (hLogRel α) (hγRelL0 α l) (hγRelL α l) i l (hCurveRelL α l))
        |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by simp [αL, αR])
    · by_cases hR : β.val = α.val + 1
      · obtain rfl : β = αR := Fin.ext hR; rw [factorGraphJacobian_rel_right]
        exact (hasDerivAt_relMeasRightResidual_eq_factorGraphH B (X αL) (X αR) (g α) (hExpRel α)
          (hPRel α) (hLogRel α) (hγRelR0 α l) (hγRelR α l) i l (hCurveRelR α l))
          |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by simp [αL, αR])
      · rw [factorGraphJacobian_rel_other _ _ _ _ _ α β hL hR]
        exact (hasDerivAt_const 0 (Log ((X αL)ᵀ * X αR) i - g α i)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t ↦ by
            simp [αL, αR, Pi.single_eq_of_ne (show αL ≠
              β from fun h ↦ hL (congrArg Fin.val h).symm),
              Pi.single_eq_of_ne (show αR ≠ β from fun h ↦ hR (congrArg Fin.val h).symm)])

end MultiNodeFactorGraph

end FactorGraphAttitude

/-! ### 4. Unconditional Non-Vacuity Witness on $\mathfrak{so}(3)$ -/

section NonVacuityWitness

private lemma transpose_lieExp_sec2SkewBasis (v : Fin 3 → ℝ) :
    (lieExp sec2SkewBasis v)ᵀ = lieExp sec2SkewBasis (-v) := by
  rw [lieExp_def, lieExp_def, ← Matrix.exp_transpose]; congr 1
  ext j k; simp only [Matrix.transpose_apply, lieHat_apply, Pi.neg_apply, neg_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have ht := congrFun (congrFun (transpose_sec2SkewBasis i) k) j
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at ht; rw [ht, mul_neg, neg_neg]

private lemma exists_localLog_sec2SkewBasis :
    ∃ Log : Matrix (Fin 3) (Fin 3) ℝ → (Fin 3 → ℝ),
      ∀ᶠ v in nhds (0 : Fin 3 → ℝ), Log (lieExp sec2SkewBasis v) = v := by
  let πL := (tensorProjectLinear sec2SkewBasis).toContinuousLinearMap
  let ιL := (tensorSynthesizeLinear sec2SkewBasis).toContinuousLinearMap
  let Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun v ↦ πL (lieExp sec2SkewBasis v - 1)
  have hΦ_cd : ContDiffAt ℝ 1 Φ 0 := (πL.contDiff.comp (((NormedSpace.contDiff_exp (𝕂 := ℝ)
    (A := Matrix (Fin 3) (Fin 3) ℝ)).comp ιL.contDiff).sub contDiff_const)).contDiffAt
  let idCLE : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)
  have hid : πL.comp ιL = idCLE := by
    ext v i; exact congrFun (tensorProject_tensorSynthesize
      (isUnit_basisGramMatrix_of_linearIndependent linearIndependent_sec2SkewBasis) v) i
  have hΦ_fd : HasFDerivAt Φ idCLE 0 :=
    hid ▸ πL.hasFDerivAt.comp (0 : Fin 3 → ℝ) ((hasFDerivAt_lieExp_zero sec2SkewBasis).sub_const 1)
  let e := ContDiffAt.toOpenPartialHomeomorph Φ hΦ_cd hΦ_fd one_ne_zero
  refine ⟨fun M ↦ e.symm (πL (M - 1)), ?_⟩
  filter_upwards [e.open_source.mem_nhds
    (ContDiffAt.mem_toOpenPartialHomeomorph_source hΦ_cd hΦ_fd one_ne_zero)] with v hv
  simpa only [e, ContDiffAt.toOpenPartialHomeomorph_coe hΦ_cd hΦ_fd one_ne_zero] using e.left_inv hv

/-- **Unconditional non-vacuity witness on $\mathfrak{so}(3)$.** Jointly inhabits a full-column-rank
$6 \times 3$ stacked point-cloud alignment problem and a 2-node $\mathrm{SO}(3)$ factor graph. -/
theorem factorGraphOptimization_nonvacuity_witness :
    ∃ (L : Matrix (Fin 2 × Fin 3) (Fin 3) ℝ) (r : Fin 2 × Fin 3 → ℝ),
      Function.Injective L.mulVec ∧ (Lᵀ * L).PosDef ∧ gaussNewtonStep L r ≠ 0 ∧
      (∀ Δx, gaussNewtonLinearObj L r Δx =
        gaussNewtonLinearObj L r (gaussNewtonStep L r) ↔ Δx = gaussNewtonStep L r) ∧
      gaussNewtonStep L r = -(L.pinv *ᵥ r) ∧
      ∃ (Log : Matrix (Fin 3) (Fin 3) ℝ → (Fin 3 → ℝ))
        (M X : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) (g : Fin 1 → Fin 3 → ℝ),
        factorGraphResidual Log M g X ≠ 0 ∧
        ∀ (row : (Fin 2 × Fin 3) ⊕ (Fin 1 × Fin 3)) (β : Fin 2) (l : Fin 3),
          HasDerivAt (fun t : ℝ ↦ factorGraphResidual Log M g
              (factorGraphStateUpdate sec2SkewBasis X (Pi.single β (t • Pi.single l 1))) row)
            (factorGraphJacobian
              (fun _ ↦ sec2SkewBasis) (fun _ ↦ sec2SkewBasis) sec2SkewBasis M X row (β, l))
            0 := by
  let u : Fin 2 → Fin 3 → ℝ := ![ ![1, 0, 0], ![0, 1, 0] ]
  let L := stackedPointAlignJacobian sec2SkewBasis 1 u; let r : Fin 2 × Fin 3 → ℝ := fun _ ↦ 1
  have hinj : Function.Injective L.mulVec := fun x y hxy ↦ by
    have h01 := congrFun hxy (0, 1); have h02 := congrFun hxy (0, 2)
    have h12 := congrFun hxy (1, 2)
    simp [L, u, sec2SkewBasis_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h01 h02 h12
    ext i; fin_cases i <;> simp [h01, h02, h12]
  have hPos := posDef_transpose_mul_self_of_injective hinj
  have hstep_ne : gaussNewtonStep L r ≠ 0 := fun h0 ↦ by
    have hnorm := gaussNewtonStep_normal_eq hPos.isUnit r
    rw [h0, Matrix.mulVec_zero] at hnorm
    have h2 := congrFun hnorm 2
    simp [L, r, u, sec2SkewBasis_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.sum_univ_three] at h2
  obtain ⟨Log, hLog⟩ := exists_localLog_sec2SkewBasis
  let R : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]]
  have hRR : Rᵀ * R = 1 := by
    ext j k; fin_cases j <;> fin_cases k <;> simp [R, Matrix.mul_apply, Fin.sum_univ_three]
  let M : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := ![R, R]; let X := M
  let g : Fin 1 → Fin 3 → ℝ := fun _ _ ↦ 1
  have hP : IsUnit (derivGramMatrix sec2SkewBasis) := derivGramMatrix_def sec2SkewBasis ▸
    isUnit_basisGramMatrix_of_linearIndependent linearIndependent_sec2SkewBasis
  have hLog0 : Log 1 = 0 := by simpa only [lieExp_zero] using hLog.self_of_nhds
  have hXX : ∀ α : Fin 1, (X ⟨α.val, by omega⟩)ᵀ * X ⟨α.val + 1, by omega⟩ = 1 :=
    fun α ↦ by fin_cases α; simpa [X, M] using hRR
  have hres_ne : factorGraphResidual Log M g X ≠ 0 := fun h0 ↦ by
    have hval := congrFun h0 (Sum.inr (0, 0)); have h01 : (X 0)ᵀ * X 1 = 1 := hXX 0
    simp [h01, hLog0, g] at hval
  refine ⟨L, r, hinj, hPos, hstep_ne, gaussNewtonLinearObj_eq_min_iff hinj r,
    gaussNewtonStep_eq_neg_pinv_mulVec hinj r, Log, M, X, g, hres_ne, fun row β l ↦ ?_⟩
  have hMX : ∀ α : Fin 2, (M α)ᵀ * X α = 1 := fun α ↦ by fin_cases α <;> simpa [M, X] using hRR
  let e : Fin 3 → Fin 3 → ℝ := fun l ↦ Pi.single l 1
  have hExp := hasFDerivAt_lieExp_zero sec2SkewBasis
  have hid : ∀ l, HasDerivAt (fun t : ℝ ↦ t • e l) (e l) 0 :=
    fun l ↦ by simpa using (hasDerivAt_id (0 : ℝ)).smul_const (e l)
  have h1 : ∀ {A B : Matrix (Fin 3) (Fin 3) ℝ}, Aᵀ * B = 1 → ∀ l : Fin 3,
      ∀ᶠ t in nhds (0 : ℝ), Aᵀ * (B * lieExp sec2SkewBasis (t • Pi.single l 1)) =
        lieExp sec2SkewBasis (t • e l) := fun hAB l ↦
    Filter.Eventually.of_forall fun t ↦ by rw [← Matrix.mul_assoc, hAB, Matrix.one_mul]
  exact hasDerivAt_factorGraphResidual_zero (fun _ ↦ sec2SkewBasis) (fun _ ↦ sec2SkewBasis)
    sec2SkewBasis M X g (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ hExp) (fun _ ↦ hP) (fun _ ↦ hLog)
    (fun _ l t ↦ t • e l) (fun _ l ↦ e l) (fun _ l ↦ zero_smul ℝ _) (fun _ ↦ hid)
    (fun α ↦ h1 (hMX α)) (fun _ ↦ hExp) (fun _ ↦ hP) (fun _ ↦ hLog)
    (fun _ l t ↦ (-t) • e l) (fun _ l t ↦ t • e l) (fun _ l ↦ -e l) (fun _ l ↦ e l)
    (fun _ l ↦ by simp)
    (fun _ l ↦ by simpa [neg_smul] using ((hasDerivAt_id (0 : ℝ)).neg).smul_const (e l))
    (fun α l ↦ Filter.Eventually.of_forall fun t ↦ by
      rw [Matrix.transpose_mul, Matrix.mul_assoc, hXX α, Matrix.mul_one,
        transpose_lieExp_sec2SkewBasis, neg_smul])
    (fun _ l ↦ zero_smul ℝ _) (fun _ ↦ hid) (fun α ↦ h1 (hXX α)) row β l

end NonVacuityWitness

end Papers.arxiv_2606_10289
