module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C G Krishnanunni, Thomas Scott, Tan
   Bui-Thanh, "An optimal control approach for neural network architecture adaptation with a
   posteriori error estimation", arXiv:2607.07637 (v1), https://arxiv.org/abs/2607.07637v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.GoalWeightedResidual
public import PaperLib.Topology.PL.Interval
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Optimal Control Formulation, Function Spaces, and Lagrangian Definitions

Foundational definitions and API lemmas for the continuous-depth ResNet optimal control problem,
piecewise-linear finite element parameter spaces, and Dual Weighted Residual (DWR) Lagrangian.

## Main declarations

* Mesh and activation helpers: `tFirst`, `tLast`, `stepSize`, `compAct`, `inner_matToLin_left`,
  `inner_fderiv_matVec_eq_inner`.
* Discrete and continuous ResNet problems: `discreteHiddenState`, `discreteLoss`, `nnReducedLoss`,
  `gradAtSlot`.
* Parameter and state spaces: `ParamTrueSpace`, `ParamFemSpace`,
  `paramFemSpace_le_paramTrueSpace`, `eqOn_polygonalInterp_of_mem_paramFemSpace`, `StateSpace`,
  `StateVarSpace`, `stateDeriv`.
* DWR Lagrangian and its directional derivative: `lagrangian`, `lagrangian_eq_dwrLagrangian`,
  `dSigmaDxTranspose`, `dSigmaDWTranspose`, `dSigmaDbTranspose`, `lagrangianDeriv`,
  `IsForwardSol`, `IsAdjointSol`.

## Source correspondence

* `main.tex`:
  `\label{res_hid_dis}`, `\label{lag_fem}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_07637

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Mesh Geometry, Component-Wise Activations, and Frobenius Inner Product -/

section MeshGeometry

/-- Initial mesh depth node `t_1` (`t 0`). -/
def tFirst {N : ℕ} (t : Fin (N + 2) → ℝ) : ℝ := t 0

/-- Final mesh depth node `t_T` (`t (Fin.last (N + 1))`). -/
def tLast {N : ℕ} (t : Fin (N + 2) → ℝ) : ℝ := t (Fin.last (N + 1))

/-- Interval width `h_n = t_{n+1} - t_n` for `n : Fin (N + 1)`. -/
def stepSize {N : ℕ} (t : Fin (N + 2) → ℝ) (n : Fin (N + 1)) : ℝ :=
  t n.succ - t n.castSucc

lemma tFirst_def {N : ℕ} (t : Fin (N + 2) → ℝ) : tFirst t = t 0 := by rfl

lemma tLast_def {N : ℕ} (t : Fin (N + 2) → ℝ) : tLast t = t (Fin.last (N + 1)) := by rfl

lemma stepSize_def {N : ℕ} (t : Fin (N + 2) → ℝ) (n : Fin (N + 1)) :
    stepSize t n = t n.succ - t n.castSucc := by rfl

/-- Under strict monotonicity of `t`, every interval step size `stepSize t n` is positive. -/
theorem stepSize_pos {N : ℕ} {t : Fin (N + 2) → ℝ} (ht : StrictMono t)
    (n : Fin (N + 1)) : 0 < stepSize t n :=
  sub_pos.mpr (ht n.castSucc_lt_succ)

/-- Under strict monotonicity of `t`, `tFirst t < tLast t`. -/
theorem tFirst_lt_tLast {N : ℕ} {t : Fin (N + 2) → ℝ} (ht : StrictMono t) :
    tFirst t < tLast t :=
  ht (Fin.lt_def.mpr (Nat.succ_pos _))

/-- Under strict monotonicity of `t`, the sum of interval step sizes equals `tLast t - tFirst t`. -/
theorem sum_stepSize {N : ℕ} (t : Fin (N + 2) → ℝ) :
    ∑ n : Fin (N + 1), stepSize t n = tLast t - tFirst t :=
  Order.sum_sub_apply_of_endpoints id rfl rfl

/-- Endpoint membership `t j ∈ [tFirst t, tLast t]`. -/
theorem mem_Icc_tFirst_tLast_of_strictMono {N : ℕ} {t : Fin (N + 2) → ℝ}
    (ht : StrictMono t) (j : Fin (N + 2)) :
    t j ∈ Icc (tFirst t) (tLast t) :=
  ⟨ht.monotone (Fin.zero_le j), ht.monotone (Fin.le_last j)⟩

/-- Each interval `[t n.castSucc, t n.succ]` is contained in `[tFirst t, tLast t]`. -/
theorem Icc_step_subset_Icc_tFirst_tLast {N : ℕ} {t : Fin (N + 2) → ℝ}
    (ht : StrictMono t) (n : Fin (N + 1)) :
    Icc (t n.castSucc) (t n.succ) ⊆ Icc (tFirst t) (tLast t) :=
  Icc_subset_Icc (mem_Icc_tFirst_tLast_of_strictMono ht n.castSucc).1
    (mem_Icc_tFirst_tLast_of_strictMono ht n.succ).2

end MeshGeometry

section ComponentwiseActivation

/-- Scalar activation `σ : ℝ → ℝ` applied component-wise on `EuclideanSpace ℝ (Fin d)`. -/
def compAct (σ : ℝ → ℝ) {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ σ (v i))

lemma compAct_def (σ : ℝ → ℝ) {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    compAct σ v = WithLp.toLp 2 (fun i ↦ σ (v i)) := by rfl

@[simp]
lemma compAct_apply (σ : ℝ → ℝ) {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    compAct σ v i = σ (v i) := by rfl

/-- Component-wise activation of a continuous scalar map is continuous. -/
theorem continuous_compAct {σ : ℝ → ℝ} (hσ : Continuous σ) {d : ℕ} :
    Continuous (compAct σ (d := d)) := by
  let e : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearMap
  change Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ e (fun i ↦ σ (v i)))
  refine e.continuous.comp ?_
  refine continuous_pi fun i ↦ hσ.comp ?_
  exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous

/-- Component-wise activation of a `C^k` scalar map is `C^k`. -/
theorem contDiff_compAct {k : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ) {d : ℕ} :
    ContDiff ℝ k (compAct σ (d := d)) := by
  let e : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearMap
  change ContDiff ℝ k (fun v : EuclideanSpace ℝ (Fin d) ↦ e (fun i ↦ σ (v i)))
  refine e.contDiff.comp ?_
  refine contDiff_pi.mpr fun i ↦ ?_
  exact hσ.comp (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff

/-- Fréchet derivative of `compAct σ` when `σ` is differentiable at every coordinate. -/
theorem hasFDerivAt_compAct {σ : ℝ → ℝ} {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (hσ : ∀ i : Fin d, DifferentiableAt ℝ σ (v i)) :
    HasFDerivAt (compAct σ)
      (((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearMap).comp
        (ContinuousLinearMap.pi fun i ↦
          (deriv σ (v i)) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))) v := by
  have hpi : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ fun i ↦ σ (w i))
      (ContinuousLinearMap.pi fun i ↦
        (deriv σ (v i)) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) v := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    have hc := (hσ i).hasDerivAt.hasFDerivAt.comp v
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt
    have hL : (ContinuousLinearMap.toSpanSingleton ℝ (deriv σ (v i))).comp
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) =
        (deriv σ (v i)) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := by
      ext w
      simp [mul_comm]
    rwa [hL] at hc
  exact ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearMap).hasFDerivAt.comp v hpi

/-- Adjoint of the Jacobian of `compAct σ` scales each coordinate `i` by `deriv σ (v i)`. -/
theorem adjoint_fderiv_compAct {σ : ℝ → ℝ} {d : ℕ} (v z : EuclideanSpace ℝ (Fin d))
    (hσ : ∀ i : Fin d, DifferentiableAt ℝ σ (v i)) :
    (fderiv ℝ (compAct σ) v).adjoint z = WithLp.toLp 2 (fun i ↦ deriv σ (v i) * z i) := by
  refine ext_inner_left ℝ fun w ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, (hasFDerivAt_compAct v hσ).fderiv]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_pi', smul_apply, EuclideanSpace.proj,
    LinearMap.coe_toContinuousLinearMap', PiLp.proj_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change z i * (deriv σ (v i) * w i) = (deriv σ (v i) * z i) * w i
  ring

end ComponentwiseActivation

section MatrixActions

/-- Continuous linear map wrapper for `Matrix.toEuclideanLin`. -/
def matToCLM {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (Matrix.toEuclideanLin A).toContinuousLinearMap

@[simp]
lemma matToCLM_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    matToCLM A x = Matrix.toEuclideanLin A x := by rfl

/-- Bounded linear map sending a matrix `A` to its matrix-vector product `A *ᵥ x`. -/
def evalMatVecCLM {m n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin m) (Fin n) ℝ →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ Matrix.toEuclideanLin A x
      map_add' := fun A B ↦ by simp [Matrix.toEuclideanLin]
      map_smul' := fun c A ↦ by simp [Matrix.toEuclideanLin] }

@[simp]
lemma evalMatVecCLM_apply {m n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) :
    evalMatVecCLM (m := m) x A = Matrix.toEuclideanLin A x := by rfl

/-- Adjoint identity `⟪A x, z⟫ = ⟪x, Aᵀ z⟫` in `EuclideanSpace`. -/
theorem inner_matToLin_left {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin m)) :
    ⟪Matrix.toEuclideanLin A x, z⟫_ℝ = ⟪x, Matrix.toEuclideanLin Aᵀ z⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Adjoint of `δW ↦ fderiv σVec v (δW x)` against `z` is the rank-one outer product
`vecMulVec ((fderiv σVec v).adjoint z) x` under the canonical matrix Frobenius inner product. -/
theorem inner_fderiv_matVec_eq_inner {m n : ℕ}
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin m))
    (δW : Matrix (Fin m) (Fin n) ℝ) :
    ⟪L (Matrix.toEuclideanLin δW x), z⟫_ℝ =
      ⟪δW, Matrix.vecMulVec (L.adjoint z) x⟫_ℝ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change L.adjoint z i * (δW i j * x j) = δW i j * (L.adjoint z i * x j)
  ring

end MatrixActions

/-! ### 2. Discrete ResNet Problem and Continuous Reduced Objective -/

section ResNetProblem

/-- Single discrete hidden-layer residual step `x_{t+1} = x_t + h_t σ(W_t x_t + b_t)`. -/
def discreteForwardStep {n₁ : ℕ} (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (h : ℝ) (W : Matrix (Fin n₁) (Fin n₁) ℝ) (b x : EuclideanSpace ℝ (Fin n₁)) :
    EuclideanSpace ℝ (Fin n₁) :=
  x + h • σVec (Matrix.toEuclideanLin W x + b)

lemma discreteForwardStep_def {n₁ : ℕ}
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (h : ℝ) (W : Matrix (Fin n₁) (Fin n₁) ℝ) (b x : EuclideanSpace ℝ (Fin n₁)) :
    discreteForwardStep σVec h W b x = x + h • σVec (Matrix.toEuclideanLin W x + b) := by rfl

/-- Hidden-layer trajectory `x_{s;k}^h` for `k : Fin (N + 2)` in the discrete ResNet optimal
control problem (`res_hid_dis`). -/
def discreteHiddenState {N n₀ n₁ : ℕ}
    (σ₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (t : Fin (N + 2) → ℝ)
    (W₀ : Matrix (Fin n₁) (Fin n₀) ℝ) (b₀ : EuclideanSpace ℝ (Fin n₁))
    (W : Fin (N + 1) → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : Fin (N + 1) → EuclideanSpace ℝ (Fin n₁))
    (xIn : EuclideanSpace ℝ (Fin n₀)) : Fin (N + 2) → EuclideanSpace ℝ (Fin n₁) :=
  Fin.induction (σ₁ (Matrix.toEuclideanLin W₀ xIn + b₀))
    (fun k ih ↦ discreteForwardStep σVec (stepSize t k) (W k) (b k) ih)

@[simp]
lemma discreteHiddenState_zero {N n₀ n₁ : ℕ}
    (σ₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (t : Fin (N + 2) → ℝ)
    (W₀ : Matrix (Fin n₁) (Fin n₀) ℝ) (b₀ : EuclideanSpace ℝ (Fin n₁))
    (W : Fin (N + 1) → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : Fin (N + 1) → EuclideanSpace ℝ (Fin n₁))
    (xIn : EuclideanSpace ℝ (Fin n₀)) :
    discreteHiddenState σ₁ σVec t W₀ b₀ W b xIn 0 =
      σ₁ (Matrix.toEuclideanLin W₀ xIn + b₀) := by
  simp [discreteHiddenState]

@[simp]
lemma discreteHiddenState_succ {N n₀ n₁ : ℕ}
    (σ₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (t : Fin (N + 2) → ℝ)
    (W₀ : Matrix (Fin n₁) (Fin n₀) ℝ) (b₀ : EuclideanSpace ℝ (Fin n₁))
    (W : Fin (N + 1) → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : Fin (N + 1) → EuclideanSpace ℝ (Fin n₁))
    (xIn : EuclideanSpace ℝ (Fin n₀)) (k : Fin (N + 1)) :
    discreteHiddenState σ₁ σVec t W₀ b₀ W b xIn k.succ =
      discreteForwardStep σVec (stepSize t k) (W k) (b k)
        (discreteHiddenState σ₁ σVec t W₀ b₀ W b xIn k.castSucc) := by
  simp [discreteHiddenState]

/-- Reduced objective `Jtilde(y) = (1 / S) ∑ s, J_s (σ_{T+1}(W_T y_s + b_T))`
(`stat_final_assumption`). -/
def nnReducedLoss {S n₁ nOut : ℕ}
    (loss : Fin S → EuclideanSpace ℝ (Fin nOut) → ℝ)
    (σOut : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut))
    (WT : Matrix (Fin nOut) (Fin n₁) ℝ) (bT : EuclideanSpace ℝ (Fin nOut))
    (y : Fin S → EuclideanSpace ℝ (Fin n₁)) : ℝ :=
  (1 / (S : ℝ)) * ∑ s : Fin S, loss s (σOut (Matrix.toEuclideanLin WT (y s) + bT))

lemma nnReducedLoss_def {S n₁ nOut : ℕ}
    (loss : Fin S → EuclideanSpace ℝ (Fin nOut) → ℝ)
    (σOut : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut))
    (WT : Matrix (Fin nOut) (Fin n₁) ℝ) (bT : EuclideanSpace ℝ (Fin nOut))
    (y : Fin S → EuclideanSpace ℝ (Fin n₁)) :
    nnReducedLoss loss σOut WT bT y =
      (1 / (S : ℝ)) * ∑ s : Fin S, loss s (σOut (Matrix.toEuclideanLin WT (y s) + bT)) := by rfl

/-- `nnReducedLoss` is `C^k` when `loss s` and `σOut` are `C^k`. -/
theorem contDiff_nnReducedLoss {k : WithTop ℕ∞} {S n₁ nOut : ℕ}
    {loss : Fin S → EuclideanSpace ℝ (Fin nOut) → ℝ}
    {σOut : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut)}
    (hloss : ∀ s, ContDiff ℝ k (loss s)) (hσOut : ContDiff ℝ k σOut)
    (WT : Matrix (Fin nOut) (Fin n₁) ℝ) (bT : EuclideanSpace ℝ (Fin nOut)) :
    ContDiff ℝ k (nnReducedLoss loss σOut WT bT) := by
  have hterm : ∀ s : Fin S, ContDiff ℝ k
      (fun y : Fin S → EuclideanSpace ℝ (Fin n₁) ↦
        loss s (σOut (Matrix.toEuclideanLin WT (y s) + bT))) := fun s ↦ by
    let p := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin S ↦ EuclideanSpace ℝ (Fin n₁)) s
    have haff : ContDiff ℝ k (fun y : Fin S → EuclideanSpace ℝ (Fin n₁) ↦
        Matrix.toEuclideanLin WT (y s) + bT) := by
      have heq : (fun y : Fin S → EuclideanSpace ℝ (Fin n₁) ↦
          Matrix.toEuclideanLin WT (y s) + bT) =
          fun y ↦ ((matToCLM WT).comp p) y + bT := by
        ext y i
        simp [p]
      rw [heq]
      exact ((matToCLM WT).comp p).contDiff.add contDiff_const
    exact (hloss s).comp (hσOut.comp haff)
  rw [show nnReducedLoss loss σOut WT bT = fun y ↦ (1 / (S : ℝ)) * ∑ s : Fin S,
    loss s (σOut (Matrix.toEuclideanLin WT (y s) + bT)) from
    funext (nnReducedLoss_def loss σOut WT bT)]
  exact contDiff_const.mul (ContDiff.sum fun s _ ↦ hterm s)

/-- Discrete ResNet empirical loss (`res_hid_dis`). -/
def discreteLoss {N S n₀ n₁ nOut : ℕ}
    (loss : Fin S → EuclideanSpace ℝ (Fin nOut) → ℝ)
    (σ₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (σOut : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut))
    (t : Fin (N + 2) → ℝ)
    (W₀ : Matrix (Fin n₁) (Fin n₀) ℝ) (b₀ : EuclideanSpace ℝ (Fin n₁))
    (W : Fin (N + 1) → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : Fin (N + 1) → EuclideanSpace ℝ (Fin n₁))
    (WT : Matrix (Fin nOut) (Fin n₁) ℝ) (bT : EuclideanSpace ℝ (Fin nOut))
    (xIn : Fin S → EuclideanSpace ℝ (Fin n₀)) : ℝ :=
  nnReducedLoss loss σOut WT bT fun s ↦
    discreteHiddenState σ₁ σVec t W₀ b₀ W b (xIn s) (Fin.last (N + 1))

lemma discreteLoss_def {N S n₀ n₁ nOut : ℕ}
    (loss : Fin S → EuclideanSpace ℝ (Fin nOut) → ℝ)
    (σ₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (σOut : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut))
    (t : Fin (N + 2) → ℝ)
    (W₀ : Matrix (Fin n₁) (Fin n₀) ℝ) (b₀ : EuclideanSpace ℝ (Fin n₁))
    (W : Fin (N + 1) → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : Fin (N + 1) → EuclideanSpace ℝ (Fin n₁))
    (WT : Matrix (Fin nOut) (Fin n₁) ℝ) (bT : EuclideanSpace ℝ (Fin nOut))
    (xIn : Fin S → EuclideanSpace ℝ (Fin n₀)) :
    discreteLoss loss σ₁ σVec σOut t W₀ b₀ W b WT bT xIn =
      nnReducedLoss loss σOut WT bT fun s ↦
        discreteHiddenState σ₁ σVec t W₀ b₀ W b (xIn s) (Fin.last (N + 1)) := by rfl

/-- Partial gradient `∇_s \tilde{\mathcal{J}}(y) ∈ EuclideanSpace ℝ (Fin n₁)` via Riesz
representation of the Fréchet derivative in coordinate `s`. -/
def gradAtSlot {S n₁ : ℕ} (s : Fin S)
    (Jtilde : (Fin S → EuclideanSpace ℝ (Fin n₁)) → ℝ)
    (y : Fin S → EuclideanSpace ℝ (Fin n₁)) : EuclideanSpace ℝ (Fin n₁) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n₁))).symm
    ((fderiv ℝ Jtilde y).comp (ContinuousLinearMap.single ℝ (fun _ ↦ EuclideanSpace ℝ (Fin n₁)) s))

lemma gradAtSlot_def {S n₁ : ℕ} (s : Fin S)
    (Jtilde : (Fin S → EuclideanSpace ℝ (Fin n₁)) → ℝ)
    (y : Fin S → EuclideanSpace ℝ (Fin n₁)) :
    gradAtSlot s Jtilde y =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n₁))).symm
        ((fderiv ℝ Jtilde y).comp
          (ContinuousLinearMap.single ℝ (fun _ ↦ EuclideanSpace ℝ (Fin n₁)) s)) := by rfl

/-- Inner product against `gradAtSlot s Jtilde y` evaluates the directional derivative in slot `s`.
-/
theorem inner_gradAtSlot_eq_fderiv_single {S n₁ : ℕ} (s : Fin S)
    (Jtilde : (Fin S → EuclideanSpace ℝ (Fin n₁)) → ℝ)
    (y : Fin S → EuclideanSpace ℝ (Fin n₁)) (v : EuclideanSpace ℝ (Fin n₁)) :
    ⟪gradAtSlot s Jtilde y, v⟫_ℝ = fderiv ℝ Jtilde y (Pi.single s v) := by
  simp [gradAtSlot_def, InnerProductSpace.toDual_symm_apply]

/-- Sum of partial gradients matches the full Fréchet derivative of `Jtilde`. -/
theorem sum_inner_gradAtSlot_eq_fderiv {S n₁ : ℕ}
    (Jtilde : (Fin S → EuclideanSpace ℝ (Fin n₁)) → ℝ)
    (y η : Fin S → EuclideanSpace ℝ (Fin n₁)) :
    ∑ s : Fin S, ⟪gradAtSlot s Jtilde y, η s⟫_ℝ = fderiv ℝ Jtilde y η := by
  simp_rw [inner_gradAtSlot_eq_fderiv_single, ← map_sum]
  congr 1
  exact Finset.univ_sum_single η

/-- `gradAtSlot s Jtilde` is continuous when `Jtilde` is `C^1`. -/
theorem continuous_gradAtSlot {S n₁ : ℕ} (s : Fin S)
    {Jtilde : (Fin S → EuclideanSpace ℝ (Fin n₁)) → ℝ} (hJ : ContDiff ℝ 1 Jtilde) :
    Continuous (gradAtSlot s Jtilde) := by
  rw [show gradAtSlot s Jtilde = fun y ↦
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n₁))).symm
      ((fderiv ℝ Jtilde y).comp
        (ContinuousLinearMap.single ℝ (fun _ ↦ EuclideanSpace ℝ (Fin n₁)) s)) from rfl]
  refine (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n₁))).symm.continuous.comp ?_
  have hf : Continuous (fderiv ℝ Jtilde) := hJ.continuous_fderiv (by simp)
  exact (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n₁))
    (Fin S → EuclideanSpace ℝ (Fin n₁)) ℝ).flip
      (ContinuousLinearMap.single ℝ (fun _ ↦ EuclideanSpace ℝ (Fin n₁)) s) |>.continuous.comp hf

end ResNetProblem

/-! ### 3. True Space, Finite Element Space, and State Spaces -/

section FunctionSpaces

/-- Continuous-parameter space `U` (`true_space`): functions continuous on `[t₁, t_T]` and `C²`
on every open interval `I_n = (t_n, t_{n+1})`. -/
def ParamTrueSpace {N : ℕ} (t : Fin (N + 2) → ℝ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] : Submodule ℝ (ℝ → E) where
  carrier :=
    { f : ℝ → E |
      ContinuousOn f (Icc (tFirst t) (tLast t)) ∧
      ∀ n : Fin (N + 1), ContDiffOn ℝ 2 f (Ioo (t n.castSucc) (t n.succ)) }
  add_mem' := by
    rintro f g ⟨hfC, hfD⟩ ⟨hgC, hgD⟩
    exact ⟨hfC.add hgC, fun n ↦ (hfD n).add (hgD n)⟩
  zero_mem' := ⟨continuousOn_const, fun _ ↦ contDiffOn_const⟩
  smul_mem' := by
    rintro c f ⟨hfC, hfD⟩
    exact ⟨hfC.const_smul c, fun n ↦ (hfD n).const_smul c⟩

lemma mem_paramTrueSpace_iff {N : ℕ} {t : Fin (N + 2) → ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} :
    f ∈ ParamTrueSpace t E ↔
      ContinuousOn f (Icc (tFirst t) (tLast t)) ∧
      ∀ n : Fin (N + 1), ContDiffOn ℝ 2 f (Ioo (t n.castSucc) (t n.succ)) := by rfl

/-- Piecewise-linear finite element space `U_h` (`fem_space`): functions continuous on `[t₁, t_T]`
that agree with an affine map on every open interval `I_n = (t_n, t_{n+1})`. -/
def ParamFemSpace {N : ℕ} (t : Fin (N + 2) → ℝ) (E : Type*)
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] : Submodule ℝ (ℝ → E) where
  carrier :=
    { f : ℝ → E |
      ContinuousOn f (Icc (tFirst t) (tLast t)) ∧
      ∀ n : Fin (N + 1), ∃ A : ℝ →ᵃ[ℝ] E, EqOn f A (Ioo (t n.castSucc) (t n.succ)) }
  add_mem' := by
    rintro f g ⟨hfC, hfA⟩ ⟨hgC, hgA⟩
    refine ⟨hfC.add hgC, fun n ↦ ?_⟩
    obtain ⟨A, hA⟩ := hfA n
    obtain ⟨B, hB⟩ := hgA n
    exact ⟨A + B, fun r hr ↦ by simp [hA hr, hB hr]⟩
  zero_mem' := ⟨continuousOn_const, fun _ ↦ ⟨0, fun _ _ ↦ rfl⟩⟩
  smul_mem' := by
    rintro c f ⟨hfC, hfA⟩
    refine ⟨hfC.const_smul c, fun n ↦ ?_⟩
    obtain ⟨A, hA⟩ := hfA n
    exact ⟨c • A, fun r hr ↦ by simp [hA hr]⟩

lemma mem_paramFemSpace_iff {N : ℕ} {t : Fin (N + 2) → ℝ} {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] {f : ℝ → E} :
    f ∈ ParamFemSpace t E ↔
      ContinuousOn f (Icc (tFirst t) (tLast t)) ∧
      ∀ n : Fin (N + 1), ∃ A : ℝ →ᵃ[ℝ] E, EqOn f A (Ioo (t n.castSucc) (t n.succ)) := by rfl

/-- Every affine map `ℝ →ᵃ[ℝ] E` into a normed space is `C^2` on every set. -/
private lemma contDiffOn_affineMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℝ →ᵃ[ℝ] E) (s : Set ℝ) : ContDiffOn ℝ 2 A s := by
  have hEq : (A : ℝ → E) = fun r ↦ A 0 + r • (A 1 - A 0) := by
    ext r
    have h := A.apply_lineMap (0 : ℝ) (1 : ℝ) r
    simp only [AffineMap.lineMap_apply_module, smul_eq_mul, mul_zero, zero_add, mul_one] at h
    rw [h, smul_sub, sub_smul, one_smul]
    abel
  rw [hEq]
  exact (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn

/-- Inclusion `(U)_h ⊆ U` (`fem_space ⊆ true_space`). -/
theorem paramFemSpace_le_paramTrueSpace {N : ℕ} (t : Fin (N + 2) → ℝ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ParamFemSpace t E ≤ ParamTrueSpace t E := by
  rintro f ⟨hfC, hfA⟩
  refine ⟨hfC, fun n ↦ ?_⟩
  obtain ⟨A, hA⟩ := hfA n
  exact (contDiffOn_affineMap A _).congr hA

/-- Any polygonal interpolant `TauCeti.polygonalInterp t v` belongs to `ParamFemSpace t E`. -/
theorem polygonalInterp_mem_paramFemSpace {N : ℕ} {t : Fin (N + 2) → ℝ}
    (ht : StrictMono t) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : Fin (N + 2) → E) :
    TauCeti.polygonalInterp t v ∈ ParamFemSpace t E := by
  refine ⟨(TauCeti.continuous_polygonalInterp ht v).continuousOn, fun n ↦ ?_⟩
  refine ⟨(TauCeti.secantAffineMap t v n).toAffineMap, fun r hr ↦ ?_⟩
  exact TauCeti.polygonalInterp_eq_secantAffineMap ht v n (Ioo_subset_Icc_self hr)

/-- Nodal representation (`rep`): every `f ∈ ParamFemSpace t E` agrees on `[t₁, t_T]` with
`TauCeti.polygonalInterp t (fun j ↦ f (t j))`. -/
theorem eqOn_polygonalInterp_of_mem_paramFemSpace {N : ℕ} {t : Fin (N + 2) → ℝ}
    (ht : StrictMono t) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : f ∈ ParamFemSpace t E) :
    EqOn f (TauCeti.polygonalInterp t (fun j ↦ f (t j))) (Icc (tFirst t) (tLast t)) := by
  have hsub : Order.IsStrictIntervalSubdivision t (tFirst t) (tLast t) :=
    Order.isStrictIntervalSubdivision_iff.mpr ⟨ht, rfl, rfl⟩
  intro r hr
  rw [← hsub.isIntervalSubdivision.iUnion_Icc_castSucc_succ (Nat.succ_pos N)] at hr
  obtain ⟨n, hn⟩ := mem_iUnion.mp hr
  obtain ⟨A, hA_ioo⟩ := hf.2 n
  have hlt : t n.castSucc < t n.succ := ht n.castSucc_lt_succ
  have hA_cont : Continuous (A : ℝ → E) :=
    continuousOn_univ.mp (contDiffOn_affineMap A univ).continuousOn
  have hf_cell : ContinuousOn f (Icc (t n.castSucc) (t n.succ)) :=
    hf.1.mono (Icc_step_subset_Icc_tFirst_tLast ht n)
  have hA_icc : EqOn f A (Icc (t n.castSucc) (t n.succ)) := by
    have hcl : Icc (t n.castSucc) (t n.succ) ⊆ closure (Ioo (t n.castSucc) (t n.succ)) := by
      rw [closure_Ioo hlt.ne]
    exact hA_ioo.of_subset_closure hf_cell hA_cont.continuousOn Ioo_subset_Icc_self hcl
  have h_left : A (t n.castSucc) = f (t n.castSucc) :=
    (hA_icc (left_mem_Icc.mpr hlt.le)).symm
  have h_right : A (t n.succ) = f (t n.succ) :=
    (hA_icc (right_mem_Icc.mpr hlt.le)).symm
  have hA_sec : ∀ u : ℝ, A u = TauCeti.secantAffineMap t (fun j ↦ f (t j)) n u := by
    intro u
    have hne : t n.succ - t n.castSucc ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have htheta : u = AffineMap.lineMap (t n.castSucc) (t n.succ)
        ((u - t n.castSucc) / (t n.succ - t n.castSucc)) := by
      simp only [AffineMap.lineMap_apply_module, smul_eq_mul]
      field_simp [hne]
      ring
    conv_lhs => rw [htheta, A.apply_lineMap, h_left, h_right]
    conv_rhs => rw [htheta, TauCeti.secantAffineMap_apply_lineMap (fun j ↦ f (t j)) hlt]
  rw [hA_icc hn, hA_sec r, TauCeti.polygonalInterp_eq_secantAffineMap ht _ n hn]

/-- Explicit convex-combination nodal representation (`rep`) on each cell `[t_n, t_{n+1}]`:
for `f ∈ ParamFemSpace t E` and `r ∈ [t_n, t_{n+1}]`,
`f r = (1 - (r - t_n) / h_n) • f t_n + ((r - t_n) / h_n) • f t_{n+1}`. -/
theorem mem_paramFemSpace_eq_convexComb {N : ℕ} {t : Fin (N + 2) → ℝ} (ht : StrictMono t)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : f ∈ ParamFemSpace t E) (n : Fin (N + 1))
    {r : ℝ} (hr : r ∈ Icc (t n.castSucc) (t n.succ)) :
    f r = (1 - (r - t n.castSucc) / stepSize t n) • f (t n.castSucc) +
      ((r - t n.castSucc) / stepSize t n) • f (t n.succ) := by
  have hr_all : r ∈ Icc (tFirst t) (tLast t) := Icc_step_subset_Icc_tFirst_tLast ht n hr
  rw [eqOn_polygonalInterp_of_mem_paramFemSpace ht hf hr_all,
    TauCeti.polygonalInterp_eq_secantAffineMap ht _ n hr, TauCeti.secantAffineMap_apply,
    stepSize_def, div_eq_mul_inv, mul_comm (r - t n.castSucc), sub_smul, one_smul, smul_sub]
  abel

/-- Space of `C^1([t₁, t_T])` state and adjoint trajectories (`StateSpace`). -/
def StateSpace {N : ℕ} (t : Fin (N + 2) → ℝ) (n₁ : ℕ) :
    Submodule ℝ (ℝ → EuclideanSpace ℝ (Fin n₁)) where
  carrier := { x | ContDiffOn ℝ 1 x (Icc (tFirst t) (tLast t)) }
  add_mem' hx hy := hx.add hy
  zero_mem' := contDiffOn_const
  smul_mem' c _ hx := hx.const_smul c

@[simp]
lemma mem_stateSpace_iff {N : ℕ} {t : Fin (N + 2) → ℝ} {n₁ : ℕ}
    {x : ℝ → EuclideanSpace ℝ (Fin n₁)} :
    x ∈ StateSpace t n₁ ↔ ContDiffOn ℝ 1 x (Icc (tFirst t) (tLast t)) := by rfl

/-- Subspace of state variations vanishing at the initial depth `t₁` (`e_{x_s}(t₁) = 0`). -/
def StateVarSpace {N : ℕ} (t : Fin (N + 2) → ℝ) (n₁ : ℕ) :
    Submodule ℝ (ℝ → EuclideanSpace ℝ (Fin n₁)) where
  carrier := { e | e ∈ StateSpace t n₁ ∧ e (tFirst t) = 0 }
  add_mem' hx hy := ⟨(StateSpace t n₁).add_mem hx.1 hy.1, by simp [hx.2, hy.2]⟩
  zero_mem' := ⟨(StateSpace t n₁).zero_mem, rfl⟩
  smul_mem' c _ hx := ⟨(StateSpace t n₁).smul_mem c hx.1, by simp [hx.2]⟩

@[simp]
lemma mem_stateVarSpace_iff {N : ℕ} {t : Fin (N + 2) → ℝ} {n₁ : ℕ}
    {e : ℝ → EuclideanSpace ℝ (Fin n₁)} :
    e ∈ StateVarSpace t n₁ ↔
      ContDiffOn ℝ 1 e (Icc (tFirst t) (tLast t)) ∧ e (tFirst t) = 0 := by rfl

/-- Derivative within `[tFirst t, tLast t]` used for `C^1([t₁, t_T])` states and adjoints,
avoiding two-sided derivative artifacts at the endpoints `t₁, t_T`. -/
def stateDeriv {N : ℕ} (t : Fin (N + 2) → ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) (r : ℝ) : E :=
  derivWithin f (Icc (tFirst t) (tLast t)) r

lemma stateDeriv_def {N : ℕ} (t : Fin (N + 2) → ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) (r : ℝ) :
    stateDeriv t f r = derivWithin f (Icc (tFirst t) (tLast t)) r := by rfl

/-- Any `x ∈ StateSpace t n₁` has `HasDerivWithinAt x (stateDeriv t x r) [t₁, t_T] r`
for all `r ∈ [t₁, t_T]`. -/
theorem hasDerivWithinAt_stateDeriv {N n₁ : ℕ} {t : Fin (N + 2) → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n₁)} (hx : x ∈ StateSpace t n₁)
    {r : ℝ} (hr : r ∈ Icc (tFirst t) (tLast t)) :
    HasDerivWithinAt x (stateDeriv t x r) (Icc (tFirst t) (tLast t)) r :=
  ((hx.differentiableOn (by simp) r hr).hasFDerivWithinAt).hasDerivWithinAt

/-- On the open interval `(t₁, t_T)`, `x ∈ StateSpace t n₁` has a two-sided derivative
`HasDerivAt x (stateDeriv t x r) r`. -/
theorem hasDerivAt_stateDeriv {N n₁ : ℕ} {t : Fin (N + 2) → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n₁)} (hx : x ∈ StateSpace t n₁)
    {r : ℝ} (hr : r ∈ Ioo (tFirst t) (tLast t)) :
    HasDerivAt x (stateDeriv t x r) r :=
  (hasDerivWithinAt_stateDeriv hx (Ioo_subset_Icc_self hr)).hasDerivAt
    (Icc_mem_nhds hr.1 hr.2)

/-- `stateDeriv t x` is continuous on `[t₁, t_T]` for `x ∈ StateSpace t n₁`. -/
theorem continuousOn_stateDeriv {N n₁ : ℕ} {t : Fin (N + 2) → ℝ}
    (ht : StrictMono t) {x : ℝ → EuclideanSpace ℝ (Fin n₁)} (hx : x ∈ StateSpace t n₁) :
    ContinuousOn (stateDeriv t x) (Icc (tFirst t) (tLast t)) := by
  have hud : UniqueDiffOn ℝ (Icc (tFirst t) (tLast t)) :=
    uniqueDiffOn_Icc (tFirst_lt_tLast ht)
  have hfd : ContinuousOn (fun r ↦ fderivWithin ℝ x (Icc (tFirst t) (tLast t)) r)
      (Icc (tFirst t) (tLast t)) :=
    hx.continuousOn_fderivWithin hud (by simp)
  have happ : Continuous (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n₁) ↦ L 1) :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n₁)) 1).continuous
  refine (happ.comp_continuousOn hfd).congr fun r hr ↦ ?_
  have hL : fderivWithin ℝ x (Icc (tFirst t) (tLast t)) r =
      (1 : ℝ →L[ℝ] ℝ).smulRight (stateDeriv t x r) :=
    (hasDerivWithinAt_stateDeriv hx hr).hasFDerivWithinAt.fderivWithin (hud r hr)
  have hL1 : fderivWithin ℝ x (Icc (tFirst t) (tLast t)) r 1 = stateDeriv t x r := by
    simpa using congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n₁) ↦ L 1) hL
  exact hL1.symm

/-- `stateDeriv t (x + y) r = stateDeriv t x r + stateDeriv t y r` on `[t₁, t_T]`. -/
theorem stateDeriv_add {N n₁ : ℕ} {t : Fin (N + 2) → ℝ} (ht : StrictMono t)
    {x y : ℝ → EuclideanSpace ℝ (Fin n₁)} (hx : x ∈ StateSpace t n₁) (hy : y ∈ StateSpace t n₁)
    {r : ℝ} (hr : r ∈ Icc (tFirst t) (tLast t)) :
    stateDeriv t (x + y) r = stateDeriv t x r + stateDeriv t y r := by
  have hd : HasDerivWithinAt (x + y) (stateDeriv t x r + stateDeriv t y r)
      (Icc (tFirst t) (tLast t)) r :=
    (hasDerivWithinAt_stateDeriv hx hr).add (hasDerivWithinAt_stateDeriv hy hr)
  exact hd.derivWithin (uniqueDiffOn_Icc (tFirst_lt_tLast ht) r hr)

/-- `stateDeriv t (c • x) r = c • stateDeriv t x r` on `[t₁, t_T]`. -/
theorem stateDeriv_smul {N n₁ : ℕ} {t : Fin (N + 2) → ℝ} (ht : StrictMono t)
    (c : ℝ) {x : ℝ → EuclideanSpace ℝ (Fin n₁)} (hx : x ∈ StateSpace t n₁)
    {r : ℝ} (hr : r ∈ Icc (tFirst t) (tLast t)) :
    stateDeriv t (c • x) r = c • stateDeriv t x r := by
  have hd : HasDerivWithinAt (c • x) (c • stateDeriv t x r)
      (Icc (tFirst t) (tLast t)) r :=
    (hasDerivWithinAt_stateDeriv hx hr).const_smul c
  exact hd.derivWithin (uniqueDiffOn_Icc (tFirst_lt_tLast ht) r hr)

/-- For globally `C^1` maps, `stateDeriv t f r = deriv f r` on `[t₁, t_T]`. -/
theorem stateDeriv_eq_deriv_of_contDiff {N n₁ : ℕ} {t : Fin (N + 2) → ℝ} (ht : StrictMono t)
    {f : ℝ → EuclideanSpace ℝ (Fin n₁)} (hf : ContDiff ℝ 1 f)
    {r : ℝ} (hr : r ∈ Icc (tFirst t) (tLast t)) :
    stateDeriv t f r = deriv f r :=
  ((hf.differentiable (by simp) r).hasDerivAt.hasDerivWithinAt).derivWithin
    (uniqueDiffOn_Icc (tFirst_lt_tLast ht) r hr)

end FunctionSpaces

/-! ### 4. DWR Lagrangian, Adjoint Jacobians, and Directional Derivative -/

section Lagrangian

/-- Residual integral in the DWR Lagrangian (`lag_true` / `lag_fem`). -/
def odeResidual {N S n₁ : ℕ} (t : Fin (N + 2) → ℝ)
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (u : (Fin S → ℝ → EuclideanSpace ℝ (Fin n₁)) ×
      (ℝ → Matrix (Fin n₁) (Fin n₁) ℝ) × (ℝ → EuclideanSpace ℝ (Fin n₁)))
    (z : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁)) : ℝ :=
  ∑ s : Fin S, ∫ r in tFirst t..tLast t,
    ⟪stateDeriv t (u.1 s) r - σVec (Matrix.toEuclideanLin (u.2.1 r) (u.1 s r) + u.2.2 r),
      z s r⟫_ℝ

lemma odeResidual_def {N S n₁ : ℕ} (t : Fin (N + 2) → ℝ)
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (u : (Fin S → ℝ → EuclideanSpace ℝ (Fin n₁)) ×
      (ℝ → Matrix (Fin n₁) (Fin n₁) ℝ) × (ℝ → EuclideanSpace ℝ (Fin n₁)))
    (z : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁)) :
    odeResidual t σVec u z =
      ∑ s : Fin S, ∫ r in tFirst t..tLast t,
        ⟪stateDeriv t (u.1 s) r - σVec (Matrix.toEuclideanLin (u.2.1 r) (u.1 s r) + u.2.2 r),
          z s r⟫_ℝ := by rfl

/-- Optimal control DWR Lagrangian (`lag_true` / `lag_fem`):
`L(x, W, b, z) = Jtilde({x_s(t_T)}) + ∑ s, ∫ t_1..t_T ⟨x'_s(t) - σ(W(t) x_s(t) + b(t)), z_s(t)⟩ dt`.
-/
def lagrangian {N S n₁ : ℕ} (t : Fin (N + 2) → ℝ)
    (Jtilde : (Fin S → EuclideanSpace ℝ (Fin n₁)) → ℝ)
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (x : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁))
    (W : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin n₁))
    (z : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁)) : ℝ :=
  Jtilde (fun s ↦ x s (tLast t)) +
    ∑ s : Fin S, ∫ r in tFirst t..tLast t,
      ⟪stateDeriv t (x s) r - σVec (Matrix.toEuclideanLin (W r) (x s r) + b r), z s r⟫_ℝ

lemma lagrangian_def {N S n₁ : ℕ} (t : Fin (N + 2) → ℝ)
    (Jtilde : (Fin S → EuclideanSpace ℝ (Fin n₁)) → ℝ)
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (x : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁))
    (W : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin n₁))
    (z : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁)) :
    lagrangian t Jtilde σVec x W b z =
      Jtilde (fun s ↦ x s (tLast t)) +
        ∑ s : Fin S, ∫ r in tFirst t..tLast t,
          ⟪stateDeriv t (x s) r - σVec (Matrix.toEuclideanLin (W r) (x s r) + b r), z s r⟫_ℝ := by
  rfl

/-- `lagrangian` coincides with `ContinuousLinearMap.dwrLagrangian`. -/
theorem lagrangian_eq_dwrLagrangian {N S n₁ : ℕ} (t : Fin (N + 2) → ℝ)
    (Jtilde : (Fin S → EuclideanSpace ℝ (Fin n₁)) → ℝ)
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (x : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁))
    (W : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin n₁))
    (z : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁)) :
    lagrangian t Jtilde σVec x W b z =
      ContinuousLinearMap.dwrLagrangian
        (fun p ↦ Jtilde (fun s ↦ p.1 s (tLast t)))
        (odeResidual t σVec) (x, W, b) z := by
  rw [lagrangian_def, ContinuousLinearMap.dwrLagrangian_def, odeResidual_def]

/-- Adjoint state Jacobian action `[∂σ(Wx + b)/∂x]ᵀ z`. -/
def dSigmaDxTranspose {n₁ : ℕ}
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (W : Matrix (Fin n₁) (Fin n₁) ℝ)
    (x b z : EuclideanSpace ℝ (Fin n₁)) : EuclideanSpace ℝ (Fin n₁) :=
  Matrix.toEuclideanLin Wᵀ ((fderiv ℝ σVec (Matrix.toEuclideanLin W x + b)).adjoint z)

lemma dSigmaDxTranspose_def {n₁ : ℕ}
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (W : Matrix (Fin n₁) (Fin n₁) ℝ)
    (x b z : EuclideanSpace ℝ (Fin n₁)) :
    dSigmaDxTranspose σVec W x b z =
      Matrix.toEuclideanLin Wᵀ ((fderiv ℝ σVec (Matrix.toEuclideanLin W x + b)).adjoint z) := by
  rfl

/-- Component-wise activation specialization of `dSigmaDxTranspose`. -/
theorem dSigmaDxTranspose_compAct {n₁ : ℕ} {σ : ℝ → ℝ}
    (W : Matrix (Fin n₁) (Fin n₁) ℝ) (x b z : EuclideanSpace ℝ (Fin n₁))
    (hσ : ∀ i : Fin n₁, DifferentiableAt ℝ σ ((Matrix.toEuclideanLin W x + b) i)) :
    dSigmaDxTranspose (compAct σ) W x b z =
      Matrix.toEuclideanLin Wᵀ
        (WithLp.toLp 2 (fun i ↦ deriv σ ((Matrix.toEuclideanLin W x + b) i) * z i)) := by
  rw [dSigmaDxTranspose_def, adjoint_fderiv_compAct _ z hσ]

/-- Adjoint weight Jacobian action `[∂σ(Wx + b)/∂W]ᵀ z` in `Matrix (Fin n₁) (Fin n₁) ℝ`. -/
def dSigmaDWTranspose {n₁ : ℕ}
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (W : Matrix (Fin n₁) (Fin n₁) ℝ)
    (x b z : EuclideanSpace ℝ (Fin n₁)) : Matrix (Fin n₁) (Fin n₁) ℝ :=
  Matrix.vecMulVec ((fderiv ℝ σVec (Matrix.toEuclideanLin W x + b)).adjoint z) x

lemma dSigmaDWTranspose_def {n₁ : ℕ}
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (W : Matrix (Fin n₁) (Fin n₁) ℝ)
    (x b z : EuclideanSpace ℝ (Fin n₁)) :
    dSigmaDWTranspose σVec W x b z =
      Matrix.vecMulVec ((fderiv ℝ σVec (Matrix.toEuclideanLin W x + b)).adjoint z) x := by rfl

/-- Component-wise activation specialization of `dSigmaDWTranspose`. -/
theorem dSigmaDWTranspose_compAct {n₁ : ℕ} {σ : ℝ → ℝ}
    (W : Matrix (Fin n₁) (Fin n₁) ℝ) (x b z : EuclideanSpace ℝ (Fin n₁))
    (hσ : ∀ i : Fin n₁, DifferentiableAt ℝ σ ((Matrix.toEuclideanLin W x + b) i)) :
    dSigmaDWTranspose (compAct σ) W x b z =
      Matrix.vecMulVec
        (WithLp.toLp 2 (fun i ↦ deriv σ ((Matrix.toEuclideanLin W x + b) i) * z i)) x := by
  rw [dSigmaDWTranspose_def, adjoint_fderiv_compAct _ z hσ]

/-- Adjoint bias Jacobian action `[∂σ(Wx + b)/∂b]ᵀ z`. -/
def dSigmaDbTranspose {n₁ : ℕ}
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (W : Matrix (Fin n₁) (Fin n₁) ℝ)
    (x b z : EuclideanSpace ℝ (Fin n₁)) : EuclideanSpace ℝ (Fin n₁) :=
  (fderiv ℝ σVec (Matrix.toEuclideanLin W x + b)).adjoint z

lemma dSigmaDbTranspose_def {n₁ : ℕ}
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (W : Matrix (Fin n₁) (Fin n₁) ℝ)
    (x b z : EuclideanSpace ℝ (Fin n₁)) :
    dSigmaDbTranspose σVec W x b z =
      (fderiv ℝ σVec (Matrix.toEuclideanLin W x + b)).adjoint z := by rfl

/-- Component-wise activation specialization of `dSigmaDbTranspose`. -/
theorem dSigmaDbTranspose_compAct {n₁ : ℕ} {σ : ℝ → ℝ}
    (W : Matrix (Fin n₁) (Fin n₁) ℝ) (x b z : EuclideanSpace ℝ (Fin n₁))
    (hσ : ∀ i : Fin n₁, DifferentiableAt ℝ σ ((Matrix.toEuclideanLin W x + b) i)) :
    dSigmaDbTranspose (compAct σ) W x b z =
      WithLp.toLp 2 (fun i ↦ deriv σ ((Matrix.toEuclideanLin W x + b) i) * z i) := by
  rw [dSigmaDbTranspose_def, adjoint_fderiv_compAct _ z hσ]

/-- Directional derivative `L'(x, W, b, z; e_x, e_W, e_b, e_z)` of the DWR Lagrangian. -/
def lagrangianDeriv {N S n₁ : ℕ} (t : Fin (N + 2) → ℝ)
    (Jtilde : (Fin S → EuclideanSpace ℝ (Fin n₁)) → ℝ)
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (x : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁))
    (W : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin n₁))
    (z : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁))
    (ex : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁))
    (eW : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ)
    (eb : ℝ → EuclideanSpace ℝ (Fin n₁))
    (ez : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁)) : ℝ :=
  (∑ s : Fin S, ⟪gradAtSlot s Jtilde (fun s' ↦ x s' (tLast t)), ex s (tLast t)⟫_ℝ) +
    ∑ s : Fin S, ∫ r in tFirst t..tLast t,
      (⟪stateDeriv t (ex s) r, z s r⟫_ℝ -
        ⟪ex s r, dSigmaDxTranspose σVec (W r) (x s r) (b r) (z s r)⟫_ℝ -
        ⟪eW r, dSigmaDWTranspose σVec (W r) (x s r) (b r) (z s r)⟫_ℝ -
        ⟪eb r, dSigmaDbTranspose σVec (W r) (x s r) (b r) (z s r)⟫_ℝ +
        ⟪stateDeriv t (x s) r - σVec (Matrix.toEuclideanLin (W r) (x s r) + b r), ez s r⟫_ℝ)

lemma lagrangianDeriv_def {N S n₁ : ℕ} (t : Fin (N + 2) → ℝ)
    (Jtilde : (Fin S → EuclideanSpace ℝ (Fin n₁)) → ℝ)
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (x : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁))
    (W : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin n₁))
    (z : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁))
    (ex : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁))
    (eW : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ)
    (eb : ℝ → EuclideanSpace ℝ (Fin n₁))
    (ez : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁)) :
    lagrangianDeriv t Jtilde σVec x W b z ex eW eb ez =
      (∑ s : Fin S, ⟪gradAtSlot s Jtilde (fun s' ↦ x s' (tLast t)), ex s (tLast t)⟫_ℝ) +
        ∑ s : Fin S, ∫ r in tFirst t..tLast t,
          (⟪stateDeriv t (ex s) r, z s r⟫_ℝ -
            ⟪ex s r, dSigmaDxTranspose σVec (W r) (x s r) (b r) (z s r)⟫_ℝ -
            ⟪eW r, dSigmaDWTranspose σVec (W r) (x s r) (b r) (z s r)⟫_ℝ -
            ⟪eb r, dSigmaDbTranspose σVec (W r) (x s r) (b r) (z s r)⟫_ℝ +
            ⟪stateDeriv t (x s) r - σVec (Matrix.toEuclideanLin (W r) (x s r) + b r),
              ez s r⟫_ℝ) := by rfl

/-- Strong forward propagation ODE on `[t₁, t_T]` (`forward_prop_cont` / `forward_prop_fem`). -/
def IsForwardSol {N n₁ : ℕ} (t : Fin (N + 2) → ℝ)
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (W : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin n₁))
    (x_s : ℝ → EuclideanSpace ℝ (Fin n₁)) : Prop :=
  ∀ r ∈ Icc (tFirst t) (tLast t),
    stateDeriv t x_s r = σVec (Matrix.toEuclideanLin (W r) (x_s r) + b r)

@[simp]
lemma isForwardSol_iff {N n₁ : ℕ} {t : Fin (N + 2) → ℝ}
    {σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁)}
    {W : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ}
    {b x_s : ℝ → EuclideanSpace ℝ (Fin n₁)} :
    IsForwardSol t σVec W b x_s ↔
      ∀ r ∈ Icc (tFirst t) (tLast t),
        stateDeriv t x_s r = σVec (Matrix.toEuclideanLin (W r) (x_s r) + b r) := by rfl

/-- Strong backward adjoint ODE and terminal condition on `[t₁, t_T]`
(`adjoint_cont` / `adjoint_fem`). -/
def IsAdjointSol {N S n₁ : ℕ} (t : Fin (N + 2) → ℝ)
    (Jtilde : (Fin S → EuclideanSpace ℝ (Fin n₁)) → ℝ)
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (x : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁))
    (W : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin n₁))
    (z : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁)) (s : Fin S) : Prop :=
  (∀ r ∈ Icc (tFirst t) (tLast t),
    stateDeriv t (z s) r + dSigmaDxTranspose σVec (W r) (x s r) (b r) (z s r) = 0) ∧
    z s (tLast t) = -gradAtSlot s Jtilde (fun s' ↦ x s' (tLast t))

@[simp]
lemma isAdjointSol_iff {N S n₁ : ℕ} {t : Fin (N + 2) → ℝ}
    {Jtilde : (Fin S → EuclideanSpace ℝ (Fin n₁)) → ℝ}
    {σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁)}
    {x : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁)}
    {W : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin n₁)}
    {z : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁)} {s : Fin S} :
    IsAdjointSol t Jtilde σVec x W b z s ↔
      (∀ r ∈ Icc (tFirst t) (tLast t),
        stateDeriv t (z s) r + dSigmaDxTranspose σVec (W r) (x s r) (b r) (z s r) = 0) ∧
      z s (tLast t) = -gradAtSlot s Jtilde (fun s' ↦ x s' (tLast t)) := by rfl

end Lagrangian

/-! ### 5. Adaptive Architecture State -/

section ArchitectureState

/-- Neural network architecture state `𝒬_i` maintained across iterations of Algorithm 1
(`Algo_full`). -/
structure AlgoArchitecture (N n₀ n₁ nOut : ℕ) where
  /-- Coarse depth mesh nodes `t_1 < ... < t_T`. -/
  t : Fin (N + 2) → ℝ
  /-- Strict monotonicity of the coarse depth mesh. -/
  ht : StrictMono t
  /-- Input-layer weight matrix `W̃_0`. -/
  W₀ : Matrix (Fin n₁) (Fin n₀) ℝ
  /-- Input-layer bias vector `b̃_0`. -/
  b₀ : EuclideanSpace ℝ (Fin n₁)
  /-- Hidden-layer nodal weight matrices `W̃^h(t_k)`. -/
  W : Fin (N + 2) → Matrix (Fin n₁) (Fin n₁) ℝ
  /-- Hidden-layer nodal bias vectors `b̃^h(t_k)`. -/
  b : Fin (N + 2) → EuclideanSpace ℝ (Fin n₁)
  /-- Output-layer weight matrix `W̃_T`. -/
  WT : Matrix (Fin nOut) (Fin n₁) ℝ
  /-- Output-layer bias vector `b̃_T`. -/
  bT : EuclideanSpace ℝ (Fin nOut)

end ArchitectureState

end Papers.arxiv_2607_07637

end

end
