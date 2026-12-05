module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanqing Liu, Jianjun Cao, Yuanze Li, Zijian
   Zhou, "Grokking or Glitching? How Low-Precision Drives Slingshot Loss Spikes",
   arXiv:2605.06152 (v5), https://arxiv.org/abs/2605.06152. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06152.FloatingPointSoftmax
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Second-Order Cross-Entropy Calculus and Gauss-Newton Parameter Hessian Decomposition

This module proves the genuine second-order Fréchet calculus identities underlying Appendix C.4
(Equations (55)–(56)) of "Grokking or Glitching? How Low-Precision Drives Slingshot Loss Spikes"
(`arXiv:2605.06152v5`) under standard Lean axioms:

1. **Logit Cross-Entropy Hessian (`logitHessian`)**:
   $H_z(\hat{y}) = \mathrm{diag}(\hat{y}) - \hat{y}\hat{y}^\top$, proved to equal the exact
   Fréchet derivative of `Finset.univ.softmax` (`hasFDerivAt_softmax`) and the exact second-order
   Fréchet Hessian of `crossEntropyLoss y` (`hessianMatrix_crossEntropyLoss`).
2. **Gauss-Newton + Residual Parameter Hessian Decomposition (`paramHessian`)**:
   For any $C^2$ logit map $z : (\mathrm{Fin}\ d \to \mathbb{R}) \to (\mathrm{Fin}\ K \to
   \mathbb{R})$ at parameters $\theta$, the actual second-order Fréchet Hessian matrix
   `hessianMatrix (fun θ' ↦ crossEntropyLoss y (z θ')) θ` equals
   $$J(\theta)^\top H_z(\mathrm{softmax}(z(\theta))) J(\theta) +
     \sum_{k=1}^K (\mathrm{softmax}(z(\theta))_k - y_k) \nabla^2_\theta z_k(\theta)$$
   (`hessianMatrix_crossEntropyLoss_comp_eq_paramHessian`) and is symmetric / `Matrix.IsHermitian`
   (`hessianMatrix_isHermitian_of_contDiffAt`).

## Main declarations

- `Papers.arxiv_2605_06152.logitHessian`: Logit Cross-Entropy Hessian
  $\mathrm{diag}(\hat{y}) - \hat{y}\hat{y}^\top$.
- `Papers.arxiv_2605_06152.gaussNewtonHessian`: Generalized Gauss-Newton term
  $J^\top H_z(\hat{y}) J$.
- `Papers.arxiv_2605_06152.residualHessian`: Residual Hessian term
  $\sum_{k=1}^K (\hat{y}_k - y_k) H^{(2)}_k$.
- `Papers.arxiv_2605_06152.paramHessian`: Full parameter Hessian $G(\theta) + E(\theta)$.
- `Papers.arxiv_2605_06152.jacobianMatrix`, `Papers.arxiv_2605_06152.hessianMatrix`:
  Fréchet Jacobian and second-order Fréchet Hessian matrices on `Fin d → ℝ`.
- `Papers.arxiv_2605_06152.hasFDerivAt_softmax`,
  `Papers.arxiv_2605_06152.hessianMatrix_crossEntropyLoss`,
  `Papers.arxiv_2605_06152.hessianMatrix_isHermitian_of_contDiffAt`,
  `Papers.arxiv_2605_06152.hessianMatrix_crossEntropyLoss_comp_eq_paramHessian`.

## Source correspondence

- Appendix C.4, Equation (55) (`\label{eq:Hessian}`) and Equation (56):
  `logitHessian`, `gaussNewtonHessian`, `residualHessian`, `paramHessian`,
  `hasFDerivAt_softmax`, `hessianMatrix_crossEntropyLoss`,
  `hessianMatrix_crossEntropyLoss_comp_eq_paramHessian`.
-/

public section

namespace Papers.arxiv_2605_06152

/-! ### 1. Matrix Definitions: Logit Hessian, Gauss-Newton, Residual, and Parameter Hessian -/

/-- The Hessian of Cross-Entropy loss with Softmax activation with respect to the logits:
$H_z = \mathrm{diag}(\hat{y}) - \hat{y}\hat{y}^\top$. -/
@[expose]
def logitHessian {K : ℕ} (yHat : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.diagonal yHat - Matrix.vecMulVec yHat yHat

theorem logitHessian_def {K : ℕ} (yHat : Fin K → ℝ) :
    logitHessian yHat = Matrix.diagonal yHat - Matrix.vecMulVec yHat yHat := rfl

theorem logitHessian_apply {K : ℕ} (yHat : Fin K → ℝ) (i j : Fin K) :
    logitHessian yHat i j = (if i = j then yHat i else 0) - yHat i * yHat j := by
  simp [logitHessian, Matrix.diagonal_apply, Matrix.vecMulVec_apply]

@[simp, grind =]
theorem logitHessian_apply_self {K : ℕ} (yHat : Fin K → ℝ) (i : Fin K) :
    logitHessian yHat i i = yHat i - yHat i ^ 2 := by
  simp [logitHessian_apply, sq]

theorem logitHessian_apply_of_ne {K : ℕ} (yHat : Fin K → ℝ) {i j : Fin K} (h : i ≠ j) :
    logitHessian yHat i j = -(yHat i * yHat j) := by
  simp [logitHessian_apply, h]

/-- The logit Hessian $H_z = \mathrm{diag}(\hat{y}) - \hat{y}\hat{y}^\top$ is symmetric. -/
theorem logitHessian_isSymm {K : ℕ} (yHat : Fin K → ℝ) :
    (logitHessian yHat).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, logitHessian_apply]
  by_cases h : i = j
  · subst h; ring
  · have h' : j ≠ i := Ne.symm h
    simp [h, h', mul_comm]

/-- The logit Hessian is Hermitian (`Matrix.IsHermitian`). -/
theorem logitHessian_isHermitian {K : ℕ} (yHat : Fin K → ℝ) :
    (logitHessian yHat).IsHermitian :=
  logitHessian_isSymm yHat

/-- The generalized Gauss-Newton (GGN) term of the parameter Hessian:
$G(\theta) = J^\top H_z J$. -/
@[expose]
def gaussNewtonHessian {K d : ℕ} (J : Matrix (Fin K) (Fin d) ℝ)
    (yHat : Fin K → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  J.transpose * logitHessian yHat * J

theorem gaussNewtonHessian_def {K d : ℕ} (J : Matrix (Fin K) (Fin d) ℝ)
    (yHat : Fin K → ℝ) :
    gaussNewtonHessian J yHat = J.transpose * logitHessian yHat * J := rfl

/-- The Gauss-Newton Hessian `Jᵀ * logitHessian yHat * J` is Hermitian. -/
theorem gaussNewtonHessian_isHermitian {K d : ℕ} (J : Matrix (Fin K) (Fin d) ℝ)
    (yHat : Fin K → ℝ) :
    (gaussNewtonHessian J yHat).IsHermitian := by
  rw [gaussNewtonHessian_def, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    (logitHessian_isSymm yHat).eq, Matrix.mul_assoc]

/-- The residual term of the parameter Hessian:
$E(\theta) = \sum_{k=1}^K (\hat{y}_k - y_k) \nabla_\theta^2 z_k$. -/
@[expose]
def residualHessian {K d : ℕ} (yHat y : Fin K → ℝ)
    (H2 : Fin K → Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ k : Fin K, (yHat k - y k) • H2 k

theorem residualHessian_def {K d : ℕ} (yHat y : Fin K → ℝ)
    (H2 : Fin K → Matrix (Fin d) (Fin d) ℝ) :
    residualHessian yHat y H2 = ∑ k : Fin K, (yHat k - y k) • H2 k := rfl

@[simp, grind =]
theorem residualHessian_self {K d : ℕ} (y : Fin K → ℝ)
    (H2 : Fin K → Matrix (Fin d) (Fin d) ℝ) :
    residualHessian y y H2 = 0 := by
  simp [residualHessian]

/-- The residual Hessian is Hermitian whenever each component Hessian `H2 k` is Hermitian. -/
theorem residualHessian_isHermitian {K d : ℕ} (yHat y : Fin K → ℝ)
    {H2 : Fin K → Matrix (Fin d) (Fin d) ℝ} (hH2 : ∀ k, (H2 k).IsHermitian) :
    (residualHessian yHat y H2).IsHermitian := by
  ext i j
  simp only [residualHessian_def, Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, star_trivial]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsym : H2 k j i = H2 k i j := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hH2 k).eq i) j
  rw [hsym]

/-- The full parameter Hessian decomposition $H_\theta = G(\theta) + E(\theta)$. -/
@[expose]
def paramHessian {K d : ℕ} (J : Matrix (Fin K) (Fin d) ℝ) (yHat y : Fin K → ℝ)
    (H2 : Fin K → Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  gaussNewtonHessian J yHat + residualHessian yHat y H2

theorem paramHessian_def {K d : ℕ} (J : Matrix (Fin K) (Fin d) ℝ) (yHat y : Fin K → ℝ)
    (H2 : Fin K → Matrix (Fin d) (Fin d) ℝ) :
    paramHessian J yHat y H2 = gaussNewtonHessian J yHat + residualHessian yHat y H2 := rfl

@[simp, grind =]
theorem paramHessian_self {K d : ℕ} (J : Matrix (Fin K) (Fin d) ℝ) (y : Fin K → ℝ)
    (H2 : Fin K → Matrix (Fin d) (Fin d) ℝ) :
    paramHessian J y y H2 = gaussNewtonHessian J y := by
  simp [paramHessian]

/-- The parameter Hessian is Hermitian whenever each component Hessian `H2 k` is Hermitian. -/
theorem paramHessian_isHermitian {K d : ℕ} (J : Matrix (Fin K) (Fin d) ℝ) (yHat y : Fin K → ℝ)
    {H2 : Fin K → Matrix (Fin d) (Fin d) ℝ} (hH2 : ∀ k, (H2 k).IsHermitian) :
    (paramHessian J yHat y H2).IsHermitian :=
  (gaussNewtonHessian_isHermitian J yHat).add (residualHessian_isHermitian yHat y hH2)

/-! ### 2. Fréchet Jacobian, Fréchet Hessian, and Softmax Second-Order Calculus -/

/-- Fréchet Jacobian matrix `J(θ)_{k, j} = D(z_k)(θ)(e_j)` of a map
`z : (Fin d → ℝ) → (Fin K → ℝ)` at `θ`. -/
noncomputable def jacobianMatrix {K d : ℕ} (z : (Fin d → ℝ) → (Fin K → ℝ))
    (θ : Fin d → ℝ) : Matrix (Fin K) (Fin d) ℝ :=
  fun k j ↦ fderiv ℝ (fun θ' ↦ z θ' k) θ (Pi.single j 1)

theorem jacobianMatrix_def {K d : ℕ} (z : (Fin d → ℝ) → (Fin K → ℝ))
    (θ : Fin d → ℝ) (k : Fin K) (j : Fin d) :
    jacobianMatrix z θ k j = fderiv ℝ (fun θ' ↦ z θ' k) θ (Pi.single j 1) := by rfl

/-- Second-order Fréchet Hessian matrix `H(f)(θ)_{i, j} = D(θ' ↦ D f(θ')(e_i))(θ)(e_j)` of a
scalar function `f : (Fin d → ℝ) → ℝ` at `θ`. -/
noncomputable def hessianMatrix {d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (θ : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j ↦ fderiv ℝ (fun θ' ↦ fderiv ℝ f θ' (Pi.single i 1)) θ (Pi.single j 1)

theorem hessianMatrix_def {d : ℕ} (f : (Fin d → ℝ) → ℝ) (θ : Fin d → ℝ) (i j : Fin d) :
    hessianMatrix f θ i j =
      fderiv ℝ (fun θ' ↦ fderiv ℝ f θ' (Pi.single i 1)) θ (Pi.single j 1) := by rfl

/-- Relating `hessianMatrix f θ i j` to the iterated Fréchet derivative
`fderiv ℝ (fderiv ℝ f) θ (Pi.single j 1) (Pi.single i 1)` when `fderiv ℝ f` is differentiable at
`θ`. -/
private lemma hessianMatrix_eq_fderiv_fderiv {d : ℕ} {f : (Fin d → ℝ) → ℝ} {θ : Fin d → ℝ}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) θ) (i j : Fin d) :
    hessianMatrix f θ i j = fderiv ℝ (fderiv ℝ f) θ (Pi.single j 1) (Pi.single i 1) := by
  rw [hessianMatrix_def]
  have hclm : HasFDerivAt (fun θ' ↦ fderiv ℝ f θ' (Pi.single i 1))
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ f) θ)) θ := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).hasFDerivAt.comp θ hf.hasFDerivAt
  rw [hclm.fderiv]
  rfl

/-- Symmetry (`Matrix.IsHermitian`) of `hessianMatrix f θ` for any `ContDiffAt ℝ 2 f θ`, by
Schwarz's theorem (`ContDiffAt.isSymmSndFDerivAt`). -/
theorem hessianMatrix_isHermitian_of_contDiffAt {d : ℕ} {f : (Fin d → ℝ) → ℝ} {θ : Fin d → ℝ}
    (hf : ContDiffAt ℝ 2 f θ) :
    (hessianMatrix f θ).IsHermitian := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) θ :=
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hsymm := hf.isSymmSndFDerivAt (by simp)
  ext i j
  rw [Matrix.conjTranspose_apply, star_trivial, hessianMatrix_eq_fderiv_fderiv hdiff j i,
    hessianMatrix_eq_fderiv_fderiv hdiff i j, hsymm.eq]

/-- Fréchet derivative of the `k`-th softmax coordinate `z ↦ Finset.univ.softmax z k`:
`D(softmax_k)(z)(v) = ∑ j, logitHessian (softmax z) k j * v j`. -/
theorem hasFDerivAt_softmax {K : ℕ} [NeZero K] (z : Fin K → ℝ) (k : Fin K) :
    HasFDerivAt (fun x : Fin K → ℝ ↦ Finset.univ.softmax x k)
      (∑ j : Fin K,
        logitHessian (Finset.univ.softmax z) k j •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) j) z := by
  have hEq : (fun x : Fin K → ℝ ↦ Finset.univ.softmax x k) =
      fun x : Fin K → ℝ ↦ Real.exp (x k - Finset.univ.logSumExp x) := by
    ext x
    rw [Real.exp_sub, Finset.exp_logSumExp Finset.univ_nonempty x, Finset.softmax_apply]
  rw [hEq]
  have hsub : HasFDerivAt (fun x : Fin K → ℝ ↦ x k - Finset.univ.logSumExp x)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k -
        ∑ j : Fin K,
          Finset.univ.softmax z j •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) j) z :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k).hasFDerivAt).sub
      (hasFDerivAt_logSumExp z)
  have hexp := hsub.exp
  refine hexp.congr_fderiv ?_
  ext v
  have hval : Real.exp (z k - Finset.univ.logSumExp z) = Finset.univ.softmax z k := by
    rw [Real.exp_sub, Finset.exp_logSumExp Finset.univ_nonempty z, Finset.softmax_apply]
  simp only [smul_apply, sub_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, hval, logitHessian_apply, sub_mul,
    Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Exact logit Cross-Entropy Hessian** (Appendix C.4.1 Eq. (56)): the second-order Fréchet
Hessian matrix of `crossEntropyLoss y` at any logit vector `z` equals
`logitHessian (Finset.univ.softmax z) = diag(ŷ) - ŷ ŷᵀ`. -/
theorem hessianMatrix_crossEntropyLoss {K : ℕ} [NeZero K] (y z : Fin K → ℝ) :
    hessianMatrix (crossEntropyLoss y) z = logitHessian (Finset.univ.softmax z) := by
  ext i j
  rw [hessianMatrix_def]
  have hgrad : (fun z' : Fin K → ℝ ↦ fderiv ℝ (crossEntropyLoss y) z' (Pi.single i 1)) =
      fun z' ↦ Finset.univ.softmax z' i - y i := by
    ext z'
    rw [(hasFDerivAt_crossEntropyLoss y z').fderiv]
    simp [Pi.single_apply]
  rw [hgrad]
  have hsub : HasFDerivAt (fun z' : Fin K → ℝ ↦ Finset.univ.softmax z' i - y i)
      (∑ k : Fin K,
        logitHessian (Finset.univ.softmax z) i k •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k) z :=
    (hasFDerivAt_softmax z i).sub_const (y i)
  rw [hsub.fderiv]
  simp [Pi.single_apply]

/-- **Gauss-Newton + Residual Parameter Hessian Decomposition** (Appendix C.4 Eq. (55)):
for any `C²` logit map `z : (Fin d → ℝ) → (Fin K → ℝ)` at parameter vector `θ`, the actual
second-order Fréchet Hessian matrix of `θ' ↦ crossEntropyLoss y (z θ')` equals
`J(θ)ᵀ * logitHessian (softmax (z θ)) * J(θ) + ∑ k, (softmax (z θ) k - y k) • H₂(θ, k)`. -/
theorem hessianMatrix_crossEntropyLoss_comp_eq_paramHessian {K d : ℕ} [NeZero K]
    {z : (Fin d → ℝ) → (Fin K → ℝ)} {θ : Fin d → ℝ}
    (hz : ContDiffAt ℝ 2 z θ) (y : Fin K → ℝ) :
    hessianMatrix (fun θ' ↦ crossEntropyLoss y (z θ')) θ =
      paramHessian (jacobianMatrix z θ) (Finset.univ.softmax (z θ)) y
        (fun k ↦ hessianMatrix (fun θ' ↦ z θ' k) θ) := by
  have hz_ev : ∀ᶠ θ' in nhds θ, DifferentiableAt ℝ z θ' :=
    (hz.eventually (by norm_num)).mono fun θ' hθ' ↦
      hθ'.differentiableAt (by norm_num)
  have hzk_cd : ∀ k : Fin K, ContDiffAt ℝ 2 (fun θ' ↦ z θ' k) θ := fun k ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k).contDiff.contDiffAt.comp θ hz
  have hzk_d2 : ∀ k : Fin K, DifferentiableAt ℝ (fderiv ℝ (fun θ' ↦ z θ' k)) θ := fun k ↦
    ((hzk_cd k).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
  ext i j
  rw [hessianMatrix_def]
  have hgrad_ev : (fun θ' ↦ fderiv ℝ (fun θ'' ↦ crossEntropyLoss y (z θ'')) θ' (Pi.single i 1))
      =ᶠ[nhds θ]
      fun θ' ↦ ∑ k : Fin K,
        (Finset.univ.softmax (z θ') k - y k) * fderiv ℝ (fun θ'' ↦ z θ'' k) θ' (Pi.single i 1) := by
    filter_upwards [hz_ev] with θ' hθ'
    have hcomp : HasFDerivAt (fun θ'' ↦ crossEntropyLoss y (z θ''))
        ((∑ k : Fin K,
            (Finset.univ.softmax (z θ') k - y k) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k).comp
          (fderiv ℝ z θ')) θ' :=
      (hasFDerivAt_crossEntropyLoss y (z θ')).comp θ' hθ'.hasFDerivAt
    rw [hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    have hk : HasFDerivAt (fun θ'' ↦ z θ'' k)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k).comp (fderiv ℝ z θ')) θ' :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k).hasFDerivAt).comp
        θ' hθ'.hasFDerivAt
    exact (congrArg (fun L ↦ L (Pi.single i 1)) hk.fderiv).symm
  rw [Filter.EventuallyEq.fderiv_eq hgrad_ev]
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      HasFDerivAt
        (fun θ' ↦ (Finset.univ.softmax (z θ') k - y k) *
          fderiv ℝ (fun θ'' ↦ z θ'' k) θ' (Pi.single i 1))
        ((Finset.univ.softmax (z θ) k - y k) •
            ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).comp
              (fderiv ℝ (fderiv ℝ (fun θ'' ↦ z θ'' k)) θ)) +
          fderiv ℝ (fun θ'' ↦ z θ'' k) θ (Pi.single i 1) •
            ((∑ l : Fin K,
              logitHessian (Finset.univ.softmax (z θ)) k l •
                ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) l).comp
              (fderiv ℝ z θ))) θ := by
    intro k _
    have h1 : HasFDerivAt (fun θ' ↦ Finset.univ.softmax (z θ') k - y k)
        ((∑ l : Fin K,
            logitHessian (Finset.univ.softmax (z θ)) k l •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) l).comp
          (fderiv ℝ z θ)) θ :=
      ((hasFDerivAt_softmax (z θ) k).comp θ
        (hz.differentiableAt (by norm_num)).hasFDerivAt).sub_const (y k)
    have h2 : HasFDerivAt (fun θ' ↦ fderiv ℝ (fun θ'' ↦ z θ'' k) θ' (Pi.single i 1))
        ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).comp
          (fderiv ℝ (fderiv ℝ (fun θ'' ↦ z θ'' k)) θ)) θ := by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).hasFDerivAt.comp θ
          (hzk_d2 k).hasFDerivAt
    exact h1.mul h2
  have hsum_deriv := HasFDerivAt.fun_sum hterm
  rw [hsum_deriv.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.sum_add_distrib]
  rw [paramHessian_def, Matrix.add_apply, gaussNewtonHessian_def, residualHessian_def,
    Matrix.sum_apply, add_comm]
  congr 1
  · rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    have hzk : (fderiv ℝ z θ (Pi.single j 1)) k = jacobianMatrix z θ k j := by
      have hk : HasFDerivAt (fun θ' ↦ z θ' k)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k).comp (fderiv ℝ z θ)) θ :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k).hasFDerivAt).comp
          θ (hz.differentiableAt (by norm_num)).hasFDerivAt
      rw [jacobianMatrix_def, hk.fderiv]
      rfl
    rw [hzk, jacobianMatrix_def, jacobianMatrix_def]
    ring
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.smul_apply, smul_eq_mul, hessianMatrix_eq_fderiv_fderiv (hzk_d2 k) i j]

end Papers.arxiv_2605_06152
