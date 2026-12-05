module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Lebeurrier, Titouan Vayer, Rémi
   Gribonval, "Path-conditioned training: a principled way to rescale ReLU neural networks",
   arXiv:2602.19799 (v1), https://arxiv.org/abs/2602.19799. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.BarronRidge
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Topology.Algebra.Order.Field

/-!
# Motivating One-Neuron Example, Lifted Gradient Flows, and NTK Decoupling

Formalizes the motivating one-neuron ReLU network example (Section 2), its concrete path-lifting
Jacobian, path kernel, and lifted-space gradient flow ODE, together with the general lifted-space
gradient flow, preconditioned flow, natural gradient orthogonal projection (Appendix B), and
matrix Neural Tangent Kernel (NTK) decoupling under standard Lean axioms.

## Main declarations

- **One-neuron ReLU network with bias**: `oneNeuronNet`, `oneNeuronRescale`, `oneNeuronPhi`,
  `oneNeuronNet_rescale`, `oneNeuronPhi_rescale`, `oneNeuronNet_eq_indicator_inner`,
  `oneNeuronNet_eq_relu_of_pos`, `oneNeuronNet_eq_sign_relu`, `oneNeuronEmpiricalLoss`,
  `oneNeuronLiftedLoss`, `oneNeuronEmpiricalLoss_eq_lifted`,
  `oneNeuronEmpiricalLoss_eq_zero_of_phi_eq`.
- **General lifted-space gradient flow, natural gradient, and NTK decoupling**:
  `pathKernel`, `gramPathMatrix`, `preconditioned_lifted_flow_ode`, `lifted_gradient_flow_ode`,
  `naturalGradProj`, `naturalGradProj_isHermitian`, `naturalGradProj_mul_eq`,
  `naturalGradProj_mul_self`, `range_mulVecLin_naturalGradProj`,
  `naturalGradProj_mulVec_of_mem_range`, `natural_gradient_lifted_flow_ode`,
  `ntk_decouples_matrix`.
- **Concrete one-neuron lifted gradient flow ODE**: `oneNeuronPhiVec`, `oneNeuronPhiJacobian`,
  `oneNeuronPhiVec_hasFDerivAt`, `pathKernel_oneNeuronPhiJacobian`,
  `hasFDerivAt_comp_oneNeuronPhiVec`, `oneNeuron_lifted_gradient_flow_ode`,
  `oneNeuronEmpiricalLoss_eq_lifted_vec`, `oneNeuronEmpiricalLoss_gradient_flow_ode`.

## Source correspondence

- Section 2 (`\label{sec:sketch_simple_example}`, lines 285–388 of
  `new_file.tex`): `oneNeuronNet`, `oneNeuronRescale`,
  `oneNeuronPhi`, `oneNeuronNet_rescale`, `oneNeuronPhi_rescale`,
  `oneNeuronNet_eq_indicator_inner`, `oneNeuronNet_eq_relu_of_pos`, `oneNeuronNet_eq_sign_relu`,
  `oneNeuronEmpiricalLoss`, `oneNeuronLiftedLoss`, `oneNeuronEmpiricalLoss_eq_lifted`,
  `oneNeuronEmpiricalLoss_eq_zero_of_phi_eq`, `pathKernel`, `lifted_gradient_flow_ode`,
  `oneNeuronPhiVec`, `oneNeuronPhiJacobian`, `oneNeuronPhiVec_hasFDerivAt`,
  `pathKernel_oneNeuronPhiJacobian`, `oneNeuron_lifted_gradient_flow_ode`,
  `oneNeuronEmpiricalLoss_eq_lifted_vec`, `oneNeuronEmpiricalLoss_gradient_flow_ode`,
  `ntk_decouples_matrix`.
- Appendix B (`\label{sec:GDPhiSpace}`, lines 949–970): `gramPathMatrix`,
  `preconditioned_lifted_flow_ode`, `naturalGradProj`,
  `naturalGradProj_isHermitian`, `naturalGradProj_mul_eq`, `naturalGradProj_mul_self`,
  `range_mulVecLin_naturalGradProj`, `naturalGradProj_mulVec_of_mem_range`,
  `natural_gradient_lifted_flow_ode`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_19799

noncomputable section

open scoped Matrix

/-! ### 1. One-neuron ReLU network with bias -/

section OneNeuron

/-- One-neuron ReLU network with output weight `θ.1`, input weight `θ.2.1`, and bias `θ.2.2`. -/
def oneNeuronNet (θ : ℝ × ℝ × ℝ) (x : ℝ) : ℝ :=
  θ.1 * Real.relu (θ.2.1 * x + θ.2.2)

/-- Definitional unfolding of `oneNeuronNet`. -/
theorem oneNeuronNet_def (θ : ℝ × ℝ × ℝ) (x : ℝ) :
    oneNeuronNet θ x = θ.1 * Real.relu (θ.2.1 * x + θ.2.2) := by rfl

/-- Parameter rescaling `(u, v, w) ↦ (λ⁻¹ u, λ v, λ w)` for the one-neuron ReLU network. -/
def oneNeuronRescale (lam : ℝ) (θ : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (lam⁻¹ * θ.1, lam * θ.2.1, lam * θ.2.2)

/-- Definitional unfolding of `oneNeuronRescale`. -/
theorem oneNeuronRescale_def (lam : ℝ) (θ : ℝ × ℝ × ℝ) :
    oneNeuronRescale lam θ = (lam⁻¹ * θ.1, lam * θ.2.1, lam * θ.2.2) := by rfl

/-- Path-lifting representation `Φ(u, v, w) = (u v, u w)` for the one-neuron ReLU network. -/
def oneNeuronPhi (θ : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  (θ.1 * θ.2.1, θ.1 * θ.2.2)

/-- Definitional unfolding of `oneNeuronPhi`. -/
theorem oneNeuronPhi_def (θ : ℝ × ℝ × ℝ) :
    oneNeuronPhi θ = (θ.1 * θ.2.1, θ.1 * θ.2.2) := by rfl

/-- Rescaling by `1` acts as the identity on one-neuron parameters. -/
@[simp] theorem oneNeuronRescale_one (θ : ℝ × ℝ × ℝ) :
    oneNeuronRescale 1 θ = θ := by
  rcases θ with ⟨u, v, w⟩
  simp [oneNeuronRescale_def]

/-- Multiplicative composition law for one-neuron parameter rescalings. -/
@[simp] theorem oneNeuronRescale_mul (lam₁ lam₂ : ℝ) (θ : ℝ × ℝ × ℝ) :
    oneNeuronRescale (lam₁ * lam₂) θ = oneNeuronRescale lam₁ (oneNeuronRescale lam₂ θ) := by
  rcases θ with ⟨u, v, w⟩
  simp only [oneNeuronRescale_def, mul_inv, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- Positive rescaling `0 < lam` preserves the realized function of the one-neuron network. -/
theorem oneNeuronNet_rescale {lam : ℝ} (hlam : 0 < lam) (θ : ℝ × ℝ × ℝ) (x : ℝ) :
    oneNeuronNet (oneNeuronRescale lam θ) x = oneNeuronNet θ x := by
  rw [oneNeuronNet_def, oneNeuronRescale_def, oneNeuronNet_def]
  have hlin : (lam * θ.2.1) * x + lam * θ.2.2 = lam * (θ.2.1 * x + θ.2.2) := by ring
  rw [hlin, Real.relu_smul_of_nonneg hlam.le, ← mul_assoc, mul_comm (lam⁻¹ * θ.1) lam,
    ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]

/-- Nonzero rescaling `lam ≠ 0` leaves the one-neuron path-lifting `oneNeuronPhi` invariant. -/
theorem oneNeuronPhi_rescale {lam : ℝ} (hlam : lam ≠ 0) (θ : ℝ × ℝ × ℝ) :
    oneNeuronPhi (oneNeuronRescale lam θ) = oneNeuronPhi θ := by
  rw [oneNeuronPhi_def, oneNeuronRescale_def, oneNeuronPhi_def]
  ext <;> dsimp only
  · calc (lam⁻¹ * θ.1) * (lam * θ.2.1)
        = (lam⁻¹ * lam) * (θ.1 * θ.2.1) := by ring
      _ = θ.1 * θ.2.1 := by rw [inv_mul_cancel₀ hlam, one_mul]
  · calc (lam⁻¹ * θ.1) * (lam * θ.2.2)
        = (lam⁻¹ * lam) * (θ.1 * θ.2.2) := by ring
      _ = θ.1 * θ.2.2 := by rw [inv_mul_cancel₀ hlam, one_mul]

/-- Indicator-inner-product factorization of the one-neuron network via `oneNeuronPhi`. -/
theorem oneNeuronNet_eq_indicator_inner (θ : ℝ × ℝ × ℝ) (x : ℝ) :
    oneNeuronNet θ x =
      (if 0 < θ.2.1 * x + θ.2.2 then 1 else 0) *
        ((oneNeuronPhi θ).1 * x + (oneNeuronPhi θ).2) := by
  rw [oneNeuronNet_def, oneNeuronPhi_def]
  split_ifs with hpos
  · rw [Real.relu_of_nonneg hpos.le, one_mul]
    ring
  · rw [not_lt] at hpos
    rw [Real.relu_of_nonpos hpos, mul_zero, zero_mul]

/-- When the output weight `θ.1` is positive, `oneNeuronNet` depends only on `oneNeuronPhi θ`. -/
theorem oneNeuronNet_eq_relu_of_pos {θ : ℝ × ℝ × ℝ} (hu : 0 < θ.1) (x : ℝ) :
    oneNeuronNet θ x = Real.relu ((oneNeuronPhi θ).1 * x + (oneNeuronPhi θ).2) := by
  rw [oneNeuronNet_def, oneNeuronPhi_def, ← Real.relu_smul_of_nonneg hu.le]
  congr 1
  ring

/-- Sign-ReLU representation of `oneNeuronNet` for any parameter `θ`. -/
theorem oneNeuronNet_eq_sign_relu (θ : ℝ × ℝ × ℝ) (x : ℝ) :
    oneNeuronNet θ x =
      Real.sign θ.1 *
        Real.relu (Real.sign θ.1 * ((oneNeuronPhi θ).1 * x + (oneNeuronPhi θ).2)) := by
  rw [oneNeuronNet_def, oneNeuronPhi_def]
  have hlin : (θ.1 * θ.2.1) * x + θ.1 * θ.2.2 = θ.1 * (θ.2.1 * x + θ.2.2) := by ring
  rw [hlin]
  rcases lt_trichotomy θ.1 0 with hu_neg | hu_zero | hu_pos
  · rw [Real.sign_of_neg hu_neg, neg_one_mul, neg_one_mul, ← neg_mul,
      Real.relu_smul_of_nonneg (neg_pos.mpr hu_neg).le]
    ring
  · simp [hu_zero]
  · rw [Real.sign_of_pos hu_pos, one_mul, one_mul, Real.relu_smul_of_nonneg hu_pos.le]

/-- Empirical square loss for the one-neuron ReLU network on `n` training pairs `(x_i, y_i)`. -/
def oneNeuronEmpiricalLoss {n : ℕ} (x y : Fin n → ℝ) (θ : ℝ × ℝ × ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (oneNeuronNet θ (x i) - y i) ^ 2

/-- Definitional unfolding of `oneNeuronEmpiricalLoss`. -/
theorem oneNeuronEmpiricalLoss_def {n : ℕ} (x y : Fin n → ℝ) (θ : ℝ × ℝ × ℝ) :
    oneNeuronEmpiricalLoss x y θ =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (oneNeuronNet θ (x i) - y i) ^ 2 := by rfl

/-- Lifted-space square loss on `φ ∈ ℝ × ℝ` for `n` training pairs `(x_i, y_i)`. -/
def oneNeuronLiftedLoss {n : ℕ} (x y : Fin n → ℝ) (φ : ℝ × ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (Real.relu (φ.1 * x i + φ.2) - y i) ^ 2

/-- Definitional unfolding of `oneNeuronLiftedLoss`. -/
theorem oneNeuronLiftedLoss_def {n : ℕ} (x y : Fin n → ℝ) (φ : ℝ × ℝ) :
    oneNeuronLiftedLoss x y φ =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (Real.relu (φ.1 * x i + φ.2) - y i) ^ 2 := by rfl

/-- Nonnegativity of the empirical square loss `oneNeuronEmpiricalLoss`. -/
theorem oneNeuronEmpiricalLoss_nonneg {n : ℕ} (x y : Fin n → ℝ) (θ : ℝ × ℝ × ℝ) :
    0 ≤ oneNeuronEmpiricalLoss x y θ := by
  rw [oneNeuronEmpiricalLoss_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Factorization of the empirical square loss through `oneNeuronPhi` when `0 < θ.1`. -/
theorem oneNeuronEmpiricalLoss_eq_lifted {n : ℕ} (x y : Fin n → ℝ)
    {θ : ℝ × ℝ × ℝ} (hu : 0 < θ.1) :
    oneNeuronEmpiricalLoss x y θ = oneNeuronLiftedLoss x y (oneNeuronPhi θ) := by
  rw [oneNeuronEmpiricalLoss_def, oneNeuronLiftedLoss_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [oneNeuronNet_eq_relu_of_pos hu]

/-- Any parameter `θ` with `0 < θ.1` and `oneNeuronPhi θ = (1, 0)` implements `Real.relu`. -/
@[simp] theorem oneNeuronNet_eq_relu_of_phi_eq {θ : ℝ × ℝ × ℝ}
    (hu : 0 < θ.1) (hphi : oneNeuronPhi θ = (1, 0)) (x : ℝ) :
    oneNeuronNet θ x = Real.relu x := by
  rw [oneNeuronNet_eq_relu_of_pos hu, hphi]
  simp

/-- Global optimality (`= 0`) of the empirical square loss for any `θ` with `0 < θ.1` and
`oneNeuronPhi θ = (1, 0)` on target data `y_i = Real.relu (x_i)`. -/
theorem oneNeuronEmpiricalLoss_eq_zero_of_phi_eq {n : ℕ} (x y : Fin n → ℝ)
    (hy : ∀ i : Fin n, y i = Real.relu (x i))
    {θ : ℝ × ℝ × ℝ} (hu : 0 < θ.1) (hphi : oneNeuronPhi θ = (1, 0)) :
    oneNeuronEmpiricalLoss x y θ = 0 := by
  rw [oneNeuronEmpiricalLoss_def]
  simp [oneNeuronNet_eq_relu_of_phi_eq hu hphi, hy]

end OneNeuron

/-! ### 2. Lifted-space gradient flow, natural gradient, and NTK decoupling -/

section LiftedDynamics

/-- Path kernel `P_θ = J * Jᵀ` associated with a Jacobian matrix `J : Matrix q p ℝ`. -/
def pathKernel {q p : Type*} [Fintype p] (J : Matrix q p ℝ) : Matrix q q ℝ :=
  J * Jᵀ

/-- Definitional unfolding of `pathKernel`. -/
theorem pathKernel_def {q p : Type*} [Fintype p] (J : Matrix q p ℝ) :
    pathKernel J = J * Jᵀ := by rfl

/-- Entrywise formula for `pathKernel J`. -/
@[simp] theorem pathKernel_apply {q p : Type*} [Fintype p] (J : Matrix q p ℝ) (i j : q) :
    pathKernel J i j = ∑ k : p, J i k * J j k := by
  simp [pathKernel_def, Matrix.mul_apply]

/-- Gram matrix `Jᵀ * J` in parameter space associated with `J : Matrix q p ℝ`. -/
def gramPathMatrix {q p : Type*} [Fintype q] (J : Matrix q p ℝ) : Matrix p p ℝ :=
  Jᵀ * J

/-- Definitional unfolding of `gramPathMatrix`. -/
theorem gramPathMatrix_def {q p : Type*} [Fintype q] (J : Matrix q p ℝ) :
    gramPathMatrix J = Jᵀ * J := by rfl

/-- Entrywise formula for `gramPathMatrix J`. -/
@[simp] theorem gramPathMatrix_apply {q p : Type*} [Fintype q] (J : Matrix q p ℝ) (i j : p) :
    gramPathMatrix J i j = ∑ k : q, J k i * J k j := by
  simp [gramPathMatrix_def, Matrix.mul_apply]

/-- Preconditioned gradient flow in parameter space induces preconditioned lifted dynamics
`d/dt Φ(θ(t)) = -(J(θ(t)) * M(θ(t)) * J(θ(t))ᵀ) *ᵥ gradEll(Φ(θ(t)))`. -/
theorem preconditioned_lifted_flow_ode {p q : Type*} [Fintype p] [Fintype q]
    {θ : ℝ → p → ℝ} {Φ : (p → ℝ) → q → ℝ}
    {J : (p → ℝ) → Matrix q p ℝ}
    {M : (p → ℝ) → Matrix p p ℝ}
    {gradL : (p → ℝ) → p → ℝ} {gradEll : (q → ℝ) → q → ℝ} {t : ℝ}
    (hθ : HasDerivAt θ (-(M (θ t) *ᵥ gradL (θ t))) t)
    (hΦ : HasFDerivAt Φ (J (θ t)).mulVecLin.toContinuousLinearMap (θ t))
    (hgradL : ∀ x, gradL x = (J x)ᵀ *ᵥ gradEll (Φ x)) :
    HasDerivAt (fun s ↦ Φ (θ s))
      (-((J (θ t) * M (θ t) * (J (θ t))ᵀ) *ᵥ gradEll (Φ (θ t)))) t := by
  have hcomp := hΦ.comp_hasDerivAt t hθ
  have hvec : (J (θ t)).mulVecLin.toContinuousLinearMap (-(M (θ t) *ᵥ gradL (θ t))) =
      -((J (θ t) * M (θ t) * (J (θ t))ᵀ) *ᵥ gradEll (Φ (θ t))) := by
    change J (θ t) *ᵥ (-(M (θ t) *ᵥ gradL (θ t))) = _
    rw [hgradL (θ t), Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc]
  rwa [hvec] at hcomp

/-- Standard gradient flow `θ'(t) = -gradL(θ(t))` with `gradL(x) = J(x)ᵀ *ᵥ gradEll(Φ(x))`
induces the path-kernel ODE `d/dt Φ(θ(t)) = -pathKernel(J(θ(t))) *ᵥ gradEll(Φ(θ(t)))`. -/
theorem lifted_gradient_flow_ode {p q : Type*} [Fintype p] [Fintype q]
    {θ : ℝ → p → ℝ} {Φ : (p → ℝ) → q → ℝ}
    {J : (p → ℝ) → Matrix q p ℝ}
    {gradL : (p → ℝ) → p → ℝ} {gradEll : (q → ℝ) → q → ℝ} {t : ℝ}
    (hθ : HasDerivAt θ (-(gradL (θ t))) t)
    (hΦ : HasFDerivAt Φ (J (θ t)).mulVecLin.toContinuousLinearMap (θ t))
    (hgradL : ∀ x, gradL x = (J x)ᵀ *ᵥ gradEll (Φ x)) :
    HasDerivAt (fun s ↦ Φ (θ s)) (-(pathKernel (J (θ t)) *ᵥ gradEll (Φ (θ t)))) t := by
  have hcomp := hΦ.comp_hasDerivAt t hθ
  have hvec : (J (θ t)).mulVecLin.toContinuousLinearMap (-(gradL (θ t))) =
      -(pathKernel (J (θ t)) *ᵥ gradEll (Φ (θ t))) := by
    change J (θ t) *ᵥ (-(gradL (θ t))) = _
    rw [hgradL (θ t), Matrix.mulVec_neg, Matrix.mulVec_mulVec, pathKernel_def]
  rwa [hvec] at hcomp

/-- Natural gradient projection matrix `Q_θ = J * (Jᵀ * J)⁺ * Jᵀ` in lifted space. -/
def naturalGradProj {q p : Type*} [Fintype q] [Fintype p] (J : Matrix q p ℝ) :
    Matrix q q ℝ :=
  J * (Jᵀ * J).pinv * Jᵀ

/-- Definitional unfolding of `naturalGradProj`. -/
theorem naturalGradProj_def {q p : Type*} [Fintype q] [Fintype p] (J : Matrix q p ℝ) :
    naturalGradProj J = J * (Jᵀ * J).pinv * Jᵀ := by rfl

private lemma conjTranspose_eq_transpose_real {m n : Type*} (A : Matrix m n ℝ) :
    Aᴴ = Aᵀ := by rfl

/-- The natural gradient projection matrix `naturalGradProj J` is symmetric (`IsHermitian`). -/
theorem naturalGradProj_isHermitian {q p : Type*} [Fintype q] [Fintype p] (J : Matrix q p ℝ) :
    (naturalGradProj J).IsHermitian := by
  rw [naturalGradProj_def, Matrix.IsHermitian, conjTranspose_eq_transpose_real]
  have hpinvT : ((Jᵀ * J).pinv)ᵀ = (Jᵀ * J).pinv := by
    have h := Matrix.pinv_conjTranspose (Jᵀ * J)
    simpa only [conjTranspose_eq_transpose_real, Matrix.transpose_mul,
      Matrix.transpose_transpose] using h.symm
  calc (J * (Jᵀ * J).pinv * Jᵀ)ᵀ
      = Jᵀᵀ * ((Jᵀ * J).pinv)ᵀ * Jᵀ := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = J * (Jᵀ * J).pinv * Jᵀ := by rw [Matrix.transpose_transpose, hpinvT]

/-- `naturalGradProj J` satisfies `Q * J = J`, acting as the identity on `range J`. -/
@[simp] theorem naturalGradProj_mul_eq {q p : Type*} [Fintype q] [Fintype p]
    (J : Matrix q p ℝ) :
    naturalGradProj J * J = J := by
  classical
  rw [naturalGradProj_def]
  let P : Matrix p p ℝ := (Jᵀ * J).pinv
  let D : Matrix q p ℝ := J - J * P * Jᵀ * J
  have hJD : Jᴴ * D = 0 := by
    rw [conjTranspose_eq_transpose_real]
    calc Jᵀ * (J - J * P * Jᵀ * J)
        = (Jᵀ * J) - (Jᵀ * J) * P * (Jᵀ * J) := by
            rw [Matrix.mul_sub]
            simp only [Matrix.mul_assoc]
      _ = 0 := by
            rw [Matrix.mul_pinv_mul_self (Jᵀ * J), sub_self]
  have hD_eq : D = J * (1 - P * (Jᵀ * J)) := by
    rw [Matrix.mul_sub, Matrix.mul_one]
    simp only [D, Matrix.mul_assoc]
  have hDD : Dᴴ * D = 0 := by
    calc Dᴴ * D
        = (J * (1 - P * (Jᵀ * J)))ᴴ * D := by rw [hD_eq]
      _ = (1 - P * (Jᵀ * J))ᴴ * (Jᴴ * D) := by
            rw [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hJD, Matrix.mul_zero]
  have hD0 : D = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp hDD
  exact (sub_eq_zero.mp hD0).symm

/-- `naturalGradProj J` is idempotent: `Q * Q = Q`. -/
@[simp] theorem naturalGradProj_mul_self {q p : Type*} [Fintype q] [Fintype p]
    (J : Matrix q p ℝ) :
    naturalGradProj J * naturalGradProj J = naturalGradProj J := by
  calc naturalGradProj J * naturalGradProj J
      = naturalGradProj J * (J * (Jᵀ * J).pinv * Jᵀ) := by rw [naturalGradProj_def]
    _ = (naturalGradProj J * J) * (Jᵀ * J).pinv * Jᵀ := by simp only [Matrix.mul_assoc]
    _ = J * (Jᵀ * J).pinv * Jᵀ := by rw [naturalGradProj_mul_eq]
    _ = naturalGradProj J := by rfl

/-- The range of `(naturalGradProj J).mulVecLin` equals `LinearMap.range J.mulVecLin`, so
`naturalGradProj J` is the orthogonal projection onto `range(∂Φ)`. -/
@[simp] theorem range_mulVecLin_naturalGradProj {q p : Type*} [Fintype q] [Fintype p]
    (J : Matrix q p ℝ) :
    LinearMap.range (naturalGradProj J).mulVecLin = LinearMap.range J.mulVecLin := by
  refine le_antisymm ?_ ?_
  · have hfac : naturalGradProj J = J * ((Jᵀ * J).pinv * Jᵀ) := by
      rw [naturalGradProj_def, Matrix.mul_assoc]
    rw [hfac, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · conv_lhs => rw [← naturalGradProj_mul_eq J]
    rw [Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _

/-- `naturalGradProj J` acts as the identity on every vector in `range(J)`. -/
theorem naturalGradProj_mulVec_of_mem_range {q p : Type*} [Fintype q] [Fintype p]
    (J : Matrix q p ℝ) {v : q → ℝ} (hv : v ∈ LinearMap.range J.mulVecLin) :
    naturalGradProj J *ᵥ v = v := by
  rcases hv with ⟨w, rfl⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, naturalGradProj_mul_eq]

/-- Natural gradient preconditioning `M(θ) = (J(θ)ᵀ * J(θ))⁺` induces the orthogonal projection
flow `d/dt Φ(θ(t)) = -naturalGradProj(J(θ(t))) *ᵥ gradEll(Φ(θ(t)))` in lifted space. -/
theorem natural_gradient_lifted_flow_ode {p q : Type*} [Fintype p] [Fintype q]
    {θ : ℝ → p → ℝ} {Φ : (p → ℝ) → q → ℝ}
    {J : (p → ℝ) → Matrix q p ℝ}
    {gradL : (p → ℝ) → p → ℝ} {gradEll : (q → ℝ) → q → ℝ} {t : ℝ}
    (hθ : HasDerivAt θ (-(((J (θ t))ᵀ * J (θ t)).pinv *ᵥ gradL (θ t))) t)
    (hΦ : HasFDerivAt Φ (J (θ t)).mulVecLin.toContinuousLinearMap (θ t))
    (hgradL : ∀ x, gradL x = (J x)ᵀ *ᵥ gradEll (Φ x)) :
    HasDerivAt (fun s ↦ Φ (θ s))
      (-(naturalGradProj (J (θ t)) *ᵥ gradEll (Φ (θ t)))) t := by
  have hcomp := hΦ.comp_hasDerivAt t hθ
  have hvec : (J (θ t)).mulVecLin.toContinuousLinearMap
      (-(((J (θ t))ᵀ * J (θ t)).pinv *ᵥ gradL (θ t))) =
      -(naturalGradProj (J (θ t)) *ᵥ gradEll (Φ (θ t))) := by
    change J (θ t) *ᵥ (-(((J (θ t))ᵀ * J (θ t)).pinv *ᵥ gradL (θ t))) = _
    rw [hgradL (θ t), Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      naturalGradProj_def]
  rwa [hvec] at hcomp

/-- Matrix NTK decoupling: when the network Jacobian factors as `Df = Z * J`, the empirical NTK
`Df * Dfᵀ` factors as `Z * pathKernel J * Zᵀ`. -/
theorem ntk_decouples_matrix {k q p : Type*} [Fintype q] [Fintype p]
    (Df : Matrix k p ℝ) (Z : Matrix k q ℝ) (J : Matrix q p ℝ) (hDf : Df = Z * J) :
    Df * Dfᵀ = Z * pathKernel J * Zᵀ := by
  rw [hDf, Matrix.transpose_mul, pathKernel_def]
  simp only [Matrix.mul_assoc]

end LiftedDynamics

/-! ### 3. Concrete one-neuron lifted gradient flow ODE -/

section OneNeuronGradientFlow

/-- Vector form `Φ(θ) = ![θ 0 * θ 1, θ 0 * θ 2]` of the one-neuron path-lifting map on
`Fin 3 → ℝ`. -/
def oneNeuronPhiVec (θ : Fin 3 → ℝ) : Fin 2 → ℝ :=
  ![θ 0 * θ 1, θ 0 * θ 2]

/-- Definitional unfolding of `oneNeuronPhiVec`. -/
theorem oneNeuronPhiVec_def (θ : Fin 3 → ℝ) :
    oneNeuronPhiVec θ = ![θ 0 * θ 1, θ 0 * θ 2] := by rfl

/-- First coordinate of `oneNeuronPhiVec θ`. -/
@[simp] theorem oneNeuronPhiVec_zero (θ : Fin 3 → ℝ) :
    oneNeuronPhiVec θ 0 = θ 0 * θ 1 := by rfl

/-- Second coordinate of `oneNeuronPhiVec θ`. -/
@[simp] theorem oneNeuronPhiVec_one (θ : Fin 3 → ℝ) :
    oneNeuronPhiVec θ 1 = θ 0 * θ 2 := by rfl

/-- Exact Jacobian `∂Φ(θ)` of the one-neuron path-lifting map `oneNeuronPhiVec`. -/
def oneNeuronPhiJacobian (θ : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 3) ℝ :=
  ![![θ 1, θ 0, 0], ![θ 2, 0, θ 0]]

/-- Definitional unfolding of `oneNeuronPhiJacobian`. -/
theorem oneNeuronPhiJacobian_def (θ : Fin 3 → ℝ) :
    oneNeuronPhiJacobian θ = ![![θ 1, θ 0, 0], ![θ 2, 0, θ 0]] := by rfl

private lemma hasFDerivAt_proj_fin {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ ↦ y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt

/-- Fréchet differentiability of `oneNeuronPhiVec` with Jacobian `oneNeuronPhiJacobian θ`. -/
theorem oneNeuronPhiVec_hasFDerivAt (θ : Fin 3 → ℝ) :
    HasFDerivAt oneNeuronPhiVec
      (LinearMap.toContinuousLinearMap (oneNeuronPhiJacobian θ).mulVecLin) θ := by
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  · refine ((hasFDerivAt_proj_fin 0 θ).mul (hasFDerivAt_proj_fin 1 θ)).congr_fderiv ?_
    ext dθ
    change _ = (oneNeuronPhiJacobian θ *ᵥ dθ) 0
    simp only [oneNeuronPhiJacobian_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  · refine ((hasFDerivAt_proj_fin 0 θ).mul (hasFDerivAt_proj_fin 2 θ)).congr_fderiv ?_
    ext dθ
    change _ = (oneNeuronPhiJacobian θ *ᵥ dθ) 1
    simp only [oneNeuronPhiJacobian_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring

/-- Explicit closed form of the one-neuron path kernel
`P_θ = ![![θ 0 ^ 2 + θ 1 ^ 2, θ 1 * θ 2], ![θ 1 * θ 2, θ 0 ^ 2 + θ 2 ^ 2]]`. -/
theorem pathKernel_oneNeuronPhiJacobian (θ : Fin 3 → ℝ) :
    pathKernel (oneNeuronPhiJacobian θ) =
      ![![θ 0 ^ 2 + θ 1 ^ 2, θ 1 * θ 2], ![θ 1 * θ 2, θ 0 ^ 2 + θ 2 ^ 2]] := by
  ext i j
  rw [pathKernel_apply, oneNeuronPhiJacobian_def]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three] <;> ring

/-- Chain rule for a composite loss `x ↦ ℓ (oneNeuronPhiVec x)`: its gradient at `x` equals
`(oneNeuronPhiJacobian x)ᵀ *ᵥ gradℓ`. -/
theorem hasFDerivAt_comp_oneNeuronPhiVec {ℓ : (Fin 2 → ℝ) → ℝ} {gradℓ : Fin 2 → ℝ}
    {x : Fin 3 → ℝ}
    (hℓ : HasFDerivAt ℓ (∑ i : Fin 2, gradℓ i •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i) (oneNeuronPhiVec x)) :
    HasFDerivAt (fun y ↦ ℓ (oneNeuronPhiVec y))
      (∑ j : Fin 3, ((oneNeuronPhiJacobian x)ᵀ *ᵥ gradℓ) j •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) x := by
  refine (hℓ.comp x (oneNeuronPhiVec_hasFDerivAt x)).congr_fderiv ?_
  ext dx
  change (∑ i : Fin 2, gradℓ i •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i)
      (oneNeuronPhiJacobian x *ᵥ dx) =
    (∑ j : Fin 3, ((oneNeuronPhiJacobian x)ᵀ *ᵥ gradℓ) j •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) dx
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  change dotProduct gradℓ (oneNeuronPhiJacobian x *ᵥ dx) =
    dotProduct ((oneNeuronPhiJacobian x)ᵀ *ᵥ gradℓ) dx
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

/-- Concrete one-neuron lifted-space gradient flow ODE: for a composite loss `ℓ ∘ oneNeuronPhiVec`
differentiable at `oneNeuronPhiVec (θ t)` with gradient `gradℓ`, parameter-space gradient flow
`θ'(t) = -J(θ(t))ᵀ *ᵥ gradℓ` induces the lifted-space ODE
`d/dt Φ(θ(t)) = -pathKernel(J(θ(t))) *ᵥ gradℓ`. -/
theorem oneNeuron_lifted_gradient_flow_ode {θ : ℝ → Fin 3 → ℝ}
    {ℓ : (Fin 2 → ℝ) → ℝ} {gradℓ : Fin 2 → ℝ} {t : ℝ}
    (hℓ : HasFDerivAt ℓ (∑ i : Fin 2, gradℓ i •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i) (oneNeuronPhiVec (θ t)))
    (hθ : HasDerivAt θ (-((oneNeuronPhiJacobian (θ t))ᵀ *ᵥ gradℓ)) t) :
    HasFDerivAt (fun x ↦ ℓ (oneNeuronPhiVec x))
      (∑ j : Fin 3, ((oneNeuronPhiJacobian (θ t))ᵀ *ᵥ gradℓ) j •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) (θ t) ∧
    HasDerivAt (fun s ↦ oneNeuronPhiVec (θ s))
      (-(pathKernel (oneNeuronPhiJacobian (θ t)) *ᵥ gradℓ)) t := by
  refine ⟨hasFDerivAt_comp_oneNeuronPhiVec hℓ, ?_⟩
  exact lifted_gradient_flow_ode (Φ := oneNeuronPhiVec) (J := oneNeuronPhiJacobian)
    (gradL := fun x ↦ (oneNeuronPhiJacobian x)ᵀ *ᵥ gradℓ) (gradEll := fun _ ↦ gradℓ)
    hθ (oneNeuronPhiVec_hasFDerivAt (θ t)) (fun _ ↦ rfl)

/-- Vector-form factorization of `oneNeuronEmpiricalLoss` through `oneNeuronPhiVec` on
`{θ : Fin 3 → ℝ | 0 < θ 0}`. -/
theorem oneNeuronEmpiricalLoss_eq_lifted_vec {n : ℕ} (xs ys : Fin n → ℝ)
    {θ : Fin 3 → ℝ} (hu : 0 < θ 0) :
    oneNeuronEmpiricalLoss xs ys (θ 0, θ 1, θ 2) =
      oneNeuronLiftedLoss xs ys (oneNeuronPhiVec θ 0, oneNeuronPhiVec θ 1) := by
  simpa [oneNeuronPhi_def, oneNeuronPhiVec_zero, oneNeuronPhiVec_one] using
    oneNeuronEmpiricalLoss_eq_lifted xs ys (θ := (θ 0, θ 1, θ 2)) hu

/-- Direct corollary for gradient flow on `oneNeuronEmpiricalLoss` in the open half-space
`{θ : Fin 3 → ℝ | 0 < θ 0}`: whenever the lifted loss is Fréchet differentiable at
`oneNeuronPhiVec (θ t)` with gradient `gradℓ`, the empirical loss has parameter gradient
`(oneNeuronPhiJacobian (θ t))ᵀ *ᵥ gradℓ` at `θ t` and parameter gradient flow induces the
path-kernel ODE in lifted space. -/
theorem oneNeuronEmpiricalLoss_gradient_flow_ode {n : ℕ} (xs ys : Fin n → ℝ)
    {θ : ℝ → Fin 3 → ℝ} {gradℓ : Fin 2 → ℝ} {t : ℝ}
    (hu : 0 < θ t 0)
    (hℓ : HasFDerivAt (fun φ : Fin 2 → ℝ ↦ oneNeuronLiftedLoss xs ys (φ 0, φ 1))
      (∑ i : Fin 2, gradℓ i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i) (oneNeuronPhiVec (θ t)))
    (hθ : HasDerivAt θ (-((oneNeuronPhiJacobian (θ t))ᵀ *ᵥ gradℓ)) t) :
    HasFDerivAt (fun x : Fin 3 → ℝ ↦ oneNeuronEmpiricalLoss xs ys (x 0, x 1, x 2))
      (∑ j : Fin 3, ((oneNeuronPhiJacobian (θ t))ᵀ *ᵥ gradℓ) j •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) (θ t) ∧
    HasDerivAt (fun s ↦ oneNeuronPhiVec (θ s))
      (-(pathKernel (oneNeuronPhiJacobian (θ t)) *ᵥ gradℓ)) t := by
  obtain ⟨hcomp, hode⟩ := oneNeuron_lifted_gradient_flow_ode hℓ hθ
  refine ⟨?_, hode⟩
  have hopen : IsOpen {x : Fin 3 → ℝ | 0 < x 0} :=
    isOpen_lt continuous_const (continuous_apply 0)
  have hev : (fun x : Fin 3 → ℝ ↦ oneNeuronEmpiricalLoss xs ys (x 0, x 1, x 2)) =ᶠ[nhds (θ t)]
      fun x : Fin 3 → ℝ ↦ oneNeuronLiftedLoss xs ys (oneNeuronPhiVec x 0, oneNeuronPhiVec x 1) := by
    filter_upwards [hopen.mem_nhds hu] with x hx
    exact oneNeuronEmpiricalLoss_eq_lifted_vec xs ys hx
  exact hcomp.congr_of_eventuallyEq hev

end OneNeuronGradientFlow

end

end Papers.arxiv_2602_19799
