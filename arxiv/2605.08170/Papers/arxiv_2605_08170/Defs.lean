module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicole Hao, "Quantitative Sobolev
   Approximation Bounds for Neural Operators with Empirical Validation on Burgers Equation",
   arXiv:2605.08170 (v2), https://arxiv.org/abs/2605.08170. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Analysis.Complex.Norm

/-!
# Shared Neural Operator and Discrete Periodic `H^1` Definitions

This module collects the lightweight shared operator structures and discrete periodic `H^1`
definitions for Nicole Hao, *Quantitative Sobolev Approximation Bounds for Neural Operators with
Empirical Validation on Burgers' Equation* (`arXiv:2605.08170v2`), equipped with evaluation and
unfolding APIs:

* `FiniteRankNeuralOperator`: finite-rank ReLU neural operator (`Section 3`, eq. (1)) with
  `inModes`, `outModes`, `paramCount`, `eval`, and `continuous_eval`.
* `complexRelu`: componentwise ReLU on `ℂ` (`Appendix B`).
* `discretePeriodicL2Inner`, `discretePeriodicL2NormSq`, `discretePeriodicDeriv`,
  `discretePeriodicH1Inner`, `discretePeriodicH1NormSq`: discrete periodic `H^1` norm
  (`Section 6.1`).

## Main declarations

* `Papers.arxiv_2605_08170.FiniteRankNeuralOperator`: Section 3 finite-rank ReLU operator.
* `Papers.arxiv_2605_08170.complexRelu`: componentwise complex ReLU activation.
* `Papers.arxiv_2605_08170.discretePeriodicH1NormSq`: Section 6.1 discrete periodic `H^1` norm.

## Source correspondence

* Section 3 (, eq. (1), `main.tex:197-199`): `FiniteRankNeuralOperator`.
* Appendix B (, `main.tex:925-955`): `complexRelu`.
* Section 6.1 (`Experimental Setup`, `main.tex:435-445`): `discretePeriodicL2Inner`,
  `discretePeriodicL2NormSq`, `discretePeriodicDeriv`, `discretePeriodicH1Inner`,
  `discretePeriodicH1NormSq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_08170

open Metric Set TopologicalSpace
open scoped InnerProductSpace NNReal

/-! ### Section 1: Finite-Rank ReLU Neural Operators (`Section 3`, eq. (1)) -/

section FiniteRankOperator

/-- **Finite-Rank ReLU Neural Operator (`Section 3`, eq. (1))**:
an encoder-network-decoder operator `𝒢_θ : X → Y` given by
`𝒢_θ(f) = ∑_{j=1}^M g_{j,θ}(c_N(f)) ψ_j`, where `c_N(f) = (⟪φ_i, f⟫_ℝ)_{i}` encodes `f` against
`N = net.inDim` input modes `φ_i ∈ X`, `net` is a feedforward ReLU neural network mapping
`ℝ^N → ℝ^M`, and `ψ_j ∈ Y` are `M = net.outDim` output reconstruction modes. -/
structure FiniteRankNeuralOperator (X Y : Type*)
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [AddCommMonoid Y] [Module ℝ Y] where
  /-- Feedforward ReLU neural network `g_θ : ℝ^N → ℝ^M` acting on modal coefficients. -/
  net : NeuralNetwork.ANN
  /-- Input encoder modes `{φ_i} ⊂ X` indexed by `Fin net.inDim`. -/
  encoder : Fin net.inDim → X
  /-- Output reconstruction modes `{ψ_j} ⊂ Y` indexed by `Fin net.outDim`. -/
  decoder : Fin net.outDim → Y

namespace FiniteRankNeuralOperator

/-- Number of input modal features `N = G.net.inDim`. -/
def inModes {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [AddCommMonoid Y] [Module ℝ Y] (G : FiniteRankNeuralOperator X Y) : ℕ :=
  G.net.inDim

lemma inModes_def {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [AddCommMonoid Y] [Module ℝ Y] (G : FiniteRankNeuralOperator X Y) :
    G.inModes = G.net.inDim := by
  rfl

/-- Number of output reconstruction modes `M = G.net.outDim`. -/
def outModes {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [AddCommMonoid Y] [Module ℝ Y] (G : FiniteRankNeuralOperator X Y) : ℕ :=
  G.net.outDim

lemma outModes_def {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [AddCommMonoid Y] [Module ℝ Y] (G : FiniteRankNeuralOperator X Y) :
    G.outModes = G.net.outDim := by
  rfl

/-- Total number of trainable scalar weights and biases `G.net.paramCount` in the finite-rank
neural operator (`Section 4`). -/
def paramCount {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [AddCommMonoid Y] [Module ℝ Y] (G : FiniteRankNeuralOperator X Y) : ℕ :=
  G.net.paramCount

lemma paramCount_def {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [AddCommMonoid Y] [Module ℝ Y] (G : FiniteRankNeuralOperator X Y) :
    G.paramCount = G.net.paramCount := by
  rfl

/-- Evaluate a `FiniteRankNeuralOperator` at `f ∈ X` (`Section 3`, eq. (1)):
`𝒢_θ(f) = ∑ j, net.realize relu (fun i ↦ ⟪φ_i, f⟫_ℝ) j • ψ_j`. -/
def eval {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [AddCommMonoid Y] [Module ℝ Y] (G : FiniteRankNeuralOperator X Y) (f : X) : Y :=
  ∑ j : Fin G.net.outDim,
    G.net.realize NeuralNetwork.relu (fun i : Fin G.net.inDim ↦ ⟪G.encoder i, f⟫_ℝ) j •
      G.decoder j

lemma eval_def {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [AddCommMonoid Y] [Module ℝ Y] (G : FiniteRankNeuralOperator X Y) (f : X) :
    G.eval f =
      ∑ j : Fin G.net.outDim,
        G.net.realize NeuralNetwork.relu (fun i : Fin G.net.inDim ↦ ⟪G.encoder i, f⟫_ℝ) j •
          G.decoder j := by
  rfl

@[simp]
lemma eval_apply {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [AddCommMonoid Y] [Module ℝ Y] (G : FiniteRankNeuralOperator X Y) (f : X) :
    G.eval f =
      ∑ j : Fin G.net.outDim,
        G.net.realize NeuralNetwork.relu (fun i : Fin G.net.inDim ↦ ⟪G.encoder i, f⟫_ℝ) j •
          G.decoder j := by
  rfl

/-- Every `FiniteRankNeuralOperator` defines a continuous operator `X → Y`. -/
theorem continuous_eval {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [AddCommMonoid Y] [Module ℝ Y] [TopologicalSpace Y] [ContinuousAdd Y] [ContinuousSMul ℝ Y]
    (G : FiniteRankNeuralOperator X Y) : Continuous G.eval := by
  have henc : Continuous (fun f : X ↦ (fun i : Fin G.net.inDim ↦ ⟪G.encoder i, f⟫_ℝ)) :=
    continuous_pi fun i ↦ continuous_const.inner continuous_id
  have hnet : Continuous (G.net.realize NeuralNetwork.relu) :=
    G.net.continuous_realize NeuralNetwork.continuous_relu
  have hterm : ∀ j : Fin G.net.outDim, Continuous fun f : X ↦
      G.net.realize NeuralNetwork.relu (fun i : Fin G.net.inDim ↦ ⟪G.encoder i, f⟫_ℝ) j •
        G.decoder j := fun j ↦
    ((continuous_apply j).comp (hnet.comp henc)).smul continuous_const
  change Continuous fun f : X ↦ ∑ j ∈ (Finset.univ : Finset (Fin G.net.outDim)),
    G.net.realize NeuralNetwork.relu (fun i : Fin G.net.inDim ↦ ⟪G.encoder i, f⟫_ℝ) j •
      G.decoder j
  induction (Finset.univ : Finset (Fin G.net.outDim)) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (hterm j).add ih

/-- Non-vacuity witness: on `ℝ`, there exists a nontrivial `FiniteRankNeuralOperator` with positive
parameter count `4` realizing `x ↦ relu x`. -/
theorem exists_nontrivial_real :
    ∃ G : FiniteRankNeuralOperator ℝ ℝ, 0 < G.paramCount ∧ G.eval 1 = 1 := by
  let W₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let W₂ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let G : FiniteRankNeuralOperator ℝ ℝ :=
    { net := ⟨1, 1, NeuralNetwork.ANNChain.cons ⟨W₁, 0⟩ (NeuralNetwork.ANNChain.single ⟨W₂, 0⟩)⟩
      encoder := fun _ ↦ (1 : ℝ)
      decoder := fun _ ↦ (1 : ℝ) }
  refine ⟨G, ?_, ?_⟩
  · rw [paramCount_def]
    simp [G, NeuralNetwork.ANN.paramCount_mk, NeuralNetwork.ANNChain.paramCount_cons,
      NeuralNetwork.ANNChain.paramCount_single]
  · simp [G, eval_apply, W₁, W₂, NeuralNetwork.ANN.realize_mk,
      NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single,
      NeuralNetwork.AffineLayer.eval_apply, NeuralNetwork.multidimAct_apply,
      NeuralNetwork.relu_eq_self_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1)]

end FiniteRankNeuralOperator

end FiniteRankOperator

/-! ### Section 2: Componentwise Complex ReLU (`Appendix B`) -/

section ComplexRelu

/-- Componentwise rectifier activation on `ℂ` applying `NeuralNetwork.relu` to real and imaginary
parts. -/
def complexRelu (z : ℂ) : ℂ :=
  ⟨NeuralNetwork.relu z.re, NeuralNetwork.relu z.im⟩

theorem complexRelu_def (z : ℂ) :
    complexRelu z = ⟨NeuralNetwork.relu z.re, NeuralNetwork.relu z.im⟩ := by
  rfl

@[simp]
lemma complexRelu_re (z : ℂ) : (complexRelu z).re = NeuralNetwork.relu z.re := by
  rfl

@[simp]
lemma complexRelu_im (z : ℂ) : (complexRelu z).im = NeuralNetwork.relu z.im := by
  rfl

@[simp]
lemma complexRelu_zero : complexRelu 0 = 0 := by
  apply Complex.ext <;> simp

/-- Componentwise `complexRelu` is `1`-Lipschitz on `ℂ`. -/
theorem lipschitzWith_complexRelu : LipschitzWith 1 complexRelu := by
  have hrelu_lip : ∀ a b : ℝ, |NeuralNetwork.relu a - NeuralNetwork.relu b| ≤ |a - b| := by
    intro a b
    simpa [Real.dist_eq] using NeuralNetwork.lipschitzWith_relu.dist_le_mul a b
  rw [lipschitzWith_iff_dist_le_mul]
  intro z w
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have hre : |NeuralNetwork.relu z.re - NeuralNetwork.relu w.re| ≤ |z.re - w.re| :=
    hrelu_lip z.re w.re
  have him : |NeuralNetwork.relu z.im - NeuralNetwork.relu w.im| ≤ |z.im - w.im| :=
    hrelu_lip z.im w.im
  have hsq : ‖complexRelu z - complexRelu w‖ ^ 2 ≤ ‖z - w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, complexRelu_re, complexRelu_im]
    nlinarith [sq_abs (NeuralNetwork.relu z.re - NeuralNetwork.relu w.re),
      sq_abs (NeuralNetwork.relu z.im - NeuralNetwork.relu w.im),
      sq_abs (z.re - w.re), sq_abs (z.im - w.im),
      abs_nonneg (NeuralNetwork.relu z.re - NeuralNetwork.relu w.re),
      abs_nonneg (NeuralNetwork.relu z.im - NeuralNetwork.relu w.im),
      abs_nonneg (z.re - w.re), abs_nonneg (z.im - w.im)]
  nlinarith [norm_nonneg (complexRelu z - complexRelu w), norm_nonneg (z - w)]

end ComplexRelu

/-! ### Section 3: Discrete Periodic `H^1` Norm (`Section 6.1`) -/

section DiscretePeriodicH1Defs

/-- Discrete periodic `L^2` inner product `(1 / N) ∑_{j ∈ ZMod N} u_j v_j` on a uniform grid of
`N` points (`Section 6.1`). -/
def discretePeriodicL2Inner {N : ℕ} [NeZero N] (u v : ZMod N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ j : ZMod N, u j * v j

theorem discretePeriodicL2Inner_def {N : ℕ} [NeZero N] (u v : ZMod N → ℝ) :
    discretePeriodicL2Inner u v = (1 / (N : ℝ)) * ∑ j : ZMod N, u j * v j := by
  rfl

/-- Discrete periodic `L^2` norm squared `(1 / N) ∑_{j ∈ ZMod N} u_j^2` (`Section 6.1`). -/
def discretePeriodicL2NormSq {N : ℕ} [NeZero N] (u : ZMod N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ j : ZMod N, (u j) ^ 2

theorem discretePeriodicL2NormSq_def {N : ℕ} [NeZero N] (u : ZMod N → ℝ) :
    discretePeriodicL2NormSq u = (1 / (N : ℝ)) * ∑ j : ZMod N, (u j) ^ 2 := by
  rfl

/-- Periodic forward finite-difference derivative `(∂_x u)_j = N (u_{j+1} - u_j)` with grid
spacing `h = 1 / N` (`Section 6.1`). -/
def discretePeriodicDeriv {N : ℕ} (u : ZMod N → ℝ) (j : ZMod N) : ℝ :=
  (N : ℝ) * (u (j + 1) - u j)

theorem discretePeriodicDeriv_def {N : ℕ} (u : ZMod N → ℝ) (j : ZMod N) :
    discretePeriodicDeriv u j = (N : ℝ) * (u (j + 1) - u j) := by
  rfl

/-- Discrete periodic `H^1` inner product `⟪u, v⟫_{L^2} + ⟪∂_x u, ∂_x v⟫_{L^2}` (`Section 6.1`). -/
def discretePeriodicH1Inner {N : ℕ} [NeZero N] (u v : ZMod N → ℝ) : ℝ :=
  discretePeriodicL2Inner u v +
    discretePeriodicL2Inner (discretePeriodicDeriv u) (discretePeriodicDeriv v)

theorem discretePeriodicH1Inner_def {N : ℕ} [NeZero N] (u v : ZMod N → ℝ) :
    discretePeriodicH1Inner u v =
      discretePeriodicL2Inner u v +
        discretePeriodicL2Inner (discretePeriodicDeriv u) (discretePeriodicDeriv v) := by
  rfl

/-- Discrete periodic `H^1` norm squared `‖u‖_{L^2}^2 + ‖∂_x u‖_{L^2}^2` (`Section 6.1`). -/
def discretePeriodicH1NormSq {N : ℕ} [NeZero N] (u : ZMod N → ℝ) : ℝ :=
  discretePeriodicL2NormSq u + discretePeriodicL2NormSq (discretePeriodicDeriv u)

theorem discretePeriodicH1NormSq_def {N : ℕ} [NeZero N] (u : ZMod N → ℝ) :
    discretePeriodicH1NormSq u =
      discretePeriodicL2NormSq u + discretePeriodicL2NormSq (discretePeriodicDeriv u) := by
  rfl

end DiscretePeriodicH1Defs

end Papers.arxiv_2605_08170
