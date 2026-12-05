/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Cheng, Lili Ju, Zhonghua Qiao, Xiaoping
   Zhang, "Generalized Transferable Neural Networks for Steady-State Partial Differential
   Equations", arXiv:2604.03020v1, https://arxiv.org/abs/2604.03020v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.ShallowNetwork.Basic
public import PaperLib.NumericalAnalysis.Approximation.RelativeL2Error
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Generalized Transferable Neural Networks: Core Definitions

This module establishes the core mathematical definitions for steady-state PDE residual
minimization, shallow Transferable Neural Networks (TransNet), multi-hidden-layer Generalized
Transferable Neural Networks (GTransNet), their realization as feedforward `NeuralNetwork.ANN`
architectures with smooth `Real.tanh` activations, and empirical relative `L²` errors.

## Main declarations

- **Steady-state PDE residuals, weights, and least-squares matrices**:
  `Papers.arxiv_2604_03020.IsSteadyPDESol`, `Papers.arxiv_2604_03020.CollocationGrid`,
  `Papers.arxiv_2604_03020.residualLoss`, `Papers.arxiv_2604_03020.residualLoss_eq_pinn`,
  `Papers.arxiv_2604_03020.interiorWeightDenom`,
  `Papers.arxiv_2604_03020.adaptiveInteriorWeight`,
  `Papers.arxiv_2604_03020.boundaryWeightDenom`,
  `Papers.arxiv_2604_03020.adaptiveBoundaryWeight`,
  `Papers.arxiv_2604_03020.lsMatrix`, `Papers.arxiv_2604_03020.lsRhs`,
  `Papers.arxiv_2604_03020.weightedLsMatrix`, `Papers.arxiv_2604_03020.weightedLsRhs`,
  `Papers.arxiv_2604_03020.relativeL2Error`.
- **Shallow networks and TransNet**:
  `Papers.arxiv_2604_03020.ShallowNet`, `Papers.arxiv_2604_03020.ShallowNet.hiddenUnit`,
  `Papers.arxiv_2604_03020.ShallowNet.eval`, `Papers.arxiv_2604_03020.ShallowNet.toANN`,
  `Papers.arxiv_2604_03020.ShallowNet.contDiff_eval_tanh`,
  `Papers.arxiv_2604_03020.TransNet`, `Papers.arxiv_2604_03020.TransNet.toShallowNet`,
  `Papers.arxiv_2604_03020.TransNet.eval`, `Papers.arxiv_2604_03020.hyperplaneDist`,
  `Papers.arxiv_2604_03020.centeredHyperplaneDist`,
  `Papers.arxiv_2604_03020.neuronDensity`,
  `Papers.arxiv_2604_03020.centeredNeuronDensity`.
- **Multi-hidden-layer GTransNet**:
  `Papers.arxiv_2604_03020.GTransNet`, `Papers.arxiv_2604_03020.GTransNet.layerPreAct`,
  `Papers.arxiv_2604_03020.GTransNet.layerAct`, `Papers.arxiv_2604_03020.GTransNet.eval`,
  `Papers.arxiv_2604_03020.GTransNet.toTailChain`,
  `Papers.arxiv_2604_03020.GTransNet.toANN`, `Papers.arxiv_2604_03020.GTransNet.contDiff_eval`.

## Source correspondence

`GTransNet.tex` (`arXiv:2604.03020v1`, Sections 2–4):
- `\eqref{modelp}`: `IsSteadyPDESol`.
- `\eqref{snn}`, `\eqref{eq:psi}`: `ShallowNet`, `ShallowNet.hiddenUnit`, `ShallowNet.eval`.
- `\eqref{eq:optim_SN-o}`, `\eqref{eq:ls}`–`\eqref{eq:w_p}`: `CollocationGrid`, `residualLoss`,
  `interiorWeightDenom`, `adaptiveInteriorWeight`, `boundaryWeightDenom`,
  `adaptiveBoundaryWeight`, `lsMatrix`, `lsRhs`, `weightedLsMatrix`, `weightedLsRhs`.
- `\eqref{eq:TransNet_Init}`, `\eqref{ssp}`: `TransNet`, `TransNet.toShallowNet`.
- Section 2.2 hyperplane distance & density `D_M`: `hyperplaneDist`, `centeredHyperplaneDist`,
  `neuronDensity`, `centeredNeuronDensity`.
- `\eqref{eq:g_transnet}`: `GTransNet`, `GTransNet.layerPreAct`, `GTransNet.layerAct`,
  `GTransNet.eval`.
- Section 4 relative `L²` error: `relativeL2Error`.
-/

@[expose] public section

namespace Papers.arxiv_2604_03020

noncomputable section

open scoped InnerProductSpace Matrix

/-! ### Steady-State PDE Residuals, Adaptive Penalty Weights, and Least-Squares Matrices -/

section PDEProblem

variable {E : Type*}

/-- Classical solution predicate for the steady-state boundary-value problem
`L u = f` on `Ω` and `B u = g` on `frontier Ω`. -/
def IsSteadyPDESol (L : (E → ℝ) → E → ℝ) (B : (E → ℝ) → E → ℝ) (f g : E → ℝ)
    [TopologicalSpace E] (Ω : Set E) (u : E → ℝ) : Prop :=
  (∀ x ∈ Ω, L u x = f x) ∧ (∀ x ∈ frontier Ω, B u x = g x)

lemma isSteadyPDESol_def (L : (E → ℝ) → E → ℝ) (B : (E → ℝ) → E → ℝ) (f g : E → ℝ)
    [TopologicalSpace E] (Ω : Set E) (u : E → ℝ) :
    IsSteadyPDESol L B f g Ω u ↔
      (∀ x ∈ Ω, L u x = f x) ∧ (∀ x ∈ frontier Ω, B u x = g x) :=
  Iff.rfl

/-- Interior and boundary collocation points for discretizing a steady-state PDE residual. -/
@[ext]
structure CollocationGrid (E : Type*) (KInt KBdy : ℕ) where
  /-- Interior collocation points `x_i ∈ Ω`. -/
  interiorPts : Fin KInt → E
  /-- Boundary collocation points `y_j ∈ ∂Ω`. -/
  boundaryPts : Fin KBdy → E

/-- Weighted residual-type loss functional
`lam1 * ∑ i, (L u (x_i) - f (x_i)) ^ 2 + lam2 * ∑ j, (B u (y_j) - g (y_j)) ^ 2`. -/
def residualLoss {KInt KBdy : ℕ} (L : (E → ℝ) → E → ℝ) (B : (E → ℝ) → E → ℝ)
    (f g : E → ℝ) (grid : CollocationGrid E KInt KBdy) (lam1 lam2 : ℝ) (u : E → ℝ) : ℝ :=
  lam1 * ∑ i : Fin KInt, (L u (grid.interiorPts i) - f (grid.interiorPts i)) ^ 2 +
    lam2 * ∑ j : Fin KBdy, (B u (grid.boundaryPts j) - g (grid.boundaryPts j)) ^ 2

lemma residualLoss_def {KInt KBdy : ℕ} (L : (E → ℝ) → E → ℝ) (B : (E → ℝ) → E → ℝ)
    (f g : E → ℝ) (grid : CollocationGrid E KInt KBdy) (lam1 lam2 : ℝ) (u : E → ℝ) :
    residualLoss L B f g grid lam1 lam2 u =
      lam1 * ∑ i : Fin KInt, (L u (grid.interiorPts i) - f (grid.interiorPts i)) ^ 2 +
        lam2 * ∑ j : Fin KBdy, (B u (grid.boundaryPts j) - g (grid.boundaryPts j)) ^ 2 :=
  rfl

lemma residualLoss_nonneg {KInt KBdy : ℕ} (L : (E → ℝ) → E → ℝ) (B : (E → ℝ) → E → ℝ)
    (f g : E → ℝ) (grid : CollocationGrid E KInt KBdy) {lam1 lam2 : ℝ}
    (h1 : 0 ≤ lam1) (h2 : 0 ≤ lam2) (u : E → ℝ) :
    0 ≤ residualLoss L B f g grid lam1 lam2 u :=
  add_nonneg (mul_nonneg h1 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (mul_nonneg h2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Express `residualLoss` in terms of `NeuralNetwork.physicsLoss` and
`NeuralNetwork.boundaryLoss` weighted by grid cardinalities. -/
theorem residualLoss_eq_pinn {KInt KBdy : ℕ} [NeZero KInt] [NeZero KBdy]
    (L : (E → ℝ) → E → ℝ) (B : (E → ℝ) → E → ℝ) (f g : E → ℝ)
    (grid : CollocationGrid E KInt KBdy) (lam1 lam2 : ℝ) (u : E → ℝ) :
    residualLoss L B f g grid lam1 lam2 u =
      (lam1 * (KInt : ℝ)) * NeuralNetwork.physicsLoss L f grid.interiorPts u +
        (lam2 * (KBdy : ℝ)) * NeuralNetwork.boundaryLoss B g grid.boundaryPts u := by
  have hK1 : (KInt : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne KInt)
  have hK2 : (KBdy : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne KBdy)
  rw [residualLoss_def, NeuralNetwork.physicsLoss_def, NeuralNetwork.boundaryLoss_def]
  simp only [NeuralNetwork.physicsResidual_apply, Real.norm_eq_abs, sq_abs, Fintype.card_fin]
  field_simp [hK1, hK2]

/-- Maximum interior magnitude `max_i max (max_j |L (basis j) (pts i)|) |f (pts i)|` for
adaptive interior penalty scaling. -/
def interiorWeightDenom {KInt M : ℕ} [NeZero KInt] [NeZero M]
    (L : (E → ℝ) → E → ℝ) (f : E → ℝ) (pts : Fin KInt → E) (basis : Fin M → E → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : Fin KInt ↦
    max (Finset.univ.sup' Finset.univ_nonempty fun j : Fin M ↦ |L (basis j) (pts i)|) |f (pts i)|

lemma interiorWeightDenom_def {KInt M : ℕ} [NeZero KInt] [NeZero M]
    (L : (E → ℝ) → E → ℝ) (f : E → ℝ) (pts : Fin KInt → E) (basis : Fin M → E → ℝ) :
    interiorWeightDenom L f pts basis =
      Finset.univ.sup' Finset.univ_nonempty fun i : Fin KInt ↦
        max (Finset.univ.sup' Finset.univ_nonempty fun j : Fin M ↦ |L (basis j) (pts i)|)
          |f (pts i)| :=
  rfl

/-- Adaptive interior penalty weight `λ₁ = (interiorWeightDenom L f pts basis)⁻¹`. -/
def adaptiveInteriorWeight {KInt M : ℕ} [NeZero KInt] [NeZero M]
    (L : (E → ℝ) → E → ℝ) (f : E → ℝ) (pts : Fin KInt → E) (basis : Fin M → E → ℝ) : ℝ :=
  (interiorWeightDenom L f pts basis)⁻¹

lemma adaptiveInteriorWeight_def {KInt M : ℕ} [NeZero KInt] [NeZero M]
    (L : (E → ℝ) → E → ℝ) (f : E → ℝ) (pts : Fin KInt → E) (basis : Fin M → E → ℝ) :
    adaptiveInteriorWeight L f pts basis = (interiorWeightDenom L f pts basis)⁻¹ :=
  rfl

/-- Maximum boundary magnitude `max_i max (max_j |B (basis j) (pts i)|) |g (pts i)|` for
adaptive boundary penalty scaling. -/
def boundaryWeightDenom {KBdy M : ℕ} [NeZero KBdy] [NeZero M]
    (B : (E → ℝ) → E → ℝ) (g : E → ℝ) (pts : Fin KBdy → E) (basis : Fin M → E → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : Fin KBdy ↦
    max (Finset.univ.sup' Finset.univ_nonempty fun j : Fin M ↦ |B (basis j) (pts i)|) |g (pts i)|

lemma boundaryWeightDenom_def {KBdy M : ℕ} [NeZero KBdy] [NeZero M]
    (B : (E → ℝ) → E → ℝ) (g : E → ℝ) (pts : Fin KBdy → E) (basis : Fin M → E → ℝ) :
    boundaryWeightDenom B g pts basis =
      Finset.univ.sup' Finset.univ_nonempty fun i : Fin KBdy ↦
        max (Finset.univ.sup' Finset.univ_nonempty fun j : Fin M ↦ |B (basis j) (pts i)|)
          |g (pts i)| :=
  rfl

/-- Adaptive boundary penalty weight `λ₂ = (boundaryWeightDenom B g pts basis)⁻¹`. -/
def adaptiveBoundaryWeight {KBdy M : ℕ} [NeZero KBdy] [NeZero M]
    (B : (E → ℝ) → E → ℝ) (g : E → ℝ) (pts : Fin KBdy → E) (basis : Fin M → E → ℝ) : ℝ :=
  (boundaryWeightDenom B g pts basis)⁻¹

lemma adaptiveBoundaryWeight_def {KBdy M : ℕ} [NeZero KBdy] [NeZero M]
    (B : (E → ℝ) → E → ℝ) (g : E → ℝ) (pts : Fin KBdy → E) (basis : Fin M → E → ℝ) :
    adaptiveBoundaryWeight B g pts basis = (boundaryWeightDenom B g pts basis)⁻¹ :=
  rfl

/-- Unweighted collocation matrix `[F_pde; F_bdy]` indexed by `Fin KInt ⊕ Fin KBdy` and
`Fin M`. -/
def lsMatrix {KInt KBdy M : ℕ} (L : (E → ℝ) → E → ℝ) (B : (E → ℝ) → E → ℝ)
    (grid : CollocationGrid E KInt KBdy) (basis : Fin M → E → ℝ) :
    Matrix (Fin KInt ⊕ Fin KBdy) (Fin M) ℝ :=
  Matrix.of fun r m ↦ match r with
    | Sum.inl i => L (basis m) (grid.interiorPts i)
    | Sum.inr j => B (basis m) (grid.boundaryPts j)

lemma lsMatrix_def {KInt KBdy M : ℕ} (L : (E → ℝ) → E → ℝ) (B : (E → ℝ) → E → ℝ)
    (grid : CollocationGrid E KInt KBdy) (basis : Fin M → E → ℝ) :
    lsMatrix L B grid basis = Matrix.of fun r m ↦ match r with
      | Sum.inl i => L (basis m) (grid.interiorPts i)
      | Sum.inr j => B (basis m) (grid.boundaryPts j) :=
  rfl

@[simp, grind =]
lemma lsMatrix_inl {KInt KBdy M : ℕ} (L : (E → ℝ) → E → ℝ) (B : (E → ℝ) → E → ℝ)
    (grid : CollocationGrid E KInt KBdy) (basis : Fin M → E → ℝ)
    (i : Fin KInt) (m : Fin M) :
    lsMatrix L B grid basis (Sum.inl i) m = L (basis m) (grid.interiorPts i) :=
  rfl

@[simp, grind =]
lemma lsMatrix_inr {KInt KBdy M : ℕ} (L : (E → ℝ) → E → ℝ) (B : (E → ℝ) → E → ℝ)
    (grid : CollocationGrid E KInt KBdy) (basis : Fin M → E → ℝ)
    (j : Fin KBdy) (m : Fin M) :
    lsMatrix L B grid basis (Sum.inr j) m = B (basis m) (grid.boundaryPts j) :=
  rfl

/-- Unweighted collocation right-hand side vector `[f; g]` in
`EuclideanSpace ℝ (Fin KInt ⊕ Fin KBdy)`. -/
def lsRhs {KInt KBdy : ℕ} (f g : E → ℝ) (grid : CollocationGrid E KInt KBdy) :
    EuclideanSpace ℝ (Fin KInt ⊕ Fin KBdy) :=
  WithLp.toLp 2 fun r ↦ match r with
    | Sum.inl i => f (grid.interiorPts i)
    | Sum.inr j => g (grid.boundaryPts j)

@[simp, grind =]
lemma lsRhs_inl {KInt KBdy : ℕ} (f g : E → ℝ) (grid : CollocationGrid E KInt KBdy)
    (i : Fin KInt) :
    lsRhs f g grid (Sum.inl i) = f (grid.interiorPts i) :=
  rfl

@[simp, grind =]
lemma lsRhs_inr {KInt KBdy : ℕ} (f g : E → ℝ) (grid : CollocationGrid E KInt KBdy)
    (j : Fin KBdy) :
    lsRhs f g grid (Sum.inr j) = g (grid.boundaryPts j) :=
  rfl

/-- Row-weighted collocation matrix `[w1 * F_pde; w2 * F_bdy]`. -/
def weightedLsMatrix {KInt KBdy M : ℕ} (w1 w2 : ℝ) (L : (E → ℝ) → E → ℝ)
    (B : (E → ℝ) → E → ℝ) (grid : CollocationGrid E KInt KBdy) (basis : Fin M → E → ℝ) :
    Matrix (Fin KInt ⊕ Fin KBdy) (Fin M) ℝ :=
  Matrix.of fun r m ↦ match r with
    | Sum.inl i => w1 * L (basis m) (grid.interiorPts i)
    | Sum.inr j => w2 * B (basis m) (grid.boundaryPts j)

@[simp, grind =]
lemma weightedLsMatrix_inl {KInt KBdy M : ℕ} (w1 w2 : ℝ) (L : (E → ℝ) → E → ℝ)
    (B : (E → ℝ) → E → ℝ) (grid : CollocationGrid E KInt KBdy) (basis : Fin M → E → ℝ)
    (i : Fin KInt) (m : Fin M) :
    weightedLsMatrix w1 w2 L B grid basis (Sum.inl i) m =
      w1 * L (basis m) (grid.interiorPts i) :=
  rfl

@[simp, grind =]
lemma weightedLsMatrix_inr {KInt KBdy M : ℕ} (w1 w2 : ℝ) (L : (E → ℝ) → E → ℝ)
    (B : (E → ℝ) → E → ℝ) (grid : CollocationGrid E KInt KBdy) (basis : Fin M → E → ℝ)
    (j : Fin KBdy) (m : Fin M) :
    weightedLsMatrix w1 w2 L B grid basis (Sum.inr j) m =
      w2 * B (basis m) (grid.boundaryPts j) :=
  rfl

/-- Row-weighted collocation right-hand side vector `[w1 * f; w2 * g]`. -/
def weightedLsRhs {KInt KBdy : ℕ} (w1 w2 : ℝ) (f g : E → ℝ)
    (grid : CollocationGrid E KInt KBdy) :
    EuclideanSpace ℝ (Fin KInt ⊕ Fin KBdy) :=
  WithLp.toLp 2 fun r ↦ match r with
    | Sum.inl i => w1 * f (grid.interiorPts i)
    | Sum.inr j => w2 * g (grid.boundaryPts j)

@[simp, grind =]
lemma weightedLsRhs_inl {KInt KBdy : ℕ} (w1 w2 : ℝ) (f g : E → ℝ)
    (grid : CollocationGrid E KInt KBdy) (i : Fin KInt) :
    weightedLsRhs w1 w2 f g grid (Sum.inl i) = w1 * f (grid.interiorPts i) :=
  rfl

@[simp, grind =]
lemma weightedLsRhs_inr {KInt KBdy : ℕ} (w1 w2 : ℝ) (f g : E → ℝ)
    (grid : CollocationGrid E KInt KBdy) (j : Fin KBdy) :
    weightedLsRhs w1 w2 f g grid (Sum.inr j) = w2 * g (grid.boundaryPts j) :=
  rfl

/-- Empirical relative `L²` error `‖u - uNN‖₂ / ‖u‖₂` evaluated at test points
`pts : Fin KTest → E`, defined via `NumericalAnalysis.relativeL2Error`. -/
def relativeL2Error {KTest : ℕ} (pts : Fin KTest → E) (u uNN : E → ℝ) : ℝ :=
  NumericalAnalysis.relativeL2Error (fun i ↦ u (pts i)) (fun i ↦ uNN (pts i))

lemma relativeL2Error_def {KTest : ℕ} (pts : Fin KTest → E) (u uNN : E → ℝ) :
    relativeL2Error pts u uNN =
      √(∑ i : Fin KTest, (u (pts i) - uNN (pts i)) ^ 2) /
        √(∑ i : Fin KTest, (u (pts i)) ^ 2) := by
  rw [relativeL2Error, NumericalAnalysis.relativeL2Error_def, NumericalAnalysis.l2GridNorm_def,
    NumericalAnalysis.l2GridNorm_def]
  rfl

lemma relativeL2Error_nonneg {KTest : ℕ} (pts : Fin KTest → E) (u uNN : E → ℝ) :
    0 ≤ relativeL2Error pts u uNN :=
  NumericalAnalysis.relativeL2Error_nonneg _ _

/-- Exact agreement on all test points yields zero empirical relative `L²` error, and conversely
when `u` does not vanish on all test points. -/
theorem relativeL2Error_eq_zero_iff {KTest : ℕ} (pts : Fin KTest → E) (u uNN : E → ℝ)
    (hu : ∃ i : Fin KTest, u (pts i) ≠ 0) :
    relativeL2Error pts u uNN = 0 ↔ ∀ i : Fin KTest, uNN (pts i) = u (pts i) := by
  have hne : (fun i ↦ u (pts i)) ≠ 0 := by
    obtain ⟨i0, hi0⟩ := hu
    exact fun h ↦ hi0 (congrFun h i0)
  rw [relativeL2Error, NumericalAnalysis.relativeL2Error_eq_zero_iff hne, funext_iff]

end PDEProblem

/-! ### Shallow Networks, TransNet Reparameterization, and Hyperplane Density -/

/-- Single-hidden-layer neural network `u_SNN(x) = ∑ m, α_m * σ(⟪w_m, x⟫ + b_m)` without output
bias. -/
@[ext]
structure ShallowNet (E : Type*) (M : ℕ) where
  /-- Hidden-layer weight vectors `w_m ∈ E`. -/
  weight : Fin M → E
  /-- Hidden-layer biases `b_m ∈ ℝ`. -/
  bias : Fin M → ℝ
  /-- Output-layer linear combination weights `α_m ∈ ℝ`. -/
  outWeight : Fin M → ℝ
  /-- Scalar activation function `σ : ℝ → ℝ`. -/
  act : ℝ → ℝ

namespace ShallowNet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Response `ψ_m(x) = σ(⟪w_m, x⟫ + b_m)` of the `m`-th hidden-layer neuron. -/
def hiddenUnit {M : ℕ} (net : ShallowNet E M) (m : Fin M) (x : E) : ℝ :=
  net.act (⟪net.weight m, x⟫_ℝ + net.bias m)

lemma hiddenUnit_def {M : ℕ} (net : ShallowNet E M) (m : Fin M) (x : E) :
    net.hiddenUnit m x = net.act (⟪net.weight m, x⟫_ℝ + net.bias m) :=
  rfl

/-- Scalar evaluation `u_SNN(x) = ∑ m, α_m * ψ_m(x)`. -/
def eval {M : ℕ} (net : ShallowNet E M) (x : E) : ℝ :=
  ∑ m : Fin M, net.outWeight m * net.hiddenUnit m x

lemma eval_def {M : ℕ} (net : ShallowNet E M) (x : E) :
    net.eval x = ∑ m : Fin M, net.outWeight m * net.hiddenUnit m x :=
  rfl

lemma eval_eq_linear_comb {M : ℕ} (net : ShallowNet E M) (α : Fin M → ℝ) (x : E) :
    ({ net with outWeight := α } : ShallowNet E M).eval x =
      ∑ m : Fin M, α m * net.hiddenUnit m x :=
  rfl

/-- Embed a shallow network on `EuclideanSpace ℝ (Fin d)` as a depth-2 `NeuralNetwork.ANN`. -/
def toANN {d M : ℕ} (net : ShallowNet (EuclideanSpace ℝ (Fin d)) M) : NeuralNetwork.ANN :=
  ⟨d, 1, NeuralNetwork.ANNChain.cons
    ⟨Matrix.of fun m j ↦ net.weight m j, net.bias⟩
    (NeuralNetwork.ANNChain.single ⟨Matrix.of fun _ m ↦ net.outWeight m, 0⟩)⟩

@[simp, grind =]
lemma toANN_inDim {d M : ℕ} (net : ShallowNet (EuclideanSpace ℝ (Fin d)) M) :
    net.toANN.inDim = d :=
  rfl

@[simp, grind =]
lemma toANN_outDim {d M : ℕ} (net : ShallowNet (EuclideanSpace ℝ (Fin d)) M) :
    net.toANN.outDim = 1 :=
  rfl

@[simp, grind =]
lemma toANN_length {d M : ℕ} (net : ShallowNet (EuclideanSpace ℝ (Fin d)) M) :
    net.toANN.length = 2 :=
  rfl

@[simp, grind =]
lemma toANN_hiddenLength {d M : ℕ} (net : ShallowNet (EuclideanSpace ℝ (Fin d)) M) :
    net.toANN.hiddenLength = 1 :=
  rfl

/-- Realizing `net.toANN` on `EuclideanSpace ℝ (Fin d)` with activation `net.act` agrees pointwise
with `net.eval`. -/
theorem realizeEuclidScalar_toANN {d M : ℕ}
    (net : ShallowNet (EuclideanSpace ℝ (Fin d)) M) (x : EuclideanSpace ℝ (Fin d)) :
    net.toANN.realizeEuclidScalar net.act rfl rfl x = net.eval x := by
  simp only [NeuralNetwork.ANN.realizeEuclidScalar_def, NeuralNetwork.ANN.realizeAt_rfl,
    NeuralNetwork.ANN.realize_mk, toANN, NeuralNetwork.ANNChain.realize_cons,
    NeuralNetwork.ANNChain.realize_single, NeuralNetwork.AffineLayer.eval_apply,
    Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct, Matrix.of_apply, eval_def, hiddenUnit_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 2
  refine congrArg net.act ?_
  have hsum : (∑ j : Fin d, (net.weight m : EuclideanSpace ℝ (Fin d)) j * x j) =
      ⟪net.weight m, x⟫_ℝ := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply, mul_comm]
  change (∑ j : Fin d, (net.weight m : EuclideanSpace ℝ (Fin d)) j * x j) + net.bias m =
    ⟪net.weight m, x⟫_ℝ + net.bias m
  rw [hsum]

/-- Convert a Euclidean `ShallowNet` to canonical `ShallowNetwork.Params d M`. -/
def toShallowNetworkParams {d M : ℕ}
    (net : ShallowNet (EuclideanSpace ℝ (Fin d)) M) : ShallowNetwork.Params d M where
  dirs := net.weight
  biases := net.bias
  weights := net.outWeight

/-- Euclidean `ShallowNet.eval` agrees pointwise with `ShallowNetwork.eval`. -/
theorem eval_eq_shallowNetwork_eval {d M : ℕ}
    (net : ShallowNet (EuclideanSpace ℝ (Fin d)) M) (x : EuclideanSpace ℝ (Fin d)) :
    net.eval x = ShallowNetwork.eval net.act net.toShallowNetworkParams x := by
  rw [eval_def, ShallowNetwork.eval_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hiddenUnit_def, ShallowNetwork.ridgeAtom_def]
  rfl

/-- Any `Real.tanh`-activated `ShallowNet` on `EuclideanSpace ℝ (Fin d)` is `C^∞` smooth,
deduced directly from `ShallowNetwork.contDiff_eval`. -/
theorem contDiff_eval_tanh {d M : ℕ}
    (net : ShallowNet (EuclideanSpace ℝ (Fin d)) M) (hact : net.act = Real.tanh)
    {k : WithTop ℕ∞} : ContDiff ℝ k net.eval := by
  have heq : net.eval = ShallowNetwork.eval Real.tanh net.toShallowNetworkParams := by
    ext x
    rw [← hact, net.eval_eq_shallowNetwork_eval]
  rw [heq]
  exact ShallowNetwork.contDiff_eval NeuralNetwork.contDiff_tanh net.toShallowNetworkParams

end ShallowNet

/-- Transferable Neural Network (TransNet) parameterized by unit hyperplane directions `a_m`,
offsets `r_m`, shape parameters `γ_m`, ball center `x_c`, and radius `R`. -/
@[ext]
structure TransNet (E : Type*) [NormedAddCommGroup E] (M : ℕ) where
  /-- Unit direction vectors `a_m ∈ S^{d-1}`. -/
  dir : Fin M → Metric.sphere (0 : E) 1
  /-- Hyperplane offset parameters `r_m ∈ ℝ`. -/
  offset : Fin M → ℝ
  /-- Steepness shape parameters `γ_m ∈ ℝ`. -/
  shape : Fin M → ℝ
  /-- Domain-enclosing ball center `x_c ∈ E`. -/
  center : E
  /-- Domain-enclosing ball radius `R ∈ ℝ`. -/
  radius : ℝ
  /-- Output-layer linear combination weights `α_m ∈ ℝ`. -/
  outWeight : Fin M → ℝ
  /-- Scalar activation function `σ : ℝ → ℝ`. -/
  act : ℝ → ℝ

namespace TransNet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Response of the `m`-th TransNet neuron `σ(γ_m (⟪a_m, x - x_c⟫ + R r_m))`. -/
def hiddenUnit {M : ℕ} (net : TransNet E M) (m : Fin M) (x : E) : ℝ :=
  net.act (net.shape m * (⟪(net.dir m : E), x - net.center⟫_ℝ + net.radius * net.offset m))

lemma hiddenUnit_def {M : ℕ} (net : TransNet E M) (m : Fin M) (x : E) :
    net.hiddenUnit m x =
      net.act (net.shape m * (⟪(net.dir m : E), x - net.center⟫_ℝ + net.radius * net.offset m)) :=
  rfl

/-- Scalar evaluation of a TransNet: `∑ m, α_m * hiddenUnit m x`. -/
def eval {M : ℕ} (net : TransNet E M) (x : E) : ℝ :=
  ∑ m : Fin M, net.outWeight m * net.hiddenUnit m x

lemma eval_def {M : ℕ} (net : TransNet E M) (x : E) :
    net.eval x = ∑ m : Fin M, net.outWeight m * net.hiddenUnit m x :=
  rfl

/-- Reparameterization of TransNet as a standard `ShallowNet` with `w_m = γ_m a_m` and
`b_m = γ_m (R r_m - ⟪a_m, x_c⟫)`. -/
def toShallowNet {M : ℕ} (net : TransNet E M) : ShallowNet E M where
  weight m := net.shape m • (net.dir m : E)
  bias m := net.shape m * (net.radius * net.offset m - ⟪(net.dir m : E), net.center⟫_ℝ)
  outWeight := net.outWeight
  act := net.act

@[simp]
lemma toShallowNet_weight {M : ℕ} (net : TransNet E M) (m : Fin M) :
    net.toShallowNet.weight m = net.shape m • (net.dir m : E) :=
  rfl

@[simp]
lemma toShallowNet_bias {M : ℕ} (net : TransNet E M) (m : Fin M) :
    net.toShallowNet.bias m =
      net.shape m * (net.radius * net.offset m - ⟪(net.dir m : E), net.center⟫_ℝ) :=
  rfl

@[simp]
lemma toShallowNet_outWeight {M : ℕ} (net : TransNet E M) :
    net.toShallowNet.outWeight = net.outWeight :=
  rfl

@[simp]
lemma toShallowNet_act {M : ℕ} (net : TransNet E M) :
    net.toShallowNet.act = net.act :=
  rfl

lemma hiddenUnit_eq_toShallowNet {M : ℕ} (net : TransNet E M) (m : Fin M) (x : E) :
    net.hiddenUnit m x = net.toShallowNet.hiddenUnit m x := by
  rw [hiddenUnit_def, ShallowNet.hiddenUnit_def, toShallowNet_weight, toShallowNet_bias,
    toShallowNet_act]
  rw [inner_smul_left, RCLike.conj_to_real, inner_sub_right]
  ring_nf

/-- Evaluation of `net` agrees pointwise with its `ShallowNet` reparameterization. -/
@[simp, grind =]
theorem eval_toShallowNet {M : ℕ} (net : TransNet E M) (x : E) :
    net.toShallowNet.eval x = net.eval x := by
  rw [ShallowNet.eval_def, eval_def, toShallowNet_outWeight]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [net.hiddenUnit_eq_toShallowNet]

/-- Any `Real.tanh`-activated `TransNet` on `EuclideanSpace ℝ (Fin d)` is `C^∞` smooth. -/
theorem contDiff_eval_tanh {d M : ℕ}
    (net : TransNet (EuclideanSpace ℝ (Fin d)) M) (hact : net.act = Real.tanh)
    {k : WithTop ℕ∞} : ContDiff ℝ k net.eval := by
  have heq : net.eval = net.toShallowNet.eval := funext fun x ↦ (net.eval_toShallowNet x).symm
  rw [heq]
  exact net.toShallowNet.contDiff_eval_tanh (by simpa using hact)

end TransNet

section HyperplaneDensity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Distance `|⟪a, y - r a⟫|` from `y` to the hyperplane `{x | ⟪a, x⟫ = r}` for unit `a`. -/
def hyperplaneDist (a : Metric.sphere (0 : E) 1) (r : ℝ) (y : E) : ℝ :=
  |⟪(a : E), y - r • (a : E)⟫_ℝ|

lemma hyperplaneDist_def (a : Metric.sphere (0 : E) 1) (r : ℝ) (y : E) :
    hyperplaneDist a r y = |⟪(a : E), y - r • (a : E)⟫_ℝ| :=
  rfl

@[simp, grind =]
lemma hyperplaneDist_eq_abs_inner_sub (a : Metric.sphere (0 : E) 1) (r : ℝ) (y : E) :
    hyperplaneDist a r y = |⟪(a : E), y⟫_ℝ - r| := by
  have ha1 : ‖(a : E)‖ = 1 := norm_eq_of_mem_sphere a
  have haa : ⟪(a : E), (a : E)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, ha1, one_pow]
  rw [hyperplaneDist_def, inner_sub_right, inner_smul_right, haa, mul_one]

/-- On `EuclideanSpace ℝ (Fin d)`, `hyperplaneDist a r y` equals
`ShallowNetwork.hyperplaneDistance a (-r) y`. -/
theorem hyperplaneDist_eq_shallowNetwork_hyperplaneDistance {d : ℕ}
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (r : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    hyperplaneDist a r y =
      ShallowNetwork.hyperplaneDistance (a : EuclideanSpace ℝ (Fin d)) (-r) y := by
  rw [hyperplaneDist_eq_abs_inner_sub, ShallowNetwork.hyperplaneDistance_def,
    norm_eq_of_mem_sphere a, div_one, sub_eq_add_neg]

/-- Distance `|⟪a, y - (x_c + R r a)⟫|` from `y` to the scaled hyperplane
`⟪a, x - x_c⟫ = R r` in `B_R(x_c)`. -/
def centeredHyperplaneDist (center : E) (R : ℝ) (a : Metric.sphere (0 : E) 1) (r : ℝ) (y : E) :
    ℝ :=
  |⟪(a : E), (y - center) - (R * r) • (a : E)⟫_ℝ|

lemma centeredHyperplaneDist_def (center : E) (R : ℝ) (a : Metric.sphere (0 : E) 1)
    (r : ℝ) (y : E) :
    centeredHyperplaneDist center R a r y =
      |⟪(a : E), (y - center) - (R * r) • (a : E)⟫_ℝ| :=
  rfl

/-- Centered hyperplane distance reduces to unit-ball `hyperplaneDist` under rescaling when
`0 < R`. -/
theorem centeredHyperplaneDist_eq_mul {center : E} {R : ℝ} (hR : 0 < R)
    (a : Metric.sphere (0 : E) 1) (r : ℝ) (y : E) :
    centeredHyperplaneDist center R a r y = R * hyperplaneDist a r (R⁻¹ • (y - center)) := by
  have ha1 : ‖(a : E)‖ = 1 := norm_eq_of_mem_sphere a
  have haa : ⟪(a : E), (a : E)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, ha1, one_pow]
  rw [centeredHyperplaneDist_def, inner_sub_right, inner_smul_right, haa, mul_one,
    hyperplaneDist_eq_abs_inner_sub, inner_smul_right]
  have hlhs : ⟪(a : E), y - center⟫_ℝ - R * r =
      R * (R⁻¹ * ⟪(a : E), y - center⟫_ℝ - r) := by
    field_simp [hR.ne']
  rw [hlhs, abs_mul, abs_of_pos hR]

/-- Empirical neuron density `D_M(y) = (1 / M) * ∑ m, 1_{dist(y, m) < τ}` in `B_1(0)`. -/
def neuronDensity (M : ℕ) (a : Fin M → Metric.sphere (0 : E) 1) (r : Fin M → ℝ) (τ : ℝ)
    (y : E) : ℝ :=
  (1 / (M : ℝ)) * ∑ m : Fin M, if hyperplaneDist (a m) (r m) y < τ then 1 else 0

lemma neuronDensity_def (M : ℕ) (a : Fin M → Metric.sphere (0 : E) 1) (r : Fin M → ℝ) (τ : ℝ)
    (y : E) :
    neuronDensity M a r τ y =
      (1 / (M : ℝ)) * ∑ m : Fin M, if hyperplaneDist (a m) (r m) y < τ then 1 else 0 :=
  rfl

/-- Centered empirical neuron density `D_M^{(R)}(y)` relative to `B_R(x_c)` at physical
radius threshold `R * τ`. -/
def centeredNeuronDensity (M : ℕ) (center : E) (R : ℝ)
    (a : Fin M → Metric.sphere (0 : E) 1) (r : Fin M → ℝ) (τ : ℝ) (y : E) : ℝ :=
  (1 / (M : ℝ)) * ∑ m : Fin M,
    if centeredHyperplaneDist center R (a m) (r m) y < R * τ then 1 else 0

lemma centeredNeuronDensity_def (M : ℕ) (center : E) (R : ℝ)
    (a : Fin M → Metric.sphere (0 : E) 1) (r : Fin M → ℝ) (τ : ℝ) (y : E) :
    centeredNeuronDensity M center R a r τ y =
      (1 / (M : ℝ)) * ∑ m : Fin M,
        if centeredHyperplaneDist center R (a m) (r m) y < R * τ then 1 else 0 :=
  rfl

theorem centeredNeuronDensity_eq_neuronDensity {M : ℕ} {center : E} {R : ℝ} (hR : 0 < R)
    (a : Fin M → Metric.sphere (0 : E) 1) (r : Fin M → ℝ) (τ : ℝ) (y : E) :
    centeredNeuronDensity M center R a r τ y =
      neuronDensity M a r τ (R⁻¹ • (y - center)) := by
  rw [centeredNeuronDensity_def, neuronDensity_def]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp_rw [centeredHyperplaneDist_eq_mul hR, mul_lt_mul_iff_right₀ hR]

end HyperplaneDensity

/-! ### Multi-Hidden-Layer Generalized Transferable Neural Networks (GTransNet) -/

/-- Multi-hidden-layer Generalized Transferable Neural Network (GTransNet) with `L` hidden
layers (typically `2 ≤ L`) of widths `widths 0, ..., widths (L - 1)`, bias-free subsequent hidden
layers, `Real.tanh` hidden activations, and linear output weights `outWeight`. -/
@[ext]
structure GTransNet (E : Type*) [NormedAddCommGroup E] {L : ℕ} [NeZero L]
    (widths : Fin L → ℕ) where
  /-- First hidden-layer unit direction vectors `a_m ∈ S^{d-1}`. -/
  dir : Fin (widths 0) → Metric.sphere (0 : E) 1
  /-- First hidden-layer offsets `r_m ∈ ℝ`. -/
  offset : Fin (widths 0) → ℝ
  /-- First hidden-layer shape parameters `γ_m ∈ ℝ`. -/
  shape : Fin (widths 0) → ℝ
  /-- Domain-enclosing ball center `x_c ∈ E`. -/
  center : E
  /-- Domain-enclosing ball radius `R ∈ ℝ`. -/
  radius : ℝ
  /-- Weight matrices `W_{l+2} ∈ ℝ^{N_{l+1} × N_l}` for hidden layers `2, ..., L`. -/
  weight : (l : Fin (L - 1)) →
    Matrix (Fin (widths ⟨l.1 + 1, by omega⟩)) (Fin (widths ⟨l.1, by omega⟩)) ℝ
  /-- Output-layer linear combination weights `α ∈ ℝ^{N_L}`. -/
  outWeight : Fin (widths ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.zero_lt_one⟩) → ℝ

namespace GTransNet

section LayerEval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pre-activation `φ^{(k+1)}(x)` at 0-based hidden layer `k < L`. For `k = 0`, this is
`γ_i (⟪a_i, x - x_c⟫ + R r_i)`; for `k + 1 < L`, it is `∑_j W_{ij}^{(k+2)} tanh(φ_j^{(k+1)}(x))`. -/
def layerPreAct {L : ℕ} [NeZero L] {widths : Fin L → ℕ} (net : GTransNet E widths) :
    (k : ℕ) → (hk : k < L) → E → Fin (widths ⟨k, hk⟩) → ℝ
  | 0, hk, x, i =>
      let idx : Fin (widths 0) :=
        i.cast (congrArg widths (Fin.ext (rfl : (⟨0, hk⟩ : Fin L).1 = (0 : Fin L).1)))
      net.shape idx * (⟪(net.dir idx : E), x - net.center⟫_ℝ + net.radius * net.offset idx)
  | k + 1, hk, x, i =>
      ∑ j : Fin (widths ⟨k, by omega⟩),
        net.weight ⟨k, by omega⟩ i j * Real.tanh (net.layerPreAct k (by omega) x j)

/-- Hidden-layer activation `ψ^{(k+1)}(x) = tanh(φ^{(k+1)}(x))` at 0-based layer `k < L`. -/
def layerAct {L : ℕ} [NeZero L] {widths : Fin L → ℕ} (net : GTransNet E widths)
    (k : ℕ) (hk : k < L) (x : E) (i : Fin (widths ⟨k, hk⟩)) : ℝ :=
  Real.tanh (net.layerPreAct k hk x i)

@[simp, grind =]
lemma layerAct_eq_tanh {L : ℕ} [NeZero L] {widths : Fin L → ℕ}
    (net : GTransNet E widths) (k : ℕ) (hk : k < L) (x : E) (i : Fin (widths ⟨k, hk⟩)) :
    net.layerAct k hk x i = Real.tanh (net.layerPreAct k hk x i) :=
  rfl

lemma layerPreAct_zero {L : ℕ} [NeZero L] {widths : Fin L → ℕ}
    (net : GTransNet E widths) (x : E) (i : Fin (widths 0)) :
    net.layerPreAct 0 (NeZero.pos L) x i =
      net.shape i * (⟪(net.dir i : E), x - net.center⟫_ℝ + net.radius * net.offset i) :=
  rfl

lemma layerPreAct_succ {L : ℕ} [NeZero L] {widths : Fin L → ℕ}
    (net : GTransNet E widths) (k : ℕ) (hk : k + 1 < L) (x : E)
    (i : Fin (widths ⟨k + 1, hk⟩)) :
    net.layerPreAct (k + 1) hk x i =
      ∑ j : Fin (widths ⟨k, by omega⟩),
        net.weight ⟨k, by omega⟩ i j * net.layerAct k (by omega) x j :=
  rfl

/-- Scalar network output `u_NN(x) = α^T ψ_L(x)` of a `GTransNet`. -/
def eval {L : ℕ} [NeZero L] {widths : Fin L → ℕ} (net : GTransNet E widths) (x : E) : ℝ :=
  ∑ i : Fin (widths ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.zero_lt_one⟩),
    net.outWeight i * net.layerAct (L - 1) (Nat.sub_lt (NeZero.pos L) Nat.zero_lt_one) x i

lemma eval_def {L : ℕ} [NeZero L] {widths : Fin L → ℕ} (net : GTransNet E widths) (x : E) :
    net.eval x =
      ∑ i : Fin (widths ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.zero_lt_one⟩),
        net.outWeight i * net.layerAct (L - 1) (Nat.sub_lt (NeZero.pos L) Nat.zero_lt_one) x i :=
  rfl

lemma eval_eq_linear_comb {L : ℕ} [NeZero L] {widths : Fin L → ℕ}
    (net : GTransNet E widths) (α : Fin (widths ⟨L - 1, Nat.sub_lt (NeZero.pos L) zero_lt_one⟩) → ℝ)
    (x : E) :
    ({ net with outWeight := α } : GTransNet E widths).eval x =
      ∑ i : Fin (widths ⟨L - 1, Nat.sub_lt (NeZero.pos L) zero_lt_one⟩),
        α i * net.layerAct (L - 1) (Nat.sub_lt (NeZero.pos L) zero_lt_one) x i := by
  have hact :
      ({ net with outWeight := α } : GTransNet E widths).layerAct
          (L - 1) (Nat.sub_lt (NeZero.pos L) zero_lt_one) x =
        net.layerAct (L - 1) (Nat.sub_lt (NeZero.pos L) zero_lt_one) x := by
    have hpre : ∀ (k : ℕ) (hk : k < L),
        ({ net with outWeight := α } : GTransNet E widths).layerPreAct k hk x =
          net.layerPreAct k hk x := by
      intro k
      induction k with
      | zero => intro hk; rfl
      | succ k ih =>
        intro hk
        ext i
        rw [layerPreAct_succ, layerPreAct_succ]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [layerAct_eq_tanh, layerAct_eq_tanh, ih (by omega)]
    ext i
    rw [layerAct_eq_tanh, layerAct_eq_tanh, hpre (L - 1) (Nat.sub_lt (NeZero.pos L) zero_lt_one)]
  rw [eval_def, hact]

end LayerEval

section ToANN

/-- Helper constructing the `ANNChain` suffix from hidden layer `k` to scalar output `1`. -/
def toTailChain {d L : ℕ} [NeZero L] {widths : Fin L → ℕ}
    (net : GTransNet (EuclideanSpace ℝ (Fin d)) widths) (k : ℕ) (hk : k < L) :
    NeuralNetwork.ANNChain (widths ⟨k, hk⟩) 1 :=
  if hk1 : k + 1 < L then
    NeuralNetwork.ANNChain.cons
      ⟨Matrix.of fun i j ↦ net.weight ⟨k, by omega⟩ i j, 0⟩
      (net.toTailChain (k + 1) hk1)
  else
    have hlast : k = L - 1 := by omega
    NeuralNetwork.ANNChain.single
      ⟨Matrix.of fun _ j ↦ net.outWeight (j.cast (congrArg widths (Fin.ext hlast))), 0⟩
termination_by L - 1 - k

lemma toTailChain_length {d L : ℕ} [NeZero L] {widths : Fin L → ℕ}
    (net : GTransNet (EuclideanSpace ℝ (Fin d)) widths) (k : ℕ) (hk : k < L) :
    (net.toTailChain k hk).length = L - k := by
  unfold toTailChain
  split_ifs with hk1
  · rw [NeuralNetwork.ANNChain.length_cons, toTailChain_length net (k + 1) hk1]
    omega
  · rw [NeuralNetwork.ANNChain.length_single]
    omega
termination_by L - 1 - k

lemma realize_toTailChain {d L : ℕ} [NeZero L] {widths : Fin L → ℕ}
    (net : GTransNet (EuclideanSpace ℝ (Fin d)) widths) (k : ℕ) (hk : k < L)
    (x : EuclideanSpace ℝ (Fin d)) :
    (net.toTailChain k hk).realize Real.tanh (net.layerAct k hk x) 0 = net.eval x := by
  unfold toTailChain
  split_ifs with hk1
  · rw [NeuralNetwork.ANNChain.realize_cons]
    have hnext : NeuralNetwork.multidimAct Real.tanh
        (NeuralNetwork.AffineLayer.eval
          ⟨Matrix.of fun i j ↦ net.weight ⟨k, by omega⟩ i j, 0⟩
          (net.layerAct k hk x)) =
        net.layerAct (k + 1) hk1 x := by
      ext i
      simp only [NeuralNetwork.multidimAct_apply, NeuralNetwork.AffineLayer.eval_apply,
        Pi.zero_apply, add_zero, layerAct_eq_tanh, layerPreAct_succ,
        Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [hnext]
    exact realize_toTailChain net (k + 1) hk1 x
  · have hlast : k = L - 1 := by omega
    subst hlast
    simp only [NeuralNetwork.ANNChain.realize_single, NeuralNetwork.AffineLayer.eval_apply,
      Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct, Matrix.of_apply, eval_def]
    rfl
termination_by L - 1 - k

/-- Embed a `GTransNet` on `EuclideanSpace ℝ (Fin d)` with `L` hidden layers as a depth-`L + 1`
`NeuralNetwork.ANN` with scalar output `1`. -/
def toANN {d L : ℕ} [NeZero L] {widths : Fin L → ℕ}
    (net : GTransNet (EuclideanSpace ℝ (Fin d)) widths) : NeuralNetwork.ANN :=
  let h0 : widths ⟨0, NeZero.pos L⟩ = widths 0 :=
    congrArg widths (Fin.ext (rfl : (⟨0, NeZero.pos L⟩ : Fin L).1 = (0 : Fin L).1))
  ⟨d, 1, NeuralNetwork.ANNChain.cons
    ⟨Matrix.of fun (i : Fin (widths ⟨0, NeZero.pos L⟩)) j ↦
      net.shape (i.cast h0) * (net.dir (i.cast h0) : EuclideanSpace ℝ (Fin d)) j,
     fun i ↦ net.shape (i.cast h0) * (net.radius * net.offset (i.cast h0) -
       ⟪(net.dir (i.cast h0) : EuclideanSpace ℝ (Fin d)), net.center⟫_ℝ)⟩
    (net.toTailChain 0 (NeZero.pos L))⟩

@[simp, grind =]
lemma toANN_inDim {d L : ℕ} [NeZero L] {widths : Fin L → ℕ}
    (net : GTransNet (EuclideanSpace ℝ (Fin d)) widths) :
    net.toANN.inDim = d :=
  rfl

@[simp, grind =]
lemma toANN_outDim {d L : ℕ} [NeZero L] {widths : Fin L → ℕ}
    (net : GTransNet (EuclideanSpace ℝ (Fin d)) widths) :
    net.toANN.outDim = 1 :=
  rfl

@[simp, grind =]
lemma toANN_length {d L : ℕ} [NeZero L] {widths : Fin L → ℕ}
    (net : GTransNet (EuclideanSpace ℝ (Fin d)) widths) :
    net.toANN.length = L + 1 := by
  rw [toANN, NeuralNetwork.ANN.length_mk, NeuralNetwork.ANNChain.length_cons,
    toTailChain_length, Nat.sub_zero]

@[simp, grind =]
lemma toANN_hiddenLength {d L : ℕ} [NeZero L] {widths : Fin L → ℕ}
    (net : GTransNet (EuclideanSpace ℝ (Fin d)) widths) :
    net.toANN.hiddenLength = L := by
  rw [NeuralNetwork.ANN.hiddenLength_def, toANN_length, Nat.add_sub_cancel]

/-- Realizing `net.toANN` with `Real.tanh` agrees pointwise with `net.eval`. -/
theorem realizeEuclidScalar_toANN {d L : ℕ} [NeZero L] {widths : Fin L → ℕ}
    (net : GTransNet (EuclideanSpace ℝ (Fin d)) widths) (x : EuclideanSpace ℝ (Fin d)) :
    net.toANN.realizeEuclidScalar Real.tanh rfl rfl x = net.eval x := by
  simp only [NeuralNetwork.ANN.realizeEuclidScalar_def, NeuralNetwork.ANN.realizeAt_rfl,
    NeuralNetwork.ANN.realize_mk, toANN, NeuralNetwork.ANNChain.realize_cons]
  have h0 : NeuralNetwork.multidimAct Real.tanh
      (NeuralNetwork.AffineLayer.eval
        ⟨Matrix.of fun (i : Fin (widths ⟨0, NeZero.pos L⟩)) j ↦
          net.shape (i.cast (congrArg widths
            (Fin.ext (rfl : (⟨0, NeZero.pos L⟩ : Fin L).1 = (0 : Fin L).1)))) *
          (net.dir (i.cast (congrArg widths
            (Fin.ext (rfl : (⟨0, NeZero.pos L⟩ : Fin L).1 = (0 : Fin L).1)))) :
            EuclideanSpace ℝ (Fin d)) j,
         fun i ↦ net.shape (i.cast (congrArg widths
            (Fin.ext (rfl : (⟨0, NeZero.pos L⟩ : Fin L).1 = (0 : Fin L).1)))) *
          (net.radius * net.offset (i.cast (congrArg widths
            (Fin.ext (rfl : (⟨0, NeZero.pos L⟩ : Fin L).1 = (0 : Fin L).1)))) -
           ⟪(net.dir (i.cast (congrArg widths
            (Fin.ext (rfl : (⟨0, NeZero.pos L⟩ : Fin L).1 = (0 : Fin L).1)))) :
              EuclideanSpace ℝ (Fin d)), net.center⟫_ℝ)⟩
        x.ofLp) =
      net.layerAct 0 (NeZero.pos L) x := by
    ext i
    rw [NeuralNetwork.multidimAct_apply, NeuralNetwork.AffineLayer.eval_apply,
      layerAct_eq_tanh]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    set idx : Fin (widths 0) :=
      i.cast (congrArg widths (Fin.ext (rfl : (⟨0, NeZero.pos L⟩ : Fin L).1 = (0 : Fin L).1)))
    change Real.tanh ((∑ j : Fin d,
        (net.shape idx * (net.dir idx : EuclideanSpace ℝ (Fin d)) j) * x j) +
      net.shape idx * (net.radius * net.offset idx -
        ⟪(net.dir idx : EuclideanSpace ℝ (Fin d)), net.center⟫_ℝ)) =
      Real.tanh (net.layerPreAct 0 (NeZero.pos L) x i)
    have hpre0 : net.layerPreAct 0 (NeZero.pos L) x i =
        net.shape idx * (⟪(net.dir idx : EuclideanSpace ℝ (Fin d)), x - net.center⟫_ℝ +
          net.radius * net.offset idx) := rfl
    rw [hpre0]
    congr 1
    have hdot : ∑ j : Fin d, (net.dir idx : EuclideanSpace ℝ (Fin d)) j * x j =
        ⟪(net.dir idx : EuclideanSpace ℝ (Fin d)), x⟫_ℝ := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply, mul_comm]
    have hsum : ∑ j : Fin d, (net.shape idx * (net.dir idx : EuclideanSpace ℝ (Fin d)) j) * x j =
        net.shape idx * ⟪(net.dir idx : EuclideanSpace ℝ (Fin d)), x⟫_ℝ := by
      rw [← hdot, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum, inner_sub_right]
    ring
  rw [h0]
  exact net.realize_toTailChain 0 (NeZero.pos L) x

/-- Every `GTransNet` on `EuclideanSpace ℝ (Fin d)` is `C^∞` smooth. -/
theorem contDiff_eval {d L : ℕ} [NeZero L] {widths : Fin L → ℕ}
    (net : GTransNet (EuclideanSpace ℝ (Fin d)) widths) {k : WithTop ℕ∞} :
    ContDiff ℝ k net.eval := by
  have heq : net.eval = net.toANN.realizeEuclidScalar Real.tanh rfl rfl :=
    funext fun x ↦ (net.realizeEuclidScalar_toANN x).symm
  rw [heq]
  exact net.toANN.contDiff_realizeEuclidScalar_tanh rfl rfl

end ToANN

end GTransNet

end

end Papers.arxiv_2604_03020
