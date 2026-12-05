module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Himanshu Kumar Dwivedi, Matthias Ehrhardt,
   Rajeev, "Alikhanov-XfPINNs: Adaptive Physics-Informed Learning for Nonlinear Fractional PDEs
   on Nonuniform Meshes", arXiv:2605.01305, https://arxiv.org/abs/2605.01305. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2605_01305.NonuniformMesh
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic
public import TauCeti.Geometry.Neuromanifold.MLP.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.OrderClosed

/-!
# Adaptive XfPINN Architecture, Hard-Constraint Losses, and NTFSDE Benchmark

Formalization of the feed-forward PINN/XfPINN architecture, adaptive activation functions,
hard-constraint ansatz, forward/inverse and stage-wise adaptive loss functionals, and the
$d$-dimensional nonlinear time-fractional subdiffusion benchmark (Example 3.1) from
Sections 2.1, 2.3, 2.4, 2.5, and 3.1 of Himanshu Kumar Dwivedi, Matthias Ehrhardt, and Rajeev,
*Alikhanov-XfPINNs: Adaptive Physics-Informed Learning for Nonlinear Fractional PDEs on Nonuniform
Meshes* (`arXiv:2605.01305`, <https://arxiv.org/abs/2605.01305>).

## Main declarations

* **Section 2.3 — Adaptive activations (Table 1)**: `swishAct`, `seluAct`, `reluAct`, `xtanhAct`,
  and `adaptiveActivation`, together with fixed-recovery (`adaptiveActivation_one_one`), exact
  Table 1 formulas (`adaptiveActivation_sigmoid_eq`, `adaptiveActivation_swish_eq`,
  `adaptiveActivation_selu_eq`, `adaptiveActivation_relu_eq`, `adaptiveActivation_tanh_eq`,
  `adaptiveActivation_xtanh_eq`), continuity (`continuous_swishAct`, `continuous_seluAct`,
  `continuous_reluAct`, `continuous_xtanhAct`, `continuous_adaptiveActivation`), and derivative
  scaling (`hasDerivAt_swishAct`, `hasDerivAt_xtanhAct`, `hasDerivAt_adaptiveActivation`).
* **Section 2.1 — Feed-forward PINN/XfPINN architecture (`\eqref{eq:NN_layers}`)**:
  `adaptiveMLPSpec` and `pinnOutput` built directly on `TauCeti.Neuromanifold.MLPSpec`, with
  exact layer-recursion theorems `adaptiveMLPSpec_evalPrefix_zero`,
  `adaptiveMLPSpec_evalPrefix_hidden`, and `adaptiveMLPSpec_evalPrefix_output`.
* **Sections 2.1, 2.4, 2.5 — Hard-constraint ansatz and loss functionals**:
  `hardConstraintAnsatz`, `unitCubeMask`, `mseTerm`, `pinnLoss`, `xfpinnForwardLoss`,
  `xfpinnInverseLoss`, `stageIndices`, `stageForwardLoss`, and `stageInverseLoss`, together with
  exact IBC satisfaction (`hardConstraintAnsatz_zero`, `hardConstraintAnsatz_boundary`,
  `unitCubeMask_eq_zero_of_boundary`, `unitCubeMask_pos_of_interior`), nonnegativity and
  zero-characterizations, exact collapse `pinnLoss_hardConstraint_eq_xfpinnForwardLoss`, and
  stage-wise nesting monotonicity (`stageIndices_mono`, `stageIndices_card_mono`).
* **Section 3.1, Example 3.1 — Exact $d$-dimensional NTFSDE benchmark**:
  `ntfsdeExactSol`, `ntfsdeSource`, `ntfsdeExactSol_zero`, `ntfsdeExactSol_boundary`, exact
  Caputo derivative `caputoDeriv_ntfsdeExactSol` via `MeasureTheory.caputoDeriv_sub_rpow`,
  exact coordinate second partial derivative `secondDeriv_ntfsdeExactSol`, exact Laplacian
  `laplacian_ntfsdeExactSol`, PDE verification `ntfsdeExactSol_satisfies_pde`, explicit
  1D/2D/3D corollaries, and a concrete Swish XfPINN non-vacuity witness
  `example31_swish_xfpinn_witness`.

## Source correspondence

* `arXiv_preprint.tex`:
  - Section 2.1 (`\eqref{eq:NN_layers}`, `\eqref{ac_eq}`, `\eqref{pinn_loss}`)
  - Section 2.3 (Table 1, `\label{tab:activation}`)
  - Section 2.4 (`\eqref{ansatz}`, `\eqref{xfpinn_loss}`, `\eqref{xfpinn_inv_loss}`)
  - Section 2.5 (`\eqref{loss_XfPINN}`, `\eqref{loss_XfPINN_inv}`)
  - Section 3.1, Example 3.1 (`\label{ex1}`)

## Formalization notes

None.
-/

namespace Papers.arxiv_2605_01305

@[expose] public section

open scoped BigOperators

/-! ### 1. Adaptive Activation Functions (Section 2.3, Table 1) -/

section AdaptiveActivations

/-- The standard Swish activation function $\mathrm{Swish}(x) = x / (1 + e^{-x})
= x\,\sigma(x)$. -/
noncomputable def swishAct (x : ℝ) : ℝ :=
  x * Real.sigmoid x

/-- Definitional unfolding of `swishAct`. -/
theorem swishAct_def (x : ℝ) : swishAct x = x * Real.sigmoid x := rfl

/-- Explicit exponential-fraction form of `swishAct` matching Table 1. -/
theorem swishAct_eq_div (x : ℝ) : swishAct x = x / (1 + Real.exp (-x)) := by
  rw [swishAct_def, Real.sigmoid_def, div_eq_mul_inv]

/-- The Scaled Exponential Linear Unit (SeLU) activation function
$\mathrm{SeLU}_{\lambda,\alpha}(x) = \lambda x$ for $x > 0$ and
$\lambda\alpha(e^x - 1)$ for $x \le 0$. -/
noncomputable def seluAct (lam α x : ℝ) : ℝ :=
  if 0 < x then lam * x else lam * α * (Real.exp x - 1)

/-- Definitional unfolding of `seluAct`. -/
theorem seluAct_def (lam α x : ℝ) :
    seluAct lam α x = if 0 < x then lam * x else lam * α * (Real.exp x - 1) := rfl

/-- The Rectified Linear Unit (ReLU) activation function $\mathrm{ReLU}(x) = \max(0, x)$. -/
def reluAct (x : ℝ) : ℝ :=
  max 0 x

/-- Definitional unfolding of `reluAct`. -/
theorem reluAct_def (x : ℝ) : reluAct x = max 0 x := rfl

/-- The $x\tanh(x)$ activation function. -/
noncomputable def xtanhAct (x : ℝ) : ℝ :=
  x * Real.tanh x

/-- Definitional unfolding of `xtanhAct`. -/
theorem xtanhAct_def (x : ℝ) : xtanhAct x = x * Real.tanh x := rfl

/-- Adaptive activation wrapper $\sigma_{n,a}(x) = \sigma(n a x)$ parameterized by a fixed scaling
factor $n$ and trainable slope $a$ (Section 2.3, Jagtap–Kawaguchi–Karniadakis scaling). -/
def adaptiveActivation (σ : ℝ → ℝ) (n a x : ℝ) : ℝ :=
  σ (n * a * x)

/-- Definitional unfolding of `adaptiveActivation`. -/
theorem adaptiveActivation_def (σ : ℝ → ℝ) (n a x : ℝ) :
    adaptiveActivation σ n a x = σ (n * a * x) := rfl

/-- Setting $n = 1$ and $a = 1$ recovers the fixed base activation $\sigma$. -/
@[simp]
theorem adaptiveActivation_one_one (σ : ℝ → ℝ) (x : ℝ) :
    adaptiveActivation σ 1 1 x = σ x := by
  simp [adaptiveActivation]

/-- Table 1 (Row 1): adaptive Sigmoid equals $(1 + e^{-n a x})^{-1}$. -/
theorem adaptiveActivation_sigmoid_eq (n a x : ℝ) :
    adaptiveActivation Real.sigmoid n a x = 1 / (1 + Real.exp (-(n * a * x))) := by
  rw [adaptiveActivation_def, Real.sigmoid_def, one_div]

/-- Table 1 (Row 2): adaptive Swish equals $(n a x) / (1 + e^{-n a x})$. -/
theorem adaptiveActivation_swish_eq (n a x : ℝ) :
    adaptiveActivation swishAct n a x = (n * a * x) / (1 + Real.exp (-(n * a * x))) := by
  rw [adaptiveActivation_def, swishAct_eq_div]

/-- Table 1 (Row 3): for positive scaling $n a > 0$, adaptive SeLU satisfies the piecewise formula
of Table 1 splitting at $x > 0$ versus $x \le 0$. -/
theorem adaptiveActivation_selu_eq (lam α n a x : ℝ) (hna : 0 < n * a) :
    adaptiveActivation (seluAct lam α) n a x =
      if 0 < x then lam * (n * a * x) else lam * α * (Real.exp (n * a * x) - 1) := by
  rw [adaptiveActivation_def, seluAct_def]
  have hiff : 0 < n * a * x ↔ 0 < x := mul_pos_iff_of_pos_left hna
  by_cases hx : 0 < x
  · simp [hx, hiff.mpr hx]
  · simp [hx, mt hiff.mp hx]

/-- Table 1 (Row 4): adaptive ReLU equals $\max(0, n a x)$. -/
theorem adaptiveActivation_relu_eq (n a x : ℝ) :
    adaptiveActivation reluAct n a x = max 0 (n * a * x) := rfl

/-- Table 1 (Row 5): adaptive hyperbolic tangent equals $\tanh(n a x)$. -/
theorem adaptiveActivation_tanh_eq (n a x : ℝ) :
    adaptiveActivation Real.tanh n a x = Real.tanh (n * a * x) := rfl

/-- Table 1 (Row 6): adaptive $x\tanh(x)$ equals $(n a x)\tanh(n a x)$. -/
theorem adaptiveActivation_xtanh_eq (n a x : ℝ) :
    adaptiveActivation xtanhAct n a x = (n * a * x) * Real.tanh (n * a * x) := rfl

/-- `swishAct` is continuous on $\mathbb{R}$. -/
theorem continuous_swishAct : Continuous swishAct :=
  continuous_id.mul continuous_sigmoid

/-- `seluAct` is continuous on $\mathbb{R}$ for every $\lambda, \alpha \in \mathbb{R}$, since both
branches vanish at $x = 0$. -/
theorem continuous_seluAct (lam α : ℝ) : Continuous (seluAct lam α) := by
  have heq : seluAct lam α =
      fun x : ℝ ↦ if x ≤ 0 then lam * α * (Real.exp x - 1) else lam * x := by
    ext x
    rw [seluAct_def]
    by_cases hx : x ≤ 0
    · have hnot : ¬ (0 < x) := not_lt.mpr hx
      simp [hx, hnot]
    · have hpos : 0 < x := lt_of_not_ge hx
      simp [hx, hpos]
  rw [heq]
  have h1 : Continuous fun x : ℝ ↦ lam * α * (Real.exp x - 1) :=
    continuous_const.mul (Real.continuous_exp.sub continuous_const)
  have h2 : Continuous fun x : ℝ ↦ lam * x := continuous_const.mul continuous_id
  refine Continuous.if_le h1 h2 continuous_id continuous_const ?_
  intro x hx
  simp [hx]

/-- `reluAct` is continuous on $\mathbb{R}$. -/
theorem continuous_reluAct : Continuous reluAct :=
  continuous_const.max continuous_id

/-- `xtanhAct` is continuous on $\mathbb{R}$. -/
theorem continuous_xtanhAct : Continuous xtanhAct :=
  continuous_id.mul Real.continuous_tanh

/-- `adaptiveActivation σ n a` is continuous whenever $\sigma$ is continuous. -/
theorem continuous_adaptiveActivation {σ : ℝ → ℝ} (hσ : Continuous σ) (n a : ℝ) :
    Continuous (adaptiveActivation σ n a) :=
  hσ.comp (continuous_const.mul continuous_id)

/-- Exact derivative of `swishAct`:
$\frac{\mathrm{d}}{\mathrm{d}x}[x\,\sigma(x)] = \sigma(x) + x\,\sigma(x)(1 - \sigma(x))$. -/
theorem hasDerivAt_swishAct (x : ℝ) :
    HasDerivAt swishAct (Real.sigmoid x + x * (Real.sigmoid x * (1 - Real.sigmoid x))) x := by
  have h := (hasDerivAt_id x).mul (Real.hasDerivAt_sigmoid x)
  rw [one_mul] at h
  exact h

/-- Exact derivative of `xtanhAct`:
$\frac{\mathrm{d}}{\mathrm{d}x}[x\tanh(x)] = \tanh(x) + x / \cosh^2(x)$. -/
theorem hasDerivAt_xtanhAct (x : ℝ) :
    HasDerivAt xtanhAct (Real.tanh x + x * (1 / Real.cosh x ^ 2)) x := by
  have h := (hasDerivAt_id x).mul (Real.hasDerivAt_tanh x)
  rw [one_mul] at h
  exact h

/-- Chain-rule derivative scaling for adaptive activations (Section 2.3):
$\frac{\mathrm{d}}{\mathrm{d}x}\sigma(n a x) = n a\,\sigma'(n a x)$, showing how the slope $a$ and
scaling factor $n$ amplify gradient flow during backpropagation. -/
theorem hasDerivAt_adaptiveActivation {σ : ℝ → ℝ} {n a x d : ℝ}
    (hσ : HasDerivAt σ d (n * a * x)) :
    HasDerivAt (adaptiveActivation σ n a) (n * a * d) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ n * a * y) (n * a) x := by
    simpa using (hasDerivAt_id x).const_mul (n * a)
  have hcomp : HasDerivAt (fun y : ℝ ↦ σ (n * a * y)) (d * (n * a)) x := hσ.comp x hlin
  rw [mul_comm d (n * a)] at hcomp
  exact hcomp

end AdaptiveActivations

/-! ### 2. Feed-Forward PINN/XfPINN Architecture (Section 2.1, `\eqref{eq:NN_layers}`) -/

section PINNArchitecture

/-- Feed-forward MLP specification of depth $L$ with layer widths `d : Fin (L + 1) → ℕ` and
adaptive activation `adaptiveActivation σ n a` on every hidden layer $1 \le l \le L - 1$, built on
the canonical `TauCeti.Neuromanifold.MLPSpec` carrier. -/
def adaptiveMLPSpec (L : ℕ) (d : Fin (L + 1) → ℕ) (σ : ℝ → ℝ) (n a : ℝ) :
    TauCeti.Neuromanifold.MLPSpec ℝ L where
  width := d
  activation _ := adaptiveActivation σ n a

/-- The widths of `adaptiveMLPSpec` coincide with `d`. -/
@[simp]
theorem adaptiveMLPSpec_width (L : ℕ) (d : Fin (L + 1) → ℕ) (σ : ℝ → ℝ) (n a : ℝ) :
    (adaptiveMLPSpec L d σ n a).width = d := rfl

/-- Every hidden layer of `adaptiveMLPSpec` uses `adaptiveActivation σ n a`. -/
@[simp]
theorem adaptiveMLPSpec_activation (L : ℕ) (d : Fin (L + 1) → ℕ) (σ : ℝ → ℝ) (n a : ℝ)
    (j : Fin (L - 1)) :
    (adaptiveMLPSpec L d σ n a).activation j = adaptiveActivation σ n a := rfl

/-- Input-layer evaluation (`NN^0 = (x, t)`) of `\eqref{eq:NN_layers}`. -/
theorem adaptiveMLPSpec_evalPrefix_zero (L : ℕ) (d : Fin (L + 1) → ℕ) (σ : ℝ → ℝ) (n a : ℝ)
    (θ : (adaptiveMLPSpec L d σ n a).Parameters)
    (input : Fin ((adaptiveMLPSpec L d σ n a).width 0) → ℝ) :
    (adaptiveMLPSpec L d σ n a).evalPrefix θ input 0 = input :=
  (adaptiveMLPSpec L d σ n a).evalPrefix_zero θ input

/-- Hidden-layer recursion (`NN^l = σ(n a (W^l NN^{l-1} + b^l))`) of `\eqref{eq:NN_layers}`
and Section 2.3 for $1 \le l \le L - 1$. -/
theorem adaptiveMLPSpec_evalPrefix_hidden (L : ℕ) (d : Fin (L + 1) → ℕ) (σ : ℝ → ℝ) (n a : ℝ)
    (θ : (adaptiveMLPSpec L d σ n a).Parameters)
    (input : Fin ((adaptiveMLPSpec L d σ n a).width 0) → ℝ)
    (l : Fin L) (hl : l.val + 1 < L) :
    (adaptiveMLPSpec L d σ n a).evalPrefix θ input l.succ =
      fun j ↦ adaptiveActivation σ n a
        (((θ l).1.mulVec ((adaptiveMLPSpec L d σ n a).evalPrefix θ input l.castSucc)) j +
          (θ l).2 j) := by
  rw [(adaptiveMLPSpec L d σ n a).evalPrefix_succ θ input l,
    (adaptiveMLPSpec L d σ n a).layerActivation_of_lt l hl]
  rfl

/-- Output-layer affine evaluation (`NN^L = W^L NN^{L-1} + b^L`) of `\eqref{eq:NN_layers}` for
positive-depth networks $L + 1$. -/
theorem adaptiveMLPSpec_evalPrefix_output (L : ℕ) (d : Fin (L + 2) → ℕ) (σ : ℝ → ℝ) (n a : ℝ)
    (θ : (adaptiveMLPSpec (L + 1) d σ n a).Parameters)
    (input : Fin ((adaptiveMLPSpec (L + 1) d σ n a).width 0) → ℝ) :
    (adaptiveMLPSpec (L + 1) d σ n a).realize θ input =
      (θ (Fin.last L)).1.mulVec
        ((adaptiveMLPSpec (L + 1) d σ n a).evalPrefix θ input (Fin.last L).castSucc) +
        (θ (Fin.last L)).2 :=
  (adaptiveMLPSpec (L + 1) d σ n a).realize_succ θ input

/-- Scalar PINN/XfPINN evaluation $v_{NN}(\mathbf{x}, t; \Theta) \in \mathbb{R}$ for an adaptive
MLP with input width $d_0 = d_{\mathrm{space}} + 1$ (packing $(\mathbf{x}, t)$ via `Fin.snoc`) and
scalar output width $d_L = 1$. -/
def pinnOutput {L dSpace : ℕ} {d : Fin (L + 1) → ℕ}
    (h0 : d 0 = dSpace + 1) (hL : d (Fin.last L) = 1)
    (σ : ℝ → ℝ) (n a : ℝ)
    (θ : (adaptiveMLPSpec L d σ n a).Parameters)
    (x : Fin dSpace → ℝ) (t : ℝ) : ℝ :=
  ((adaptiveMLPSpec L d σ n a).realize θ
    (fun i : Fin ((adaptiveMLPSpec L d σ n a).width 0) ↦
      Fin.snoc (α := fun _ ↦ ℝ) x t (Fin.cast h0 i)))
    (Fin.cast hL.symm 0)

/-- Definitional unfolding of `pinnOutput`. -/
theorem pinnOutput_def {L dSpace : ℕ} {d : Fin (L + 1) → ℕ}
    (h0 : d 0 = dSpace + 1) (hL : d (Fin.last L) = 1)
    (σ : ℝ → ℝ) (n a : ℝ)
    (θ : (adaptiveMLPSpec L d σ n a).Parameters)
    (x : Fin dSpace → ℝ) (t : ℝ) :
    pinnOutput h0 hL σ n a θ x t =
      ((adaptiveMLPSpec L d σ n a).realize θ
        (fun i : Fin ((adaptiveMLPSpec L d σ n a).width 0) ↦
          Fin.snoc (α := fun _ ↦ ℝ) x t (Fin.cast h0 i)))
        (Fin.cast hL.symm 0) := rfl

end PINNArchitecture

/-! ### 3. Hard-Constraint Ansatz and Boundary Masks (Section 2.4, `\eqref{ansatz}`) -/

section HardConstraint

/-- Hard-constraint neural ansatz `\eqref{ansatz}`:
$\tilde{v}(\mathbf{x}, t) = t\,\rho(\mathbf{x})\,v_{NN}(\mathbf{x}, t)$. -/
def hardConstraintAnsatz {X : Type*} (ρ : X → ℝ) (vNN : X → ℝ → ℝ) (x : X) (t : ℝ) : ℝ :=
  t * ρ x * vNN x t

/-- Definitional unfolding of `hardConstraintAnsatz`. -/
theorem hardConstraintAnsatz_def {X : Type*} (ρ : X → ℝ) (vNN : X → ℝ → ℝ) (x : X) (t : ℝ) :
    hardConstraintAnsatz ρ vNN x t = t * ρ x * vNN x t := rfl

/-- The hard-constraint ansatz automatically satisfies the homogeneous initial condition
$\tilde{v}(\mathbf{x}, 0) = 0$. -/
@[simp]
theorem hardConstraintAnsatz_zero {X : Type*} (ρ : X → ℝ) (vNN : X → ℝ → ℝ) (x : X) :
    hardConstraintAnsatz ρ vNN x 0 = 0 := by
  simp [hardConstraintAnsatz]

/-- The hard-constraint ansatz automatically satisfies the homogeneous boundary condition
$\tilde{v}(\mathbf{x}, t) = 0$ whenever the boundary mask vanishes ($\rho(\mathbf{x}) = 0$). -/
theorem hardConstraintAnsatz_boundary {X : Type*} {ρ : X → ℝ} (vNN : X → ℝ → ℝ)
    {x : X} (hx : ρ x = 0) (t : ℝ) :
    hardConstraintAnsatz ρ vNN x t = 0 := by
  simp [hardConstraintAnsatz, hx]

/-- Smooth polynomial boundary mask $\rho(\mathbf{x}) = \prod_{j=1}^d x_j (1 - x_j)$ on the unit
hypercube $[0, 1]^d$ (Section 3.1). -/
def unitCubeMask (d : ℕ) (x : Fin d → ℝ) : ℝ :=
  ∏ j : Fin d, x j * (1 - x j)

/-- Definitional unfolding of `unitCubeMask`. -/
theorem unitCubeMask_def (d : ℕ) (x : Fin d → ℝ) :
    unitCubeMask d x = ∏ j : Fin d, x j * (1 - x j) := rfl

/-- `unitCubeMask` vanishes everywhere on the boundary $\partial([0, 1]^d)$. -/
theorem unitCubeMask_eq_zero_of_boundary {d : ℕ} {x : Fin d → ℝ}
    (hx : ∃ j : Fin d, x j = 0 ∨ x j = 1) :
    unitCubeMask d x = 0 := by
  obtain ⟨j, hj | hj⟩ := hx
  · exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  · exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- `unitCubeMask` is strictly positive on the open unit hypercube $(0, 1)^d$. -/
theorem unitCubeMask_pos_of_interior {d : ℕ} {x : Fin d → ℝ}
    (hx : ∀ j : Fin d, 0 < x j ∧ x j < 1) :
    0 < unitCubeMask d x := by
  refine Finset.prod_pos fun j _ ↦ ?_
  have h1 : 0 < x j := (hx j).1
  have h2 : 0 < 1 - x j := sub_pos.mpr (hx j).2
  exact mul_pos h1 h2

/-- Combined hard-constraint boundary satisfaction on $\partial([0, 1]^d)$ with `unitCubeMask`. -/
theorem hardConstraintAnsatz_unitCube_boundary {d : ℕ} (vNN : (Fin d → ℝ) → ℝ → ℝ)
    {x : Fin d → ℝ} (hx : ∃ j : Fin d, x j = 0 ∨ x j = 1) (t : ℝ) :
    hardConstraintAnsatz (unitCubeMask d) vNN x t = 0 :=
  hardConstraintAnsatz_boundary vNN (unitCubeMask_eq_zero_of_boundary hx) t

end HardConstraint

/-! ### 4. PINN, Hard-Constraint XfPINN, and Stage-Wise Loss Functionals (Sections 2.1, 2.4, 2.5) -/

section LossFunctionals

/-- Mean-squared error $\frac{1}{|S|} \sum_{i \in S} r(i)^2$ over a finite index set $S$
(with standard totalization $0$ when $S = \emptyset$). -/
noncomputable def mseTerm {ι : Type*} (S : Finset ι) (r : ι → ℝ) : ℝ :=
  (S.card : ℝ)⁻¹ * ∑ i ∈ S, (r i) ^ 2

/-- Definitional unfolding of `mseTerm`. -/
theorem mseTerm_def {ι : Type*} (S : Finset ι) (r : ι → ℝ) :
    mseTerm S r = (S.card : ℝ)⁻¹ * ∑ i ∈ S, (r i) ^ 2 := rfl

/-- `mseTerm` is always nonnegative. -/
theorem mseTerm_nonneg {ι : Type*} (S : Finset ι) (r : ι → ℝ) :
    0 ≤ mseTerm S r := by
  rw [mseTerm_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- On a nonempty index set $S$, `mseTerm S r = 0` if and only if every residual vanishes on $S$. -/
theorem mseTerm_eq_zero_iff {ι : Type*} {S : Finset ι} (hS : S.Nonempty) (r : ι → ℝ) :
    mseTerm S r = 0 ↔ ∀ i ∈ S, r i = 0 := by
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  rw [mseTerm_def, mul_eq_zero, inv_eq_zero, or_iff_right hcard,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  constructor
  · intro h i hi
    exact sq_eq_zero_iff.mp (h i hi)
  · intro h i hi
    simp [h i hi]

/-- Standard penalty-based PINN loss `\eqref{pinn_loss}`:
$\mathcal{L} = \mathrm{MSE}_f + \mathrm{MSE}_{ic} + \mathrm{MSE}_{bc}$. -/
noncomputable def pinnLoss {X ιf ιic ιbc : Type*}
    (Sf : Finset ιf) (xf : ιf → X) (tf : ιf → ℝ) (gf : ιf → ℝ)
    (Sic : Finset ιic) (xic : ιic → X) (φ : ιic → ℝ)
    (Sbc : Finset ιbc) (xbc : ιbc → X) (tbc : ιbc → ℝ) (ϕ : ιbc → ℝ)
    (op : (X → ℝ → ℝ) → X → ℝ → ℝ) (v : X → ℝ → ℝ) : ℝ :=
  mseTerm Sf (fun i ↦ op v (xf i) (tf i) - gf i) +
    mseTerm Sic (fun i ↦ v (xic i) 0 - φ i) +
    mseTerm Sbc (fun i ↦ v (xbc i) (tbc i) - ϕ i)

/-- Hard-constraint forward XfPINN loss `\eqref{xfpinn_loss}`:
$\mathcal{L} = \mathrm{MSE}_f$. -/
noncomputable def xfpinnForwardLoss {X ιf : Type*}
    (Sf : Finset ιf) (xf : ιf → X) (tf : ιf → ℝ) (gf : ιf → ℝ)
    (op : (X → ℝ → ℝ) → X → ℝ → ℝ) (v : X → ℝ → ℝ) : ℝ :=
  mseTerm Sf (fun i ↦ op v (xf i) (tf i) - gf i)

/-- Hard-constraint inverse XfPINN loss `\eqref{xfpinn_inv_loss}`:
$\mathcal{L}_{\mathrm{inv}} = w_f\,\mathrm{MSE}_f + w_T\,\mathrm{MSE}_T$. -/
noncomputable def xfpinnInverseLoss {X ιf ιT : Type*}
    (wf wT T : ℝ)
    (Sf : Finset ιf) (xf : ιf → X) (tf : ιf → ℝ) (gf : ιf → ℝ)
    (ST : Finset ιT) (xT : ιT → X) (ψ : ιT → ℝ)
    (op : (X → ℝ → ℝ) → X → ℝ → ℝ) (v : X → ℝ → ℝ) : ℝ :=
  wf * mseTerm Sf (fun i ↦ op v (xf i) (tf i) - gf i) +
    wT * mseTerm ST (fun i ↦ v (xT i) T - ψ i)

/-- The penalty-based PINN loss is always nonnegative. -/
theorem pinnLoss_nonneg {X ιf ιic ιbc : Type*}
    (Sf : Finset ιf) (xf : ιf → X) (tf : ιf → ℝ) (gf : ιf → ℝ)
    (Sic : Finset ιic) (xic : ιic → X) (φ : ιic → ℝ)
    (Sbc : Finset ιbc) (xbc : ιbc → X) (tbc : ιbc → ℝ) (ϕ : ιbc → ℝ)
    (op : (X → ℝ → ℝ) → X → ℝ → ℝ) (v : X → ℝ → ℝ) :
    0 ≤ pinnLoss Sf xf tf gf Sic xic φ Sbc xbc tbc ϕ op v := by
  unfold pinnLoss
  have h1 := mseTerm_nonneg Sf (fun i ↦ op v (xf i) (tf i) - gf i)
  have h2 := mseTerm_nonneg Sic (fun i ↦ v (xic i) 0 - φ i)
  have h3 := mseTerm_nonneg Sbc (fun i ↦ v (xbc i) (tbc i) - ϕ i)
  linarith

/-- On nonempty collocation, initial, and boundary datasets, `pinnLoss` vanishes if and only if
the PDE, initial condition, and boundary condition hold at every sample point. -/
theorem pinnLoss_eq_zero_iff {X ιf ιic ιbc : Type*}
    {Sf : Finset ιf} (hSf : Sf.Nonempty) (xf : ιf → X) (tf : ιf → ℝ) (gf : ιf → ℝ)
    {Sic : Finset ιic} (hSic : Sic.Nonempty) (xic : ιic → X) (φ : ιic → ℝ)
    {Sbc : Finset ιbc} (hSbc : Sbc.Nonempty) (xbc : ιbc → X) (tbc : ιbc → ℝ) (ϕ : ιbc → ℝ)
    (op : (X → ℝ → ℝ) → X → ℝ → ℝ) (v : X → ℝ → ℝ) :
    pinnLoss Sf xf tf gf Sic xic φ Sbc xbc tbc ϕ op v = 0 ↔
      (∀ i ∈ Sf, op v (xf i) (tf i) = gf i) ∧
        (∀ i ∈ Sic, v (xic i) 0 = φ i) ∧
        (∀ i ∈ Sbc, v (xbc i) (tbc i) = ϕ i) := by
  unfold pinnLoss
  have h1 := mseTerm_nonneg Sf (fun i ↦ op v (xf i) (tf i) - gf i)
  have h2 := mseTerm_nonneg Sic (fun i ↦ v (xic i) 0 - φ i)
  have h3 := mseTerm_nonneg Sbc (fun i ↦ v (xbc i) (tbc i) - ϕ i)
  constructor
  · intro h
    have hz1 : mseTerm Sf (fun i ↦ op v (xf i) (tf i) - gf i) = 0 := by linarith
    have hz2 : mseTerm Sic (fun i ↦ v (xic i) 0 - φ i) = 0 := by linarith
    have hz3 : mseTerm Sbc (fun i ↦ v (xbc i) (tbc i) - ϕ i) = 0 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      exact sub_eq_zero.mp ((mseTerm_eq_zero_iff hSf _).mp hz1 i hi)
    · intro i hi
      exact sub_eq_zero.mp ((mseTerm_eq_zero_iff hSic _).mp hz2 i hi)
    · intro i hi
      exact sub_eq_zero.mp ((mseTerm_eq_zero_iff hSbc _).mp hz3 i hi)
  · rintro ⟨hf, hic, hbc⟩
    have hz1 : mseTerm Sf (fun i ↦ op v (xf i) (tf i) - gf i) = 0 :=
      (mseTerm_eq_zero_iff hSf _).mpr fun i hi ↦ sub_eq_zero.mpr (hf i hi)
    have hz2 : mseTerm Sic (fun i ↦ v (xic i) 0 - φ i) = 0 :=
      (mseTerm_eq_zero_iff hSic _).mpr fun i hi ↦ sub_eq_zero.mpr (hic i hi)
    have hz3 : mseTerm Sbc (fun i ↦ v (xbc i) (tbc i) - ϕ i) = 0 :=
      (mseTerm_eq_zero_iff hSbc _).mpr fun i hi ↦ sub_eq_zero.mpr (hbc i hi)
    linarith

/-- The hard-constraint forward XfPINN loss is always nonnegative. -/
theorem xfpinnForwardLoss_nonneg {X ιf : Type*}
    (Sf : Finset ιf) (xf : ιf → X) (tf : ιf → ℝ) (gf : ιf → ℝ)
    (op : (X → ℝ → ℝ) → X → ℝ → ℝ) (v : X → ℝ → ℝ) :
    0 ≤ xfpinnForwardLoss Sf xf tf gf op v :=
  mseTerm_nonneg Sf _

/-- On a nonempty collocation set, `xfpinnForwardLoss` vanishes if and only if the PDE residual
vanishes at every collocation point. -/
theorem xfpinnForwardLoss_eq_zero_iff {X ιf : Type*}
    {Sf : Finset ιf} (hSf : Sf.Nonempty) (xf : ιf → X) (tf : ιf → ℝ) (gf : ιf → ℝ)
    (op : (X → ℝ → ℝ) → X → ℝ → ℝ) (v : X → ℝ → ℝ) :
    xfpinnForwardLoss Sf xf tf gf op v = 0 ↔ ∀ i ∈ Sf, op v (xf i) (tf i) = gf i := by
  unfold xfpinnForwardLoss
  rw [mseTerm_eq_zero_iff hSf]
  exact forall₂_congr fun _ _ ↦ sub_eq_zero

/-- Exact reduction from `\eqref{pinn_loss}` to `\eqref{xfpinn_loss}` (Section 2.4): under
homogeneous initial and boundary conditions ($\varphi = 0$, $\phi = 0$) and a boundary mask
vanishing on the boundary collocation points, substituting `hardConstraintAnsatz` forces
$\mathrm{MSE}_{ic} = \mathrm{MSE}_{bc} = 0$, collapsing `pinnLoss` identically to
`xfpinnForwardLoss`. -/
theorem pinnLoss_hardConstraint_eq_xfpinnForwardLoss {X ιf ιic ιbc : Type*}
    (Sf : Finset ιf) (xf : ιf → X) (tf : ιf → ℝ) (gf : ιf → ℝ)
    (Sic : Finset ιic) (xic : ιic → X)
    (Sbc : Finset ιbc) (xbc : ιbc → X) (tbc : ιbc → ℝ)
    (ρ : X → ℝ) (hρ : ∀ i ∈ Sbc, ρ (xbc i) = 0)
    (op : (X → ℝ → ℝ) → X → ℝ → ℝ) (vNN : X → ℝ → ℝ) :
    pinnLoss Sf xf tf gf Sic xic (fun _ ↦ 0) Sbc xbc tbc (fun _ ↦ 0) op
        (hardConstraintAnsatz ρ vNN) =
      xfpinnForwardLoss Sf xf tf gf op (hardConstraintAnsatz ρ vNN) := by
  unfold pinnLoss xfpinnForwardLoss
  have hic : mseTerm Sic (fun i ↦ hardConstraintAnsatz ρ vNN (xic i) 0 - 0) = 0 := by
    simp [mseTerm]
  have hbc : mseTerm Sbc (fun i ↦ hardConstraintAnsatz ρ vNN (xbc i) (tbc i) - 0) = 0 := by
    rw [mseTerm_def]
    have hsum : ∑ i ∈ Sbc, (hardConstraintAnsatz ρ vNN (xbc i) (tbc i) - 0) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [hardConstraintAnsatz_boundary vNN (hρ i hi)]
      norm_num
    rw [hsum, mul_zero]
  rw [hic, hbc, add_zero, add_zero]

/-- For nonnegative weights $w_f, w_T \ge 0$, the inverse XfPINN loss `\eqref{xfpinn_inv_loss}` is
nonnegative. -/
theorem xfpinnInverseLoss_nonneg {X ιf ιT : Type*}
    {wf wT : ℝ} (hwf : 0 ≤ wf) (hwT : 0 ≤ wT) (T : ℝ)
    (Sf : Finset ιf) (xf : ιf → X) (tf : ιf → ℝ) (gf : ιf → ℝ)
    (ST : Finset ιT) (xT : ιT → X) (ψ : ιT → ℝ)
    (op : (X → ℝ → ℝ) → X → ℝ → ℝ) (v : X → ℝ → ℝ) :
    0 ≤ xfpinnInverseLoss wf wT T Sf xf tf gf ST xT ψ op v := by
  unfold xfpinnInverseLoss
  exact add_nonneg
    (mul_nonneg hwf (mseTerm_nonneg Sf _))
    (mul_nonneg hwT (mseTerm_nonneg ST _))

/-- For strictly positive weights $w_f, w_T > 0$ and nonempty interior/terminal datasets, the
inverse XfPINN loss `\eqref{xfpinn_inv_loss}` vanishes if and only if both the PDE residual and
terminal-time data mismatch vanish identically. -/
theorem xfpinnInverseLoss_eq_zero_iff {X ιf ιT : Type*}
    {wf wT : ℝ} (hwf : 0 < wf) (hwT : 0 < wT) (T : ℝ)
    {Sf : Finset ιf} (hSf : Sf.Nonempty) (xf : ιf → X) (tf : ιf → ℝ) (gf : ιf → ℝ)
    {ST : Finset ιT} (hST : ST.Nonempty) (xT : ιT → X) (ψ : ιT → ℝ)
    (op : (X → ℝ → ℝ) → X → ℝ → ℝ) (v : X → ℝ → ℝ) :
    xfpinnInverseLoss wf wT T Sf xf tf gf ST xT ψ op v = 0 ↔
      (∀ i ∈ Sf, op v (xf i) (tf i) = gf i) ∧ (∀ i ∈ ST, v (xT i) T = ψ i) := by
  unfold xfpinnInverseLoss
  have hm1 : 0 ≤ mseTerm Sf (fun i ↦ op v (xf i) (tf i) - gf i) := mseTerm_nonneg Sf _
  have hm2 : 0 ≤ mseTerm ST (fun i ↦ v (xT i) T - ψ i) := mseTerm_nonneg ST _
  have h1 : 0 ≤ wf * mseTerm Sf (fun i ↦ op v (xf i) (tf i) - gf i) := mul_nonneg hwf.le hm1
  have h2 : 0 ≤ wT * mseTerm ST (fun i ↦ v (xT i) T - ψ i) := mul_nonneg hwT.le hm2
  constructor
  · intro h
    have hz1 : wf * mseTerm Sf (fun i ↦ op v (xf i) (tf i) - gf i) = 0 := by linarith
    have hz2 : wT * mseTerm ST (fun i ↦ v (xT i) T - ψ i) = 0 := by linarith
    have hm1z : mseTerm Sf (fun i ↦ op v (xf i) (tf i) - gf i) = 0 :=
      (mul_eq_zero.mp hz1).resolve_left hwf.ne'
    have hm2z : mseTerm ST (fun i ↦ v (xT i) T - ψ i) = 0 :=
      (mul_eq_zero.mp hz2).resolve_left hwT.ne'
    exact ⟨fun i hi ↦ sub_eq_zero.mp ((mseTerm_eq_zero_iff hSf _).mp hm1z i hi),
      fun i hi ↦ sub_eq_zero.mp ((mseTerm_eq_zero_iff hST _).mp hm2z i hi)⟩
  · rintro ⟨hf, hT⟩
    have hm1z : mseTerm Sf (fun i ↦ op v (xf i) (tf i) - gf i) = 0 :=
      (mseTerm_eq_zero_iff hSf _).mpr fun i hi ↦ sub_eq_zero.mpr (hf i hi)
    have hm2z : mseTerm ST (fun i ↦ v (xT i) T - ψ i) = 0 :=
      (mseTerm_eq_zero_iff hST _).mpr fun i hi ↦ sub_eq_zero.mpr (hT i hi)
    rw [hm1z, hm2z]
    ring

/-! #### Stage-Wise Adaptive Training Sets and Losses (Section 2.5) -/

/-- Strict monotonicity of shifted time levels $t_{j_1 - \theta} < t_{j_2 - \theta}$ for
$1 \le j_1 < j_2 \le K$ and $0 < \theta < 1$. -/
theorem shiftedTimeLevel_strictMono {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {j₁ j₂ : ℕ} (hj₁1 : 1 ≤ j₁) (hj₁K : j₁ ≤ K) (hj₂1 : 1 ≤ j₂) (hj₂K : j₂ ≤ K)
    (hlt : j₁ < j₂) :
    G.shiftedTimeLevel θ j₁ hj₁1 hj₁K < G.shiftedTimeLevel θ j₂ hj₂1 hj₂K := by
  have hle : j₁ ≤ j₂ - 1 := Nat.le_sub_one_of_lt hlt
  calc G.shiftedTimeLevel θ j₁ hj₁1 hj₁K
      < G.timeLevel j₁ hj₁K := G.shiftedTimeLevel_lt_timeLevel θ j₁ hj₁1 hj₁K hθ0
    _ ≤ G.timeLevel (j₂ - 1) ((Nat.sub_le j₂ 1).trans hj₂K) :=
        G.timeLevel_mono hj₁K ((Nat.sub_le j₂ 1).trans hj₂K) hle
    _ < G.shiftedTimeLevel θ j₂ hj₂1 hj₂K :=
        G.timeLevel_pred_lt_shiftedTimeLevel θ j₂ hj₂1 hj₂K hθ1

/-- Monotonicity of shifted time levels $t_{j_1 - \theta} \le t_{j_2 - \theta}$ for
$1 \le j_1 \le j_2 \le K$ and $0 < \theta < 1$. -/
theorem shiftedTimeLevel_mono {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {j₁ j₂ : ℕ} (hj₁1 : 1 ≤ j₁) (hj₁K : j₁ ≤ K) (hj₂1 : 1 ≤ j₂) (hj₂K : j₂ ≤ K)
    (hle : j₁ ≤ j₂) :
    G.shiftedTimeLevel θ j₁ hj₁1 hj₁K ≤ G.shiftedTimeLevel θ j₂ hj₂1 hj₂K := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact (shiftedTimeLevel_strictMono G hθ0 hθ1 hj₁1 hj₁K hj₂1 hj₂K hlt).le

/-- Stage-$j$ active residual index set
$\mathcal{I}_f^j = \{i \in \mathcal{I}_f \mid t_f^i \le t_{j-\theta}\}$ from Section 2.5. -/
noncomputable def stageIndices {ιf : Type*} {T : ℝ} {K : ℕ}
    (G : NonuniformTimeGrid T K) (θ : ℝ) (j : ℕ) (hj1 : 1 ≤ j) (hjK : j ≤ K)
    (Sf : Finset ιf) (tf : ιf → ℝ) : Finset ιf := by
  classical
  exact Sf.filter fun i ↦ tf i ≤ G.shiftedTimeLevel θ j hj1 hjK

/-- Membership characterization for `stageIndices`. -/
theorem mem_stageIndices_iff {ιf : Type*} {T : ℝ} {K : ℕ}
    (G : NonuniformTimeGrid T K) (θ : ℝ) (j : ℕ) (hj1 : 1 ≤ j) (hjK : j ≤ K)
    (Sf : Finset ιf) (tf : ιf → ℝ) (i : ιf) :
    i ∈ stageIndices G θ j hj1 hjK Sf tf ↔
      i ∈ Sf ∧ tf i ≤ G.shiftedTimeLevel θ j hj1 hjK := by
  simp [stageIndices]

/-- Stage-wise nesting monotonicity $\mathcal{I}_f^{j_1} \subseteq \mathcal{I}_f^{j_2}$ for
$1 \le j_1 \le j_2 \le K$ and $0 < \theta < 1$. -/
theorem stageIndices_mono {ιf : Type*} {T : ℝ} {K : ℕ}
    (G : NonuniformTimeGrid T K) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {j₁ j₂ : ℕ} (hj₁1 : 1 ≤ j₁) (hj₁K : j₁ ≤ K) (hj₂1 : 1 ≤ j₂) (hj₂K : j₂ ≤ K)
    (hle : j₁ ≤ j₂) (Sf : Finset ιf) (tf : ιf → ℝ) :
    stageIndices G θ j₁ hj₁1 hj₁K Sf tf ⊆ stageIndices G θ j₂ hj₂1 hj₂K Sf tf := by
  intro i hi
  rw [mem_stageIndices_iff] at hi ⊢
  exact ⟨hi.1, hi.2.trans (shiftedTimeLevel_mono G hθ0 hθ1 hj₁1 hj₁K hj₂1 hj₂K hle)⟩

/-- Monotonicity of stage sample counts $N_f^{j_1} \le N_f^{j_2}$ for $1 \le j_1 \le j_2 \le K$. -/
theorem stageIndices_card_mono {ιf : Type*} {T : ℝ} {K : ℕ}
    (G : NonuniformTimeGrid T K) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {j₁ j₂ : ℕ} (hj₁1 : 1 ≤ j₁) (hj₁K : j₁ ≤ K) (hj₂1 : 1 ≤ j₂) (hj₂K : j₂ ≤ K)
    (hle : j₁ ≤ j₂) (Sf : Finset ιf) (tf : ιf → ℝ) :
    (stageIndices G θ j₁ hj₁1 hj₁K Sf tf).card ≤
      (stageIndices G θ j₂ hj₂1 hj₂K Sf tf).card :=
  Finset.card_le_card (stageIndices_mono G hθ0 hθ1 hj₁1 hj₁K hj₂1 hj₂K hle Sf tf)

/-- Stage-$j$ forward XfPINN loss `\eqref{loss_XfPINN}`. -/
noncomputable def stageForwardLoss {X ιf : Type*} {T : ℝ} {K : ℕ}
    (G : NonuniformTimeGrid T K) (θ : ℝ) (j : ℕ) (hj1 : 1 ≤ j) (hjK : j ≤ K)
    (Sf : Finset ιf) (xf : ιf → X) (tf : ιf → ℝ) (gf : ιf → ℝ)
    (op : (X → ℝ → ℝ) → X → ℝ → ℝ) (v : X → ℝ → ℝ) : ℝ :=
  xfpinnForwardLoss (stageIndices G θ j hj1 hjK Sf tf) xf tf gf op v

/-- Stage-$j$ inverse XfPINN loss `\eqref{loss_XfPINN_inv}`. -/
noncomputable def stageInverseLoss {X ιf ιT : Type*} {T : ℝ} {K : ℕ}
    (G : NonuniformTimeGrid T K) (θ : ℝ) (j : ℕ) (hj1 : 1 ≤ j) (hjK : j ≤ K)
    (wf wT : ℝ)
    (Sf : Finset ιf) (xf : ιf → X) (tf : ιf → ℝ) (gf : ιf → ℝ)
    (ST : Finset ιT) (xT : ιT → X) (ψ : ιT → ℝ)
    (op : (X → ℝ → ℝ) → X → ℝ → ℝ) (v : X → ℝ → ℝ) : ℝ :=
  xfpinnInverseLoss wf wT T (stageIndices G θ j hj1 hjK Sf tf) xf tf gf ST xT ψ op v

/-- The stage-$j$ forward XfPINN loss is always nonnegative. -/
theorem stageForwardLoss_nonneg {X ιf : Type*} {T : ℝ} {K : ℕ}
    (G : NonuniformTimeGrid T K) (θ : ℝ) (j : ℕ) (hj1 : 1 ≤ j) (hjK : j ≤ K)
    (Sf : Finset ιf) (xf : ιf → X) (tf : ιf → ℝ) (gf : ιf → ℝ)
    (op : (X → ℝ → ℝ) → X → ℝ → ℝ) (v : X → ℝ → ℝ) :
    0 ≤ stageForwardLoss G θ j hj1 hjK Sf xf tf gf op v :=
  xfpinnForwardLoss_nonneg _ xf tf gf op v

/-- Any exact PDE solution at all collocation points achieves zero stage-$j$ forward loss. -/
theorem stageForwardLoss_eq_zero_of_exact {X ιf : Type*} {T : ℝ} {K : ℕ}
    (G : NonuniformTimeGrid T K) (θ : ℝ) (j : ℕ) (hj1 : 1 ≤ j) (hjK : j ≤ K)
    (Sf : Finset ιf) (xf : ιf → X) (tf : ιf → ℝ) (gf : ιf → ℝ)
    (op : (X → ℝ → ℝ) → X → ℝ → ℝ) (v : X → ℝ → ℝ)
    (hexact : ∀ i ∈ Sf, op v (xf i) (tf i) = gf i) :
    stageForwardLoss G θ j hj1 hjK Sf xf tf gf op v = 0 := by
  unfold stageForwardLoss xfpinnForwardLoss mseTerm
  have hsum :
      ∑ i ∈ stageIndices G θ j hj1 hjK Sf tf, (op v (xf i) (tf i) - gf i) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hiSf : i ∈ Sf := (mem_stageIndices_iff G θ j hj1 hjK Sf tf i).mp hi |>.1
    rw [hexact i hiSf, sub_self]
    norm_num
  rw [hsum, mul_zero]

/-- For nonnegative weights $w_f, w_T \ge 0$, the stage-$j$ inverse XfPINN loss is nonnegative. -/
theorem stageInverseLoss_nonneg {X ιf ιT : Type*} {T : ℝ} {K : ℕ}
    (G : NonuniformTimeGrid T K) (θ : ℝ) (j : ℕ) (hj1 : 1 ≤ j) (hjK : j ≤ K)
    {wf wT : ℝ} (hwf : 0 ≤ wf) (hwT : 0 ≤ wT)
    (Sf : Finset ιf) (xf : ιf → X) (tf : ιf → ℝ) (gf : ιf → ℝ)
    (ST : Finset ιT) (xT : ιT → X) (ψ : ιT → ℝ)
    (op : (X → ℝ → ℝ) → X → ℝ → ℝ) (v : X → ℝ → ℝ) :
    0 ≤ stageInverseLoss G θ j hj1 hjK wf wT Sf xf tf gf ST xT ψ op v :=
  xfpinnInverseLoss_nonneg hwf hwT T _ xf tf gf ST xT ψ op v

end LossFunctionals

/-! ### 5. Example 3.1 — Exact $d$-Dimensional NTFSDE Solution (Section 3.1, `\label{ex1}`) -/

section Example31

/-- Smooth exact solution of the $d$-dimensional Nonlinear Time-Fractional Subdiffusion Equation
(Example 3.1): $v(\mathbf{x}, t) = t^{2+\alpha} \prod_{j=1}^d \sin(\pi x_j)$ on $[0, 1]^d$. -/
noncomputable def ntfsdeExactSol (d : ℕ) (α : ℝ) (x : Fin d → ℝ) (t : ℝ) : ℝ :=
  t ^ (2 + α) * ∏ j : Fin d, Real.sin (Real.pi * x j)

/-- Definitional unfolding of `ntfsdeExactSol`. -/
theorem ntfsdeExactSol_def (d : ℕ) (α : ℝ) (x : Fin d → ℝ) (t : ℝ) :
    ntfsdeExactSol d α x t = t ^ (2 + α) * ∏ j : Fin d, Real.sin (Real.pi * x j) := rfl

/-- Exact initial condition $v(\mathbf{x}, 0) = 0$ for $\alpha > 0$. -/
theorem ntfsdeExactSol_zero {d : ℕ} {α : ℝ} (hα : 0 < α) (x : Fin d → ℝ) :
    ntfsdeExactSol d α x 0 = 0 := by
  have hne : (2 + α : ℝ) ≠ 0 := by linarith
  simp [ntfsdeExactSol, Real.zero_rpow hne]

/-- Exact homogeneous Dirichlet boundary condition $v(\mathbf{x}, t) = 0$ on
$\partial([0, 1]^d)$. -/
theorem ntfsdeExactSol_boundary {d : ℕ} (α : ℝ) {x : Fin d → ℝ}
    (hx : ∃ j : Fin d, x j = 0 ∨ x j = 1) (t : ℝ) :
    ntfsdeExactSol d α x t = 0 := by
  rw [ntfsdeExactSol_def]
  suffices hprod : ∏ j : Fin d, Real.sin (Real.pi * x j) = 0 by rw [hprod, mul_zero]
  obtain ⟨j, hj | hj⟩ := hx
  · exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  · exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj, Real.sin_pi])

/-- Exact left-sided Caputo fractional derivative of `ntfsdeExactSol`: for $0 < \alpha < 1$ and
$t > 0$,
${}_0^{\mathcal{C}}\partial_t^\alpha v(\mathbf{x}, t) =
\frac{\Gamma(3 + \alpha)}{2}\, t^2 \prod_{j=1}^d \sin(\pi x_j)$. -/
theorem caputoDeriv_ntfsdeExactSol {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (x : Fin d → ℝ) {t : ℝ} (ht : 0 < t) :
    MeasureTheory.caputoDeriv α 0 (ntfsdeExactSol d α x) t =
      (Real.Gamma (3 + α) / 2) * t ^ 2 * ∏ j : Fin d, Real.sin (Real.pi * x j) := by
  let S : ℝ := ∏ j : Fin d, Real.sin (Real.pi * x j)
  have hfun : ntfsdeExactSol d α x = fun s ↦ S * (s - 0) ^ (2 + α) := by
    ext s
    simp [ntfsdeExactSol, S, mul_comm]
  rw [hfun, MeasureTheory.caputoDeriv_def]
  have hderiv : deriv (fun s : ℝ ↦ S * (s - 0) ^ (2 + α)) =
      S • deriv (fun s : ℝ ↦ (s - 0) ^ (2 + α)) := by
    ext s
    simp [smul_eq_mul, deriv_const_mul_field]
  rw [hderiv, MeasureTheory.riemannLiouvilleIntegral_const_smul, smul_eq_mul,
    ← MeasureTheory.caputoDeriv_def,
    MeasureTheory.caputoDeriv_sub_rpow hα1 (by linarith : (0 : ℝ) < 2 + α) ht]
  have hG3 : Real.Gamma (3 : ℝ) = 2 := by
    have h2 : Real.Gamma (2 : ℝ) = 1 := by
      rw [show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
        one_mul]
    rw [show (3 : ℝ) = (2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num), h2, mul_one]
  have h2 : (2 + α + 1 - α : ℝ) = 3 := by ring
  have h1 : (2 + α + 1 : ℝ) = 3 + α := by ring
  have h3 : (2 + α - α : ℝ) = 2 := by ring
  rw [h2, h1, h3, hG3, sub_zero, Real.rpow_two]
  ring

/-- Helper: factoring the spatial product `∏ i, sin (π * update x j y i)` as
`sin (π * y)` times the complementary product over `i ≠ j`. -/
private lemma prod_sin_update {d : ℕ} (x : Fin d → ℝ) (j : Fin d) (y : ℝ) :
    (∏ i : Fin d, Real.sin (Real.pi * Function.update x j y i)) =
      Real.sin (Real.pi * y) *
        ∏ i ∈ Finset.univ.erase j, Real.sin (Real.pi * x i) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- Exact second spatial partial derivative of `ntfsdeExactSol` in coordinate $j$:
$\frac{\partial^2 v}{\partial x_j^2}(\mathbf{x}, t) = -\pi^2 v(\mathbf{x}, t)$. -/
theorem secondDeriv_ntfsdeExactSol {d : ℕ} (α : ℝ) (x : Fin d → ℝ) (t : ℝ) (j : Fin d) :
    deriv (fun u ↦ deriv (fun y ↦ ntfsdeExactSol d α (Function.update x j y) t) u) (x j) =
      -(Real.pi ^ 2) * ntfsdeExactSol d α x t := by
  let C : ℝ := t ^ (2 + α) * ∏ i ∈ Finset.univ.erase j, Real.sin (Real.pi * x i)
  have hfn : (fun y ↦ ntfsdeExactSol d α (Function.update x j y) t) =
      fun y ↦ C * Real.sin (Real.pi * y) := by
    ext y
    rw [ntfsdeExactSol_def, prod_sin_update]
    dsimp only [C]
    ring
  have hd1 : deriv (fun y ↦ C * Real.sin (Real.pi * y)) =
      fun u ↦ C * (Real.pi * Real.cos (Real.pi * u)) := by
    ext u
    have hlin : HasDerivAt (fun y : ℝ ↦ Real.pi * y) Real.pi u := by
      simpa using (hasDerivAt_id u).const_mul Real.pi
    have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (Real.pi * y))
        (Real.cos (Real.pi * u) * Real.pi) u := (Real.hasDerivAt_sin (Real.pi * u)).comp u hlin
    have hmul := hsin.const_mul C
    rw [hmul.deriv]
    ring
  have hd2 : HasDerivAt (fun u : ℝ ↦ C * (Real.pi * Real.cos (Real.pi * u)))
      (-(Real.pi ^ 2) * (C * Real.sin (Real.pi * x j))) (x j) := by
    have hlin : HasDerivAt (fun u : ℝ ↦ Real.pi * u) Real.pi (x j) := by
      simpa using (hasDerivAt_id (x j)).const_mul Real.pi
    have hcos : HasDerivAt (fun u : ℝ ↦ Real.cos (Real.pi * u))
        (-Real.sin (Real.pi * x j) * Real.pi) (x j) :=
      (Real.hasDerivAt_cos (Real.pi * x j)).comp (x j) hlin
    have hmul := (hcos.const_mul Real.pi).const_mul C
    convert hmul using 1
    ring
  have hval : C * Real.sin (Real.pi * x j) = ntfsdeExactSol d α x t := by
    dsimp only [C]
    rw [ntfsdeExactSol_def, ← Finset.mul_prod_erase Finset.univ
      (fun i : Fin d ↦ Real.sin (Real.pi * x i)) (Finset.mem_univ j)]
    ring
  rw [hfn, hd1, hd2.deriv, hval]

/-- Exact spatial Laplacian of `ntfsdeExactSol` in dimension $d$:
$\Delta v(\mathbf{x}, t) = \sum_{j=1}^d \frac{\partial^2 v}{\partial x_j^2}(\mathbf{x}, t)
= -d\,\pi^2 v(\mathbf{x}, t)$. -/
theorem laplacian_ntfsdeExactSol {d : ℕ} (α : ℝ) (x : Fin d → ℝ) (t : ℝ) :
    (∑ j : Fin d,
      deriv (fun u ↦ deriv (fun y ↦ ntfsdeExactSol d α (Function.update x j y) t) u) (x j)) =
      -(d : ℝ) * Real.pi ^ 2 * ntfsdeExactSol d α x t := by
  simp_rw [secondDeriv_ntfsdeExactSol]
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Exact manufactured body force $g(\mathbf{x}, t)$ for the $d$-dimensional NTFSDE of Example 3.1:
$g(\mathbf{x}, t) = \frac{\Gamma(3 + \alpha)}{2} t^2 \prod_{j=1}^d \sin(\pi x_j)
+ \lambda_1 (v^3 - v) + \lambda_2 d \pi^2 v$. -/
noncomputable def ntfsdeSource (d : ℕ) (α lam1 lam2 : ℝ) (x : Fin d → ℝ) (t : ℝ) : ℝ :=
  (Real.Gamma (3 + α) / 2) * t ^ 2 * (∏ j : Fin d, Real.sin (Real.pi * x j)) +
    lam1 * ((ntfsdeExactSol d α x t) ^ 3 - ntfsdeExactSol d α x t) +
    lam2 * ((d : ℝ) * Real.pi ^ 2 * ntfsdeExactSol d α x t)

/-- **Example 3.1 ($d$-dimensional NTFSDE)**: for $0 < \alpha < 1$, $t > 0$, and arbitrary
parameters $\lambda_1, \lambda_2 \in \mathbb{R}$, `ntfsdeExactSol d α` satisfies the nonlinear
time-fractional subdiffusion equation
${}_0^{\mathcal{C}}\partial_t^\alpha v + \lambda_1(v^3 - v) - \lambda_2 \Delta v = g$. -/
theorem ntfsdeExactSol_satisfies_pde {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (lam1 lam2 : ℝ) (x : Fin d → ℝ) {t : ℝ} (ht : 0 < t) :
    MeasureTheory.caputoDeriv α 0 (ntfsdeExactSol d α x) t +
        lam1 * ((ntfsdeExactSol d α x t) ^ 3 - ntfsdeExactSol d α x t) -
        lam2 * (∑ j : Fin d,
          deriv (fun u ↦ deriv (fun y ↦ ntfsdeExactSol d α (Function.update x j y) t) u) (x j)) =
      ntfsdeSource d α lam1 lam2 x t := by
  rw [caputoDeriv_ntfsdeExactSol hα0 hα1 x ht, laplacian_ntfsdeExactSol, ntfsdeSource]
  ring

/-- Explicit 1D specialization of Example 3.1:
$v(x, t) = t^{2+\alpha} \sin(\pi x)$ on $[0, 1]$ solves the 1D NTFSDE with source
`ntfsdeSource 1 α lam1 lam2`. -/
theorem ntfsdeExactSol_1d_satisfies_pde {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (lam1 lam2 x : ℝ) {t : ℝ} (ht : 0 < t) :
    ntfsdeExactSol 1 α ![x] t = t ^ (2 + α) * Real.sin (Real.pi * x) ∧
      MeasureTheory.caputoDeriv α 0 (ntfsdeExactSol 1 α ![x]) t +
          lam1 * ((ntfsdeExactSol 1 α ![x] t) ^ 3 - ntfsdeExactSol 1 α ![x] t) -
          lam2 * deriv (fun u ↦
            deriv (fun y ↦ ntfsdeExactSol 1 α (Function.update ![x] 0 y) t) u) x =
        ntfsdeSource 1 α lam1 lam2 ![x] t := by
  refine ⟨by simp [ntfsdeExactSol], ?_⟩
  simpa [Fin.sum_univ_one] using ntfsdeExactSol_satisfies_pde hα0 hα1 lam1 lam2 ![x] ht

/-- Explicit 2D specialization of Example 3.1:
$v(x, y, t) = t^{2+\alpha} \sin(\pi x)\sin(\pi y)$ on $[0, 1]^2$ solves the 2D NTFSDE. -/
theorem ntfsdeExactSol_2d_satisfies_pde {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (lam1 lam2 x y : ℝ) {t : ℝ} (ht : 0 < t) :
    ntfsdeExactSol 2 α ![x, y] t =
        t ^ (2 + α) * (Real.sin (Real.pi * x) * Real.sin (Real.pi * y)) ∧
      MeasureTheory.caputoDeriv α 0 (ntfsdeExactSol 2 α ![x, y]) t +
          lam1 * ((ntfsdeExactSol 2 α ![x, y] t) ^ 3 - ntfsdeExactSol 2 α ![x, y] t) -
          lam2 * (∑ j : Fin 2,
            deriv (fun u ↦
              deriv (fun z ↦ ntfsdeExactSol 2 α (Function.update ![x, y] j z) t) u)
              (![x, y] j)) =
        ntfsdeSource 2 α lam1 lam2 ![x, y] t :=
  ⟨by simp [ntfsdeExactSol, Fin.prod_univ_two],
    ntfsdeExactSol_satisfies_pde hα0 hα1 lam1 lam2 ![x, y] ht⟩

/-- Explicit 3D specialization of Example 3.1:
$v(x, y, z, t) = t^{2+\alpha} \sin(\pi x)\sin(\pi y)\sin(\pi z)$ on $[0, 1]^3$ solves the 3D
NTFSDE. -/
theorem ntfsdeExactSol_3d_satisfies_pde {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (lam1 lam2 x y z : ℝ) {t : ℝ} (ht : 0 < t) :
    ntfsdeExactSol 3 α ![x, y, z] t =
        t ^ (2 + α) * (Real.sin (Real.pi * x) * Real.sin (Real.pi * y) * Real.sin (Real.pi * z)) ∧
      MeasureTheory.caputoDeriv α 0 (ntfsdeExactSol 3 α ![x, y, z]) t +
          lam1 * ((ntfsdeExactSol 3 α ![x, y, z] t) ^ 3 - ntfsdeExactSol 3 α ![x, y, z] t) -
          lam2 * (∑ j : Fin 3,
            deriv (fun u ↦
              deriv (fun w ↦ ntfsdeExactSol 3 α (Function.update ![x, y, z] j w) t) u)
              (![x, y, z] j)) =
        ntfsdeSource 3 α lam1 lam2 ![x, y, z] t :=
  ⟨by simp [ntfsdeExactSol, Fin.prod_univ_three],
    ntfsdeExactSol_satisfies_pde hα0 hα1 lam1 lam2 ![x, y, z] ht⟩

end Example31

/-! ### 6. Concrete Non-Vacuity Witness (Section 3.1 Swish XfPINN Configuration) -/

section NonVacuityWitness

/-- Concrete depth-2 Swish-adaptive XfPINN specification for the 1D Example 3.1 setup with input
width $2$ for $(x, t)$, hidden width $4$, scalar output width $1$, optimal scaling factor $n = 3$
(Section 3.1), and initial trainable slope $a = 1$. -/
noncomputable def example31SwishSpec : TauCeti.Neuromanifold.MLPSpec ℝ 2 :=
  adaptiveMLPSpec 2 ![2, 4, 1] swishAct 3 1

/-- Non-vacuity witness for the 1D Swish($n a x$) XfPINN hard-constraint trial solution with
$n = 3$, $a = 1$, and mask $\rho(x) = x(1 - x)$: there exists a nontrivial parameter choice
$\Theta$ whose hard-constraint trial function $\tilde{v}(x, t) = t\,x(1-x)\,v_{NN}(x, t; \Theta)$
satisfies the exact initial condition $\tilde{v}(x, 0) = 0$ and boundary conditions
$\tilde{v}(0, t) = \tilde{v}(1, t) = 0$ identically, while attaining a strictly positive interior
value $\tilde{v}(1/2, 1) > 0$ and supporting nested stage training sets on
`benchmarkGradedGrid`. -/
theorem example31_swish_xfpinn_witness :
    ∃ (θ : (adaptiveMLPSpec 2 ![2, 4, 1] swishAct 3 1).Parameters),
      let vtilde : (Fin 1 → ℝ) → ℝ → ℝ :=
        hardConstraintAnsatz (unitCubeMask 1)
          (pinnOutput (L := 2) (dSpace := 1) (d := ![2, 4, 1]) (by decide) (by decide)
            swishAct 3 1 θ)
      (∀ x : Fin 1 → ℝ, vtilde x 0 = 0) ∧
        (∀ t : ℝ, vtilde ![0] t = 0 ∧ vtilde ![1] t = 0) ∧
        0 < vtilde ![1 / 2] 1 ∧
        stageIndices benchmarkGradedGrid (offsetParam (1 / 2)) 2 (by decide) (by decide)
            ({0, 1} : Finset (Fin 2)) (![1 / 1000, 1 / 2]) ⊆
          stageIndices benchmarkGradedGrid (offsetParam (1 / 2)) 8 (by decide) le_rfl
            ({0, 1} : Finset (Fin 2)) (![1 / 1000, 1 / 2]) := by
  let θ : (adaptiveMLPSpec 2 ![2, 4, 1] swishAct 3 1).Parameters :=
    fun _ ↦ (Matrix.of fun _ _ ↦ (1 : ℝ), fun _ ↦ 0)
  refine ⟨θ, ?_, ?_, ?_, ?_⟩
  · intro x
    exact hardConstraintAnsatz_zero _ _ x
  · intro t
    exact ⟨hardConstraintAnsatz_unitCube_boundary _ ⟨0, Or.inl rfl⟩ t,
      hardConstraintAnsatz_unitCube_boundary _ ⟨0, Or.inr rfl⟩ t⟩
  · rw [hardConstraintAnsatz_def, unitCubeMask_def, Fin.prod_univ_one]
    have hmask : (0 : ℝ) < (![(1 / 2 : ℝ)] 0) * (1 - ![(1 / 2 : ℝ)] 0) := by norm_num
    have hnn : 0 < pinnOutput (L := 2) (dSpace := 1) (d := ![2, 4, 1]) (by decide) (by decide)
        swishAct 3 1 θ ![1 / 2] 1 := by
      unfold pinnOutput
      rw [adaptiveMLPSpec_evalPrefix_output 1 ![2, 4, 1] swishAct 3 1 θ]
      have hhid := adaptiveMLPSpec_evalPrefix_hidden 2 ![2, 4, 1] swishAct 3 1 θ
        (fun i ↦ Fin.snoc (α := fun _ ↦ ℝ) ![1 / 2] 1 (Fin.cast (by decide) i))
        (0 : Fin 2) (by decide)
      have h0 := adaptiveMLPSpec_evalPrefix_zero 2 ![2, 4, 1] swishAct 3 1 θ
        (fun i ↦ Fin.snoc (α := fun _ ↦ ℝ) ![1 / 2] 1 (Fin.cast (by decide) i))
      change 0 < ((θ (Fin.last 1)).1.mulVec
        ((adaptiveMLPSpec 2 ![2, 4, 1] swishAct 3 1).evalPrefix θ
          (fun i ↦ Fin.snoc (α := fun _ ↦ ℝ) ![1 / 2] 1 (Fin.cast (by decide) i))
          (0 : Fin 2).succ)) (Fin.cast (by decide) 0) +
          (θ (Fin.last 1)).2 (Fin.cast (by decide) 0)
      rw [hhid]
      change 0 < ((θ (Fin.last 1)).1.mulVec
        (fun j ↦ adaptiveActivation swishAct 3 1
          (((θ (0 : Fin 2)).1.mulVec
            ((adaptiveMLPSpec 2 ![2, 4, 1] swishAct 3 1).evalPrefix θ
              (fun i ↦ Fin.snoc (α := fun _ ↦ ℝ) ![1 / 2] 1 (Fin.cast (by decide) i)) 0)) j +
            (θ (0 : Fin 2)).2 j))) (Fin.cast (by decide) 0) +
          (θ (Fin.last 1)).2 (Fin.cast (by decide) 0)
      have hinner : 0 < ∑ k : Fin ((adaptiveMLPSpec 2 ![2, 4, 1] swishAct 3 1).width 0),
          Fin.snoc (α := fun _ ↦ ℝ) ![1 / 2] 1 (Fin.cast (by decide) k) := by
        have hne2 : (Finset.univ : Finset (Fin ((adaptiveMLPSpec 2 ![2, 4, 1] swishAct 3 1).width
            0))).Nonempty := ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
        refine Finset.sum_pos (fun k _ ↦ ?_) hne2
        have hk : k.val = 0 ∨ k.val = 1 := by
          have := k.isLt
          change k.val < 2 at this
          omega
        rcases hk with h0k | h1k
        · have hk' : Fin.cast (by decide) k = (0 : Fin 2) := Fin.ext h0k
          rw [hk']
          simp [Fin.snoc]
        · have hk' : Fin.cast (by decide) k = (1 : Fin 2) := Fin.ext h1k
          rw [hk']
          simp [Fin.snoc]
      have hterm : ∀ j : Fin ((adaptiveMLPSpec 2 ![2, 4, 1] swishAct 3 1).width (0 : Fin 2).succ),
          0 < 3 * 1 * (∑ k : Fin ((adaptiveMLPSpec 2 ![2, 4, 1] swishAct 3 1).width 0),
            Fin.snoc (α := fun _ ↦ ℝ) ![1 / 2] 1 (Fin.cast (by decide) k)) *
            Real.sigmoid (3 * 1 *
              ∑ k : Fin ((adaptiveMLPSpec 2 ![2, 4, 1] swishAct 3 1).width 0),
                Fin.snoc (α := fun _ ↦ ℝ) ![1 / 2] 1 (Fin.cast (by decide) k)) := fun _ ↦ by
        have hsig : 0 < Real.sigmoid (3 * 1 *
            ∑ k : Fin ((adaptiveMLPSpec 2 ![2, 4, 1] swishAct 3 1).width 0),
              Fin.snoc (α := fun _ ↦ ℝ) ![1 / 2] 1 (Fin.cast (by decide) k)) :=
          Real.sigmoid_pos _
        positivity
      rw [h0]
      simp only [θ, Matrix.mulVec, dotProduct, Matrix.of_apply, adaptiveActivation, swishAct,
        one_mul, add_zero]
      have hne4 : (Finset.univ : Finset (Fin ((adaptiveMLPSpec 2 ![2, 4, 1] swishAct 3 1).width
          (0 : Fin 2).succ))).Nonempty := ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
      exact Finset.sum_pos (fun j _ ↦ hterm j) hne4
    nlinarith
  · exact stageIndices_mono benchmarkGradedGrid
      (offsetParam_pos (by norm_num : (0 : ℝ) < 1 / 2))
      (offsetParam_lt_one (by norm_num : (1 / 2 : ℝ) < 1))
      (by decide) (by decide) (by decide) le_rfl (by decide) _ _

end NonVacuityWitness

end

end Papers.arxiv_2605_01305
