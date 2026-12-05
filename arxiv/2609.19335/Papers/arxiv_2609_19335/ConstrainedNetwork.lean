

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Badr Oulgiht, "Deep Learning for Singular
   PDEs: A Weighted Neural Network Approach", arXiv:2609.19335v1,
   https://arxiv.org/abs/2609.19335v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.DissipativeExponential
public import TauCeti.Geometry.Neuromanifold.MLP.Parameters

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Hard-Constrained Positivity-Preserving Neural Networks for Singular Elliptic PDEs

Formalizes Sections 3.0–3.2 of Badr Oulgiht, *Deep Learning for Singular PDEs: A Weighted Neural
Network Approach* (`arXiv:2609.19335v1`, `main.tex`), constructing
smooth `tanh`-activated multilayer perceptrons together with boundary-vanishing and
positivity-preserving output representations for weakly singular semilinear elliptic boundary-value
problems.

## Main declarations

- **Hyperbolic tangent and Softplus regularity**:
  `hasDerivAt_tanh`, `hasDerivAt_tanh_inv_cosh_sq`, `deriv_tanh_eq`, `abs_tanh_lt_one`,
  `contDiff_tanh`, `contDiff_softplus`, `deriv_softplus_pos`, `deriv_softplus_lt_one`,
  `hasDerivAt_deriv_softplus`, `deriv_deriv_softplus`, `deriv_deriv_softplus_pos`,
  `deriv_deriv_softplus_le_quarter`, `softplusInv`, `softplusInv_def`, `exp_softplusInv`,
  `softplus_softplusInv`, `softplusInv_softplus`, `contDiffOn_softplusInv`.
- **Unconstrained `tanh` multilayer perceptron**:
  `mlpWidth`, `mlpWidth_def`, `mlpWidth_zero`, `mlpWidth_castSucc_succ`, `mlpWidth_last`,
  `instNeZeroMlpWidthLast`, `instNeZeroTanhMLPSpecWidthLast`,
  `instNeZeroTanhMLPSpecWidthSuccLast`, `tanhMLPSpec`, `tanhMLPSpec_width`,
  `tanhMLPSpec_activation`, `nnHidden`, `nnHidden_def`, `nnHidden_zero`,
  `nnHidden_castSucc_succ`, `nnOutput`, `nnOutput_def`, `nnOutput_eq_affine_last`,
  `card_parameterIndex_tanhMLPSpec`, `card_parameterIndex_tanhMLPSpec_zero`,
  `card_parameterIndex_tanhMLPSpec_succ`, `contDiff_nnHidden_uncurry`,
  `contDiff_nnOutput_uncurry`, `contDiff_nnOutput`, `constNNParams`, `constNNParams_fst`,
  `constNNParams_snd_castSucc`, `constNNParams_snd_last`, `nnOutput_constNNParams`, `euclid1D`,
  `euclid1D_apply_zero`, `euclid1D_symm_apply`, `nnOutput1D`, `nnOutput1D_def`,
  `contDiff_nnOutput1D`, `nnOutput1D_constNNParams`.
- **Hard Dirichlet boundary constraint and interior positivity**:
  `IsBoundaryFactor`, `isBoundaryFactor_def`, `isBoundaryFactor_iff`, `constrainedRep`,
  `constrainedRep_def`, `constrainedRep_apply`, `constrainedRep_eq_zero_of_mem_frontier`,
  `constrainedRep_pos_of_mem`, `hardConstrainedNN`, `hardConstrainedNN_def`,
  `hardConstrainedNN_apply`, `hardConstrainedNN_eq_zero_of_mem_frontier`,
  `hardConstrainedNN_pos_of_mem`, `contDiff_hardConstrainedNN`, `contDiffAt_hardConstrainedNN`,
  `contDiff_hardConstrainedNN_uncurry`, `hardConstrainedNN_constNNParams_softplusInv`,
  `hardConstrainedNN_constNNParams_softplusInv_apply`.
- **One-dimensional and Euclidean-ball boundary factors**:
  `boundaryFactor1D`, `boundaryFactor1D_def`, `boundaryFactor1D_zero`, `boundaryFactor1D_one`,
  `boundaryFactor1D_symm`, `boundaryFactor1D_pos_iff`, `boundaryFactor1D_nonneg_iff`,
  `boundaryFactor1D_eq_zero_iff`, `boundaryFactor1D_le_quarter`, `frontier_Ioo_zero_one`,
  `isBoundaryFactor_boundaryFactor1D`, `contDiff_boundaryFactor1D`, `hasDerivAt_boundaryFactor1D`,
  `deriv_boundaryFactor1D`, `hasDerivAt_deriv_boundaryFactor1D`, `deriv_deriv_boundaryFactor1D`,
  `boundaryFactorEuclid1D`, `boundaryFactorEuclid1D_def`, `boundaryFactorEuclid1D_euclid1D`,
  `isBoundaryFactor_boundaryFactorEuclid1D`, `contDiff_boundaryFactorEuclid1D`,
  `hardConstrainedNN1D`, `hardConstrainedNN1D_def`, `hardConstrainedNN1D_eq_hardConstrainedNN`,
  `hardConstrainedNN1D_zero`, `hardConstrainedNN1D_one`, `hardConstrainedNN1D_pos`,
  `contDiff_hardConstrainedNN1D`, `ballBoundaryFactor`, `ballBoundaryFactor_def`,
  `isBoundaryFactor_ballBoundaryFactor`, `contDiff_ballBoundaryFactor`,
  `contDiff_top_ballBoundaryFactor`,
  `hardConstrainedNN_ballBoundaryFactor_eq_zero_of_mem_sphere`,
  `hardConstrainedNN_ballBoundaryFactor_pos_of_mem_ball`.

## Source correspondence

From `main.tex` (`arXiv:2609.19335v1`), lines 394–746:

- Section 3.0 (`\label{sec:methodology}`):
  - `\label{eq:general_constrained_representation}`: `constrainedRep`, `constrainedRep_apply`,
    `constrainedRep_eq_zero_of_mem_frontier`, `constrainedRep_pos_of_mem`.
  - `\label{eq:eta_boundary}` and `\label{eq:eta_positive}`: `IsBoundaryFactor`,
    `isBoundaryFactor_iff`.
- Section 3.1 (`\label{subsec:nn_approximation}`):
  - `\label{eq:nn_output}`: `nnOutput`, `nnOutput_eq_affine_last`, `nnOutput1D`,
    `constNNParams`, `nnOutput_constNNParams`, `nnOutput1D_constNNParams`.
  - `\label{eq:hidden_layers}`: `mlpWidth`, `tanhMLPSpec`, `nnHidden`, `nnHidden_zero`,
    `nnHidden_castSucc_succ`.
  - `\label{eq:network_parameters}`: `card_parameterIndex_tanhMLPSpec`,
    `card_parameterIndex_tanhMLPSpec_zero`, `card_parameterIndex_tanhMLPSpec_succ`,
    `contDiff_nnHidden_uncurry`, `contDiff_nnOutput_uncurry`, `contDiff_nnOutput`,
    `contDiff_nnOutput1D`.
  - `\label{eq:tanh_activation}`: `hasDerivAt_tanh`, `hasDerivAt_tanh_inv_cosh_sq`,
    `deriv_tanh_eq`, `abs_tanh_lt_one`, `contDiff_tanh`.
  - `\label{eq:constrained_nn_recall}`: `hardConstrainedNN`, `hardConstrainedNN_apply`.
- Section 3.2 (`\label{subsec:hard_boundary}`):
  - `\label{eq:eta_zero}` and `\label{eq:eta_interior}`: `IsBoundaryFactor`,
    `ballBoundaryFactor`, `isBoundaryFactor_ballBoundaryFactor`, `contDiff_ballBoundaryFactor`,
    `contDiff_top_ballBoundaryFactor`.
  - `\label{eq:hard_constraint}`: `hardConstrainedNN`, `hardConstrainedNN_eq_zero_of_mem_frontier`,
    `contDiff_hardConstrainedNN`, `contDiffAt_hardConstrainedNN`,
    `contDiff_hardConstrainedNN_uncurry`, `hardConstrainedNN_constNNParams_softplusInv`,
    `hardConstrainedNN_ballBoundaryFactor_eq_zero_of_mem_sphere`.
  - `\label{eq:softplus}`: `contDiff_softplus`, `deriv_softplus_pos`, `deriv_softplus_lt_one`,
    `hasDerivAt_deriv_softplus`, `deriv_deriv_softplus`, `deriv_deriv_softplus_pos`,
    `deriv_deriv_softplus_le_quarter`, `softplusInv`, `exp_softplusInv`, `softplus_softplusInv`,
    `softplusInv_softplus`, `contDiffOn_softplusInv`.
  - `\label{eq:eta_1d}`: `boundaryFactor1D`, `boundaryFactor1D_zero`, `boundaryFactor1D_one`,
    `boundaryFactor1D_symm`, `boundaryFactor1D_pos_iff`, `boundaryFactor1D_nonneg_iff`,
    `boundaryFactor1D_eq_zero_iff`, `boundaryFactor1D_le_quarter`, `frontier_Ioo_zero_one`,
    `isBoundaryFactor_boundaryFactor1D`, `contDiff_boundaryFactor1D`,
    `boundaryFactorEuclid1D`, `isBoundaryFactor_boundaryFactorEuclid1D`.
  - `\label{eq:hard_constraint_1d}`: `hardConstrainedNN1D`,
    `hardConstrainedNN1D_eq_hardConstrainedNN`, `hardConstrainedNN1D_zero`,
    `hardConstrainedNN1D_one`, `hardConstrainedNN1D_pos`, `contDiff_hardConstrainedNN1D`.
  - `\label{eq:positive_approximation}`: `hardConstrainedNN_pos_of_mem`,
    `hardConstrainedNN_ballBoundaryFactor_pos_of_mem_ball`.

-/

public section

noncomputable section

open Matrix Set
open scoped ContDiff Topology

namespace Papers.arxiv_2609_19335

/-! ### 1. Hyperbolic Tangent and Softplus Higher Regularity -/

section Activations

/-- The hyperbolic tangent has derivative `1 - tanh z ^ 2` at every real `z`. -/
theorem hasDerivAt_tanh (z : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh z ^ 2) z :=
  (Real.one_sub_tanh_sq z).symm ▸ Real.hasDerivAt_tanh z

/-- The hyperbolic tangent has derivative `(cosh z ^ 2)⁻¹` at every real `z`. -/
theorem hasDerivAt_tanh_inv_cosh_sq (z : ℝ) : HasDerivAt Real.tanh ((Real.cosh z ^ 2)⁻¹) z :=
  one_div (Real.cosh z ^ 2) ▸ Real.hasDerivAt_tanh z

/-- Closed-form identity `deriv Real.tanh z = 1 - Real.tanh z ^ 2` for every real `z`. -/
theorem deriv_tanh_eq (z : ℝ) : deriv Real.tanh z = 1 - Real.tanh z ^ 2 :=
  (hasDerivAt_tanh z).deriv

/-- Strict unit-interval bound `|tanh z| < 1` for every real `z`. -/
theorem abs_tanh_lt_one (z : ℝ) : |Real.tanh z| < 1 :=
  Real.abs_tanh_lt_one z

/-- Smoothness (`C^n` for any `n : WithTop ℕ∞`, including `C^∞`) of `Real.tanh`. -/
theorem contDiff_tanh {n : WithTop ℕ∞} : ContDiff ℝ n Real.tanh :=
  Real.contDiff_tanh

/-- Smoothness (`C^n` for any `n : WithTop ℕ∞`, including `C^∞`) of `Real.softplus`. -/
theorem contDiff_softplus {n : WithTop ℕ∞} : ContDiff ℝ n Real.softplus := by
  have hfun : Real.softplus = fun z ↦ Real.log (1 + Real.exp z) := funext Real.softplus_def
  rw [hfun]
  exact (contDiff_const.add Real.contDiff_exp).log fun _ ↦ by positivity

/-- Strict positivity of the first derivative of `Real.softplus` at every real `z`. -/
theorem deriv_softplus_pos (z : ℝ) : 0 < deriv Real.softplus z := by
  rw [Real.deriv_softplus]
  positivity

/-- Strict upper bound `deriv Real.softplus z < 1` at every real `z`. -/
theorem deriv_softplus_lt_one (z : ℝ) : deriv Real.softplus z < 1 := by
  rw [Real.deriv_softplus, div_lt_one (by positivity)]
  linarith

/-- Second derivative of `Real.softplus`: `d/dz (deriv softplus)(z) = exp z / (1 + exp z) ^ 2`. -/
theorem hasDerivAt_deriv_softplus (z : ℝ) :
    HasDerivAt (deriv Real.softplus) (Real.exp z / (1 + Real.exp z) ^ 2) z := by
  have hfun : deriv Real.softplus = fun y ↦ Real.exp y / (1 + Real.exp y) :=
    funext Real.deriv_softplus
  rw [hfun]
  convert (Real.hasDerivAt_exp z).div ((Real.hasDerivAt_exp z).const_add 1) (by positivity) using 1
  ring

/-- Closed form for the second derivative of `Real.softplus`. -/
@[simp]
theorem deriv_deriv_softplus (z : ℝ) :
    deriv (deriv Real.softplus) z = Real.exp z / (1 + Real.exp z) ^ 2 :=
  (hasDerivAt_deriv_softplus z).deriv

/-- Strict positivity of the second derivative of `Real.softplus` at every real `z`. -/
theorem deriv_deriv_softplus_pos (z : ℝ) : 0 < deriv (deriv Real.softplus) z := by
  rw [deriv_deriv_softplus]
  positivity

/-- Sharp global upper bound `deriv (deriv Real.softplus) z ≤ 1 / 4` for all real `z`. -/
theorem deriv_deriv_softplus_le_quarter (z : ℝ) : deriv (deriv Real.softplus) z ≤ 1 / 4 := by
  rw [deriv_deriv_softplus, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
  nlinarith [sq_nonneg (1 - Real.exp z)]

/-- Inverse of `Real.softplus` on `(0, ∞)`, given by `y ↦ log (exp y - 1)`. -/
noncomputable def softplusInv (y : ℝ) : ℝ :=
  Real.log (Real.exp y - 1)

/-- Definitional formula for `softplusInv`. -/
theorem softplusInv_def (y : ℝ) : softplusInv y = Real.log (Real.exp y - 1) := by
  rfl

/-- Exponential of `softplusInv y` for `0 < y`. -/
@[simp, grind =]
theorem exp_softplusInv {y : ℝ} (hy : 0 < y) : Real.exp (softplusInv y) = Real.exp y - 1 := by
  rw [softplusInv_def]
  exact Real.exp_log (sub_pos.mpr (Real.one_lt_exp_iff.mpr hy))

/-- Right-inverse identity `softplus (softplusInv y) = y` for `0 < y`. -/
@[simp, grind =]
theorem softplus_softplusInv {y : ℝ} (hy : 0 < y) : Real.softplus (softplusInv y) = y := by
  rw [Real.softplus_def, exp_softplusInv hy, add_sub_cancel, Real.log_exp]

/-- Left-inverse identity `softplusInv (softplus z) = z` for all `z : ℝ`. -/
@[simp, grind =]
theorem softplusInv_softplus (z : ℝ) : softplusInv (Real.softplus z) = z := by
  rw [softplusInv_def, Real.exp_softplus, add_sub_cancel_left, Real.log_exp]

/-- Smoothness of `softplusInv` on the open positive half-line `(0, ∞)`. -/
theorem contDiffOn_softplusInv {n : WithTop ℕ∞} : ContDiffOn ℝ n softplusInv (Ioi 0) := by
  have hfun : softplusInv = fun y ↦ Real.log (Real.exp y - 1) := funext softplusInv_def
  rw [hfun]
  exact (Real.contDiff_exp.contDiffOn.sub contDiffOn_const).log fun y hy ↦
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr hy)).ne'

end Activations

/-! ### 2. Fully Connected `tanh` Feed-Forward Neural Network -/

section FeedForwardMLP

/-- Layer width tuple `(d, w_0, …, w_{L-1}, 1)` of a scalar-output feed-forward neural network
with input dimension `d` and `L` hidden layers of widths `w`. -/
@[expose] def mlpWidth {L : ℕ} (d : ℕ) (w : Fin L → ℕ) : Fin (L + 2) → ℕ :=
  Fin.cases d (Fin.snoc w 1)

/-- Definitional formula for `mlpWidth`. -/
theorem mlpWidth_def {L : ℕ} (d : ℕ) (w : Fin L → ℕ) :
    mlpWidth d w = Fin.cases d (Fin.snoc w 1) := by
  rfl

/-- The input layer width of `mlpWidth d w` is `d`. -/
@[simp, grind =]
theorem mlpWidth_zero {L : ℕ} (d : ℕ) (w : Fin L → ℕ) : mlpWidth d w 0 = d := by
  rfl

/-- Hidden layer `l + 1` of `mlpWidth d w` has width `w l`. -/
@[simp, grind =]
theorem mlpWidth_castSucc_succ {L : ℕ} (d : ℕ) (w : Fin L → ℕ) (l : Fin L) :
    mlpWidth d w l.castSucc.succ = w l := by
  simp [mlpWidth_def]

/-- The final scalar output layer of `mlpWidth d w` has width `1`. -/
@[simp, grind =]
theorem mlpWidth_last {L : ℕ} (d : ℕ) (w : Fin L → ℕ) :
    mlpWidth d w (Fin.last (L + 1)) = 1 := by
  change Fin.cases d (Fin.snoc w 1) (Fin.last L).succ = 1
  rw [Fin.cases_succ, Fin.snoc_last]

/-- The output layer width `mlpWidth d w (Fin.last (L + 1))` is nonzero, enabling `0` indexing. -/
instance instNeZeroMlpWidthLast {L : ℕ} (d : ℕ) (w : Fin L → ℕ) :
    NeZero (mlpWidth d w (Fin.last (L + 1))) :=
  ⟨by rw [mlpWidth_last]; exact one_ne_zero⟩

/-- Multilayer perceptron specification of depth `L + 1` over `ℝ` with widths `mlpWidth d w` and
`Real.tanh` hidden activations. -/
@[expose] noncomputable def tanhMLPSpec {L : ℕ} (d : ℕ) (w : Fin L → ℕ) :
    TauCeti.Neuromanifold.MLPSpec ℝ (L + 1) where
  width := mlpWidth d w
  activation _ := Real.tanh

/-- The layer width tuple of `tanhMLPSpec d w` is `mlpWidth d w`. -/
@[simp, grind =]
theorem tanhMLPSpec_width {L : ℕ} (d : ℕ) (w : Fin L → ℕ) :
    (tanhMLPSpec d w).width = mlpWidth d w := by
  rfl

/-- Every hidden layer of `tanhMLPSpec d w` applies `Real.tanh`. -/
@[simp, grind =]
theorem tanhMLPSpec_activation {L : ℕ} (d : ℕ) (w : Fin L → ℕ) (j : Fin L) :
    (tanhMLPSpec d w).activation j = Real.tanh := by
  rfl

/-- `NeZero` instance for the final output width of `tanhMLPSpec d w` at `Fin.last (L + 1)`. -/
instance instNeZeroTanhMLPSpecWidthLast {L : ℕ} (d : ℕ) (w : Fin L → ℕ) :
    NeZero ((tanhMLPSpec d w).width (Fin.last (L + 1))) :=
  instNeZeroMlpWidthLast d w

/-- `NeZero` instance for the final output width of `tanhMLPSpec d w` at `(Fin.last L).succ`. -/
instance instNeZeroTanhMLPSpecWidthSuccLast {L : ℕ} (d : ℕ) (w : Fin L → ℕ) :
    NeZero ((tanhMLPSpec d w).width (Fin.last L).succ) :=
  instNeZeroMlpWidthLast d w

/-- Prefix representation `z^i` at layer `i : Fin (L + 2)` of the `tanh` multilayer perceptron
evaluated at Euclidean input `x`. -/
noncomputable def nnHidden {L : ℕ} (d : ℕ) (w : Fin L → ℕ)
    (θ : (tanhMLPSpec d w).Parameters) (x : EuclideanSpace ℝ (Fin d)) (i : Fin (L + 2)) :
    Fin (mlpWidth d w i) → ℝ :=
  (tanhMLPSpec d w).evalPrefix θ x.ofLp i

/-- Definitional formula for `nnHidden` in terms of `MLPSpec.evalPrefix`. -/
theorem nnHidden_def {L : ℕ} (d : ℕ) (w : Fin L → ℕ)
    (θ : (tanhMLPSpec d w).Parameters) (x : EuclideanSpace ℝ (Fin d)) (i : Fin (L + 2)) :
    nnHidden d w θ x i = (tanhMLPSpec d w).evalPrefix θ x.ofLp i := by
  rfl

/-- Input-layer base case `z^0 = x` of `nnHidden`. -/
@[simp, grind =]
theorem nnHidden_zero {L : ℕ} (d : ℕ) (w : Fin L → ℕ)
    (θ : (tanhMLPSpec d w).Parameters) (x : EuclideanSpace ℝ (Fin d)) :
    nnHidden d w θ x 0 = x.ofLp :=
  (tanhMLPSpec d w).evalPrefix_zero θ x.ofLp

/-- Recursive hidden-layer propagation `z^{l+1} = tanh(W^{l+1} z^l + b^{l+1})`. -/
@[simp]
theorem nnHidden_castSucc_succ {L : ℕ} (d : ℕ) (w : Fin L → ℕ)
    (θ : (tanhMLPSpec d w).Parameters) (x : EuclideanSpace ℝ (Fin d)) (l : Fin L) :
    nnHidden d w θ x l.castSucc.succ =
      fun j ↦ Real.tanh (((θ l.castSucc).1 *ᵥ nnHidden d w θ x l.castSucc.castSucc) j +
        (θ l.castSucc).2 j) := by
  refine ((tanhMLPSpec d w).evalPrefix_succ θ x.ofLp l.castSucc).trans ?_
  rw [(tanhMLPSpec d w).layerActivation_castSucc l]
  rfl

/-- Scalar unconstrained output `u_θ(x)` of the `tanh` multilayer perceptron on `ℝ^d`. -/
noncomputable def nnOutput {L : ℕ} (d : ℕ) (w : Fin L → ℕ)
    (θ : (tanhMLPSpec d w).Parameters) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (tanhMLPSpec d w).realize θ x.ofLp 0

/-- Definitional formula for `nnOutput` in terms of `MLPSpec.realize`. -/
theorem nnOutput_def {L : ℕ} (d : ℕ) (w : Fin L → ℕ)
    (θ : (tanhMLPSpec d w).Parameters) (x : EuclideanSpace ℝ (Fin d)) :
    nnOutput d w θ x = (tanhMLPSpec d w).realize θ x.ofLp 0 := by
  rfl

/-- Affine output-layer representation `u_θ(x) = (W^{L+1} z^L)_0 + b^{L+1}_0`. -/
theorem nnOutput_eq_affine_last {L : ℕ} (d : ℕ) (w : Fin L → ℕ)
    (θ : (tanhMLPSpec d w).Parameters) (x : EuclideanSpace ℝ (Fin d)) :
    nnOutput d w θ x =
      ((θ (Fin.last L)).1 *ᵥ nnHidden d w θ x (Fin.last L).castSucc) 0 +
        (θ (Fin.last L)).2 0 := by
  exact congrFun ((tanhMLPSpec d w).realize_succ θ x.ofLp) 0

/-- Total number of scalar trainable parameters of `tanhMLPSpec d w`, summing weight matrix sizes
and bias vector sizes across all `L + 1` affine layers. -/
theorem card_parameterIndex_tanhMLPSpec {L : ℕ} (d : ℕ) (w : Fin L → ℕ) :
    Fintype.card (tanhMLPSpec d w).ParameterIndex =
      ∑ i : Fin (L + 1), (mlpWidth d w i.succ * mlpWidth d w i.castSucc + mlpWidth d w i.succ) :=
  (tanhMLPSpec d w).card_parameterIndex

/-- Parameter count of a zero-hidden-layer (`L = 0`) scalar network on `ℝ^d`: `d` weights plus
`1` bias. -/
theorem card_parameterIndex_tanhMLPSpec_zero (d : ℕ) (w : Fin 0 → ℕ) :
    Fintype.card (tanhMLPSpec d w).ParameterIndex = d + 1 := by
  rw [card_parameterIndex_tanhMLPSpec, Fin.sum_univ_one]
  change mlpWidth d w (Fin.last 1) * mlpWidth d w 0 + mlpWidth d w (Fin.last 1) = d + 1
  rw [mlpWidth_last, mlpWidth_zero, one_mul]

/-- Explicit decomposition of the trainable parameter count for `L + 1` hidden layers into input,
inter-hidden, and scalar output layers. -/
theorem card_parameterIndex_tanhMLPSpec_succ {L : ℕ} (d : ℕ) (w : Fin (L + 1) → ℕ) :
    Fintype.card (tanhMLPSpec d w).ParameterIndex =
      (w 0 * d + w 0) + (∑ l : Fin L, (w l.succ * w l.castSucc + w l.succ)) +
        (w (Fin.last L) + 1) := by
  rw [card_parameterIndex_tanhMLPSpec, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have h0 : mlpWidth d w (0 : Fin (L + 2)).succ * mlpWidth d w (0 : Fin (L + 2)).castSucc +
      mlpWidth d w (0 : Fin (L + 2)).succ = w 0 * d + w 0 := by
    have hs : (0 : Fin (L + 2)).succ = (0 : Fin (L + 1)).castSucc.succ := rfl
    have hc : (0 : Fin (L + 2)).castSucc = 0 := rfl
    rw [hs, hc, mlpWidth_castSucc_succ, mlpWidth_zero]
  have hmid : (∑ l : Fin L,
      (mlpWidth d w l.castSucc.succ.succ * mlpWidth d w l.castSucc.succ.castSucc +
        mlpWidth d w l.castSucc.succ.succ)) =
      ∑ l : Fin L, (w l.succ * w l.castSucc + w l.succ) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hs : l.castSucc.succ.succ = l.succ.castSucc.succ := rfl
    have hc : l.castSucc.succ.castSucc = l.castSucc.castSucc.succ := rfl
    rw [hs, hc, mlpWidth_castSucc_succ, mlpWidth_castSucc_succ]
  have hlast : mlpWidth d w (Fin.last L).succ.succ * mlpWidth d w (Fin.last L).succ.castSucc +
      mlpWidth d w (Fin.last L).succ.succ = w (Fin.last L) + 1 := by
    have hs : (Fin.last L).succ.succ = Fin.last (L + 2) := rfl
    have hc : (Fin.last L).succ.castSucc = (Fin.last L).castSucc.succ := rfl
    rw [hs, hc, mlpWidth_last, mlpWidth_castSucc_succ, one_mul]
  rw [h0, hmid, hlast]
  omega

private lemma contDiff_layerActivation_tanhMLPSpec {L : ℕ} (d : ℕ) (w : Fin L → ℕ)
    (k : Fin (L + 1)) {n : WithTop ℕ∞} :
    ContDiff ℝ n ((tanhMLPSpec d w).layerActivation k) := by
  refine Fin.lastCases ?_ (fun l ↦ ?_) k
  · rw [TauCeti.Neuromanifold.MLPSpec.layerActivation_last]
    exact contDiff_id
  · rw [TauCeti.Neuromanifold.MLPSpec.layerActivation_castSucc, tanhMLPSpec_activation]
    exact contDiff_tanh

/-- Joint `C^n` smoothness (in flattened network parameters and spatial coordinates) of every
layer representation `nnHidden`. -/
theorem contDiff_nnHidden_uncurry {L : ℕ} (d : ℕ) (w : Fin L → ℕ) (i : Fin (L + 2))
    {n : WithTop ℕ∞} :
    ContDiff ℝ n
      (fun p : ((tanhMLPSpec d w).ParameterIndex → ℝ) × EuclideanSpace ℝ (Fin d) ↦
        nnHidden d w ((tanhMLPSpec d w).parameterEquiv p.1) p.2 i) := by
  induction i using Fin.induction with
  | zero =>
    have h0 :
        (fun p : ((tanhMLPSpec d w).ParameterIndex → ℝ) × EuclideanSpace ℝ (Fin d) ↦
          nnHidden d w ((tanhMLPSpec d w).parameterEquiv p.1) p.2 0) =
        (fun p ↦ p.2.ofLp) := by
      funext p
      exact nnHidden_zero d w ((tanhMLPSpec d w).parameterEquiv p.1) p.2
    rw [h0]
    exact (PiLp.contDiff_ofLp (p := 2) (E := fun _ : Fin d ↦ ℝ)).comp contDiff_snd
  | succ k ih =>
    have hstep :
        (fun p : ((tanhMLPSpec d w).ParameterIndex → ℝ) × EuclideanSpace ℝ (Fin d) ↦
          nnHidden d w ((tanhMLPSpec d w).parameterEquiv p.1) p.2 k.succ) =
        (fun p j ↦ (tanhMLPSpec d w).layerActivation k
          ((((tanhMLPSpec d w).parameterEquiv p.1 k).1 *ᵥ
            nnHidden d w ((tanhMLPSpec d w).parameterEquiv p.1) p.2 k.castSucc) j +
            ((tanhMLPSpec d w).parameterEquiv p.1 k).2 j)) := by
      funext p
      exact (tanhMLPSpec d w).evalPrefix_succ ((tanhMLPSpec d w).parameterEquiv p.1) p.2.ofLp k
    rw [hstep]
    refine contDiff_pi.mpr fun j ↦ (contDiff_layerActivation_tanhMLPSpec d w k).comp ?_
    have hpre :
        (fun p : ((tanhMLPSpec d w).ParameterIndex → ℝ) × EuclideanSpace ℝ (Fin d) ↦
          ((((tanhMLPSpec d w).parameterEquiv p.1 k).1 *ᵥ
            nnHidden d w ((tanhMLPSpec d w).parameterEquiv p.1) p.2 k.castSucc) j +
            ((tanhMLPSpec d w).parameterEquiv p.1 k).2 j)) =
        (fun p : ((tanhMLPSpec d w).ParameterIndex → ℝ) × EuclideanSpace ℝ (Fin d) ↦
          (∑ m : Fin ((tanhMLPSpec d w).width k.castSucc),
            p.1 ⟨k, Sum.inl (j, m)⟩ *
              nnHidden d w ((tanhMLPSpec d w).parameterEquiv p.1) p.2 k.castSucc m) +
            p.1 ⟨k, Sum.inr j⟩) := by
      funext p
      simp [Matrix.mulVec, dotProduct]
    rw [hpre]
    refine (ContDiff.sum fun m _ ↦ ?_).add
      ((contDiff_apply ℝ (fun _ : (tanhMLPSpec d w).ParameterIndex ↦ ℝ)
        ⟨k, Sum.inr j⟩).comp contDiff_fst)
    exact ((contDiff_apply ℝ (fun _ : (tanhMLPSpec d w).ParameterIndex ↦ ℝ)
      ⟨k, Sum.inl (j, m)⟩).comp contDiff_fst).mul
      ((contDiff_apply ℝ (fun _ : Fin (mlpWidth d w k.castSucc) ↦ ℝ) m).comp ih)

/-- Joint `C^n` smoothness of the scalar MLP output `nnOutput` simultaneously in flattened network
parameters and Euclidean spatial coordinates. -/
theorem contDiff_nnOutput_uncurry {L : ℕ} (d : ℕ) (w : Fin L → ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n
      (fun p : ((tanhMLPSpec d w).ParameterIndex → ℝ) × EuclideanSpace ℝ (Fin d) ↦
        nnOutput d w ((tanhMLPSpec d w).parameterEquiv p.1) p.2) := by
  have heq :
      (fun p : ((tanhMLPSpec d w).ParameterIndex → ℝ) × EuclideanSpace ℝ (Fin d) ↦
        nnOutput d w ((tanhMLPSpec d w).parameterEquiv p.1) p.2) =
      (fun p ↦ nnHidden d w ((tanhMLPSpec d w).parameterEquiv p.1) p.2 (Fin.last (L + 1)) 0) := by
    funext p
    exact congrFun
      ((tanhMLPSpec d w).realize_def ((tanhMLPSpec d w).parameterEquiv p.1) p.2.ofLp) 0
  rw [heq]
  exact (contDiff_apply ℝ (fun _ : Fin (mlpWidth d w (Fin.last (L + 1))) ↦ ℝ) 0).comp
    (contDiff_nnHidden_uncurry d w (Fin.last (L + 1)))

/-- Spatial `C^n` smoothness (for any `n : WithTop ℕ∞`, including `C^∞`) of `nnOutput d w θ` for
any fixed parameter tuple `θ`. -/
theorem contDiff_nnOutput {L : ℕ} (d : ℕ) (w : Fin L → ℕ)
    (θ : (tanhMLPSpec d w).Parameters) {n : WithTop ℕ∞} :
    ContDiff ℝ n (nnOutput d w θ) := by
  let v : (tanhMLPSpec d w).ParameterIndex → ℝ := (tanhMLPSpec d w).parameterEquiv.symm θ
  have hθ : (tanhMLPSpec d w).parameterEquiv v = θ :=
    (tanhMLPSpec d w).parameterEquiv.apply_symm_apply θ
  have heq : nnOutput d w θ =
      (fun p : ((tanhMLPSpec d w).ParameterIndex → ℝ) × EuclideanSpace ℝ (Fin d) ↦
        nnOutput d w ((tanhMLPSpec d w).parameterEquiv p.1) p.2) ∘
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (v, x)) := by
    funext x
    simp [hθ]
  rw [heq]
  exact (contDiff_nnOutput_uncurry d w).comp (contDiff_const.prodMk contDiff_id)

/-- Network parameter tuple with all weight matrices zero, all hidden biases zero, and constant
output bias `c`. -/
def constNNParams {L : ℕ} (d : ℕ) (w : Fin L → ℕ) (c : ℝ) : (tanhMLPSpec d w).Parameters :=
  fun i ↦ (0, Fin.snoc (α := fun k : Fin (L + 1) ↦ Fin ((tanhMLPSpec d w).width k.succ) → ℝ)
    (fun _ ↦ 0) (fun _ ↦ c) i)

/-- Every weight matrix of `constNNParams d w c` is zero. -/
@[simp]
theorem constNNParams_fst {L : ℕ} (d : ℕ) (w : Fin L → ℕ) (c : ℝ) (i : Fin (L + 1)) :
    (constNNParams d w c i).1 = 0 := by
  rfl

/-- Every hidden-layer bias vector of `constNNParams d w c` is zero. -/
@[simp]
theorem constNNParams_snd_castSucc {L : ℕ} (d : ℕ) (w : Fin L → ℕ) (c : ℝ) (l : Fin L) :
    (constNNParams d w c l.castSucc).2 = 0 := by
  exact Fin.snoc_castSucc (α := fun k : Fin (L + 1) ↦ Fin ((tanhMLPSpec d w).width k.succ) → ℝ)
    (fun _ ↦ c) (fun _ ↦ 0) l

/-- The output-layer bias vector of `constNNParams d w c` is constantly `c`. -/
@[simp]
theorem constNNParams_snd_last {L : ℕ} (d : ℕ) (w : Fin L → ℕ) (c : ℝ) :
    (constNNParams d w c (Fin.last L)).2 = fun _ ↦ c := by
  exact Fin.snoc_last (α := fun k : Fin (L + 1) ↦ Fin ((tanhMLPSpec d w).width k.succ) → ℝ)
    (fun _ ↦ c) (fun _ ↦ 0)

/-- Evaluating `nnOutput` at `constNNParams d w c` produces the constant scalar `c` everywhere. -/
@[simp, grind =]
theorem nnOutput_constNNParams {L : ℕ} (d : ℕ) (w : Fin L → ℕ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    nnOutput d w (constNNParams d w c) x = c := by
  have h0 :
      (constNNParams d w c (Fin.last L)).1 *ᵥ
        nnHidden d w (constNNParams d w c) x (Fin.last L).castSucc = 0 := by
    rw [constNNParams_fst]
    exact zero_mulVec _
  rw [nnOutput_eq_affine_last, h0, Pi.zero_apply, zero_add, constNNParams_snd_last]

/-- Linear isometric equivalence identifying `ℝ` with `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def euclid1D : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun x := WithLp.toLp 2 (fun _ : Fin 1 ↦ x)
  invFun v := v 0
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp
  left_inv _ := rfl
  right_inv v := by
    ext i
    rw [Subsingleton.elim i 0]
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    exact Real.sqrt_sq (norm_nonneg x)

/-- Coordinate `0` of `euclid1D x` equals `x`. -/
@[simp, grind =]
theorem euclid1D_apply_zero (x : ℝ) : euclid1D x 0 = x := by
  rfl

/-- Inverse of `euclid1D` extracts coordinate `0`. -/
@[simp, grind =]
theorem euclid1D_symm_apply (v : EuclideanSpace ℝ (Fin 1)) : euclid1D.symm v = v 0 := by
  rfl

/-- One-dimensional unconstrained neural network output `u_θ(x)` for `x : ℝ`. -/
noncomputable def nnOutput1D {L : ℕ} (w : Fin L → ℕ)
    (θ : (tanhMLPSpec 1 w).Parameters) (x : ℝ) : ℝ :=
  nnOutput 1 w θ (euclid1D x)

/-- Definitional formula for `nnOutput1D`. -/
theorem nnOutput1D_def {L : ℕ} (w : Fin L → ℕ) (θ : (tanhMLPSpec 1 w).Parameters) (x : ℝ) :
    nnOutput1D w θ x = nnOutput 1 w θ (euclid1D x) := by
  rfl

/-- Smoothness (`C^n` for any `n : WithTop ℕ∞`, including `C^∞`) of `nnOutput1D w θ`. -/
theorem contDiff_nnOutput1D {L : ℕ} (w : Fin L → ℕ)
    (θ : (tanhMLPSpec 1 w).Parameters) {n : WithTop ℕ∞} :
    ContDiff ℝ n (nnOutput1D w θ) :=
  (contDiff_nnOutput 1 w θ).comp euclid1D.contDiff

/-- Evaluating `nnOutput1D` at `constNNParams 1 w c` yields the constant `c`. -/
@[simp, grind =]
theorem nnOutput1D_constNNParams {L : ℕ} (w : Fin L → ℕ) (c x : ℝ) :
    nnOutput1D w (constNNParams 1 w c) x = c := by
  rw [nnOutput1D_def, nnOutput_constNNParams]

end FeedForwardMLP

/-! ### 3. Hard Boundary Constraint and Positivity Preservation -/

section HardConstraint

/-- Predicate asserting that `η : E → ℝ` is an admissible boundary-vanishing positivity factor for
a domain `Ω`: `η` vanishes identically on `frontier Ω` and is strictly positive throughout `Ω`. -/
def IsBoundaryFactor {E : Type*} [TopologicalSpace E] (Ω : Set E) (η : E → ℝ) : Prop :=
  (∀ x ∈ frontier Ω, η x = 0) ∧ (∀ x ∈ Ω, 0 < η x)

/-- Definitional expansion of `IsBoundaryFactor`. -/
theorem isBoundaryFactor_def {E : Type*} [TopologicalSpace E] (Ω : Set E) (η : E → ℝ) :
    IsBoundaryFactor Ω η = ((∀ x ∈ frontier Ω, η x = 0) ∧ (∀ x ∈ Ω, 0 < η x)) := by
  rfl

/-- Equivalence characterization of `IsBoundaryFactor Ω η`. -/
@[simp, grind =]
theorem isBoundaryFactor_iff {E : Type*} [TopologicalSpace E] {Ω : Set E} {η : E → ℝ} :
    IsBoundaryFactor Ω η ↔ (∀ x ∈ frontier Ω, η x = 0) ∧ (∀ x ∈ Ω, 0 < η x) := by
  rfl

/-- General hard-constrained positivity-preserving representation `x ↦ η(x) Φ(u(x))`. -/
def constrainedRep {E : Type*} (η : E → ℝ) (Φ : ℝ → ℝ) (u : E → ℝ) (x : E) : ℝ :=
  η x * Φ (u x)

/-- Definitional formula for `constrainedRep`. -/
theorem constrainedRep_def {E : Type*} (η : E → ℝ) (Φ : ℝ → ℝ) (u : E → ℝ) :
    constrainedRep η Φ u = fun x ↦ η x * Φ (u x) := by
  rfl

/-- Pointwise evaluation of `constrainedRep η Φ u` at `x`. -/
@[simp, grind =]
theorem constrainedRep_apply {E : Type*} (η : E → ℝ) (Φ : ℝ → ℝ) (u : E → ℝ) (x : E) :
    constrainedRep η Φ u x = η x * Φ (u x) := by
  rfl

/-- Any `constrainedRep η Φ u` vanishes identically on `frontier Ω` whenever `IsBoundaryFactor Ω η`
holds. -/
theorem constrainedRep_eq_zero_of_mem_frontier {E : Type*} [TopologicalSpace E]
    {Ω : Set E} {η : E → ℝ} (hη : IsBoundaryFactor Ω η) (Φ : ℝ → ℝ) (u : E → ℝ)
    {x : E} (hx : x ∈ frontier Ω) :
    constrainedRep η Φ u x = 0 := by
  rw [constrainedRep_apply, hη.1 x hx, zero_mul]

/-- Any `constrainedRep η Φ u` is strictly positive throughout `Ω` whenever `IsBoundaryFactor Ω η`
holds and `Φ` is strictly positive on `ℝ`. -/
theorem constrainedRep_pos_of_mem {E : Type*} [TopologicalSpace E]
    {Ω : Set E} {η : E → ℝ} (hη : IsBoundaryFactor Ω η) {Φ : ℝ → ℝ}
    (hΦ : ∀ z, 0 < Φ z) (u : E → ℝ) {x : E} (hx : x ∈ Ω) :
    0 < constrainedRep η Φ u x := by
  rw [constrainedRep_apply]
  exact mul_pos (hη.2 x hx) (hΦ (u x))

/-- Hard-constrained Softplus neural network approximation
`û(x; θ) = η(x) * softplus(nnOutput d w θ x)`. -/
noncomputable def hardConstrainedNN {L d : ℕ} (η : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : Fin L → ℕ) (θ : (tanhMLPSpec d w).Parameters) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  constrainedRep η Real.softplus (nnOutput d w θ) x

/-- Definitional formula for `hardConstrainedNN` in terms of `constrainedRep`. -/
theorem hardConstrainedNN_def {L d : ℕ} (η : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : Fin L → ℕ) (θ : (tanhMLPSpec d w).Parameters) :
    hardConstrainedNN η w θ = constrainedRep η Real.softplus (nnOutput d w θ) := by
  rfl

/-- Pointwise evaluation `hardConstrainedNN η w θ x = η x * softplus (nnOutput d w θ x)`. -/
@[simp, grind =]
theorem hardConstrainedNN_apply {L d : ℕ} (η : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : Fin L → ℕ) (θ : (tanhMLPSpec d w).Parameters) (x : EuclideanSpace ℝ (Fin d)) :
    hardConstrainedNN η w θ x = η x * Real.softplus (nnOutput d w θ x) := by
  rfl

/-- Exact homogeneous Dirichlet boundary satisfaction: `hardConstrainedNN η w θ x = 0` for every
`x ∈ frontier Ω` and every parameter tuple `θ`. -/
theorem hardConstrainedNN_eq_zero_of_mem_frontier {L d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hη : IsBoundaryFactor Ω η) (w : Fin L → ℕ) (θ : (tanhMLPSpec d w).Parameters)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ frontier Ω) :
    hardConstrainedNN η w θ x = 0 :=
  constrainedRep_eq_zero_of_mem_frontier hη Real.softplus (nnOutput d w θ) hx

/-- Strict interior positivity: `0 < hardConstrainedNN η w θ x` for every `x ∈ Ω` and every
parameter tuple `θ`, ensuring `û(x; θ)^{-α}` is well-defined at every interior point. -/
theorem hardConstrainedNN_pos_of_mem {L d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hη : IsBoundaryFactor Ω η) (w : Fin L → ℕ) (θ : (tanhMLPSpec d w).Parameters)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    0 < hardConstrainedNN η w θ x :=
  constrainedRep_pos_of_mem hη Real.softplus_pos (nnOutput d w θ) hx

/-- Spatial `C^n` smoothness of `hardConstrainedNN η w θ` whenever the boundary factor `η` is
`C^n` smooth. -/
theorem contDiff_hardConstrainedNN {L d : ℕ} {η : EuclideanSpace ℝ (Fin d) → ℝ}
    {n : WithTop ℕ∞} (hη : ContDiff ℝ n η) (w : Fin L → ℕ)
    (θ : (tanhMLPSpec d w).Parameters) :
    ContDiff ℝ n (hardConstrainedNN η w θ) :=
  hη.mul (contDiff_softplus.comp (contDiff_nnOutput d w θ))

/-- Pointwise `C^n` smoothness of `hardConstrainedNN η w θ` at `x` whenever `η` is `C^n` at `x`. -/
theorem contDiffAt_hardConstrainedNN {L d : ℕ} {η : EuclideanSpace ℝ (Fin d) → ℝ}
    {n : WithTop ℕ∞} {x : EuclideanSpace ℝ (Fin d)} (hη : ContDiffAt ℝ n η x)
    (w : Fin L → ℕ) (θ : (tanhMLPSpec d w).Parameters) :
    ContDiffAt ℝ n (hardConstrainedNN η w θ) x :=
  hη.mul (contDiff_softplus.contDiffAt.comp x (contDiff_nnOutput d w θ).contDiffAt)

/-- Joint `C^n` smoothness of `hardConstrainedNN` simultaneously in flattened network parameters
and spatial coordinates whenever `η` is `C^n`. -/
theorem contDiff_hardConstrainedNN_uncurry {L d : ℕ} {η : EuclideanSpace ℝ (Fin d) → ℝ}
    {n : WithTop ℕ∞} (hη : ContDiff ℝ n η) (w : Fin L → ℕ) :
    ContDiff ℝ n
      (fun p : ((tanhMLPSpec d w).ParameterIndex → ℝ) × EuclideanSpace ℝ (Fin d) ↦
        hardConstrainedNN η w ((tanhMLPSpec d w).parameterEquiv p.1) p.2) :=
  (hη.comp contDiff_snd).mul (contDiff_softplus.comp (contDiff_nnOutput_uncurry d w))

/-- Choosing constant-output network parameters `constNNParams d w (softplusInv c)` with `0 < c`
realizes the exact positive multiple `c • η` via `hardConstrainedNN`. -/
@[simp]
theorem hardConstrainedNN_constNNParams_softplusInv {L d : ℕ}
    (η : EuclideanSpace ℝ (Fin d) → ℝ) (w : Fin L → ℕ) {c : ℝ} (hc : 0 < c) :
    hardConstrainedNN η w (constNNParams d w (softplusInv c)) = c • η := by
  ext x
  rw [hardConstrainedNN_apply, nnOutput_constNNParams, softplus_softplusInv hc, Pi.smul_apply,
    smul_eq_mul, mul_comm]

/-- Pointwise evaluation of `hardConstrainedNN` at `constNNParams d w (softplusInv c)` for
`0 < c`. -/
theorem hardConstrainedNN_constNNParams_softplusInv_apply {L d : ℕ}
    (η : EuclideanSpace ℝ (Fin d) → ℝ) (w : Fin L → ℕ) {c : ℝ} (hc : 0 < c)
    (x : EuclideanSpace ℝ (Fin d)) :
    hardConstrainedNN η w (constNNParams d w (softplusInv c)) x = c * η x := by
  rw [hardConstrainedNN_constNNParams_softplusInv η w hc, Pi.smul_apply, smul_eq_mul]

end HardConstraint

/-! ### 4. One-Dimensional and Multidimensional Boundary Factors -/

section BoundaryFactors

/-- Canonical one-dimensional boundary-vanishing factor `η(x) = x(1 - x)` on `Ω = (0, 1)`. -/
def boundaryFactor1D (x : ℝ) : ℝ :=
  x * (1 - x)

/-- Definitional formula for `boundaryFactor1D`. -/
theorem boundaryFactor1D_def (x : ℝ) : boundaryFactor1D x = x * (1 - x) := by
  rfl

/-- Left-endpoint vanishing `boundaryFactor1D 0 = 0`. -/
@[simp, grind =]
theorem boundaryFactor1D_zero : boundaryFactor1D 0 = 0 := by
  rw [boundaryFactor1D_def, zero_mul]

/-- Right-endpoint vanishing `boundaryFactor1D 1 = 0`. -/
@[simp, grind =]
theorem boundaryFactor1D_one : boundaryFactor1D 1 = 0 := by
  rw [boundaryFactor1D_def, sub_self, mul_zero]

/-- Reflection symmetry `η(1 - x) = η(x)` of `boundaryFactor1D` across `x = 1 / 2`. -/
theorem boundaryFactor1D_symm (x : ℝ) : boundaryFactor1D (1 - x) = boundaryFactor1D x := by
  rw [boundaryFactor1D_def, boundaryFactor1D_def]
  ring

/-- `boundaryFactor1D x` is strictly positive if and only if `x ∈ (0, 1)`. -/
theorem boundaryFactor1D_pos_iff {x : ℝ} : 0 < boundaryFactor1D x ↔ x ∈ Ioo 0 1 := by
  rw [boundaryFactor1D_def, mul_pos_iff, mem_Ioo]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
  · rintro ⟨h1, h2⟩
    exact Or.inl ⟨h1, by linarith⟩

/-- `boundaryFactor1D x` is nonnegative if and only if `x ∈ [0, 1]`. -/
theorem boundaryFactor1D_nonneg_iff {x : ℝ} : 0 ≤ boundaryFactor1D x ↔ x ∈ Icc 0 1 := by
  rw [boundaryFactor1D_def, mul_nonneg_iff, mem_Icc]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
  · rintro ⟨h1, h2⟩
    exact Or.inl ⟨h1, by linarith⟩

/-- `boundaryFactor1D x` vanishes if and only if `x = 0` or `x = 1`. -/
theorem boundaryFactor1D_eq_zero_iff {x : ℝ} : boundaryFactor1D x = 0 ↔ x = 0 ∨ x = 1 := by
  rw [boundaryFactor1D_def, mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ))]

/-- Sharp upper bound `boundaryFactor1D x ≤ 1 / 4` attained at `x = 1 / 2`. -/
theorem boundaryFactor1D_le_quarter (x : ℝ) : boundaryFactor1D x ≤ 1 / 4 := by
  rw [boundaryFactor1D_def]
  nlinarith [sq_nonneg (x - 1 / 2)]

/-- The topological frontier of `(0, 1)` in `ℝ` is `{0, 1}`. -/
theorem frontier_Ioo_zero_one : frontier (Ioo (0 : ℝ) 1) = {0, 1} :=
  frontier_Ioo zero_lt_one

/-- `boundaryFactor1D` satisfies `IsBoundaryFactor` on the unit interval `(0, 1)`. -/
theorem isBoundaryFactor_boundaryFactor1D : IsBoundaryFactor (Ioo (0 : ℝ) 1) boundaryFactor1D := by
  rw [isBoundaryFactor_iff, frontier_Ioo_zero_one]
  refine ⟨?_, fun _ hx ↦ boundaryFactor1D_pos_iff.mpr hx⟩
  rintro x (rfl | rfl)
  · exact boundaryFactor1D_zero
  · exact boundaryFactor1D_one

/-- Smoothness (`C^n` for any `n : WithTop ℕ∞`, including `C^∞`) of `boundaryFactor1D`. -/
theorem contDiff_boundaryFactor1D {n : WithTop ℕ∞} : ContDiff ℝ n boundaryFactor1D :=
  contDiff_id.mul (contDiff_const.sub contDiff_id)

/-- First derivative of `boundaryFactor1D`: `η'(x) = 1 - 2x`. -/
theorem hasDerivAt_boundaryFactor1D (x : ℝ) : HasDerivAt boundaryFactor1D (1 - 2 * x) x := by
  have hfun : boundaryFactor1D = fun y ↦ y * (1 - y) := funext boundaryFactor1D_def
  rw [hfun]
  exact ((hasDerivAt_id' x).mul ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x))).congr_deriv
    (by simp; ring)

/-- Closed form `deriv boundaryFactor1D x = 1 - 2 * x`. -/
@[simp]
theorem deriv_boundaryFactor1D (x : ℝ) : deriv boundaryFactor1D x = 1 - 2 * x :=
  (hasDerivAt_boundaryFactor1D x).deriv

/-- Second derivative of `boundaryFactor1D`: `η''(x) = -2`. -/
theorem hasDerivAt_deriv_boundaryFactor1D (x : ℝ) :
    HasDerivAt (deriv boundaryFactor1D) (-2) x := by
  have hfun : deriv boundaryFactor1D = fun y ↦ 1 - 2 * y := funext deriv_boundaryFactor1D
  rw [hfun]
  exact ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id' x).const_mul 2)).congr_deriv (by ring)

/-- Closed form `deriv (deriv boundaryFactor1D) x = -2`. -/
@[simp]
theorem deriv_deriv_boundaryFactor1D (x : ℝ) : deriv (deriv boundaryFactor1D) x = -2 :=
  (hasDerivAt_deriv_boundaryFactor1D x).deriv

/-- One-dimensional boundary factor lifted to `EuclideanSpace ℝ (Fin 1)` via coordinate `0`. -/
noncomputable def boundaryFactorEuclid1D (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  boundaryFactor1D (x 0)

/-- Definitional formula for `boundaryFactorEuclid1D`. -/
theorem boundaryFactorEuclid1D_def (x : EuclideanSpace ℝ (Fin 1)) :
    boundaryFactorEuclid1D x = boundaryFactor1D (x 0) := by
  rfl

/-- Compatibility of `boundaryFactorEuclid1D` with `euclid1D`. -/
@[simp, grind =]
theorem boundaryFactorEuclid1D_euclid1D (x : ℝ) :
    boundaryFactorEuclid1D (euclid1D x) = boundaryFactor1D x := by
  rfl

/-- `boundaryFactorEuclid1D` satisfies `IsBoundaryFactor` on `euclid1D '' Ioo 0 1`. -/
theorem isBoundaryFactor_boundaryFactorEuclid1D :
    IsBoundaryFactor (euclid1D '' Ioo (0 : ℝ) 1) boundaryFactorEuclid1D := by
  rw [isBoundaryFactor_iff]
  have hfront :
      frontier (euclid1D '' Ioo (0 : ℝ) 1) = euclid1D '' frontier (Ioo (0 : ℝ) 1) :=
    (euclid1D.toHomeomorph.image_frontier (Ioo (0 : ℝ) 1)).symm
  rw [hfront]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [boundaryFactorEuclid1D_euclid1D]
    exact isBoundaryFactor_boundaryFactor1D.1 x hx
  · rintro _ ⟨x, hx, rfl⟩
    rw [boundaryFactorEuclid1D_euclid1D]
    exact isBoundaryFactor_boundaryFactor1D.2 x hx

/-- Smoothness (`C^n` for any `n : WithTop ℕ∞`, including `C^∞`) of `boundaryFactorEuclid1D`. -/
theorem contDiff_boundaryFactorEuclid1D {n : WithTop ℕ∞} : ContDiff ℝ n boundaryFactorEuclid1D :=
  contDiff_boundaryFactor1D.comp euclid1D.symm.contDiff

/-- Explicit one-dimensional hard-constrained neural approximation
`û(x; θ) = x(1 - x) * softplus(nnOutput1D w θ x)`. -/
noncomputable def hardConstrainedNN1D {L : ℕ} (w : Fin L → ℕ)
    (θ : (tanhMLPSpec 1 w).Parameters) (x : ℝ) : ℝ :=
  boundaryFactor1D x * Real.softplus (nnOutput1D w θ x)

/-- Definitional formula for `hardConstrainedNN1D`. -/
theorem hardConstrainedNN1D_def {L : ℕ} (w : Fin L → ℕ)
    (θ : (tanhMLPSpec 1 w).Parameters) (x : ℝ) :
    hardConstrainedNN1D w θ x = boundaryFactor1D x * Real.softplus (nnOutput1D w θ x) := by
  rfl

/-- Bridge identifying `hardConstrainedNN1D` with `hardConstrainedNN boundaryFactorEuclid1D` along
`euclid1D`. -/
theorem hardConstrainedNN1D_eq_hardConstrainedNN {L : ℕ} (w : Fin L → ℕ)
    (θ : (tanhMLPSpec 1 w).Parameters) (x : ℝ) :
    hardConstrainedNN1D w θ x = hardConstrainedNN boundaryFactorEuclid1D w θ (euclid1D x) := by
  rw [hardConstrainedNN1D_def, hardConstrainedNN_apply, boundaryFactorEuclid1D_euclid1D,
    nnOutput1D_def]

/-- Left-endpoint Dirichlet vanishing `hardConstrainedNN1D w θ 0 = 0` for all parameters `θ`. -/
@[simp, grind =]
theorem hardConstrainedNN1D_zero {L : ℕ} (w : Fin L → ℕ) (θ : (tanhMLPSpec 1 w).Parameters) :
    hardConstrainedNN1D w θ 0 = 0 := by
  rw [hardConstrainedNN1D_def, boundaryFactor1D_zero, zero_mul]

/-- Right-endpoint Dirichlet vanishing `hardConstrainedNN1D w θ 1 = 0` for all parameters `θ`. -/
@[simp, grind =]
theorem hardConstrainedNN1D_one {L : ℕ} (w : Fin L → ℕ) (θ : (tanhMLPSpec 1 w).Parameters) :
    hardConstrainedNN1D w θ 1 = 0 := by
  rw [hardConstrainedNN1D_def, boundaryFactor1D_one, zero_mul]

/-- Strict interior positivity `0 < hardConstrainedNN1D w θ x` on `(0, 1)` for all parameters
`θ`. -/
theorem hardConstrainedNN1D_pos {L : ℕ} (w : Fin L → ℕ) (θ : (tanhMLPSpec 1 w).Parameters)
    {x : ℝ} (hx : x ∈ Ioo 0 1) :
    0 < hardConstrainedNN1D w θ x := by
  rw [hardConstrainedNN1D_def]
  exact mul_pos (boundaryFactor1D_pos_iff.mpr hx) (Real.softplus_pos _)

/-- Smoothness (`C^n` for any `n : WithTop ℕ∞`, including `C^∞`) of `hardConstrainedNN1D w θ`. -/
theorem contDiff_hardConstrainedNN1D {L : ℕ} (w : Fin L → ℕ)
    (θ : (tanhMLPSpec 1 w).Parameters) {n : WithTop ℕ∞} :
    ContDiff ℝ n (hardConstrainedNN1D w θ) :=
  contDiff_boundaryFactor1D.mul (contDiff_softplus.comp (contDiff_nnOutput1D w θ))

/-- Multidimensional quadratic boundary factor `η(x) = R^2 - ‖x‖^2` for the Euclidean ball
`Metric.ball 0 R` in `ℝ^d`. -/
def ballBoundaryFactor {d : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  R ^ 2 - ‖x‖ ^ 2

/-- Definitional formula for `ballBoundaryFactor`. -/
theorem ballBoundaryFactor_def {d : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ballBoundaryFactor R x = R ^ 2 - ‖x‖ ^ 2 := by
  rfl

/-- In positive dimension `d` (`[NeZero d]`) and for radius `0 < R`, `ballBoundaryFactor R`
satisfies `IsBoundaryFactor` on the open Euclidean ball `Metric.ball 0 R`. -/
theorem isBoundaryFactor_ballBoundaryFactor {d : ℕ} [NeZero d] {R : ℝ} (hR : 0 < R) :
    IsBoundaryFactor (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) (ballBoundaryFactor R) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (NeZero.pos d)
  rw [isBoundaryFactor_iff, frontier_ball (0 : EuclideanSpace ℝ (Fin d)) hR.ne']
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [ballBoundaryFactor_def, mem_sphere_zero_iff_norm.mp hx, sub_self]
  · rw [ballBoundaryFactor_def, sub_pos]
    exact sq_lt_sq.mpr (by rw [abs_norm, abs_of_pos hR]; exact mem_ball_zero_iff.mp hx)

/-- Smoothness (`C^n` for any `n : WithTop ℕ∞`) of `ballBoundaryFactor R` on `ℝ^d`. -/
theorem contDiff_ballBoundaryFactor {d : ℕ} (R : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (ballBoundaryFactor (d := d) R) := by
  have heq : ballBoundaryFactor (d := d) R =
      fun x : EuclideanSpace ℝ (Fin d) ↦ R ^ 2 - ∑ i : Fin d, (x.ofLp i) ^ 2 := by
    funext x
    rw [ballBoundaryFactor_def, EuclideanSpace.real_norm_sq_eq]
  rw [heq]
  refine contDiff_const.sub (ContDiff.sum fun i _ ↦ ?_)
  exact (((contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i).comp (PiLp.contDiff_ofLp (p := 2)))).pow 2

/-- `C^∞` smoothness (`ContDiff ℝ (⊤ : ℕ∞)`) of `ballBoundaryFactor R` on `ℝ^d`. -/
theorem contDiff_top_ballBoundaryFactor {d : ℕ} (R : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (ballBoundaryFactor (d := d) R) :=
  contDiff_ballBoundaryFactor R

/-- On the boundary sphere `Metric.sphere 0 R` in positive dimension `d` with `0 < R`,
`hardConstrainedNN (ballBoundaryFactor R) w θ` vanishes identically. -/
theorem hardConstrainedNN_ballBoundaryFactor_eq_zero_of_mem_sphere {L d : ℕ} [NeZero d]
    {R : ℝ} (hR : 0 < R) (w : Fin L → ℕ) (θ : (tanhMLPSpec d w).Parameters)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) R) :
    hardConstrainedNN (ballBoundaryFactor R) w θ x = 0 := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (NeZero.pos d)
  apply hardConstrainedNN_eq_zero_of_mem_frontier (isBoundaryFactor_ballBoundaryFactor hR) w θ
  rwa [frontier_ball (0 : EuclideanSpace ℝ (Fin d)) hR.ne']

/-- On the open Euclidean ball `Metric.ball 0 R` in positive dimension `d` with `0 < R`,
`hardConstrainedNN (ballBoundaryFactor R) w θ` is strictly positive everywhere. -/
theorem hardConstrainedNN_ballBoundaryFactor_pos_of_mem_ball {L d : ℕ} [NeZero d]
    {R : ℝ} (hR : 0 < R) (w : Fin L → ℕ) (θ : (tanhMLPSpec d w).Parameters)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :
    0 < hardConstrainedNN (ballBoundaryFactor R) w θ x :=
  hardConstrainedNN_pos_of_mem (isBoundaryFactor_ballBoundaryFactor hR) w θ hx

end BoundaryFactors

end Papers.arxiv_2609_19335
