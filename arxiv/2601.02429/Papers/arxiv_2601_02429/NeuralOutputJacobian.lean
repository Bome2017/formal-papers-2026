module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parham Oveissi, Gohar T. Khokhar, Kyle
   Hanquist, Ankit Goel, "Thrust Regulation in a Solid Fuel Ramjet using Dynamic Mode Adaptive
   Control", arXiv:2601.02429, https://arxiv.org/abs/2601.02429. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.CenteredExpansion.Taylor
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Feedforward Neural Network Output Map and Central-Difference Jacobian

This module formalizes Section 3.2 of Oveissi, Khokhar, Hanquist, and Goel (`arXiv:2601.02429v1`),
modeling the solid-fuel ramjet (SFRJ) thrust output map $y = NN(\xi)$ via a two-hidden-layer
feedforward neural network and analyzing its central-difference Jacobian linearization:

1. **Hyperbolic tangent sigmoid activation (`tansig`)**: defines
   $\mathrm{tansig}(x) = \frac{2}{1 + e^{-2x}} - 1$, establishes its identity with `Real.tanh`,
   odd symmetry, strict range bound $|\mathrm{tansig}(x)| < 1$, $C^\infty$ smoothness, and the
   derivative identity $\mathrm{tansig}'(x) = 1 - \mathrm{tansig}(x)^2$.
2. **`2-10-10-1` feedforward network architecture**: constructs `mkTwoHiddenLayerANN` with two
   inputs $(V_{\mathrm{a}}, P_{\mathrm{a}})$, two hidden layers of $10$ neurons each, and a scalar
   linear output layer ($151$ total parameters), proving its architectural invariants, explicit
   layer-by-layer realization formula, and $C^\infty$ regularity under `tansig`.
3. **Exact and central-difference output Jacobians**: defines the $1 \times n$ output Jacobian
   $C(\xi) = \partial f(\xi) / \partial \xi$ (`exactOutputJacobian`) and its central-difference
   approximation (`centralDiffJacobian`), connects each entry to `NumericalAnalysis.oddAvgDiff`,
   proves the matrix-vector action identity with `fderiv ℝ f ξ`, exactness on affine maps,
   consistency as $\varepsilon \to 0$ for Fréchet-differentiable maps, $\mathcal{O}(\varepsilon^2)$
   convergence for $C^3$ maps, $\mathcal{O}(\varepsilon^2)$ convergence for the `2-10-10-1`
   `tansig` neural network, and constructs a concrete `2-10-10-1` `tansig` network witness whose
   output Jacobian at $\xi = 0$ equals $\begin{bmatrix} 0 & 1 \end{bmatrix}$.

## Main declarations

* `Papers.arxiv_2601_02429.tansig`, `Papers.arxiv_2601_02429.tansig_def`,
  `Papers.arxiv_2601_02429.tansig_apply`, `Papers.arxiv_2601_02429.tansig_zero`,
  `Papers.arxiv_2601_02429.tansig_neg`, `Papers.arxiv_2601_02429.abs_tansig_lt_one`,
  `Papers.arxiv_2601_02429.tansig_eq_tanh`, `Papers.arxiv_2601_02429.contDiff_tansig`,
  `Papers.arxiv_2601_02429.hasDerivAt_tansig`.
* `Papers.arxiv_2601_02429.mkTwoHiddenLayerANN`,
  `Papers.arxiv_2601_02429.mkTwoHiddenLayerANN_def`,
  `Papers.arxiv_2601_02429.inDim_mkTwoHiddenLayerANN`,
  `Papers.arxiv_2601_02429.outDim_mkTwoHiddenLayerANN`,
  `Papers.arxiv_2601_02429.length_mkTwoHiddenLayerANN`,
  `Papers.arxiv_2601_02429.hiddenLength_mkTwoHiddenLayerANN`,
  `Papers.arxiv_2601_02429.hiddenDim_mkTwoHiddenLayerANN`,
  `Papers.arxiv_2601_02429.dims_mkTwoHiddenLayerANN`,
  `Papers.arxiv_2601_02429.paramCount_mkTwoHiddenLayerANN`,
  `Papers.arxiv_2601_02429.hasPosDims_mkTwoHiddenLayerANN`,
  `Papers.arxiv_2601_02429.realize_mkTwoHiddenLayerANN`,
  `Papers.arxiv_2601_02429.contDiff_realize_mkTwoHiddenLayerANN_tansig`.
* `Papers.arxiv_2601_02429.exactOutputJacobian`,
  `Papers.arxiv_2601_02429.exactOutputJacobian_def`,
  `Papers.arxiv_2601_02429.exactOutputJacobian_apply`,
  `Papers.arxiv_2601_02429.exactOutputJacobian_mulVec_eq_fderiv`,
  `Papers.arxiv_2601_02429.centralDiffJacobian`,
  `Papers.arxiv_2601_02429.centralDiffJacobian_def`,
  `Papers.arxiv_2601_02429.centralDiffJacobian_apply`,
  `Papers.arxiv_2601_02429.sfrjJacobianStep`,
  `Papers.arxiv_2601_02429.sfrjCentralDiffJacobian`,
  `Papers.arxiv_2601_02429.centralDiffJacobian_eq_oddAvgDiff`,
  `Papers.arxiv_2601_02429.centralDiffJacobian_affine_eq`,
  `Papers.arxiv_2601_02429.tendsto_centralDiffJacobian`,
  `Papers.arxiv_2601_02429.centralDiffJacobian_sub_exact_isBigO`,
  `Papers.arxiv_2601_02429.sfrjNN_centralDiffJacobian_isBigO`,
  `Papers.arxiv_2601_02429.sfrjConcreteLayer1`,
  `Papers.arxiv_2601_02429.sfrjConcreteLayer2`,
  `Papers.arxiv_2601_02429.sfrjConcreteLayer3`,
  `Papers.arxiv_2601_02429.sfrjConcreteNN_realize_apply`,
  `Papers.arxiv_2601_02429.sfrjConcreteNN_exactOutputJacobian_zero`.

## Source correspondence

From `2025_10_28_final_submission.tex`, Section 3.2:

* Equation `(12)`, Figure `\ref{NN_diagram}`, and `tansig` architecture
  description: `tansig`, `mkTwoHiddenLayerANN`, architectural dimension/parameter invariants,
  `realize_mkTwoHiddenLayerANN`, and `contDiff_realize_mkTwoHiddenLayerANN_tansig`.
* Equation `(13)` ($C_k = \partial NN(\xi) / \partial \xi |_{\xi = \xi_k}$) and central-difference
  scheme with $\varepsilon = 10^{-7}$ (written in the source in $2 \times 1$ column layout
  corresponding to the transpose of the $1 \times 2$ row output matrix $C_k$):
  `exactOutputJacobian`, `exactOutputJacobian_mulVec_eq_fderiv`, `centralDiffJacobian`,
  `sfrjJacobianStep`, `sfrjCentralDiffJacobian`, `centralDiffJacobian_eq_oddAvgDiff`,
  `centralDiffJacobian_affine_eq`, `tendsto_centralDiffJacobian`,
  `centralDiffJacobian_sub_exact_isBigO`, `sfrjNN_centralDiffJacobian_isBigO`, and the concrete
  network witness `sfrjConcreteLayer1`–`sfrjConcreteLayer3`, `sfrjConcreteNN_realize_apply`, and
  `sfrjConcreteNN_exactOutputJacobian_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_02429

open Filter Set
open scoped Asymptotics Matrix Topology

/-! ### 1. Hyperbolic Tangent Sigmoid Activation (`tansig`) -/

section Tansig

/-- Hyperbolic tangent sigmoid activation `tansig(x) = 2 / (1 + exp(-2 x)) - 1`
used in the hidden layers of the neural network thrust output map. -/
noncomputable def tansig (x : ℝ) : ℝ :=
  2 / (1 + Real.exp (-2 * x)) - 1

/-- Definitional expansion of `tansig`. -/
lemma tansig_def (x : ℝ) : tansig x = 2 / (1 + Real.exp (-2 * x)) - 1 := rfl

/-- Pointwise evaluation formula for `tansig`. -/
@[grind =]
lemma tansig_apply (x : ℝ) : tansig x = 2 / (1 + Real.exp (-2 * x)) - 1 := rfl

/-- Exact equivalence between `tansig` and Mathlib's hyperbolic tangent `Real.tanh`. -/
theorem tansig_eq_tanh (x : ℝ) : tansig x = Real.tanh x := by
  have hexp_prod : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hexp_neg2 : Real.exp (-2 * x) = Real.exp (-x) * Real.exp (-x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hden1 : 1 + Real.exp (-2 * x) ≠ 0 := by positivity
  have hden2 : Real.exp x + Real.exp (-x) ≠ 0 := by positivity
  rw [tansig_def, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, hexp_neg2]
  field_simp [hden1, hden2]
  linear_combination (-2 * Real.exp (-x)) * hexp_prod

/-- Vanishing of `tansig` at the origin. -/
@[simp, grind =]
theorem tansig_zero : tansig 0 = 0 := by
  rw [tansig_eq_tanh, Real.tanh_zero]

/-- Odd symmetry of `tansig`. -/
theorem tansig_neg (x : ℝ) : tansig (-x) = -tansig x := by
  rw [tansig_eq_tanh, tansig_eq_tanh, Real.tanh_neg]

/-- Strict range bound `|tansig x| < 1` for every real input `x`. -/
theorem abs_tansig_lt_one (x : ℝ) : |tansig x| < 1 := by
  have hexp : 0 < Real.exp (-2 * x) := Real.exp_pos (-2 * x)
  have hpos : 0 < 2 / (1 + Real.exp (-2 * x)) := by positivity
  have hlt2 : 2 / (1 + Real.exp (-2 * x)) < 2 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  rw [tansig_def, abs_lt]
  constructor <;> linarith

/-- Infinite differentiability (`ContDiff ℝ k`) of `tansig` for every smoothness order `k`. -/
theorem contDiff_tansig {k : WithTop ℕ∞} : ContDiff ℝ k tansig := by
  rw [show tansig = Real.tanh from funext tansig_eq_tanh]
  exact NeuralNetwork.contDiff_tanh

/-- Classical derivative identity `d/dx tansig(x) = 1 - tansig(x)^2`. -/
theorem hasDerivAt_tansig (x : ℝ) : HasDerivAt tansig (1 - tansig x ^ 2) x := by
  have hcosh_ne : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hquot :
      HasDerivAt (fun y : ℝ ↦ Real.sinh y / Real.cosh y)
        ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2) x :=
    (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hcosh_ne
  have hfun : (fun y : ℝ ↦ Real.sinh y / Real.cosh y) = tansig :=
    funext fun y ↦ (Real.tanh_eq_sinh_div_cosh y).symm.trans (tansig_eq_tanh y).symm
  rw [hfun] at hquot
  refine hquot.congr_deriv ?_
  rw [tansig_eq_tanh, Real.tanh_eq_sinh_div_cosh]
  have hid : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
  field_simp [hcosh_ne]

end Tansig

/-! ### 2. `2-10-10-1` Feedforward Neural Network Architecture -/

section Architecture

/-- Two-hidden-layer `2-10-10-1` feedforward neural network architecture
representing the thrust output map `NN : ℝ^2 → ℝ`. -/
def mkTwoHiddenLayerANN
    (L₁ : NeuralNetwork.AffineLayer 2 10)
    (L₂ : NeuralNetwork.AffineLayer 10 10)
    (L₃ : NeuralNetwork.AffineLayer 10 1) : NeuralNetwork.ANN :=
  ⟨2, 1, .cons L₁ (.cons L₂ (.single L₃))⟩

/-- Definitional expansion of `mkTwoHiddenLayerANN`. -/
lemma mkTwoHiddenLayerANN_def
    (L₁ : NeuralNetwork.AffineLayer 2 10)
    (L₂ : NeuralNetwork.AffineLayer 10 10)
    (L₃ : NeuralNetwork.AffineLayer 10 1) :
    mkTwoHiddenLayerANN L₁ L₂ L₃ = ⟨2, 1, .cons L₁ (.cons L₂ (.single L₃))⟩ := rfl

/-- Input dimension of `mkTwoHiddenLayerANN` is `2`. -/
@[simp, grind =]
theorem inDim_mkTwoHiddenLayerANN
    (L₁ : NeuralNetwork.AffineLayer 2 10)
    (L₂ : NeuralNetwork.AffineLayer 10 10)
    (L₃ : NeuralNetwork.AffineLayer 10 1) :
    (mkTwoHiddenLayerANN L₁ L₂ L₃).inDim = 2 := rfl

/-- Output dimension of `mkTwoHiddenLayerANN` is `1`. -/
@[simp, grind =]
theorem outDim_mkTwoHiddenLayerANN
    (L₁ : NeuralNetwork.AffineLayer 2 10)
    (L₂ : NeuralNetwork.AffineLayer 10 10)
    (L₃ : NeuralNetwork.AffineLayer 10 1) :
    (mkTwoHiddenLayerANN L₁ L₂ L₃).outDim = 1 := rfl

/-- Total affine-layer depth of `mkTwoHiddenLayerANN` is `3`. -/
@[simp, grind =]
theorem length_mkTwoHiddenLayerANN
    (L₁ : NeuralNetwork.AffineLayer 2 10)
    (L₂ : NeuralNetwork.AffineLayer 10 10)
    (L₃ : NeuralNetwork.AffineLayer 10 1) :
    (mkTwoHiddenLayerANN L₁ L₂ L₃).length = 3 := rfl

/-- Hidden-layer count of `mkTwoHiddenLayerANN` is `2`. -/
@[simp, grind =]
theorem hiddenLength_mkTwoHiddenLayerANN
    (L₁ : NeuralNetwork.AffineLayer 2 10)
    (L₂ : NeuralNetwork.AffineLayer 10 10)
    (L₃ : NeuralNetwork.AffineLayer 10 1) :
    (mkTwoHiddenLayerANN L₁ L₂ L₃).hiddenLength = 2 := rfl

/-- Hidden-layer width list of `mkTwoHiddenLayerANN` is `[10, 10]`. -/
@[simp, grind =]
theorem hiddenDim_mkTwoHiddenLayerANN
    (L₁ : NeuralNetwork.AffineLayer 2 10)
    (L₂ : NeuralNetwork.AffineLayer 10 10)
    (L₃ : NeuralNetwork.AffineLayer 10 1) :
    (mkTwoHiddenLayerANN L₁ L₂ L₃).hiddenDim = [10, 10] := rfl

/-- Full layer-dimension tuple of `mkTwoHiddenLayerANN` is `[2, 10, 10, 1]`. -/
@[simp, grind =]
theorem dims_mkTwoHiddenLayerANN
    (L₁ : NeuralNetwork.AffineLayer 2 10)
    (L₂ : NeuralNetwork.AffineLayer 10 10)
    (L₃ : NeuralNetwork.AffineLayer 10 1) :
    (mkTwoHiddenLayerANN L₁ L₂ L₃).dims = [2, 10, 10, 1] := rfl

/-- Total scalar parameter count of `mkTwoHiddenLayerANN` is
`10 * (2 + 1) + 10 * (10 + 1) + 1 * (10 + 1) = 151`. -/
@[simp, grind =]
theorem paramCount_mkTwoHiddenLayerANN
    (L₁ : NeuralNetwork.AffineLayer 2 10)
    (L₂ : NeuralNetwork.AffineLayer 10 10)
    (L₃ : NeuralNetwork.AffineLayer 10 1) :
    (mkTwoHiddenLayerANN L₁ L₂ L₃).paramCount = 151 := rfl

/-- Every layer of `mkTwoHiddenLayerANN` has strictly positive width. -/
theorem hasPosDims_mkTwoHiddenLayerANN
    (L₁ : NeuralNetwork.AffineLayer 2 10)
    (L₂ : NeuralNetwork.AffineLayer 10 10)
    (L₃ : NeuralNetwork.AffineLayer 10 1) :
    (mkTwoHiddenLayerANN L₁ L₂ L₃).HasPosDims := by
  simp [mkTwoHiddenLayerANN]

/-- Explicit layer-by-layer forward realization of `mkTwoHiddenLayerANN` with activation `a`. -/
@[simp, grind =]
theorem realize_mkTwoHiddenLayerANN
    (L₁ : NeuralNetwork.AffineLayer 2 10)
    (L₂ : NeuralNetwork.AffineLayer 10 10)
    (L₃ : NeuralNetwork.AffineLayer 10 1)
    (a : ℝ → ℝ) (ξ : Fin 2 → ℝ) :
    (mkTwoHiddenLayerANN L₁ L₂ L₃).realize a ξ =
      L₃.eval (NeuralNetwork.multidimAct a (L₂.eval (NeuralNetwork.multidimAct a (L₁.eval ξ)))) :=
  rfl

/-- Smoothness (`ContDiff ℝ k`) of the scalar `tansig`-activated `2-10-10-1` neural network
output map `ξ ↦ NN(ξ)_0` for every regularity order `k`. -/
theorem contDiff_realize_mkTwoHiddenLayerANN_tansig
    (L₁ : NeuralNetwork.AffineLayer 2 10)
    (L₂ : NeuralNetwork.AffineLayer 10 10)
    (L₃ : NeuralNetwork.AffineLayer 10 1)
    {k : WithTop ℕ∞} :
    ContDiff ℝ k
      (fun ξ : Fin 2 → ℝ ↦
        (mkTwoHiddenLayerANN L₁ L₂ L₃).realize tansig ξ
          ((0 : Fin 1).cast (outDim_mkTwoHiddenLayerANN L₁ L₂ L₃).symm)) := by
  have ht : tansig = Real.tanh := funext tansig_eq_tanh
  have hvec : ContDiff ℝ k ((mkTwoHiddenLayerANN L₁ L₂ L₃).realize tansig) := by
    rw [ht]
    exact (mkTwoHiddenLayerANN L₁ L₂ L₃).contDiff_realize_tanh
  exact (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp hvec

end Architecture

/-! ### 3. Exact Output Jacobian and Central-Difference Approximation -/

section OutputJacobian

/-- Exact `1 × n` output Jacobian row matrix `C(ξ) = ∂f(ξ) / ∂ξ` of a scalar function
`f : (ι → ℝ) → ℝ`, with `(0, j)` entry equal to the directional derivative along `e_j`. -/
noncomputable def exactOutputJacobian {ι : Type*} [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (ξ : ι → ℝ) : Matrix (Fin 1) ι ℝ :=
  Matrix.of fun _ j ↦ fderiv ℝ f ξ (Pi.single j 1)

/-- Definitional expansion of `exactOutputJacobian`. -/
lemma exactOutputJacobian_def {ι : Type*} [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (ξ : ι → ℝ) :
    exactOutputJacobian f ξ = Matrix.of fun _ j ↦ fderiv ℝ f ξ (Pi.single j 1) := rfl

/-- Entrywise evaluation of `exactOutputJacobian`. -/
@[simp, grind =]
lemma exactOutputJacobian_apply {ι : Type*} [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (ξ : ι → ℝ) (i : Fin 1) (j : ι) :
    exactOutputJacobian f ξ i j = fderiv ℝ f ξ (Pi.single j 1) := rfl

/-- Matrix-vector action of `exactOutputJacobian f ξ` equals the Fréchet derivative
`fderiv ℝ f ξ`. -/
theorem exactOutputJacobian_mulVec_eq_fderiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {ξ : ι → ℝ} (hf : DifferentiableAt ℝ f ξ) (v : ι → ℝ) :
    (exactOutputJacobian f ξ *ᵥ v) 0 = fderiv ℝ f ξ v := by
  have hv : v = ∑ j : ι, v j • Pi.single j (1 : ℝ) := by
    ext i
    simp [Pi.single_apply]
  have hline : HasDerivAt (fun t : ℝ ↦ ξ + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ξ
  have hd1 : HasDerivAt (fun t : ℝ ↦ f (ξ + t • v)) (fderiv ℝ f ξ v) 0 :=
    hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hd2 : HasDerivAt (fun t : ℝ ↦ f (ξ + t • v)) ((exactOutputJacobian f ξ *ᵥ v) 0) 0 := by
    have heq : fderiv ℝ f ξ v = (exactOutputJacobian f ξ *ᵥ v) 0 := by
      calc fderiv ℝ f ξ v
          = fderiv ℝ f ξ (∑ j : ι, v j • Pi.single j 1) := by rw [← hv]
        _ = ∑ j : ι, fderiv ℝ f ξ (v j • Pi.single j 1) := map_sum (fderiv ℝ f ξ) _ _
        _ = ∑ j : ι, v j * fderiv ℝ f ξ (Pi.single j 1) := by simp [map_smul, smul_eq_mul]
        _ = (exactOutputJacobian f ξ *ᵥ v) 0 := by simp [Matrix.mulVec, dotProduct, mul_comm]
    exact hd1.congr_deriv heq
  exact hd2.unique hd1

/-- Central-difference approximation `(1 / (2 ε)) [f(ξ + ε e_j) - f(ξ - ε e_j)]_j`
to the `1 × n` output Jacobian of `f : (ι → ℝ) → ℝ`. -/
noncomputable def centralDiffJacobian {ι : Type*} [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (ε : ℝ) (ξ : ι → ℝ) : Matrix (Fin 1) ι ℝ :=
  Matrix.of fun _ j ↦ (f (ξ + ε • Pi.single j 1) - f (ξ - ε • Pi.single j 1)) / (2 * ε)

/-- Definitional expansion of `centralDiffJacobian`. -/
lemma centralDiffJacobian_def {ι : Type*} [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (ε : ℝ) (ξ : ι → ℝ) :
    centralDiffJacobian f ε ξ =
      Matrix.of fun _ j ↦ (f (ξ + ε • Pi.single j 1) - f (ξ - ε • Pi.single j 1)) / (2 * ε) :=
  rfl

/-- Entrywise evaluation of `centralDiffJacobian`. -/
@[simp, grind =]
lemma centralDiffJacobian_apply {ι : Type*} [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (ε : ℝ) (ξ : ι → ℝ) (i : Fin 1) (j : ι) :
    centralDiffJacobian f ε ξ i j =
      (f (ξ + ε • Pi.single j 1) - f (ξ - ε • Pi.single j 1)) / (2 * ε) := rfl

/-- Nominal central-difference perturbation step `ε = 10^(-7)` used in the SFRJ output
Jacobian linearization. -/
noncomputable def sfrjJacobianStep : ℝ := (10 : ℝ) ^ (-7 : ℤ)

/-- Positivity of the nominal perturbation step `sfrjJacobianStep`. -/
theorem sfrjJacobianStep_pos : 0 < sfrjJacobianStep := by
  unfold sfrjJacobianStep
  positivity

/-- Central-difference output Jacobian approximation for the `2-10-10-1` `tansig` neural
network evaluated at the nominal step `ε = 10^(-7)`. -/
noncomputable def sfrjCentralDiffJacobian
    (L₁ : NeuralNetwork.AffineLayer 2 10)
    (L₂ : NeuralNetwork.AffineLayer 10 10)
    (L₃ : NeuralNetwork.AffineLayer 10 1)
    (ξ : Fin 2 → ℝ) : Matrix (Fin 1) (Fin 2) ℝ :=
  centralDiffJacobian
    (fun x ↦
      (mkTwoHiddenLayerANN L₁ L₂ L₃).realize tansig x
        ((0 : Fin 1).cast (outDim_mkTwoHiddenLayerANN L₁ L₂ L₃).symm))
    sfrjJacobianStep ξ

/-- Definitional expansion of `sfrjCentralDiffJacobian`. -/
lemma sfrjCentralDiffJacobian_def
    (L₁ : NeuralNetwork.AffineLayer 2 10)
    (L₂ : NeuralNetwork.AffineLayer 10 10)
    (L₃ : NeuralNetwork.AffineLayer 10 1)
    (ξ : Fin 2 → ℝ) :
    sfrjCentralDiffJacobian L₁ L₂ L₃ ξ =
      centralDiffJacobian
        (fun x ↦
          (mkTwoHiddenLayerANN L₁ L₂ L₃).realize tansig x
            ((0 : Fin 1).cast (outDim_mkTwoHiddenLayerANN L₁ L₂ L₃).symm))
        sfrjJacobianStep ξ := rfl

/-- Connection between `centralDiffJacobian` and the centered averaging-difference
operator `NumericalAnalysis.oddAvgDiff` along the `j`-th coordinate line. -/
theorem centralDiffJacobian_eq_oddAvgDiff {ι : Type*} [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (ε : ℝ) (ξ : ι → ℝ) (j : ι) :
    centralDiffJacobian f ε ξ 0 j =
      ε⁻¹ * NumericalAnalysis.oddAvgDiff ε (fun t ↦ f (ξ + t • Pi.single j 1)) 0 := by
  simp only [centralDiffJacobian_apply, NumericalAnalysis.oddAvgDiff_def, zero_add, zero_sub,
    neg_smul, ← sub_eq_add_neg, smul_eq_mul]
  rw [div_eq_mul_inv, mul_inv, one_div]
  ring

private lemma hasDerivAt_coordLine {ι : Type*} [Finite ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {ξ : ι → ℝ} (hf : DifferentiableAt ℝ f ξ) (j : ι) :
    HasDerivAt (fun t : ℝ ↦ f (ξ + t • Pi.single j 1)) (exactOutputJacobian f ξ 0 j) 0 := by
  have _ : Fintype ι := Fintype.ofFinite ι
  have hline : HasDerivAt (fun t : ℝ ↦ ξ + t • Pi.single j (1 : ℝ)) (Pi.single j 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add ξ
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)

/-- Exactness of `centralDiffJacobian` on affine functions `f(x) = ∑ j, c_j x_j + b`
for every nonzero step `ε ≠ 0`. -/
theorem centralDiffJacobian_affine_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (c : ι → ℝ) (b : ℝ)
    (hf : f = fun x ↦ (∑ j, c j * x j) + b) {ε : ℝ} (hε : ε ≠ 0) (ξ : ι → ℝ) :
    centralDiffJacobian f ε ξ = exactOutputJacobian f ξ := by
  subst hf
  ext i j
  have hi : i = 0 := Fin.eq_zero i
  subst hi
  let e : ι → ℝ := Pi.single j (1 : ℝ)
  have hline_eq :
      (fun t : ℝ ↦ (∑ k : ι, c k * (ξ + t • e) k) + b) =
        fun t : ℝ ↦ ((∑ k : ι, c k * ξ k) + b) + c j * t := by
    ext t
    have hsum : ∑ k : ι, c k * (ξ + t • e) k = (∑ k : ι, c k * ξ k) + c j * t := by
      calc ∑ k : ι, c k * (ξ + t • e) k
          = ∑ k : ι, (c k * ξ k + t * (c k * e k)) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring
        _ = (∑ k : ι, c k * ξ k) + t * ∑ k : ι, c k * e k := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = (∑ k : ι, c k * ξ k) + c j * t := by
            have he : ∑ k : ι, c k * e k = c j := by
              rw [Finset.sum_eq_single j
                (fun k _ hk ↦ by simp [e, Pi.single_eq_of_ne hk])
                (fun hj ↦ absurd (Finset.mem_univ j) hj)]
              simp [e]
            rw [he, mul_comm t (c j)]
    rw [hsum]
    ring
  have hf_diff : DifferentiableAt ℝ (fun x : ι → ℝ ↦ (∑ k : ι, c k * x k) + b) ξ :=
    (DifferentiableAt.fun_sum fun k _ ↦
      (differentiableAt_const (c k)).mul (differentiableAt_apply k ξ)).add_const b
  have hd_line := hasDerivAt_coordLine hf_diff j
  change HasDerivAt (fun t : ℝ ↦ (∑ k : ι, c k * (ξ + t • e) k) + b)
    (exactOutputJacobian (fun x ↦ (∑ k, c k * x k) + b) ξ 0 j) 0 at hd_line
  rw [hline_eq] at hd_line
  have hd_aff : HasDerivAt (fun t : ℝ ↦ ((∑ k : ι, c k * ξ k) + b) + c j * t) (c j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (c j)).const_add ((∑ k : ι, c k * ξ k) + b)
  have hexact : exactOutputJacobian (fun x ↦ (∑ k, c k * x k) + b) ξ 0 j = c j :=
    hd_line.unique hd_aff
  rw [hexact, centralDiffJacobian_eq_oddAvgDiff]
  change ε⁻¹ * NumericalAnalysis.oddAvgDiff ε
      (fun t : ℝ ↦ (∑ k : ι, c k * (ξ + t • e) k) + b) 0 = c j
  rw [hline_eq]
  simp only [NumericalAnalysis.oddAvgDiff_def, zero_add, zero_sub, smul_eq_mul]
  field_simp [hε]
  ring

/-- Consistency of the central-difference Jacobian: if `f` is Fréchet-differentiable at `ξ`,
then each entry of `centralDiffJacobian f ε ξ` converges to `exactOutputJacobian f ξ`
as `ε → 0` (`ε ≠ 0`). -/
theorem tendsto_centralDiffJacobian {ι : Type*} [Finite ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {ξ : ι → ℝ} (hf : DifferentiableAt ℝ f ξ) (j : ι) :
    Filter.Tendsto (fun ε ↦ centralDiffJacobian f ε ξ 0 j)
      (nhdsWithin 0 {0}ᶜ) (nhds (exactOutputJacobian f ξ 0 j)) := by
  have _ : Fintype ι := Fintype.ofFinite ι
  set u : ℝ → ℝ := fun t ↦ f (ξ + t • Pi.single j 1)
  have hu : HasDerivAt u (exactOutputJacobian f ξ 0 j) 0 := hasDerivAt_coordLine hf j
  have hsl_pos : Filter.Tendsto (fun ε : ℝ ↦ ε⁻¹ * (u ε - u 0))
      (nhdsWithin 0 {0}ᶜ) (nhds (exactOutputJacobian f ξ 0 j)) := by
    simpa [smul_eq_mul] using hu.tendsto_slope_zero
  have hneg : Filter.Tendsto (fun ε : ℝ ↦ -ε) (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds |>.trans_eq
        (by simp))
      (Filter.eventually_of_mem self_mem_nhdsWithin fun _ h ↦ neg_ne_zero.mpr h)
  have hsl_neg : Filter.Tendsto (fun ε : ℝ ↦ (-ε)⁻¹ * (u (-ε) - u 0))
      (nhdsWithin 0 {0}ᶜ) (nhds (exactOutputJacobian f ξ 0 j)) :=
    hsl_pos.comp hneg
  have havg : Filter.Tendsto
      (fun ε : ℝ ↦ (1 / 2 : ℝ) * (ε⁻¹ * (u ε - u 0) + (-ε)⁻¹ * (u (-ε) - u 0)))
      (nhdsWithin 0 {0}ᶜ) (nhds (exactOutputJacobian f ξ 0 j)) := by
    have hsum := (hsl_pos.add hsl_neg).const_mul (1 / 2 : ℝ)
    convert hsum using 2
    ring
  refine havg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
  simp only [centralDiffJacobian_apply, u, neg_smul, ← sub_eq_add_neg]
  field_simp [hε]
  ring

/-- Second-order (`O(ε^2)`) accuracy of `centralDiffJacobian` for any `C^3` scalar map
`f : (ι → ℝ) → ℝ`. -/
theorem centralDiffJacobian_sub_exact_isBigO {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 3 f) (ξ : ι → ℝ) (j : ι) :
    (fun ε ↦ centralDiffJacobian f ε ξ 0 j - exactOutputJacobian f ξ 0 j)
      =O[nhdsWithin 0 {0}ᶜ] (fun ε ↦ ε ^ 2) := by
  set u : ℝ → ℝ := fun t ↦ f (ξ + t • Pi.single j 1)
  have hline_cd : ContDiff ℝ 3 (fun t : ℝ ↦ ξ + t • Pi.single j (1 : ℝ)) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hu_cd : ContDiff ℝ 3 u := hf.comp hline_cd
  have hderiv : iteratedDeriv 1 u 0 = exactOutputJacobian f ξ 0 j := by
    rw [iteratedDeriv_one]
    exact (hasDerivAt_coordLine ((hf.differentiable (by decide)) ξ) j).deriv
  have htay_pos : (fun ε : ℝ ↦ u ε - taylorWithinEval u 3 univ 0 ε)
      =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 3) := by
    simpa using (taylor_isLittleO_univ (x₀ := 0) (n := 3) hu_cd).isBigO
  have hneg_tendsto : Filter.Tendsto (fun ε : ℝ ↦ -ε) (𝓝 0) (𝓝 0) := by
    simpa using continuous_neg.tendsto (0 : ℝ)
  have htay_neg : (fun ε : ℝ ↦ u (-ε) - taylorWithinEval u 3 univ 0 (-ε))
      =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 3) := by
    have hpow : (fun ε : ℝ ↦ (-ε) ^ 3) =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 3) := by
      have heq : (fun ε : ℝ ↦ (-ε) ^ 3) = fun ε : ℝ ↦ (-1 : ℝ) * ε ^ 3 := by
        ext ε
        ring
      rw [heq]
      exact (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε ^ 3) (𝓝 0)).const_mul_left (-1)
    exact (htay_pos.comp_tendsto hneg_tendsto).trans hpow
  have hcubic : (fun ε : ℝ ↦ (1 / 3 : ℝ) * iteratedDeriv 3 u 0 * ε ^ 3)
      =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 3) :=
    (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε ^ 3) (𝓝 0)).const_mul_left _
  have hodd : (fun ε : ℝ ↦ NumericalAnalysis.oddAvgDiff ε u 0 - iteratedDeriv 1 u 0 * ε)
      =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 3) := by
    refine (((htay_pos.sub htay_neg).add hcubic).const_mul_left (1 / 2 : ℝ)).congr_left
      fun ε ↦ ?_
    simp only [NumericalAnalysis.oddAvgDiff_def, zero_add, zero_sub, smul_eq_mul,
      taylor_within_apply, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      sub_zero, iteratedDerivWithin_univ, Nat.factorial]
    norm_num
    ring
  refine ((Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε⁻¹) (nhdsWithin 0 {0}ᶜ)).mul
    (hodd.mono nhdsWithin_le_nhds)).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
    rw [centralDiffJacobian_eq_oddAvgDiff, ← hderiv]
    change ε⁻¹ * (NumericalAnalysis.oddAvgDiff ε u 0 - iteratedDeriv 1 u 0 * ε) =
      ε⁻¹ * NumericalAnalysis.oddAvgDiff ε u 0 - iteratedDeriv 1 u 0
    rw [mul_sub, mul_comm ε⁻¹ (iteratedDeriv 1 u 0 * ε), mul_assoc, mul_inv_cancel₀ hε, mul_one]
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
    rw [show ε ^ 3 = ε * ε ^ 2 by ring, ← mul_assoc, inv_mul_cancel₀ hε, one_mul]

/-- Second-order (`O(ε^2)`) accuracy of the central-difference Jacobian for the
`2-10-10-1` `tansig`-activated SFRJ thrust neural network. -/
theorem sfrjNN_centralDiffJacobian_isBigO
    (L₁ : NeuralNetwork.AffineLayer 2 10)
    (L₂ : NeuralNetwork.AffineLayer 10 10)
    (L₃ : NeuralNetwork.AffineLayer 10 1)
    (ξ : Fin 2 → ℝ) (j : Fin 2) :
    let nn : (Fin 2 → ℝ) → ℝ :=
      fun x ↦ (mkTwoHiddenLayerANN L₁ L₂ L₃).realize tansig x
        ((0 : Fin 1).cast (outDim_mkTwoHiddenLayerANN L₁ L₂ L₃).symm)
    (fun ε ↦ centralDiffJacobian nn ε ξ 0 j - exactOutputJacobian nn ξ 0 j)
      =O[nhdsWithin 0 {0}ᶜ] (fun ε ↦ ε ^ 2) :=
  centralDiffJacobian_sub_exact_isBigO
    (contDiff_realize_mkTwoHiddenLayerANN_tansig L₁ L₂ L₃) ξ j

/-- Concrete first affine layer (`2 → 10`) routing input coordinate `1` (normalized pressure
`P_a`) to hidden neuron `0` with unit weight and zero bias. -/
def sfrjConcreteLayer1 : NeuralNetwork.AffineLayer 2 10 where
  weight := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  bias := 0

/-- Concrete second affine layer (`10 → 10`) routing hidden neuron `0` of layer 1 to hidden
neuron `0` of layer 2 with unit weight and zero bias. -/
def sfrjConcreteLayer2 : NeuralNetwork.AffineLayer 10 10 where
  weight := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  bias := 0

/-- Concrete output affine layer (`10 → 1`) routing hidden neuron `0` of layer 2 to output `0`
with unit weight and zero bias. -/
def sfrjConcreteLayer3 : NeuralNetwork.AffineLayer 10 1 where
  weight := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  bias := 0

/-- Explicit scalar realization of the concrete `2-10-10-1` `tansig` neural network witness:
`NN(ξ)_0 = tansig (tansig (ξ 1))`. -/
theorem sfrjConcreteNN_realize_apply (ξ : Fin 2 → ℝ) :
    (mkTwoHiddenLayerANN sfrjConcreteLayer1 sfrjConcreteLayer2 sfrjConcreteLayer3).realize
        tansig ξ
        ((0 : Fin 1).cast
          (outDim_mkTwoHiddenLayerANN sfrjConcreteLayer1 sfrjConcreteLayer2
            sfrjConcreteLayer3).symm) =
      tansig (tansig (ξ 1)) := by
  have h1 : sfrjConcreteLayer1.eval ξ 0 = ξ 1 := by
    simp [sfrjConcreteLayer1, NeuralNetwork.AffineLayer.eval, Matrix.mulVec, dotProduct]
  have h2 : sfrjConcreteLayer2.eval
      (NeuralNetwork.multidimAct tansig (sfrjConcreteLayer1.eval ξ)) 0 =
      tansig (ξ 1) := by
    rw [NeuralNetwork.AffineLayer.eval_apply, sfrjConcreteLayer2]
    simp only [NeuralNetwork.multidimAct_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Pi.zero_apply, true_and, ite_mul, one_mul, zero_mul, add_zero]
    rw [Finset.sum_eq_single 0]
    · simp only [↓reduceIte]
      exact congrArg tansig h1
    · intro j _ hj
      simp [hj]
    · intro h
      exact absurd (Finset.mem_univ 0) h
  change sfrjConcreteLayer3.eval
      (NeuralNetwork.multidimAct tansig
        (sfrjConcreteLayer2.eval (NeuralNetwork.multidimAct tansig (sfrjConcreteLayer1.eval ξ))))
      0 =
    tansig (tansig (ξ 1))
  rw [NeuralNetwork.AffineLayer.eval_apply, sfrjConcreteLayer3]
  simp only [NeuralNetwork.multidimAct_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Pi.zero_apply, true_and, ite_mul, one_mul, zero_mul, add_zero]
  rw [Finset.sum_eq_single 0]
  · simp only [↓reduceIte]
    exact congrArg tansig h2
  · intro j _ hj
    simp [hj]
  · intro h
    exact absurd (Finset.mem_univ 0) h

/-- The exact output Jacobian of the concrete `2-10-10-1` `tansig` neural network witness at
`ξ = 0` equals `!![0, 1]`. -/
theorem sfrjConcreteNN_exactOutputJacobian_zero :
    exactOutputJacobian
      (fun x : Fin 2 → ℝ ↦
        (mkTwoHiddenLayerANN sfrjConcreteLayer1 sfrjConcreteLayer2 sfrjConcreteLayer3).realize
          tansig x
          ((0 : Fin 1).cast
            (outDim_mkTwoHiddenLayerANN sfrjConcreteLayer1 sfrjConcreteLayer2
              sfrjConcreteLayer3).symm))
      0 = !![0, 1] := by
  have hfun :
      (fun x : Fin 2 → ℝ ↦
        (mkTwoHiddenLayerANN sfrjConcreteLayer1 sfrjConcreteLayer2 sfrjConcreteLayer3).realize
          tansig x
          ((0 : Fin 1).cast
            (outDim_mkTwoHiddenLayerANN sfrjConcreteLayer1 sfrjConcreteLayer2
              sfrjConcreteLayer3).symm)) =
      fun x : Fin 2 → ℝ ↦ tansig (tansig (x 1)) :=
    funext sfrjConcreteNN_realize_apply
  rw [hfun]
  have ht0 : HasDerivAt tansig 1 0 := by
    simpa [tansig_zero] using hasDerivAt_tansig 0
  have ht0' : HasDerivAt tansig 1 (tansig 0) := by
    rwa [tansig_zero]
  have htcomp : HasDerivAt (fun t : ℝ ↦ tansig (tansig t)) 1 0 := by
    have hc : HasDerivAt (fun t : ℝ ↦ tansig (tansig t)) (1 * 1) 0 := ht0'.comp 0 ht0
    simpa using hc
  have hp : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 1)
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1)
      (0 : Fin 2 → ℝ) :=
    hasFDerivAt_apply (1 : Fin 2) (0 : Fin 2 → ℝ)
  have hfderiv : HasFDerivAt (fun x : Fin 2 → ℝ ↦ tansig (tansig (x 1)))
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1)
      (0 : Fin 2 → ℝ) := by
    simpa [Function.comp_def] using htcomp.comp_hasFDerivAt (0 : Fin 2 → ℝ) hp
  ext i j
  fin_cases i
  fin_cases j
  · simp [exactOutputJacobian_apply, hfderiv.fderiv]
  · simp [exactOutputJacobian_apply, hfderiv.fderiv]

end OutputJacobian

end Papers.arxiv_2601_02429
