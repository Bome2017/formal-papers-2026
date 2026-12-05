module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaobo Jing, Leiyi Dong, Jia Zhao,
   "High-Order Variable-Scaled Energetic Variational Neural Networks for Phase-Field Gradient
   Flows", arXiv:2609.25489, https://arxiv.org/abs/2609.25489. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2609_25489.CoordinateScaling

import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Variable-Scaled Coordinate Residual Networks and Trial-Class Equivalence

This module formalizes the neural trial-class equivalence, residual coordinate-network
architecture, and compensating initialization from Section 3.1
and Section 4.1.2 of `arXiv:2609.25489`
(*High-Order Variable-Scaled Energetic Variational Neural Networks for Phase-Field Gradient Flows*
by Xiaobo Jing, Leiyi Dong, and Jia Zhao).

Specifically, it formalizes:
- Smooth two-layer pre-activation residual blocks `ResBlock` and coordinate residual networks
  `CoordResNet`, including `C^n` regularity (`ResBlock.contDiff_eval`, `CoordResNet.contDiff_eval`,
  `CoordResNet.contDiff_evalEuclidScalar`) and `C^∞` smoothness for `Real.tanh` activations.
- First-layer affine parameter bijections `scaleFirstLayer` and `unscaleFirstLayer`, proving exact
  trial-class coincidence between scaled and unscaled coordinate networks for general tail maps
  (`scaledTrialClass_eq_unscaledTrialClass`), feedforward `NeuralNetwork.ANN` architectures
  (`annScaledTrialClass_eq`), and `CoordResNet` architectures (`coordResNetScaledTrialClass_eq`,
  `coordResNetEuclidScaledTrialClass_eq`).
- Compensating first-layer weight initialization `compensateFirstLayer` and
  `CoordResNet.compensateInit`, showing exact preactivation invariance for displacements around `c`
  (`compensateFirstLayer_eval_scaleCoord`, `CoordResNet.compensateInit_eval_scaleCoord`).
- A non-vacuity witness `exists_nonconstant_width64_threeBlock_vsEvnn_1d` on a non-constant
  width-64 three-block `Real.tanh` `CoordResNet` on `Ω = [-1, 1]`, including Bochner
  integrability of both physical and scaled Ginzburg–Landau energy densities.

## Main declarations

- **Coordinate residual networks and smoothness**:
  `ResBlock`, `ResBlock.paramCount`, `ResBlock.eval`, `ResBlock.eval_def`, `ResBlock.eval_apply`,
  `ResBlock.contDiff_eval`, `CoordResNet`, `CoordResNet.evalBlocks`,
  `CoordResNet.contDiff_evalBlocks`, `CoordResNet.eval`, `CoordResNet.eval_def`,
  `CoordResNet.eval_apply`, `CoordResNet.evalEuclidScalar`, `CoordResNet.evalEuclidScalar_def`,
  `CoordResNet.evalEuclidScalar_apply`, `CoordResNet.contDiff_eval`,
  `CoordResNet.contDiff_evalEuclidScalar`, `CoordResNet.contDiff_eval_tanh`,
  `CoordResNet.contDiff_evalEuclidScalar_tanh`.
- **First-layer parameter bijections and trial-class equivalence**:
  `scaleFirstLayer`, `unscaleFirstLayer`, `eval_scaleFirstLayer_scaleCoord`,
  `eval_unscaleFirstLayer`, `unscaleFirstLayer_scaleFirstLayer`,
  `scaleFirstLayer_unscaleFirstLayer`, `scaleFirstLayer_bijective`,
  `unscaledTrialClass`, `scaledTrialClass`,
  `scaledTrialClass_eq_unscaledTrialClass`, `scaleANNChain`, `unscaleANNChain`,
  `annScaledTrialClass_eq`, `CoordResNet.scaleInput`, `CoordResNet.unscaleInput`,
  `coordResNetScaledTrialClass_eq`, `coordResNetEuclidScaledTrialClass_eq`.
- **Compensating initialization and benchmark witness**:
  `compensateFirstLayer`, `compensateFirstLayer_eq_scaleFirstLayer_zero`,
  `compensateFirstLayer_eval_scaleCoord`, `CoordResNet.compensateInit`,
  `CoordResNet.compensateInit_eval_scaleCoord`, `exists_nonconstant_width64_threeBlock_vsEvnn_1d`.

## Source correspondence

From `arXiv:2609.25489`:

- :
  `scaleFirstLayer`, `unscaleFirstLayer`, `eval_scaleFirstLayer_scaleCoord`,
  `eval_unscaleFirstLayer`, `unscaleFirstLayer_scaleFirstLayer`,
  `scaleFirstLayer_unscaleFirstLayer`, `scaledTrialClass_eq_unscaledTrialClass`,
  `annScaledTrialClass_eq`, `coordResNetScaledTrialClass_eq`,
  `coordResNetEuclidScaledTrialClass_eq`.
- :
  `compensateFirstLayer`, `compensateFirstLayer_eq_scaleFirstLayer_zero`,
  `compensateFirstLayer_eval_scaleCoord`, `CoordResNet.compensateInit`,
  `CoordResNet.compensateInit_eval_scaleCoord`.
- :
  `ResBlock`, `CoordResNet`, `CoordResNet.contDiff_eval_tanh`,
  `CoordResNet.contDiff_evalEuclidScalar_tanh`,
  `exists_nonconstant_width64_threeBlock_vsEvnn_1d`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_25489

open MeasureTheory Set
open scoped Gradient

/-! ### Coordinate Residual Networks (`ResBlock`, `CoordResNet`) and Smoothness -/

section CoordResNetSection

/-- A two-layer pre-activation residual block of width `width`, storing two square affine layers
`layer1, layer2 : NeuralNetwork.AffineLayer width width`. -/
@[ext]
structure ResBlock (width : ℕ) where
  /-- First affine transformation inside the residual branch. -/
  layer1 : NeuralNetwork.AffineLayer width width
  /-- Second affine transformation inside the residual branch before the skip addition. -/
  layer2 : NeuralNetwork.AffineLayer width width

namespace ResBlock

/-- Scalar parameter count `2 * (width * (width + 1))` of a `ResBlock width`. -/
def paramCount {width : ℕ} (B : ResBlock width) : ℕ :=
  B.layer1.paramCount + B.layer2.paramCount

@[simp, grind =]
lemma paramCount_eq {width : ℕ} (B : ResBlock width) :
    B.paramCount = width * (width + 1) + width * (width + 1) := by
  unfold paramCount; rfl

/-- Evaluation `z ↦ z + B.layer2.eval (σ (B.layer1.eval (σ z)))` of a two-layer residual block
with scalar activation `act : ℝ → ℝ`. -/
def eval {width : ℕ} (act : ℝ → ℝ) (B : ResBlock width) (z : Fin width → ℝ) : Fin width → ℝ :=
  z + B.layer2.eval
    (NeuralNetwork.multidimAct act (B.layer1.eval (NeuralNetwork.multidimAct act z)))

/-- Definitional expansion of `ResBlock.eval`. -/
lemma eval_def {width : ℕ} (act : ℝ → ℝ) (B : ResBlock width) (z : Fin width → ℝ) :
    B.eval act z = z + B.layer2.eval
      (NeuralNetwork.multidimAct act (B.layer1.eval (NeuralNetwork.multidimAct act z))) := by
  unfold eval; rfl

@[simp, grind =]
lemma eval_apply {width : ℕ} (act : ℝ → ℝ) (B : ResBlock width) (z : Fin width → ℝ)
    (i : Fin width) :
    B.eval act z i = z i + B.layer2.eval
      (NeuralNetwork.multidimAct act (B.layer1.eval (NeuralNetwork.multidimAct act z))) i := by
  unfold eval; rfl

/-- If `act : ℝ → ℝ` is `C^n`, then `B.eval act` is `C^n` on `Fin width → ℝ`. -/
theorem contDiff_eval {width : ℕ} {n : WithTop ℕ∞} {act : ℝ → ℝ} (hact : ContDiff ℝ n act)
    (B : ResBlock width) :
    ContDiff ℝ n (B.eval act) :=
  contDiff_id.add
    (B.layer2.contDiff_eval.comp
      ((NeuralNetwork.contDiff_multidimAct hact).comp
        (B.layer1.contDiff_eval.comp (NeuralNetwork.contDiff_multidimAct hact))))

end ResBlock

/-- Fully connected coordinate residual network (`CoordResNet inDim width outDim`) comprising an
input affine layer `firstLayer`, a sequence `blocks` of width-`width` two-layer residual blocks,
and an output affine readout `lastLayer`. -/
@[ext]
structure CoordResNet (inDim width outDim : ℕ) where
  /-- Input affine layer mapping physical or scaled coordinates in `ℝ^inDim` to `ℝ^width`. -/
  firstLayer : NeuralNetwork.AffineLayer inDim width
  /-- Sequential list of two-layer residual blocks operating on `ℝ^width`. -/
  blocks : List (ResBlock width)
  /-- Final affine readout mapping `ℝ^width` to `ℝ^outDim`. -/
  lastLayer : NeuralNetwork.AffineLayer width outDim

namespace CoordResNet

/-- Sequential evaluation of a list of `ResBlock width` blocks starting from hidden state `z`. -/
def evalBlocks {width : ℕ} (act : ℝ → ℝ) :
    List (ResBlock width) → (Fin width → ℝ) → (Fin width → ℝ)
  | [], z => z
  | B :: bs, z => evalBlocks act bs (B.eval act z)

@[simp, grind =]
lemma evalBlocks_nil {width : ℕ} (act : ℝ → ℝ) (z : Fin width → ℝ) :
    evalBlocks act [] z = z := by
  unfold evalBlocks; rfl

@[simp, grind =]
lemma evalBlocks_cons {width : ℕ} (act : ℝ → ℝ) (B : ResBlock width) (bs : List (ResBlock width))
    (z : Fin width → ℝ) :
    evalBlocks act (B :: bs) z = evalBlocks act bs (B.eval act z) := by
  rw [evalBlocks]

/-- If `act : ℝ → ℝ` is `C^n`, then `evalBlocks act bs` is `C^n`. -/
theorem contDiff_evalBlocks {width : ℕ} {n : WithTop ℕ∞} {act : ℝ → ℝ}
    (hact : ContDiff ℝ n act) (bs : List (ResBlock width)) :
    ContDiff ℝ n (evalBlocks act bs) := by
  induction bs with
  | nil => exact contDiff_id
  | cons B bs ih => exact ih.comp (B.contDiff_eval hact)

/-- Realization `(Fin inDim → ℝ) → (Fin outDim → ℝ)` of a `CoordResNet` with scalar activation
`act : ℝ → ℝ`. -/
def eval {inDim width outDim : ℕ} (act : ℝ → ℝ) (N : CoordResNet inDim width outDim)
    (x : Fin inDim → ℝ) : Fin outDim → ℝ :=
  N.lastLayer.eval (NeuralNetwork.multidimAct act (evalBlocks act N.blocks (N.firstLayer.eval x)))

/-- Definitional expansion of `CoordResNet.eval`. -/
lemma eval_def {inDim width outDim : ℕ} (act : ℝ → ℝ) (N : CoordResNet inDim width outDim)
    (x : Fin inDim → ℝ) :
    N.eval act x = N.lastLayer.eval
      (NeuralNetwork.multidimAct act (evalBlocks act N.blocks (N.firstLayer.eval x))) := by
  unfold eval; rfl

@[simp, grind =]
lemma eval_apply {inDim width outDim : ℕ} (act : ℝ → ℝ) (N : CoordResNet inDim width outDim)
    (x : Fin inDim → ℝ) (i : Fin outDim) :
    N.eval act x i = N.lastLayer.eval
      (NeuralNetwork.multidimAct act (evalBlocks act N.blocks (N.firstLayer.eval x))) i := by
  unfold eval; rfl

/-- Scalar Euclidean realization `EuclideanSpace ℝ (Fin d) → ℝ` of a scalar-output coordinate
residual network `CoordResNet d width 1`. -/
def evalEuclidScalar {d width : ℕ} (act : ℝ → ℝ) (N : CoordResNet d width 1)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  N.eval act x.ofLp 0

/-- Definitional expansion of `CoordResNet.evalEuclidScalar`. -/
lemma evalEuclidScalar_def {d width : ℕ} (act : ℝ → ℝ) (N : CoordResNet d width 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    N.evalEuclidScalar act x = N.eval act x.ofLp 0 := by
  unfold evalEuclidScalar; rfl

@[simp, grind =]
lemma evalEuclidScalar_apply {d width : ℕ} (act : ℝ → ℝ) (N : CoordResNet d width 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    N.evalEuclidScalar act x = N.eval act x.ofLp 0 := by
  unfold evalEuclidScalar; rfl

/-- If `act : ℝ → ℝ` is `C^n`, then `N.eval act` is `C^n`. -/
theorem contDiff_eval {inDim width outDim : ℕ} {n : WithTop ℕ∞} {act : ℝ → ℝ}
    (hact : ContDiff ℝ n act) (N : CoordResNet inDim width outDim) :
    ContDiff ℝ n (N.eval act) :=
  N.lastLayer.contDiff_eval.comp
    ((NeuralNetwork.contDiff_multidimAct hact).comp
      ((contDiff_evalBlocks hact N.blocks).comp N.firstLayer.contDiff_eval))

/-- If `act : ℝ → ℝ` is `C^n`, then `N.evalEuclidScalar act` is `C^n` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_evalEuclidScalar {d width : ℕ} {n : WithTop ℕ∞} {act : ℝ → ℝ}
    (hact : ContDiff ℝ n act) (N : CoordResNet d width 1) :
    ContDiff ℝ n (N.evalEuclidScalar act) :=
  (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp
    ((N.contDiff_eval hact).comp (PiLp.contDiff_ofLp (p := 2)))

/-- Every `Real.tanh`-activated `CoordResNet` realization is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_eval_tanh {inDim width outDim : ℕ} (N : CoordResNet inDim width outDim) :
    ContDiff ℝ ⊤ (N.eval Real.tanh) :=
  N.contDiff_eval NeuralNetwork.contDiff_tanh

/-- Every `Real.tanh`-activated Euclidean scalar `CoordResNet` realization is smooth
(`ContDiff ℝ ⊤`). -/
theorem contDiff_evalEuclidScalar_tanh {d width : ℕ} (N : CoordResNet d width 1) :
    ContDiff ℝ ⊤ (N.evalEuclidScalar Real.tanh) :=
  N.contDiff_evalEuclidScalar NeuralNetwork.contDiff_tanh

end CoordResNet

end CoordResNetSection

/-! ### First-Layer Reparametrization, Trial-Class Equivalence, and Compensating Initialization -/

section EquivalenceAndInitialization

/-- Reparametrize an unscaled first affine layer `L₀` into the scaled-coordinate first layer
with weight `W_s = s • W₀` and bias `b_s = b₀ + W₀ *ᵥ c`. -/
def scaleFirstLayer {d width : ℕ} (c : Fin d → ℝ) (s : ℝ)
    (L₀ : NeuralNetwork.AffineLayer d width) : NeuralNetwork.AffineLayer d width where
  weight := s • L₀.weight
  bias := L₀.bias + L₀.weight.mulVec c

/-- Definitional expansion of `scaleFirstLayer`. -/
lemma scaleFirstLayer_def {d width : ℕ} (c : Fin d → ℝ) (s : ℝ)
    (L₀ : NeuralNetwork.AffineLayer d width) :
    scaleFirstLayer c s L₀ = ⟨s • L₀.weight, L₀.bias + L₀.weight.mulVec c⟩ := by
  unfold scaleFirstLayer; rfl

@[simp, grind =]
lemma weight_scaleFirstLayer {d width : ℕ} (c : Fin d → ℝ) (s : ℝ)
    (L₀ : NeuralNetwork.AffineLayer d width) :
    (scaleFirstLayer c s L₀).weight = s • L₀.weight := by
  unfold scaleFirstLayer; rfl

@[simp, grind =]
lemma bias_scaleFirstLayer {d width : ℕ} (c : Fin d → ℝ) (s : ℝ)
    (L₀ : NeuralNetwork.AffineLayer d width) :
    (scaleFirstLayer c s L₀).bias = L₀.bias + L₀.weight.mulVec c := by
  unfold scaleFirstLayer; rfl

/-- Reparametrize a scaled-coordinate first affine layer `Ls` back to physical coordinates with
weight `W₀ = s⁻¹ • W_s` and bias `b₀ = b_s - s⁻¹ • (W_s *ᵥ c)`. -/
noncomputable def unscaleFirstLayer {d width : ℕ} (c : Fin d → ℝ) (s : ℝ)
    (Ls : NeuralNetwork.AffineLayer d width) : NeuralNetwork.AffineLayer d width where
  weight := s⁻¹ • Ls.weight
  bias := Ls.bias - s⁻¹ • (Ls.weight.mulVec c)

/-- Definitional expansion of `unscaleFirstLayer`. -/
lemma unscaleFirstLayer_def {d width : ℕ} (c : Fin d → ℝ) (s : ℝ)
    (Ls : NeuralNetwork.AffineLayer d width) :
    unscaleFirstLayer c s Ls = ⟨s⁻¹ • Ls.weight, Ls.bias - s⁻¹ • (Ls.weight.mulVec c)⟩ := by
  unfold unscaleFirstLayer; rfl

@[simp, grind =]
lemma weight_unscaleFirstLayer {d width : ℕ} (c : Fin d → ℝ) (s : ℝ)
    (Ls : NeuralNetwork.AffineLayer d width) :
    (unscaleFirstLayer c s Ls).weight = s⁻¹ • Ls.weight := by
  unfold unscaleFirstLayer; rfl

@[simp, grind =]
lemma bias_unscaleFirstLayer {d width : ℕ} (c : Fin d → ℝ) (s : ℝ)
    (Ls : NeuralNetwork.AffineLayer d width) :
    (unscaleFirstLayer c s Ls).bias = Ls.bias - s⁻¹ • (Ls.weight.mulVec c) := by
  unfold unscaleFirstLayer; rfl

/-- Forward evaluation identity: for `s ≠ 0`, evaluating `scaleFirstLayer c s L₀` on
`scaleCoord c s x` reproduces `L₀.eval x`. -/
@[simp, grind =]
theorem eval_scaleFirstLayer_scaleCoord {d width : ℕ} (c : Fin d → ℝ) {s : ℝ} (hs : s ≠ 0)
    (L₀ : NeuralNetwork.AffineLayer d width) (x : Fin d → ℝ) :
    (scaleFirstLayer c s L₀).eval (scaleCoord c s x) = L₀.eval x := by
  rw [NeuralNetwork.AffineLayer.eval_def, NeuralNetwork.AffineLayer.eval_def,
    weight_scaleFirstLayer, bias_scaleFirstLayer, scaleCoord_def,
    Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hs, one_smul,
    Matrix.mulVec_sub]
  abel

/-- Inverse evaluation identity: evaluating `unscaleFirstLayer c s Ls` on physical coordinate `x`
equals `Ls.eval (scaleCoord c s x)`. -/
@[simp, grind =]
theorem eval_unscaleFirstLayer {d width : ℕ} (c : Fin d → ℝ) (s : ℝ)
    (Ls : NeuralNetwork.AffineLayer d width) (x : Fin d → ℝ) :
    (unscaleFirstLayer c s Ls).eval x = Ls.eval (scaleCoord c s x) := by
  rw [NeuralNetwork.AffineLayer.eval_def, NeuralNetwork.AffineLayer.eval_def,
    weight_unscaleFirstLayer, bias_unscaleFirstLayer, scaleCoord_def,
    Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_sub, smul_sub]
  abel

/-- Left-inverse parameter identity `unscaleFirstLayer c s (scaleFirstLayer c s L₀) = L₀`
for `s ≠ 0`. -/
@[simp, grind =]
theorem unscaleFirstLayer_scaleFirstLayer {d width : ℕ} (c : Fin d → ℝ) {s : ℝ} (hs : s ≠ 0)
    (L₀ : NeuralNetwork.AffineLayer d width) :
    unscaleFirstLayer c s (scaleFirstLayer c s L₀) = L₀ := by
  ext i j
  · simp [inv_mul_cancel_left₀ hs]
  · simp [Matrix.smul_mulVec, inv_mul_cancel_left₀ hs]

/-- Right-inverse parameter identity `scaleFirstLayer c s (unscaleFirstLayer c s Ls) = Ls`
for `s ≠ 0`. -/
@[simp, grind =]
theorem scaleFirstLayer_unscaleFirstLayer {d width : ℕ} (c : Fin d → ℝ) {s : ℝ} (hs : s ≠ 0)
    (Ls : NeuralNetwork.AffineLayer d width) :
    scaleFirstLayer c s (unscaleFirstLayer c s Ls) = Ls := by
  ext i j
  · simp [mul_inv_cancel_left₀ hs]
  · simp [Matrix.smul_mulVec]

/-- For `s ≠ 0`, `scaleFirstLayer c s` is a bijection on `NeuralNetwork.AffineLayer d width`. -/
theorem scaleFirstLayer_bijective {d width : ℕ} (c : Fin d → ℝ) {s : ℝ} (hs : s ≠ 0) :
    Function.Bijective (scaleFirstLayer (width := width) c s) :=
  ⟨Function.LeftInverse.injective (unscaleFirstLayer_scaleFirstLayer c hs),
    Function.RightInverse.surjective (scaleFirstLayer_unscaleFirstLayer c hs)⟩

/-- Unscaled trial class `{x ↦ tail (L.eval x)}` generated by varying an unconstrained first
affine layer `L : NeuralNetwork.AffineLayer d width` before an arbitrary continuation
`tail : (Fin width → ℝ) → Y`. -/
def unscaledTrialClass (d width : ℕ) {Y : Type*} (tail : (Fin width → ℝ) → Y) :
    Set ((Fin d → ℝ) → Y) :=
  {f | ∃ L : NeuralNetwork.AffineLayer d width, f = fun x ↦ tail (L.eval x)}

/-- Definitional expansion of `unscaledTrialClass`. -/
lemma unscaledTrialClass_def (d width : ℕ) {Y : Type*} (tail : (Fin width → ℝ) → Y) :
    unscaledTrialClass d width tail =
      {f | ∃ L : NeuralNetwork.AffineLayer d width, f = fun x ↦ tail (L.eval x)} := by
  unfold unscaledTrialClass; rfl

/-- Scaled trial class `{x ↦ tail (L.eval (scaleCoord c s x))}` generated by varying an
unconstrained first affine layer `L : NeuralNetwork.AffineLayer d width` on scaled coordinates. -/
def scaledTrialClass {d : ℕ} (width : ℕ) {Y : Type*} (c : Fin d → ℝ) (s : ℝ)
    (tail : (Fin width → ℝ) → Y) : Set ((Fin d → ℝ) → Y) :=
  {f | ∃ L : NeuralNetwork.AffineLayer d width, f = fun x ↦ tail (L.eval (scaleCoord c s x))}

/-- Definitional expansion of `scaledTrialClass`. -/
lemma scaledTrialClass_def {d : ℕ} (width : ℕ) {Y : Type*} (c : Fin d → ℝ) (s : ℝ)
    (tail : (Fin width → ℝ) → Y) :
    scaledTrialClass width c s tail =
      {f | ∃ L : NeuralNetwork.AffineLayer d width,
        f = fun x ↦ tail (L.eval (scaleCoord c s x))} := by
  unfold scaledTrialClass; rfl

/-- Coincidence of scaled and unscaled coordinate network trial classes for any `0 < s`,
`c : Fin d → ℝ`, and arbitrary continuation `tail : (Fin width → ℝ) → Y`. -/
theorem scaledTrialClass_eq_unscaledTrialClass {d width : ℕ} {Y : Type*}
    (c : Fin d → ℝ) {s : ℝ} (hs : 0 < s) (tail : (Fin width → ℝ) → Y) :
    scaledTrialClass width c s tail = unscaledTrialClass d width tail := by
  ext f
  rw [scaledTrialClass_def, unscaledTrialClass_def]
  constructor
  · rintro ⟨Ls, rfl⟩
    refine ⟨unscaleFirstLayer c s Ls, ?_⟩
    ext x
    rw [eval_unscaleFirstLayer]
  · rintro ⟨L₀, rfl⟩
    refine ⟨scaleFirstLayer c s L₀, ?_⟩
    ext x
    rw [eval_scaleFirstLayer_scaleCoord c hs.ne']

/-- Lift `scaleFirstLayer c s` to the head layer of a feedforward `NeuralNetwork.ANNChain`. -/
def scaleANNChain {d n : ℕ} (c : Fin d → ℝ) (s : ℝ) :
    NeuralNetwork.ANNChain d n → NeuralNetwork.ANNChain d n
  | .single L => .single (scaleFirstLayer c s L)
  | .cons head tail => .cons (scaleFirstLayer c s head) tail

/-- Lift `unscaleFirstLayer c s` to the head layer of a feedforward `NeuralNetwork.ANNChain`. -/
noncomputable def unscaleANNChain {d n : ℕ} (c : Fin d → ℝ) (s : ℝ) :
    NeuralNetwork.ANNChain d n → NeuralNetwork.ANNChain d n
  | .single L => .single (unscaleFirstLayer c s L)
  | .cons head tail => .cons (unscaleFirstLayer c s head) tail

@[simp, grind =]
lemma dims_scaleANNChain {d n : ℕ} (c : Fin d → ℝ) (s : ℝ)
    (ch : NeuralNetwork.ANNChain d n) :
    (scaleANNChain c s ch).dims = ch.dims := by
  cases ch <;> rfl

@[simp, grind =]
lemma dims_unscaleANNChain {d n : ℕ} (c : Fin d → ℝ) (s : ℝ)
    (ch : NeuralNetwork.ANNChain d n) :
    (unscaleANNChain c s ch).dims = ch.dims := by
  cases ch <;> rfl

@[simp, grind =]
lemma realize_scaleANNChain_scaleCoord {d n : ℕ} (c : Fin d → ℝ) {s : ℝ} (hs : s ≠ 0)
    (ch : NeuralNetwork.ANNChain d n) (act : ℝ → ℝ) (x : Fin d → ℝ) :
    (scaleANNChain c s ch).realize act (scaleCoord c s x) = ch.realize act x := by
  cases ch with
  | single L =>
    simp [scaleANNChain, NeuralNetwork.ANNChain.realize_single, hs]
  | cons head tail =>
    simp [scaleANNChain, NeuralNetwork.ANNChain.realize_cons, hs]

@[simp, grind =]
lemma realize_unscaleANNChain {d n : ℕ} (c : Fin d → ℝ) (s : ℝ)
    (ch : NeuralNetwork.ANNChain d n) (act : ℝ → ℝ) (x : Fin d → ℝ) :
    (unscaleANNChain c s ch).realize act x = ch.realize act (scaleCoord c s x) := by
  cases ch with
  | single L =>
    simp [unscaleANNChain, NeuralNetwork.ANNChain.realize_single]
  | cons head tail =>
    simp [unscaleANNChain, NeuralNetwork.ANNChain.realize_cons]

/-- Architecture-preserving trial-class equality for feedforward `NeuralNetwork.ANN` networks:
for any `0 < s`, `c : Fin d → ℝ`, activation `act`, and dimension tuple `arch : List ℕ`, the
scaled and unscaled `ANN` trial classes with `Φ.dims = arch` coincide. -/
theorem annScaledTrialClass_eq {d outDim : ℕ} (c : Fin d → ℝ) {s : ℝ} (hs : 0 < s)
    (act : ℝ → ℝ) (arch : List ℕ) :
    {f : (Fin d → ℝ) → (Fin outDim → ℝ) |
      ∃ (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = outDim),
        Φ.dims = arch ∧ f = fun x ↦ Φ.realizeAt act hin hout (scaleCoord c s x)} =
    {f : (Fin d → ℝ) → (Fin outDim → ℝ) |
      ∃ (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = outDim),
        Φ.dims = arch ∧ f = Φ.realizeAt act hin hout} := by
  ext f
  constructor
  · rintro ⟨Φ, hin, hout, hdims, rfl⟩
    refine ⟨⟨d, outDim, unscaleANNChain c s (Φ.chain.cast hin hout)⟩, rfl, rfl, ?_, ?_⟩
    · rw [NeuralNetwork.ANN.dims_mk, dims_unscaleANNChain, NeuralNetwork.ANNChain.dims_cast]
      exact hdims
    · ext x i
      rw [NeuralNetwork.ANN.realizeAt_rfl, NeuralNetwork.ANN.realize_mk,
        realize_unscaleANNChain, NeuralNetwork.ANNChain.realize_cast,
        NeuralNetwork.ANN.realizeAt_def]
      rfl
  · rintro ⟨Φ, hin, hout, hdims, rfl⟩
    refine ⟨⟨d, outDim, scaleANNChain c s (Φ.chain.cast hin hout)⟩, rfl, rfl, ?_, ?_⟩
    · rw [NeuralNetwork.ANN.dims_mk, dims_scaleANNChain, NeuralNetwork.ANNChain.dims_cast]
      exact hdims
    · ext x i
      rw [NeuralNetwork.ANN.realizeAt_rfl, NeuralNetwork.ANN.realize_mk,
        realize_scaleANNChain_scaleCoord c hs.ne', NeuralNetwork.ANNChain.realize_cast,
        NeuralNetwork.ANN.realizeAt_def]
      rfl

namespace CoordResNet

/-- Reparametrize the input layer of a `CoordResNet` for scaled coordinates via
`scaleFirstLayer c s`, keeping all residual blocks and the output layer unchanged. -/
def scaleInput {d width outDim : ℕ} (c : Fin d → ℝ) (s : ℝ)
    (N : CoordResNet d width outDim) : CoordResNet d width outDim where
  firstLayer := scaleFirstLayer c s N.firstLayer
  blocks := N.blocks
  lastLayer := N.lastLayer

/-- Reparametrize the input layer of a `CoordResNet` back to physical coordinates via
`unscaleFirstLayer c s`, keeping all residual blocks and the output layer unchanged. -/
noncomputable def unscaleInput {d width outDim : ℕ} (c : Fin d → ℝ) (s : ℝ)
    (N : CoordResNet d width outDim) : CoordResNet d width outDim where
  firstLayer := unscaleFirstLayer c s N.firstLayer
  blocks := N.blocks
  lastLayer := N.lastLayer

@[simp, grind =]
lemma blocks_scaleInput {d width outDim : ℕ} (c : Fin d → ℝ) (s : ℝ)
    (N : CoordResNet d width outDim) :
    (N.scaleInput c s).blocks = N.blocks := by
  unfold scaleInput; rfl

@[simp, grind =]
lemma blocks_unscaleInput {d width outDim : ℕ} (c : Fin d → ℝ) (s : ℝ)
    (N : CoordResNet d width outDim) :
    (N.unscaleInput c s).blocks = N.blocks := by
  unfold unscaleInput; rfl

@[simp, grind =]
theorem eval_scaleInput_scaleCoord {d width outDim : ℕ} (c : Fin d → ℝ) {s : ℝ} (hs : s ≠ 0)
    (act : ℝ → ℝ) (N : CoordResNet d width outDim) (x : Fin d → ℝ) :
    (N.scaleInput c s).eval act (scaleCoord c s x) = N.eval act x := by
  simp [eval_def, scaleInput, hs]

@[simp, grind =]
theorem eval_unscaleInput {d width outDim : ℕ} (c : Fin d → ℝ) (s : ℝ)
    (act : ℝ → ℝ) (N : CoordResNet d width outDim) (x : Fin d → ℝ) :
    (N.unscaleInput c s).eval act x = N.eval act (scaleCoord c s x) := by
  simp [eval_def, unscaleInput]

@[grind =]
theorem evalEuclidScalar_scaleInput_scaleCoordEuclid {d width : ℕ}
    (c : EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs : s ≠ 0)
    (act : ℝ → ℝ) (N : CoordResNet d width 1) (x : EuclideanSpace ℝ (Fin d)) :
    (N.scaleInput c.ofLp s).evalEuclidScalar act (scaleCoordEuclid c s x) =
      N.evalEuclidScalar act x := by
  rw [evalEuclidScalar_def, evalEuclidScalar_def, ofLp_scaleCoordEuclid,
    eval_scaleInput_scaleCoord c.ofLp hs]

@[grind =]
theorem evalEuclidScalar_unscaleInput {d width : ℕ}
    (c : EuclideanSpace ℝ (Fin d)) (s : ℝ)
    (act : ℝ → ℝ) (N : CoordResNet d width 1) (x : EuclideanSpace ℝ (Fin d)) :
    (N.unscaleInput c.ofLp s).evalEuclidScalar act x =
      N.evalEuclidScalar act (scaleCoordEuclid c s x) := by
  rw [evalEuclidScalar_def, evalEuclidScalar_def, ofLp_scaleCoordEuclid, eval_unscaleInput]

@[simp, grind =]
theorem unscaleInput_scaleInput {d width outDim : ℕ} (c : Fin d → ℝ) {s : ℝ} (hs : s ≠ 0)
    (N : CoordResNet d width outDim) :
    (N.scaleInput c s).unscaleInput c s = N := by
  ext <;> simp [scaleInput, unscaleInput, hs]

@[simp, grind =]
theorem scaleInput_unscaleInput {d width outDim : ℕ} (c : Fin d → ℝ) {s : ℝ} (hs : s ≠ 0)
    (N : CoordResNet d width outDim) :
    (N.unscaleInput c s).scaleInput c s = N := by
  ext <;> simp [scaleInput, unscaleInput, hs]

end CoordResNet

/-- Architecture-preserving trial-class equality for `CoordResNet d width outDim` with fixed
width `width` and residual block count `numBlocks` on `Fin d → ℝ` for `0 < s`. -/
theorem coordResNetScaledTrialClass_eq {d width outDim : ℕ} (c : Fin d → ℝ) {s : ℝ} (hs : 0 < s)
    (act : ℝ → ℝ) (numBlocks : ℕ) :
    {f : (Fin d → ℝ) → (Fin outDim → ℝ) |
      ∃ N : CoordResNet d width outDim,
        N.blocks.length = numBlocks ∧ f = fun x ↦ N.eval act (scaleCoord c s x)} =
    {f : (Fin d → ℝ) → (Fin outDim → ℝ) |
      ∃ N : CoordResNet d width outDim,
        N.blocks.length = numBlocks ∧ f = N.eval act} := by
  ext f
  constructor
  · rintro ⟨N, hlen, rfl⟩
    refine ⟨N.unscaleInput c s, by simpa using hlen, ?_⟩
    ext x
    rw [CoordResNet.eval_unscaleInput]
  · rintro ⟨N, hlen, rfl⟩
    refine ⟨N.scaleInput c s, by simpa using hlen, ?_⟩
    ext x
    rw [CoordResNet.eval_scaleInput_scaleCoord c hs.ne']

/-- Architecture-preserving trial-class equality for scalar Euclidean coordinate residual networks
`CoordResNet d width 1` with fixed width `width` and residual block count `numBlocks` for `0 < s`.
-/
theorem coordResNetEuclidScaledTrialClass_eq {d width : ℕ} (c : EuclideanSpace ℝ (Fin d))
    {s : ℝ} (hs : 0 < s) (act : ℝ → ℝ) (numBlocks : ℕ) :
    {f : EuclideanSpace ℝ (Fin d) → ℝ |
      ∃ N : CoordResNet d width 1,
        N.blocks.length = numBlocks ∧
          f = fun x ↦ N.evalEuclidScalar act (scaleCoordEuclid c s x)} =
    {f : EuclideanSpace ℝ (Fin d) → ℝ |
      ∃ N : CoordResNet d width 1,
        N.blocks.length = numBlocks ∧ f = N.evalEuclidScalar act} := by
  ext f
  constructor
  · rintro ⟨N, hlen, rfl⟩
    refine ⟨N.unscaleInput c.ofLp s, by simpa using hlen, ?_⟩
    ext x
    rw [CoordResNet.evalEuclidScalar_unscaleInput]
  · rintro ⟨N, hlen, rfl⟩
    refine ⟨N.scaleInput c.ofLp s, by simpa using hlen, ?_⟩
    ext x
    rw [CoordResNet.evalEuclidScalar_scaleInput_scaleCoordEuclid c hs.ne']

/-- Compensating first-layer initialization `⟨s • L₀.weight, L₀.bias⟩` multiplying base-network
first-layer weights by `s` while keeping the initial bias unchanged. -/
def compensateFirstLayer {d width : ℕ} (s : ℝ) (L₀ : NeuralNetwork.AffineLayer d width) :
    NeuralNetwork.AffineLayer d width :=
  ⟨s • L₀.weight, L₀.bias⟩

/-- Definitional expansion of `compensateFirstLayer`. -/
lemma compensateFirstLayer_def {d width : ℕ} (s : ℝ) (L₀ : NeuralNetwork.AffineLayer d width) :
    compensateFirstLayer s L₀ = ⟨s • L₀.weight, L₀.bias⟩ := by
  unfold compensateFirstLayer; rfl

@[simp, grind =]
lemma weight_compensateFirstLayer {d width : ℕ} (s : ℝ)
    (L₀ : NeuralNetwork.AffineLayer d width) :
    (compensateFirstLayer s L₀).weight = s • L₀.weight := by
  unfold compensateFirstLayer; rfl

@[simp, grind =]
lemma bias_compensateFirstLayer {d width : ℕ} (s : ℝ)
    (L₀ : NeuralNetwork.AffineLayer d width) :
    (compensateFirstLayer s L₀).bias = L₀.bias := by
  unfold compensateFirstLayer; rfl

/-- When the scaling center is `c = 0`, `compensateFirstLayer s L₀` coincides identically with
`scaleFirstLayer 0 s L₀`. -/
theorem compensateFirstLayer_eq_scaleFirstLayer_zero {d width : ℕ} (s : ℝ)
    (L₀ : NeuralNetwork.AffineLayer d width) :
    compensateFirstLayer s L₀ = scaleFirstLayer 0 s L₀ := by
  ext <;> simp

/-- Compensating-initialization preactivation invariance: for `s ≠ 0` and any physical
displacement `δx` from the center `c`, evaluating `compensateFirstLayer s L₀` at the scaled
coordinate `scaleCoord c s (c + δx) = s⁻¹ • δx` equals the unscaled preactivation `L₀.eval δx`. -/
@[simp, grind =]
theorem compensateFirstLayer_eval_scaleCoord {d width : ℕ} (c : Fin d → ℝ) {s : ℝ} (hs : s ≠ 0)
    (L₀ : NeuralNetwork.AffineLayer d width) (δx : Fin d → ℝ) :
    (compensateFirstLayer s L₀).eval (scaleCoord c s (c + δx)) = L₀.eval δx := by
  rw [NeuralNetwork.AffineLayer.eval_def, NeuralNetwork.AffineLayer.eval_def,
    weight_compensateFirstLayer, bias_compensateFirstLayer, scaleCoord_def, add_sub_cancel_left,
    Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hs, one_smul]

/-- Apply compensating first-layer weight scaling `compensateFirstLayer s` to a `CoordResNet`. -/
def CoordResNet.compensateInit {d width outDim : ℕ} (s : ℝ)
    (N : CoordResNet d width outDim) : CoordResNet d width outDim where
  firstLayer := compensateFirstLayer s N.firstLayer
  blocks := N.blocks
  lastLayer := N.lastLayer

/-- Full-network compensating-initialization invariance: for `s ≠ 0`, evaluating
`N.compensateInit s` at `scaleCoord c s (c + δx)` reproduces `N.eval act δx`. -/
@[simp, grind =]
theorem CoordResNet.compensateInit_eval_scaleCoord {d width outDim : ℕ} (c : Fin d → ℝ)
    {s : ℝ} (hs : s ≠ 0) (act : ℝ → ℝ) (N : CoordResNet d width outDim) (δx : Fin d → ℝ) :
    (N.compensateInit s).eval act (scaleCoord c s (c + δx)) = N.eval act δx := by
  rw [CoordResNet.eval_def, CoordResNet.eval_def]
  dsimp only [CoordResNet.compensateInit]
  rw [compensateFirstLayer_eval_scaleCoord c hs]

end EquivalenceAndInitialization

/-! ### Concrete Width-64 Three-Block `tanh` Benchmark Witness on `[-1, 1]` -/

section ConcreteWitness

private lemma tanh_pos_of_pos {u : ℝ} (hu : 0 < u) : 0 < Real.tanh u := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hu) (Real.cosh_pos u)

/-- Active width-64 residual block with identity weight matrices and zero biases. -/
private def identityResBlock64 : ResBlock 64 where
  layer1 := ⟨1, 0⟩
  layer2 := ⟨1, 0⟩

private lemma identityResBlock64_eval_apply (z : Fin 64 → ℝ) (i : Fin 64) :
    identityResBlock64.eval Real.tanh z i = z i + Real.tanh (Real.tanh (z i)) := by
  simp [identityResBlock64]

/-- Concrete width-64 three-block `CoordResNet 1 64 1` projecting coordinate `0` into channel `0`,
propagating through three active `tanh` residual blocks, and reading out channel `0`. -/
private def benchmarkResNet64 : CoordResNet 1 64 1 where
  firstLayer := ⟨Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0, 0⟩
  blocks := [identityResBlock64, identityResBlock64, identityResBlock64]
  lastLayer := ⟨Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0, 0⟩

private lemma benchmarkResNet64_firstLayer_eval (v : Fin 1 → ℝ) (i : Fin 64) :
    benchmarkResNet64.firstLayer.eval v i = if i = 0 then v 0 else 0 := by
  simp [benchmarkResNet64, Matrix.mulVec, dotProduct]

private lemma benchmarkResNet64_lastLayer_eval (z : Fin 64 → ℝ) :
    benchmarkResNet64.lastLayer.eval z 0 = z 0 := by
  simp [benchmarkResNet64, Matrix.mulVec, dotProduct]

private lemma isCompact_interval_fin1 :
    IsCompact {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (-1 : ℝ) 1} := by
  have heq :
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (-1 : ℝ) 1} =
        (fun t : ℝ ↦ WithLp.toLp 2 (Function.const (Fin 1) t)) '' Set.Icc (-1 : ℝ) 1 := by
    ext x
    constructor
    · intro hx
      refine ⟨x 0, hx, ?_⟩
      ext i
      fin_cases i
      rfl
    · rintro ⟨t, ht, rfl⟩
      exact ht
  rw [heq]
  have hcont : Continuous (fun t : ℝ ↦ WithLp.toLp 2 (Function.const (Fin 1) t)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id)
  exact isCompact_Icc.image hcont

private lemma continuous_gradient_of_contDiff {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ContDiff ℝ ⊤ ψ) : Continuous (∇ ψ) := by
  have hfd : Continuous (fderiv ℝ ψ) :=
    (hψ.of_le (le_top : (1 : WithTop ℕ∞) ≤ ⊤)).continuous_fderiv one_ne_zero
  have heq : ∇ ψ = fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
      (fderiv ℝ ψ x) := by
    ext x
    rfl
  rw [heq]
  exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous).comp hfd

/-- Concrete non-vacuity theorem instantiating the width-64, three-residual-block `Real.tanh`
architecture `CoordResNet 1 64 1` on the physical interval `Ω = [-1, 1] ⊂ EuclideanSpace ℝ (Fin 1)`
with interface energy parameter `κ = 1 / 1000`, scale `s = √(1 / 1000)`, center `c = 0`, and
double-well potential `F(φ) = (φ^2 - 1)^2 / 4`: there exist base and scaled networks `N₀, N_s`
of width `64` with `3` residual blocks that are smooth (`C^∞`), genuinely non-constant on
`[-1, 1]`, realize identical physical functions, satisfy compensating-initialization equivalence,
have Bochner-integrable Ginzburg–Landau energy densities on both `Ω` and `scaledDomain 0 s Ω`,
and obey the unit-gradient Ginzburg–Landau scaled-energy identity. -/
theorem exists_nonconstant_width64_threeBlock_vsEvnn_1d :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (-1 : ℝ) 1}
    let κ : ℝ := 1 / 1000
    let s : ℝ := Real.sqrt κ
    let F : ℝ → ℝ := fun u ↦ (u ^ 2 - 1) ^ 2 / 4
    ∃ (N₀ N_s : CoordResNet 1 64 1) (x₁ x₂ : EuclideanSpace ℝ (Fin 1)),
      N₀.blocks.length = 3 ∧
      N_s.blocks.length = 3 ∧
      ContDiff ℝ ⊤ (N₀.evalEuclidScalar Real.tanh) ∧
      ContDiff ℝ ⊤ (N_s.evalEuclidScalar Real.tanh) ∧
      x₁ ∈ Ω ∧ x₂ ∈ Ω ∧
      N₀.evalEuclidScalar Real.tanh x₁ ≠ N₀.evalEuclidScalar Real.tanh x₂ ∧
      (∀ x : EuclideanSpace ℝ (Fin 1),
        N_s.evalEuclidScalar Real.tanh (scaleCoordEuclid 0 s x) =
          N₀.evalEuclidScalar Real.tanh x) ∧
      (∀ x : EuclideanSpace ℝ (Fin 1),
        (N₀.compensateInit s).evalEuclidScalar Real.tanh (scaleCoordEuclid 0 s x) =
          N₀.evalEuclidScalar Real.tanh x) ∧
      IntegrableOn
        (fun x ↦ (κ / 2) *
          ‖∇ (fun y ↦ N_s.evalEuclidScalar Real.tanh (scaleCoordEuclid 0 s y)) x‖ ^ 2 +
          F (N_s.evalEuclidScalar Real.tanh (scaleCoordEuclid 0 s x))) Ω ∧
      IntegrableOn
        (fun xbar ↦ (1 / 2) * ‖∇ (N_s.evalEuclidScalar Real.tanh) xbar‖ ^ 2 +
          F (N_s.evalEuclidScalar Real.tanh xbar)) (scaledDomain 0 s Ω) ∧
      ginzburgLandauEnergy Ω κ F
          (fun x ↦ N_s.evalEuclidScalar Real.tanh (scaleCoordEuclid 0 s x)) =
        s * ∫ xbar in scaledDomain 0 s Ω,
          ((1 / 2) * ‖∇ (N_s.evalEuclidScalar Real.tanh) xbar‖ ^ 2 +
            F (N_s.evalEuclidScalar Real.tanh xbar)) := by
  intro Ω κ s F
  have hκ : 0 < κ := by positivity
  have hs : 0 < s := Real.sqrt_pos.mpr hκ
  let N₀ : CoordResNet 1 64 1 := benchmarkResNet64
  let N_s : CoordResNet 1 64 1 := N₀.scaleInput 0 s
  let x₁ : EuclideanSpace ℝ (Fin 1) := 0
  let x₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (Function.const (Fin 1) (1 : ℝ))
  refine ⟨N₀, N_s, x₁, x₂, rfl, rfl, N₀.contDiff_evalEuclidScalar_tanh,
    N_s.contDiff_evalEuclidScalar_tanh, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1
    norm_num
  · change (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1
    norm_num
  · have hx₁ : N₀.evalEuclidScalar Real.tanh x₁ = 0 := by
      have hz0 : N₀.firstLayer.eval x₁.ofLp = 0 := by
        ext i
        rw [benchmarkResNet64_firstLayer_eval]
        simp [x₁]
      have hb0 : identityResBlock64.eval Real.tanh 0 = 0 := by
        ext i
        rw [identityResBlock64_eval_apply]
        simp
      rw [CoordResNet.evalEuclidScalar_def, CoordResNet.eval_def]
      dsimp only [N₀]
      rw [hz0]
      change benchmarkResNet64.lastLayer.eval
        (NeuralNetwork.multidimAct Real.tanh
          (CoordResNet.evalBlocks Real.tanh
            [identityResBlock64, identityResBlock64, identityResBlock64] 0)) 0 = 0
      rw [CoordResNet.evalBlocks_cons, hb0, CoordResNet.evalBlocks_cons, hb0,
        CoordResNet.evalBlocks_cons, hb0, CoordResNet.evalBlocks_nil,
        benchmarkResNet64_lastLayer_eval, NeuralNetwork.multidimAct_apply, Pi.zero_apply,
        Real.tanh_zero]
    have hx₂ : 0 < N₀.evalEuclidScalar Real.tanh x₂ := by
      let z₀ := N₀.firstLayer.eval x₂.ofLp
      let z₁ := identityResBlock64.eval Real.tanh z₀
      let z₂ := identityResBlock64.eval Real.tanh z₁
      let z₃ := identityResBlock64.eval Real.tanh z₂
      have hz₀ : 0 < z₀ 0 := by
        dsimp only [z₀, N₀]
        rw [benchmarkResNet64_firstLayer_eval]
        simp [x₂]
      have hz₁ : 0 < z₁ 0 := by
        rw [show z₁ 0 = z₀ 0 + Real.tanh (Real.tanh (z₀ 0)) from identityResBlock64_eval_apply _ _]
        exact add_pos hz₀ (tanh_pos_of_pos (tanh_pos_of_pos hz₀))
      have hz₂ : 0 < z₂ 0 := by
        rw [show z₂ 0 = z₁ 0 + Real.tanh (Real.tanh (z₁ 0)) from identityResBlock64_eval_apply _ _]
        exact add_pos hz₁ (tanh_pos_of_pos (tanh_pos_of_pos hz₁))
      have hz₃ : 0 < z₃ 0 := by
        rw [show z₃ 0 = z₂ 0 + Real.tanh (Real.tanh (z₂ 0)) from identityResBlock64_eval_apply _ _]
        exact add_pos hz₂ (tanh_pos_of_pos (tanh_pos_of_pos hz₂))
      have hout : N₀.evalEuclidScalar Real.tanh x₂ = Real.tanh (z₃ 0) := by
        rw [CoordResNet.evalEuclidScalar_def, CoordResNet.eval_def]
        change benchmarkResNet64.lastLayer.eval (NeuralNetwork.multidimAct Real.tanh z₃) 0 =
          Real.tanh (z₃ 0)
        rw [benchmarkResNet64_lastLayer_eval, NeuralNetwork.multidimAct_apply]
      rw [hout]
      exact tanh_pos_of_pos hz₃
    linarith
  · intro x
    exact CoordResNet.evalEuclidScalar_scaleInput_scaleCoordEuclid 0 hs.ne' Real.tanh N₀ x
  · intro x
    have hcomp : N₀.compensateInit s = N_s := by
      ext <;> simp [CoordResNet.compensateInit, N_s, CoordResNet.scaleInput]
    rw [hcomp]
    exact CoordResNet.evalEuclidScalar_scaleInput_scaleCoordEuclid 0 hs.ne' Real.tanh N₀ x
  · have hcd : ContDiff ℝ ⊤ (fun y ↦ N_s.evalEuclidScalar Real.tanh (scaleCoordEuclid 0 s y)) :=
      N_s.contDiff_evalEuclidScalar_tanh.comp (contDiff_scaleCoordEuclid 0 s)
    have hcont : Continuous (fun x ↦ (κ / 2) *
        ‖∇ (fun y ↦ N_s.evalEuclidScalar Real.tanh (scaleCoordEuclid 0 s y)) x‖ ^ 2 +
        F (N_s.evalEuclidScalar Real.tanh (scaleCoordEuclid 0 s x))) := by
      have hgrad := continuous_gradient_of_contDiff hcd
      have hf := hcd.continuous
      fun_prop
    exact hcont.continuousOn.integrableOn_compact isCompact_interval_fin1
  · have hcd : ContDiff ℝ ⊤ (N_s.evalEuclidScalar Real.tanh) := N_s.contDiff_evalEuclidScalar_tanh
    have hcont : Continuous (fun xbar ↦ (1 / 2) * ‖∇ (N_s.evalEuclidScalar Real.tanh) xbar‖ ^ 2 +
        F (N_s.evalEuclidScalar Real.tanh xbar)) := by
      have hgrad := continuous_gradient_of_contDiff hcd
      have hf := hcd.continuous
      fun_prop
    have hcomp_dom : IsCompact (scaledDomain 0 s Ω) := by
      rw [scaledDomain_def]
      exact isCompact_interval_fin1.image (contDiff_scaleCoordEuclid 0 s (n := ⊤)).continuous
    exact hcont.continuousOn.integrableOn_compact hcomp_dom
  · have hdiff : Differentiable ℝ (N_s.evalEuclidScalar Real.tanh) :=
      N_s.contDiff_evalEuclidScalar_tanh.differentiable (by simp)
    simpa [s, pow_one] using
      ginzburgLandauEnergy_comp_scaleCoordEuclid_sqrt 0 Ω hκ F hdiff

end ConcreteWitness

end Papers.arxiv_2609_25489
