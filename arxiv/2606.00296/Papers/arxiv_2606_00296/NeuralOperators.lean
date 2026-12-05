module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Unique Subedi and Ambuj Tewari, "Is Zero-Shot Super-Resolution Possible in Operator Learning?",
arXiv:2606.00296 (v1), https://arxiv.org/abs/2606.00296. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.Approximation.BarronRidge
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.Holder
public import Papers.arxiv_2606_00296.Defs

/-!
# Neural Operator, Skip-Connection, and Fourier Neural Operator Definitions

This module defines the neural operator architectures and Fourier Neural Operator (FNO) kernels
studied in Section 6.2.2 of Unique Subedi and Ambuj Tewari, *"Is Zero-Shot Super-Resolution
Possible in Operator Learning?"* (`arXiv:2606.00296v1`), reusing `Real.relu` from
`PaperLib.Analysis.Approximation.BarronRidge`:

1. **Single-layer neural operators** (`Papers.arxiv_2606_00296.NeuralOperatorLayer`):
   bundles an integral kernel `k`, a bias `b`, Hölder constants `ck` and `cb`, square-integrability
   of `k(y, ·)`, uniform `α`-Hölder continuity of `y ↦ k(y, x)`, and measurability and
   `α`-Hölder continuity of `b`, together with pointwise evaluation
   `Papers.arxiv_2606_00296.NeuralOperatorLayer.eval`.
2. **Skip-connection neural operators** (`Papers.arxiv_2606_00296.SkipNeuralOperatorLayer` and
   `Papers.arxiv_2606_00296.multilayerSkipNeuralOperator`):
   extends `NeuralOperatorLayer` with a scalar skip weight `skipWeight` and defines single-layer
   and multilayer sequential evaluation.
3. **Fourier Neural Operator (FNO) kernels and Lipschitz constants**:
   `Papers.arxiv_2606_00296.fnoKernel`, `Papers.arxiv_2606_00296.fnoKernelReal`, and
   `Papers.arxiv_2606_00296.fnoLipschitzConst`.

## Main declarations

* `Papers.arxiv_2606_00296.NeuralOperatorLayer`,
  `Papers.arxiv_2606_00296.NeuralOperatorLayer.eval`,
  `Papers.arxiv_2606_00296.NeuralOperatorLayer.eval_eq`,
  `Papers.arxiv_2606_00296.NeuralOperatorLayer.eval_apply`
* `Papers.arxiv_2606_00296.SkipNeuralOperatorLayer`,
  `Papers.arxiv_2606_00296.SkipNeuralOperatorLayer.eval`,
  `Papers.arxiv_2606_00296.SkipNeuralOperatorLayer.eval_eq`,
  `Papers.arxiv_2606_00296.SkipNeuralOperatorLayer.eval_apply`
* `Papers.arxiv_2606_00296.multilayerSkipNeuralOperator`,
  `Papers.arxiv_2606_00296.multilayerSkipNeuralOperator_eq`,
  `Papers.arxiv_2606_00296.multilayerSkipNeuralOperator_nil`,
  `Papers.arxiv_2606_00296.multilayerSkipNeuralOperator_cons`
* `Papers.arxiv_2606_00296.fnoKernel`, `Papers.arxiv_2606_00296.fnoKernel_eq`,
  `Papers.arxiv_2606_00296.fnoKernelReal`, `Papers.arxiv_2606_00296.fnoKernelReal_eq`,
  `Papers.arxiv_2606_00296.fnoLipschitzConst`, `Papers.arxiv_2606_00296.fnoLipschitzConst_eq`

## Source correspondence

* Section 6.2.2 (`\label{prop:holder-NO}`, lines 587–645): `NeuralOperatorLayer`,
  `SkipNeuralOperatorLayer`, `multilayerSkipNeuralOperator`, `fnoKernel`, `fnoKernelReal`,
  `fnoLipschitzConst`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_00296

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal BigOperators

/-! ### 1. Single-Layer Neural Operators -/

/-- A single layer of a neural operator on `Y ⊆ ℝ^d` with Hölder exponent `α`, bundling an
integral kernel `k`, a bias function `b`, and their regularity bounds. -/
@[ext]
structure NeuralOperatorLayer (d : ℕ) (Y : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ≥0) where
  /-- Integral kernel `k(y, x)`. -/
  k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ
  /-- Bias function `b(y)`. -/
  b : EuclideanSpace ℝ (Fin d) → ℝ
  /-- Uniform Hölder constant of `y ↦ k(y, x)` on `Y`. -/
  ck : ℝ≥0
  /-- Hölder constant of `b` on `Y`. -/
  cb : ℝ≥0
  /-- Square-integrability of `k(y, ·)` on `Y` for every `y ∈ Y`. -/
  hk_L2 : ∀ y ∈ Y, MemLp (k y) 2 (volume.restrict Y)
  /-- Uniform `α`-Hölder continuity of `y ↦ k(y, x)` on `Y` for almost every `x ∈ Y`. -/
  hk_holder : ∀ᵐ x ∂(volume.restrict Y), HolderOnWith ck α (fun y ↦ k y x) Y
  /-- Almost-everywhere strong measurability of `b` on `Y`. -/
  hb_meas : AEStronglyMeasurable b (volume.restrict Y)
  /-- `α`-Hölder continuity of `b` on `Y`. -/
  hb_holder : HolderOnWith cb α b Y

/-- Pointwise evaluation of a `NeuralOperatorLayer` on an input function `v ∈ L²(Y)`. -/
noncomputable def NeuralOperatorLayer.eval {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ≥0}
    (layer : NeuralOperatorLayer d Y α)
    (v : MeasureTheory.Lp ℝ 2 (volume.restrict Y)) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  fun y ↦ Real.relu ((∫ x in Y, layer.k y x * v x) + layer.b y)

/-- Definitional equation for `NeuralOperatorLayer.eval`. -/
theorem NeuralOperatorLayer.eval_eq {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ≥0}
    (layer : NeuralOperatorLayer d Y α)
    (v : MeasureTheory.Lp ℝ 2 (volume.restrict Y)) :
    layer.eval v = fun y ↦ Real.relu ((∫ x in Y, layer.k y x * v x) + layer.b y) := rfl

/-- Coordinatewise evaluation of `NeuralOperatorLayer.eval`. -/
@[simp]
theorem NeuralOperatorLayer.eval_apply {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ≥0}
    (layer : NeuralOperatorLayer d Y α)
    (v : MeasureTheory.Lp ℝ 2 (volume.restrict Y))
    (y : EuclideanSpace ℝ (Fin d)) :
    layer.eval v y = Real.relu ((∫ x in Y, layer.k y x * v x) + layer.b y) := rfl

/-! ### 2. Skip-Connection Neural Operators -/

/-- A neural operator layer augmented with a scalar skip connection `A * v(y)`. -/
@[ext]
structure SkipNeuralOperatorLayer (d : ℕ) (Y : Set (EuclideanSpace ℝ (Fin d)))
    (α : ℝ≥0) : Type extends NeuralOperatorLayer d Y α where
  /-- Scalar weight `A` on the residual skip connection. -/
  skipWeight : ℝ

/-- Pointwise evaluation of a skip-connection neural operator layer on `v : ℝ^d → ℝ`. -/
noncomputable def SkipNeuralOperatorLayer.eval {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ≥0}
    (layer : SkipNeuralOperatorLayer d Y α)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  fun y ↦ Real.relu (layer.skipWeight * v y + (∫ x in Y, layer.k y x * v x) + layer.b y)

/-- Definitional equation for `SkipNeuralOperatorLayer.eval`. -/
theorem SkipNeuralOperatorLayer.eval_eq {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ≥0}
    (layer : SkipNeuralOperatorLayer d Y α)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    layer.eval v =
      fun y ↦ Real.relu (layer.skipWeight * v y + (∫ x in Y, layer.k y x * v x) + layer.b y) :=
  rfl

/-- Coordinatewise evaluation of `SkipNeuralOperatorLayer.eval`. -/
@[simp]
theorem SkipNeuralOperatorLayer.eval_apply {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ≥0}
    (layer : SkipNeuralOperatorLayer d Y α)
    (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    layer.eval v y =
      Real.relu (layer.skipWeight * v y + (∫ x in Y, layer.k y x * v x) + layer.b y) := rfl

/-- Sequential composition of a list of skip-connection neural operator layers on a pointwise
function `v : ℝ^d → ℝ`. -/
noncomputable def multilayerSkipNeuralOperator {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ≥0}
    (layers : List (SkipNeuralOperatorLayer d Y α))
    (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  layers.foldl (fun acc layer ↦ layer.eval acc) v

/-- Definitional equation for `multilayerSkipNeuralOperator`. -/
theorem multilayerSkipNeuralOperator_eq {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ≥0}
    (layers : List (SkipNeuralOperatorLayer d Y α))
    (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    multilayerSkipNeuralOperator layers v = layers.foldl (fun acc layer ↦ layer.eval acc) v :=
  rfl

/-- Empty-list evaluation of `multilayerSkipNeuralOperator`. -/
@[simp]
theorem multilayerSkipNeuralOperator_nil {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ≥0}
    (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    multilayerSkipNeuralOperator ([] : List (SkipNeuralOperatorLayer d Y α)) v = v :=
  rfl

/-- Cons-list evaluation of `multilayerSkipNeuralOperator`. -/
@[simp]
theorem multilayerSkipNeuralOperator_cons {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ≥0}
    (layer : SkipNeuralOperatorLayer d Y α)
    (layers : List (SkipNeuralOperatorLayer d Y α))
    (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    multilayerSkipNeuralOperator (layer :: layers) v =
      multilayerSkipNeuralOperator layers (layer.eval v) :=
  rfl

/-! ### 3. Fourier Neural Operator (FNO) Kernels -/

/-- Complex-valued truncated Fourier series kernel of a Fourier Neural Operator (FNO). -/
noncomputable def fnoKernel {d : ℕ} (modes : Finset (Fin d → ℤ))
    (weights : (Fin d → ℤ) → ℂ) (y x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ m ∈ modes, weights m *
    Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (m j : ℝ) * (y j - x j))

/-- Definitional equation for `fnoKernel`. -/
theorem fnoKernel_eq {d : ℕ} (modes : Finset (Fin d → ℤ))
    (weights : (Fin d → ℤ) → ℂ) (y x : EuclideanSpace ℝ (Fin d)) :
    fnoKernel modes weights y x =
      ∑ m ∈ modes, weights m *
        Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (m j : ℝ) * (y j - x j)) :=
  rfl

/-- Real-valued truncated Fourier series kernel of a Fourier Neural Operator (FNO), given by the
real part of `fnoKernel`. -/
noncomputable def fnoKernelReal {d : ℕ} (modes : Finset (Fin d → ℤ))
    (weights : (Fin d → ℤ) → ℂ) (y x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (fnoKernel modes weights y x).re

/-- Definitional equation for `fnoKernelReal`. -/
theorem fnoKernelReal_eq {d : ℕ} (modes : Finset (Fin d → ℤ))
    (weights : (Fin d → ℤ) → ℂ) (y x : EuclideanSpace ℝ (Fin d)) :
    fnoKernelReal modes weights y x = (fnoKernel modes weights y x).re := rfl

/-- Uniform spatial Lipschitz constant `2π ∑ m ∈ modes, ‖weights m‖ * ‖m‖₂` for the FNO
kernel. -/
noncomputable def fnoLipschitzConst {d : ℕ} (modes : Finset (Fin d → ℤ))
    (weights : (Fin d → ℤ) → ℂ) : ℝ≥0 :=
  ⟨2 * Real.pi *
    ∑ m ∈ modes, ‖weights m‖ * ‖(WithLp.equiv 2 (Fin d → ℝ)).symm (fun j ↦ (m j : ℝ))‖,
    by positivity⟩

/-- Definitional equation for `fnoLipschitzConst`. -/
theorem fnoLipschitzConst_eq {d : ℕ} (modes : Finset (Fin d → ℤ))
    (weights : (Fin d → ℤ) → ℂ) :
    (fnoLipschitzConst modes weights : ℝ) =
      2 * Real.pi *
        ∑ m ∈ modes, ‖weights m‖ * ‖(WithLp.equiv 2 (Fin d → ℝ)).symm (fun j ↦ (m j : ℝ))‖ :=
  rfl

end Papers.arxiv_2606_00296

end
