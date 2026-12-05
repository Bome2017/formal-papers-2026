module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsu Kokuvi Angélo Passah, Rodrigo C. de
   Lamare, Arsenia Chorti, "Channel Chart Location Privacy Based on Geo-Indistinguishability",
   arXiv:2606.03571 (v1), https://arxiv.org/abs/2606.03571v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.Analysis.Real.Sqrt

/-!
# Core Privacy Predicates and Channel Charting Encoder Definitions

Shared foundational definitions for the formalization of Passah, de Lamare, and Chorti,
*Channel Chart Location Privacy Based on Geo-Indistinguishability* (`arXiv:2606.03571v1`), under
standard Lean axioms:

1. **Privacy predicates and Gaussian baseline variance** (Sections II.B and IV):
   `gaussianDPVariance`, `SatisfiesMetricIndistinguishability`, `SatisfiesGI`, and `SatisfiesCLI`.
2. **Five-layer neural-network channel charting encoder** (Section VI.A.2, Table I
   `\label{table_encoder}`): coordinatewise ReLU `reluVec`, affine dense layers `denseLayer`,
   inference-time batch normalization `BatchNormLayer` / `batchNorm`, the 5-layer encoder with
   batch normalization `ChartEncoder5LayerBN`, its absorbed affine representation
   `ChartEncoder5Layer`, and the bridge `ChartEncoder5Layer.toANN` to `NeuralNetwork.ANN`.

## Main declarations

- `gaussianDPVariance`, `SatisfiesMetricIndistinguishability`, `SatisfiesGI`, `SatisfiesCLI`
- `reluVec`, `denseLayer`, `BatchNormLayer`, `BatchNormLayer.HasValidVar`, `batchNorm`
- `ChartEncoder5Layer`, `ChartEncoder5Layer.eval`, `ChartEncoder5Layer.toANN`
- `ChartEncoder5LayerBN`, `ChartEncoder5LayerBN.HasValidVar`, `ChartEncoder5LayerBN.evalBN`,
  `ChartEncoder5LayerBN.toChartEncoder5Layer`

## Source correspondence

Anchored to `main.tex` (`arXiv:2606.03571v1`):

- Section II.B (`\label{def_dp_}`, Eq. (8)): `gaussianDPVariance`.
- Section II.B (`\label{def_geo}`, Eq. (9)) and Section IV (`\label{def_CLI}`, Eq. (14)):
  `SatisfiesMetricIndistinguishability`, `SatisfiesGI`, `SatisfiesCLI`.
- Section VI.A.2 (Table I, and Eq. (1)): `reluVec`,
  `denseLayer`, `BatchNormLayer`, `batchNorm`, `ChartEncoder5Layer`, `ChartEncoder5LayerBN`,
  `ChartEncoder5Layer.toANN`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_03571

open MeasureTheory

/-! ### 1. Privacy Definitions and Gaussian DP Calibration -/

section PrivacyDefs

/-- Variance $\sigma_{\mathrm{dp}}^2 = \frac{2 \Delta^2 \ln(1.25 / \delta)}{\varepsilon^2}$ of
the Gaussian mechanism calibrated for $(\varepsilon, \delta)$-differential privacy under $\ell_2$
query sensitivity $\Delta$. -/
noncomputable def gaussianDPVariance (Δ ε δ : ℝ) : ℝ :=
  2 * Δ ^ 2 * Real.log (1.25 / δ) / ε ^ 2

/-- Definitional unfolding of `gaussianDPVariance`. -/
theorem gaussianDPVariance_def (Δ ε δ : ℝ) :
    gaussianDPVariance Δ ε δ = 2 * Δ ^ 2 * Real.log (1.25 / δ) / ε ^ 2 := by rfl

/-- Evaluation formula for `gaussianDPVariance`. -/
@[simp, grind =]
theorem gaussianDPVariance_apply (Δ ε δ : ℝ) :
    gaussianDPVariance Δ ε δ = 2 * Δ ^ 2 * Real.log (1.25 / δ) / ε ^ 2 := by rfl

/-- A randomized mechanism $M : Z \to \mathrm{Measure}\,Z$ satisfies
$\varepsilon$-metric indistinguishability with respect to $d : Z \times Z \to \mathbb{R}$ if every
$M(z)$ is a probability measure and $\Pr[M(z) \in S] \le e^{\varepsilon d(z, z')} \Pr[M(z') \in S]$
for all $z, z' \in Z$ and all measurable sets $S \subseteq Z$. -/
def SatisfiesMetricIndistinguishability {Z : Type*} [MeasurableSpace Z]
    (d : Z → Z → ℝ) (M : Z → Measure Z) (ε : ℝ) : Prop :=
  (∀ z, IsProbabilityMeasure (M z)) ∧
    ∀ z z' : Z, ∀ S : Set Z, MeasurableSet S →
      (M z).real S ≤ Real.exp (ε * d z z') * (M z').real S

/-- Definitional unfolding of `SatisfiesMetricIndistinguishability`. -/
theorem satisfiesMetricIndistinguishability_def {Z : Type*} [MeasurableSpace Z]
    (d : Z → Z → ℝ) (M : Z → Measure Z) (ε : ℝ) :
    SatisfiesMetricIndistinguishability d M ε =
      ((∀ z, IsProbabilityMeasure (M z)) ∧
        ∀ z z' : Z, ∀ S : Set Z, MeasurableSet S →
          (M z).real S ≤ Real.exp (ε * d z z') * (M z').real S) := by rfl

/-- Characterization of `SatisfiesMetricIndistinguishability`. -/
@[simp, grind =]
theorem satisfiesMetricIndistinguishability_iff {Z : Type*} [MeasurableSpace Z]
    (d : Z → Z → ℝ) (M : Z → Measure Z) (ε : ℝ) :
    SatisfiesMetricIndistinguishability d M ε ↔
      (∀ z, IsProbabilityMeasure (M z)) ∧
        ∀ z z' : Z, ∀ S : Set Z, MeasurableSet S →
          (M z).real S ≤ Real.exp (ε * d z z') * (M z').real S := by rfl

/-- A randomized mechanism $M : Z \to \mathrm{Measure}\,Z$ on a pseudometric space satisfies
$\varepsilon$-geo-indistinguishability if it satisfies $\varepsilon$-metric indistinguishability
with respect to the metric `dist`. -/
def SatisfiesGI {Z : Type*} [MeasurableSpace Z] [PseudoMetricSpace Z]
    (M : Z → Measure Z) (ε : ℝ) : Prop :=
  SatisfiesMetricIndistinguishability dist M ε

/-- Definitional unfolding of `SatisfiesGI`. -/
theorem satisfiesGI_def {Z : Type*} [MeasurableSpace Z] [PseudoMetricSpace Z]
    (M : Z → Measure Z) (ε : ℝ) :
    SatisfiesGI M ε = SatisfiesMetricIndistinguishability dist M ε := by rfl

/-- Characterization of `SatisfiesGI`. -/
@[simp, grind =]
theorem satisfiesGI_iff {Z : Type*} [MeasurableSpace Z] [PseudoMetricSpace Z]
    (M : Z → Measure Z) (ε : ℝ) :
    SatisfiesGI M ε ↔ SatisfiesMetricIndistinguishability dist M ε := by rfl

/-- A randomized mechanism $M : Z \to \mathrm{Measure}\,Z$ satisfies
$\varepsilon$-chart location indistinguishability with respect to a chart dissimilarity $d_c$ if
it satisfies $\varepsilon$-metric indistinguishability with respect to $d_c$. -/
def SatisfiesCLI {Z : Type*} [MeasurableSpace Z]
    (dc : Z → Z → ℝ) (M : Z → Measure Z) (ε : ℝ) : Prop :=
  SatisfiesMetricIndistinguishability dc M ε

/-- Definitional unfolding of `SatisfiesCLI`. -/
theorem satisfiesCLI_def {Z : Type*} [MeasurableSpace Z]
    (dc : Z → Z → ℝ) (M : Z → Measure Z) (ε : ℝ) :
    SatisfiesCLI dc M ε = SatisfiesMetricIndistinguishability dc M ε := by rfl

/-- Characterization of `SatisfiesCLI`. -/
@[simp, grind =]
theorem satisfiesCLI_iff {Z : Type*} [MeasurableSpace Z]
    (dc : Z → Z → ℝ) (M : Z → Measure Z) (ε : ℝ) :
    SatisfiesCLI dc M ε ↔ SatisfiesMetricIndistinguishability dc M ε := by rfl

end PrivacyDefs

/-! ### 2. Neural Network Layers, Batch Normalization, and Chart Encoders -/

section EncoderDefs

/-- Coordinatewise rectified linear unit (ReLU) activation $\mathbf{x} \mapsto
(\max(0, x_i))_i$ on $\mathbb{R}^d$. -/
noncomputable def reluVec {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ max 0 (x i)

/-- Definitional unfolding of `reluVec`. -/
theorem reluVec_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    reluVec x = WithLp.toLp 2 fun i ↦ max 0 (x i) := by rfl

/-- Coordinate evaluation of `reluVec`. -/
@[simp, grind =]
theorem reluVec_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    reluVec x i = max 0 (x i) := by rfl

/-- Fully connected affine dense layer $\mathbf{x} \mapsto \mathbf{W}\mathbf{x} + \mathbf{b}$
from $\mathbb{R}^{d_{\mathrm{in}}}$ to $\mathbb{R}^{d_{\mathrm{out}}}$. -/
noncomputable def denseLayer {dIn dOut : ℕ} (W : Matrix (Fin dOut) (Fin dIn) ℝ)
    (b : EuclideanSpace ℝ (Fin dOut)) (x : EuclideanSpace ℝ (Fin dIn)) :
    EuclideanSpace ℝ (Fin dOut) :=
  W.toEuclideanLin x + b

/-- Definitional unfolding of `denseLayer`. -/
theorem denseLayer_def {dIn dOut : ℕ} (W : Matrix (Fin dOut) (Fin dIn) ℝ)
    (b : EuclideanSpace ℝ (Fin dOut)) (x : EuclideanSpace ℝ (Fin dIn)) :
    denseLayer W b x = W.toEuclideanLin x + b := by rfl

/-- Coordinate evaluation of `denseLayer` in simp-normal form. -/
@[simp, grind =]
theorem denseLayer_apply {dIn dOut : ℕ} (W : Matrix (Fin dOut) (Fin dIn) ℝ)
    (b : EuclideanSpace ℝ (Fin dOut)) (x : EuclideanSpace ℝ (Fin dIn)) (i : Fin dOut) :
    denseLayer W b x i = (Matrix.toLin' W x.ofLp) i + b i := by rfl

/-- Inference-time batch normalization layer on $\mathbb{R}^d$, storing scale $\gamma$, shift
$\beta$, running mean $\mu$, running variance $\sigma^2$, and numerical stabilizer $\varepsilon$.
-/
@[ext]
structure BatchNormLayer (d : ℕ) where
  /-- Per-channel learnable scale vector $\gamma \in \mathbb{R}^d$. -/
  gamma : EuclideanSpace ℝ (Fin d)
  /-- Per-channel learnable shift vector $\beta \in \mathbb{R}^d$. -/
  beta : EuclideanSpace ℝ (Fin d)
  /-- Running batch mean vector $\mu \in \mathbb{R}^d$. -/
  mean : EuclideanSpace ℝ (Fin d)
  /-- Running batch variance vector $\sigma^2 \in \mathbb{R}^d$. -/
  var : EuclideanSpace ℝ (Fin d)
  /-- Positive smoothing constant $\varepsilon > 0$ added inside $\sqrt{\sigma^2 + \varepsilon}$. -/
  eps : ℝ

namespace BatchNormLayer

/-- Positivity condition for batch normalization variances: every running variance coordinate is
nonnegative and the stabilizer $\varepsilon$ is strictly positive. -/
def HasValidVar {d : ℕ} (L : BatchNormLayer d) : Prop :=
  (∀ i : Fin d, 0 ≤ L.var i) ∧ 0 < L.eps

/-- Definitional unfolding of `BatchNormLayer.HasValidVar`. -/
theorem hasValidVar_def {d : ℕ} (L : BatchNormLayer d) :
    L.HasValidVar = ((∀ i : Fin d, 0 ≤ L.var i) ∧ 0 < L.eps) := by rfl

/-- Characterization of `BatchNormLayer.HasValidVar`. -/
@[simp, grind =]
theorem hasValidVar_iff {d : ℕ} (L : BatchNormLayer d) :
    L.HasValidVar ↔ (∀ i : Fin d, 0 ≤ L.var i) ∧ 0 < L.eps := by rfl

/-- Under `HasValidVar`, every denominator variance term $\sigma_i^2 + \varepsilon$ is strictly
positive. -/
theorem var_add_eps_pos {d : ℕ} {L : BatchNormLayer d} (hL : L.HasValidVar) (i : Fin d) :
    0 < L.var i + L.eps :=
  add_pos_of_nonneg_of_pos (hL.1 i) hL.2

/-- Weight matrix obtained by absorbing inference-time batch normalization `L` into a preceding
dense layer weight matrix `W`. -/
noncomputable def absorbWeight {dIn dOut : ℕ} (L : BatchNormLayer dOut)
    (W : Matrix (Fin dOut) (Fin dIn) ℝ) : Matrix (Fin dOut) (Fin dIn) ℝ :=
  Matrix.of fun i j ↦ (L.gamma i / √(L.var i + L.eps)) * W i j

/-- Definitional unfolding of `BatchNormLayer.absorbWeight`. -/
theorem absorbWeight_def {dIn dOut : ℕ} (L : BatchNormLayer dOut)
    (W : Matrix (Fin dOut) (Fin dIn) ℝ) :
    L.absorbWeight W = Matrix.of fun i j ↦ (L.gamma i / √(L.var i + L.eps)) * W i j := by rfl

/-- Entrywise evaluation of `BatchNormLayer.absorbWeight`. -/
@[simp, grind =]
theorem absorbWeight_apply {dIn dOut : ℕ} (L : BatchNormLayer dOut)
    (W : Matrix (Fin dOut) (Fin dIn) ℝ) (i : Fin dOut) (j : Fin dIn) :
    L.absorbWeight W i j = (L.gamma i / √(L.var i + L.eps)) * W i j := by rfl

/-- Bias vector obtained by absorbing inference-time batch normalization `L` into a preceding
dense layer bias `b`. -/
noncomputable def absorbBias {dOut : ℕ} (L : BatchNormLayer dOut)
    (b : EuclideanSpace ℝ (Fin dOut)) : EuclideanSpace ℝ (Fin dOut) :=
  WithLp.toLp 2 fun i ↦ (L.gamma i / √(L.var i + L.eps)) * (b i - L.mean i) + L.beta i

/-- Definitional unfolding of `BatchNormLayer.absorbBias`. -/
theorem absorbBias_def {dOut : ℕ} (L : BatchNormLayer dOut)
    (b : EuclideanSpace ℝ (Fin dOut)) :
    L.absorbBias b =
      WithLp.toLp 2 fun i ↦ (L.gamma i / √(L.var i + L.eps)) * (b i - L.mean i) + L.beta i := by
  rfl

/-- Coordinate evaluation of `BatchNormLayer.absorbBias`. -/
@[simp, grind =]
theorem absorbBias_apply {dOut : ℕ} (L : BatchNormLayer dOut)
    (b : EuclideanSpace ℝ (Fin dOut)) (i : Fin dOut) :
    L.absorbBias b i = (L.gamma i / √(L.var i + L.eps)) * (b i - L.mean i) + L.beta i := by rfl

end BatchNormLayer

/-- Inference-time batch normalization map
$\mathbf{x} \mapsto \bigl(\gamma_i \frac{x_i - \mu_i}{\sqrt{\sigma_i^2 + \varepsilon}} +
\beta_i\bigr)_i$ on $\mathbb{R}^d$. -/
noncomputable def batchNorm {d : ℕ} (L : BatchNormLayer d) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ L.gamma i * ((x i - L.mean i) / √(L.var i + L.eps)) + L.beta i

/-- Definitional unfolding of `batchNorm`. -/
theorem batchNorm_def {d : ℕ} (L : BatchNormLayer d) (x : EuclideanSpace ℝ (Fin d)) :
    batchNorm L x =
      WithLp.toLp 2 fun i ↦ L.gamma i * ((x i - L.mean i) / √(L.var i + L.eps)) + L.beta i := by
  rfl

/-- Coordinate evaluation of `batchNorm`. -/
@[simp, grind =]
theorem batchNorm_apply {d : ℕ} (L : BatchNormLayer d) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) :
    batchNorm L x i = L.gamma i * ((x i - L.mean i) / √(L.var i + L.eps)) + L.beta i := by rfl

/-- Five-layer feedforward neural network channel charting encoder
$d_{\mathrm{in}} \to 256 \to 128 \to 64 \to 32 \to d_{\mathrm{out}}$ with ReLU activations
following layers 1–4 and a linear projection on layer 5. -/
@[ext]
structure ChartEncoder5Layer (inputDim outputDim : ℕ) where
  /-- Layer 1 weight matrix ($d_{\mathrm{in}} \to 256$). -/
  w1 : Matrix (Fin 256) (Fin inputDim) ℝ
  /-- Layer 1 bias vector ($\mathbb{R}^{256}$). -/
  b1 : EuclideanSpace ℝ (Fin 256)
  /-- Layer 2 weight matrix ($256 \to 128$). -/
  w2 : Matrix (Fin 128) (Fin 256) ℝ
  /-- Layer 2 bias vector ($\mathbb{R}^{128}$). -/
  b2 : EuclideanSpace ℝ (Fin 128)
  /-- Layer 3 weight matrix ($128 \to 64$). -/
  w3 : Matrix (Fin 64) (Fin 128) ℝ
  /-- Layer 3 bias vector ($\mathbb{R}^{64}$). -/
  b3 : EuclideanSpace ℝ (Fin 64)
  /-- Layer 4 weight matrix ($64 \to 32$). -/
  w4 : Matrix (Fin 32) (Fin 64) ℝ
  /-- Layer 4 bias vector ($\mathbb{R}^{32}$). -/
  b4 : EuclideanSpace ℝ (Fin 32)
  /-- Layer 5 linear output projection matrix ($32 \to d_{\mathrm{out}}$). -/
  w5 : Matrix (Fin outputDim) (Fin 32) ℝ
  /-- Layer 5 bias vector ($\mathbb{R}^{d_{\mathrm{out}}}$). -/
  b5 : EuclideanSpace ℝ (Fin outputDim)

namespace ChartEncoder5Layer

/-- Forward pass of the five-layer channel charting encoder $\phi_\theta :
\mathbb{R}^{d_{\mathrm{in}}} \to \mathbb{R}^{d_{\mathrm{out}}}$. -/
noncomputable def eval {inputDim outputDim : ℕ} (enc : ChartEncoder5Layer inputDim outputDim)
    (x : EuclideanSpace ℝ (Fin inputDim)) : EuclideanSpace ℝ (Fin outputDim) :=
  let h1 := reluVec (denseLayer enc.w1 enc.b1 x)
  let h2 := reluVec (denseLayer enc.w2 enc.b2 h1)
  let h3 := reluVec (denseLayer enc.w3 enc.b3 h2)
  let h4 := reluVec (denseLayer enc.w4 enc.b4 h3)
  denseLayer enc.w5 enc.b5 h4

/-- Definitional unfolding of `ChartEncoder5Layer.eval`. -/
theorem eval_def {inputDim outputDim : ℕ} (enc : ChartEncoder5Layer inputDim outputDim)
    (x : EuclideanSpace ℝ (Fin inputDim)) :
    enc.eval x =
      denseLayer enc.w5 enc.b5
        (reluVec (denseLayer enc.w4 enc.b4
          (reluVec (denseLayer enc.w3 enc.b3
            (reluVec (denseLayer enc.w2 enc.b2
              (reluVec (denseLayer enc.w1 enc.b1 x)))))))) := by rfl

/-- Coordinate evaluation of `ChartEncoder5Layer.eval` in simp-normal form. -/
@[simp, grind =]
theorem eval_apply {inputDim outputDim : ℕ} (enc : ChartEncoder5Layer inputDim outputDim)
    (x : EuclideanSpace ℝ (Fin inputDim)) (i : Fin outputDim) :
    enc.eval x i =
      (Matrix.toLin' enc.w5
        (reluVec (denseLayer enc.w4 enc.b4
          (reluVec (denseLayer enc.w3 enc.b3
            (reluVec (denseLayer enc.w2 enc.b2
              (reluVec (denseLayer enc.w1 enc.b1 x)))))))).ofLp) i + enc.b5 i := by rfl

/-- Canonical conversion of `ChartEncoder5Layer` to `NeuralNetwork.ANN` with layer widths
`[inputDim, 256, 128, 64, 32, outputDim]`. -/
noncomputable def toANN {inputDim outputDim : ℕ} (enc : ChartEncoder5Layer inputDim outputDim) :
    NeuralNetwork.ANN :=
  ⟨inputDim, outputDim,
    NeuralNetwork.ANNChain.cons ⟨enc.w1, enc.b1.ofLp⟩
      (NeuralNetwork.ANNChain.cons ⟨enc.w2, enc.b2.ofLp⟩
        (NeuralNetwork.ANNChain.cons ⟨enc.w3, enc.b3.ofLp⟩
          (NeuralNetwork.ANNChain.cons ⟨enc.w4, enc.b4.ofLp⟩
            (NeuralNetwork.ANNChain.single ⟨enc.w5, enc.b5.ofLp⟩))))⟩

/-- Definitional unfolding of `ChartEncoder5Layer.toANN`. -/
theorem toANN_def {inputDim outputDim : ℕ} (enc : ChartEncoder5Layer inputDim outputDim) :
    enc.toANN =
      ⟨inputDim, outputDim,
        NeuralNetwork.ANNChain.cons ⟨enc.w1, enc.b1.ofLp⟩
          (NeuralNetwork.ANNChain.cons ⟨enc.w2, enc.b2.ofLp⟩
            (NeuralNetwork.ANNChain.cons ⟨enc.w3, enc.b3.ofLp⟩
              (NeuralNetwork.ANNChain.cons ⟨enc.w4, enc.b4.ofLp⟩
                (NeuralNetwork.ANNChain.single ⟨enc.w5, enc.b5.ofLp⟩))))⟩ := by
  rfl

/-- Input dimension of `enc.toANN` equals `inputDim`. -/
@[simp, grind =]
theorem inDim_toANN {inputDim outputDim : ℕ} (enc : ChartEncoder5Layer inputDim outputDim) :
    enc.toANN.inDim = inputDim := by rfl

/-- Output dimension of `enc.toANN` equals `outputDim`. -/
@[simp, grind =]
theorem outDim_toANN {inputDim outputDim : ℕ} (enc : ChartEncoder5Layer inputDim outputDim) :
    enc.toANN.outDim = outputDim := by rfl

/-- Layer count (depth) of `enc.toANN` equals `5`. -/
@[simp, grind =]
theorem length_toANN {inputDim outputDim : ℕ} (enc : ChartEncoder5Layer inputDim outputDim) :
    enc.toANN.length = 5 := by rfl

/-- Dimension tuple of `enc.toANN` equals `[inputDim, 256, 128, 64, 32, outputDim]`. -/
@[simp, grind =]
theorem dims_toANN {inputDim outputDim : ℕ} (enc : ChartEncoder5Layer inputDim outputDim) :
    enc.toANN.dims = [inputDim, 256, 128, 64, 32, outputDim] := by rfl

/-- Whenever `0 < inputDim` and `0 < outputDim`, `enc.toANN` has strictly positive dimensions. -/
theorem hasPosDims_toANN {inputDim outputDim : ℕ} (enc : ChartEncoder5Layer inputDim outputDim)
    (hin : 0 < inputDim) (hout : 0 < outputDim) :
    enc.toANN.HasPosDims := by
  rw [NeuralNetwork.ANN.hasPosDims_def, dims_toANN]
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

end ChartEncoder5Layer

/-- Five-layer channel charting encoder `d_in → 256 → 128 → 64 → 32 → d_out` matching Table I
and Fig. 4: each of layers 1–4 applies a dense layer
followed by batch normalization and ReLU activation, and layer 5 is a linear output projection
without batch normalization or activation. -/
@[ext]
structure ChartEncoder5LayerBN (inputDim outputDim : ℕ) where
  /-- Layer 1 weight matrix ($d_{\mathrm{in}} \to 256$). -/
  w1 : Matrix (Fin 256) (Fin inputDim) ℝ
  /-- Layer 1 bias vector ($\mathbb{R}^{256}$). -/
  b1 : EuclideanSpace ℝ (Fin 256)
  /-- Layer 1 batch normalization parameters ($\mathbb{R}^{256}$). -/
  bn1 : BatchNormLayer 256
  /-- Layer 2 weight matrix ($256 \to 128$). -/
  w2 : Matrix (Fin 128) (Fin 256) ℝ
  /-- Layer 2 bias vector ($\mathbb{R}^{128}$). -/
  b2 : EuclideanSpace ℝ (Fin 128)
  /-- Layer 2 batch normalization parameters ($\mathbb{R}^{128}$). -/
  bn2 : BatchNormLayer 128
  /-- Layer 3 weight matrix ($128 \to 64$). -/
  w3 : Matrix (Fin 64) (Fin 128) ℝ
  /-- Layer 3 bias vector ($\mathbb{R}^{64}$). -/
  b3 : EuclideanSpace ℝ (Fin 64)
  /-- Layer 3 batch normalization parameters ($\mathbb{R}^{64}$). -/
  bn3 : BatchNormLayer 64
  /-- Layer 4 weight matrix ($64 \to 32$). -/
  w4 : Matrix (Fin 32) (Fin 64) ℝ
  /-- Layer 4 bias vector ($\mathbb{R}^{32}$). -/
  b4 : EuclideanSpace ℝ (Fin 32)
  /-- Layer 4 batch normalization parameters ($\mathbb{R}^{32}$). -/
  bn4 : BatchNormLayer 32
  /-- Layer 5 linear output projection matrix ($32 \to d_{\mathrm{out}}$). -/
  w5 : Matrix (Fin outputDim) (Fin 32) ℝ
  /-- Layer 5 bias vector ($\mathbb{R}^{d_{\mathrm{out}}}$). -/
  b5 : EuclideanSpace ℝ (Fin outputDim)

namespace ChartEncoder5LayerBN

/-- Positivity condition for all four hidden batch normalization layers of `ChartEncoder5LayerBN`.
-/
def HasValidVar {inputDim outputDim : ℕ} (enc : ChartEncoder5LayerBN inputDim outputDim) : Prop :=
  enc.bn1.HasValidVar ∧ enc.bn2.HasValidVar ∧ enc.bn3.HasValidVar ∧ enc.bn4.HasValidVar

/-- Definitional unfolding of `ChartEncoder5LayerBN.HasValidVar`. -/
theorem hasValidVar_def {inputDim outputDim : ℕ}
    (enc : ChartEncoder5LayerBN inputDim outputDim) :
    enc.HasValidVar =
      (enc.bn1.HasValidVar ∧ enc.bn2.HasValidVar ∧ enc.bn3.HasValidVar ∧ enc.bn4.HasValidVar) := by
  rfl

/-- Characterization of `ChartEncoder5LayerBN.HasValidVar`. -/
@[simp, grind =]
theorem hasValidVar_iff {inputDim outputDim : ℕ}
    (enc : ChartEncoder5LayerBN inputDim outputDim) :
    enc.HasValidVar ↔
      enc.bn1.HasValidVar ∧ enc.bn2.HasValidVar ∧ enc.bn3.HasValidVar ∧ enc.bn4.HasValidVar := by
  rfl

/-- Forward pass of `ChartEncoder5LayerBN` applying `Dense → BatchNorm → ReLU` on layers 1–4 and a
linear `Dense` projection on layer 5. -/
noncomputable def evalBN {inputDim outputDim : ℕ} (enc : ChartEncoder5LayerBN inputDim outputDim)
    (x : EuclideanSpace ℝ (Fin inputDim)) : EuclideanSpace ℝ (Fin outputDim) :=
  let h1 := reluVec (batchNorm enc.bn1 (denseLayer enc.w1 enc.b1 x))
  let h2 := reluVec (batchNorm enc.bn2 (denseLayer enc.w2 enc.b2 h1))
  let h3 := reluVec (batchNorm enc.bn3 (denseLayer enc.w3 enc.b3 h2))
  let h4 := reluVec (batchNorm enc.bn4 (denseLayer enc.w4 enc.b4 h3))
  denseLayer enc.w5 enc.b5 h4

/-- Definitional unfolding of `ChartEncoder5LayerBN.evalBN`. -/
theorem evalBN_def {inputDim outputDim : ℕ} (enc : ChartEncoder5LayerBN inputDim outputDim)
    (x : EuclideanSpace ℝ (Fin inputDim)) :
    enc.evalBN x =
      denseLayer enc.w5 enc.b5
        (reluVec (batchNorm enc.bn4 (denseLayer enc.w4 enc.b4
          (reluVec (batchNorm enc.bn3 (denseLayer enc.w3 enc.b3
            (reluVec (batchNorm enc.bn2 (denseLayer enc.w2 enc.b2
              (reluVec (batchNorm enc.bn1 (denseLayer enc.w1 enc.b1 x)))))))))))) := by
  rfl

/-- Coordinate evaluation of `ChartEncoder5LayerBN.evalBN`. -/
@[simp, grind =]
theorem evalBN_apply {inputDim outputDim : ℕ} (enc : ChartEncoder5LayerBN inputDim outputDim)
    (x : EuclideanSpace ℝ (Fin inputDim)) (i : Fin outputDim) :
    enc.evalBN x i =
      (Matrix.toLin' enc.w5
        (reluVec (batchNorm enc.bn4 (denseLayer enc.w4 enc.b4
          (reluVec (batchNorm enc.bn3 (denseLayer enc.w3 enc.b3
            (reluVec (batchNorm enc.bn2 (denseLayer enc.w2 enc.b2
              (reluVec (batchNorm enc.bn1 (denseLayer enc.w1 enc.b1 x)))))))))))).ofLp) i +
        enc.b5 i := by
  rfl

/-- Absorbs the inference-time batch normalization layers `bn1..bn4` into the affine weights and
biases of a `ChartEncoder5Layer`. -/
noncomputable def toChartEncoder5Layer {inputDim outputDim : ℕ}
    (enc : ChartEncoder5LayerBN inputDim outputDim) : ChartEncoder5Layer inputDim outputDim where
  w1 := enc.bn1.absorbWeight enc.w1
  b1 := enc.bn1.absorbBias enc.b1
  w2 := enc.bn2.absorbWeight enc.w2
  b2 := enc.bn2.absorbBias enc.b2
  w3 := enc.bn3.absorbWeight enc.w3
  b3 := enc.bn3.absorbBias enc.b3
  w4 := enc.bn4.absorbWeight enc.w4
  b4 := enc.bn4.absorbBias enc.b4
  w5 := enc.w5
  b5 := enc.b5

/-- Definitional unfolding of `ChartEncoder5LayerBN.toChartEncoder5Layer`. -/
theorem toChartEncoder5Layer_def {inputDim outputDim : ℕ}
    (enc : ChartEncoder5LayerBN inputDim outputDim) :
    enc.toChartEncoder5Layer =
      ⟨enc.bn1.absorbWeight enc.w1, enc.bn1.absorbBias enc.b1,
        enc.bn2.absorbWeight enc.w2, enc.bn2.absorbBias enc.b2,
        enc.bn3.absorbWeight enc.w3, enc.bn3.absorbBias enc.b3,
        enc.bn4.absorbWeight enc.w4, enc.bn4.absorbBias enc.b4,
        enc.w5, enc.b5⟩ := by
  rfl

@[simp, grind =]
theorem w1_toChartEncoder5Layer {inputDim outputDim : ℕ}
    (enc : ChartEncoder5LayerBN inputDim outputDim) :
    enc.toChartEncoder5Layer.w1 = enc.bn1.absorbWeight enc.w1 := by rfl

@[simp, grind =]
theorem b1_toChartEncoder5Layer {inputDim outputDim : ℕ}
    (enc : ChartEncoder5LayerBN inputDim outputDim) :
    enc.toChartEncoder5Layer.b1 = enc.bn1.absorbBias enc.b1 := by rfl

@[simp, grind =]
theorem w2_toChartEncoder5Layer {inputDim outputDim : ℕ}
    (enc : ChartEncoder5LayerBN inputDim outputDim) :
    enc.toChartEncoder5Layer.w2 = enc.bn2.absorbWeight enc.w2 := by rfl

@[simp, grind =]
theorem b2_toChartEncoder5Layer {inputDim outputDim : ℕ}
    (enc : ChartEncoder5LayerBN inputDim outputDim) :
    enc.toChartEncoder5Layer.b2 = enc.bn2.absorbBias enc.b2 := by rfl

@[simp, grind =]
theorem w3_toChartEncoder5Layer {inputDim outputDim : ℕ}
    (enc : ChartEncoder5LayerBN inputDim outputDim) :
    enc.toChartEncoder5Layer.w3 = enc.bn3.absorbWeight enc.w3 := by rfl

@[simp, grind =]
theorem b3_toChartEncoder5Layer {inputDim outputDim : ℕ}
    (enc : ChartEncoder5LayerBN inputDim outputDim) :
    enc.toChartEncoder5Layer.b3 = enc.bn3.absorbBias enc.b3 := by rfl

@[simp, grind =]
theorem w4_toChartEncoder5Layer {inputDim outputDim : ℕ}
    (enc : ChartEncoder5LayerBN inputDim outputDim) :
    enc.toChartEncoder5Layer.w4 = enc.bn4.absorbWeight enc.w4 := by rfl

@[simp, grind =]
theorem b4_toChartEncoder5Layer {inputDim outputDim : ℕ}
    (enc : ChartEncoder5LayerBN inputDim outputDim) :
    enc.toChartEncoder5Layer.b4 = enc.bn4.absorbBias enc.b4 := by rfl

@[simp, grind =]
theorem w5_toChartEncoder5Layer {inputDim outputDim : ℕ}
    (enc : ChartEncoder5LayerBN inputDim outputDim) :
    enc.toChartEncoder5Layer.w5 = enc.w5 := by rfl

@[simp, grind =]
theorem b5_toChartEncoder5Layer {inputDim outputDim : ℕ}
    (enc : ChartEncoder5LayerBN inputDim outputDim) :
    enc.toChartEncoder5Layer.b5 = enc.b5 := by rfl

end ChartEncoder5LayerBN

end EncoderDefs

end Papers.arxiv_2606_03571
