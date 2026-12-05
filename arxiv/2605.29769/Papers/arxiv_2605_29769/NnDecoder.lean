module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lihong Feng, Ali Hassan, Shuwen Sun,
   "Surrogate modeling for convection-dominated parametric problems based on error learning",
   arXiv:2605.29769, https://arxiv.org/abs/2605.29769. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.RelativeL2Error
public import PaperLib.NumericalAnalysis.ModelReduction.WeightedProj
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import TauCeti.Geometry.Neuromanifold.Convolution.Basic

/-!
# Convolutional Residual Decoders and POD-2dCNNResi

Formalization of the convolutional residual error-decoder architectures (`1dCNNResi`, `2dCNNResi`,
and `POD-2dCNNResi`) from Lihong Feng, Ali Hassan, and Shuwen Sun, *Surrogate modeling for
convection-dominated parametric problems based on error learning* (`arXiv:2605.29769`;
compiled text of `hybrid-nonintrusive-ROMs.tex`).

## Main declarations

- **Multi-channel 1D convolution and valid-convolution bridge**:
  `Conv1dSpec`, `Conv1dSpec.eval`,
  `Conv1dSpec.continuous_eval`, `Conv1dSpec.paramCount`,
  `Conv1dSpec.singleChannelValid_eval_eq_tauCeti`.
- **1D residual decoder `1dCNNResi`**:
  `ResiBlock1d`, `ProjResiBlock1d`, `UpBlock1d`,
  `UpChain1d`, `CnnResi1d`, `CnnResi1d.continuous_eval`,
  `sampleCnnResi1d`, `sampleCnnResi1d_eval_ne_zero`.
- **2D convolution, transposed convolution, and adjointness**:
  `Conv2dSpec`, `ConvTranspose2dSpec`,
  `ConvTranspose2dSpec.adjointConv2d`,
  `ConvTranspose2dSpec.inner_eval_zeroBias_eq_conv2d`.
- **2D residual decoder `2dCNNResi` and `POD-2dCNNResi`**:
  `ResiBlock2d`, `UpBlock2d`, `UpChain2d`,
  `CnnResi2d`, `PodCnnResi2d`,
  `PodCnnResi2d.l2GridNorm_eval_eq`,
  `PodCnnResi2d.readout_paramCount_lt`,
  `samplePodCnnResi2d`, `samplePodCnnResi2d_basis_isQOrthonormal`,
  `samplePodCnnResi2d_eval_ne_zero`.

## Source correspondence

From `hybrid-nonintrusive-ROMs.tex`:

- Section 3.1 (`\label{sec:hybrid}`) and Section 5.1
  (`\label{fig:resi_block}`–`\label{fig:CNNresi}`):
  `Conv1dSpec`, `Conv1dSpec.singleChannelValid_eval_eq_tauCeti`, `ResiBlock1d`,
  `ProjResiBlock1d`, `UpBlock1d`, `UpChain1d`, `CnnResi1d`, `sampleCnnResi1d`.
- Section 3.1 and Section 5.2 (`\label{sec:NN-2d}`, `\label{fig:resi_block_2d}`–`\label{fig:Unet}`):
  `Conv2dSpec`, `ConvTranspose2dSpec`, `ConvTranspose2dSpec.inner_eval_zeroBias_eq_conv2d`,
  `ResiBlock2d`, `UpBlock2d`, `UpChain2d`, `CnnResi2d`.
- Equation `\label{eq:PODcoefficients}` and Section 5.2 (`POD-2dCNNResi`):
  `PodCnnResi2d`, `PodCnnResi2d.l2GridNorm_eval_eq`, `PodCnnResi2d.readout_paramCount_lt`,
  `samplePodCnnResi2d`.

## Design notes

- Section 5.1 writes `"Con1d"` for `Conv1d` in the skip connection of `ProjResiBlock` and omits a
  closing parenthesis in the inline `ResiBlock` and `ProjResiBlock` expressions; `ResiBlock1d` and
  `ProjResiBlock1d` formalize the intended balanced compositions.
- Section 3.1 writes `"Con2d"` and `"ConTranspose2d"` for `Conv2d` and `ConvTranspose2d`, and
  Section 5.2 writes `V_0 \in \mathbb{R}^{n \times r_e}, r_0 = 1024` (mixing `r_e` and `r_0` from
  equation `\label{eq:PODcoefficients}`); we standardize on `r₀`.
- Concrete layer channel counts, kernel sizes, strides, paddings, and interpolation rules appear in
  external figure files omitted from the `.tex` source; our structures parameterize these dimensions
  explicitly and instantiate concrete schedules matching the 1D (`r = 5`, 6 upsampling blocks,
  `n = 1000`) and 2D (`r = 10`, 2 initial residual blocks and 3 upsampling blocks) designs.

-/

@[expose] public section

open NeuralNetwork

namespace Papers.arxiv_2605_29769

/-! ### Continuity and Summation Helpers -/

section Helpers

private lemma continuous_blockVec {n m : ℕ} : Continuous (blockVec (n := n) (m := m)) :=
  continuous_pi fun k ↦ continuous_pi fun i ↦ by
    have heq : (fun x : Fin (n * m) → ℝ ↦ blockVec x k i) =
        fun x ↦ x (finProdFinEquiv (k, i)) := funext fun x ↦ blockVec_apply x k i
    rw [heq]; exact continuous_apply _

private lemma continuous_concatVec {n m : ℕ} : Continuous (concatVec (n := n) (m := m)) :=
  continuous_pi fun idx ↦ by
    obtain ⟨⟨k, i⟩, rfl⟩ := finProdFinEquiv.surjective idx
    have heq : (fun v : Fin n → Fin m → ℝ ↦ concatVec v (finProdFinEquiv (k, i))) =
        fun v ↦ v k i := funext fun v ↦ concatVec_apply v k i
    rw [heq]; exact (continuous_apply i).comp (continuous_apply k)

private lemma continuous_convTerm {X : Type*} [TopologicalSpace X]
    (P : Prop) [Decidable P] (w : ℝ) (f : P → X → ℝ) (hf : ∀ h : P, Continuous (f h)) :
    Continuous (fun x ↦ if h : P then w * f h x else 0) := by
  by_cases h : P
  · simp only [h, ↓reduceDIte]; exact continuous_const.mul (hf h)
  · simp only [h, ↓reduceDIte]; exact continuous_const

private lemma sum_nonneg_univ {α : Type*} [Fintype α] {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) : 0 ≤ ∑ a : α, f a :=
  Finset.sum_nonneg fun a _ ↦ hf a

private lemma single_le_sum_univ {α : Type*} [Fintype α] (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) (a₀ : α) : f a₀ ≤ ∑ a : α, f a :=
  Finset.single_le_sum (fun a _ ↦ hf a) (Finset.mem_univ a₀)

private lemma sum_swap2 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ b, ∑ c, ∑ a, f a b c := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum_swap5 {α β γ δ ε ζ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε] [Fintype ζ]
    (f : α → β → γ → δ → ε → ζ → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a b c d e g) =
      ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ a, f a b c d e g := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

end Helpers

/-! ### Multi-Channel Padded 1D Convolution and Valid-Convolution Bridge -/

section Conv1d

/-- Specification of a zero-padded multi-channel 1D convolutional layer. -/
@[ext]
structure Conv1dSpec (inCh outCh inLen outLen kernelSize stride pad : ℕ) where
  /-- Convolutional filter weights `(oc, ic, k)`. -/
  weight : Fin outCh → Fin inCh → Fin kernelSize → ℝ
  /-- Output-channel bias vector. -/
  bias : Fin outCh → ℝ

namespace Conv1dSpec

variable {inCh outCh inLen outLen kernelSize stride pad : ℕ}

/-- Scalar parameter count `outCh * (inCh * kernelSize + 1)`. -/
def paramCount : Conv1dSpec inCh outCh inLen outLen kernelSize stride pad → ℕ
  | _ => outCh * (inCh * kernelSize + 1)

@[simp, grind =]
lemma paramCount_eq (L : Conv1dSpec inCh outCh inLen outLen kernelSize stride pad) :
    L.paramCount = outCh * (inCh * kernelSize + 1) := rfl

/-- Zero-padded multi-channel 1D convolution on `x : Fin inCh → Fin inLen → ℝ`. -/
def eval (L : Conv1dSpec inCh outCh inLen outLen kernelSize stride pad)
    (x : Fin inCh → Fin inLen → ℝ) : Fin outCh → Fin outLen → ℝ :=
  fun oc o ↦
    (∑ ic : Fin inCh, ∑ k : Fin kernelSize,
      let idx : ℤ := (stride * o.1 : ℤ) + k.1 - pad
      if h : 0 ≤ idx ∧ idx < inLen then L.weight oc ic k * x ic ⟨idx.toNat, by omega⟩
      else 0) + L.bias oc

theorem eval_def (L : Conv1dSpec inCh outCh inLen outLen kernelSize stride pad)
    (x : Fin inCh → Fin inLen → ℝ) :
    L.eval x = fun oc o ↦
      (∑ ic : Fin inCh, ∑ k : Fin kernelSize,
        let idx : ℤ := (stride * o.1 : ℤ) + k.1 - pad
        if h : 0 ≤ idx ∧ idx < inLen then L.weight oc ic k * x ic ⟨idx.toNat, by omega⟩
        else 0) + L.bias oc := rfl

@[simp, grind =]
lemma eval_apply (L : Conv1dSpec inCh outCh inLen outLen kernelSize stride pad)
    (x : Fin inCh → Fin inLen → ℝ) (oc : Fin outCh) (o : Fin outLen) :
    L.eval x oc o =
      (∑ ic : Fin inCh, ∑ k : Fin kernelSize,
        let idx : ℤ := (stride * o.1 : ℤ) + k.1 - pad
        if h : 0 ≤ idx ∧ idx < inLen then L.weight oc ic k * x ic ⟨idx.toNat, by omega⟩
        else 0) + L.bias oc := rfl

/-- Every 1D convolutional layer defines a continuous map. -/
theorem continuous_eval (L : Conv1dSpec inCh outCh inLen outLen kernelSize stride pad) :
    Continuous L.eval := by
  refine continuous_pi fun oc ↦ continuous_pi fun o ↦ ?_
  refine (continuous_finsetSum _ fun ic _ ↦ continuous_finsetSum _ fun k _ ↦ ?_).add
    continuous_const
  exact continuous_convTerm (X := Fin inCh → Fin inLen → ℝ) _ (L.weight oc ic k)
    (fun h x ↦ x ic ⟨((stride * o.1 : ℤ) + k.1 - pad).toNat, by omega⟩)
    (fun _ ↦ (continuous_apply _).comp (continuous_apply ic))

/-- Exact valid-convolution bridge: a single-channel, unpadded `Conv1dSpec` whose dimensions
satisfy `inLen = stride * (outLen - 1) + kernelSize` agrees with
`TauCeti.Neuromanifold.affineConvolution`. -/
theorem singleChannelValid_eval_eq_tauCeti {inLen outLen kernelSize stride : ℕ}
    (L : Conv1dSpec 1 1 inLen outLen kernelSize stride 0)
    (h : inLen = stride * (outLen - 1) + kernelSize) (x : Fin inLen → ℝ) :
    L.eval (fun _ ↦ x) 0 =
      TauCeti.Neuromanifold.affineConvolution h (fun k ↦ L.weight 0 0 k, L.bias 0) x := by
  ext o
  rw [eval_apply, TauCeti.Neuromanifold.affineConvolution_apply, Fin.sum_univ_one]
  dsimp only; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have ho : o.1 ≤ outLen - 1 := by omega
  have hs : stride * o.1 ≤ stride * (outLen - 1) := Nat.mul_le_mul_left stride ho
  have hk : k.1 < kernelSize := k.isLt
  split_ifs with hcond
  · congr 2; apply Fin.ext; rw [TauCeti.Neuromanifold.convolutionIndex_val]; dsimp only; omega
  · exfalso; apply hcond; omega

end Conv1dSpec

end Conv1d

/-! ### 1D Residual and Upsampling Decoder (`1dCNNResi`) -/

section CnnResi1dArch

/-- Standard 1D residual block `ResiBlock(x) = ReLU(x + conv2(ReLU(conv1(x))))`. -/
@[ext]
structure ResiBlock1d (ch len kernelSize pad : ℕ) where
  /-- First 1D convolutional layer. -/
  conv1 : Conv1dSpec ch ch len len kernelSize 1 pad
  /-- Second 1D convolutional layer. -/
  conv2 : Conv1dSpec ch ch len len kernelSize 1 pad

namespace ResiBlock1d

variable {ch len kernelSize pad : ℕ}

/-- Scalar parameter count of a `ResiBlock1d`. -/
def paramCount (B : ResiBlock1d ch len kernelSize pad) : ℕ :=
  B.conv1.paramCount + B.conv2.paramCount

@[simp, grind =] lemma paramCount_eq (B : ResiBlock1d ch len kernelSize pad) :
    B.paramCount = B.conv1.paramCount + B.conv2.paramCount := rfl

/-- Evaluation of `ResiBlock1d`: `ReLU(x + conv2(ReLU(conv1(x))))`. -/
def eval (B : ResiBlock1d ch len kernelSize pad) (x : Fin ch → Fin len → ℝ) :
    Fin ch → Fin len → ℝ :=
  fun oc o ↦ relu (x oc o + B.conv2.eval (fun c j ↦ relu (B.conv1.eval x c j)) oc o)

theorem eval_def (B : ResiBlock1d ch len kernelSize pad) (x : Fin ch → Fin len → ℝ) :
    B.eval x = fun oc o ↦
      relu (x oc o + B.conv2.eval (fun c j ↦ relu (B.conv1.eval x c j)) oc o) := rfl

@[simp, grind =] lemma eval_apply (B : ResiBlock1d ch len kernelSize pad)
    (x : Fin ch → Fin len → ℝ) (oc : Fin ch) (o : Fin len) :
    B.eval x oc o =
      relu (x oc o + B.conv2.eval (fun c j ↦ relu (B.conv1.eval x c j)) oc o) := rfl

/-- Every `ResiBlock1d` evaluation is continuous. -/
theorem continuous_eval (B : ResiBlock1d ch len kernelSize pad) : Continuous B.eval := by
  have hmid : Continuous (fun x : Fin ch → Fin len → ℝ ↦ fun c j ↦ relu (B.conv1.eval x c j)) :=
    continuous_pi fun c ↦ continuous_pi fun j ↦
      continuous_relu.comp ((continuous_apply j).comp ((continuous_apply c).comp
        B.conv1.continuous_eval))
  have hconv2 := B.conv2.continuous_eval.comp hmid
  refine continuous_pi fun oc ↦ continuous_pi fun o ↦ continuous_relu.comp ?_
  exact ((continuous_apply o).comp (continuous_apply oc)).add
    ((continuous_apply o).comp ((continuous_apply oc).comp hconv2))

end ResiBlock1d

/-- Projected 1D residual block `ProjResiBlock(x) = ReLU(skipConv(x) + conv2(ReLU(conv1(x))))`. -/
@[ext]
structure ProjResiBlock1d (inCh outCh len kernelSize pad : ℕ) where
  /-- First 1D convolutional layer mapping `inCh` to `outCh`. -/
  conv1 : Conv1dSpec inCh outCh len len kernelSize 1 pad
  /-- Second 1D convolutional layer preserving `outCh`. -/
  conv2 : Conv1dSpec outCh outCh len len kernelSize 1 pad
  /-- Convolutional skip projection mapping `inCh` to `outCh`. -/
  skipConv : Conv1dSpec inCh outCh len len kernelSize 1 pad

namespace ProjResiBlock1d

variable {inCh outCh len kernelSize pad : ℕ}

/-- Scalar parameter count of a `ProjResiBlock1d`. -/
def paramCount (B : ProjResiBlock1d inCh outCh len kernelSize pad) : ℕ :=
  B.conv1.paramCount + B.conv2.paramCount + B.skipConv.paramCount

@[simp, grind =] lemma paramCount_eq (B : ProjResiBlock1d inCh outCh len kernelSize pad) :
    B.paramCount = B.conv1.paramCount + B.conv2.paramCount + B.skipConv.paramCount := rfl

/-- Evaluation of `ProjResiBlock1d`: `ReLU(skipConv(x) + conv2(ReLU(conv1(x))))`. -/
def eval (B : ProjResiBlock1d inCh outCh len kernelSize pad) (x : Fin inCh → Fin len → ℝ) :
    Fin outCh → Fin len → ℝ :=
  fun oc o ↦
    relu (B.skipConv.eval x oc o + B.conv2.eval (fun c j ↦ relu (B.conv1.eval x c j)) oc o)

theorem eval_def (B : ProjResiBlock1d inCh outCh len kernelSize pad)
    (x : Fin inCh → Fin len → ℝ) :
    B.eval x = fun oc o ↦ relu (B.skipConv.eval x oc o +
      B.conv2.eval (fun c j ↦ relu (B.conv1.eval x c j)) oc o) := rfl

@[simp, grind =] lemma eval_apply (B : ProjResiBlock1d inCh outCh len kernelSize pad)
    (x : Fin inCh → Fin len → ℝ) (oc : Fin outCh) (o : Fin len) :
    B.eval x oc o = relu (B.skipConv.eval x oc o +
      B.conv2.eval (fun c j ↦ relu (B.conv1.eval x c j)) oc o) := rfl

/-- Every `ProjResiBlock1d` evaluation is continuous. -/
theorem continuous_eval (B : ProjResiBlock1d inCh outCh len kernelSize pad) :
    Continuous B.eval := by
  have hmid : Continuous (fun x : Fin inCh → Fin len → ℝ ↦
      fun c j ↦ relu (B.conv1.eval x c j)) :=
    continuous_pi fun c ↦ continuous_pi fun j ↦
      continuous_relu.comp ((continuous_apply j).comp ((continuous_apply c).comp
        B.conv1.continuous_eval))
  have hconv2 := B.conv2.continuous_eval.comp hmid
  refine continuous_pi fun oc ↦ continuous_pi fun o ↦ continuous_relu.comp ?_
  exact ((continuous_apply o).comp ((continuous_apply oc).comp B.skipConv.continuous_eval)).add
    ((continuous_apply o).comp ((continuous_apply oc).comp hconv2))

end ProjResiBlock1d

/-- 1D upsampling block consisting of a spatial interpolation matrix `upWeight` followed by an
embedded `ProjResiBlock1d`. -/
@[ext]
structure UpBlock1d (inCh outCh inLen outLen kernelSize pad : ℕ) where
  /-- Fixed spatial upsampling matrix mapping `Fin inLen → ℝ` to `Fin outLen → ℝ`. -/
  upWeight : Fin outLen → Fin inLen → ℝ
  /-- Embedded projected 1D residual block operating at `outLen`. -/
  resi : ProjResiBlock1d inCh outCh outLen kernelSize pad

namespace UpBlock1d

variable {inCh outCh inLen outLen kernelSize pad : ℕ}

/-- Learnable parameter count of an `UpBlock1d` (the fixed upsampling operator `upWeight` carries
zero learnable parameters). -/
def paramCount (U : UpBlock1d inCh outCh inLen outLen kernelSize pad) : ℕ := U.resi.paramCount

@[simp, grind =] lemma paramCount_eq (U : UpBlock1d inCh outCh inLen outLen kernelSize pad) :
    U.paramCount = U.resi.paramCount := rfl

/-- Evaluation of `UpBlock1d`: spatial upsampling followed by `U.resi`. -/
def eval (U : UpBlock1d inCh outCh inLen outLen kernelSize pad)
    (x : Fin inCh → Fin inLen → ℝ) : Fin outCh → Fin outLen → ℝ :=
  U.resi.eval fun c o ↦ ∑ i : Fin inLen, U.upWeight o i * x c i

theorem eval_def (U : UpBlock1d inCh outCh inLen outLen kernelSize pad)
    (x : Fin inCh → Fin inLen → ℝ) :
    U.eval x = U.resi.eval fun c o ↦ ∑ i : Fin inLen, U.upWeight o i * x c i := rfl

@[simp, grind =] lemma eval_apply (U : UpBlock1d inCh outCh inLen outLen kernelSize pad)
    (x : Fin inCh → Fin inLen → ℝ) (oc : Fin outCh) (o : Fin outLen) :
    U.eval x oc o = U.resi.eval (fun c j ↦ ∑ i : Fin inLen, U.upWeight j i * x c i) oc o := rfl

/-- Every `UpBlock1d` evaluation is continuous. -/
theorem continuous_eval (U : UpBlock1d inCh outCh inLen outLen kernelSize pad) :
    Continuous U.eval := by
  refine U.resi.continuous_eval.comp (continuous_pi fun c ↦ continuous_pi fun o ↦ ?_)
  exact continuous_finsetSum _ fun i _ ↦
    continuous_const.mul ((continuous_apply i).comp (continuous_apply c))

end UpBlock1d

/-- Typed chain of `stages` sequential 1D upsampling blocks mapping `(inCh, inLen)` to
`(outCh, outLen)`. -/
inductive UpChain1d : ℕ → ℕ → ℕ → ℕ → ℕ → Type
  /-- Empty 0-stage upsampling chain preserving `(ch, len)`. -/
  | nil (ch len : ℕ) : UpChain1d 0 ch len ch len
  /-- Prepending an `UpBlock1d` stage before a `stages`-stage tail chain. -/
  | cons {stages inCh midCh outCh inLen midLen outLen kernelSize pad : ℕ}
      (head : UpBlock1d inCh midCh inLen midLen kernelSize pad)
      (tail : UpChain1d stages midCh midLen outCh outLen) :
      UpChain1d (stages + 1) inCh inLen outCh outLen

namespace UpChain1d

/-- Total learnable scalar parameter count of an `UpChain1d`. -/
def paramCount : {stages inCh inLen outCh outLen : ℕ} →
    UpChain1d stages inCh inLen outCh outLen → ℕ
  | _, _, _, _, _, nil _ _ => 0
  | _, _, _, _, _, cons head tail => head.paramCount + tail.paramCount

@[simp, grind =] lemma paramCount_nil (ch len : ℕ) : (nil ch len).paramCount = 0 := rfl

@[simp, grind =] lemma paramCount_cons
    {stages inCh midCh outCh inLen midLen outLen kernelSize pad : ℕ}
    (head : UpBlock1d inCh midCh inLen midLen kernelSize pad)
    (tail : UpChain1d stages midCh midLen outCh outLen) :
    (cons head tail).paramCount = head.paramCount + tail.paramCount := rfl

/-- Sequential forward evaluation of an `UpChain1d`. -/
def eval : {stages inCh inLen outCh outLen : ℕ} → UpChain1d stages inCh inLen outCh outLen →
    (Fin inCh → Fin inLen → ℝ) → (Fin outCh → Fin outLen → ℝ)
  | _, _, _, _, _, nil _ _, x => x
  | _, _, _, _, _, cons head tail, x => tail.eval (head.eval x)

@[simp, grind =] lemma eval_nil (ch len : ℕ) (x : Fin ch → Fin len → ℝ) :
    (nil ch len).eval x = x := rfl

@[simp, grind =] lemma eval_cons
    {stages inCh midCh outCh inLen midLen outLen kernelSize pad : ℕ}
    (head : UpBlock1d inCh midCh inLen midLen kernelSize pad)
    (tail : UpChain1d stages midCh midLen outCh outLen) (x : Fin inCh → Fin inLen → ℝ) :
    (cons head tail).eval x = tail.eval (head.eval x) := rfl

/-- Every `UpChain1d` evaluation is continuous. -/
theorem continuous_eval :
    {stages inCh inLen outCh outLen : ℕ} →
      (c : UpChain1d stages inCh inLen outCh outLen) → Continuous c.eval
  | _, _, _, _, _, nil _ _ => continuous_id
  | _, _, _, _, _, cons head tail => (continuous_eval tail).comp head.continuous_eval

end UpChain1d

/-- The `1dCNNResi` decoder mapping `z ∈ ℝ^r` to `ℝ^n` via an initial affine lift, one
`ResiBlock1d`, six sequential `UpBlock1d` stages, and an affine readout head. -/
structure CnnResi1d (r n : ℕ) where
  /-- Initial channel count entering the 1D residual block. -/
  initCh : ℕ
  /-- Initial spatial length entering the 1D residual block. -/
  initLen : ℕ
  /-- Kernel size of the initial 1D residual block. -/
  kernel0 : ℕ
  /-- Zero-padding size of the initial 1D residual block. -/
  pad0 : ℕ
  /-- Channel count exiting the 6 upsampling blocks. -/
  midCh : ℕ
  /-- Spatial length exiting the 6 upsampling blocks. -/
  midLen : ℕ
  /-- Affine lift from `ℝ^r` to the initial flattened feature map `ℝ^(initCh * initLen)`. -/
  inProj : AffineLayer r (initCh * initLen)
  /-- Initial 1D residual block. -/
  initResi : ResiBlock1d initCh initLen kernel0 pad0
  /-- Six sequential 1D upsampling blocks. -/
  upBlocks : UpChain1d 6 initCh initLen midCh midLen
  /-- Final affine readout mapping flattened features `ℝ^(midCh * midLen)` to `ℝ^n`. -/
  head : AffineLayer (midCh * midLen) n

namespace CnnResi1d

variable {r n : ℕ}

/-- Total learnable scalar parameter count of a `CnnResi1d` decoder. -/
def paramCount (D : CnnResi1d r n) : ℕ :=
  D.inProj.paramCount + D.initResi.paramCount + D.upBlocks.paramCount + D.head.paramCount

@[simp, grind =] lemma paramCount_eq (D : CnnResi1d r n) :
    D.paramCount =
      D.inProj.paramCount + D.initResi.paramCount + D.upBlocks.paramCount + D.head.paramCount :=
  rfl

/-- Forward decoder map `ℝ^r → ℝ^n` realized by `CnnResi1d`. -/
def eval (D : CnnResi1d r n) (z : Fin r → ℝ) : Fin n → ℝ :=
  D.head.eval (concatVec (D.upBlocks.eval (D.initResi.eval (blockVec (D.inProj.eval z)))))

theorem eval_def (D : CnnResi1d r n) (z : Fin r → ℝ) :
    D.eval z =
      D.head.eval (concatVec (D.upBlocks.eval (D.initResi.eval (blockVec (D.inProj.eval z))))) :=
  rfl

@[simp, grind =] lemma eval_apply (D : CnnResi1d r n) (z : Fin r → ℝ) (i : Fin n) :
    D.eval z i =
      D.head.eval
        (concatVec (D.upBlocks.eval (D.initResi.eval (blockVec (D.inProj.eval z))))) i := rfl

/-- Every `CnnResi1d` decoder defines a continuous map `(Fin r → ℝ) → (Fin n → ℝ)`. -/
theorem continuous_eval (D : CnnResi1d r n) : Continuous D.eval :=
  D.head.continuous_eval.comp (continuous_concatVec.comp (D.upBlocks.continuous_eval.comp
    (D.initResi.continuous_eval.comp (continuous_blockVec.comp D.inProj.continuous_eval))))

end CnnResi1d

section Sample1d

private lemma conv1d_nonneg {inCh outCh len k pad : ℕ}
    (L : Conv1dSpec inCh outCh len len k 1 pad)
    (hw : ∀ oc ic t, 0 ≤ L.weight oc ic t) (hb : ∀ oc, 0 ≤ L.bias oc)
    {x : Fin inCh → Fin len → ℝ} (hx : ∀ c j, 0 ≤ x c j) (oc : Fin outCh) (o : Fin len) :
    0 ≤ L.eval x oc o := by
  rw [Conv1dSpec.eval_apply]
  refine add_nonneg (sum_nonneg_univ fun ic ↦ sum_nonneg_univ fun t ↦ ?_) (hb oc)
  dsimp only; split_ifs
  · exact mul_nonneg (hw oc ic t) (hx ic _)
  · exact le_rfl

private lemma conv1d_pos_zero {inCh outCh len k pad : ℕ}
    (L : Conv1dSpec inCh outCh len len k 1 pad)
    (hin : 0 < inCh) (hout : 0 < outCh) (hlen : 0 < len) (hp : pad < k)
    (hw : ∀ oc ic t, 0 ≤ L.weight oc ic t) (hb : ∀ oc, 0 ≤ L.bias oc)
    (hw0 : 0 < L.weight ⟨0, hout⟩ ⟨0, hin⟩ ⟨pad, hp⟩)
    {x : Fin inCh → Fin len → ℝ} (hx : ∀ c j, 0 ≤ x c j) (h0 : 0 < x ⟨0, hin⟩ ⟨0, hlen⟩) :
    0 < L.eval x ⟨0, hout⟩ ⟨0, hlen⟩ := by
  rw [Conv1dSpec.eval_apply]
  let term : Fin inCh → Fin k → ℝ := fun ic t ↦
    let idx : ℤ := (1 * (⟨0, hlen⟩ : Fin len).1 : ℤ) + t.1 - pad
    if h : 0 ≤ idx ∧ idx < len then L.weight ⟨0, hout⟩ ic t * x ic ⟨idx.toNat, by omega⟩ else 0
  have hterm : ∀ ic t, 0 ≤ term ic t := fun ic t ↦ by
    dsimp [term]; split_ifs
    · exact mul_nonneg (hw _ _ _) (hx _ _)
    · exact le_rfl
  have hle := (single_le_sum_univ (term ⟨0, hin⟩) (hterm _) ⟨pad, hp⟩).trans
    (single_le_sum_univ (fun ic ↦ ∑ t, term ic t) (fun ic ↦ sum_nonneg_univ (hterm ic)) ⟨0, hin⟩)
  have hterm_pos : 0 < term ⟨0, hin⟩ ⟨pad, hp⟩ := by
    dsimp only [term]
    have hcond : (0 : ℤ) ≤ (1 * (⟨0, hlen⟩ : Fin len).1 : ℤ) + (⟨pad, hp⟩ : Fin k).1 - pad ∧
        (1 * (⟨0, hlen⟩ : Fin len).1 : ℤ) + (⟨pad, hp⟩ : Fin k).1 - pad < len := by
      simp; omega
    split_ifs with hbad
    · have hidx0 : (⟨((1 * (⟨0, hlen⟩ : Fin len).1 : ℤ) +
          (⟨pad, hp⟩ : Fin k).1 - pad).toNat, by simp; omega⟩ : Fin len) = ⟨0, hlen⟩ :=
        Fin.ext (by simp)
      rw [hidx0]
      exact mul_pos hw0 h0
    · exact False.elim (hbad (by simpa using hcond))
  exact add_pos_of_pos_of_nonneg (lt_of_lt_of_le hterm_pos hle) (hb ⟨0, hout⟩)

private lemma upBlock1d_pos_zero {inCh outCh inLen outLen k pad : ℕ}
    (U : UpBlock1d inCh outCh inLen outLen k pad)
    (hinC : 0 < inCh) (houtC : 0 < outCh) (hinL : 0 < inLen) (houtL : 0 < outLen) (hp : pad < k)
    (hup : ∀ o i, 0 ≤ U.upWeight o i) (hup0 : 0 < U.upWeight ⟨0, houtL⟩ ⟨0, hinL⟩)
    (hw2 : ∀ oc ic t, 0 ≤ U.resi.conv2.weight oc ic t) (hb2 : ∀ oc, 0 ≤ U.resi.conv2.bias oc)
    (hws : ∀ oc ic t, 0 ≤ U.resi.skipConv.weight oc ic t)
    (hbs : ∀ oc, 0 ≤ U.resi.skipConv.bias oc)
    (hws0 : 0 < U.resi.skipConv.weight ⟨0, houtC⟩ ⟨0, hinC⟩ ⟨pad, hp⟩)
    {x : Fin inCh → Fin inLen → ℝ} (hx : ∀ c j, 0 ≤ x c j) (h0 : 0 < x ⟨0, hinC⟩ ⟨0, hinL⟩) :
    (∀ c j, 0 ≤ U.eval x c j) ∧ 0 < U.eval x ⟨0, houtC⟩ ⟨0, houtL⟩ := by
  let up : Fin inCh → Fin outLen → ℝ := fun c j ↦ ∑ i : Fin inLen, U.upWeight j i * x c i
  have hup_nn : ∀ c j, 0 ≤ up c j := fun c j ↦ sum_nonneg_univ fun i ↦ mul_nonneg (hup j i) (hx c i)
  have hup_0 : 0 < up ⟨0, hinC⟩ ⟨0, houtL⟩ := lt_of_lt_of_le (mul_pos hup0 h0)
    (single_le_sum_univ (fun i ↦ U.upWeight ⟨0, houtL⟩ i * x ⟨0, hinC⟩ i)
      (fun i ↦ mul_nonneg (hup _ i) (hx _ i)) ⟨0, hinL⟩)
  refine ⟨fun c j ↦ relu_nonneg _, ?_⟩
  rw [UpBlock1d.eval_apply, ProjResiBlock1d.eval_apply]
  have hskip := conv1d_pos_zero U.resi.skipConv hinC houtC houtL hp hws hbs hws0 hup_nn hup_0
  have hc2 := conv1d_nonneg U.resi.conv2 hw2 hb2
    (fun c j ↦ relu_nonneg (U.resi.conv1.eval up c j)) ⟨0, houtC⟩ ⟨0, houtL⟩
  have hpos := add_pos_of_pos_of_nonneg hskip hc2
  change 0 < relu (U.resi.skipConv.eval up ⟨0, houtC⟩ ⟨0, houtL⟩ +
    U.resi.conv2.eval (fun c j ↦ relu (U.resi.conv1.eval up c j)) ⟨0, houtC⟩ ⟨0, houtL⟩)
  rw [relu_eq_self_of_nonneg hpos.le]; exact hpos

/-- Concrete non-degenerate `1dCNNResi` decoder (`r = 5`, `n = 1000`) with initial `ResiBlock1d`
and 6 upsampling stages following spatial lengths `16 → 32 → 64 → 125 → 250 → 500 → 1000`. -/
noncomputable def sampleCnnResi1d : CnnResi1d 5 1000 where
  initCh := 4
  initLen := 16
  kernel0 := 3
  pad0 := 1
  midCh := 1
  midLen := 1000
  inProj := ⟨Matrix.of fun _ _ ↦ 1, 0⟩
  initResi :=
    let mkConv : Conv1dSpec 4 4 16 16 3 1 1 :=
      { weight := fun _ _ k ↦ if k.1 = 1 then (1 / 2 : ℝ) else (1 / 4 : ℝ), bias := 0 }
    ⟨mkConv, mkConv⟩
  upBlocks :=
    let mkConv (ic oc l : ℕ) : Conv1dSpec ic oc l l 3 1 1 :=
      { weight := fun _ _ k ↦ if k.1 = 1 then (1 / 2 : ℝ) else (1 / 4 : ℝ), bias := 0 }
    let mkUp (ic oc il ol : ℕ) : UpBlock1d ic oc il ol 3 1 :=
      { upWeight := fun o i ↦ if i.1 = (o.1 * il) / ol then 1 else 0
        resi :=
          { conv1 := mkConv ic oc ol, conv2 := mkConv oc oc ol, skipConv := mkConv ic oc ol } }
    UpChain1d.cons (mkUp 4 4 16 32)
      (UpChain1d.cons (mkUp 4 4 32 64)
        (UpChain1d.cons (mkUp 4 2 64 125)
          (UpChain1d.cons (mkUp 2 2 125 250)
            (UpChain1d.cons (mkUp 2 1 250 500)
              (UpChain1d.cons (mkUp 1 1 500 1000)
                (UpChain1d.nil 1 1000))))))
  head := ⟨1, 0⟩

/-- Non-vacuity check: `sampleCnnResi1d` produces a nonzero output on `fun _ ↦ 1`. -/
theorem sampleCnnResi1d_eval_ne_zero : sampleCnnResi1d.eval (fun _ ↦ 1) ≠ 0 := by
  let z : Fin 5 → ℝ := fun _ ↦ 1
  let x0 : Fin 4 → Fin 16 → ℝ := blockVec (sampleCnnResi1d.inProj.eval z)
  have hx0_eq : ∀ c j, x0 c j = 5 := fun c j ↦ by
    simp only [x0, blockVec_apply, AffineLayer.eval_apply, sampleCnnResi1d, Matrix.mulVec,
      dotProduct, Matrix.of_apply, z, mul_one, Pi.zero_apply, add_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]; norm_num
  have hx0_0 : 0 < x0 0 0 := by rw [hx0_eq]; norm_num
  let mkConv (ic oc l : ℕ) : Conv1dSpec ic oc l l 3 1 1 :=
    { weight := fun _ _ k ↦ if k.1 = 1 then (1 / 2 : ℝ) else (1 / 4 : ℝ), bias := 0 }
  let mkUp (ic oc il ol : ℕ) : UpBlock1d ic oc il ol 3 1 :=
    { upWeight := fun o i ↦ if i.1 = (o.1 * il) / ol then 1 else 0
      resi := { conv1 := mkConv ic oc ol, conv2 := mkConv oc oc ol, skipConv := mkConv ic oc ol } }
  let x1 : Fin 4 → Fin 16 → ℝ := (ResiBlock1d.mk (mkConv 4 4 16) (mkConv 4 4 16)).eval x0
  have hx1_nn : ∀ c j, 0 ≤ x1 c j := fun c j ↦ relu_nonneg _
  have hx1_0 : 0 < x1 0 0 := by
    dsimp only [x1]; rw [ResiBlock1d.eval_apply]
    have hc2 := conv1d_nonneg (mkConv 4 4 16)
      (fun _ _ t ↦ by dsimp [mkConv]; split_ifs <;> norm_num)
      (fun _ ↦ le_rfl) (fun c j ↦ relu_nonneg ((mkConv 4 4 16).eval x0 c j)) 0 0
    have hpos := add_pos_of_pos_of_nonneg hx0_0 hc2
    rw [relu_eq_self_of_nonneg hpos.le]; exact hpos
  have step : ∀ (ic oc il ol : ℕ) (hiC : 0 < ic) (hoC : 0 < oc) (hiL : 0 < il) (hoL : 0 < ol)
      (y : Fin ic → Fin il → ℝ) (hy : ∀ c j, 0 ≤ y c j) (hy0 : 0 < y ⟨0, hiC⟩ ⟨0, hiL⟩),
      (∀ c j, 0 ≤ (mkUp ic oc il ol).eval y c j) ∧
        0 < (mkUp ic oc il ol).eval y ⟨0, hoC⟩ ⟨0, hoL⟩ := by
    intro ic oc il ol hiC hoC hiL hoL y hy hy0
    refine upBlock1d_pos_zero (mkUp ic oc il ol) hiC hoC hiL hoL (by decide)
      (fun o i ↦ by dsimp [mkUp]; split_ifs <;> norm_num) (by dsimp [mkUp]; simp)
      (fun _ _ _ ↦ by dsimp [mkUp, mkConv]; split_ifs <;> norm_num) (fun _ ↦ le_rfl)
      (fun _ _ _ ↦ by dsimp [mkUp, mkConv]; split_ifs <;> norm_num) (fun _ ↦ le_rfl)
      (by dsimp [mkUp, mkConv]; norm_num) hy hy0
  obtain ⟨h2_nn, h2_0⟩ := step 4 4 16 32 (by decide) (by decide) (by decide) (by decide) x1
    hx1_nn hx1_0
  obtain ⟨h3_nn, h3_0⟩ := step 4 4 32 64 (by decide) (by decide) (by decide) (by decide) _
    h2_nn h2_0
  obtain ⟨h4_nn, h4_0⟩ := step 4 2 64 125 (by decide) (by decide) (by decide) (by decide) _
    h3_nn h3_0
  obtain ⟨h5_nn, h5_0⟩ := step 2 2 125 250 (by decide) (by decide) (by decide) (by decide) _
    h4_nn h4_0
  obtain ⟨h6_nn, h6_0⟩ := step 2 1 250 500 (by decide) (by decide) (by decide) (by decide) _
    h5_nn h5_0
  obtain ⟨_, h7_0⟩ := step 1 1 500 1000 (by decide) (by decide) (by decide) (by decide) _
    h6_nn h6_0
  intro hzero
  have hval := congrFun hzero 0
  rw [CnnResi1d.eval_apply, AffineLayer.eval_apply] at hval
  have hidx0 : (0 : Fin 1000) = finProdFinEquiv ((0 : Fin 1), (0 : Fin 1000)) :=
    Fin.ext (by simp [finProdFinEquiv])
  dsimp only [sampleCnnResi1d] at hval
  have heq_up : UpChain1d.eval
      (UpChain1d.cons (mkUp 4 4 16 32)
        (UpChain1d.cons (mkUp 4 4 32 64)
          (UpChain1d.cons (mkUp 4 2 64 125)
            (UpChain1d.cons (mkUp 2 2 125 250)
              (UpChain1d.cons (mkUp 2 1 250 500)
                (UpChain1d.cons (mkUp 1 1 500 1000) (UpChain1d.nil 1 1000)))))))
      (ResiBlock1d.eval ⟨mkConv 4 4 16, mkConv 4 4 16⟩
        (blockVec (AffineLayer.eval ⟨Matrix.of fun _ _ ↦ 1, 0⟩ z))) =
      (mkUp 1 1 500 1000).eval ((mkUp 2 1 250 500).eval ((mkUp 2 2 125 250).eval
        ((mkUp 4 2 64 125).eval ((mkUp 4 4 32 64).eval ((mkUp 4 4 16 32).eval x1))))) := rfl
  change Matrix.mulVec (1 : Matrix (Fin 1000) (Fin (1 * 1000)) ℝ) (concatVec _) 0 +
      (0 : Fin 1000 → ℝ) 0 = (0 : Fin 1000 → ℝ) 0 at hval
  rw [heq_up, Matrix.one_mulVec, Pi.zero_apply, add_zero, hidx0, concatVec_apply] at hval
  change 0 < (mkUp 1 1 500 1000).eval _ 0 0 at h7_0
  linarith

end Sample1d

end CnnResi1dArch

/-! ### 2D Convolution, Transposed Convolution, and Adjointness -/

section Conv2d

/-- Specification of a zero-padded multi-channel 2D convolutional layer. -/
@[ext]
structure Conv2dSpec (inCh outCh inH inW outH outW kH kW strideH strideW padH padW : ℕ) where
  /-- 2D convolutional filter weights `(oc, ic, kh, kw)`. -/
  weight : Fin outCh → Fin inCh → Fin kH → Fin kW → ℝ
  /-- Output-channel bias vector. -/
  bias : Fin outCh → ℝ

namespace Conv2dSpec

variable {inCh outCh inH inW outH outW kH kW strideH strideW padH padW : ℕ}

/-- Scalar parameter count `outCh * (inCh * kH * kW + 1)`. -/
def paramCount : Conv2dSpec inCh outCh inH inW outH outW kH kW strideH strideW padH padW → ℕ
  | _ => outCh * (inCh * kH * kW + 1)

@[simp, grind =] lemma paramCount_eq
    (L : Conv2dSpec inCh outCh inH inW outH outW kH kW strideH strideW padH padW) :
    L.paramCount = outCh * (inCh * kH * kW + 1) := rfl

/-- Zero-padded multi-channel 2D convolution on `x : Fin inCh → Fin inH → Fin inW → ℝ`. -/
def eval (L : Conv2dSpec inCh outCh inH inW outH outW kH kW strideH strideW padH padW)
    (x : Fin inCh → Fin inH → Fin inW → ℝ) : Fin outCh → Fin outH → Fin outW → ℝ :=
  fun oc oh ow ↦
    (∑ ic : Fin inCh, ∑ kh : Fin kH, ∑ kw : Fin kW,
      let ih : ℤ := (strideH * oh.1 : ℤ) + kh.1 - padH
      let iw : ℤ := (strideW * ow.1 : ℤ) + kw.1 - padW
      if h : (0 ≤ ih ∧ ih < inH) ∧ (0 ≤ iw ∧ iw < inW) then
        L.weight oc ic kh kw * x ic ⟨ih.toNat, by omega⟩ ⟨iw.toNat, by omega⟩
      else 0) + L.bias oc

theorem eval_def (L : Conv2dSpec inCh outCh inH inW outH outW kH kW strideH strideW padH padW)
    (x : Fin inCh → Fin inH → Fin inW → ℝ) :
    L.eval x = fun oc oh ow ↦
      (∑ ic : Fin inCh, ∑ kh : Fin kH, ∑ kw : Fin kW,
        let ih : ℤ := (strideH * oh.1 : ℤ) + kh.1 - padH
        let iw : ℤ := (strideW * ow.1 : ℤ) + kw.1 - padW
        if h : (0 ≤ ih ∧ ih < inH) ∧ (0 ≤ iw ∧ iw < inW) then
          L.weight oc ic kh kw * x ic ⟨ih.toNat, by omega⟩ ⟨iw.toNat, by omega⟩
        else 0) + L.bias oc := rfl

@[simp, grind =] lemma eval_apply
    (L : Conv2dSpec inCh outCh inH inW outH outW kH kW strideH strideW padH padW)
    (x : Fin inCh → Fin inH → Fin inW → ℝ) (oc : Fin outCh) (oh : Fin outH) (ow : Fin outW) :
    L.eval x oc oh ow =
      (∑ ic : Fin inCh, ∑ kh : Fin kH, ∑ kw : Fin kW,
        let ih : ℤ := (strideH * oh.1 : ℤ) + kh.1 - padH
        let iw : ℤ := (strideW * ow.1 : ℤ) + kw.1 - padW
        if h : (0 ≤ ih ∧ ih < inH) ∧ (0 ≤ iw ∧ iw < inW) then
          L.weight oc ic kh kw * x ic ⟨ih.toNat, by omega⟩ ⟨iw.toNat, by omega⟩
        else 0) + L.bias oc := rfl

/-- Every 2D convolutional layer defines a continuous map. -/
theorem continuous_eval
    (L : Conv2dSpec inCh outCh inH inW outH outW kH kW strideH strideW padH padW) :
    Continuous L.eval := by
  refine continuous_pi fun oc ↦ continuous_pi fun oh ↦ continuous_pi fun ow ↦ ?_
  refine (continuous_finsetSum _ fun ic _ ↦ continuous_finsetSum _ fun kh _ ↦
    continuous_finsetSum _ fun kw _ ↦ ?_).add continuous_const
  exact continuous_convTerm (X := Fin inCh → Fin inH → Fin inW → ℝ) _ (L.weight oc ic kh kw)
    (fun h x ↦ x ic ⟨((strideH * oh.1 : ℤ) + kh.1 - padH).toNat, by omega⟩
      ⟨((strideW * ow.1 : ℤ) + kw.1 - padW).toNat, by omega⟩)
    (fun _ ↦ by fun_prop)

end Conv2dSpec

/-- Specification of a 2D transposed convolutional (upsampling) layer. -/
@[ext]
structure ConvTranspose2dSpec
    (inCh outCh inH inW outH outW kH kW strideH strideW padH padW : ℕ) where
  /-- Transposed convolution weights `(oc, ic, kh, kw)`. -/
  weight : Fin outCh → Fin inCh → Fin kH → Fin kW → ℝ
  /-- Output-channel bias vector. -/
  bias : Fin outCh → ℝ

namespace ConvTranspose2dSpec

variable {inCh outCh inH inW outH outW kH kW strideH strideW padH padW : ℕ}

/-- Scalar parameter count `outCh * (inCh * kH * kW + 1)`. -/
def paramCount :
    ConvTranspose2dSpec inCh outCh inH inW outH outW kH kW strideH strideW padH padW → ℕ
  | _ => outCh * (inCh * kH * kW + 1)

@[simp, grind =] lemma paramCount_eq
    (T : ConvTranspose2dSpec inCh outCh inH inW outH outW kH kW strideH strideW padH padW) :
    T.paramCount = outCh * (inCh * kH * kW + 1) := rfl

/-- The forward strided 2D convolution (with zero bias and transposed channel weights) adjoint to
`T`. -/
def adjointConv2d
    (T : ConvTranspose2dSpec inCh outCh inH inW outH outW kH kW strideH strideW padH padW) :
    Conv2dSpec outCh inCh outH outW inH inW kH kW strideH strideW padH padW where
  weight := fun ic oc kh kw ↦ T.weight oc ic kh kw
  bias := 0

theorem adjointConv2d_def
    (T : ConvTranspose2dSpec inCh outCh inH inW outH outW kH kW strideH strideW padH padW) :
    T.adjointConv2d = ⟨fun ic oc kh kw ↦ T.weight oc ic kh kw, 0⟩ := rfl

@[simp, grind =] lemma weight_adjointConv2d
    (T : ConvTranspose2dSpec inCh outCh inH inW outH outW kH kW strideH strideW padH padW)
    (ic : Fin inCh) (oc : Fin outCh) (kh : Fin kH) (kw : Fin kW) :
    T.adjointConv2d.weight ic oc kh kw = T.weight oc ic kh kw := rfl

@[simp, grind =] lemma bias_adjointConv2d
    (T : ConvTranspose2dSpec inCh outCh inH inW outH outW kH kW strideH strideW padH padW) :
    T.adjointConv2d.bias = 0 := rfl

/-- 2D transposed convolution evaluated on `x : Fin inCh → Fin inH → Fin inW → ℝ`. -/
def eval (T : ConvTranspose2dSpec inCh outCh inH inW outH outW kH kW strideH strideW padH padW)
    (x : Fin inCh → Fin inH → Fin inW → ℝ) : Fin outCh → Fin outH → Fin outW → ℝ :=
  fun oc oh ow ↦
    (∑ ic : Fin inCh, ∑ ih : Fin inH, ∑ iw : Fin inW, ∑ kh : Fin kH, ∑ kw : Fin kW,
      if ((strideH * ih.1 : ℤ) + kh.1 - padH = oh.1) ∧
          ((strideW * iw.1 : ℤ) + kw.1 - padW = ow.1) then
        T.weight oc ic kh kw * x ic ih iw
      else 0) + T.bias oc

theorem eval_def
    (T : ConvTranspose2dSpec inCh outCh inH inW outH outW kH kW strideH strideW padH padW)
    (x : Fin inCh → Fin inH → Fin inW → ℝ) :
    T.eval x = fun oc oh ow ↦
      (∑ ic : Fin inCh, ∑ ih : Fin inH, ∑ iw : Fin inW, ∑ kh : Fin kH, ∑ kw : Fin kW,
        if ((strideH * ih.1 : ℤ) + kh.1 - padH = oh.1) ∧
            ((strideW * iw.1 : ℤ) + kw.1 - padW = ow.1) then
          T.weight oc ic kh kw * x ic ih iw
        else 0) + T.bias oc := rfl

@[simp, grind =] lemma eval_apply
    (T : ConvTranspose2dSpec inCh outCh inH inW outH outW kH kW strideH strideW padH padW)
    (x : Fin inCh → Fin inH → Fin inW → ℝ) (oc : Fin outCh) (oh : Fin outH) (ow : Fin outW) :
    T.eval x oc oh ow =
      (∑ ic : Fin inCh, ∑ ih : Fin inH, ∑ iw : Fin inW, ∑ kh : Fin kH, ∑ kw : Fin kW,
        if ((strideH * ih.1 : ℤ) + kh.1 - padH = oh.1) ∧
            ((strideW * iw.1 : ℤ) + kw.1 - padW = ow.1) then
          T.weight oc ic kh kw * x ic ih iw
        else 0) + T.bias oc := rfl

/-- Every 2D transposed convolutional layer defines a continuous map. -/
theorem continuous_eval
    (T : ConvTranspose2dSpec inCh outCh inH inW outH outW kH kW strideH strideW padH padW) :
    Continuous T.eval := by
  refine continuous_pi fun oc ↦ continuous_pi fun oh ↦ continuous_pi fun ow ↦ ?_
  refine (continuous_finsetSum _ fun ic _ ↦ continuous_finsetSum _ fun ih _ ↦
    continuous_finsetSum _ fun iw _ ↦ continuous_finsetSum _ fun kh _ ↦
      continuous_finsetSum _ fun kw _ ↦ ?_).add continuous_const
  by_cases h : ((strideH * ih.1 : ℤ) + kh.1 - padH = oh.1) ∧
      ((strideW * iw.1 : ℤ) + kw.1 - padW = ow.1)
  · simp only [h]; exact continuous_const.mul (by fun_prop)
  · simp only [h]; exact continuous_const

/-- Transposed-convolution adjointness: without biases, the Euclidean spatial-channel inner
product `∑ oc oh ow, y oc oh ow * (T.eval x oc oh ow)` equals
`∑ ic ih iw, T.adjointConv2d.eval y ic ih iw * x ic ih iw`. -/
theorem inner_eval_zeroBias_eq_conv2d
    (T : ConvTranspose2dSpec inCh outCh inH inW outH outW kH kW strideH strideW padH padW)
    (hb : T.bias = 0)
    (x : Fin inCh → Fin inH → Fin inW → ℝ)
    (y : Fin outCh → Fin outH → Fin outW → ℝ) :
    (∑ oc : Fin outCh, ∑ oh : Fin outH, ∑ ow : Fin outW, y oc oh ow * T.eval x oc oh ow) =
      ∑ ic : Fin inCh, ∑ ih : Fin inH, ∑ iw : Fin inW,
        T.adjointConv2d.eval y ic ih iw * x ic ih iw := by
  have h1 : ∀ oc : Fin outCh,
      (∑ oh, ∑ ow, y oc oh ow * T.eval x oc oh ow) =
      ∑ ic, ∑ ih, ∑ iw, ∑ kh, ∑ kw, ∑ oh, ∑ ow,
        if ((strideH * ih.1 : ℤ) + kh.1 - padH = oh.1) ∧
            ((strideW * iw.1 : ℤ) + kw.1 - padW = ow.1) then
          (T.weight oc ic kh kw * y oc oh ow) * x ic ih iw else 0 := fun oc ↦ by
    simp only [eval_apply, hb, Pi.zero_apply, add_zero, Finset.mul_sum]
    have hmul : ∀ oh ow ic ih iw kh kw,
        (y oc oh ow * if ((strideH * ih.1 : ℤ) + kh.1 - padH = oh.1) ∧
            ((strideW * iw.1 : ℤ) + kw.1 - padW = ow.1) then
          T.weight oc ic kh kw * x ic ih iw else 0) =
        (if ((strideH * ih.1 : ℤ) + kh.1 - padH = oh.1) ∧
            ((strideW * iw.1 : ℤ) + kw.1 - padW = ow.1) then
          (T.weight oc ic kh kw * y oc oh ow) * x ic ih iw else 0) := fun _ _ _ _ _ _ _ ↦ by
      split_ifs <;> ring
    simp_rw [hmul]
    have hstep : ∀ oh : Fin outH,
        (∑ ow, ∑ ic, ∑ ih, ∑ iw, ∑ kh, ∑ kw,
          if ((strideH * ih.1 : ℤ) + kh.1 - padH = oh.1) ∧
              ((strideW * iw.1 : ℤ) + kw.1 - padW = ow.1) then
            (T.weight oc ic kh kw * y oc oh ow) * x ic ih iw else 0) =
        ∑ ic, ∑ ih, ∑ iw, ∑ kh, ∑ kw, ∑ ow,
          if ((strideH * ih.1 : ℤ) + kh.1 - padH = oh.1) ∧
              ((strideW * iw.1 : ℤ) + kw.1 - padW = ow.1) then
            (T.weight oc ic kh kw * y oc oh ow) * x ic ih iw else 0 := fun oh ↦ sum_swap5 _
    simp_rw [hstep]
    exact sum_swap5 _
  simp_rw [h1]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ic _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ih _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun iw _ ↦ ?_
  rw [Conv2dSpec.eval_apply, bias_adjointConv2d, Pi.zero_apply, add_zero, Finset.sum_mul]
  refine Finset.sum_congr rfl fun oc _ ↦ ?_; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun kh _ ↦ ?_; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun kw _ ↦ ?_
  dsimp only
  split_ifs with h
  · rw [weight_adjointConv2d]
    let oh0 : Fin outH := ⟨((strideH * ih.1 : ℤ) + kh.1 - padH).toNat, by omega⟩
    let ow0 : Fin outW := ⟨((strideW * iw.1 : ℤ) + kw.1 - padW).toNat, by omega⟩
    rw [Finset.sum_eq_single oh0]
    · rw [Finset.sum_eq_single ow0]
      · have heqH : (strideH * ih.1 : ℤ) + kh.1 - padH = oh0.1 := by dsimp [oh0]; omega
        have heqW : (strideW * iw.1 : ℤ) + kw.1 - padW = ow0.1 := by dsimp [ow0]; omega
        simp only [heqH, heqW, and_self, ↓reduceIte, Int.toNat_natCast, Fin.eta]
      · intro ow _ hne
        have hneW : (strideW * iw.1 : ℤ) + kw.1 - padW ≠ ow.1 := fun heq ↦
          hne (Fin.ext (by dsimp [ow0]; omega))
        simp [hneW]
      · intro hmem; exact (hmem (Finset.mem_univ ow0)).elim
    · intro oh _ hne
      refine Finset.sum_eq_zero fun ow _ ↦ ?_
      have hneH : (strideH * ih.1 : ℤ) + kh.1 - padH ≠ oh.1 := fun heq ↦
        hne (Fin.ext (by dsimp [oh0]; omega))
      simp [hneH]
    · intro hmem; exact (hmem (Finset.mem_univ oh0)).elim
  · rw [zero_mul]
    refine Finset.sum_eq_zero fun oh _ ↦ Finset.sum_eq_zero fun ow _ ↦ ?_
    have hfalse : ¬ (((strideH * ih.1 : ℤ) + kh.1 - padH = oh.1) ∧
        ((strideW * iw.1 : ℤ) + kw.1 - padW = ow.1)) := by omega
    simp [hfalse]

end ConvTranspose2dSpec

end Conv2d

/-! ### 2D Residual Decoder (`2dCNNResi`) and `POD-2dCNNResi` -/

section CnnResi2dAndPod

/-- 2D residual block `2dResiblock(x) = ReLU(x + conv2(ReLU(conv1(x))))`. -/
@[ext]
structure ResiBlock2d (ch height width kH kW padH padW : ℕ) where
  /-- First 2D convolutional layer. -/
  conv1 : Conv2dSpec ch ch height width height width kH kW 1 1 padH padW
  /-- Second 2D convolutional layer. -/
  conv2 : Conv2dSpec ch ch height width height width kH kW 1 1 padH padW

namespace ResiBlock2d

variable {ch height width kH kW padH padW : ℕ}

/-- Scalar parameter count of a `ResiBlock2d`. -/
def paramCount (B : ResiBlock2d ch height width kH kW padH padW) : ℕ :=
  B.conv1.paramCount + B.conv2.paramCount

@[simp, grind =] lemma paramCount_eq (B : ResiBlock2d ch height width kH kW padH padW) :
    B.paramCount = B.conv1.paramCount + B.conv2.paramCount := rfl

/-- Evaluation of `ResiBlock2d`: `ReLU(x + conv2(ReLU(conv1(x))))`. -/
def eval (B : ResiBlock2d ch height width kH kW padH padW)
    (x : Fin ch → Fin height → Fin width → ℝ) : Fin ch → Fin height → Fin width → ℝ :=
  fun oc oh ow ↦
    relu (x oc oh ow + B.conv2.eval (fun c ih iw ↦ relu (B.conv1.eval x c ih iw)) oc oh ow)

theorem eval_def (B : ResiBlock2d ch height width kH kW padH padW)
    (x : Fin ch → Fin height → Fin width → ℝ) :
    B.eval x = fun oc oh ow ↦ relu (x oc oh ow +
      B.conv2.eval (fun c ih iw ↦ relu (B.conv1.eval x c ih iw)) oc oh ow) := rfl

@[simp, grind =] lemma eval_apply (B : ResiBlock2d ch height width kH kW padH padW)
    (x : Fin ch → Fin height → Fin width → ℝ) (oc : Fin ch) (oh : Fin height) (ow : Fin width) :
    B.eval x oc oh ow = relu (x oc oh ow +
      B.conv2.eval (fun c ih iw ↦ relu (B.conv1.eval x c ih iw)) oc oh ow) := rfl

/-- Every `ResiBlock2d` evaluation is continuous. -/
theorem continuous_eval (B : ResiBlock2d ch height width kH kW padH padW) : Continuous B.eval := by
  have hmid : Continuous (fun x : Fin ch → Fin height → Fin width → ℝ ↦
      fun c ih iw ↦ relu (B.conv1.eval x c ih iw)) :=
    continuous_pi fun c ↦ continuous_pi fun ih ↦ continuous_pi fun iw ↦
      continuous_relu.comp ((continuous_apply iw).comp ((continuous_apply ih).comp
        ((continuous_apply c).comp B.conv1.continuous_eval)))
  have hconv2 := B.conv2.continuous_eval.comp hmid
  refine continuous_pi fun oc ↦ continuous_pi fun oh ↦ continuous_pi fun ow ↦
    continuous_relu.comp ?_
  exact (((continuous_apply ow).comp (continuous_apply oh)).comp (continuous_apply oc)).add
    (((continuous_apply ow).comp (continuous_apply oh)).comp ((continuous_apply oc).comp hconv2))

end ResiBlock2d

/-- 2D upsampling block consisting of a `ConvTranspose2dSpec` followed by two sequential
`ResiBlock2d` layers. -/
@[ext]
structure UpBlock2d (inCh outCh inH inW outH outW kH kW strideH strideW padH padW
    rKH rKW rPadH rPadW : ℕ) where
  /-- 2D transposed convolution upsampling layer. -/
  upConv : ConvTranspose2dSpec inCh outCh inH inW outH outW kH kW strideH strideW padH padW
  /-- First sequential 2D residual block at `(outCh, outH, outW)`. -/
  resi1 : ResiBlock2d outCh outH outW rKH rKW rPadH rPadW
  /-- Second sequential 2D residual block at `(outCh, outH, outW)`. -/
  resi2 : ResiBlock2d outCh outH outW rKH rKW rPadH rPadW

namespace UpBlock2d

variable {inCh outCh inH inW outH outW kH kW strideH strideW padH padW rKH rKW rPadH rPadW : ℕ}

/-- Scalar parameter count of an `UpBlock2d`. -/
def paramCount (U : UpBlock2d inCh outCh inH inW outH outW kH kW strideH strideW padH padW
    rKH rKW rPadH rPadW) : ℕ :=
  U.upConv.paramCount + U.resi1.paramCount + U.resi2.paramCount

@[simp, grind =] lemma paramCount_eq
    (U : UpBlock2d inCh outCh inH inW outH outW kH kW strideH strideW padH padW
      rKH rKW rPadH rPadW) :
    U.paramCount = U.upConv.paramCount + U.resi1.paramCount + U.resi2.paramCount := rfl

/-- Evaluation of `UpBlock2d`: `ConvTranspose2dSpec` followed by two sequential `ResiBlock2d`s. -/
def eval (U : UpBlock2d inCh outCh inH inW outH outW kH kW strideH strideW padH padW
    rKH rKW rPadH rPadW)
    (x : Fin inCh → Fin inH → Fin inW → ℝ) : Fin outCh → Fin outH → Fin outW → ℝ :=
  U.resi2.eval (U.resi1.eval (U.upConv.eval x))

theorem eval_def (U : UpBlock2d inCh outCh inH inW outH outW kH kW strideH strideW padH padW
    rKH rKW rPadH rPadW)
    (x : Fin inCh → Fin inH → Fin inW → ℝ) :
    U.eval x = U.resi2.eval (U.resi1.eval (U.upConv.eval x)) := rfl

@[simp, grind =] lemma eval_apply
    (U : UpBlock2d inCh outCh inH inW outH outW kH kW strideH strideW padH padW
      rKH rKW rPadH rPadW)
    (x : Fin inCh → Fin inH → Fin inW → ℝ) (oc : Fin outCh) (oh : Fin outH) (ow : Fin outW) :
    U.eval x oc oh ow = U.resi2.eval (U.resi1.eval (U.upConv.eval x)) oc oh ow := rfl

/-- Every `UpBlock2d` evaluation is continuous. -/
theorem continuous_eval (U : UpBlock2d inCh outCh inH inW outH outW kH kW strideH strideW padH padW
    rKH rKW rPadH rPadW) : Continuous U.eval :=
  U.resi2.continuous_eval.comp (U.resi1.continuous_eval.comp U.upConv.continuous_eval)

end UpBlock2d

/-- Typed chain of `stages` sequential 2D upsampling blocks mapping `(inCh, inH, inW)` to
`(outCh, outH, outW)`. -/
inductive UpChain2d : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Type
  /-- Empty 0-stage 2D upsampling chain preserving `(ch, h, w)`. -/
  | nil (ch h w : ℕ) : UpChain2d 0 ch h w ch h w
  /-- Prepending an `UpBlock2d` stage before a `stages`-stage tail chain. -/
  | cons {stages inCh midCh outCh inH midH outH inW midW outW
      kH kW sH sW pH pW rKH rKW rPH rPW : ℕ}
      (head : UpBlock2d inCh midCh inH inW midH midW kH kW sH sW pH pW rKH rKW rPH rPW)
      (tail : UpChain2d stages midCh midH midW outCh outH outW) :
      UpChain2d (stages + 1) inCh inH inW outCh outH outW

namespace UpChain2d

/-- Total learnable scalar parameter count of an `UpChain2d`. -/
def paramCount : {stages inCh inH inW outCh outH outW : ℕ} →
    UpChain2d stages inCh inH inW outCh outH outW → ℕ
  | _, _, _, _, _, _, _, nil _ _ _ => 0
  | _, _, _, _, _, _, _, cons head tail => head.paramCount + tail.paramCount

@[simp, grind =] lemma paramCount_nil (ch h w : ℕ) : (nil ch h w).paramCount = 0 := rfl

@[simp, grind =] lemma paramCount_cons {stages inCh midCh outCh inH midH outH inW midW outW
    kH kW sH sW pH pW rKH rKW rPH rPW : ℕ}
    (head : UpBlock2d inCh midCh inH inW midH midW kH kW sH sW pH pW rKH rKW rPH rPW)
    (tail : UpChain2d stages midCh midH midW outCh outH outW) :
    (cons head tail).paramCount = head.paramCount + tail.paramCount := rfl

/-- Sequential forward evaluation of an `UpChain2d`. -/
def eval : {stages inCh inH inW outCh outH outW : ℕ} →
    UpChain2d stages inCh inH inW outCh outH outW →
    (Fin inCh → Fin inH → Fin inW → ℝ) → (Fin outCh → Fin outH → Fin outW → ℝ)
  | _, _, _, _, _, _, _, nil _ _ _, x => x
  | _, _, _, _, _, _, _, cons head tail, x => tail.eval (head.eval x)

@[simp, grind =] lemma eval_nil (ch h w : ℕ) (x : Fin ch → Fin h → Fin w → ℝ) :
    (nil ch h w).eval x = x := rfl

@[simp, grind =] lemma eval_cons {stages inCh midCh outCh inH midH outH inW midW outW
    kH kW sH sW pH pW rKH rKW rPH rPW : ℕ}
    (head : UpBlock2d inCh midCh inH inW midH midW kH kW sH sW pH pW rKH rKW rPH rPW)
    (tail : UpChain2d stages midCh midH midW outCh outH outW)
    (x : Fin inCh → Fin inH → Fin inW → ℝ) :
    (cons head tail).eval x = tail.eval (head.eval x) := rfl

/-- Every `UpChain2d` evaluation is continuous. -/
theorem continuous_eval :
    {stages inCh inH inW outCh outH outW : ℕ} →
      (c : UpChain2d stages inCh inH inW outCh outH outW) → Continuous c.eval
  | _, _, _, _, _, _, _, nil _ _ _ => continuous_id
  | _, _, _, _, _, _, _, cons head tail => (continuous_eval tail).comp head.continuous_eval

end UpChain2d

/-- The `2dCNNResi` decoder mapping `z ∈ ℝ^r` to `ℝ^n` via an initial affine lift, two
sequential `ResiBlock2d`s, three sequential `UpBlock2d` stages, and an affine readout head. -/
structure CnnResi2d (r n : ℕ) where
  /-- Initial channel count entering the 2D residual blocks. -/
  initCh : ℕ
  /-- Initial spatial height. -/
  initH : ℕ
  /-- Initial spatial width. -/
  initW : ℕ
  /-- Kernel height of the two initial 2D residual blocks. -/
  rKH : ℕ
  /-- Kernel width of the two initial 2D residual blocks. -/
  rKW : ℕ
  /-- Vertical padding of the two initial 2D residual blocks. -/
  rPadH : ℕ
  /-- Horizontal padding of the two initial 2D residual blocks. -/
  rPadW : ℕ
  /-- Channel count exiting the 3 upsampling blocks. -/
  midCh : ℕ
  /-- Spatial height exiting the 3 upsampling blocks. -/
  midH : ℕ
  /-- Spatial width exiting the 3 upsampling blocks. -/
  midW : ℕ
  /-- Affine lift from `ℝ^r` to the initial flattened tensor `ℝ^(initCh * (initH * initW))`. -/
  inProj : AffineLayer r (initCh * (initH * initW))
  /-- First initial 2D residual block. -/
  initResi1 : ResiBlock2d initCh initH initW rKH rKW rPadH rPadW
  /-- Second initial 2D residual block. -/
  initResi2 : ResiBlock2d initCh initH initW rKH rKW rPadH rPadW
  /-- Three sequential 2D upsampling blocks. -/
  upBlocks : UpChain2d 3 initCh initH initW midCh midH midW
  /-- Final affine readout mapping flattened features `ℝ^(midCh * (midH * midW))` to `ℝ^n`. -/
  head : AffineLayer (midCh * (midH * midW)) n

namespace CnnResi2d

variable {r n : ℕ}

/-- Total learnable scalar parameter count of a `CnnResi2d` decoder. -/
def paramCount (D : CnnResi2d r n) : ℕ :=
  D.inProj.paramCount + D.initResi1.paramCount + D.initResi2.paramCount +
    D.upBlocks.paramCount + D.head.paramCount

@[simp, grind =] lemma paramCount_eq (D : CnnResi2d r n) :
    D.paramCount = D.inProj.paramCount + D.initResi1.paramCount + D.initResi2.paramCount +
      D.upBlocks.paramCount + D.head.paramCount := rfl

/-- Forward decoder map `ℝ^r → ℝ^n` realized by `CnnResi2d`. -/
def eval (D : CnnResi2d r n) (z : Fin r → ℝ) : Fin n → ℝ :=
  let x0 : Fin D.initCh → Fin D.initH → Fin D.initW → ℝ :=
    fun c ↦ blockVec (blockVec (D.inProj.eval z) c)
  let x1 := D.upBlocks.eval (D.initResi2.eval (D.initResi1.eval x0))
  D.head.eval (concatVec fun c ↦ concatVec (x1 c))

theorem eval_def (D : CnnResi2d r n) (z : Fin r → ℝ) :
    D.eval z = D.head.eval (concatVec fun c ↦ concatVec (D.upBlocks.eval
      (D.initResi2.eval (D.initResi1.eval
        fun c' ↦ blockVec (blockVec (D.inProj.eval z) c'))) c)) := rfl

@[simp, grind =] lemma eval_apply (D : CnnResi2d r n) (z : Fin r → ℝ) (i : Fin n) :
    D.eval z i = D.head.eval (concatVec fun c ↦ concatVec (D.upBlocks.eval
      (D.initResi2.eval (D.initResi1.eval
        fun c' ↦ blockVec (blockVec (D.inProj.eval z) c'))) c)) i := rfl

/-- Every `CnnResi2d` decoder defines a continuous map `(Fin r → ℝ) → (Fin n → ℝ)`. -/
theorem continuous_eval (D : CnnResi2d r n) : Continuous D.eval := by
  have hx0 : Continuous (fun z : Fin r → ℝ ↦
      fun c : Fin D.initCh ↦ blockVec (blockVec (D.inProj.eval z) c)) :=
    continuous_pi fun c ↦ continuous_blockVec.comp
      ((continuous_apply c).comp (continuous_blockVec.comp D.inProj.continuous_eval))
  have hx1 := D.upBlocks.continuous_eval.comp (D.initResi2.continuous_eval.comp
    (D.initResi1.continuous_eval.comp hx0))
  have hflat : Continuous (fun y : Fin D.midCh → Fin D.midH → Fin D.midW → ℝ ↦
      concatVec fun c ↦ concatVec (y c)) :=
    continuous_concatVec.comp (continuous_pi fun c ↦
      continuous_concatVec.comp (continuous_apply c))
  exact D.head.continuous_eval.comp (hflat.comp hx1)

end CnnResi2d

/-- The `POD-2dCNNResi` surrogate error decoder `z ↦ V₀ *ᵥ decoder(z)` combining a POD error
basis `V₀ ∈ ℝ^{n × r₀}` with a reduced-output `CnnResi2d r r₀` decoder. -/
@[ext]
structure PodCnnResi2d (r r₀ n : ℕ) where
  /-- POD error basis matrix `V₀ ∈ ℝ^{n × r₀}`. -/
  basis : Matrix (Fin n) (Fin r₀) ℝ
  /-- 2D CNN residual decoder predicting POD coefficients `ê(z) ∈ ℝ^{r₀}`. -/
  decoder : CnnResi2d r r₀

namespace PodCnnResi2d

variable {r r₀ n : ℕ}

/-- Scalar parameter count of a `PodCnnResi2d` decoder (`basis` is fixed by SVD). -/
def paramCount (P : PodCnnResi2d r r₀ n) : ℕ := P.decoder.paramCount

@[simp, grind =] lemma paramCount_eq (P : PodCnnResi2d r r₀ n) :
    P.paramCount = P.decoder.paramCount := rfl

/-- Forward map `z ↦ P.basis.mulVec (P.decoder.eval z)` reconstructing the full error vector. -/
def eval (P : PodCnnResi2d r r₀ n) (z : Fin r → ℝ) : Fin n → ℝ :=
  P.basis.mulVec (P.decoder.eval z)

theorem eval_def (P : PodCnnResi2d r r₀ n) (z : Fin r → ℝ) :
    P.eval z = P.basis.mulVec (P.decoder.eval z) := rfl

@[simp, grind =] lemma eval_apply (P : PodCnnResi2d r r₀ n) (z : Fin r → ℝ) (i : Fin n) :
    P.eval z i = (P.basis.mulVec (P.decoder.eval z)) i := rfl

/-- Every `PodCnnResi2d` decoder defines a continuous map `(Fin r → ℝ) → (Fin n → ℝ)`. -/
theorem continuous_eval (P : PodCnnResi2d r r₀ n) : Continuous P.eval := by
  refine continuous_pi fun i ↦ ?_
  change Continuous fun z ↦ ∑ j : Fin r₀, P.basis i j * P.decoder.eval z j
  exact continuous_finsetSum _ fun j _ ↦
    continuous_const.mul ((continuous_apply j).comp P.decoder.continuous_eval)

/-- When `Matrix.IsQOrthonormal 1 P.basis`, the discrete `ℓ²` norm of the reconstructed error
equals the `ℓ²` norm of the predicted POD coefficients. -/
theorem l2GridNorm_eval_eq (P : PodCnnResi2d r r₀ n) (hV : Matrix.IsQOrthonormal 1 P.basis)
    (z : Fin r → ℝ) :
    NumericalAnalysis.l2GridNorm (P.eval z) = NumericalAnalysis.l2GridNorm (P.decoder.eval z) := by
  have hsq : ∀ {m : ℕ} (u : Fin m → ℝ),
      NumericalAnalysis.l2GridNorm u = Real.sqrt (dotProduct u u) := fun u ↦ by
    rw [NumericalAnalysis.l2GridNorm_def]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [sq]
  rw [hsq (P.eval z), hsq (P.decoder.eval z), eval_def, ← Matrix.qNormSq_one, ← Matrix.qNorm_def]
  exact hV.qNorm_mulVec (P.decoder.eval z)

/-- Explicit readout-layer parameter savings of `POD-2dCNNResi`: compressing the final readout
dimension from `n` to `r₀ < n` over `0 < hidden` strictly reduces the readout `AffineLayer`
parameter count. -/
theorem readout_paramCount_lt {hidden : ℕ} (hhidden : 0 < hidden) (hr : r₀ < n)
    (W₀ : Matrix (Fin r₀) (Fin hidden) ℝ) (b₀ : Fin r₀ → ℝ)
    (W₁ : Matrix (Fin n) (Fin hidden) ℝ) (b₁ : Fin n → ℝ) :
    AffineLayer.paramCount ⟨W₀, b₀⟩ < AffineLayer.paramCount ⟨W₁, b₁⟩ := by
  simp only [AffineLayer.paramCount_eq]
  exact Nat.mul_lt_mul_of_pos_right hr (Nat.add_pos_left hhidden 1)

end PodCnnResi2d

section Sample2d

private lemma conv2d_nonneg {inCh outCh h w kH kW pH pW : ℕ}
    (L : Conv2dSpec inCh outCh h w h w kH kW 1 1 pH pW)
    (hw : ∀ oc ic kh kw, 0 ≤ L.weight oc ic kh kw) (hb : ∀ oc, 0 ≤ L.bias oc)
    {x : Fin inCh → Fin h → Fin w → ℝ} (hx : ∀ c i j, 0 ≤ x c i j)
    (oc : Fin outCh) (oh : Fin h) (ow : Fin w) : 0 ≤ L.eval x oc oh ow := by
  rw [Conv2dSpec.eval_apply]
  refine add_nonneg (sum_nonneg_univ fun ic ↦ sum_nonneg_univ fun kh ↦
    sum_nonneg_univ fun kw ↦ ?_) (hb oc)
  dsimp only; split_ifs
  · exact mul_nonneg (hw oc ic kh kw) (hx ic _ _)
  · exact le_rfl

private lemma resiBlock2d_pos_zero {ch h w kH kW pH pW : ℕ}
    (B : ResiBlock2d ch h w kH kW pH pW) (hc : 0 < ch) (hh : 0 < h) (hw : 0 < w)
    (hw2 : ∀ oc ic kh kw, 0 ≤ B.conv2.weight oc ic kh kw) (hb2 : ∀ oc, 0 ≤ B.conv2.bias oc)
    {x : Fin ch → Fin h → Fin w → ℝ} (h0 : 0 < x ⟨0, hc⟩ ⟨0, hh⟩ ⟨0, hw⟩) :
    (∀ c i j, 0 ≤ B.eval x c i j) ∧ 0 < B.eval x ⟨0, hc⟩ ⟨0, hh⟩ ⟨0, hw⟩ := by
  refine ⟨fun c i j ↦ relu_nonneg _, ?_⟩
  rw [ResiBlock2d.eval_apply]
  have hc2 := conv2d_nonneg B.conv2 hw2 hb2
    (fun c i j ↦ relu_nonneg (B.conv1.eval x c i j)) ⟨0, hc⟩ ⟨0, hh⟩ ⟨0, hw⟩
  have hpos := add_pos_of_pos_of_nonneg h0 hc2
  change 0 < relu (x ⟨0, hc⟩ ⟨0, hh⟩ ⟨0, hw⟩ +
    B.conv2.eval (fun c ih iw ↦ relu (B.conv1.eval x c ih iw)) ⟨0, hc⟩ ⟨0, hh⟩ ⟨0, hw⟩)
  rw [relu_eq_self_of_nonneg hpos.le]; exact hpos

private lemma convTranspose2d_pos_zero {inCh outCh inH inW outH outW kH kW sH sW : ℕ}
    (T : ConvTranspose2dSpec inCh outCh inH inW outH outW kH kW sH sW 0 0)
    (hinC : 0 < inCh) (houtC : 0 < outCh) (hinH : 0 < inH) (hinW : 0 < inW)
    (houtH : 0 < outH) (houtW : 0 < outW) (hkH : 0 < kH) (hkW : 0 < kW)
    (hw : ∀ oc ic kh kw, 0 ≤ T.weight oc ic kh kw) (hb : ∀ oc, 0 ≤ T.bias oc)
    (hw0 : 0 < T.weight ⟨0, houtC⟩ ⟨0, hinC⟩ ⟨0, hkH⟩ ⟨0, hkW⟩)
    {x : Fin inCh → Fin inH → Fin inW → ℝ} (hx : ∀ c i j, 0 ≤ x c i j)
    (h0 : 0 < x ⟨0, hinC⟩ ⟨0, hinH⟩ ⟨0, hinW⟩) :
    (∀ c i j, 0 ≤ T.eval x c i j) ∧ 0 < T.eval x ⟨0, houtC⟩ ⟨0, houtH⟩ ⟨0, houtW⟩ := by
  have ht_nn : ∀ c i j, 0 ≤ T.eval x c i j := fun c i j ↦ by
    rw [ConvTranspose2dSpec.eval_apply]
    refine add_nonneg (sum_nonneg_univ fun ic ↦ sum_nonneg_univ fun ih ↦
      sum_nonneg_univ fun iw ↦ sum_nonneg_univ fun kh ↦ sum_nonneg_univ fun kw ↦ ?_) (hb c)
    split_ifs
    · exact mul_nonneg (hw c ic kh kw) (hx ic ih iw)
    · exact le_rfl
  refine ⟨ht_nn, ?_⟩
  rw [ConvTranspose2dSpec.eval_apply]
  let term : Fin inCh → Fin inH → Fin inW → Fin kH → Fin kW → ℝ := fun ic ih iw kh kw ↦
    if ((sH * ih.1 : ℤ) + kh.1 - (0 : ℕ) = (⟨0, houtH⟩ : Fin outH).1) ∧
        ((sW * iw.1 : ℤ) + kw.1 - (0 : ℕ) = (⟨0, houtW⟩ : Fin outW).1) then
      T.weight ⟨0, houtC⟩ ic kh kw * x ic ih iw else 0
  have ht : ∀ ic ih iw kh kw, 0 ≤ term ic ih iw kh kw := fun ic ih iw kh kw ↦ by
    dsimp [term]; split_ifs <;> [exact mul_nonneg (hw _ _ _ _) (hx _ _ _); exact le_rfl]
  have hle5 := single_le_sum_univ (term ⟨0, hinC⟩ ⟨0, hinH⟩ ⟨0, hinW⟩ ⟨0, hkH⟩)
    (ht _ _ _ _) ⟨0, hkW⟩
  have hle4 := single_le_sum_univ (fun kh ↦ ∑ kw, term ⟨0, hinC⟩ ⟨0, hinH⟩ ⟨0, hinW⟩ kh kw)
    (fun kh ↦ sum_nonneg_univ (ht _ _ _ kh)) ⟨0, hkH⟩
  have hle3 := single_le_sum_univ (fun iw ↦ ∑ kh, ∑ kw, term ⟨0, hinC⟩ ⟨0, hinH⟩ iw kh kw)
    (fun iw ↦ sum_nonneg_univ fun kh ↦ sum_nonneg_univ (ht _ _ iw kh)) ⟨0, hinW⟩
  have hle2 := single_le_sum_univ (fun ih ↦ ∑ iw, ∑ kh, ∑ kw, term ⟨0, hinC⟩ ih iw kh kw)
    (fun ih ↦ sum_nonneg_univ fun iw ↦ sum_nonneg_univ fun kh ↦ sum_nonneg_univ (ht _ ih iw kh))
    ⟨0, hinH⟩
  have hle1 := single_le_sum_univ
    (fun ic ↦ ∑ ih, ∑ iw, ∑ kh, ∑ kw, term ic ih iw kh kw)
    (fun ic ↦ sum_nonneg_univ fun ih ↦ sum_nonneg_univ fun iw ↦
      sum_nonneg_univ fun kh ↦ sum_nonneg_univ (ht ic ih iw kh)) ⟨0, hinC⟩
  have hle := hle5.trans (hle4.trans (hle3.trans (hle2.trans hle1)))
  have hcond : ((sH * (⟨0, hinH⟩ : Fin inH).1 : ℤ) + (⟨0, hkH⟩ : Fin kH).1 - (0 : ℕ) =
        (⟨0, houtH⟩ : Fin outH).1) ∧
      ((sW * (⟨0, hinW⟩ : Fin inW).1 : ℤ) + (⟨0, hkW⟩ : Fin kW).1 - (0 : ℕ) =
        (⟨0, houtW⟩ : Fin outW).1) := by simp
  dsimp only [term] at hle
  simp only [hcond, and_self, ↓reduceIte] at hle
  linarith [mul_pos hw0 h0, hb ⟨0, houtC⟩]

/-- Concrete non-degenerate `POD-2dCNNResi` decoder (`r = 10`, `r₀ = 16`, `n = 32`) with an
orthonormal POD error basis `V₀ ∈ ℝ^{32 × 16}`, two initial `ResiBlock2d`s, and three `UpBlock2d`
stages (`2×2 → 4×4 → 8×8 → 16×16`). -/
noncomputable def samplePodCnnResi2d : PodCnnResi2d 10 16 32 where
  basis := Matrix.of fun i j ↦
    if i.1 = 2 * j.1 ∨ i.1 = 2 * j.1 + 1 then (Real.sqrt 2)⁻¹ else 0
  decoder :=
    { initCh := 4
      initH := 2
      initW := 2
      rKH := 3
      rKW := 3
      rPadH := 1
      rPadW := 1
      midCh := 1
      midH := 16
      midW := 16
      inProj := ⟨Matrix.of fun _ _ ↦ 1, 0⟩
      initResi1 :=
        let mkConv : Conv2dSpec 4 4 2 2 2 2 3 3 1 1 1 1 :=
          { weight := fun _ _ kh kw ↦ if kh.1 = 1 ∧ kw.1 = 1 then (1 / 2 : ℝ) else (1 / 16 : ℝ)
            bias := 0 }
        ⟨mkConv, mkConv⟩
      initResi2 :=
        let mkConv : Conv2dSpec 4 4 2 2 2 2 3 3 1 1 1 1 :=
          { weight := fun _ _ kh kw ↦ if kh.1 = 1 ∧ kw.1 = 1 then (1 / 2 : ℝ) else (1 / 16 : ℝ)
            bias := 0 }
        ⟨mkConv, mkConv⟩
      upBlocks :=
        let mkConv (ic oc h w : ℕ) : Conv2dSpec ic oc h w h w 3 3 1 1 1 1 :=
          { weight := fun _ _ kh kw ↦ if kh.1 = 1 ∧ kw.1 = 1 then (1 / 2 : ℝ) else (1 / 16 : ℝ)
            bias := 0 }
        let mkResi (ch h w : ℕ) : ResiBlock2d ch h w 3 3 1 1 :=
          ⟨mkConv ch ch h w, mkConv ch ch h w⟩
        let mkUp (ic oc ih iw : ℕ) :
            UpBlock2d ic oc ih iw (2 * ih) (2 * iw) 2 2 2 2 0 0 3 3 1 1 :=
          { upConv := { weight := fun _ _ _ _ ↦ 1, bias := 0 }
            resi1 := mkResi oc (2 * ih) (2 * iw)
            resi2 := mkResi oc (2 * ih) (2 * iw) }
        UpChain2d.cons (mkUp 4 4 2 2)
          (UpChain2d.cons (mkUp 4 2 4 4)
            (UpChain2d.cons (mkUp 2 1 8 8)
              (UpChain2d.nil 1 16 16)))
      head := ⟨Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0, 0⟩ }

/-- The POD basis matrix of `samplePodCnnResi2d` is orthonormal (`V₀ᵀ V₀ = I₁₆`). -/
theorem samplePodCnnResi2d_basis_isQOrthonormal :
    Matrix.IsQOrthonormal 1 samplePodCnnResi2d.basis := by
  rw [Matrix.isQOrthonormal_def]; ext a b
  rw [Matrix.mul_one, Matrix.mul_apply]
  by_cases hab : a = b
  · subst hab
    let k0 : Fin 32 := ⟨2 * a.1, by omega⟩
    let k1 : Fin 32 := ⟨2 * a.1 + 1, by omega⟩
    have hk01 : k0 ≠ k1 := fun h ↦ by have := congrArg Fin.val h; dsimp [k0, k1] at this; omega
    have hsum : (∑ k : Fin 32,
          samplePodCnnResi2d.basis.transpose a k * samplePodCnnResi2d.basis k a) =
        samplePodCnnResi2d.basis.transpose a k0 * samplePodCnnResi2d.basis k0 a +
          samplePodCnnResi2d.basis.transpose a k1 * samplePodCnnResi2d.basis k1 a := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0)]; congr 1
      rw [Finset.sum_eq_single k1]
      · intro k hk hne; rw [Finset.mem_erase] at hk
        have hnot : ¬ (k.1 = 2 * a.1 ∨ k.1 = 2 * a.1 + 1) := by
          rintro (he | he)
          · exact hk.1 (Fin.ext (by dsimp [k0]; omega))
          · exact hne (Fin.ext (by dsimp [k1]; omega))
        simp [samplePodCnnResi2d, hnot]
      · intro hmem; exact (hmem (Finset.mem_erase.mpr ⟨hk01.symm, Finset.mem_univ k1⟩)).elim
    rw [hsum, Matrix.one_apply_eq]
    have hk0v : samplePodCnnResi2d.basis k0 a = (Real.sqrt 2)⁻¹ := by simp [samplePodCnnResi2d, k0]
    have hk1v : samplePodCnnResi2d.basis k1 a = (Real.sqrt 2)⁻¹ := by simp [samplePodCnnResi2d, k1]
    simp only [Matrix.transpose_apply, hk0v, hk1v]
    have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    linarith
  · rw [Matrix.one_apply_ne hab]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
    by_cases ha : k.1 = 2 * a.1 ∨ k.1 = 2 * a.1 + 1
    · have hb : ¬ (k.1 = 2 * b.1 ∨ k.1 = 2 * b.1 + 1) := by omega
      simp [samplePodCnnResi2d, hb]
    · simp [samplePodCnnResi2d, ha]

/-- Non-vacuity check: `samplePodCnnResi2d` produces a nonzero output on `fun _ ↦ 1`. -/
theorem samplePodCnnResi2d_eval_ne_zero : samplePodCnnResi2d.eval (fun _ ↦ 1) ≠ 0 := by
  let z : Fin 10 → ℝ := fun _ ↦ 1
  let x0 : Fin 4 → Fin 2 → Fin 2 → ℝ :=
    fun c ↦ blockVec (blockVec (samplePodCnnResi2d.decoder.inProj.eval z) c)
  have hx0_eq : ∀ c i j, x0 c i j = 10 := fun c i j ↦ by
    simp only [x0, blockVec_apply, AffineLayer.eval_apply, samplePodCnnResi2d, Matrix.mulVec,
      dotProduct, Matrix.of_apply, z, mul_one, Pi.zero_apply, add_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]; norm_num
  let mkConv (ic oc h w : ℕ) : Conv2dSpec ic oc h w h w 3 3 1 1 1 1 :=
    { weight := fun _ _ kh kw ↦ if kh.1 = 1 ∧ kw.1 = 1 then (1 / 2 : ℝ) else (1 / 16 : ℝ)
      bias := 0 }
  let mkResi (ch h w : ℕ) : ResiBlock2d ch h w 3 3 1 1 :=
    ⟨mkConv ch ch h w, mkConv ch ch h w⟩
  let mkUp (ic oc ih iw : ℕ) :
      UpBlock2d ic oc ih iw (2 * ih) (2 * iw) 2 2 2 2 0 0 3 3 1 1 :=
    { upConv := { weight := fun _ _ _ _ ↦ 1, bias := 0 }
      resi1 := mkResi oc (2 * ih) (2 * iw)
      resi2 := mkResi oc (2 * ih) (2 * iw) }
  have resiStep : ∀ (ch h w : ℕ) (hc : 0 < ch) (hh : 0 < h) (hw : 0 < w)
      (y : Fin ch → Fin h → Fin w → ℝ) (hy0 : 0 < y ⟨0, hc⟩ ⟨0, hh⟩ ⟨0, hw⟩),
      (∀ c i j, 0 ≤ (mkResi ch h w).eval y c i j) ∧
        0 < (mkResi ch h w).eval y ⟨0, hc⟩ ⟨0, hh⟩ ⟨0, hw⟩ := by
    intro ch h w hc hh hw y hy0
    exact resiBlock2d_pos_zero (mkResi ch h w) hc hh hw
      (fun _ _ _ _ ↦ by dsimp [mkResi, mkConv]; split_ifs <;> norm_num) (fun _ ↦ le_rfl) hy0
  have upStep : ∀ (ic oc ih iw : ℕ)
      (hiC : 0 < ic) (hoC : 0 < oc) (hiH : 0 < ih) (hiW : 0 < iw)
      (y : Fin ic → Fin ih → Fin iw → ℝ) (hy : ∀ c i j, 0 ≤ y c i j)
      (hy0 : 0 < y ⟨0, hiC⟩ ⟨0, hiH⟩ ⟨0, hiW⟩),
      (∀ c i j, 0 ≤ (mkUp ic oc ih iw).eval y c i j) ∧
        0 < (mkUp ic oc ih iw).eval y ⟨0, hoC⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ := by
    intro ic oc ih iw hiC hoC hiH hiW y hy hy0
    obtain ⟨ht_nn, ht_0⟩ := convTranspose2d_pos_zero (mkUp ic oc ih iw).upConv hiC hoC hiH hiW
      (by omega) (by omega) (by decide) (by decide)
      (fun _ _ _ _ ↦ by dsimp [mkUp]; norm_num) (fun _ ↦ le_rfl)
      (by dsimp [mkUp]; norm_num) hy hy0
    obtain ⟨_, hr1_0⟩ := resiStep oc (2 * ih) (2 * iw) hoC (by omega) (by omega) _ ht_0
    exact resiStep oc (2 * ih) (2 * iw) hoC (by omega) (by omega) _ hr1_0
  obtain ⟨hr1_nn, hr1_0⟩ := resiStep 4 2 2 (by decide) (by decide) (by decide) x0
    (by rw [hx0_eq]; norm_num)
  obtain ⟨hr2_nn, hr2_0⟩ := resiStep 4 2 2 (by decide) (by decide) (by decide) _ hr1_0
  obtain ⟨hu1_nn, hu1_0⟩ := upStep 4 4 2 2 (by decide) (by decide) (by decide) (by decide) _
    hr2_nn hr2_0
  obtain ⟨hu2_nn, hu2_0⟩ := upStep 4 2 4 4 (by decide) (by decide) (by decide) (by decide) _
    hu1_nn hu1_0
  obtain ⟨_, hu3_0⟩ := upStep 2 1 8 8 (by decide) (by decide) (by decide) (by decide) _
    hu2_nn hu2_0
  let xMid := (mkUp 2 1 8 8).eval ((mkUp 4 2 4 4).eval ((mkUp 4 4 2 2).eval
    ((mkResi 4 2 2).eval ((mkResi 4 2 2).eval x0))))
  have hxMid_0 : 0 < xMid 0 0 0 := hu3_0
  have heq_mid : samplePodCnnResi2d.decoder.upBlocks.eval
      (samplePodCnnResi2d.decoder.initResi2.eval
        (samplePodCnnResi2d.decoder.initResi1.eval
          (fun c ↦ blockVec (blockVec (samplePodCnnResi2d.decoder.inProj.eval z) c)))) = xMid :=
    rfl
  have hdec0 : samplePodCnnResi2d.decoder.eval z 0 = xMid 0 0 0 := by
    rw [CnnResi2d.eval_apply, AffineLayer.eval_apply, heq_mid, Matrix.mulVec, dotProduct]
    dsimp only [samplePodCnnResi2d]
    rw [Pi.zero_apply, add_zero, Finset.sum_eq_single (0 : Fin (1 * (16 * 16)))]
    · have h0 : (0 : Fin (1 * (16 * 16))) = finProdFinEquiv ((0 : Fin 1), (0 : Fin (16 * 16))) :=
        Fin.ext (by simp [finProdFinEquiv])
      have h0' : (0 : Fin (16 * 16)) = finProdFinEquiv ((0 : Fin 16), (0 : Fin 16)) :=
        Fin.ext (by simp [finProdFinEquiv])
      have hw : (Matrix.of (fun (i : Fin 16) (j : Fin (1 * (16 * 16))) ↦
          if i.1 = j.1 then (1 : ℝ) else 0)) 0 0 = 1 := by simp
      rw [hw, one_mul, h0, concatVec_apply, h0', concatVec_apply]
    · intro j _ hne
      have hj : (0 : ℕ) ≠ j.1 := fun heq ↦ hne (Fin.ext heq.symm)
      simp [hj]
    · intro hmem; exact (hmem (Finset.mem_univ 0)).elim
  intro hzero
  have hval := congrFun hzero 0
  rw [PodCnnResi2d.eval_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single (0 : Fin 16)] at hval
  · have hb0 : samplePodCnnResi2d.basis 0 0 = (Real.sqrt 2)⁻¹ := by simp [samplePodCnnResi2d]
    rw [hb0, hdec0] at hval
    have hpos := mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))) hxMid_0
    simp only [Pi.zero_apply] at hval; linarith
  · intro j _ hne
    have hj : (0 : ℕ) ≠ 2 * j.1 ∧ (0 : ℕ) ≠ 2 * j.1 + 1 := by
      have hvalj : j.1 ≠ 0 := fun h ↦ hne (Fin.ext h); omega
    have hbj : samplePodCnnResi2d.basis 0 j = 0 := by simp [samplePodCnnResi2d, hj.1]
    rw [hbj, zero_mul]
  · intro hmem; exact (hmem (Finset.mem_univ 0)).elim

end Sample2d

end CnnResi2dAndPod

end Papers.arxiv_2605_29769
