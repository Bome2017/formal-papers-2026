module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juntao Wang, Jiwei Jia, Xinliang Liu,
   "Born-Preconditioned Learning for Iterative Neural PDE Solvers", arXiv:2603.18527,
   https://arxiv.org/abs/2603.18527. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CircularConvolution2D
public import PaperLib.NumericalAnalysis.CircularConvolution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2603_18527.RieszMetric

/-!
# Physics-Aware Fourier Neural Operator (PA-FNO) Architecture

This module formalizes Appendix D (`\label{app:architectures}`, `\eqref{eq:pafno_impl}`–
`\eqref{eq:nlfl}`) of Wang, Jia, and Liu, *Born-Preconditioned Learning for Iterative Neural PDE
Solvers* (`arXiv:2603.18527`):

1. **Multichannel 2D grid fields, spatial padding, and inverse truncation (`L1089`)**:
   `GridField2D`, `constPad2D` / `zeroPad2D`, `periodicPad2D` (`NeuralNetwork.circularIndex`),
   `unpad2D`, exact left-inverse identities `unpad2D_constPad2D` and `unpad2D_periodicPad2D`, and
   linearity of `zeroPad2D`, `periodicPad2D`, and `unpad2D`.
2. **Channel-wise 2D LayerNorm and `1 × 1` / `3 × 3` spatial convolutions (`L1078-1089`)**:
   `layerNorm2D` (`NeuralNetwork.layerNormVec`), `conv1x1_2D` (`W_r`, `W_p`, `W^{loc}_θ`), and
   `conv3x3_2D` (`W_a`), with exact linearity of `conv1x1_2D` and `conv3x3_2D`.
3. **Linear and Nonlinear Fourier Layers (`\eqref{eq:lfl}`, `\eqref{eq:nlfl}`) and GELU**:
   `lfl2D` (`𝓕⁻¹(W^F_θ ⊙ 𝓕(x)) + W^{loc}_θ * x` via `Matrix.unitaryDFT2D`) and `realLFL2D`,
   `nlfl2D` / `realNLFL2D`, stacked `nlflStack` (`L1107`), exact linearity of `lfl2D` / `realLFL2D`,
   and `gelu x = x * ∫ t in Set.Iic x, gaussianPDFReal 0 1 t` (`gelu_not_additive`).
4. **Full PA-FNO (`\eqref{eq:pafno_impl}`) and structural residual-linearity theorem**:
   `pafnoLiftCoeff`, `pafnoLiftRes`, `pafnoProj`, `pafno`, `pafno_linear_in_residual`,
   `pafnoLinearMap`, `realPafnoLinearMap`, `pafno_lossBsRiesz_compatibility`, and
   `pafno_joint_witness`.

## Main declarations

- `Papers.arxiv_2603_18527.constPad2D`, `Papers.arxiv_2603_18527.periodicPad2D`,
  `Papers.arxiv_2603_18527.unpad2D_constPad2D`, `Papers.arxiv_2603_18527.unpad2D_periodicPad2D`,
  `Papers.arxiv_2603_18527.layerNorm2D`, `Papers.arxiv_2603_18527.conv1x1_2D`,
  `Papers.arxiv_2603_18527.conv3x3_2D`, `Papers.arxiv_2603_18527.lfl2D_linear`,
  `Papers.arxiv_2603_18527.gelu`, `Papers.arxiv_2603_18527.gelu_not_additive`,
  `Papers.arxiv_2603_18527.pafno`, `Papers.arxiv_2603_18527.pafno_linear_in_residual`,
  `Papers.arxiv_2603_18527.pafnoLinearMap`, `Papers.arxiv_2603_18527.realPafnoLinearMap`,
  `Papers.arxiv_2603_18527.pafno_lossBsRiesz_compatibility`,
  `Papers.arxiv_2603_18527.pafno_joint_witness`.

## Source correspondence

- `main.tex` (`arXiv:2603.18527`): Appendix D (`app:architectures`,
  `L1058-1109`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_18527

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix NNReal

/-! ### 1. Multichannel 2D Grid Fields, Padding, and Truncation (`L1089`) -/

section PaddingAndTruncation

/-- Multichannel 2D spatial field on an `nr × nc` grid with `C` feature channels over `K`. -/
abbrev GridField2D (K : Type*) (nr nc C : ℕ) : Type _ :=
  Fin nr × Fin nc → Fin C → K

/-- Constant spatial boundary padding (`L1089`) embedding an `nr × nc` field into a padded grid of
dimensions `(pr + nr + qr) × (pc + nc + qc)`, filling boundary margins with `c_pad : K`. -/
def constPad2D {K : Type*} (pr nr qr pc nc qc C : ℕ) (c_pad : K)
    (x : GridField2D K nr nc C) :
    GridField2D K (pr + nr + qr) (pc + nc + qc) C :=
  fun p c ↦
    if hr : pr ≤ p.1.1 ∧ p.1.1 < pr + nr then
      if hc : pc ≤ p.2.1 ∧ p.2.1 < pc + nc then
        x (⟨p.1.1 - pr, by omega⟩, ⟨p.2.1 - pc, by omega⟩) c
      else c_pad
    else c_pad

/-- Zero spatial boundary padding (`c_pad = 0`), a special case of `constPad2D`. -/
def zeroPad2D {K : Type*} [Zero K] (pr nr qr pc nc qc C : ℕ)
    (x : GridField2D K nr nc C) :
    GridField2D K (pr + nr + qr) (pc + nc + qc) C :=
  constPad2D pr nr qr pc nc qc C 0 x

/-- Periodic spatial boundary padding (`L1089`) wrapping coordinates modulo `(nr, nc)` via
`NeuralNetwork.circularIndex`. -/
def periodicPad2D {K : Type*} {nr nc : ℕ} (hnr : 0 < nr) (hnc : 0 < nc)
    (pr qr pc qc C : ℕ) (x : GridField2D K nr nc C) :
    GridField2D K (pr + nr + qr) (pc + nc + qc) C :=
  fun p c ↦
    x (NeuralNetwork.circularIndex hnr ((p.1.1 : ℤ) - (pr : ℤ)),
       NeuralNetwork.circularIndex hnc ((p.2.1 : ℤ) - (pc : ℤ))) c

/-- Spatial inverse truncation `unpad` (`L1089`) removing boundary margins `(pr, qr)` and `(pc, qc)`
to restore the physical `nr × nc` grid. -/
def unpad2D {K : Type*} (pr nr qr pc nc qc C : ℕ)
    (z : GridField2D K (pr + nr + qr) (pc + nc + qc) C) :
    GridField2D K nr nc C :=
  fun p c ↦ z (⟨pr + p.1.1, by omega⟩, ⟨pc + p.2.1, by omega⟩) c

/-- **Exact left-inverse truncation for constant/zero padding (`L1089`)**:
`unpad2D (constPad2D c_pad x) = x`. -/
@[simp]
theorem unpad2D_constPad2D {K : Type*} (pr nr qr pc nc qc C : ℕ) (c_pad : K)
    (x : GridField2D K nr nc C) :
    unpad2D pr nr qr pc nc qc C (constPad2D pr nr qr pc nc qc C c_pad x) = x := by
  ext p c
  have hr : pr ≤ pr + p.1.1 ∧ pr + p.1.1 < pr + nr := ⟨Nat.le_add_right _ _, by omega⟩
  have hc : pc ≤ pc + p.2.1 ∧ pc + p.2.1 < pc + nc := ⟨Nat.le_add_right _ _, by omega⟩
  simp only [unpad2D, constPad2D, hr, hc, and_self, ↓reduceDIte]
  congr 1
  ext <;> simp

/-- `unpad2D (zeroPad2D x) = x`. -/
@[simp]
theorem unpad2D_zeroPad2D {K : Type*} [Zero K] (pr nr qr pc nc qc C : ℕ)
    (x : GridField2D K nr nc C) :
    unpad2D pr nr qr pc nc qc C (zeroPad2D pr nr qr pc nc qc C x) = x :=
  unpad2D_constPad2D pr nr qr pc nc qc C 0 x

/-- **Exact left-inverse truncation for periodic padding (`L1089`)**:
`unpad2D (periodicPad2D hnr hnc x) = x`. -/
@[simp]
theorem unpad2D_periodicPad2D {K : Type*} {nr nc : ℕ} (hnr : 0 < nr) (hnc : 0 < nc)
    (pr qr pc qc C : ℕ) (x : GridField2D K nr nc C) :
    unpad2D pr nr qr pc nc qc C (periodicPad2D hnr hnc pr qr pc qc C x) = x := by
  ext p c
  simp only [unpad2D, periodicPad2D]
  have h1 : (((pr + p.1.1 : ℕ) : ℤ) - (pr : ℤ)) = (p.1.1 : ℤ) := by push_cast; ring
  have h2 : (((pc + p.2.1 : ℕ) : ℤ) - (pc : ℤ)) = (p.2.1 : ℤ) := by push_cast; ring
  rw [h1, h2, NeuralNetwork.circularIndex_natCast hnr p.1,
    NeuralNetwork.circularIndex_natCast hnc p.2]

/-- Linearity of `zeroPad2D`. -/
theorem zeroPad2D_linear {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (pr nr qr pc nc qc C : ℕ) (a : R) (x y : GridField2D M nr nc C) :
    zeroPad2D pr nr qr pc nc qc C (0 : GridField2D M nr nc C) = 0 ∧
      zeroPad2D pr nr qr pc nc qc C (a • x + y) =
        a • zeroPad2D pr nr qr pc nc qc C x + zeroPad2D pr nr qr pc nc qc C y := by
  refine ⟨?_, ?_⟩
  · ext p c
    simp only [zeroPad2D, constPad2D, Pi.zero_apply]
    split_ifs <;> rfl
  · ext p c
    simp only [zeroPad2D, constPad2D, Pi.add_apply, Pi.smul_apply]
    split_ifs <;> simp

/-- Linearity of `periodicPad2D`. -/
theorem periodicPad2D_linear {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {nr nc : ℕ} (hnr : 0 < nr) (hnc : 0 < nc) (pr qr pc qc C : ℕ)
    (a : R) (x y : GridField2D M nr nc C) :
    periodicPad2D hnr hnc pr qr pc qc C (0 : GridField2D M nr nc C) = 0 ∧
      periodicPad2D hnr hnc pr qr pc qc C (a • x + y) =
        a • periodicPad2D hnr hnc pr qr pc qc C x +
          periodicPad2D hnr hnc pr qr pc qc C y := by
  refine ⟨rfl, ?_⟩
  ext p c
  rfl

/-- Linearity of `unpad2D`. -/
theorem unpad2D_linear {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (pr nr qr pc nc qc C : ℕ) (a : R)
    (x y : GridField2D M (pr + nr + qr) (pc + nc + qc) C) :
    unpad2D pr nr qr pc nc qc C (0 : GridField2D M (pr + nr + qr) (pc + nc + qc) C) = 0 ∧
      unpad2D pr nr qr pc nc qc C (a • x + y) =
        a • unpad2D pr nr qr pc nc qc C x + unpad2D pr nr qr pc nc qc C y :=
  ⟨rfl, rfl⟩

end PaddingAndTruncation

/-! ### 2. Channel-wise 2D LayerNorm and `1 × 1` / `3 × 3` Convolutions (`L1078-1089`) -/

section LayerNormAndConvolutions

/-- Channel-wise 2D layer normalization (`L1078`, `L1089`) applying `NeuralNetwork.layerNormVec`
across the `C` physical feature channels at each spatial grid point `p : Fin nr × Fin nc`. -/
noncomputable def layerNorm2D {nr nc C : ℕ} (ε : ℝ) (γ β : Fin C → ℝ)
    (x : GridField2D ℝ nr nc C) : GridField2D ℝ nr nc C :=
  fun p c ↦ NeuralNetwork.layerNormVec ε γ β (WithLp.toLp 2 (x p)) c

/-- Constant-shift invariance of `layerNorm2D` at every grid point, inherited from
`NeuralNetwork.layerNormVec_add_const`. -/
theorem layerNorm2D_add_const {nr nc C : ℕ} (ε : ℝ) (γ β : Fin C → ℝ)
    (x : GridField2D ℝ nr nc C) (δ : Fin nr × Fin nc → ℝ) :
    layerNorm2D ε γ β (fun p c ↦ x p c + δ p) = layerNorm2D ε γ β x := by
  ext p c
  have hlp : WithLp.toLp 2 (fun c ↦ x p c + δ p) =
      WithLp.toLp 2 (x p) + WithLp.toLp 2 (fun _ : Fin C ↦ δ p) := rfl
  simp only [layerNorm2D, hlp, NeuralNetwork.layerNormVec_add_const]

/-- Pointwise `1 × 1` spatial convolution (`L1089`: `W_r`, `W_p`, `W^{loc}_θ`) mixing `C_in`
channels into `C_out` channels at each spatial pixel via `W : Matrix (Fin C_out) (Fin C_in) K`. -/
def conv1x1_2D {K : Type*} [Semiring K] {nr nc C_in C_out : ℕ}
    (W : Matrix (Fin C_out) (Fin C_in) K) (x : GridField2D K nr nc C_in) :
    GridField2D K nr nc C_out :=
  fun p c_out ↦ ∑ c_in : Fin C_in, W c_out c_in * x p c_in

/-- Exact linearity of `conv1x1_2D`. -/
theorem conv1x1_2D_linear {K : Type*} [CommSemiring K] {nr nc C_in C_out : ℕ}
    (W : Matrix (Fin C_out) (Fin C_in) K) (α : K)
    (x y : GridField2D K nr nc C_in) :
    conv1x1_2D W (0 : GridField2D K nr nc C_in) = 0 ∧
      conv1x1_2D W (α • x + y) = α • conv1x1_2D W x + conv1x1_2D W y := by
  refine ⟨?_, ?_⟩
  · ext p c_out
    simp [conv1x1_2D]
  · ext p c_out
    simp only [conv1x1_2D, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c_in _ ↦ ?_
    ring

/-- Local `3 × 3` spatial convolution (`L1089`: `W_a`) extracting local physical neighborhood
features with kernel `W : Fin C_out → Fin C_in → Fin 3 → Fin 3 → K` (centered offsets `-1, 0, 1`
wrapped on the padded latent torus via `NeuralNetwork.circularIndex`). -/
def conv3x3_2D {K : Type*} [Semiring K] {nr nc C_in C_out : ℕ}
    (hnr : 0 < nr) (hnc : 0 < nc)
    (W : Fin C_out → Fin C_in → Fin 3 → Fin 3 → K)
    (x : GridField2D K nr nc C_in) : GridField2D K nr nc C_out :=
  fun p c_out ↦
    ∑ c_in : Fin C_in, ∑ di : Fin 3, ∑ dj : Fin 3,
      W c_out c_in di dj *
        x (NeuralNetwork.circularIndex hnr ((p.1.1 : ℤ) + (di.1 : ℤ) - 1),
           NeuralNetwork.circularIndex hnc ((p.2.1 : ℤ) + (dj.1 : ℤ) - 1)) c_in

/-- Exact linearity of `conv3x3_2D`. -/
theorem conv3x3_2D_linear {K : Type*} [CommSemiring K] {nr nc C_in C_out : ℕ}
    (hnr : 0 < nr) (hnc : 0 < nc)
    (W : Fin C_out → Fin C_in → Fin 3 → Fin 3 → K) (α : K)
    (x y : GridField2D K nr nc C_in) :
    conv3x3_2D hnr hnc W (0 : GridField2D K nr nc C_in) = 0 ∧
      conv3x3_2D hnr hnc W (α • x + y) =
        α • conv3x3_2D hnr hnc W x + conv3x3_2D hnr hnc W y := by
  refine ⟨?_, ?_⟩
  · ext p c_out
    simp [conv3x3_2D]
  · ext p c_out
    simp only [conv3x3_2D, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c_in _ ↦ Finset.sum_congr rfl fun di _ ↦
      Finset.sum_congr rfl fun dj _ ↦ ?_
    ring

end LayerNormAndConvolutions

/-! ### 3. Linear & Nonlinear Fourier Layers (`eq:lfl`, `eq:nlfl`) and GELU Activation -/

section FourierLayersAndGELU

/-- Mode-truncated spectral weight tensor `W^F_θ` (`L1095`, `L1106`): vanishes outside the retained
low-frequency window `(k.1.1 < mr ∧ k.2.1 < mc)`. -/
def truncSpectralWeights {nr nc C_out C_in : ℕ} (mr mc : ℕ)
    (W : Fin nr × Fin nc → Matrix (Fin C_out) (Fin C_in) ℂ) :
    Fin nr × Fin nc → Matrix (Fin C_out) (Fin C_in) ℂ :=
  fun k ↦ if k.1.1 < mr ∧ k.2.1 < mc then W k else 0

/-- **Linear Fourier Layer `LFL(x) = 𝓕⁻¹(W^F_θ ⊙ 𝓕(x)) + W^{loc}_θ * x` (`\eqref{eq:lfl}`)**:
applies the 2D forward unitary DFT `Matrix.unitaryDFT2D nr nc` to each latent channel, multiplies
mode-by-mode by the complex spectral weight matrices `W_F k : Matrix (Fin C_out) (Fin C_in) ℂ`
(reducing to channelwise Hadamard multiplication when `W_F k` is diagonal, and supporting truncated
Fourier modes via `truncSpectralWeights`), applies the inverse 2D unitary DFT `(unitaryDFT2D)ᴴ`,
and adds the local `1 × 1` spatial convolution `W_loc * x`. -/
noncomputable def lfl2D {nr nc C_in C_out : ℕ}
    (W_F : Fin nr × Fin nc → Matrix (Fin C_out) (Fin C_in) ℂ)
    (W_loc : Matrix (Fin C_out) (Fin C_in) ℂ)
    (x : GridField2D ℂ nr nc C_in) : GridField2D ℂ nr nc C_out :=
  let x_hat : Fin C_in → Fin nr × Fin nc → ℂ :=
    fun c_in ↦ Matrix.unitaryDFT2D nr nc *ᵥ (fun p ↦ x p c_in)
  let y_hat : Fin C_out → Fin nr × Fin nc → ℂ :=
    fun c_out k ↦ ∑ c_in : Fin C_in, W_F k c_out c_in * x_hat c_in k
  let spec : GridField2D ℂ nr nc C_out :=
    fun p c_out ↦ ((Matrix.unitaryDFT2D nr nc)ᴴ *ᵥ y_hat c_out) p
  spec + conv1x1_2D W_loc x

/-- Definitional expansion of `lfl2D`. -/
theorem lfl2D_def {nr nc C_in C_out : ℕ}
    (W_F : Fin nr × Fin nc → Matrix (Fin C_out) (Fin C_in) ℂ)
    (W_loc : Matrix (Fin C_out) (Fin C_in) ℂ)
    (x : GridField2D ℂ nr nc C_in) :
    lfl2D W_F W_loc x =
      (fun p c_out ↦
        ((Matrix.unitaryDFT2D nr nc)ᴴ *ᵥ
          (fun k ↦ ∑ c_in : Fin C_in,
            W_F k c_out c_in * (Matrix.unitaryDFT2D nr nc *ᵥ (fun q ↦ x q c_in)) k)) p) +
      conv1x1_2D W_loc x := by rfl

/-- **Exact `ℂ`-linearity of `lfl2D` (`L1107`)**: `lfl2D W_F W_loc` preserves zero, addition, and
complex scalar multiplication. -/
theorem lfl2D_linear {nr nc C_in C_out : ℕ}
    (W_F : Fin nr × Fin nc → Matrix (Fin C_out) (Fin C_in) ℂ)
    (W_loc : Matrix (Fin C_out) (Fin C_in) ℂ) :
    lfl2D W_F W_loc 0 = 0 ∧
      (∀ (α : ℂ) (x y : GridField2D ℂ nr nc C_in),
        lfl2D W_F W_loc (α • x + y) = α • lfl2D W_F W_loc x + lfl2D W_F W_loc y) := by
  have hlin : ∀ (α : ℂ) (x y : GridField2D ℂ nr nc C_in),
      lfl2D W_F W_loc (α • x + y) = α • lfl2D W_F W_loc x + lfl2D W_F W_loc y := by
    intro α x y
    have hconv := (conv1x1_2D_linear W_loc α x y).2
    ext p c_out
    have hspec :
        (fun k : Fin nr × Fin nc ↦ ∑ c_in : Fin C_in,
          W_F k c_out c_in * (Matrix.unitaryDFT2D nr nc *ᵥ (fun q ↦ (α • x + y) q c_in)) k) =
        α • (fun k ↦ ∑ c_in : Fin C_in,
            W_F k c_out c_in * (Matrix.unitaryDFT2D nr nc *ᵥ (fun q ↦ x q c_in)) k) +
          (fun k ↦ ∑ c_in : Fin C_in,
            W_F k c_out c_in * (Matrix.unitaryDFT2D nr nc *ᵥ (fun q ↦ y q c_in)) k) := by
      ext k
      have hchan : ∀ c_in : Fin C_in,
          (fun q : Fin nr × Fin nc ↦ (α • x + y) q c_in) =
            α • (fun q ↦ x q c_in) + (fun q ↦ y q c_in) := fun _ ↦ rfl
      simp_rw [hchan]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c_in _ ↦ ?_
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mul_add, mul_left_comm]
    change (((Matrix.unitaryDFT2D nr nc)ᴴ *ᵥ
          (fun k ↦ ∑ c_in : Fin C_in,
            W_F k c_out c_in *
              (Matrix.unitaryDFT2D nr nc *ᵥ (fun q ↦ (α • x + y) q c_in)) k)) p) +
        conv1x1_2D W_loc (α • x + y) p c_out =
      α * (lfl2D W_F W_loc x p c_out) + lfl2D W_F W_loc y p c_out
    rw [hspec, hconv, Matrix.mulVec_add, Matrix.mulVec_smul]
    simp only [lfl2D_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨?_, hlin⟩
  have h1 := hlin 1 0 0
  rw [one_smul, add_zero, one_smul] at h1
  exact add_right_cancel (h1.symm.trans (zero_add (lfl2D W_F W_loc 0)).symm)

/-- Real-valued Linear Fourier Layer `realLFL2D` for real-valued PDE systems (CDR and linearized
Newton benchmarks): embeds `x` into `ℂ`, applies complex spectral weights `W_F` via
`unitaryDFT2D` taking the real part of the inverse DFT, and adds `conv1x1_2D W_loc x`. -/
noncomputable def realLFL2D {nr nc C_in C_out : ℕ}
    (W_F : Fin nr × Fin nc → Matrix (Fin C_out) (Fin C_in) ℂ)
    (W_loc : Matrix (Fin C_out) (Fin C_in) ℝ)
    (x : GridField2D ℝ nr nc C_in) : GridField2D ℝ nr nc C_out :=
  fun p c_out ↦
    (lfl2D W_F (W_loc.map Complex.ofReal) (fun q c ↦ (x q c : ℂ)) p c_out).re

/-- **Exact `ℝ`-linearity of `realLFL2D`**. -/
theorem realLFL2D_linear {nr nc C_in C_out : ℕ}
    (W_F : Fin nr × Fin nc → Matrix (Fin C_out) (Fin C_in) ℂ)
    (W_loc : Matrix (Fin C_out) (Fin C_in) ℝ) :
    realLFL2D W_F W_loc 0 = 0 ∧
      (∀ (α : ℝ) (x y : GridField2D ℝ nr nc C_in),
        realLFL2D W_F W_loc (α • x + y) =
          α • realLFL2D W_F W_loc x + realLFL2D W_F W_loc y) := by
  obtain ⟨h0, hlin⟩ := lfl2D_linear W_F (W_loc.map Complex.ofReal)
  refine ⟨?_, fun α x y ↦ ?_⟩
  · ext p c_out
    change (lfl2D W_F (W_loc.map Complex.ofReal) 0 p c_out).re = 0
    rw [h0]
    rfl
  · ext p c_out
    have hxy : (fun (q : Fin nr × Fin nc) (c : Fin C_in) ↦ (((α • x + y) q c : ℝ) : ℂ)) =
        (α : ℂ) • (fun q c ↦ (x q c : ℂ)) + (fun q c ↦ (y q c : ℂ)) := by
      ext q c
      simp
    change (lfl2D W_F (W_loc.map Complex.ofReal)
        (fun q c ↦ (((α • x + y) q c : ℝ) : ℂ)) p c_out).re =
      α * (realLFL2D W_F W_loc x p c_out) + realLFL2D W_F W_loc y p c_out
    rw [hxy, hlin]
    simp only [realLFL2D, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- **Nonlinear Fourier Layer `NLFL(x) = φ(LFL(x))` (`\eqref{eq:nlfl}`)**: applies a pointwise
activation `φ : ℂ → ℂ` after `lfl2D`. -/
noncomputable def nlfl2D {nr nc C_in C_out : ℕ} (φ : ℂ → ℂ)
    (W_F : Fin nr × Fin nc → Matrix (Fin C_out) (Fin C_in) ℂ)
    (W_loc : Matrix (Fin C_out) (Fin C_in) ℂ)
    (x : GridField2D ℂ nr nc C_in) : GridField2D ℂ nr nc C_out :=
  fun p c_out ↦ φ (lfl2D W_F W_loc x p c_out)

/-- Real-valued Nonlinear Fourier Layer `realNLFL2D(x) = φ(realLFL2D(x))` (`\eqref{eq:nlfl}`). -/
noncomputable def realNLFL2D {nr nc C_in C_out : ℕ} (φ : ℝ → ℝ)
    (W_F : Fin nr × Fin nc → Matrix (Fin C_out) (Fin C_in) ℂ)
    (W_loc : Matrix (Fin C_out) (Fin C_in) ℝ)
    (x : GridField2D ℝ nr nc C_in) : GridField2D ℝ nr nc C_out :=
  fun p c_out ↦ φ (realLFL2D W_F W_loc x p c_out)

/-- Sequential stack of `L` `NLFL` blocks on the coefficient branch (`L1107`). -/
noncomputable def nlflStack {nr nc C : ℕ} (φ : ℂ → ℂ)
    (layers : List ((Fin nr × Fin nc → Matrix (Fin C) (Fin C) ℂ) × Matrix (Fin C) (Fin C) ℂ))
    (x : GridField2D ℂ nr nc C) : GridField2D ℂ nr nc C :=
  layers.foldl (fun z layer ↦ nlfl2D φ layer.1 layer.2 z) x

/-- Sequential stack of `L` real-valued `NLFL` blocks on the coefficient branch (`L1107`). -/
noncomputable def realNLFLStack {nr nc C : ℕ} (φ : ℝ → ℝ)
    (layers : List ((Fin nr × Fin nc → Matrix (Fin C) (Fin C) ℂ) × Matrix (Fin C) (Fin C) ℝ))
    (x : GridField2D ℝ nr nc C) : GridField2D ℝ nr nc C :=
  layers.foldl (fun z layer ↦ realNLFL2D φ layer.1 layer.2 z) x

/-- **Gaussian Error Linear Unit (GELU) activation (`L1106`)**:
`gelu x = x * Φ(x)` where `Φ(x) = ∫ t in Set.Iic x, gaussianPDFReal 0 1 t` is the standard normal
cumulative distribution function from `Mathlib.Probability.Distributions.Gaussian.Real`. -/
noncomputable def gelu (x : ℝ) : ℝ :=
  x * ∫ t in Set.Iic x, gaussianPDFReal 0 1 t

/-- Componentwise complex extension of GELU (`z ↦ gelu z.re + i * gelu z.im`) for complex wavefield
architectures. -/
noncomputable def geluComplex (z : ℂ) : ℂ :=
  ⟨gelu z.re, gelu z.im⟩

/-- `gelu 0 = 0`. -/
@[simp]
theorem gelu_zero : gelu 0 = 0 := by
  simp [gelu]

/-- `geluComplex 0 = 0`. -/
@[simp]
theorem geluComplex_zero : geluComplex 0 = 0 := by
  apply Complex.ext <;> simp [geluComplex]

/-- **Strict positivity of `gelu x + gelu (-x)` for `x > 0`** (since `Φ(x) + Φ(-x) = 1`, we have
`gelu x + gelu (-x) = x * (Φ(x) - Φ(-x)) > 0`; proved directly via positivity of
`gaussianPDFReal 0 1` on `(-x, x]`). -/
theorem gelu_add_neg_pos {x : ℝ} (hx : 0 < x) : 0 < gelu x + gelu (-x) := by
  have hint : Integrable (gaussianPDFReal 0 1) := integrable_gaussianPDFReal 0 1
  have hsub : Set.Iic (-x) ⊆ Set.Iic x := Set.Iic_subset_Iic.mpr (by linarith)
  have hdiff : Set.Iic x \ Set.Iic (-x) = Set.Ioc (-x) x := by
    ext t
    simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Ioc, not_le]
    exact and_comm
  have hsplit : (∫ t in Set.Iic x, gaussianPDFReal 0 1 t) -
      (∫ t in Set.Iic (-x), gaussianPDFReal 0 1 t) =
      ∫ t in Set.Ioc (-x) x, gaussianPDFReal 0 1 t := by
    rw [← setIntegral_sdiff measurableSet_Iic hint.integrableOn hsub, hdiff]
  have heq : gelu x + gelu (-x) = x * ∫ t in Set.Ioc (-x) x, gaussianPDFReal 0 1 t := by
    rw [gelu, gelu, ← hsplit]
    ring
  rw [heq]
  refine mul_pos hx ?_
  have hmin_pos : 0 < (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by positivity
  have hbound : ∀ t ∈ Set.Ioc (-x) x,
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) ≤ gaussianPDFReal 0 1 t := by
    intro t ht
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have htsq : t ^ 2 ≤ x ^ 2 := by nlinarith [ht.1, ht.2]
    linarith
  have hmeas : (0 : ℝ) < (volume (Set.Ioc (-x) x)).toReal := by
    rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
    linarith
  have hle : (volume (Set.Ioc (-x) x)).toReal *
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) ≤
      ∫ t in Set.Ioc (-x) x, gaussianPDFReal 0 1 t := by
    have hconst := setIntegral_const ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2))
      (s := Set.Ioc (-x) x) (μ := volume)
    rw [smul_eq_mul, volume.real_def] at hconst
    rw [← hconst]
    exact setIntegral_mono_on
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
      hint.integrableOn measurableSet_Ioc hbound
  exact lt_of_lt_of_le (mul_pos hmeas hmin_pos) hle

/-- **GELU is strictly nonlinear**: `gelu (1 + (-1)) ≠ gelu 1 + gelu (-1)`. -/
theorem gelu_not_additive : gelu (1 + (-1)) ≠ gelu 1 + gelu (-1) := by
  rw [add_neg_cancel, gelu_zero]
  exact (gelu_add_neg_pos one_pos).ne

end FourierLayersAndGELU

/-! ### 4. Complete PA-FNO Architecture (`eq:pafno_impl`–`eq:pafno_proj`) and Residual Linearity -/

section PAFNOArchitecture

/-- Parameter bundle for the Physics-Aware FNO (`\eqref{eq:pafno_impl}`–`\eqref{eq:nlfl}`) on an
`nr × nc` physical grid padded by `(pr, qr, pc, qc)` with `C_a` coefficient channels, `C_r`
residual channels, and latent width `C_lat`. -/
structure PAFNOParams (nr nc pr qr pc qc C_a C_r C_lat : ℕ) where
  /-- LayerNorm stability constant `ε` on the coefficient branch. -/
  ε : ℝ
  /-- LayerNorm channel scale `γ`. -/
  γ : Fin C_a → ℝ
  /-- LayerNorm channel shift `β`. -/
  β : Fin C_a → ℝ
  /-- `3 × 3` spatial convolution weights `W_a` lifting normalized coefficients to `C_lat`. -/
  W_a : Fin C_lat → Fin C_a → Fin 3 → Fin 3 → ℝ
  /-- `1 × 1` pointwise convolution weights `W_r` lifting padded residuals to `C_lat`. -/
  W_r : Matrix (Fin C_lat) (Fin C_r) ℂ
  /-- `1 × 1` pointwise projection weights `W_p` mapping unpadded latent features to `C_r`. -/
  W_p : Matrix (Fin C_r) (Fin C_lat) ℂ
  /-- Nonlinear activation `φ : ℂ → ℂ` in `NLFL` (e.g. `geluComplex`). -/
  φ : ℂ → ℂ
  /-- Stacked `(W^F, W^{loc})` parameters for the coefficient `NLFL` branch (`L1107`). -/
  coeffLayers : List
    ((Fin (pr + nr + qr) × Fin (pc + nc + qc) → Matrix (Fin C_lat) (Fin C_lat) ℂ) ×
      Matrix (Fin C_lat) (Fin C_lat) ℂ)
  /-- Spectral weights `W^F` of the single residual `LFL` block (`L1107`). -/
  W_F_res : Fin (pr + nr + qr) × Fin (pc + nc + qc) → Matrix (Fin C_lat) (Fin C_lat) ℂ
  /-- Local `1 × 1` weights `W^{loc}` of the residual `LFL` block. -/
  W_loc_res : Matrix (Fin C_lat) (Fin C_lat) ℂ
  /-- Spectral weights `W^F` of the outer mixing `LFL` block in `\eqref{eq:pafno_impl}`. -/
  W_F_mix : Fin (pr + nr + qr) × Fin (pc + nc + qc) → Matrix (Fin C_lat) (Fin C_lat) ℂ
  /-- Local `1 × 1` weights `W^{loc}` of the outer mixing `LFL` block in `\eqref{eq:pafno_impl}`. -/
  W_loc_mix : Matrix (Fin C_lat) (Fin C_lat) ℂ

/-- Coefficient lifting operator `Φ_θ(a) = W_a * LayerNorm(pad(a))` (`\eqref{eq:pafno_lift}`). -/
noncomputable def pafnoLiftCoeff {nr nc pr qr pc qc C_a C_r C_lat : ℕ}
    (hnr : 0 < nr) (hnc : 0 < nc) (θ : PAFNOParams nr nc pr qr pc qc C_a C_r C_lat)
    (a : GridField2D ℝ nr nc C_a) :
    GridField2D ℂ (pr + nr + qr) (pc + nc + qc) C_lat :=
  have hnr_lat : 0 < pr + nr + qr := by omega
  have hnc_lat : 0 < pc + nc + qc := by omega
  let a_feat := conv3x3_2D hnr_lat hnc_lat θ.W_a
    (layerNorm2D θ.ε θ.γ θ.β (periodicPad2D hnr hnc pr qr pc qc C_a a))
  fun p c ↦ (a_feat p c : ℂ)

/-- Residual lifting operator `Ψ_θ(r) = W_r * pad(r)` (`\eqref{eq:pafno_lift}`), parameterized over
any linear boundary-padding operator `pad_r` (`zeroPad2D` or `periodicPad2D`). -/
def pafnoLiftRes {nr nc pr qr pc qc C_a C_r C_lat : ℕ}
    (θ : PAFNOParams nr nc pr qr pc qc C_a C_r C_lat)
    (pad_r : GridField2D ℂ nr nc C_r →ₗ[ℂ] GridField2D ℂ (pr + nr + qr) (pc + nc + qc) C_r)
    (r : GridField2D ℂ nr nc C_r) :
    GridField2D ℂ (pr + nr + qr) (pc + nc + qc) C_lat :=
  conv1x1_2D θ.W_r (pad_r r)

/-- Output projection operator `P(z) = W_p * unpad(z)` (`\eqref{eq:pafno_proj}`). -/
def pafnoProj {nr nc pr qr pc qc C_a C_r C_lat : ℕ}
    (θ : PAFNOParams nr nc pr qr pc qc C_a C_r C_lat)
    (z : GridField2D ℂ (pr + nr + qr) (pc + nc + qc) C_lat) : GridField2D ℂ nr nc C_r :=
  conv1x1_2D θ.W_p (unpad2D pr nr qr pc nc qc C_lat z)

/-- Pointwise Hadamard feature gate `g ⊙ h` (`\eqref{eq:pafno_impl}`). -/
def hadamard2D {K : Type*} [Mul K] {nr nc C : ℕ}
    (g h : GridField2D K nr nc C) : GridField2D K nr nc C :=
  fun p c ↦ g p c * h p c

/-- **Full Physics-Aware FNO architecture (`\eqref{eq:pafno_impl}`)**:
`M_θ(r; a) = P(LFL_mix[ NLFL*(Φ_θ(a)) ⊙ LFL_res(Ψ_θ(r)) ])`. -/
noncomputable def pafno {nr nc pr qr pc qc C_a C_r C_lat : ℕ}
    (hnr : 0 < nr) (hnc : 0 < nc) (θ : PAFNOParams nr nc pr qr pc qc C_a C_r C_lat)
    (pad_r : GridField2D ℂ nr nc C_r →ₗ[ℂ] GridField2D ℂ (pr + nr + qr) (pc + nc + qc) C_r)
    (a : GridField2D ℝ nr nc C_a) (r : GridField2D ℂ nr nc C_r) : GridField2D ℂ nr nc C_r :=
  let coeffBranch := nlflStack θ.φ θ.coeffLayers (pafnoLiftCoeff hnr hnc θ a)
  let resBranch := lfl2D θ.W_F_res θ.W_loc_res (pafnoLiftRes θ pad_r r)
  pafnoProj θ (lfl2D θ.W_F_mix θ.W_loc_mix (hadamard2D coeffBranch resBranch))

/-- **Fundamental Structural Theorem of PA-FNO (`L1060-1075`, `\eqref{eq:pafno_impl}`)**:
for **any** fixed physical coefficient field `a` (and arbitrary activation `φ`, LayerNorm, and
stacked `NLFL` blocks on `a`), `r ↦ pafno hnr hnc θ pad_r a r` is **strictly `ℂ`-linear in `r`**. -/
theorem pafno_linear_in_residual {nr nc pr qr pc qc C_a C_r C_lat : ℕ}
    (hnr : 0 < nr) (hnc : 0 < nc) (θ : PAFNOParams nr nc pr qr pc qc C_a C_r C_lat)
    (pad_r : GridField2D ℂ nr nc C_r →ₗ[ℂ] GridField2D ℂ (pr + nr + qr) (pc + nc + qc) C_r)
    (a : GridField2D ℝ nr nc C_a) :
    pafno hnr hnc θ pad_r a 0 = 0 ∧
      (∀ (α : ℂ) (r₁ r₂ : GridField2D ℂ nr nc C_r),
        pafno hnr hnc θ pad_r a (α • r₁ + r₂) =
          α • pafno hnr hnc θ pad_r a r₁ + pafno hnr hnc θ pad_r a r₂) := by
  set g := nlflStack θ.φ θ.coeffLayers (pafnoLiftCoeff hnr hnc θ a)
  obtain ⟨hlfl_res0, hlfl_res⟩ := lfl2D_linear θ.W_F_res θ.W_loc_res
  obtain ⟨hlfl_mix0, hlfl_mix⟩ := lfl2D_linear θ.W_F_mix θ.W_loc_mix
  refine ⟨?_, fun α r₁ r₂ ↦ ?_⟩
  · have hlift0 : pafnoLiftRes θ pad_r 0 = 0 := by
      rw [pafnoLiftRes, map_zero, (conv1x1_2D_linear θ.W_r (1 : ℂ) 0 0).1]
    have hhad0 : hadamard2D g 0 = 0 := by ext p c; simp [hadamard2D]
    dsimp only [pafno]
    change pafnoProj θ (lfl2D θ.W_F_mix θ.W_loc_mix
      (hadamard2D g (lfl2D θ.W_F_res θ.W_loc_res (pafnoLiftRes θ pad_r 0)))) = 0
    rw [hlift0, hlfl_res0, hhad0, hlfl_mix0, pafnoProj,
      (unpad2D_linear (R := ℂ) pr nr qr pc nc qc C_lat 1 0 0).1,
      (conv1x1_2D_linear θ.W_p (1 : ℂ) 0 0).1]
  · have hlift : pafnoLiftRes θ pad_r (α • r₁ + r₂) =
        α • pafnoLiftRes θ pad_r r₁ + pafnoLiftRes θ pad_r r₂ := by
      rw [pafnoLiftRes, map_add, map_smul, (conv1x1_2D_linear θ.W_r α _ _).2]; rfl
    have hres : lfl2D θ.W_F_res θ.W_loc_res (pafnoLiftRes θ pad_r (α • r₁ + r₂)) =
        α • lfl2D θ.W_F_res θ.W_loc_res (pafnoLiftRes θ pad_r r₁) +
          lfl2D θ.W_F_res θ.W_loc_res (pafnoLiftRes θ pad_r r₂) := by rw [hlift, hlfl_res]
    have hhad : ∀ x y : GridField2D ℂ (pr + nr + qr) (pc + nc + qc) C_lat,
        hadamard2D g (α • x + y) = α • hadamard2D g x + hadamard2D g y := fun x y ↦ by
      ext p c; simp only [hadamard2D, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    dsimp only [pafno]
    change pafnoProj θ (lfl2D θ.W_F_mix θ.W_loc_mix
      (hadamard2D g (lfl2D θ.W_F_res θ.W_loc_res (pafnoLiftRes θ pad_r (α • r₁ + r₂))))) = _
    rw [hres, hhad, hlfl_mix, pafnoProj, (unpad2D_linear pr nr qr pc nc qc C_lat α _ _).2,
      (conv1x1_2D_linear θ.W_p α _ _).2]; rfl

/-- Bundled `ℂ`-linear map `r ↦ pafno hnr hnc θ pad_r a r` for fixed coefficient field `a`. -/
noncomputable def pafnoLinearMap {nr nc pr qr pc qc C_a C_r C_lat : ℕ}
    (hnr : 0 < nr) (hnc : 0 < nc) (θ : PAFNOParams nr nc pr qr pc qc C_a C_r C_lat)
    (pad_r : GridField2D ℂ nr nc C_r →ₗ[ℂ] GridField2D ℂ (pr + nr + qr) (pc + nc + qc) C_r)
    (a : GridField2D ℝ nr nc C_a) :
    GridField2D ℂ nr nc C_r →ₗ[ℂ] GridField2D ℂ nr nc C_r where
  toFun := pafno hnr hnc θ pad_r a
  map_add' r₁ r₂ := by
    simpa only [one_smul] using (pafno_linear_in_residual hnr hnc θ pad_r a).2 1 r₁ r₂
  map_smul' α r := by
    have h := (pafno_linear_in_residual hnr hnc θ pad_r a).2 α r 0
    rw [(pafno_linear_in_residual hnr hnc θ pad_r a).1, add_zero, add_zero] at h
    simpa using h

/-- Real-valued PA-FNO realization `realPafno` for real PDE residuals (CDR and Newton systems). -/
noncomputable def realPafno {nr nc pr qr pc qc C_a C_r C_lat : ℕ}
    (hnr : 0 < nr) (hnc : 0 < nc) (θ : PAFNOParams nr nc pr qr pc qc C_a C_r C_lat)
    (pad_r : GridField2D ℂ nr nc C_r →ₗ[ℂ] GridField2D ℂ (pr + nr + qr) (pc + nc + qc) C_r)
    (a : GridField2D ℝ nr nc C_a) (r : GridField2D ℝ nr nc C_r) : GridField2D ℝ nr nc C_r :=
  fun p c ↦ (pafno hnr hnc θ pad_r a (fun q d ↦ (r q d : ℂ)) p c).re

/-- Bundled `ℝ`-linear map `r ↦ realPafno hnr hnc θ pad_r a r` for fixed coefficient field `a`. -/
noncomputable def realPafnoLinearMap {nr nc pr qr pc qc C_a C_r C_lat : ℕ}
    (hnr : 0 < nr) (hnc : 0 < nc) (θ : PAFNOParams nr nc pr qr pc qc C_a C_r C_lat)
    (pad_r : GridField2D ℂ nr nc C_r →ₗ[ℂ] GridField2D ℂ (pr + nr + qr) (pc + nc + qc) C_r)
    (a : GridField2D ℝ nr nc C_a) :
    GridField2D ℝ nr nc C_r →ₗ[ℝ] GridField2D ℝ nr nc C_r where
  toFun := realPafno hnr hnc θ pad_r a
  map_add' r₁ r₂ := by
    ext p c
    have h12 : (fun (q : Fin nr × Fin nc) (d : Fin C_r) ↦ (((r₁ + r₂) q d : ℝ) : ℂ)) =
        (1 : ℂ) • (fun q d ↦ (r₁ q d : ℂ)) + (fun q d ↦ (r₂ q d : ℂ)) := by ext q d; simp
    change (pafno hnr hnc θ pad_r a (fun q d ↦ (((r₁ + r₂) q d : ℝ) : ℂ)) p c).re =
      realPafno hnr hnc θ pad_r a r₁ p c + realPafno hnr hnc θ pad_r a r₂ p c
    rw [h12, (pafno_linear_in_residual hnr hnc θ pad_r a).2]
    simp only [realPafno, Pi.add_apply, one_smul, Complex.add_re]
  map_smul' α r := by
    ext p c
    have hα : (fun (q : Fin nr × Fin nc) (d : Fin C_r) ↦ (((α • r) q d : ℝ) : ℂ)) =
        (α : ℂ) • (fun q d ↦ (r q d : ℂ)) + 0 := by ext q d; simp
    change (pafno hnr hnc θ pad_r a (fun q d ↦ (((α • r) q d : ℝ) : ℂ)) p c).re =
      α * realPafno hnr hnc θ pad_r a r p c
    rw [hα, (pafno_linear_in_residual hnr hnc θ pad_r a).2,
      (pafno_linear_in_residual hnr hnc θ pad_r a).1, add_zero]
    simp only [realPafno, Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]

/-- Zero-padding as a bundled `ℂ`-linear map for `pafno`. -/
def zeroPad2DLinearMap (pr nr qr pc nc qc C : ℕ) :
    GridField2D ℂ nr nc C →ₗ[ℂ] GridField2D ℂ (pr + nr + qr) (pc + nc + qc) C where
  toFun := zeroPad2D pr nr qr pc nc qc C
  map_add' x y := by
    simpa only [one_smul] using (zeroPad2D_linear pr nr qr pc nc qc C (1 : ℂ) x y).2
  map_smul' α x := by
    have h := (zeroPad2D_linear pr nr qr pc nc qc C α x 0).2
    rw [(zeroPad2D_linear pr nr qr pc nc qc C (1 : ℂ) x 0).1, add_zero, add_zero] at h
    simpa using h

/-- **End-to-end compatibility of PA-FNO with `RieszMetric` (`L1060`, `prop:riesz_map`)**:
converting `realPafnoLinearMap` on single-channel 2D fields into its canonical matrix `M_θ`,
`M_θ` satisfies `prop_riesz_map` and `npbsIterStep_fixed_iff`. -/
theorem pafno_lossBsRiesz_compatibility {nr nc pr qr pc qc C_a C_lat : ℕ}
    (hnr : 0 < nr) (hnc : 0 < nc) (θ : PAFNOParams nr nc pr qr pc qc C_a 1 C_lat)
    (pad_r : GridField2D ℂ nr nc 1 →ₗ[ℂ] GridField2D ℂ (pr + nr + qr) (pc + nc + qc) 1)
    (a : GridField2D ℝ nr nc C_a) {A L_η V_η : Matrix (Fin nr × Fin nc) (Fin nr × Fin nc) ℝ}
    (hL : IsUnit L_η) (hsplit : A = L_η - V_η) :
    let e : (Fin nr × Fin nc → ℝ) ≃ₗ[ℝ] GridField2D ℝ nr nc 1 :=
      { toFun := fun u p _ ↦ u p, invFun := fun g p ↦ g p 0,
        left_inv := fun _ ↦ rfl, right_inv := fun g ↦ by ext p c; fin_cases c; rfl,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let L_lin := e.symm.toLinearMap.comp ((realPafnoLinearMap hnr hnc θ pad_r a).comp e.toLinearMap)
    let M_θ : Matrix (Fin nr × Fin nc) (Fin nr × Fin nc) ℝ := LinearMap.toMatrix' L_lin
    (∀ u : Fin nr × Fin nc → ℝ, M_θ *ᵥ u = fun p ↦ realPafno hnr hnc θ pad_r a (e u) p 0) ∧
      (∀ D : Measure (EuclideanSpace ℝ (Fin nr × Fin nc)),
        lossBsRieszIntegral L_η⁻¹ V_η M_θ.toEuclideanLin D =
          lossBsRiesz L_η⁻¹ A M_θ.toEuclideanLin D) ∧
      (IsUnit M_θ → ∀ f u : Fin nr × Fin nc → ℝ,
        npbsIterStep L_η⁻¹ A M_θ.mulVec f u = u ↔ A *ᵥ u = f) := by
  dsimp only
  set e : (Fin nr × Fin nc → ℝ) ≃ₗ[ℝ] GridField2D ℝ nr nc 1 :=
    { toFun := fun u p _ ↦ u p, invFun := fun g p ↦ g p 0,
      left_inv := fun _ ↦ rfl, right_inv := fun g ↦ by ext p c; fin_cases c; rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  set L_lin := e.symm.toLinearMap.comp ((realPafnoLinearMap hnr hnc θ pad_r a).comp e.toLinearMap)
  set M_θ : Matrix (Fin nr × Fin nc) (Fin nr × Fin nc) ℝ := LinearMap.toMatrix' L_lin
  refine ⟨fun u ↦ LinearMap.toMatrix'_mulVec L_lin u,
    fun D ↦ (prop_riesz_map hL hsplit M_θ.toEuclideanLin D).2.2,
    fun hM f u ↦ npbsIterStep_fixed_iff hL (Matrix.mulVec_zero M_θ)
      (Matrix.mulVec_injective_iff_isUnit.mpr hM) f u⟩

end PAFNOArchitecture

/-! ### 5. Concrete Joint Witness: Nontrivial Residual Linearity & Coefficient Nonlinearity -/

section Witness

/-- **Concrete PA-FNO witness (`nr = nc = 1`, `C_a = 2`, `C_r = C_lat = 1`, zero padding, GELU)**:
exhibits an explicit `PAFNOParams` instance with `φ = geluComplex` that acts nontrivially and
linearly in `r` while being strictly nonlinear in the physical coefficient field `a`. -/
theorem pafno_joint_witness :
    ∃ (θ : PAFNOParams 1 1 0 0 0 0 2 1 1),
      θ.φ = geluComplex ∧
      (∃ a : GridField2D ℝ 1 1 2,
        pafno Nat.one_pos Nat.one_pos θ (zeroPad2DLinearMap 0 1 0 0 1 0 1) a
          (fun _ _ ↦ 1) ≠ 0) ∧
      (∃ a₁ a₂ : GridField2D ℝ 1 1 2,
        pafno Nat.one_pos Nat.one_pos θ (zeroPad2DLinearMap 0 1 0 0 1 0 1) (a₁ + a₂)
          (fun _ _ ↦ 1) ≠
        pafno Nat.one_pos Nat.one_pos θ (zeroPad2DLinearMap 0 1 0 0 1 0 1) a₁
          (fun _ _ ↦ 1) +
        pafno Nat.one_pos Nat.one_pos θ (zeroPad2DLinearMap 0 1 0 0 1 0 1) a₂
          (fun _ _ ↦ 1)) := by
  let θ : PAFNOParams 1 1 0 0 0 0 2 1 1 :=
    { ε := 1 / 2, γ := fun c ↦ if c.1 = 0 then 1 else 0, β := 0,
      W_a := fun _ c di dj ↦ if c.1 = 0 ∧ di.1 = 1 ∧ dj.1 = 1 then 1 else 0,
      W_r := 1, W_p := 1, φ := geluComplex, coeffLayers := [(fun _ ↦ 0, 1)],
      W_F_res := fun _ ↦ 0, W_loc_res := 1, W_F_mix := fun _ ↦ 0, W_loc_mix := 1 }
  let pad0 := zeroPad2DLinearMap 0 1 0 0 1 0 1
  let aPos : GridField2D ℝ 1 1 2 := fun _ c ↦ if c.1 = 0 then 1 else -1
  let r₁ : GridField2D ℂ 1 1 1 := fun _ _ ↦ 1
  have hlfl_id : ∀ z : GridField2D ℂ (0 + 1 + 0) (0 + 1 + 0) 1,
      lfl2D (fun _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℂ)) (1 : Matrix (Fin 1) (Fin 1) ℂ) z = z := by
    intro z; ext p c
    have hc : c = 0 := Subsingleton.elim c 0; subst hc
    have hy0 : (fun k : Fin (0 + 1 + 0) × Fin (0 + 1 + 0) ↦ ∑ c_in : Fin 1,
        (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 c_in *
          (Matrix.unitaryDFT2D (0 + 1 + 0) (0 + 1 + 0) *ᵥ (fun q ↦ z q c_in)) k) = 0 := by
      ext k; simp
    change (((Matrix.unitaryDFT2D (0 + 1 + 0) (0 + 1 + 0))ᴴ *ᵥ
          (fun k ↦ ∑ c_in : Fin 1,
            (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 c_in *
              (Matrix.unitaryDFT2D (0 + 1 + 0) (0 + 1 + 0) *ᵥ (fun q ↦ z q c_in)) k)) p) +
        conv1x1_2D 1 z p 0 = z p 0
    rw [hy0, Matrix.mulVec_zero, Pi.zero_apply, zero_add]
    simp [conv1x1_2D]
  have hpafno_eval : ∀ a : GridField2D ℝ 1 1 2,
      pafno Nat.one_pos Nat.one_pos θ pad0 a r₁ ((0, 0)) 0 =
        (gelu (NeuralNetwork.layerNormVec (1 / 2) θ.γ 0 (WithLp.toLp 2 (a (0, 0))) 0) : ℂ) := by
    intro a
    have hpad_r : pafnoLiftRes θ pad0 r₁ = fun _ _ ↦ 1 := by
      ext p c
      have hc : c = 0 := Subsingleton.elim c 0; subst hc
      change ∑ c_in : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 c_in *
        zeroPad2D 0 1 0 0 1 0 1 r₁ p c_in = 1
      rw [Fin.sum_univ_one, Matrix.one_apply_eq, one_mul]
      simp [zeroPad2D, constPad2D, r₁]
    have hcoeff : pafnoLiftCoeff Nat.one_pos Nat.one_pos θ a ((0, 0)) 0 =
        (NeuralNetwork.layerNormVec (1 / 2) θ.γ 0 (WithLp.toLp 2 (a (0, 0))) 0 : ℂ) := by
      have hp_pad : periodicPad2D Nat.one_pos Nat.one_pos 0 0 0 0 2 a ((0, 0)) = a (0, 0) := by
        ext c
        have hc0 : NeuralNetwork.circularIndex Nat.one_pos ((0 : ℕ) : ℤ) = 0 :=
          NeuralNetwork.circularIndex_natCast Nat.one_pos 0
        simpa [periodicPad2D] using congr_arg (fun idx ↦ a (idx, idx) c) hc0
      simp only [pafnoLiftCoeff, layerNorm2D, conv3x3_2D, θ]
      rw [Fin.sum_univ_two]
      have hcirc : ∀ k : Fin 3,
          NeuralNetwork.circularIndex (by omega : 0 < 0 + 1 + 0)
            (((0 : ℕ) : ℤ) + (k.1 : ℤ) - 1) = ⟨0, by omega⟩ := fun _ ↦ Fin.ext (by omega)
      simp only [Fin.isValue, Fin.val_zero, Fin.val_one, one_ne_zero, false_and, ↓reduceIte,
        zero_mul, Finset.sum_const_zero, add_zero, true_and, hcirc]
      rw [Fin.sum_univ_three]
      simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, zero_ne_one,
        false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero, zero_add, true_and,
        (by decide : (2 : ℕ) ≠ 1)]
      rw [Fin.sum_univ_three]
      simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, zero_ne_one,
        ↓reduceIte, zero_mul, add_zero, zero_add, one_mul, (by decide : (2 : ℕ) ≠ 1)]
      have h00 : (⟨0, by omega⟩, ⟨0, by omega⟩) = ((0 : Fin (0 + 1 + 0)), (0 : Fin (0 + 1 + 0))) :=
        rfl
      rw [h00, hp_pad]
    have hstack : nlflStack θ.φ θ.coeffLayers (pafnoLiftCoeff Nat.one_pos Nat.one_pos θ a) =
        fun p c ↦ geluComplex (pafnoLiftCoeff Nat.one_pos Nat.one_pos θ a p c) := by
      ext p c; simp [nlflStack, nlfl2D, θ, hlfl_id]
    dsimp only [pafno]
    rw [hstack, hpad_r, hlfl_id, hlfl_id]
    change ∑ c_in : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 c_in *
      unpad2D 0 1 0 0 1 0 1
        (hadamard2D (fun p c ↦ geluComplex (pafnoLiftCoeff Nat.one_pos Nat.one_pos θ a p c))
          (fun _ _ ↦ 1)) (0, 0) c_in = _
    rw [Fin.sum_univ_one, Matrix.one_apply_eq, one_mul]
    simp only [unpad2D, Nat.zero_add, hadamard2D, mul_one]
    have h00' : (⟨(0 : Fin 1).1, by omega⟩, ⟨(0 : Fin 1).1, by omega⟩) =
        ((0 : Fin (0 + 1 + 0)), (0 : Fin (0 + 1 + 0))) := rfl
    rw [h00', hcoeff]
    apply Complex.ext <;> simp [geluComplex, gelu_zero]
  have hln_pos : NeuralNetwork.layerNormVec (1 / 2) θ.γ 0 (WithLp.toLp 2 (aPos (0, 0))) 0 =
      Real.sqrt (2 / 3) := by
    have hmean : NeuralNetwork.seqSampleMean (WithLp.toLp 2 (aPos (0, 0))) = 0 := by
      rw [NeuralNetwork.seqSampleMean_def, Fin.sum_univ_two]; simp [aPos]
    have hvar : NeuralNetwork.seqSampleVar (WithLp.toLp 2 (aPos (0, 0))) = 1 := by
      rw [NeuralNetwork.seqSampleVar_def, hmean, Fin.sum_univ_two]; simp [aPos]
    rw [NeuralNetwork.layerNormVec_apply, hmean, hvar]
    simp only [θ, Fin.isValue, Fin.val_zero, ↓reduceIte, sub_zero, one_mul, Pi.zero_apply,
      add_zero, aPos]
    have h32 : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
    rw [h32, one_div, ← Real.sqrt_inv, inv_div]
  have hln_neg : NeuralNetwork.layerNormVec (1 / 2) θ.γ 0 (WithLp.toLp 2 ((-aPos) (0, 0))) 0 =
      -Real.sqrt (2 / 3) := by
    have hmean : NeuralNetwork.seqSampleMean (WithLp.toLp 2 ((-aPos) (0, 0))) = 0 := by
      rw [NeuralNetwork.seqSampleMean_def, Fin.sum_univ_two]; simp [aPos]
    have hvar : NeuralNetwork.seqSampleVar (WithLp.toLp 2 ((-aPos) (0, 0))) = 1 := by
      rw [NeuralNetwork.seqSampleVar_def, hmean, Fin.sum_univ_two]; simp [aPos]
    rw [NeuralNetwork.layerNormVec_apply, hmean, hvar]
    simp only [θ, Fin.isValue, Fin.val_zero, ↓reduceIte, sub_zero, one_mul, Pi.zero_apply,
      add_zero, Pi.neg_apply, aPos]
    have h32 : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
    rw [h32, neg_div, ← neg_one_mul, one_div, ← Real.sqrt_inv, inv_div]; ring
  have hln_zero : NeuralNetwork.layerNormVec (1 / 2) θ.γ 0
      (WithLp.toLp 2 ((aPos + -aPos) (0, 0))) 0 = 0 := by
    have hmean : NeuralNetwork.seqSampleMean (WithLp.toLp 2 ((aPos + -aPos) (0, 0))) = 0 := by
      rw [NeuralNetwork.seqSampleMean_def, Fin.sum_univ_two]; simp [aPos]
    rw [NeuralNetwork.layerNormVec_apply, hmean]; simp [θ, aPos]
  have hs_pos : 0 < Real.sqrt (2 / 3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨θ, rfl, ⟨aPos, ?_⟩, ⟨aPos, -aPos, ?_⟩⟩
  · intro hzero
    have hval := congr_fun (congr_fun hzero (0, 0)) 0
    rw [hpafno_eval aPos, hln_pos] at hval
    have hre : gelu (Real.sqrt (2 / 3)) = 0 := by simpa using congr_arg Complex.re hval
    have h1 : 0 < gelu (Real.sqrt (2 / 3)) + gelu (-Real.sqrt (2 / 3)) :=
      gelu_add_neg_pos hs_pos
    have hneg_le : gelu (-Real.sqrt (2 / 3)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (setIntegral_nonneg measurableSet_Iic fun t _ ↦ gaussianPDFReal_nonneg 0 1 t)
    linarith
  · intro hadd
    have hval := congr_fun (congr_fun hadd (0, 0)) 0
    simp only [Pi.add_apply] at hval
    rw [hpafno_eval (aPos + -aPos), hpafno_eval aPos, hpafno_eval (-aPos),
      hln_zero, hln_pos, hln_neg, gelu_zero] at hval
    have hre : (0 : ℝ) = gelu (Real.sqrt (2 / 3)) + gelu (-Real.sqrt (2 / 3)) := by
      simpa using congr_arg Complex.re hval
    linarith [gelu_add_neg_pos hs_pos]

end Witness

end Papers.arxiv_2603_18527
