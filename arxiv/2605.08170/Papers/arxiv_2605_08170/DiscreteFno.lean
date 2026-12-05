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

public import Mathlib.Analysis.Fourier.ZMod
public import Papers.arxiv_2605_08170.Defs

import PaperLib.NumericalAnalysis.NeuralNetwork.Operations

/-!
# Discrete Periodic FNO Layers and Multi-Layer 1D FNO Architecture

This module formalizes the discrete periodic Fourier Neural Operator layer and multi-layer 1D
FNO architecture of Section 6.1 (`main.tex:447-476`, Table 1 ) and
Appendix B (, `main.tex:925-955`) of Nicole Hao, *Quantitative Sobolev
Approximation Bounds for Neural Operators with Empirical Validation on Burgers' Equation*
(`arXiv:2605.08170v2`) under standard Lean axioms:

* Low-pass spectral cutoff (`dft_discreteFnoSpectral_of_notMem`) and global Lipschitz continuity
  (`exists_lipschitzWith_discreteFnoActivated`) for `DiscreteFnoLayer N C_in C_out`.
* Nontrivial discrete FNO layer witness (`exists_nontrivial_discreteFnoLayer`).
* Exact parameter-count formulas (`DiscreteFno1dBlock.paramCount_eq_fno1dLayerParamCount`,
  `DiscreteFno1dModel.paramCount_eq_fno1dModelParamCount`) and global Lipschitz continuity
  (`DiscreteFno1dBlock.exists_lipschitzWith_linear`,
  `DiscreteFno1dBlock.exists_lipschitzWith_activated`,
  `DiscreteFno1dModel.exists_lipschitzWith_eval`) for `DiscreteFno1dBlock` and
  `DiscreteFno1dModel`.
* Exact parameter counts `fno1dModelParamCount_benchmarks` and explicit 4-layer benchmark models
  (`exists_benchmark_discreteFno1dModels`) at grid resolution `N_x = 256` for all eight Table 1
  configurations `(modes, width) ∈ {(4,16), (8,24), (8,48), (12,48), (16,64), (20,80), (24,96),
  (32,128)}` matching `11,633`, `42,665`, `163,409`, `237,137`, `549,569`, `1,060,657`,
  `1,819,553`, and `4,277,377` parameters.

## Main declarations

* `Papers.arxiv_2605_08170.dft_discreteFnoSpectral_of_notMem`, `discreteFnoLinearLM`,
  `exists_lipschitzWith_discreteFnoActivated`, `exists_nontrivial_discreteFnoLayer`.
* `Papers.arxiv_2605_08170.DiscreteFno1dBlock.paramCount_eq_fno1dLayerParamCount`,
  `Papers.arxiv_2605_08170.DiscreteFno1dModel.paramCount_eq_fno1dModelParamCount`,
  `Papers.arxiv_2605_08170.DiscreteFno1dBlock.exists_lipschitzWith_linear`,
  `Papers.arxiv_2605_08170.DiscreteFno1dBlock.exists_lipschitzWith_activated`,
  `Papers.arxiv_2605_08170.DiscreteFno1dModel.exists_lipschitzWith_eval`.
* `Papers.arxiv_2605_08170.fno1dModelParamCount_benchmarks`,
  `Papers.arxiv_2605_08170.exists_benchmark_discreteFno1dModels`.

## Source correspondence

* Appendix B (, `main.tex:925-955`): `dft_discreteFnoSpectral_of_notMem`,
  `exists_lipschitzWith_discreteFnoActivated`.
* Section 6.1 (`main.tex:447-476`, Table 1 ): `DiscreteFno1dBlock`,
  `DiscreteFno1dModel`, `fno1dModelParamCount_benchmarks`,
  `exists_benchmark_discreteFno1dModels`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_08170

open NeuralNetwork
open scoped NNReal

section DiscreteFNO

/-- Discrete periodic Fourier Neural Operator layer on a uniform `N`-point grid `ZMod N`
with `C_in` input channels, `C_out` output channels, and retained frequency set `modes`. -/
structure DiscreteFnoLayer (N C_in C_out : ℕ) where
  /-- Set of retained discrete frequency modes in `ZMod N`. -/
  modes : Finset (ZMod N)
  /-- Mode-wise complex linear multiplier `R_k ∈ ℂ^{C_out × C_in}` for `k ∈ modes`. -/
  R : ZMod N → Matrix (Fin C_out) (Fin C_in) ℂ
  /-- Pointwise skip-connection linear transformation `W ∈ ℂ^{C_out × C_in}`. -/
  W : Matrix (Fin C_out) (Fin C_in) ℂ

/-- Discrete spectral convolution `ℱ⁻¹(R(v̂))` on `ZMod N → Fin C_in → ℂ` via `ZMod.dft` and
its inverse `ZMod.dft.symm`. -/
def discreteFnoSpectral {N C_in C_out : ℕ} [NeZero N]
    (L : DiscreteFnoLayer N C_in C_out)
    (v : ZMod N → Fin C_in → ℂ) (j : ZMod N) (o : Fin C_out) : ℂ :=
  ZMod.dft.symm
    (fun k : ZMod N ↦
      if k ∈ L.modes then
        ∑ i : Fin C_in, L.R k o i * ZMod.dft (fun m ↦ v m i) k
      else 0)
    j

theorem discreteFnoSpectral_def {N C_in C_out : ℕ} [NeZero N]
    (L : DiscreteFnoLayer N C_in C_out)
    (v : ZMod N → Fin C_in → ℂ) (j : ZMod N) (o : Fin C_out) :
    discreteFnoSpectral L v j o =
      ZMod.dft.symm
        (fun k : ZMod N ↦
          if k ∈ L.modes then
            ∑ i : Fin C_in, L.R k o i * ZMod.dft (fun m ↦ v m i) k
          else 0)
        j := by
  rfl

/-- Discrete linear FNO update `FNO(v)(j) = ℱ⁻¹(R(v̂))(j) + W(v(j))` on `ZMod N`. -/
def discreteFnoLinear {N C_in C_out : ℕ} [NeZero N]
    (L : DiscreteFnoLayer N C_in C_out)
    (v : ZMod N → Fin C_in → ℂ) (j : ZMod N) (o : Fin C_out) : ℂ :=
  discreteFnoSpectral L v j o + ∑ i : Fin C_in, L.W o i * v j i

theorem discreteFnoLinear_def {N C_in C_out : ℕ} [NeZero N]
    (L : DiscreteFnoLayer N C_in C_out)
    (v : ZMod N → Fin C_in → ℂ) (j : ZMod N) (o : Fin C_out) :
    discreteFnoLinear L v j o =
      discreteFnoSpectral L v j o + ∑ i : Fin C_in, L.W o i * v j i := by
  rfl

/-- Nonlinear discrete FNO layer `j ↦ σ(ℱ⁻¹(R(v̂))(j) + W(v(j)))` with componentwise ReLU. -/
def discreteFnoActivated {N C_in C_out : ℕ} [NeZero N]
    (L : DiscreteFnoLayer N C_in C_out)
    (v : ZMod N → Fin C_in → ℂ) (j : ZMod N) (o : Fin C_out) : ℂ :=
  complexRelu (discreteFnoLinear L v j o)

@[simp]
lemma discreteFnoActivated_apply {N C_in C_out : ℕ} [NeZero N]
    (L : DiscreteFnoLayer N C_in C_out)
    (v : ZMod N → Fin C_in → ℂ) (j : ZMod N) (o : Fin C_out) :
    discreteFnoActivated L v j o = complexRelu (discreteFnoLinear L v j o) := by
  rfl

/-- Trainable real parameter count of a single 1D Fourier layer with `modes` retained Fourier
modes and channel width `width` (`2 * modes * width^2` spectral weights + `width^2 + width`
pointwise affine skip). -/
def fno1dLayerParamCount (modes width : ℕ) : ℕ :=
  2 * modes * width ^ 2 + width ^ 2 + width

theorem fno1dLayerParamCount_def (modes width : ℕ) :
    fno1dLayerParamCount modes width = 2 * modes * width ^ 2 + width ^ 2 + width := by
  rfl

/-- Trainable real parameter count of the 1D FNO architecture in Section 6.1 with `layers`
Fourier layers, 2D lifting `(u_0(x), x) ↦ ℝ^{width}` (`2 * width + width`), and 2-layer
projection `ℝ^{width} → ℝ^{128} → ℝ` (`width * 128 + 128 + 128 + 1`). -/
def fno1dModelParamCount (layers modes width : ℕ) : ℕ :=
  (2 * width + width) + layers * fno1dLayerParamCount modes width +
    (width * 128 + 128 + 128 + 1)

theorem fno1dModelParamCount_def (layers modes width : ℕ) :
    fno1dModelParamCount layers modes width =
      (2 * width + width) + layers * fno1dLayerParamCount modes width +
        (width * 128 + 128 + 128 + 1) := by
  rfl

/-- One Fourier layer of a real-valued 1D FNO (`Section 6.1`, `Appendix B`) on an `N`-point
grid with `modes` distinct retained Fourier modes and `width` channels. -/
@[ext]
structure DiscreteFno1dBlock (N modes width : ℕ) where
  /-- Injective selection of `modes` retained discrete Fourier frequencies in `ZMod N`. -/
  modeIdx : Fin modes ↪ ZMod N
  /-- Real parts of mode-wise complex spectral matrices `R_m ∈ ℂ^{width × width}`. -/
  spectralRe : Fin modes → Matrix (Fin width) (Fin width) ℝ
  /-- Imaginary parts of mode-wise complex spectral matrices `R_m ∈ ℂ^{width × width}`. -/
  spectralIm : Fin modes → Matrix (Fin width) (Fin width) ℝ
  /-- Pointwise affine skip transformation `W v(j) + b` across `width` channels. -/
  skip : NeuralNetwork.AffineLayer width width

/-- Associated `DiscreteFnoLayer` realizing the linear spectral and skip weights of `B`. -/
def DiscreteFno1dBlock.toDiscreteFnoLayer {N modes width : ℕ}
    (B : DiscreteFno1dBlock N modes width) : DiscreteFnoLayer N width width where
  modes := Finset.univ.map B.modeIdx
  R := fun k ↦ ∑ m : Fin modes, if B.modeIdx m = k then
    Matrix.of fun o i ↦ (⟨B.spectralRe m o i, B.spectralIm m o i⟩ : ℂ) else 0
  W := B.skip.weight.map Complex.ofReal

@[simp]
lemma DiscreteFno1dBlock.modes_toDiscreteFnoLayer {N modes width : ℕ}
    (B : DiscreteFno1dBlock N modes width) :
    B.toDiscreteFnoLayer.modes = Finset.univ.map B.modeIdx := by
  rfl

@[simp]
lemma DiscreteFno1dBlock.R_toDiscreteFnoLayer {N modes width : ℕ}
    (B : DiscreteFno1dBlock N modes width) (k : ZMod N) :
    B.toDiscreteFnoLayer.R k =
      ∑ m : Fin modes, if B.modeIdx m = k then
        Matrix.of fun o i ↦ (⟨B.spectralRe m o i, B.spectralIm m o i⟩ : ℂ) else 0 := by
  rfl

@[simp]
lemma DiscreteFno1dBlock.W_toDiscreteFnoLayer {N modes width : ℕ}
    (B : DiscreteFno1dBlock N modes width) :
    B.toDiscreteFnoLayer.W = B.skip.weight.map Complex.ofReal := by
  rfl

/-- Total real trainable parameter count of a `DiscreteFno1dBlock`: `2 * modes * width^2` spectral
parameters plus `width * (width + 1)` pointwise skip parameters. -/
def DiscreteFno1dBlock.paramCount {N modes width : ℕ}
    (B : DiscreteFno1dBlock N modes width) : ℕ :=
  2 * modes * width ^ 2 + B.skip.paramCount

theorem DiscreteFno1dBlock.paramCount_def {N modes width : ℕ}
    (B : DiscreteFno1dBlock N modes width) :
    B.paramCount = 2 * modes * width ^ 2 + B.skip.paramCount := by
  rfl

/-- Real-valued linear update of `DiscreteFno1dBlock B` on `v : ZMod N → Fin width → ℝ`. -/
def DiscreteFno1dBlock.linear {N modes width : ℕ} [NeZero N]
    (B : DiscreteFno1dBlock N modes width)
    (v : ZMod N → Fin width → ℝ) (j : ZMod N) (o : Fin width) : ℝ :=
  (discreteFnoLinear B.toDiscreteFnoLayer (fun m i ↦ (v m i : ℂ)) j o).re + B.skip.bias o

theorem DiscreteFno1dBlock.linear_def {N modes width : ℕ} [NeZero N]
    (B : DiscreteFno1dBlock N modes width)
    (v : ZMod N → Fin width → ℝ) (j : ZMod N) (o : Fin width) :
    B.linear v j o =
      (discreteFnoLinear B.toDiscreteFnoLayer (fun m i ↦ (v m i : ℂ)) j o).re +
        B.skip.bias o := by
  rfl

/-- Activated update `j, o ↦ relu (B.linear v j o)` of `DiscreteFno1dBlock B`. -/
def DiscreteFno1dBlock.activated {N modes width : ℕ} [NeZero N]
    (B : DiscreteFno1dBlock N modes width)
    (v : ZMod N → Fin width → ℝ) (j : ZMod N) (o : Fin width) : ℝ :=
  NeuralNetwork.relu (B.linear v j o)

theorem DiscreteFno1dBlock.activated_def {N modes width : ℕ} [NeZero N]
    (B : DiscreteFno1dBlock N modes width)
    (v : ZMod N → Fin width → ℝ) (j : ZMod N) (o : Fin width) :
    B.activated v j o = NeuralNetwork.relu (B.linear v j o) := by
  rfl

@[simp]
lemma DiscreteFno1dBlock.activated_apply {N modes width : ℕ} [NeZero N]
    (B : DiscreteFno1dBlock N modes width)
    (v : ZMod N → Fin width → ℝ) (j : ZMod N) (o : Fin width) :
    B.activated v j o = NeuralNetwork.relu (B.linear v j o) := by
  rfl

/-- Full 1D Fourier Neural Operator model (`Section 6.1`, `main.tex:447-476`) with lifting
`ℝ^2 → ℝ^{width}`, `layers` Fourier blocks, and two-layer projection `ℝ^{width} → ℝ^{128} → ℝ`. -/
@[ext]
structure DiscreteFno1dModel (N layers modes width : ℕ) where
  /-- Pointwise lifting layer `(u_0(x_j), x_j) ↦ ℝ^{width}`. -/
  lift : NeuralNetwork.AffineLayer 2 width
  /-- Stack of `layers` 1D Fourier blocks. -/
  blocks : Fin layers → DiscreteFno1dBlock N modes width
  /-- Hidden layer of the pointwise projection `ℝ^{width} → ℝ^{128}`. -/
  projHidden : NeuralNetwork.AffineLayer width 128
  /-- Output layer of the pointwise projection `ℝ^{128} → ℝ`. -/
  projOut : NeuralNetwork.AffineLayer 128 1

/-- Total real trainable parameter count of `DiscreteFno1dModel M`. -/
def DiscreteFno1dModel.paramCount {N layers modes width : ℕ}
    (M : DiscreteFno1dModel N layers modes width) : ℕ :=
  M.lift.paramCount + (∑ l : Fin layers, (M.blocks l).paramCount) +
    M.projHidden.paramCount + M.projOut.paramCount

theorem DiscreteFno1dModel.paramCount_def {N layers modes width : ℕ}
    (M : DiscreteFno1dModel N layers modes width) :
    M.paramCount =
      M.lift.paramCount + (∑ l : Fin layers, (M.blocks l).paramCount) +
        M.projHidden.paramCount + M.projOut.paramCount := by
  rfl

/-- Forward evaluation of a `DiscreteFno1dModel` at initial grid values `u₀ : ZMod N → ℝ`
using grid coordinates `gridPos : ZMod N → ℝ`. -/
def DiscreteFno1dModel.eval {N layers modes width : ℕ} [NeZero N]
    (gridPos : ZMod N → ℝ) (M : DiscreteFno1dModel N layers modes width)
    (u₀ : ZMod N → ℝ) (j : ZMod N) : ℝ :=
  let h₀ : ZMod N → Fin width → ℝ := fun m ↦ M.lift.eval ![u₀ m, gridPos m]
  let h_final := Fin.foldl layers (fun v l ↦ (M.blocks l).activated v) h₀
  M.projOut.eval (NeuralNetwork.multidimAct NeuralNetwork.relu (M.projHidden.eval (h_final j))) 0

theorem DiscreteFno1dModel.eval_def {N layers modes width : ℕ} [NeZero N]
    (gridPos : ZMod N → ℝ) (M : DiscreteFno1dModel N layers modes width)
    (u₀ : ZMod N → ℝ) (j : ZMod N) :
    M.eval gridPos u₀ j =
      let h₀ : ZMod N → Fin width → ℝ := fun m ↦ M.lift.eval ![u₀ m, gridPos m]
      let h_final := Fin.foldl layers (fun v l ↦ (M.blocks l).activated v) h₀
      M.projOut.eval
        (NeuralNetwork.multidimAct NeuralNetwork.relu (M.projHidden.eval (h_final j))) 0 := by
  rfl

/-- **Discrete low-pass frequency cutoff**: the discrete Fourier transform of
`discreteFnoSpectral L v` vanishes at every frequency `k ∉ L.modes`. -/
theorem dft_discreteFnoSpectral_of_notMem {N C_in C_out : ℕ} [NeZero N]
    (L : DiscreteFnoLayer N C_in C_out)
    (v : ZMod N → Fin C_in → ℂ) (o : Fin C_out) {k : ZMod N} (hk : k ∉ L.modes) :
    ZMod.dft (fun j ↦ discreteFnoSpectral L v j o) k = 0 := by
  have heq : (fun j ↦ discreteFnoSpectral L v j o) =
      ZMod.dft.symm
        (fun m : ZMod N ↦
          if m ∈ L.modes then
            ∑ i : Fin C_in, L.R m o i * ZMod.dft (fun j ↦ v j i) m
          else 0) := by
    ext j
    rw [discreteFnoSpectral_def]
  rw [heq, ZMod.dft.apply_symm_apply]
  simp [hk]

/-- `ℂ`-linear map induced by `discreteFnoLinear L` on `ZMod N → Fin C_in → ℂ`. -/
def discreteFnoLinearLM {N C_in C_out : ℕ} [NeZero N]
    (L : DiscreteFnoLayer N C_in C_out) :
    (ZMod N → Fin C_in → ℂ) →ₗ[ℂ] (ZMod N → Fin C_out → ℂ) where
  toFun := discreteFnoLinear L
  map_add' u v := by
    ext j o
    simp only [discreteFnoLinear_def, discreteFnoSpectral_def, Pi.add_apply]
    have hdft_add : ∀ i : Fin C_in,
        ZMod.dft (fun m ↦ u m i + v m i) =
          ZMod.dft (fun m ↦ u m i) + ZMod.dft (fun m ↦ v m i) := fun i ↦
      map_add ZMod.dft (fun m ↦ u m i) (fun m ↦ v m i)
    have hspec_fn :
        (fun k : ZMod N ↦
          if k ∈ L.modes then
            ∑ i : Fin C_in, L.R k o i * ZMod.dft (fun m ↦ u m i + v m i) k
          else 0) =
        (fun k : ZMod N ↦
          if k ∈ L.modes then
            ∑ i : Fin C_in, L.R k o i * ZMod.dft (fun m ↦ u m i) k
          else 0) +
        (fun k : ZMod N ↦
          if k ∈ L.modes then
            ∑ i : Fin C_in, L.R k o i * ZMod.dft (fun m ↦ v m i) k
          else 0) := by
      ext k
      simp only [hdft_add, Pi.add_apply]
      split_ifs <;> simp [mul_add, Finset.sum_add_distrib]
    rw [hspec_fn, map_add ZMod.dft.symm]
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c v := by
    ext j o
    simp only [discreteFnoLinear_def, discreteFnoSpectral_def, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    have hdft_smul : ∀ i : Fin C_in,
        ZMod.dft (fun m ↦ c * v m i) = c • ZMod.dft (fun m ↦ v m i) := fun i ↦
      map_smul ZMod.dft c (fun m ↦ v m i)
    have hspec_fn :
        (fun k : ZMod N ↦
          if k ∈ L.modes then
            ∑ i : Fin C_in, L.R k o i * ZMod.dft (fun m ↦ c * v m i) k
          else 0) =
        c • (fun k : ZMod N ↦
          if k ∈ L.modes then
            ∑ i : Fin C_in, L.R k o i * ZMod.dft (fun m ↦ v m i) k
          else 0) := by
      ext k
      simp only [hdft_smul, Pi.smul_apply, smul_eq_mul]
      split_ifs
      · simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      · simp
    rw [hspec_fn, map_smul ZMod.dft.symm]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_add]
    congr 1
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Lipschitz continuity of discrete FNO layers with ReLU (`Section 6.1`, `Appendix B`)**:
`discreteFnoActivated L` is globally Lipschitz on `ZMod N → Fin C_in → ℂ`. -/
theorem exists_lipschitzWith_discreteFnoActivated {N C_in C_out : ℕ} [NeZero N]
    (L : DiscreteFnoLayer N C_in C_out) :
    ∃ K_lip : ℝ≥0, LipschitzWith K_lip (discreteFnoActivated L) := by
  let clm := (discreteFnoLinearLM L).toContinuousLinearMap
  refine ⟨‖clm‖₊, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  have hact : dist (discreteFnoActivated L u) (discreteFnoActivated L v) ≤
      dist (discreteFnoLinear L u) (discreteFnoLinear L v) := by
    rw [dist_pi_le_iff dist_nonneg]
    intro j
    rw [dist_pi_le_iff dist_nonneg]
    intro o
    rw [discreteFnoActivated_apply, discreteFnoActivated_apply]
    have hstep : dist (complexRelu (discreteFnoLinear L u j o))
        (complexRelu (discreteFnoLinear L v j o)) ≤
        dist (discreteFnoLinear L u j o) (discreteFnoLinear L v j o) := by
      simpa using lipschitzWith_complexRelu.dist_le_mul
        (discreteFnoLinear L u j o) (discreteFnoLinear L v j o)
    exact hstep.trans
      ((dist_le_pi_dist (discreteFnoLinear L u j) (discreteFnoLinear L v j) o).trans
      (dist_le_pi_dist (discreteFnoLinear L u) (discreteFnoLinear L v) j))
  exact hact.trans (clm.lipschitzWith.dist_le_mul u v)

/-- Non-vacuity witness for `DiscreteFnoLayer`: on `ZMod 4`, there exists a nontrivial discrete FNO
layer with low-pass cutoff at frequency `2` and strictly nonzero activated output on constant input
`1`. -/
theorem exists_nontrivial_discreteFnoLayer :
    ∃ (L : DiscreteFnoLayer 4 1 1) (v : ZMod 4 → Fin 1 → ℂ),
      ZMod.dft (fun j ↦ discreteFnoSpectral L v j 0) 2 = 0 ∧
      discreteFnoActivated L v 0 0 ≠ 0 := by
  let L : DiscreteFnoLayer 4 1 1 :=
    { modes := {0, 1}
      R := fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ)
      W := Matrix.of fun _ _ ↦ (2 : ℂ) }
  let v : ZMod 4 → Fin 1 → ℂ := fun _ _ ↦ (1 : ℂ)
  have hcut : ZMod.dft (fun j ↦ discreteFnoSpectral L v j 0) 2 = 0 :=
    dft_discreteFnoSpectral_of_notMem L v 0 (by decide)
  have hdft_const : ZMod.dft (fun _ : ZMod 4 ↦ (1 : ℂ)) = Pi.single 0 (4 : ℂ) := by
    have hsymm : ZMod.dft.symm (Pi.single 0 (4 : ℂ)) = fun _ : ZMod 4 ↦ (1 : ℂ) := by
      ext j
      rw [ZMod.invDFT_apply, Finset.sum_eq_single 0]
      · simp
      · intro k _ hk
        simp [Pi.single_eq_of_ne hk]
      · simp
    calc ZMod.dft (fun _ : ZMod 4 ↦ (1 : ℂ))
        = ZMod.dft (ZMod.dft.symm (Pi.single 0 (4 : ℂ))) := by rw [hsymm]
      _ = Pi.single 0 (4 : ℂ) := ZMod.dft.apply_symm_apply _
  have hspec0 : discreteFnoSpectral L v 0 0 = 1 := by
    rw [discreteFnoSpectral_def]
    have hfn : (fun k : ZMod 4 ↦
        if k ∈ L.modes then ∑ i : Fin 1, L.R k 0 i * ZMod.dft (fun m ↦ v m i) k else 0) =
        Pi.single 0 (4 : ℂ) := by
      ext k
      simp only [Fin.sum_univ_one]
      have hdft_k : ZMod.dft (fun _ : ZMod 4 ↦ (1 : ℂ)) k =
          (Pi.single (0 : ZMod 4) (4 : ℂ) : ZMod 4 → ℂ) k := by
        simpa using congrFun hdft_const k
      change (if k ∈ L.modes then L.R k 0 0 * ZMod.dft (fun _ : ZMod 4 ↦ (1 : ℂ)) k else 0) = _
      by_cases hk0 : k = 0
      · subst hk0
        have hm0 : (0 : ZMod 4) ∈ L.modes := by decide
        simp [L, hm0, hdft_k]
      · rw [hdft_k, Pi.single_eq_of_ne hk0, mul_zero]
        split_ifs <;> simp
    rw [hfn, ZMod.invDFT_apply, Finset.sum_eq_single 0]
    · simp
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk]
    · simp
  have hact3 : discreteFnoActivated L v 0 0 = 3 := by
    rw [discreteFnoActivated_apply, discreteFnoLinear_def, hspec0]
    simp only [Fin.sum_univ_one]
    have hskip : L.W 0 0 * v 0 0 = 2 := by simp [L, v]
    rw [hskip]
    have h3 : (1 : ℂ) + 2 = 3 := by norm_num
    rw [h3]
    apply Complex.ext <;>
      simp [NeuralNetwork.relu_eq_self_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
  refine ⟨L, v, hcut, ?_⟩
  rw [hact3]
  norm_num

/-- Real trainable parameter count of a `DiscreteFno1dBlock N modes width` agrees exactly with
`fno1dLayerParamCount modes width` (`Section 6.1`). -/
theorem DiscreteFno1dBlock.paramCount_eq_fno1dLayerParamCount {N modes width : ℕ}
    (B : DiscreteFno1dBlock N modes width) :
    B.paramCount = fno1dLayerParamCount modes width := by
  rw [DiscreteFno1dBlock.paramCount_def, fno1dLayerParamCount_def,
    NeuralNetwork.AffineLayer.paramCount_eq]
  ring

/-- Total real trainable parameter count of a `DiscreteFno1dModel N layers modes width` agrees
exactly with `fno1dModelParamCount layers modes width` (`Section 6.1`, `main.tex:447-476`). -/
theorem DiscreteFno1dModel.paramCount_eq_fno1dModelParamCount
    {N layers modes width : ℕ} (M : DiscreteFno1dModel N layers modes width) :
    M.paramCount = fno1dModelParamCount layers modes width := by
  rw [DiscreteFno1dModel.paramCount_def, fno1dModelParamCount_def]
  have hsum : (∑ l : Fin layers, (M.blocks l).paramCount) =
      layers * fno1dLayerParamCount modes width := by
    simp [DiscreteFno1dBlock.paramCount_eq_fno1dLayerParamCount]
  rw [hsum, NeuralNetwork.AffineLayer.paramCount_eq, NeuralNetwork.AffineLayer.paramCount_eq,
    NeuralNetwork.AffineLayer.paramCount_eq]
  ring

/-- Global Lipschitz continuity of the linear update of `DiscreteFno1dBlock B`. -/
theorem DiscreteFno1dBlock.exists_lipschitzWith_linear {N modes width : ℕ} [NeZero N]
    (B : DiscreteFno1dBlock N modes width) :
    ∃ K_lip : ℝ≥0, LipschitzWith K_lip B.linear := by
  let clm := (discreteFnoLinearLM B.toDiscreteFnoLayer).toContinuousLinearMap
  refine ⟨‖clm‖₊, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  rw [dist_pi_le_iff (mul_nonneg (‖clm‖₊).coe_nonneg dist_nonneg)]
  intro j
  rw [dist_pi_le_iff (mul_nonneg (‖clm‖₊).coe_nonneg dist_nonneg)]
  intro o
  rw [DiscreteFno1dBlock.linear_def, DiscreteFno1dBlock.linear_def, Real.dist_eq]
  have hsub : (discreteFnoLinear B.toDiscreteFnoLayer (fun m i ↦ (u m i : ℂ)) j o).re +
      B.skip.bias o -
      ((discreteFnoLinear B.toDiscreteFnoLayer (fun m i ↦ (v m i : ℂ)) j o).re +
        B.skip.bias o) =
      (discreteFnoLinear B.toDiscreteFnoLayer (fun m i ↦ (u m i : ℂ)) j o -
        discreteFnoLinear B.toDiscreteFnoLayer (fun m i ↦ (v m i : ℂ)) j o).re := by
    simp
  rw [hsub]
  have hre_le := Complex.abs_re_le_norm
    (discreteFnoLinear B.toDiscreteFnoLayer (fun m i ↦ (u m i : ℂ)) j o -
      discreteFnoLinear B.toDiscreteFnoLayer (fun m i ↦ (v m i : ℂ)) j o)
  have hd1 : ‖discreteFnoLinear B.toDiscreteFnoLayer (fun m i ↦ (u m i : ℂ)) j o -
      discreteFnoLinear B.toDiscreteFnoLayer (fun m i ↦ (v m i : ℂ)) j o‖ ≤
      (‖clm‖₊ : ℝ) * dist (fun m i ↦ (u m i : ℂ)) (fun m i ↦ (v m i : ℂ)) := by
    rw [← Complex.dist_eq]
    exact ((dist_le_pi_dist _ _ o).trans (dist_le_pi_dist _ _ j)).trans
      (clm.lipschitzWith.dist_le_mul _ _)
  have hdist_in : dist (fun m i ↦ (u m i : ℂ)) (fun m i ↦ (v m i : ℂ)) ≤ dist u v := by
    rw [dist_pi_le_iff dist_nonneg]
    intro m
    rw [dist_pi_le_iff dist_nonneg]
    intro i
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm]
    exact (dist_le_pi_dist (u m) (v m) i).trans (dist_le_pi_dist u v m)
  exact hre_le.trans (hd1.trans (mul_le_mul_of_nonneg_left hdist_in (‖clm‖₊).coe_nonneg))

/-- Global Lipschitz continuity of the ReLU-activated update of `DiscreteFno1dBlock B`. -/
theorem DiscreteFno1dBlock.exists_lipschitzWith_activated {N modes width : ℕ} [NeZero N]
    (B : DiscreteFno1dBlock N modes width) :
    ∃ K_lip : ℝ≥0, LipschitzWith K_lip B.activated := by
  obtain ⟨K_lin, hlin⟩ := B.exists_lipschitzWith_linear
  refine ⟨K_lin, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  rw [dist_pi_le_iff (mul_nonneg K_lin.coe_nonneg dist_nonneg)]
  intro j
  rw [dist_pi_le_iff (mul_nonneg K_lin.coe_nonneg dist_nonneg)]
  intro o
  rw [DiscreteFno1dBlock.activated_apply, DiscreteFno1dBlock.activated_apply]
  have hrelu := NeuralNetwork.lipschitzWith_relu.dist_le_mul (B.linear u j o) (B.linear v j o)
  simp only [NNReal.coe_one, one_mul] at hrelu
  have h1 := (dist_le_pi_dist (B.linear u j) (B.linear v j) o).trans
    (dist_le_pi_dist (B.linear u) (B.linear v) j)
  exact hrelu.trans (h1.trans (hlin.dist_le_mul u v))

private lemma exists_lipschitzWith_affineLayer_eval {m n : ℕ}
    (L : NeuralNetwork.AffineLayer m n) :
    ∃ K_lip : ℝ≥0, LipschitzWith K_lip L.eval := by
  let clm := (Matrix.mulVecLin L.weight).toContinuousLinearMap
  refine ⟨‖clm‖₊, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  have hdiff : dist (L.eval x) (L.eval y) = dist (clm x) (clm y) := by
    rw [NeuralNetwork.AffineLayer.eval_def, NeuralNetwork.AffineLayer.eval_def]
    exact dist_add_right (L.weight.mulVec x) (L.weight.mulVec y) L.bias
  rw [hdiff]
  exact clm.lipschitzWith.dist_le_mul x y

/-- Global Lipschitz continuity of the full multi-layer 1D FNO forward operator
`M.eval gridPos : (ZMod N → ℝ) → (ZMod N → ℝ)` (`Section 6.1`). -/
theorem DiscreteFno1dModel.exists_lipschitzWith_eval {N layers modes width : ℕ} [NeZero N]
    (gridPos : ZMod N → ℝ) (M : DiscreteFno1dModel N layers modes width) :
    ∃ K_lip : ℝ≥0, LipschitzWith K_lip (M.eval gridPos) := by
  obtain ⟨K_lift, hK_lift⟩ := exists_lipschitzWith_affineLayer_eval M.lift
  obtain ⟨K_projH, hK_projH⟩ := exists_lipschitzWith_affineLayer_eval M.projHidden
  obtain ⟨K_projO, hK_projO⟩ := exists_lipschitzWith_affineLayer_eval M.projOut
  have hblock : ∀ l : Fin layers, ∃ K_l : ℝ≥0, LipschitzWith K_l (M.blocks l).activated :=
    fun l ↦ (M.blocks l).exists_lipschitzWith_activated
  choose K_blk hK_blk using hblock
  let liftOp : (ZMod N → ℝ) → ZMod N → Fin width → ℝ := fun u₀ m ↦ M.lift.eval ![u₀ m, gridPos m]
  have hlift_op : LipschitzWith K_lift liftOp := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro u v
    rw [dist_pi_le_iff (mul_nonneg K_lift.coe_nonneg dist_nonneg)]
    intro m
    refine (hK_lift.dist_le_mul ![u m, gridPos m] ![v m, gridPos m]).trans
      (mul_le_mul_of_nonneg_left ?_ K_lift.coe_nonneg)
    rw [dist_pi_le_iff dist_nonneg]
    intro i
    fin_cases i
    · simpa using dist_le_pi_dist u v m
    · simp
  have hfold : ∀ (k : ℕ) (hk : k ≤ layers), ∃ K_f : ℝ≥0, LipschitzWith K_f
      (fun u₀ : ZMod N → ℝ ↦
        Fin.foldl k (fun v l ↦ (M.blocks ⟨l.1, lt_of_lt_of_le l.2 hk⟩).activated v)
          (liftOp u₀)) := by
    intro k
    induction k with
    | zero =>
        intro _
        simpa using ⟨K_lift, hlift_op⟩
    | succ k ih =>
        intro hk
        obtain ⟨K_prev, hprev⟩ := ih (Nat.le_of_succ_le hk)
        let l_last : Fin layers := ⟨k, hk⟩
        refine ⟨K_blk l_last * K_prev, ?_⟩
        rw [lipschitzWith_iff_dist_le_mul]
        intro u v
        simp only [Fin.foldl_succ_last, Fin.val_last]
        have hstep1 := (hK_blk l_last).dist_le_mul
          (Fin.foldl k (fun x (l : Fin k) ↦
            (M.blocks ⟨l.1, lt_of_lt_of_le l.2 (Nat.le_of_succ_le hk)⟩).activated x) (liftOp u))
          (Fin.foldl k (fun x (l : Fin k) ↦
            (M.blocks ⟨l.1, lt_of_lt_of_le l.2 (Nat.le_of_succ_le hk)⟩).activated x) (liftOp v))
        have hstep2 := hprev.dist_le_mul u v
        calc dist _ _ ≤ (K_blk l_last : ℝ) * dist _ _ := by simpa [Fin.castSucc] using hstep1
          _ ≤ (K_blk l_last : ℝ) * ((K_prev : ℝ) * dist u v) :=
              mul_le_mul_of_nonneg_left hstep2 (K_blk l_last).coe_nonneg
          _ = ((K_blk l_last * K_prev : ℝ≥0) : ℝ) * dist u v := by push_cast; ring
  obtain ⟨K_body, hK_body⟩ := hfold layers (le_refl layers)
  let projOp : (ZMod N → Fin width → ℝ) → ZMod N → ℝ := fun h j ↦
    M.projOut.eval (NeuralNetwork.multidimAct NeuralNetwork.relu (M.projHidden.eval (h j))) 0
  have hact_relu : LipschitzWith 1 (NeuralNetwork.multidimAct NeuralNetwork.relu (d := 128)) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simp only [NNReal.coe_one, one_mul]
    rw [dist_pi_le_iff dist_nonneg]
    intro i
    rw [NeuralNetwork.multidimAct_apply, NeuralNetwork.multidimAct_apply]
    have hrelu := NeuralNetwork.lipschitzWith_relu.dist_le_mul (x i) (y i)
    simp only [NNReal.coe_one, one_mul] at hrelu
    exact hrelu.trans (dist_le_pi_dist x y i)
  have hproj_op : LipschitzWith (K_projO * K_projH) projOp := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro h₁ h₂
    rw [dist_pi_le_iff (mul_nonneg (K_projO * K_projH).coe_nonneg dist_nonneg)]
    intro j
    have a1 := (dist_le_pi_dist _ _ (0 : Fin 1)).trans (hK_projO.dist_le_mul
      (NeuralNetwork.multidimAct NeuralNetwork.relu (M.projHidden.eval (h₁ j)))
      (NeuralNetwork.multidimAct NeuralNetwork.relu (M.projHidden.eval (h₂ j))))
    have a2 := hact_relu.dist_le_mul (M.projHidden.eval (h₁ j)) (M.projHidden.eval (h₂ j))
    simp only [NNReal.coe_one, one_mul] at a2
    have a3 := hK_projH.dist_le_mul (h₁ j) (h₂ j)
    have a4 := dist_le_pi_dist h₁ h₂ j
    calc dist (projOp h₁ j) (projOp h₂ j)
        ≤ (K_projO : ℝ) * ((K_projH : ℝ) * dist h₁ h₂) :=
          a1.trans (mul_le_mul_of_nonneg_left (a2.trans (a3.trans
            (mul_le_mul_of_nonneg_left a4 K_projH.coe_nonneg))) K_projO.coe_nonneg)
      _ = ((K_projO * K_projH : ℝ≥0) : ℝ) * dist h₁ h₂ := by push_cast; ring
  refine ⟨K_projO * K_projH * K_body, ?_⟩
  have heval_eq : M.eval gridPos = fun u₀ ↦
      projOp (Fin.foldl layers (fun v l ↦ (M.blocks l).activated v) (liftOp u₀)) := by
    ext u₀ j
    exact DiscreteFno1dModel.eval_def gridPos M u₀ j
  rw [heval_eq]
  exact hproj_op.comp hK_body

/-- Exact parameter counts for all eight 4-layer FNO configurations in Table 1
(, `Section 6.1`, `main.tex:454-476`): `(modes, width) ∈ {(4,16), (8,24),
(8,48), (12,48), (16,64), (20,80), (24,96), (32,128)}` matching `11,633`, `42,665`, `163,409`,
`237,137`, `549,569`, `1,060,657`, `1,819,553`, and `4,277,377` parameters. -/
theorem fno1dModelParamCount_benchmarks :
    fno1dModelParamCount 4 4 16 = 11633 ∧
    fno1dModelParamCount 4 8 24 = 42665 ∧
    fno1dModelParamCount 4 8 48 = 163409 ∧
    fno1dModelParamCount 4 12 48 = 237137 ∧
    fno1dModelParamCount 4 16 64 = 549569 ∧
    fno1dModelParamCount 4 20 80 = 1060657 ∧
    fno1dModelParamCount 4 24 96 = 1819553 ∧
    fno1dModelParamCount 4 32 128 = 4277377 := by
  simp only [fno1dModelParamCount_def, fno1dLayerParamCount_def]
  decide

private def mkBenchmarkModeIdx (N modes : ℕ) (hm : modes ≤ N) :
    Fin modes ↪ ZMod N :=
  ⟨fun m ↦ (m.1 : ZMod N), fun m₁ m₂ h ↦ by
    have h1 : m₁.1 < N := lt_of_lt_of_le m₁.2 hm
    have h2 : m₂.1 < N := lt_of_lt_of_le m₂.2 hm
    have hv : ((m₁.1 : ZMod N).val) = ((m₂.1 : ZMod N).val) := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
    exact Fin.ext hv⟩

@[simp]
private lemma mkBenchmarkModeIdx_apply {N modes : ℕ}
    (hm : modes ≤ N) (m : Fin modes) :
    mkBenchmarkModeIdx N modes hm m = (m.1 : ZMod N) := rfl

private def mkBenchmarkBlock (N modes width : ℕ) (hm : modes ≤ N) :
    DiscreteFno1dBlock N modes width where
  modeIdx := mkBenchmarkModeIdx N modes hm
  spectralRe := fun m ↦ if m.1 = 0 then Matrix.of fun _ _ ↦ (1 : ℝ) else 0
  spectralIm := 0
  skip := ⟨1, 0⟩

private def mkBenchmarkModel (N modes width : ℕ) (hm : modes ≤ N) :
    DiscreteFno1dModel N 4 modes width where
  lift := ⟨Matrix.of fun _ _ ↦ (1 : ℝ), 0⟩
  blocks := fun _ ↦ mkBenchmarkBlock N modes width hm
  projHidden := ⟨Matrix.of fun _ _ ↦ (1 : ℝ), 0⟩
  projOut := ⟨Matrix.of fun _ _ ↦ (1 : ℝ), 0⟩

private lemma mkBenchmarkBlock_activated_nonneg_and_pos {N modes width : ℕ} [NeZero N]
    (hm : modes ≤ N) (hmodes : 0 < modes)
    {v : ZMod N → Fin width → ℝ} (hv_nn : ∀ j i, 0 ≤ v j i) (hv0 : ∀ i, 1 ≤ v 0 i) :
    (∀ j o, 0 ≤ (mkBenchmarkBlock N modes width hm).activated v j o) ∧
      (∀ o, 1 ≤ (mkBenchmarkBlock N modes width hm).activated v 0 o) := by
  let B := mkBenchmarkBlock N modes width hm
  have hspec_nn : ∀ j o, 0 ≤
      (discreteFnoSpectral B.toDiscreteFnoLayer (fun m i ↦ (v m i : ℂ)) j o).re := by
    intro j o
    rw [discreteFnoSpectral_def]
    let m₀ : Fin modes := ⟨0, hmodes⟩
    have hm₀_idx : B.modeIdx m₀ = 0 := by simp [B, mkBenchmarkBlock, m₀]
    have hm₀_in : (0 : ZMod N) ∈ B.toDiscreteFnoLayer.modes := by
      rw [DiscreteFno1dBlock.modes_toDiscreteFnoLayer, Finset.mem_map]
      exact ⟨m₀, Finset.mem_univ m₀, hm₀_idx⟩
    have hcoeff_single :
        (fun k : ZMod N ↦
          if k ∈ B.toDiscreteFnoLayer.modes then
            ∑ i : Fin width, B.toDiscreteFnoLayer.R k o i *
              ZMod.dft (fun m ↦ (v m i : ℂ)) k
          else 0) =
        Pi.single 0 ((∑ i : Fin width, ∑ m : ZMod N, v m i : ℝ) : ℂ) := by
      ext k
      by_cases hk0 : k = 0
      · subst hk0
        rw [Pi.single_eq_same]
        simp only [hm₀_in, ↓reduceIte]
        have hR0 : ∀ i : Fin width, B.toDiscreteFnoLayer.R 0 o i = 1 := by
          intro i
          rw [DiscreteFno1dBlock.R_toDiscreteFnoLayer]
          simp only [Matrix.sum_apply, Matrix.ite_apply, Matrix.zero_apply]
          rw [Finset.sum_eq_single m₀]
          · simp [B, mkBenchmarkBlock, m₀]; rfl
          · intro m _ hm_ne
            have hm1 : m.1 ≠ 0 := fun hz ↦ hm_ne (Fin.ext hz)
            have hmode_ne : B.modeIdx m ≠ 0 := by
              intro hz
              have hval := congrArg ZMod.val hz
              have hmN : m.1 < N := lt_of_lt_of_le m.2 hm
              simp only [B, mkBenchmarkBlock, mkBenchmarkModeIdx_apply] at hval
              rw [ZMod.val_natCast_of_lt hmN, ZMod.val_zero] at hval
              exact hm1 hval
            simp [B, hmode_ne]
          · simp
        simp_rw [hR0, one_mul, ZMod.dft_apply_zero, Complex.ofReal_sum]
      · rw [Pi.single_eq_of_ne hk0]
        split_ifs
        · refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hRk : B.toDiscreteFnoLayer.R k o i = 0 := by
            rw [DiscreteFno1dBlock.R_toDiscreteFnoLayer]
            simp only [Matrix.sum_apply, Matrix.ite_apply, Matrix.zero_apply]
            refine Finset.sum_eq_zero fun m _ ↦ ?_
            split_ifs with hmk
            · have hm0 : m.1 ≠ 0 := by
                intro hz
                apply hk0
                rw [← hmk]
                simp [B, mkBenchmarkBlock, hz]
              simp [B, mkBenchmarkBlock, hm0]; rfl
            · rfl
          rw [hRk, zero_mul]
        · rfl
    rw [hcoeff_single, ZMod.invDFT_apply, Finset.sum_eq_single 0]
    · have hsum_nn : 0 ≤ ∑ i : Fin width, ∑ m : ZMod N, v m i :=
        Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun m _ ↦ hv_nn m i
      have hre_inv : (((N : ℕ) : ℂ)⁻¹ *
          ((∑ i : Fin width, ∑ m : ZMod N, v m i : ℝ) : ℂ)).re =
          (N : ℝ)⁻¹ * ∑ i : Fin width, ∑ m : ZMod N, v m i := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
          Complex.ofReal_re]
      have hchar : ZMod.stdAddChar ((0 : ZMod N) * j) = 1 := by simp
      rw [hchar, one_smul, Pi.single_eq_same, smul_eq_mul, hre_inv]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) hsum_nn
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk]
    · simp
  have hlin_ge : ∀ j o, v j o ≤ B.linear v j o := by
    intro j o
    rw [DiscreteFno1dBlock.linear_def, discreteFnoLinear_def, Complex.add_re]
    have hskip_eq : (∑ i : Fin width, B.toDiscreteFnoLayer.W o i * (v j i : ℂ)).re +
        B.skip.bias o = v j o := by
      have hbias : B.skip.bias o = 0 := rfl
      have hW : ∀ i : Fin width, B.toDiscreteFnoLayer.W o i = if o = i then 1 else 0 := by
        intro i
        rw [DiscreteFno1dBlock.W_toDiscreteFnoLayer, Matrix.map_apply]
        change Complex.ofReal ((1 : Matrix (Fin width) (Fin width) ℝ) o i) = _
        rw [Matrix.one_apply]
        split_ifs <;> simp
      simp_rw [hW, Complex.re_sum]
      rw [hbias, add_zero, Finset.sum_eq_single o]
      · simp
      · intro i _ hi
        simp [Ne.symm hi]
      · simp
    linarith [hspec_nn j o]
  refine ⟨fun j o ↦ ?_, fun o ↦ ?_⟩
  · rw [DiscreteFno1dBlock.activated_apply]
    exact NeuralNetwork.relu_nonneg _
  · rw [DiscreteFno1dBlock.activated_apply]
    have h1 : 1 ≤ B.linear v 0 o := (hv0 o).trans (hlin_ge 0 o)
    rw [NeuralNetwork.relu_eq_self_of_nonneg (zero_le_one.trans h1)]
    exact h1

private lemma mkBenchmarkModel_spec {N modes width : ℕ} [NeZero N]
    (hm : modes ≤ N) (hmodes : 0 < modes) (hwidth : 0 < width) :
    (mkBenchmarkModel N modes width hm).paramCount = fno1dModelParamCount 4 modes width ∧
      0 < (mkBenchmarkModel N modes width hm).eval
        (fun j ↦ (j.val : ℝ) / (N : ℝ)) (fun _ ↦ 1) 0 := by
  let M := mkBenchmarkModel N modes width hm
  refine ⟨M.paramCount_eq_fno1dModelParamCount, ?_⟩
  rw [DiscreteFno1dModel.eval_def]
  dsimp only
  let gridPos : ZMod N → ℝ := fun j ↦ (j.val : ℝ) / (N : ℝ)
  let h₀ : ZMod N → Fin width → ℝ := fun m ↦ M.lift.eval ![1, gridPos m]
  have hh0_nn : ∀ m o, 0 ≤ h₀ m o := by
    intro m o
    simp only [h₀, M, mkBenchmarkModel, NeuralNetwork.AffineLayer.eval_apply, Matrix.of_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul, Pi.zero_apply, add_zero]
    have hg : 0 ≤ gridPos m := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    linarith
  have hh0_pos : ∀ o, 1 ≤ h₀ 0 o := by
    intro o
    simp only [h₀, M, mkBenchmarkModel, NeuralNetwork.AffineLayer.eval_apply, Matrix.of_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul, Pi.zero_apply, add_zero, gridPos, ZMod.val_zero, Nat.cast_zero, zero_div]
    norm_num
  have hfold : ∀ (k : ℕ),
      (∀ m o, 0 ≤ Fin.foldl k
        (fun v _ ↦ (mkBenchmarkBlock N modes width hm).activated v) h₀ m o) ∧
      (∀ o, 1 ≤ Fin.foldl k
        (fun v _ ↦ (mkBenchmarkBlock N modes width hm).activated v) h₀ 0 o) := by
    intro k
    induction k with
    | zero => exact ⟨hh0_nn, hh0_pos⟩
    | succ k ih =>
        simpa only [Fin.foldl_succ_last] using
          mkBenchmarkBlock_activated_nonneg_and_pos hm hmodes ih.1 ih.2
  have hfinal_ge : ∀ o : Fin width,
      1 ≤ Fin.foldl 4 (fun v l ↦ (M.blocks l).activated v) h₀ 0 o := (hfold 4).2
  let o₀ : Fin width := ⟨0, hwidth⟩
  have hhid_pos : ∀ k : Fin 128,
      1 ≤ NeuralNetwork.multidimAct NeuralNetwork.relu
        (M.projHidden.eval (Fin.foldl 4 (fun v l ↦ (M.blocks l).activated v) h₀ 0)) k := by
    intro k
    rw [NeuralNetwork.multidimAct_apply]
    have hpre : 1 ≤ M.projHidden.eval
        (Fin.foldl 4 (fun v l ↦ (M.blocks l).activated v) h₀ 0) k := by
      have hterm_nn : ∀ i : Fin width,
          0 ≤ 1 * Fin.foldl 4 (fun v l ↦ (M.blocks l).activated v) h₀ 0 i :=
        fun i ↦ mul_nonneg zero_le_one (zero_le_one.trans (hfinal_ge i))
      have hsingle := Finset.single_le_sum (fun i _ ↦ hterm_nn i) (Finset.mem_univ o₀)
      have ho₀ := hfinal_ge o₀
      simp only [M, mkBenchmarkModel, NeuralNetwork.AffineLayer.eval_apply, Matrix.of_apply,
        Matrix.mulVec, dotProduct, one_mul, Pi.zero_apply, add_zero] at hsingle ⊢
      exact ho₀.trans hsingle
    rw [NeuralNetwork.relu_eq_self_of_nonneg (zero_le_one.trans hpre)]
    exact hpre
  have h0_le : 1 ≤ ∑ k : Fin 128,
      1 * NeuralNetwork.multidimAct NeuralNetwork.relu
        (M.projHidden.eval (Fin.foldl 4 (fun v l ↦ (M.blocks l).activated v) h₀ 0)) k := by
    have hterm := hhid_pos 0
    have hsingle := Finset.single_le_sum (f := fun k : Fin 128 ↦
      1 * NeuralNetwork.multidimAct NeuralNetwork.relu
        (M.projHidden.eval (Fin.foldl 4 (fun v l ↦ (M.blocks l).activated v) h₀ 0)) k)
      (fun k _ ↦ by simpa using zero_le_one.trans (hhid_pos k)) (Finset.mem_univ 0)
    linarith
  have hout_eq :
      M.projOut.eval (NeuralNetwork.multidimAct NeuralNetwork.relu
        (M.projHidden.eval (Fin.foldl 4 (fun v l ↦ (M.blocks l).activated v) h₀ 0))) 0 =
      ∑ k : Fin 128, 1 * NeuralNetwork.multidimAct NeuralNetwork.relu
        (M.projHidden.eval (Fin.foldl 4 (fun v l ↦ (M.blocks l).activated v) h₀ 0)) k := by
    simp [M, mkBenchmarkModel, NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
  change 0 < M.projOut.eval (NeuralNetwork.multidimAct NeuralNetwork.relu
    (M.projHidden.eval (Fin.foldl 4 (fun v l ↦ (M.blocks l).activated v) h₀ 0))) 0
  linarith

/-- Explicit nontrivial 4-layer `DiscreteFno1dModel` benchmark instances on a 256-point uniform
grid (`N_x = 256`) matching all eight Table 1 `(modes, width)` configurations
`{(4,16), (8,24), (8,48), (12,48), (16,64), (20,80), (24,96), (32,128)}` (`11,633`, `42,665`,
`163,409`, `237,137`, `549,569`, `1,060,657`, `1,819,553`, `4,277,377` parameters) and achieving
nonzero forward evaluation (`Section 6.1`, `main.tex:447-476`). -/
theorem exists_benchmark_discreteFno1dModels :
    ∃ (M₁ : DiscreteFno1dModel 256 4 4 16)
      (M₂ : DiscreteFno1dModel 256 4 8 24)
      (M₃ : DiscreteFno1dModel 256 4 8 48)
      (M₄ : DiscreteFno1dModel 256 4 12 48)
      (M₅ : DiscreteFno1dModel 256 4 16 64)
      (M₆ : DiscreteFno1dModel 256 4 20 80)
      (M₇ : DiscreteFno1dModel 256 4 24 96)
      (M₈ : DiscreteFno1dModel 256 4 32 128),
      (M₁.paramCount = 11633 ∧
        0 < M₁.eval (fun j ↦ (j.val : ℝ) / 256) (fun _ ↦ 1) 0) ∧
      (M₂.paramCount = 42665 ∧
        0 < M₂.eval (fun j ↦ (j.val : ℝ) / 256) (fun _ ↦ 1) 0) ∧
      (M₃.paramCount = 163409 ∧
        0 < M₃.eval (fun j ↦ (j.val : ℝ) / 256) (fun _ ↦ 1) 0) ∧
      (M₄.paramCount = 237137 ∧
        0 < M₄.eval (fun j ↦ (j.val : ℝ) / 256) (fun _ ↦ 1) 0) ∧
      (M₅.paramCount = 549569 ∧
        0 < M₅.eval (fun j ↦ (j.val : ℝ) / 256) (fun _ ↦ 1) 0) ∧
      (M₆.paramCount = 1060657 ∧
        0 < M₆.eval (fun j ↦ (j.val : ℝ) / 256) (fun _ ↦ 1) 0) ∧
      (M₇.paramCount = 1819553 ∧
        0 < M₇.eval (fun j ↦ (j.val : ℝ) / 256) (fun _ ↦ 1) 0) ∧
      (M₈.paramCount = 4277377 ∧
        0 < M₈.eval (fun j ↦ (j.val : ℝ) / 256) (fun _ ↦ 1) 0) := by
  have h1 := mkBenchmarkModel_spec (N := 256) (modes := 4) (width := 16)
    (by decide) (by decide) (by decide)
  have h2 := mkBenchmarkModel_spec (N := 256) (modes := 8) (width := 24)
    (by decide) (by decide) (by decide)
  have h3 := mkBenchmarkModel_spec (N := 256) (modes := 8) (width := 48)
    (by decide) (by decide) (by decide)
  have h4 := mkBenchmarkModel_spec (N := 256) (modes := 12) (width := 48)
    (by decide) (by decide) (by decide)
  have h5 := mkBenchmarkModel_spec (N := 256) (modes := 16) (width := 64)
    (by decide) (by decide) (by decide)
  have h6 := mkBenchmarkModel_spec (N := 256) (modes := 20) (width := 80)
    (by decide) (by decide) (by decide)
  have h7 := mkBenchmarkModel_spec (N := 256) (modes := 24) (width := 96)
    (by decide) (by decide) (by decide)
  have h8 := mkBenchmarkModel_spec (N := 256) (modes := 32) (width := 128)
    (by decide) (by decide) (by decide)
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8⟩ := fno1dModelParamCount_benchmarks
  refine ⟨mkBenchmarkModel 256 4 16 (by decide), mkBenchmarkModel 256 8 24 (by decide),
    mkBenchmarkModel 256 8 48 (by decide), mkBenchmarkModel 256 12 48 (by decide),
    mkBenchmarkModel 256 16 64 (by decide), mkBenchmarkModel 256 20 80 (by decide),
    mkBenchmarkModel 256 24 96 (by decide), mkBenchmarkModel 256 32 128 (by decide), ?_⟩
  rw [Nat.cast_ofNat] at h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨⟨h1.1.trans hb1, h1.2⟩, ⟨h2.1.trans hb2, h2.2⟩, ⟨h3.1.trans hb3, h3.2⟩,
    ⟨h4.1.trans hb4, h4.2⟩, ⟨h5.1.trans hb5, h5.2⟩, ⟨h6.1.trans hb6, h6.2⟩,
    ⟨h7.1.trans hb7, h7.2⟩, ⟨h8.1.trans hb8, h8.2⟩⟩

end DiscreteFNO

end Papers.arxiv_2605_08170
