module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaichen Shen, Peng Chen, "Sequential
   Bayesian Optimal Experimental Design in Infinite Dimensions via Policy Gradient
   Reinforcement Learning", arXiv:2601.05868 (v1), https://arxiv.org/abs/2601.05868.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.ActivationLipschitz
public import PaperLib.NumericalAnalysis.Transformer.Architecture
public import Papers.arxiv_2601_05868.DimensionReduction

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.OrderClosed

/-!
# Derivative-Informed Latent Attention Neural Operator Architecture and Training

This module formalizes Subsections 5.2 and 5.3 (`\label{subsection: LANO architecture}` and
`\label{subsection: Data generation and derivative-informed training}`, lines 492–555) of
Kaichen Shen and Peng Chen, *Sequential Bayesian Optimal Experimental Design in Infinite Dimensions
via Policy Gradient Reinforcement Learning* (`arXiv:2601.05868v1`), under standard Lean axioms,
building on `PaperLib.NumericalAnalysis.Transformer.Architecture`,
`PaperLib.Analysis.Approximation.ActivationLipschitz`, and
`Papers.arxiv_2601_05868.DimensionReduction`.

## Main declarations

- **LANO architecture & regularity**: `gt_neg_one_elu`, `strictMono_elu`, `hasDerivAt_elu`,
  `contDiff_one_elu`, `sinusoidalPosEmbed`, `lanoEncode`, `propagateLatent`,
  `propagateLatent_eq_add_sum`, `LanoNetwork`, `LanoNetwork.latentState_causal_congr`,
  `LanoNetwork.latentJacobianRep_causal_congr`, `LanoNetwork.contDiff_one_latentState_tanh_elu`,
  `LanoNetwork.contDiff_one_latentJacobianRep_tanh_elu`, `lanoDecodeState`, `lanoDecodeJacobian`,
  `jacobianMatrix_lanoDecodeState_comp_asProject`, `transpose_mul_lanoDecodeJacobian_mul`.
- **Derivative-informed training**: `projectedStateTarget`, `projectedJacobianTarget`,
  `projectedJacobianTarget_lanoDecodeJacobian`, `lanoTrainingLoss`, `lanoTrainingLoss_nonneg`,
  `lanoTrainingLoss_eq_zero_iff`, `LanoNetwork.trainingLoss`,
  `LanoNetwork.trainingLoss_eq_zero_iff`.

## Source correspondence

From `main-r1.tex`: Subsection 5.2 (lines 492–539,
`\eqref{eq: latent encoding}`–`\eqref{eq: decoding jacobian}`) and Subsection 5.3
(lines 540–555, `\eqref{eq: data projection}`–`\eqref{eq: training loss}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ContDiff InnerProductSpace Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2601_05868

/-! ### 2. LANO Architecture: ELU Regularity, Causal Attention, Residual Dynamics & Decoding -/

section LanoArchitecture
/-- Strict lower bound `-1 < Real.elu 1 x` for every `x : ℝ`. -/
theorem gt_neg_one_elu (x : ℝ) : -1 < Real.elu 1 x := by
  by_cases hx : 0 ≤ x
  · rw [Real.elu_of_nonneg hx]; linarith
  · rw [Real.elu_of_neg (not_le.mp hx), one_mul]; linarith [Real.exp_pos x]
/-- Strict monotonicity of `Real.elu 1` across `ℝ`. -/
theorem strictMono_elu : StrictMono (Real.elu 1) := by
  intro x y hxy; by_cases hx : 0 ≤ x
  · rw [Real.elu_of_nonneg hx, Real.elu_of_nonneg (hx.trans hxy.le)]; exact hxy
  · have hx_neg : x < 0 := not_le.mp hx; rw [Real.elu_of_neg hx_neg, one_mul]
    by_cases hy : 0 ≤ y
    · rw [Real.elu_of_nonneg hy]; linarith [Real.exp_lt_one_iff.mpr hx_neg]
    · rw [Real.elu_of_neg (not_le.mp hy), one_mul]; linarith [Real.exp_strictMono hxy]
/-- **Exact derivative of `Real.elu 1` everywhere on `ℝ`** (including smooth gluing at `x = 0`).
-/
theorem hasDerivAt_elu (x : ℝ) : HasDerivAt (Real.elu 1) (if 0 ≤ x then 1 else Real.exp x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hnhd : Real.elu 1 =ᶠ[𝓝 x] fun t ↦ Real.exp t - 1 :=
      eventuallyEq_of_mem (Iio_mem_nhds hx) fun t (ht : t < 0) ↦ by
        rw [Real.elu_of_neg ht, one_mul]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)]
    exact ((Real.hasDerivAt_exp x).sub_const 1).congr_of_eventuallyEq hnhd
  · simp only [le_refl, ↓reduceIte]
    have hR : HasDerivWithinAt (Real.elu 1) 1 (Set.Ici 0) 0 :=
      ((hasDerivAt_id (0 : ℝ)).hasDerivWithinAt).congr
        (fun t ht ↦ Real.elu_of_nonneg ht) (Real.elu_zero 1)
    have hL_eq : ∀ t ∈ Set.Iic (0 : ℝ), Real.elu 1 t = Real.exp t - 1 := fun t ht ↦ by
      rcases eq_or_lt_of_le ht with rfl | hlt
      · simp
      · rw [Real.elu_of_neg hlt, one_mul]
    have hL : HasDerivWithinAt (Real.elu 1) 1 (Set.Iic 0) 0 := by
      simpa only [Real.exp_zero] using
        (((Real.hasDerivAt_exp (0 : ℝ)).sub_const 1).hasDerivWithinAt).congr hL_eq
          (by simp)
    have hunion := hL.union hR; rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  · have hnhd : Real.elu 1 =ᶠ[𝓝 x] id :=
      eventuallyEq_of_mem (Ioi_mem_nhds hx) fun t (ht : 0 < t) ↦ Real.elu_of_nonneg ht.le
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hx.le h]
    exact (hasDerivAt_id x).congr_of_eventuallyEq hnhd
/-- Global differentiability of `Real.elu 1` on `ℝ`. -/
theorem differentiable_elu : Differentiable ℝ (Real.elu 1) :=
  fun x ↦ (hasDerivAt_elu x).differentiableAt
/-- **`C¹` regularity (`ContDiff ℝ 1`) of `Real.elu 1`** on `ℝ`. -/
theorem contDiff_one_elu : ContDiff ℝ 1 (Real.elu 1) := by
  rw [contDiff_one_iff_deriv]; refine ⟨differentiable_elu, ?_⟩
  have hderiv : deriv (Real.elu 1) = fun x : ℝ ↦ if 0 ≤ x then (1 : ℝ) else Real.exp x :=
    funext fun x ↦ (hasDerivAt_elu x).deriv
  rw [hderiv]; exact continuous_if_le continuous_const continuous_id
    continuousOn_const Real.continuous_exp.continuousOn fun x hx ↦ by rw [← hx]; simp
/-- Fixed sinusoidal positional embedding on `Fin K → Fin d_z → ℝ`. -/
def sinusoidalPosEmbed {K d_z : ℕ} (k : Fin K) (j : Fin d_z) : ℝ :=
  let freq := ((10000 : ℝ) ^ ((2 * (j.val / 2) : ℝ) / (max d_z 1 : ℝ)))⁻¹
  if j.val % 2 = 0 then Real.sin ((k.val : ℝ) * freq) else Real.cos ((k.val : ℝ) * freq)
/-- Definitional unfolding of `sinusoidalPosEmbed`. -/
theorem sinusoidalPosEmbed_def {K d_z : ℕ} (k : Fin K) (j : Fin d_z) :
    sinusoidalPosEmbed k j =
      (let freq := ((10000 : ℝ) ^ ((2 * (j.val / 2) : ℝ) / (max d_z 1 : ℝ)))⁻¹
       if j.val % 2 = 0 then Real.sin ((k.val : ℝ) * freq)
       else Real.cos ((k.val : ℝ) * freq)) := by rfl
/-- Step-`k` latent encoding of `(β_m, β_u0)` into `Fin d_z → ℝ`. -/
def lanoEncode {r_m r_u d_enc_m d_enc_u d_z : ℕ} (paramProj : NeuralNetwork.AffineLayer r_m d_enc_m)
    (initProj : NeuralNetwork.AffineLayer r_u d_enc_u)
    (latentProj : NeuralNetwork.AffineLayer (d_enc_m + d_enc_u) d_z)
    (σ_z : ℝ → ℝ) (β_m : Fin r_m → ℝ) (β_u0 : Fin r_u → ℝ) : Fin d_z → ℝ :=
  NeuralNetwork.multidimAct σ_z
    (latentProj.eval (Fin.append (paramProj.eval β_m) (initProj.eval β_u0)))
/-- Definitional unfolding of `lanoEncode`. -/
theorem lanoEncode_def {r_m r_u d_enc_m d_enc_u d_z : ℕ}
    (paramProj : NeuralNetwork.AffineLayer r_m d_enc_m)
    (initProj : NeuralNetwork.AffineLayer r_u d_enc_u)
    (latentProj : NeuralNetwork.AffineLayer (d_enc_m + d_enc_u) d_z) (σ_z : ℝ → ℝ)
    (β_m : Fin r_m → ℝ) (β_u0 : Fin r_u → ℝ) :
    lanoEncode paramProj initProj latentProj σ_z β_m β_u0 =
      NeuralNetwork.multidimAct σ_z
        (latentProj.eval (Fin.append (paramProj.eval β_m) (initProj.eval β_u0))) := by rfl
/-- Bounded-step recursion helper for `propagateLatent`. -/
def propagateLatentAux {K d_z r_u : ℕ} (mlp : Fin K → NeuralNetwork.ANNChain d_z r_u)
    (σ_L : ℝ → ℝ) (β_u0 : Fin r_u → ℝ) (L : Fin K → Fin d_z → ℝ) : (s : ℕ) → s ≤ K → Fin r_u → ℝ
  | 0, _ => β_u0
  | s + 1, hs => propagateLatentAux mlp σ_L β_u0 L s (Nat.le_of_succ_le hs) +
      (mlp ⟨s, hs⟩).realize σ_L (L ⟨s, hs⟩)
/-- Autoregressive residual latent trajectory starting from `β_u0`. -/
def propagateLatent {K d_z r_u : ℕ} (mlp : Fin K → NeuralNetwork.ANNChain d_z r_u) (σ_L : ℝ → ℝ)
    (β_u0 : Fin r_u → ℝ) (L : Fin K → Fin d_z → ℝ) (s : Fin (K + 1)) : Fin r_u → ℝ :=
  propagateLatentAux mlp σ_L β_u0 L s.val (Nat.le_of_lt_succ s.isLt)
/-- Definitional unfolding of `propagateLatent`. -/
theorem propagateLatent_def {K d_z r_u : ℕ} (mlp : Fin K → NeuralNetwork.ANNChain d_z r_u)
    (σ_L : ℝ → ℝ) (β_u0 : Fin r_u → ℝ) (L : Fin K → Fin d_z → ℝ) (s : Fin (K + 1)) :
    propagateLatent mlp σ_L β_u0 L s =
      propagateLatentAux mlp σ_L β_u0 L s.val (Nat.le_of_lt_succ s.isLt) := by rfl
@[simp, grind =] theorem propagateLatent_zero {K d_z r_u : ℕ}
    (mlp : Fin K → NeuralNetwork.ANNChain d_z r_u) (σ_L : ℝ → ℝ) (β_u0 : Fin r_u → ℝ)
    (L : Fin K → Fin d_z → ℝ) : propagateLatent mlp σ_L β_u0 L 0 = β_u0 := by rfl
@[simp, grind =] theorem propagateLatent_succ {K d_z r_u : ℕ}
    (mlp : Fin K → NeuralNetwork.ANNChain d_z r_u) (σ_L : ℝ → ℝ) (β_u0 : Fin r_u → ℝ)
    (L : Fin K → Fin d_z → ℝ) (k : Fin K) : propagateLatent mlp σ_L β_u0 L k.succ =
      propagateLatent mlp σ_L β_u0 L k.castSucc + (mlp k).realize σ_L (L k) := by rfl
/-- **Closed-form cumulative residual expansion** of `propagateLatent` at step `s : Fin (K + 1)`. -/
theorem propagateLatent_eq_add_sum {K d_z r_u : ℕ} (mlp : Fin K → NeuralNetwork.ANNChain d_z r_u)
    (σ_L : ℝ → ℝ) (β_u0 : Fin r_u → ℝ) (L : Fin K → Fin d_z → ℝ) (s : Fin (K + 1)) :
    propagateLatent mlp σ_L β_u0 L s =
      β_u0 + ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ k.val < s.val),
        (mlp k).realize σ_L (L k) := by
  have haux : ∀ (n : ℕ) (hn : n ≤ K), propagateLatentAux mlp σ_L β_u0 L n hn =
      β_u0 + ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ k.val < n), (mlp k).realize σ_L (L k) := by
    intro n; induction n with
    | zero => intro hn; simp [propagateLatentAux]
    | succ n ih =>
      intro hn
      have hset : Finset.univ.filter (fun k : Fin K ↦ k.val < n + 1) =
          insert (⟨n, hn⟩ : Fin K) (Finset.univ.filter (fun k : Fin K ↦ k.val < n)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnotmem : (⟨n, hn⟩ : Fin K) ∉ Finset.univ.filter (fun k : Fin K ↦ k.val < n) := by simp
      rw [propagateLatentAux, ih (Nat.le_of_succ_le hn), hset, Finset.sum_insert hnotmem]; abel
  exact haux s.val (Nat.le_of_lt_succ s.isLt)
/-- Terminal latent state at `Fin.last K` sums all `K` step-specific MLP increments. -/
theorem propagateLatent_last {K d_z r_u : ℕ} (mlp : Fin K → NeuralNetwork.ANNChain d_z r_u)
    (σ_L : ℝ → ℝ) (β_u0 : Fin r_u → ℝ) (L : Fin K → Fin d_z → ℝ) :
    propagateLatent mlp σ_L β_u0 L (Fin.last K) =
      β_u0 + ∑ k : Fin K, (mlp k).realize σ_L (L k) := by
  rw [propagateLatent_eq_add_sum]
  have hfilt : Finset.univ.filter (fun k : Fin K ↦ k.val < (Fin.last K).val) = Finset.univ := by
    ext k; simp
  rw [hfilt]
/-- Derivative-informed **Latent Attention Neural Operator (`LanoNetwork`)** architecture. -/
structure LanoNetwork (r_m r_u d_enc_m d_enc_u d_z d_a d_ff K : ℕ) where
  /-- Shared reduced-parameter affine projection. -/
  paramProj : NeuralNetwork.AffineLayer r_m d_enc_m
  /-- Step-indexed initial-state projections. -/
  initProj : Fin K → NeuralNetwork.AffineLayer r_u d_enc_u
  /-- Step-indexed joint latent projections. -/
  latentProj : Fin K → NeuralNetwork.AffineLayer (d_enc_m + d_enc_u) d_z
  /-- Positional embeddings added to $\mathbf{Z}^\top \in \mathbb{R}^{K \times d_z}$. -/
  posEmbed : Fin K → Fin d_z → ℝ
  /-- Causal self-attention head producing $\mathcal{A} \in \mathbb{R}^{K \times d_a}$. -/
  attnHead : NeuralNetwork.AttentionHead d_z d_a d_a
  /-- Output projection matrix $\mathbf{W}^{\mathrm{proj}} \in \mathbb{R}^{d_a \times d_z}$. -/
  attnProj : Matrix (Fin d_a) (Fin d_z) ℝ
  /-- First Post-LN normalization on $\mathbf{Z}^\top + \mathcal{A}\mathbf{W}^{\mathrm{proj}}$. -/
  norm1 : NeuralNetwork.LayerNormAffine d_z
  /-- Positionwise feed-forward sublayer $\mathrm{FFN} : \mathbb{R}^{d_z} \to \mathbb{R}^{d_z}$. -/
  ffn : NeuralNetwork.FeedForwardSublayer d_z d_ff
  /-- Second Post-LN normalization producing $\mathbf{L} \in \mathbb{R}^{K \times d_z}$. -/
  norm2 : NeuralNetwork.LayerNormAffine d_z
  /-- Step-specific state residual MLPs $\mathrm{MLP}^{\mathbf{u}}_k$. -/
  mlpState : Fin K → NeuralNetwork.ANNChain d_z r_u
  /-- Step-specific Jacobian residual MLPs $\mathrm{MLP}^{\mathbf{J}}_k$. -/
  mlpJacobian : Fin K → NeuralNetwork.ANNChain d_z r_u

namespace LanoNetwork
variable {r_m r_u d_enc_m d_enc_u d_z d_a d_ff K : ℕ}
  (net : LanoNetwork r_m r_u d_enc_m d_enc_u d_z d_a d_ff K)
/-- Transposed latent encoding sequence $\mathbf{Z}^\top \in \mathbb{R}^{K \times d_z}$. -/
def latentSeq (σ_z : ℝ → ℝ) (β_m : Fin r_m → ℝ) (β_u0 : Fin r_u → ℝ) (k : Fin K) : Fin d_z → ℝ :=
  lanoEncode net.paramProj (net.initProj k) (net.latentProj k) σ_z β_m β_u0
/-- Definitional unfolding of `LanoNetwork.latentSeq`. -/
theorem latentSeq_def (σ_z : ℝ → ℝ) (β_m : Fin r_m → ℝ) (β_u0 : Fin r_u → ℝ) :
    net.latentSeq σ_z β_m β_u0 = fun k ↦
      lanoEncode net.paramProj (net.initProj k) (net.latentProj k) σ_z β_m β_u0 := by rfl
/-- Causal attention output $\mathcal{A}(Z^\top)$ evaluated on a latent sequence `Z`. -/
def attnOutFromSeq (Z : Fin K → Fin d_z → ℝ) : Fin K → Fin d_a → ℝ :=
  let Z_pos : Fin K → Fin d_z → ℝ := fun k ↦ Z k + net.posEmbed k
  net.attnHead.eval (NeuralNetwork.causalMask K) Z_pos Z_pos
/-- Causal attention output $\mathcal{A}$ from inputs `(β_m, β_u0)`. -/
def attnOut (σ_z : ℝ → ℝ) (β_m : Fin r_m → ℝ) (β_u0 : Fin r_u → ℝ) : Fin K → Fin d_a → ℝ :=
  net.attnOutFromSeq (net.latentSeq σ_z β_m β_u0)
/-- Definitional unfolding of `LanoNetwork.attnOut`. -/
theorem attnOut_def (σ_z : ℝ → ℝ) (β_m : Fin r_m → ℝ) (β_u0 : Fin r_u → ℝ) :
    net.attnOut σ_z β_m β_u0 = net.attnOutFromSeq (net.latentSeq σ_z β_m β_u0) := by rfl
/-- Post-LN transformed attention feature matrix $\mathbf{L}$ from a latent sequence `Z`. -/
def featureMatrixFromSeq (σ_L : ℝ → ℝ) (eps : ℝ) (Z : Fin K → Fin d_z → ℝ) : Fin K → Fin d_z → ℝ :=
  let A := net.attnOutFromSeq Z
  let H1 := NeuralNetwork.residualSublayerSeq net.norm1 eps Z (fun k ↦ (A k) ᵥ* net.attnProj)
  NeuralNetwork.residualSublayerSeq net.norm2 eps H1 (net.ffn.evalSeq σ_L H1)
/-- Feature matrix $\mathbf{L} \in \mathbb{R}^{K \times d_z}$ evaluated at `(β_m, β_u0)`. -/
def featureMatrix (σ_z σ_L : ℝ → ℝ) (eps : ℝ) (β_m : Fin r_m → ℝ) (β_u0 : Fin r_u → ℝ) :
    Fin K → Fin d_z → ℝ := net.featureMatrixFromSeq σ_L eps (net.latentSeq σ_z β_m β_u0)
/-- Definitional unfolding of `LanoNetwork.featureMatrix`. -/
theorem featureMatrix_def (σ_z σ_L : ℝ → ℝ) (eps : ℝ) (β_m : Fin r_m → ℝ) (β_u0 : Fin r_u → ℝ) :
    net.featureMatrix σ_z σ_L eps β_m β_u0 =
      net.featureMatrixFromSeq σ_L eps (net.latentSeq σ_z β_m β_u0) := by rfl
/-- Autoregressive reduced state trajectory $\boldsymbol{\beta}^{\mathbf{u}}_s$ ($0 \le s \le K$).
-/
def latentState (σ_z σ_L : ℝ → ℝ) (eps : ℝ) (β_m : Fin r_m → ℝ) (β_u0 : Fin r_u → ℝ) :
    Fin (K + 1) → Fin r_u → ℝ :=
  propagateLatent net.mlpState σ_L β_u0 (net.featureMatrix σ_z σ_L eps β_m β_u0)
/-- Definitional unfolding of `LanoNetwork.latentState`. -/
theorem latentState_def (σ_z σ_L : ℝ → ℝ) (eps : ℝ) (β_m : Fin r_m → ℝ) (β_u0 : Fin r_u → ℝ) :
    net.latentState σ_z σ_L eps β_m β_u0 =
      propagateLatent net.mlpState σ_L β_u0 (net.featureMatrix σ_z σ_L eps β_m β_u0) := by rfl
/-- Autoregressive reduced Jacobian-branch trajectory $\boldsymbol{\beta}^{\mathbf{J}}_s$. -/
def latentJacobianRep (σ_z σ_L : ℝ → ℝ) (eps : ℝ) (β_m : Fin r_m → ℝ) (β_u0 : Fin r_u → ℝ) :
    Fin (K + 1) → Fin r_u → ℝ :=
  propagateLatent net.mlpJacobian σ_L β_u0 (net.featureMatrix σ_z σ_L eps β_m β_u0)
/-- Definitional unfolding of `LanoNetwork.latentJacobianRep`. -/
theorem latentJacobianRep_def (σ_z σ_L : ℝ → ℝ) (eps : ℝ) (β_m : Fin r_m → ℝ) (β_u0 : Fin r_u → ℝ) :
    net.latentJacobianRep σ_z σ_L eps β_m β_u0 =
      propagateLatent net.mlpJacobian σ_L β_u0 (net.featureMatrix σ_z σ_L eps β_m β_u0) := by rfl
/-- Predicted reduced state $\hat{\boldsymbol{\beta}}^{\mathbf{u}}_{k+1}$ at step `k : Fin K`. -/
def predictReducedState (σ_z σ_L : ℝ → ℝ) (eps : ℝ) (β_m : Fin r_m → ℝ) (β_u0 : Fin r_u → ℝ)
    (k : Fin K) : Fin r_u → ℝ := net.latentState σ_z σ_L eps β_m β_u0 k.succ
/-- Predicted reduced Jacobian-branch vector $\hat{\boldsymbol{\beta}}^{\mathbf{J}}_{k+1}$ at step
`k : Fin K`. -/
def predictReducedJacobianRep (σ_z σ_L : ℝ → ℝ) (eps : ℝ) (β_m : Fin r_m → ℝ) (β_u0 : Fin r_u → ℝ)
    (k : Fin K) : Fin r_u → ℝ := net.latentJacobianRep σ_z σ_L eps β_m β_u0 k.succ
/-- Predicted reduced Fréchet Jacobian $\nabla_{\boldsymbol{\beta}_m}
\hat{\boldsymbol{\beta}}^{\mathbf{J}}_{k+1}(\boldsymbol{\beta}_m) \in \mathbb{R}^{r_u \times r_m}$.
-/
def predictReducedJacobian (σ_z σ_L : ℝ → ℝ) (eps : ℝ) (β_m : Fin r_m → ℝ) (β_u0 : Fin r_u → ℝ)
    (k : Fin K) : Matrix (Fin r_u) (Fin r_m) ℝ :=
  jacobianMatrix (fun β ↦ net.predictReducedJacobianRep σ_z σ_L eps β β_u0 k) β_m
/-- Definitional unfolding of `LanoNetwork.predictReducedJacobian`. -/
theorem predictReducedJacobian_def (σ_z σ_L : ℝ → ℝ) (eps : ℝ) (β_m : Fin r_m → ℝ)
    (β_u0 : Fin r_u → ℝ) (k : Fin K) :
    net.predictReducedJacobian σ_z σ_L eps β_m β_u0 k =
      jacobianMatrix (fun β ↦ net.predictReducedJacobianRep σ_z σ_L eps β β_u0 k) β_m := by rfl
/-- **Causal temporal invariance of the feature matrix** on indices `≤ k.val`. -/
theorem featureMatrixFromSeq_causal_congr (σ_L : ℝ → ℝ) (eps : ℝ) {Z₁ Z₂ : Fin K → Fin d_z → ℝ}
    {k : Fin K} (hZ : ∀ j : Fin K, j.val ≤ k.val → Z₁ j = Z₂ j) {j : Fin K} (hj : j.val ≤ k.val) :
    net.featureMatrixFromSeq σ_L eps Z₁ j = net.featureMatrixFromSeq σ_L eps Z₂ j := by
  have hA : net.attnOutFromSeq Z₁ j = net.attnOutFromSeq Z₂ j :=
    net.attnHead.causalMask_congr_self fun r hr ↦ by rw [hZ r (hr.trans hj)]
  have hH1 : NeuralNetwork.residualSublayerSeq net.norm1 eps Z₁
        (fun r ↦ (net.attnOutFromSeq Z₁ r) ᵥ* net.attnProj) j =
      NeuralNetwork.residualSublayerSeq net.norm1 eps Z₂
        (fun r ↦ (net.attnOutFromSeq Z₂ r) ᵥ* net.attnProj) j := by
    simp only [NeuralNetwork.residualSublayerSeq_apply, hZ j hj, hA]
  simp only [featureMatrixFromSeq, NeuralNetwork.residualSublayerSeq_apply,
    NeuralNetwork.FeedForwardSublayer.evalSeq_apply]
  change NeuralNetwork.residualSublayer net.norm2 eps
      (NeuralNetwork.residualSublayerSeq net.norm1 eps Z₁
        (fun r ↦ (net.attnOutFromSeq Z₁ r) ᵥ* net.attnProj) j)
      (net.ffn.eval σ_L (NeuralNetwork.residualSublayerSeq net.norm1 eps Z₁
        (fun r ↦ (net.attnOutFromSeq Z₁ r) ᵥ* net.attnProj) j)) =
    NeuralNetwork.residualSublayer net.norm2 eps
      (NeuralNetwork.residualSublayerSeq net.norm1 eps Z₂
        (fun r ↦ (net.attnOutFromSeq Z₂ r) ᵥ* net.attnProj) j)
      (net.ffn.eval σ_L (NeuralNetwork.residualSublayerSeq net.norm1 eps Z₂
        (fun r ↦ (net.attnOutFromSeq Z₂ r) ᵥ* net.attnProj) j))
  rw [hH1]
/-- **Causal temporal invariance of autoregressive state propagation** up to `s.val ≤ k.val + 1`. -/
theorem propagateLatent_featureMatrixFromSeq_causal_congr
    (mlp : Fin K → NeuralNetwork.ANNChain d_z r_u) (σ_L : ℝ → ℝ) (eps : ℝ) (β_u0 : Fin r_u → ℝ)
    {Z₁ Z₂ : Fin K → Fin d_z → ℝ} {k : Fin K} (hZ : ∀ j : Fin K, j.val ≤ k.val → Z₁ j = Z₂ j)
    {s : Fin (K + 1)} (hs : s.val ≤ k.val + 1) :
    propagateLatent mlp σ_L β_u0 (net.featureMatrixFromSeq σ_L eps Z₁) s =
      propagateLatent mlp σ_L β_u0 (net.featureMatrixFromSeq σ_L eps Z₂) s := by
  rw [propagateLatent_eq_add_sum, propagateLatent_eq_add_sum]; congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j.val ≤ k.val := by have := (Finset.mem_filter.mp hj).2; omega
  rw [net.featureMatrixFromSeq_causal_congr σ_L eps hZ hj_le]
/-- **Causal temporal invariance of `latentState`** when latent encodings agree on `j.val ≤ k.val`.
-/
theorem latentState_causal_congr (σ_z σ_L : ℝ → ℝ) (eps : ℝ) {β_m₁ β_m₂ : Fin r_m → ℝ}
    (β_u0 : Fin r_u → ℝ) {k : Fin K} (hZ : ∀ j : Fin K, j.val ≤ k.val →
      net.latentSeq σ_z β_m₁ β_u0 j = net.latentSeq σ_z β_m₂ β_u0 j)
    {s : Fin (K + 1)} (hs : s.val ≤ k.val + 1) :
    net.latentState σ_z σ_L eps β_m₁ β_u0 s = net.latentState σ_z σ_L eps β_m₂ β_u0 s :=
  net.propagateLatent_featureMatrixFromSeq_causal_congr net.mlpState σ_L eps β_u0 hZ hs
/-- **Causal temporal invariance of `latentJacobianRep`** when latent encodings agree on `≤ k.val`.
-/
theorem latentJacobianRep_causal_congr (σ_z σ_L : ℝ → ℝ) (eps : ℝ) {β_m₁ β_m₂ : Fin r_m → ℝ}
    (β_u0 : Fin r_u → ℝ) {k : Fin K} (hZ : ∀ j : Fin K, j.val ≤ k.val →
      net.latentSeq σ_z β_m₁ β_u0 j = net.latentSeq σ_z β_m₂ β_u0 j)
    {s : Fin (K + 1)} (hs : s.val ≤ k.val + 1) :
    net.latentJacobianRep σ_z σ_L eps β_m₁ β_u0 s = net.latentJacobianRep σ_z σ_L eps β_m₂ β_u0 s :=
  net.propagateLatent_featureMatrixFromSeq_causal_congr net.mlpJacobian σ_L eps β_u0 hZ hs
private lemma contDiff_fin_append {r : WithTop ℕ∞} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m n : ℕ} {f : E → Fin m → ℝ} {g : E → Fin n → ℝ}
    (hf : ContDiff ℝ r f) (hg : ContDiff ℝ r g) : ContDiff ℝ r (fun x ↦ Fin.append (f x) (g x)) :=
  contDiff_pi.mpr fun i ↦ Fin.addCases (m := m) (n := n)
    (motive := fun i ↦ ContDiff ℝ r (fun x ↦ Fin.append (f x) (g x) i))
    (fun i₀ ↦ by simpa only [Fin.append_left] using (contDiff_pi.mp hf) i₀)
    (fun j₀ ↦ by simpa only [Fin.append_right] using (contDiff_pi.mp hg) j₀) i
private lemma contDiff_featureMatrix {r : WithTop ℕ∞} {σ_z σ_L : ℝ → ℝ}
    (hσ_z : ContDiff ℝ r σ_z) (hσ_L : ContDiff ℝ r σ_L) {eps : ℝ} (heps : 0 < eps) :
    ContDiff ℝ r (fun p : (Fin r_m → ℝ) × (Fin r_u → ℝ) ↦
      net.featureMatrix σ_z σ_L eps p.1 p.2) := by
  have hZ : ContDiff ℝ r (fun p : (Fin r_m → ℝ) × (Fin r_u → ℝ) ↦ net.latentSeq σ_z p.1 p.2) := by
    refine contDiff_pi.mpr fun k ↦ ?_
    have happ : ContDiff ℝ r (fun p : (Fin r_m → ℝ) × (Fin r_u → ℝ) ↦
        Fin.append (net.paramProj.eval p.1) ((net.initProj k).eval p.2)) :=
      contDiff_fin_append (net.paramProj.contDiff_eval.comp contDiff_fst)
        ((net.initProj k).contDiff_eval.comp contDiff_snd)
    exact (NeuralNetwork.contDiff_multidimAct hσ_z).comp
      ((net.latentProj k).contDiff_eval.comp happ)
  have hZ_pos : ContDiff ℝ r (fun p : (Fin r_m → ℝ) × (Fin r_u → ℝ) ↦
      fun k : Fin K ↦ net.latentSeq σ_z p.1 p.2 k + net.posEmbed k) :=
    contDiff_pi.mpr fun k ↦ (contDiff_pi.mp hZ k).add contDiff_const
  have hA : ContDiff ℝ r (fun p : (Fin r_m → ℝ) × (Fin r_u → ℝ) ↦ net.attnOut σ_z p.1 p.2) :=
    (net.attnHead.contDiff_eval_self (fun i ↦ NeuralNetwork.causalMask_nonempty i)).comp hZ_pos
  have hA_proj : ContDiff ℝ r (fun p : (Fin r_m → ℝ) × (Fin r_u → ℝ) ↦
      fun k : Fin K ↦ (net.attnOut σ_z p.1 p.2 k) ᵥ* net.attnProj) :=
    contDiff_pi.mpr fun k ↦ contDiff_pi.mpr fun j ↦ by
      change ContDiff ℝ r fun p : (Fin r_m → ℝ) × (Fin r_u → ℝ) ↦
        ∑ a : Fin d_a, net.attnOut σ_z p.1 p.2 k a * net.attnProj a j
      exact ContDiff.sum fun a _ ↦ (contDiff_pi.mp (contDiff_pi.mp hA k) a).mul contDiff_const
  have hH1 : ContDiff ℝ r (fun p : (Fin r_m → ℝ) × (Fin r_u → ℝ) ↦
      NeuralNetwork.residualSublayerSeq net.norm1 eps (net.latentSeq σ_z p.1 p.2)
        (fun k ↦ (net.attnOut σ_z p.1 p.2 k) ᵥ* net.attnProj)) :=
    contDiff_pi.mpr fun k ↦
      (net.norm1.contDiff_eval heps).comp ((contDiff_pi.mp hZ k).add (contDiff_pi.mp hA_proj k))
  have hFFN := (net.ffn.contDiff_evalSeq hσ_L).comp hH1
  exact contDiff_pi.mpr fun k ↦
    (net.norm2.contDiff_eval heps).comp ((contDiff_pi.mp hH1 k).add (contDiff_pi.mp hFFN k))
/-- **Joint `ContDiff ℝ r` smoothness of `latentState`** in `(β_m, β_u0)` for `0 < eps`. -/
theorem contDiff_latentState {r : WithTop ℕ∞} {σ_z σ_L : ℝ → ℝ} (hσ_z : ContDiff ℝ r σ_z)
    (hσ_L : ContDiff ℝ r σ_L) {eps : ℝ} (heps : 0 < eps) (s : Fin (K + 1)) :
    ContDiff ℝ r (fun p : (Fin r_m → ℝ) × (Fin r_u → ℝ) ↦
      net.latentState σ_z σ_L eps p.1 p.2 s) := by
  have hL := net.contDiff_featureMatrix hσ_z hσ_L heps
  have heq : (fun p : (Fin r_m → ℝ) × (Fin r_u → ℝ) ↦ net.latentState σ_z σ_L eps p.1 p.2 s) =
      fun p ↦ p.2 + ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ k.val < s.val),
        (net.mlpState k).realize σ_L (net.featureMatrix σ_z σ_L eps p.1 p.2 k) :=
    funext fun p ↦ propagateLatent_eq_add_sum _ _ _ _ s
  rw [heq]; exact contDiff_snd.add (ContDiff.sum fun k _ ↦
    ((net.mlpState k).contDiff_realize hσ_L).comp (contDiff_pi.mp hL k))
/-- **Joint `ContDiff ℝ r` smoothness of `latentJacobianRep`** in `(β_m, β_u0)` for `0 < eps`. -/
theorem contDiff_latentJacobianRep {r : WithTop ℕ∞} {σ_z σ_L : ℝ → ℝ} (hσ_z : ContDiff ℝ r σ_z)
    (hσ_L : ContDiff ℝ r σ_L) {eps : ℝ} (heps : 0 < eps) (s : Fin (K + 1)) :
    ContDiff ℝ r (fun p : (Fin r_m → ℝ) × (Fin r_u → ℝ) ↦
      net.latentJacobianRep σ_z σ_L eps p.1 p.2 s) := by
  have hL := net.contDiff_featureMatrix hσ_z hσ_L heps
  have heq : (fun p : (Fin r_m → ℝ) × (Fin r_u → ℝ) ↦
        net.latentJacobianRep σ_z σ_L eps p.1 p.2 s) =
      fun p ↦ p.2 + ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ k.val < s.val),
        (net.mlpJacobian k).realize σ_L (net.featureMatrix σ_z σ_L eps p.1 p.2 k) :=
    funext fun p ↦ propagateLatent_eq_add_sum _ _ _ _ s
  rw [heq]; exact contDiff_snd.add (ContDiff.sum fun k _ ↦
    ((net.mlpJacobian k).contDiff_realize hσ_L).comp (contDiff_pi.mp hL k))
/-- **`C¹` smoothness of concrete LANO state realization** with `(Real.tanh, Real.elu 1)`. -/
theorem contDiff_one_latentState_tanh_elu {eps : ℝ} (heps : 0 < eps) (s : Fin (K + 1)) :
    ContDiff ℝ 1 (fun p : (Fin r_m → ℝ) × (Fin r_u → ℝ) ↦
      net.latentState Real.tanh (Real.elu 1) eps p.1 p.2 s) :=
  net.contDiff_latentState NeuralNetwork.contDiff_tanh contDiff_one_elu heps s
/-- **`C¹` smoothness of concrete LANO Jacobian-branch realization** with
`(Real.tanh, Real.elu 1)`. -/
theorem contDiff_one_latentJacobianRep_tanh_elu {eps : ℝ} (heps : 0 < eps) (s : Fin (K + 1)) :
    ContDiff ℝ 1 (fun p : (Fin r_m → ℝ) × (Fin r_u → ℝ) ↦
      net.latentJacobianRep Real.tanh (Real.elu 1) eps p.1 p.2 s) :=
  net.contDiff_latentJacobianRep NeuralNetwork.contDiff_tanh contDiff_one_elu heps s
end LanoNetwork

/-- Full-space state decoding $\bar{\mathbf{u}} + \boldsymbol{\Psi}_u
\boldsymbol{\beta}^{\mathbf{u}}_k$. -/
def lanoDecodeState {d_u r_u : ℕ} (u_bar : Fin d_u → ℝ) (Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ)
    (β_u : Fin r_u → ℝ) : Fin d_u → ℝ := pcaReconstruct u_bar Ψ_u β_u
/-- Definitional unfolding of `lanoDecodeState`. -/
theorem lanoDecodeState_def {d_u r_u : ℕ} (u_bar : Fin d_u → ℝ) (Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ)
    (β_u : Fin r_u → ℝ) : lanoDecodeState u_bar Ψ_u β_u = u_bar + Ψ_u *ᵥ β_u :=
  pcaReconstruct_def u_bar Ψ_u β_u
/-- Full-space Jacobian decoding $\boldsymbol{\Psi}_u \mathbf{J}_{\mathrm{red}}
\boldsymbol{\Psi}_m^\top \mathbf{C}_{\mathrm{prior}}^{-1}$. -/
def lanoDecodeJacobian {d_u d_m r_u r_m : ℕ} (C_prior : Matrix (Fin d_m) (Fin d_m) ℝ)
    (Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ) (Ψ_m : Matrix (Fin d_m) (Fin r_m) ℝ)
    (J_red : Matrix (Fin r_u) (Fin r_m) ℝ) : Matrix (Fin d_u) (Fin d_m) ℝ :=
  Ψ_u * J_red * Ψ_mᵀ * C_prior⁻¹
/-- Definitional unfolding of `lanoDecodeJacobian`. -/
theorem lanoDecodeJacobian_def {d_u d_m r_u r_m : ℕ} (C_prior : Matrix (Fin d_m) (Fin d_m) ℝ)
    (Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ) (Ψ_m : Matrix (Fin d_m) (Fin r_m) ℝ)
    (J_red : Matrix (Fin r_u) (Fin r_m) ℝ) :
    lanoDecodeJacobian C_prior Ψ_u Ψ_m J_red = Ψ_u * J_red * Ψ_mᵀ * C_prior⁻¹ := by rfl
/-- Full-space decoded state prediction of a `LanoNetwork` at step `k : Fin K`. -/
def LanoNetwork.predictState {r_m r_u d_enc_m d_enc_u d_z d_a d_ff K d_u : ℕ}
    (net : LanoNetwork r_m r_u d_enc_m d_enc_u d_z d_a d_ff K) (u_bar : Fin d_u → ℝ)
    (Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ) (σ_z σ_L : ℝ → ℝ) (eps : ℝ) (β_m : Fin r_m → ℝ)
    (β_u0 : Fin r_u → ℝ) (k : Fin K) : Fin d_u → ℝ :=
  lanoDecodeState u_bar Ψ_u (net.predictReducedState σ_z σ_L eps β_m β_u0 k)
/-- Full-space decoded Jacobian prediction of a `LanoNetwork` at step `k : Fin K`. -/
def LanoNetwork.predictJacobian {r_m r_u d_enc_m d_enc_u d_z d_a d_ff K d_u d_m : ℕ}
    (net : LanoNetwork r_m r_u d_enc_m d_enc_u d_z d_a d_ff K)
    (C_prior : Matrix (Fin d_m) (Fin d_m) ℝ) (Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ)
    (Ψ_m : Matrix (Fin d_m) (Fin r_m) ℝ) (σ_z σ_L : ℝ → ℝ) (eps : ℝ) (β_m : Fin r_m → ℝ)
    (β_u0 : Fin r_u → ℝ) (k : Fin K) : Matrix (Fin d_u) (Fin d_m) ℝ :=
  lanoDecodeJacobian C_prior Ψ_u Ψ_m (net.predictReducedJacobian σ_z σ_L eps β_m β_u0 k)
/-- **Exact chain-rule consistency of LANO Jacobian decoding** for differentiable reduced maps. -/
theorem jacobianMatrix_lanoDecodeState_comp_asProject {d_m d_u r_m r_u : ℕ}
    (C_prior : Matrix (Fin d_m) (Fin d_m) ℝ) (m_prior : Fin d_m → ℝ) (u_bar : Fin d_u → ℝ)
    (Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ) (Ψ_m : Matrix (Fin d_m) (Fin r_m) ℝ)
    {g : (Fin r_m → ℝ) → (Fin r_u → ℝ)} {m : Fin d_m → ℝ}
    (hg : DifferentiableAt ℝ g (asProject C_prior m_prior Ψ_m m)) :
    jacobianMatrix (fun m' ↦ lanoDecodeState u_bar Ψ_u (g (asProject C_prior m_prior Ψ_m m'))) m =
      lanoDecodeJacobian C_prior Ψ_u Ψ_m (jacobianMatrix g (asProject C_prior m_prior Ψ_m m)) := by
  let A : Matrix (Fin r_m) (Fin d_m) ℝ := Ψ_mᵀ * C_prior⁻¹
  let LA : (Fin d_m → ℝ) →L[ℝ] (Fin r_m → ℝ) := (Matrix.mulVecLin A).toContinuousLinearMap
  let LΨ : (Fin r_u → ℝ) →L[ℝ] (Fin d_u → ℝ) := (Matrix.mulVecLin Ψ_u).toContinuousLinearMap
  have hproj_eq : asProject C_prior m_prior Ψ_m = fun m' ↦ LA m' - LA m_prior := by
    ext m' r
    calc asProject C_prior m_prior Ψ_m m' r
        = (Ψ_mᵀ *ᵥ (C_prior⁻¹ *ᵥ (m' - m_prior))) r := asProject_apply C_prior m_prior Ψ_m m' r
      _ = (A *ᵥ (m' - m_prior)) r := by simp only [A, Matrix.mulVec_mulVec]
      _ = (LA m' - LA m_prior) r := by rw [Matrix.mulVec_sub]; rfl
  have hproj_fd : HasFDerivAt (asProject C_prior m_prior Ψ_m) LA m := by
    rw [hproj_eq]; exact LA.hasFDerivAt.sub_const (LA m_prior)
  have hdec_eq : lanoDecodeState u_bar Ψ_u = fun β ↦ LΨ β + u_bar := by
    ext β i; simp [lanoDecodeState_def, LΨ, add_comm]
  have hdec_fd : HasFDerivAt (lanoDecodeState u_bar Ψ_u) LΨ
      (g (asProject C_prior m_prior Ψ_m m)) := by
    rw [hdec_eq]; exact LΨ.hasFDerivAt.add_const u_bar
  have hcomp : HasFDerivAt
      (fun m' ↦ lanoDecodeState u_bar Ψ_u (g (asProject C_prior m_prior Ψ_m m')))
      (LΨ.comp ((fderiv ℝ g (asProject C_prior m_prior Ψ_m m)).comp LA)) m :=
    hdec_fd.comp m (hg.hasFDerivAt.comp m hproj_fd)
  ext i j; rw [jacobianMatrix_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  have hLA_single : LA (Pi.single j 1) = ∑ r : Fin r_m, A r j • Pi.single r (1 : ℝ) := by
    ext r; simp [LA, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hLA_single, map_sum, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, LΨ,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  rw [lanoDecodeJacobian_def, show Ψ_u * jacobianMatrix g (asProject C_prior m_prior Ψ_m m) *
      Ψ_mᵀ * C_prior⁻¹ = (Ψ_u * jacobianMatrix g (asProject C_prior m_prior Ψ_m m)) * A by
        simp only [A, Matrix.mul_assoc], Matrix.mul_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  calc (A p j * ∑ x : Fin r_u, Ψ_u i x *
          (fderiv ℝ g (asProject C_prior m_prior Ψ_m m)) (Pi.single p 1) x)
      = (∑ x : Fin r_u, Ψ_u i x * jacobianMatrix g (asProject C_prior m_prior Ψ_m m) x p) *
          A p j := by simp_rw [jacobianMatrix_apply]; ring
    _ = (Ψ_u * jacobianMatrix g (asProject C_prior m_prior Ψ_m m)) i p * A p j := by
        rw [Matrix.mul_apply]
/-- **Bi-orthonormal projection recovery** of `J_red` from `lanoDecodeJacobian`. -/
theorem transpose_mul_lanoDecodeJacobian_mul {d_u d_m r_u r_m : ℕ}
    {C_prior : Matrix (Fin d_m) (Fin d_m) ℝ} {Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ}
    {Ψ_m : Matrix (Fin d_m) (Fin r_m) ℝ} (hΨ_u : IsPcaBasis Ψ_u)
    (hΨ_m : Ψ_mᵀ * C_prior⁻¹ * Ψ_m = 1) (J_red : Matrix (Fin r_u) (Fin r_m) ℝ) :
    Ψ_uᵀ * lanoDecodeJacobian C_prior Ψ_u Ψ_m J_red * Ψ_m = J_red := by
  calc Ψ_uᵀ * lanoDecodeJacobian C_prior Ψ_u Ψ_m J_red * Ψ_m
      = (Ψ_uᵀ * Ψ_u) * J_red * (Ψ_mᵀ * C_prior⁻¹ * Ψ_m) := by
        simp only [lanoDecodeJacobian_def, Matrix.mul_assoc]
    _ = J_red := by rw [isPcaBasis_iff.mp hΨ_u, hΨ_m, Matrix.one_mul, Matrix.mul_one]
end LanoArchitecture

/-! ### 3. Derivative-Informed Training Targets and Loss Functional -/

section DerivativeInformedTraining
variable {M_T K d_u d_m r_u r_m d_enc_m d_enc_u d_z d_a d_ff : ℕ}
/-- Projected reduced state training target $\boldsymbol{\Psi}_u^\top (\mathbf{u}_k -
\bar{\mathbf{u}})$. -/
def projectedStateTarget (u_bar : Fin d_u → ℝ) (Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ)
    (u_k : Fin d_u → ℝ) : Fin r_u → ℝ := pcaProject u_bar Ψ_u u_k
/-- Definitional unfolding of `projectedStateTarget`. -/
theorem projectedStateTarget_def (u_bar : Fin d_u → ℝ) (Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ)
    (u_k : Fin d_u → ℝ) : projectedStateTarget u_bar Ψ_u u_k = Ψ_uᵀ *ᵥ (u_k - u_bar) :=
  pcaProject_def u_bar Ψ_u u_k
/-- Projected reduced Jacobian training target $\boldsymbol{\Psi}_u^\top (\nabla_{\mathbf{m}}
\mathbf{u}_k) \boldsymbol{\Psi}_m$. -/
def projectedJacobianTarget (Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ)
    (Ψ_m : Matrix (Fin d_m) (Fin r_m) ℝ) (Ju_k : Matrix (Fin d_u) (Fin d_m) ℝ) :
    Matrix (Fin r_u) (Fin r_m) ℝ := Ψ_uᵀ * Ju_k * Ψ_m
/-- Definitional unfolding of `projectedJacobianTarget`. -/
theorem projectedJacobianTarget_def (Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ)
    (Ψ_m : Matrix (Fin d_m) (Fin r_m) ℝ) (Ju_k : Matrix (Fin d_u) (Fin d_m) ℝ) :
    projectedJacobianTarget Ψ_u Ψ_m Ju_k = Ψ_uᵀ * Ju_k * Ψ_m := by rfl
/-- `projectedJacobianTarget` is a left inverse to `lanoDecodeJacobian` under bi-orthonormality. -/
theorem projectedJacobianTarget_lanoDecodeJacobian {C_prior : Matrix (Fin d_m) (Fin d_m) ℝ}
    {Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ} {Ψ_m : Matrix (Fin d_m) (Fin r_m) ℝ}
    (hΨ_u : IsPcaBasis Ψ_u) (hΨ_m : Ψ_mᵀ * C_prior⁻¹ * Ψ_m = 1)
    (J_red : Matrix (Fin r_u) (Fin r_m) ℝ) :
    projectedJacobianTarget Ψ_u Ψ_m (lanoDecodeJacobian C_prior Ψ_u Ψ_m J_red) = J_red :=
  transpose_mul_lanoDecodeJacobian_mul hΨ_u hΨ_m J_red
/-- Derivative-informed empirical training loss with Jacobian weight `lam`. -/
def lanoTrainingLoss (lam : ℝ) (β_u_tgt β_u_pred : Fin M_T → Fin K → Fin r_u → ℝ)
    (β_J_tgt β_J_pred : Fin M_T → Fin K → Matrix (Fin r_u) (Fin r_m) ℝ) : ℝ :=
  (1 / (M_T : ℝ)) * ∑ i : Fin M_T, ∑ k : Fin K,
    (‖WithLp.toLp 2 (β_u_tgt i k - β_u_pred i k)‖ ^ 2 +
      lam * frobeniusNormSq (β_J_tgt i k - β_J_pred i k))
/-- Definitional unfolding of `lanoTrainingLoss`. -/
theorem lanoTrainingLoss_def (lam : ℝ) (β_u_tgt β_u_pred : Fin M_T → Fin K → Fin r_u → ℝ)
    (β_J_tgt β_J_pred : Fin M_T → Fin K → Matrix (Fin r_u) (Fin r_m) ℝ) :
    lanoTrainingLoss lam β_u_tgt β_u_pred β_J_tgt β_J_pred =
      (1 / (M_T : ℝ)) * ∑ i : Fin M_T, ∑ k : Fin K,
        (‖WithLp.toLp 2 (β_u_tgt i k - β_u_pred i k)‖ ^ 2 +
          lam * frobeniusNormSq (β_J_tgt i k - β_J_pred i k)) := by rfl
/-- Nonnegativity of `lanoTrainingLoss` whenever `0 ≤ lam`. -/
theorem lanoTrainingLoss_nonneg {lam : ℝ} (hlam : 0 ≤ lam)
    (β_u_tgt β_u_pred : Fin M_T → Fin K → Fin r_u → ℝ)
    (β_J_tgt β_J_pred : Fin M_T → Fin K → Matrix (Fin r_u) (Fin r_m) ℝ) :
    0 ≤ lanoTrainingLoss lam β_u_tgt β_u_pred β_J_tgt β_J_pred :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦
    add_nonneg (sq_nonneg _) (mul_nonneg hlam (frobeniusNormSq_nonneg _)))
/-- **Exact zero-loss characterization** of `lanoTrainingLoss` for `0 < M_T` and `0 < lam`. -/
theorem lanoTrainingLoss_eq_zero_iff (hM : 0 < M_T) {lam : ℝ} (hlam : 0 < lam)
    (β_u_tgt β_u_pred : Fin M_T → Fin K → Fin r_u → ℝ)
    (β_J_tgt β_J_pred : Fin M_T → Fin K → Matrix (Fin r_u) (Fin r_m) ℝ) :
    lanoTrainingLoss lam β_u_tgt β_u_pred β_J_tgt β_J_pred = 0 ↔
      (∀ i k, β_u_pred i k = β_u_tgt i k) ∧ (∀ i k, β_J_pred i k = β_J_tgt i k) := by
  have hM0 : (1 / (M_T : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hM.ne')
  rw [lanoTrainingLoss_def, mul_eq_zero, or_iff_right hM0,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦
      add_nonneg (sq_nonneg _) (mul_nonneg hlam.le (frobeniusNormSq_nonneg _))]
  constructor
  · intro h; refine ⟨fun i k ↦ ?_, fun i k ↦ ?_⟩
    · have hik := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        add_nonneg (sq_nonneg _) (mul_nonneg hlam.le (frobeniusNormSq_nonneg _))).mp
          (h i (Finset.mem_univ i)) k (Finset.mem_univ k)
      have hlp := norm_eq_zero.mp (sq_eq_zero_iff.mp ((add_eq_zero_iff_of_nonneg (sq_nonneg _)
        (mul_nonneg hlam.le (frobeniusNormSq_nonneg _))).mp hik).1)
      ext j; exact (sub_eq_zero.mp (congrFun (congrArg WithLp.ofLp hlp) j)).symm
    · have hik := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        add_nonneg (sq_nonneg _) (mul_nonneg hlam.le (frobeniusNormSq_nonneg _))).mp
          (h i (Finset.mem_univ i)) k (Finset.mem_univ k)
      have hfrob := (mul_eq_zero.mp ((add_eq_zero_iff_of_nonneg (sq_nonneg _)
        (mul_nonneg hlam.le (frobeniusNormSq_nonneg _))).mp hik).2).resolve_left hlam.ne'
      exact (sub_eq_zero.mp ((frobeniusNormSq_eq_zero_iff _).mp hfrob)).symm
  · rintro ⟨hu, hJ⟩ i _; exact Finset.sum_eq_zero fun k _ ↦ by simp [hu i k, hJ i k]
/-- Derivative-informed training loss evaluated directly on a `LanoNetwork`. -/
def LanoNetwork.trainingLoss (net : LanoNetwork r_m r_u d_enc_m d_enc_u d_z d_a d_ff K)
    (σ_z σ_L : ℝ → ℝ) (eps lam : ℝ) (β_m_samp : Fin M_T → Fin r_m → ℝ)
    (β_u0_samp : Fin M_T → Fin r_u → ℝ) (β_u_tgt : Fin M_T → Fin K → Fin r_u → ℝ)
    (β_J_tgt : Fin M_T → Fin K → Matrix (Fin r_u) (Fin r_m) ℝ) : ℝ :=
  lanoTrainingLoss lam β_u_tgt
    (fun i k ↦ net.predictReducedState σ_z σ_L eps (β_m_samp i) (β_u0_samp i) k) β_J_tgt
    (fun i k ↦ net.predictReducedJacobian σ_z σ_L eps (β_m_samp i) (β_u0_samp i) k)
/-- Definitional unfolding of `LanoNetwork.trainingLoss`. -/
theorem LanoNetwork.trainingLoss_def (net : LanoNetwork r_m r_u d_enc_m d_enc_u d_z d_a d_ff K)
    (σ_z σ_L : ℝ → ℝ) (eps lam : ℝ) (β_m_samp : Fin M_T → Fin r_m → ℝ)
    (β_u0_samp : Fin M_T → Fin r_u → ℝ) (β_u_tgt : Fin M_T → Fin K → Fin r_u → ℝ)
    (β_J_tgt : Fin M_T → Fin K → Matrix (Fin r_u) (Fin r_m) ℝ) :
    net.trainingLoss σ_z σ_L eps lam β_m_samp β_u0_samp β_u_tgt β_J_tgt =
      lanoTrainingLoss lam β_u_tgt
        (fun i k ↦ net.predictReducedState σ_z σ_L eps (β_m_samp i) (β_u0_samp i) k) β_J_tgt
        (fun i k ↦ net.predictReducedJacobian σ_z σ_L eps (β_m_samp i) (β_u0_samp i) k) := by rfl
/-- Zero-loss characterization for `LanoNetwork.trainingLoss` when `0 < M_T` and `0 < lam`. -/
theorem LanoNetwork.trainingLoss_eq_zero_iff
    (net : LanoNetwork r_m r_u d_enc_m d_enc_u d_z d_a d_ff K) (σ_z σ_L : ℝ → ℝ) (eps : ℝ)
    (hM : 0 < M_T) {lam : ℝ} (hlam : 0 < lam) (β_m_samp : Fin M_T → Fin r_m → ℝ)
    (β_u0_samp : Fin M_T → Fin r_u → ℝ) (β_u_tgt : Fin M_T → Fin K → Fin r_u → ℝ)
    (β_J_tgt : Fin M_T → Fin K → Matrix (Fin r_u) (Fin r_m) ℝ) :
    net.trainingLoss σ_z σ_L eps lam β_m_samp β_u0_samp β_u_tgt β_J_tgt = 0 ↔
      (∀ i k, net.predictReducedState σ_z σ_L eps (β_m_samp i) (β_u0_samp i) k = β_u_tgt i k) ∧
        (∀ i k, net.predictReducedJacobian σ_z σ_L eps (β_m_samp i) (β_u0_samp i) k =
          β_J_tgt i k) := lanoTrainingLoss_eq_zero_iff hM hlam _ _ _ _
end DerivativeInformedTraining

end Papers.arxiv_2601_05868
