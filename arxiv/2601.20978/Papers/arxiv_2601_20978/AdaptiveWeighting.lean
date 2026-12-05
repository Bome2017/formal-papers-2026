module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omid Khosravi and Mehdi Tatari,
   "Characteristic-Based Physics-Informed Neural Networks for Advection Equations with a Focus
   on Discontinuous Solutions", arXiv:2601.20978v2, https://arxiv.org/abs/2601.20978v2. Original
   paper copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20978.FourierTwoStage
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive Fourier/Gradient/NTK Weighting and 1D Multiblock Benchmark

Formalizes Section 3.2.2 (`\label{sec:adaptive_weighting}`, lines 213--219) and Section 4.2
("One-Dimensional Advection of Multiple Blocks", lines 320--355, Figure `\ref{fig:1d_filter}`)
of Khosravi & Tatari (`arXiv:2601.20978v2`, `PINNs_en.tex`), building on `FourierTwoStage` under
standard Lean axioms: Stage-1 adaptive IC and IC/BC weighting (`stage1AdaptiveLoss`,
`stage1AdaptiveICBCLoss`, 20-fold Section 4.2 bound), Stage-2 `gradientNormBalancedWeights`,
`empiricalNTK` / `ntkTraceBalancedWeights` with depth-2 `Real.tanh` and NTK witnesses, and the
Section 4.2 discontinuous-BC multiblock exact solution (`multiblockInflowBC`, `multiblockExactSol`,
PDE off `multiblockJumpSet`, boundary-jump non-differentiability, and `t = 0.2, 0.5, 0.8`
snapshots).
-/

public section
noncomputable section
namespace Papers.arxiv_2601_20978
open Set

/-! ### 1. Adaptive Fourier Weighting and Stage-2 Gradient/NTK Weighting (lines 213--219) -/

section AdaptiveWeighting
section Stage1Shared
variable {D : ℕ} {ι_pde ι_ic ι_bc : Type*} [Fintype ι_pde] [Fintype ι_ic] [Fintype ι_bc]
  (Φ₀ : NeuralNetwork.ANN) (h_in : Φ₀.inDim = 2 * D) (h_out : Φ₀.outDim = 1) (a : ℝ → ℝ)
section Stage1Defs
variable (w lam_pde lam_ic lam_bc : ℝ) (N_op B_op : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ)
  (u₀ : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (pts_pde : ι_pde → ℝ × ℝ) (pts_ic : ι_ic → ℝ)
  (pts_bc : ι_bc → ℝ × ℝ) (B : Matrix (Fin D) (Fin 2) ℝ) (θ₂ : Fin Φ₀.chain.paramCount → ℝ)

/-- Stage 1 adaptive Fourier loss (line 216): amplifies `lam_ic` by `w` during Stage 1. -/
def stage1AdaptiveLoss : ℝ :=
  twoStageIBVPLoss Φ₀ h_in h_out a lam_pde (w * lam_ic) lam_bc N_op B_op u₀ g
    pts_pde pts_ic pts_bc B θ₂
lemma stage1AdaptiveLoss_def :
    stage1AdaptiveLoss Φ₀ h_in h_out a w lam_pde lam_ic lam_bc N_op B_op u₀ g
        pts_pde pts_ic pts_bc B θ₂ =
      twoStageIBVPLoss Φ₀ h_in h_out a lam_pde (w * lam_ic) lam_bc N_op B_op u₀ g
        pts_pde pts_ic pts_bc B θ₂ := by rw [stage1AdaptiveLoss]
@[simp, grind =] lemma stage1AdaptiveLoss_apply :
    stage1AdaptiveLoss Φ₀ h_in h_out a w lam_pde lam_ic lam_bc N_op B_op u₀ g
        pts_pde pts_ic pts_bc B θ₂ =
      lam_pde * ibvpPDELoss N_op pts_pde (twoStageParamModel Φ₀ h_in h_out a B θ₂) +
        (w * lam_ic) * ibvpICLoss u₀ pts_ic (twoStageParamModel Φ₀ h_in h_out a B θ₂) +
        lam_bc * ibvpBCLoss B_op g pts_bc (twoStageParamModel Φ₀ h_in h_out a B θ₂) := by
  rw [stage1AdaptiveLoss_def, twoStageIBVPLoss_apply]

/-- Stage 1 adaptive Fourier loss amplifying BOTH IC and BC weights (`w * lam_ic`,
`w * lam_bc`, lines 216 and 344, e.g., `w = 20`). -/
def stage1AdaptiveICBCLoss : ℝ :=
  twoStageIBVPLoss Φ₀ h_in h_out a lam_pde (w * lam_ic) (w * lam_bc) N_op B_op u₀ g
    pts_pde pts_ic pts_bc B θ₂
lemma stage1AdaptiveICBCLoss_def :
    stage1AdaptiveICBCLoss Φ₀ h_in h_out a w lam_pde lam_ic lam_bc N_op B_op u₀ g
        pts_pde pts_ic pts_bc B θ₂ =
      twoStageIBVPLoss Φ₀ h_in h_out a lam_pde (w * lam_ic) (w * lam_bc) N_op B_op u₀ g
        pts_pde pts_ic pts_bc B θ₂ := by rw [stage1AdaptiveICBCLoss]
@[simp, grind =] lemma stage1AdaptiveICBCLoss_apply :
    stage1AdaptiveICBCLoss Φ₀ h_in h_out a w lam_pde lam_ic lam_bc N_op B_op u₀ g
        pts_pde pts_ic pts_bc B θ₂ =
      lam_pde * ibvpPDELoss N_op pts_pde (twoStageParamModel Φ₀ h_in h_out a B θ₂) +
        (w * lam_ic) * ibvpICLoss u₀ pts_ic (twoStageParamModel Φ₀ h_in h_out a B θ₂) +
        (w * lam_bc) * ibvpBCLoss B_op g pts_bc (twoStageParamModel Φ₀ h_in h_out a B θ₂) := by
  rw [stage1AdaptiveICBCLoss_def, twoStageIBVPLoss_apply]

end Stage1Defs

/-- Tightened relative initial-condition residual bound under `stage1AdaptiveLoss`. -/
theorem ibvpICLoss_le_stage1AdaptiveLoss_div {w lam_pde lam_ic lam_bc : ℝ}
    (hw : 0 < w) (hpde : 0 ≤ lam_pde) (hic : 0 < lam_ic) (hbc : 0 ≤ lam_bc)
    (N_op B_op : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ) (u₀ : ℝ → ℝ) (g : ℝ → ℝ → ℝ)
    (pts_pde : ι_pde → ℝ × ℝ) (pts_ic : ι_ic → ℝ) (pts_bc : ι_bc → ℝ × ℝ)
    (B : Matrix (Fin D) (Fin 2) ℝ) (θ₂ : Fin Φ₀.chain.paramCount → ℝ) :
    ibvpICLoss u₀ pts_ic (twoStageParamModel Φ₀ h_in h_out a B θ₂) ≤
      stage1AdaptiveLoss Φ₀ h_in h_out a w lam_pde lam_ic lam_bc N_op B_op u₀ g
        pts_pde pts_ic pts_bc B θ₂ / (w * lam_ic) := by
  rw [le_div_iff₀' (mul_pos hw hic), stage1AdaptiveLoss_apply]
  linarith [mul_nonneg hpde (ibvpPDELoss_nonneg N_op pts_pde
      (twoStageParamModel Φ₀ h_in h_out a B θ₂)),
    mul_nonneg hbc (ibvpBCLoss_nonneg B_op g pts_bc (twoStageParamModel Φ₀ h_in h_out a B θ₂))]

/-- Combined IC+BC budget tightening under `stage1AdaptiveICBCLoss` (`0 < w`, `0 ≤ lam_pde`). -/
theorem ibvpICBC_le_stage1AdaptiveICBCLoss_div {w lam_pde : ℝ} (lam_ic lam_bc : ℝ)
    (hw : 0 < w) (hpde : 0 ≤ lam_pde)
    (N_op B_op : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ) (u₀ : ℝ → ℝ) (g : ℝ → ℝ → ℝ)
    (pts_pde : ι_pde → ℝ × ℝ) (pts_ic : ι_ic → ℝ) (pts_bc : ι_bc → ℝ × ℝ)
    (B : Matrix (Fin D) (Fin 2) ℝ) (θ₂ : Fin Φ₀.chain.paramCount → ℝ) :
    lam_ic * ibvpICLoss u₀ pts_ic (twoStageParamModel Φ₀ h_in h_out a B θ₂) +
        lam_bc * ibvpBCLoss B_op g pts_bc (twoStageParamModel Φ₀ h_in h_out a B θ₂) ≤
      stage1AdaptiveICBCLoss Φ₀ h_in h_out a w lam_pde lam_ic lam_bc N_op B_op u₀ g
        pts_pde pts_ic pts_bc B θ₂ / w := by
  rw [le_div_iff₀' hw, stage1AdaptiveICBCLoss_apply]
  linarith [mul_nonneg hpde (ibvpPDELoss_nonneg N_op pts_pde
    (twoStageParamModel Φ₀ h_in h_out a B θ₂))]

/-- Component IC budget tightening under `stage1AdaptiveICBCLoss`. -/
theorem ibvpICLoss_le_stage1AdaptiveICBCLoss_div {w lam_pde lam_ic lam_bc : ℝ}
    (hw : 0 < w) (hpde : 0 ≤ lam_pde) (hic : 0 < lam_ic) (hbc : 0 ≤ lam_bc)
    (N_op B_op : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ) (u₀ : ℝ → ℝ) (g : ℝ → ℝ → ℝ)
    (pts_pde : ι_pde → ℝ × ℝ) (pts_ic : ι_ic → ℝ) (pts_bc : ι_bc → ℝ × ℝ)
    (B : Matrix (Fin D) (Fin 2) ℝ) (θ₂ : Fin Φ₀.chain.paramCount → ℝ) :
    ibvpICLoss u₀ pts_ic (twoStageParamModel Φ₀ h_in h_out a B θ₂) ≤
      stage1AdaptiveICBCLoss Φ₀ h_in h_out a w lam_pde lam_ic lam_bc N_op B_op u₀ g
        pts_pde pts_ic pts_bc B θ₂ / (w * lam_ic) := by
  rw [le_div_iff₀' (mul_pos hw hic), stage1AdaptiveICBCLoss_apply]
  linarith [mul_nonneg hpde (ibvpPDELoss_nonneg N_op pts_pde
      (twoStageParamModel Φ₀ h_in h_out a B θ₂)),
    mul_nonneg (mul_nonneg hw.le hbc) (ibvpBCLoss_nonneg B_op g pts_bc
      (twoStageParamModel Φ₀ h_in h_out a B θ₂))]

/-- Component BC budget tightening under `stage1AdaptiveICBCLoss`. -/
theorem ibvpBCLoss_le_stage1AdaptiveICBCLoss_div {w lam_pde lam_ic lam_bc : ℝ}
    (hw : 0 < w) (hpde : 0 ≤ lam_pde) (hic : 0 ≤ lam_ic) (hbc : 0 < lam_bc)
    (N_op B_op : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ) (u₀ : ℝ → ℝ) (g : ℝ → ℝ → ℝ)
    (pts_pde : ι_pde → ℝ × ℝ) (pts_ic : ι_ic → ℝ) (pts_bc : ι_bc → ℝ × ℝ)
    (B : Matrix (Fin D) (Fin 2) ℝ) (θ₂ : Fin Φ₀.chain.paramCount → ℝ) :
    ibvpBCLoss B_op g pts_bc (twoStageParamModel Φ₀ h_in h_out a B θ₂) ≤
      stage1AdaptiveICBCLoss Φ₀ h_in h_out a w lam_pde lam_ic lam_bc N_op B_op u₀ g
        pts_pde pts_ic pts_bc B θ₂ / (w * lam_bc) := by
  rw [le_div_iff₀' (mul_pos hw hbc), stage1AdaptiveICBCLoss_apply]
  linarith [mul_nonneg hpde (ibvpPDELoss_nonneg N_op pts_pde
      (twoStageParamModel Φ₀ h_in h_out a B θ₂)),
    mul_nonneg (mul_nonneg hw.le hic) (ibvpICLoss_nonneg u₀ pts_ic
      (twoStageParamModel Φ₀ h_in h_out a B θ₂))]

/-- Section 4.2 20-fold Stage-1 IC/BC weighting bound (line 344). -/
theorem stage1AdaptiveICBCLoss_twenty_le
    (N_op B_op : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ) (u₀ : ℝ → ℝ) (g : ℝ → ℝ → ℝ)
    (pts_pde : ι_pde → ℝ × ℝ) (pts_ic : ι_ic → ℝ) (pts_bc : ι_bc → ℝ × ℝ)
    (B : Matrix (Fin D) (Fin 2) ℝ) (θ₂ : Fin Φ₀.chain.paramCount → ℝ) :
    ibvpICLoss u₀ pts_ic (twoStageParamModel Φ₀ h_in h_out a B θ₂) +
        ibvpBCLoss B_op g pts_bc (twoStageParamModel Φ₀ h_in h_out a B θ₂) ≤
      stage1AdaptiveICBCLoss Φ₀ h_in h_out a 20 1 1 1 N_op B_op u₀ g
        pts_pde pts_ic pts_bc B θ₂ / 20 := by
  simpa using ibvpICBC_le_stage1AdaptiveICBCLoss_div Φ₀ h_in h_out a 1 1
    (by norm_num) zero_le_one N_op B_op u₀ g pts_pde pts_ic pts_bc B θ₂

/-- A positive `stage1AdaptiveLoss` budget `L` with `w > 1` strictly tightens the IC bound. -/
theorem stage1AdaptiveLoss_bound_strict_lt_of_one_lt {L w lam_pde lam_ic lam_bc : ℝ}
    (hL : 0 < L) (hw : 1 < w) (hpde : 0 ≤ lam_pde) (hic : 0 < lam_ic) (hbc : 0 ≤ lam_bc)
    (N_op B_op : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ) (u₀ : ℝ → ℝ) (g : ℝ → ℝ → ℝ)
    (pts_pde : ι_pde → ℝ × ℝ) (pts_ic : ι_ic → ℝ) (pts_bc : ι_bc → ℝ × ℝ)
    (B : Matrix (Fin D) (Fin 2) ℝ) (θ₂ : Fin Φ₀.chain.paramCount → ℝ)
    (hbound : stage1AdaptiveLoss Φ₀ h_in h_out a w lam_pde lam_ic lam_bc N_op B_op u₀ g
      pts_pde pts_ic pts_bc B θ₂ ≤ L) :
    ibvpICLoss u₀ pts_ic (twoStageParamModel Φ₀ h_in h_out a B θ₂) ≤ L / (w * lam_ic) ∧
      L / (w * lam_ic) < L / lam_ic := by
  have hw0 : 0 < w := by linarith
  have hle := ibvpICLoss_le_stage1AdaptiveLoss_div Φ₀ h_in h_out a hw0 hpde hic hbc N_op B_op
    u₀ g pts_pde pts_ic pts_bc B θ₂
  exact ⟨hle.trans (div_le_div_of_nonneg_right hbound (mul_pos hw0 hic).le), by
    rw [div_lt_div_iff₀ (mul_pos hw0 hic) hic]; nlinarith [mul_pos hL hic]⟩

end Stage1Shared

/-- Gradient-norm adaptive weights (lines 218, 344): `(∑ j : κ, g j) / g k`. -/
def gradientNormBalancedWeights {κ : Type*} [Fintype κ] (g : κ → ℝ) (k : κ) : ℝ :=
  (∑ j : κ, g j) / g k
lemma gradientNormBalancedWeights_def {κ : Type*} [Fintype κ] (g : κ → ℝ) :
    gradientNormBalancedWeights g = fun k ↦ (∑ j : κ, g j) / g k := by
  funext k; rw [gradientNormBalancedWeights]
@[simp, grind =] lemma gradientNormBalancedWeights_apply {κ : Type*} [Fintype κ]
    (g : κ → ℝ) (k : κ) : gradientNormBalancedWeights g k = (∑ j : κ, g j) / g k := by
  rw [gradientNormBalancedWeights]

/-- General gradient-norm adaptive balancing theorem (lines 218, 344). -/
theorem gradientNormBalancedWeights_spec {κ : Type*} [Fintype κ] [Nonempty κ]
    {g : κ → ℝ} (hg : ∀ k, 0 < g k) :
    0 < ∑ j : κ, g j ∧ (∀ k, 0 < gradientNormBalancedWeights g k) ∧
    (∀ k, gradientNormBalancedWeights g k * g k = ∑ j : κ, g j) := by
  have hsum : 0 < ∑ j : κ, g j := Finset.sum_pos (fun j _ ↦ hg j) Finset.univ_nonempty
  refine ⟨hsum, fun k ↦ div_pos hsum (hg k), fun k ↦ ?_⟩
  rw [gradientNormBalancedWeights_apply, div_mul_cancel₀ _ (hg k).ne']

/-- Smaller positive gradient norm yields strictly larger gradient-norm balancing weight. -/
theorem gradientNormBalancedWeights_lt_iff {κ : Type*} [Fintype κ] {g : κ → ℝ}
    (hg : ∀ k, 0 < g k) {k₁ k₂ : κ} :
    g k₁ < g k₂ ↔ gradientNormBalancedWeights g k₂ < gradientNormBalancedWeights g k₁ := by
  have hsum : 0 < ∑ j : κ, g j := Finset.sum_pos (fun j _ ↦ hg j) ⟨k₁, Finset.mem_univ k₁⟩
  simp only [gradientNormBalancedWeights_apply, div_lt_div_iff₀ (hg k₂) (hg k₁)]
  exact ⟨fun h ↦ mul_lt_mul_of_pos_left h hsum, fun h ↦ lt_of_mul_lt_mul_left h hsum.le⟩

/-- Empirical Neural Tangent Kernel (NTK) matrix `(K_{i j}) = J i ⬝ᵥ J j`. -/
def empiricalNTK {ι : Type*} {P : ℕ} (J : ι → Fin P → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ dotProduct (J i) (J j)
lemma empiricalNTK_def {ι : Type*} {P : ℕ} (J : ι → Fin P → ℝ) :
    empiricalNTK J = Matrix.of fun i j ↦ dotProduct (J i) (J j) := by rw [empiricalNTK]
@[simp, grind =] lemma empiricalNTK_apply {ι : Type*} {P : ℕ} (J : ι → Fin P → ℝ) (i j : ι) :
    empiricalNTK J i j = dotProduct (J i) (J j) := by rw [empiricalNTK]; rfl

/-- The trace of `empiricalNTK J` equals `∑ i, ∑ p, (J i p) ^ 2`. -/
theorem trace_empiricalNTK_eq_sum_sq {ι : Type*} [Fintype ι] {P : ℕ} (J : ι → Fin P → ℝ) :
    Matrix.trace (empiricalNTK J) = ∑ i : ι, ∑ p : Fin P, (J i p) ^ 2 := by
  rw [Matrix.trace]; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [Matrix.diag, dotProduct, sq]

/-- Nonnegativity of `Matrix.trace (empiricalNTK J)`. -/
theorem trace_empiricalNTK_nonneg {ι : Type*} [Fintype ι] {P : ℕ} (J : ι → Fin P → ℝ) :
    0 ≤ Matrix.trace (empiricalNTK J) := by
  rw [trace_empiricalNTK_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- NTK-trace adaptive weights (line 218): `(∑ j, Tr(K j)) / Tr(K k)`. -/
def ntkTraceBalancedWeights {κ : Type*} [Fintype κ] {ι : κ → Type*}
    [∀ k, Fintype (ι k)] (K : (k : κ) → Matrix (ι k) (ι k) ℝ) (k : κ) : ℝ :=
  (∑ j : κ, Matrix.trace (K j)) / Matrix.trace (K k)
lemma ntkTraceBalancedWeights_def {κ : Type*} [Fintype κ] {ι : κ → Type*}
    [∀ k, Fintype (ι k)] (K : (k : κ) → Matrix (ι k) (ι k) ℝ) :
    ntkTraceBalancedWeights K = fun k ↦ (∑ j : κ, Matrix.trace (K j)) / Matrix.trace (K k) := by
  funext k; rw [ntkTraceBalancedWeights]
@[simp, grind =] lemma ntkTraceBalancedWeights_apply {κ : Type*} [Fintype κ] {ι : κ → Type*}
    [∀ k, Fintype (ι k)] (K : (k : κ) → Matrix (ι k) (ι k) ℝ) (k : κ) :
    ntkTraceBalancedWeights K k = (∑ j : κ, Matrix.trace (K j)) / Matrix.trace (K k) := by
  rw [ntkTraceBalancedWeights]

/-- NTK-trace adaptive balancing theorem (line 218). -/
theorem ntkTraceBalancedWeights_spec {κ : Type*} [Fintype κ] [Nonempty κ]
    {ι : κ → Type*} [∀ k, Fintype (ι k)] {K : (k : κ) → Matrix (ι k) (ι k) ℝ}
    (hK : ∀ k, 0 < Matrix.trace (K k)) :
    0 < ∑ j : κ, Matrix.trace (K j) ∧ (∀ k, 0 < ntkTraceBalancedWeights K k) ∧
    (∀ k, ntkTraceBalancedWeights K k * Matrix.trace (K k) = ∑ j : κ, Matrix.trace (K j)) := by
  have hsum : 0 < ∑ j : κ, Matrix.trace (K j) :=
    Finset.sum_pos (fun j _ ↦ hK j) Finset.univ_nonempty
  refine ⟨hsum, fun k ↦ div_pos hsum (hK k), fun k ↦ ?_⟩
  rw [ntkTraceBalancedWeights_apply, div_mul_cancel₀ _ (hK k).ne']

/-- Smaller positive NTK trace yields strictly larger NTK-trace balancing weight. -/
theorem ntkTraceBalancedWeights_lt_iff {κ : Type*} [Fintype κ] {ι : κ → Type*}
    [∀ k, Fintype (ι k)] {K : (k : κ) → Matrix (ι k) (ι k) ℝ}
    (hK : ∀ k, 0 < Matrix.trace (K k)) {k₁ k₂ : κ} :
    Matrix.trace (K k₁) < Matrix.trace (K k₂) ↔
      ntkTraceBalancedWeights K k₂ < ntkTraceBalancedWeights K k₁ := by
  have hsum : 0 < ∑ j : κ, Matrix.trace (K j) :=
    Finset.sum_pos (fun j _ ↦ hK j) ⟨k₁, Finset.mem_univ k₁⟩
  simp only [ntkTraceBalancedWeights_apply, div_lt_div_iff₀ (hK k₂) (hK k₁)]
  exact ⟨fun h ↦ mul_lt_mul_of_pos_left h hsum, fun h ↦ lt_of_mul_lt_mul_left h hsum.le⟩

/-- Concrete non-vacuity witness for NTK-trace balancing (`1 < 4 < 9` equalized to `14`). -/
theorem exists_unbalanced_vs_balanced_empiricalNTK :
    ∃ (J : Fin 3 → Fin 1 → Fin 2 → ℝ),
      let K : (k : Fin 3) → Matrix (Fin 1) (Fin 1) ℝ := fun k ↦ empiricalNTK (J k)
      Matrix.trace (K 1) < Matrix.trace (K 2) ∧ Matrix.trace (K 2) < Matrix.trace (K 0) ∧
      (∀ k, 0 < ntkTraceBalancedWeights K k) ∧
      (∀ k₁ k₂, ntkTraceBalancedWeights K k₁ * Matrix.trace (K k₁) =
        ntkTraceBalancedWeights K k₂ * Matrix.trace (K k₂)) := by
  let J : Fin 3 → Fin 1 → Fin 2 → ℝ := ![fun _ ↦ ![3, 0], fun _ ↦ ![1, 0], fun _ ↦ ![0, 2]]
  refine ⟨J, ?_⟩
  let K : (k : Fin 3) → Matrix (Fin 1) (Fin 1) ℝ := fun k ↦ empiricalNTK (J k)
  have htr : Matrix.trace (K 0) = 9 ∧ Matrix.trace (K 1) = 1 ∧ Matrix.trace (K 2) = 4 := by
    simp only [K, trace_empiricalNTK_eq_sum_sq, Fin.sum_univ_one, Fin.sum_univ_two, J]
    exact ⟨by norm_num, by norm_num, by norm_num⟩
  have hK : ∀ k : Fin 3, 0 < Matrix.trace (K k) := fun k ↦ by
    fin_cases k <;> [change 0 < Matrix.trace (K 0); change 0 < Matrix.trace (K 1);
      change 0 < Matrix.trace (K 2)] <;> linarith [htr.1, htr.2.1, htr.2.2]
  obtain ⟨_, hwpos, hweq⟩ := ntkTraceBalancedWeights_spec hK
  exact ⟨by linarith [htr.2.1, htr.2.2], by linarith [htr.2.2, htr.1], hwpos,
    fun k₁ k₂ ↦ (hweq k₁).trans (hweq k₂).symm⟩

/-- Euclidean `ℓ²` parameter-gradient norm `√(∑ p, (∂_p F(θ)) ^ 2)` of `F : (Fin P → ℝ) → ℝ`. -/
def paramGradNorm {P : ℕ} (F : (Fin P → ℝ) → ℝ) (θ : Fin P → ℝ) : ℝ :=
  Real.sqrt (∑ p : Fin P, deriv (fun s : ℝ ↦ F (θ + s • Pi.single p 1)) 0 ^ 2)
lemma paramGradNorm_def {P : ℕ} (F : (Fin P → ℝ) → ℝ) : paramGradNorm F = fun θ ↦
    Real.sqrt (∑ p : Fin P, deriv (fun s : ℝ ↦ F (θ + s • Pi.single p 1)) 0 ^ 2) := by
  funext θ; rw [paramGradNorm]
@[simp, grind =] lemma paramGradNorm_apply {P : ℕ} (F : (Fin P → ℝ) → ℝ) (θ : Fin P → ℝ) :
    paramGradNorm F θ =
      Real.sqrt (∑ p : Fin P, deriv (fun s : ℝ ↦ F (θ + s • Pi.single p 1)) 0 ^ 2) := by
  rw [paramGradNorm]

private lemma deriv_sq_at_zero {φ : ℝ → ℝ} {v d : ℝ} (hφ : HasDerivAt φ d 0) (hv : φ 0 = v) :
    deriv (fun s ↦ (φ s) ^ 2) 0 = 2 * v * d := by
  have hp : HasDerivAt (fun s ↦ (φ s) ^ 2) (2 * φ 0 ^ 1 * d) 0 := hφ.pow 2
  rw [hp.deriv, hv, pow_one]
private lemma deriv_sq_cosh_inv_sq_at_zero (c : ℝ) :
    deriv (fun s : ℝ ↦ (c * (Real.cosh s)⁻¹ ^ 2) ^ 2) 0 = 0 := by
  have h1 : HasDerivAt (fun s : ℝ ↦ c * (Real.cosh s)⁻¹ ^ 2) 0 0 :=
    ((((Real.hasDerivAt_cosh 0).inv (Real.cosh_pos 0).ne').pow 2).const_mul c).congr_deriv
      (by simp)
  exact (deriv_sq_at_zero (v := c) h1 (by simp)).trans (by ring)
private lemma deriv_sq_linear_at_zero (a b : ℝ) :
    deriv (fun s : ℝ ↦ (a + b * s) ^ 2) 0 = 2 * a * b := by
  have h : HasDerivAt (fun s : ℝ ↦ a + b * s) b 0 := by
    simpa using ((hasDerivAt_id 0).const_mul b).const_add a
  simpa using deriv_sq_at_zero h (by simp)
private lemma deriv_sq_tanh_add_at_zero (c : ℝ) :
    deriv (fun s : ℝ ↦ (Real.tanh s + c) ^ 2) 0 = 2 * c := by
  have h : HasDerivAt (fun s : ℝ ↦ Real.tanh s + c) 1 0 := by
    simpa using (hasDerivAt_tanh 0).add_const c
  simpa using deriv_sq_at_zero h (by simp)

private lemma paramGradNorm_witness_eval {F : (Fin depth2WitnessANN.chain.paramCount → ℝ) → ℝ}
    {θ : Fin depth2WitnessANN.chain.paramCount → ℝ} {v : Fin 5 → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hv : ∀ p : Fin 5,
      deriv (fun s : ℝ ↦ F (θ + s • Pi.single (p.cast depth2WitnessANN_paramCount.symm) 1)) 0 =
        v p)
    (hsq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2 = r ^ 2) :
    paramGradNorm F θ = r := by
  rw [paramGradNorm_apply]
  have hsum : (∑ p : Fin depth2WitnessANN.chain.paramCount,
      deriv (fun s : ℝ ↦ F (θ + s • Pi.single p 1)) 0 ^ 2) = ∑ p : Fin 5, v p ^ 2 :=
    ((Fintype.sum_equiv (finCongr depth2WitnessANN_paramCount).symm
      (fun p ↦ deriv (fun s : ℝ ↦
        F (θ + s • Pi.single (p.cast depth2WitnessANN_paramCount.symm) 1)) 0 ^ 2)
      _ fun _ ↦ rfl).symm).trans (Finset.sum_congr rfl fun p _ ↦ by rw [hv p])
  rw [hsum, Fin.sum_univ_five, hsq, Real.sqrt_sq hr]

/-- Non-vacuity witness on a genuine depth-2 `Real.tanh` `twoStageParamModel` (lines 218, 344):
the PDE, IC, and BC loss components at `θ₂` have strictly unbalanced `ℓ²` parameter gradient norms
`(18√2, 2√3, 4√3)`, which `gradientNormBalancedWeights` equalizes with positive weights. -/
theorem exists_unbalanced_vs_balanced_twoStageParamModel :
    ∃ (Φ₀ : NeuralNetwork.ANN) (hin : Φ₀.inDim = 2 * 1) (hout : Φ₀.outDim = 1)
      (pts_pde : Fin 1 → ℝ × ℝ) (pts_ic : Fin 1 → ℝ) (pts_bc : Fin 1 → ℝ × ℝ)
      (B : Matrix (Fin 1) (Fin 2) ℝ) (θ₂ : Fin Φ₀.chain.paramCount → ℝ),
      let u : (Fin Φ₀.chain.paramCount → ℝ) → ℝ × ℝ → ℝ :=
        fun θ ↦ twoStageParamModel Φ₀ hin hout Real.tanh B θ
      let compLoss : Fin 3 → (Fin Φ₀.chain.paramCount → ℝ) → ℝ :=
        ![fun θ ↦ ibvpPDELoss (advectionOp (fun _ _ _ ↦ 2) (fun _ _ ↦ 0)) pts_pde (u θ),
          fun θ ↦ ibvpICLoss fivePlateauIC pts_ic (u θ),
          fun θ ↦ ibvpBCLoss (fun v p ↦ v p) (fun _ _ ↦ -1) pts_bc (u θ)]
      let g : Fin 3 → ℝ := fun k ↦ paramGradNorm (compLoss k) θ₂
      let w : Fin 3 → ℝ := gradientNormBalancedWeights g
      g 1 < g 2 ∧ g 2 < g 0 ∧ (∀ k, 0 < w k) ∧ (∀ k₁ k₂, w k₁ * g k₁ = w k₂ * g k₂) := by
  let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let θ₂ : Fin depth2WitnessANN.chain.paramCount → ℝ :=
    (![0, 1, 0, 1, 1] : Fin 5 → ℝ) ∘ Fin.cast depth2WitnessANN_paramCount
  let pts_pde : Fin 1 → ℝ × ℝ := fun _ ↦ (0, 0)
  let pts_ic : Fin 1 → ℝ := fun _ ↦ 0; let pts_bc : Fin 1 → ℝ × ℝ := fun _ ↦ (0, 0)
  let uθ := fun θ ↦ twoStageParamModel depth2WitnessANN depth2WitnessANN_inDim
    depth2WitnessANN_outDim Real.tanh B θ
  have hshift : ∀ (s : ℝ) (p : Fin depth2WitnessANN.chain.paramCount), θ₂ + s • Pi.single p 1 =
      ((![0, 1, 0, 1, 1] : Fin 5 → ℝ) + s • Pi.single (p.cast depth2WitnessANN_paramCount) 1) ∘
        Fin.cast depth2WitnessANN_paramCount := fun s p ↦ by
    ext i; simp only [θ₂, Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, Fin.ext_iff]; rfl
  have hu_at : ∀ (s : ℝ) (p : Fin 5) (x t : ℝ),
      uθ (θ₂ + s • Pi.single (p.cast depth2WitnessANN_paramCount.symm) 1) (x, t) =
        (1 + (if p = 3 then s else 0)) * Real.tanh ((if p = 0 then s else 0) * Real.cos (x + t) +
          (1 + (if p = 1 then s else 0)) * Real.sin (x + t) + (if p = 2 then s else 0)) +
          (1 + (if p = 4 then s else 0)) := fun s p x t ↦ by
    dsimp only [uθ]; rw [hshift, twoStage_depth2_eval, show ((p.cast
      depth2WitnessANN_paramCount.symm).cast depth2WitnessANN_paramCount) = p from Fin.ext rfl]
    simp [B, Pi.single_apply, eq_comm]
  have hres00 : ∀ (s : ℝ) (p : Fin 5),
      advectionOp (fun _ _ _ ↦ 2) (fun _ _ ↦ 0)
        (uθ (θ₂ + s • Pi.single (p.cast depth2WitnessANN_paramCount.symm) 1)) (0, 0) =
      3 * (1 + (if p = 3 then s else 0)) * (1 + (if p = 1 then s else 0)) *
        (Real.cosh ((if p = 0 then s else 0) + (if p = 2 then s else 0)))⁻¹ ^ 2 := fun s p ↦ by
    let a0 := if p = 0 then s else 0; let a1 := 1 + (if p = 1 then s else 0)
    let a2 := if p = 2 then s else 0; let a3 := 1 + (if p = 3 then s else 0)
    let a4 := 1 + (if p = 4 then s else 0)
    have hu_fun : uθ (θ₂ + s • Pi.single (p.cast depth2WitnessANN_paramCount.symm) 1) =
        fun q ↦ a3 * Real.tanh (a0 * Real.cos (q.1 + q.2) + a1 * Real.sin (q.1 + q.2) + a2) +
          a4 := funext fun q ↦ hu_at s p q.1 q.2
    rw [hu_fun, advectionOp_apply, timePartial_apply, spacePartial_apply]
    have ht_arg : HasDerivAt (fun τ : ℝ ↦ a0 * Real.cos τ + a1 * Real.sin τ + a2)
        (a0 * (-Real.sin 0) + a1 * Real.cos 0) 0 := by
      simpa using (((Real.hasDerivAt_cos 0).const_mul a0).add
        ((Real.hasDerivAt_sin 0).const_mul a1)).add_const a2
    have hdu : HasDerivAt (fun τ : ℝ ↦ a3 * Real.tanh (a0 * Real.cos τ + a1 * Real.sin τ + a2) +
        a4) (a3 * ((Real.cosh (a0 + a2))⁻¹ ^ 2 * (a0 * (-Real.sin 0) + a1 * Real.cos 0))) 0 := by
      have hd := (hasDerivAt_tanh (a0 * Real.cos 0 + a1 * Real.sin 0 + a2)).comp (0 : ℝ) ht_arg
      rw [show a0 * Real.cos 0 + a1 * Real.sin 0 + a2 = a0 + a2 by simp] at hd
      simpa [Function.comp_def] using (hd.const_mul a3).add_const a4
    dsimp only; rw [show deriv (fun τ ↦ a3 * Real.tanh (a0 * Real.cos (0 + τ) +
        a1 * Real.sin (0 + τ) + a2) + a4) 0 = _ by simpa only [zero_add] using hdu.deriv,
      show deriv (fun y ↦ a3 * Real.tanh (a0 * Real.cos (y + 0) + a1 * Real.sin (y + 0) + a2) +
        a4) 0 = _ by simpa only [add_zero] using hdu.deriv]
    simp only [Real.sin_zero, neg_zero, mul_zero, Real.cos_zero, mul_one, zero_add, sub_zero]; ring
  have hpde_g : paramGradNorm (fun θ ↦ ibvpPDELoss (advectionOp (fun _ _ _ ↦ 2) (fun _ _ ↦ 0))
      pts_pde (uθ θ)) θ₂ = 18 * Real.sqrt 2 := by
    refine paramGradNorm_witness_eval (by positivity) (v := ![0, 18, 0, 18, 0]) (fun p ↦ ?_)
      (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)
    rw [show (fun s : ℝ ↦ ibvpPDELoss (advectionOp (fun _ _ _ ↦ 2) (fun _ _ ↦ 0)) pts_pde
        (uθ (θ₂ + s • Pi.single (p.cast depth2WitnessANN_paramCount.symm) 1))) =
        fun s ↦ (3 * (1 + (if p = 3 then s else 0)) * (1 + (if p = 1 then s else 0)) *
          (Real.cosh ((if p = 0 then s else 0) + (if p = 2 then s else 0)))⁻¹ ^ 2) ^ 2 from
      funext fun s ↦ by rw [ibvpPDELoss_eq_sum]; simp [pts_pde, hres00 s p, mul_pow, sq_abs]]
    fin_cases p <;> first | (simp; done) | (simpa using deriv_sq_cosh_inv_sq_at_zero 3) |
      (simpa [show (3 : ℝ) * (1 + _) = 3 + 3 * _ by ring] using
        (deriv_sq_linear_at_zero 3 3).trans (by norm_num))
  have hic0 : fivePlateauIC (pts_ic 0) = 0 := by
    simpa [pts_ic] using fivePlateauIC_zero_of_le_zero le_rfl
  have hic_g : paramGradNorm (fun θ ↦ ibvpICLoss fivePlateauIC pts_ic (uθ θ)) θ₂ =
      2 * Real.sqrt 3 := by
    refine paramGradNorm_witness_eval (by positivity) (v := ![2, 0, 2, 0, 2]) (fun p ↦ ?_)
      (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)
    rw [show (fun s : ℝ ↦ ibvpICLoss fivePlateauIC pts_ic
        (uθ (θ₂ + s • Pi.single (p.cast depth2WitnessANN_paramCount.symm) 1))) =
        fun s ↦ ((1 + (if p = 3 then s else 0)) *
          Real.tanh ((if p = 0 then s else 0) + (if p = 2 then s else 0)) +
          (1 + (if p = 4 then s else 0))) ^ 2 from
      funext fun s ↦ by rw [ibvpICLoss_eq_sum]; simp [pts_ic, hic0, hu_at s p 0 0, sq_abs]]
    fin_cases p <;> first | (simp; done) | (simpa using deriv_sq_tanh_add_at_zero 1) |
      (simpa [one_mul] using (deriv_sq_linear_at_zero 1 1).trans (by norm_num))
  have hbc_g : paramGradNorm (fun θ ↦ ibvpBCLoss (fun v p ↦ v p) (fun _ _ ↦ -1) pts_bc
      (uθ θ)) θ₂ = 4 * Real.sqrt 3 := by
    refine paramGradNorm_witness_eval (by positivity) (v := ![4, 0, 4, 0, 4]) (fun p ↦ ?_)
      (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)
    rw [show (fun s : ℝ ↦ ibvpBCLoss (fun v p' ↦ v p') (fun _ _ ↦ -1) pts_bc
        (uθ (θ₂ + s • Pi.single (p.cast depth2WitnessANN_paramCount.symm) 1))) =
        fun s ↦ ((1 + (if p = 3 then s else 0)) *
          Real.tanh ((if p = 0 then s else 0) + (if p = 2 then s else 0)) +
          (1 + (if p = 4 then s else 0)) + 1) ^ 2 from
      funext fun s ↦ by
        rw [ibvpBCLoss_eq_sum]; simp [pts_bc, hu_at s p 0 0, sq_abs, sub_neg_eq_add]]
    fin_cases p <;> first | (simp; done) |
      (simpa [add_assoc, show (1 : ℝ) + 1 = 2 by norm_num] using
        (deriv_sq_tanh_add_at_zero 2).trans (by norm_num)) |
      (simpa [show (1 : ℝ) + _ + 1 = 2 + 1 * _ by ring] using
        (deriv_sq_linear_at_zero 2 1).trans (by norm_num))
  refine ⟨depth2WitnessANN, depth2WitnessANN_inDim, depth2WitnessANN_outDim,
    pts_pde, pts_ic, pts_bc, B, θ₂, ?_⟩
  dsimp only
  have hg_pt : ∀ k : Fin 3, paramGradNorm (![
      fun θ ↦ ibvpPDELoss (advectionOp (fun _ _ _ ↦ 2) (fun _ _ ↦ 0)) pts_pde (uθ θ),
      fun θ ↦ ibvpICLoss fivePlateauIC pts_ic (uθ θ),
      fun θ ↦ ibvpBCLoss (fun v p ↦ v p) (fun _ _ ↦ -1) pts_bc (uθ θ)] k) θ₂ =
      (![18 * Real.sqrt 2, 2 * Real.sqrt 3, 4 * Real.sqrt 3] : Fin 3 → ℝ) k := fun k ↦ by
    fin_cases k <;> [exact hpde_g; exact hic_g; exact hbc_g]
  dsimp only [uθ] at hg_pt; simp only [hg_pt]
  have hpos_g : ∀ k : Fin 3, 0 < (![18 * Real.sqrt 2, 2 * Real.sqrt 3, 4 * Real.sqrt 3] :
      Fin 3 → ℝ) k := fun k ↦ by fin_cases k <;> dsimp <;> positivity
  obtain ⟨_, hw_pos, hw_eq⟩ := gradientNormBalancedWeights_spec hpos_g
  refine ⟨?_, ?_, hw_pos, fun k₁ k₂ ↦ (hw_eq k₁).trans (hw_eq k₂).symm⟩
  · dsimp; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  · dsimp; have hsq : (4 * Real.sqrt 3) ^ 2 < (18 * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3, Real.sqrt_nonneg 2]

end AdaptiveWeighting

/-! ### 2. Section 4.2 Benchmark: 1D Advection of Multiple Blocks (lines 320--355) -/

section BenchmarkSection42

/-- Discontinuous inflow boundary datum for Section 4.2 (line 326): `u(0, t) = 0` for `t < 0.5`
and `u(0, t) = 1` for `t ≥ 0.5`. -/
def multiblockInflowBC (t : ℝ) : ℝ := if t < 0.5 then 0 else 1
lemma multiblockInflowBC_def : multiblockInflowBC = fun t ↦ if t < 0.5 then 0 else 1 := by
  funext t; rw [multiblockInflowBC]
@[simp, grind =] lemma multiblockInflowBC_apply (t : ℝ) :
    multiblockInflowBC t = if t < 0.5 then 0 else 1 := by rw [multiblockInflowBC]
theorem multiblockInflowBC_of_lt_half {t : ℝ} (ht : t < 0.5) :
    multiblockInflowBC t = 0 := by
  rw [multiblockInflowBC_apply, ite_eq_left_iff.mpr fun h ↦ absurd ht h]
theorem multiblockInflowBC_of_ge_half {t : ℝ} (ht : 0.5 ≤ t) :
    multiblockInflowBC t = 1 := by
  rw [multiblockInflowBC_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)]
theorem multiblockInflowBC_mem_Icc (t : ℝ) : multiblockInflowBC t ∈ Icc (0 : ℝ) 1 := by
  rw [multiblockInflowBC_apply]; split_ifs <;> norm_num

/-- Exact characteristic solution of the Section 4.2 1D multiblock IBVP (lines 323--326):
`u_t + 2 u_x = 0` on `[0, 2] × [0, 1]`, `u(x, 0) = fivePlateauIC x`,
`u(0, t) = multiblockInflowBC t`, via `TauCeti.PDE.linearTransportSol`. -/
def multiblockExactSol (p : ℝ × ℝ) : ℝ :=
  TauCeti.PDE.linearTransportSol 0 2 2 fivePlateauIC multiblockInflowBC (p.2, p.1)
lemma multiblockExactSol_def : multiblockExactSol = fun p : ℝ × ℝ ↦
    TauCeti.PDE.linearTransportSol 0 2 2 fivePlateauIC multiblockInflowBC (p.2, p.1) := by
  funext p; rw [multiblockExactSol]
@[simp, grind =] lemma multiblockExactSol_apply (x t : ℝ) : multiblockExactSol (x, t) =
    TauCeti.PDE.linearTransportSol 0 2 2 fivePlateauIC multiblockInflowBC (t, x) := by
  rw [multiblockExactSol]

/-- Evaluation of `multiblockExactSol` in the initial region `2 * t ≤ x`. -/
theorem multiblockExactSol_init_region {x t : ℝ} (hxt : 2 * t ≤ x) :
    multiblockExactSol (x, t) = fivePlateauIC (x - 2 * t) := by
  rw [multiblockExactSol_apply]
  exact TauCeti.PDE.linearTransportSol_init_pos (by norm_num) (by linarith)

/-- Evaluation of `multiblockExactSol` in the inflow region `x < 2 * t`. -/
theorem multiblockExactSol_inflow_region {x t : ℝ} (hxt : x < 2 * t) :
    multiblockExactSol (x, t) = multiblockInflowBC (t - x / 2) := by
  rw [multiblockExactSol_apply,
    TauCeti.PDE.linearTransportSol_inflow_pos (by norm_num) (by linarith)]; ring_nf

/-- Unified closed-form traveling-wave formula for `multiblockExactSol` across all `(x, t)`. -/
theorem multiblockExactSol_eq (x t : ℝ) :
    multiblockExactSol (x, t) = if x - 2 * t ≤ -1 then 1 else fivePlateauIC (x - 2 * t) := by
  by_cases hbc : x - 2 * t ≤ -1
  · rw [multiblockExactSol_inflow_region (by linarith), multiblockInflowBC_of_ge_half (by linarith),
      ite_eq_left_iff.mpr fun h ↦ absurd hbc h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbc]
    rcases le_or_gt (2 * t) x with hinit | hinflow
    · exact multiblockExactSol_init_region hinit
    · rw [multiblockExactSol_inflow_region hinflow, multiblockInflowBC_of_lt_half (by linarith),
        fivePlateauIC_zero_of_le_zero (by linarith)]

/-- Exact initial condition `multiblockExactSol (x, 0) = fivePlateauIC x` on `x ∈ [0, 2]`. -/
theorem multiblockExactSol_ic {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 2) :
    multiblockExactSol (x, 0) = fivePlateauIC x := by
  rw [multiblockExactSol_apply]; exact TauCeti.PDE.linearTransportSol_time_zero hx

/-- Exact left inflow boundary `multiblockExactSol (0, t) = multiblockInflowBC t` for `0 ≤ t`,
including compatibility at `(0, 0)`. -/
theorem multiblockExactSol_bc {t : ℝ} (ht : 0 ≤ t) :
    multiblockExactSol (0, t) = multiblockInflowBC t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [multiblockExactSol_ic ⟨le_rfl, by norm_num⟩, fivePlateauIC_zero_of_le_zero le_rfl,
      multiblockInflowBC_of_lt_half (by norm_num)]
  · rw [multiblockExactSol_apply]
    exact TauCeti.PDE.linearTransportSol_left_of_pos (by norm_num) ht_pos

/-- Corner compatibility `0 = 0` at `(x, t) = (0, 0)`. -/
theorem multiblockExactSol_corner_compat :
    multiblockExactSol (0, 0) = 0 ∧ fivePlateauIC 0 = 0 ∧ multiblockInflowBC 0 = 0 :=
  ⟨by rw [multiblockExactSol_bc le_rfl, multiblockInflowBC_of_lt_half (by norm_num)],
    fivePlateauIC_zero_of_le_zero le_rfl, multiblockInflowBC_of_lt_half (by norm_num)⟩

/-- Global `[0, 1]` maximum-principle range bound for `multiblockExactSol`. -/
theorem multiblockExactSol_mem_Icc (p : ℝ × ℝ) : multiblockExactSol p ∈ Icc (0 : ℝ) 1 := by
  rw [← Prod.eta p, multiblockExactSol_eq]
  split_ifs <;> [exact ⟨zero_le_one, le_rfl⟩; exact fivePlateauIC_mem_Icc _]

/-- Characteristic jump set `x - 2 * t ∈ multiblockJumpSet` (boundary jump `-1` plus IC). -/
def multiblockJumpSet : Set ℝ := {-1, 0.1, 0.3, 0.45, 0.65, 0.8, 1.0, 1.15, 1.35, 1.5, 1.7}
lemma multiblockJumpSet_def :
    multiblockJumpSet = {-1, 0.1, 0.3, 0.45, 0.65, 0.8, 1.0, 1.15, 1.35, 1.5, 1.7} := by
  rw [multiblockJumpSet]

private lemma eventually_le_const {c z : ℝ} (hz : z ≠ c) : ∀ᶠ w in nhds z, (w ≤ c ↔ z ≤ c) :=
  (lt_or_gt_of_ne hz).elim
    (fun h ↦ Filter.eventually_of_mem (isOpen_Iio.mem_nhds h) fun w hw ↦
      by simp [le_of_lt hw, le_of_lt h])
    (fun h ↦ Filter.eventually_of_mem (isOpen_Ioi.mem_nhds h) fun w hw ↦
      by simp [not_le_of_gt hw, not_le_of_gt h])

private lemma eventually_abs_sub_le_const {c r z : ℝ} (h1 : z ≠ c - r) (h2 : z ≠ c + r) :
    ∀ᶠ w in nhds z, (|w - c| ≤ r ↔ |z - c| ≤ r) := by
  have hge : ∀ᶠ w in nhds z, (c - r ≤ w ↔ c - r ≤ z) := (lt_or_gt_of_ne h1).elim
    (fun h ↦ Filter.eventually_of_mem (isOpen_Iio.mem_nhds h) fun w hw ↦
      by simp [not_le_of_gt hw, not_le_of_gt h])
    (fun h ↦ Filter.eventually_of_mem (isOpen_Ioi.mem_nhds h) fun w hw ↦
      by simp [le_of_lt hw, le_of_lt h])
  filter_upwards [hge, eventually_le_const h2] with w hw1 hw2
  rw [abs_le, abs_le]
  exact ⟨fun ⟨ha, hb⟩ ↦ ⟨by linarith [hw1.mp (by linarith)], by linarith [hw2.mp (by linarith)]⟩,
    fun ⟨ha, hb⟩ ↦ ⟨by linarith [hw1.mpr (by linarith)], by linarith [hw2.mpr (by linarith)]⟩⟩

private lemma multiblockWave_eventuallyEq_const {z : ℝ} (hz : z ∉ multiblockJumpSet) :
    (fun w ↦ if w ≤ -1 then (1 : ℝ) else fivePlateauIC w) =ᶠ[nhds z]
      fun _ ↦ if z ≤ -1 then 1 else fivePlateauIC z := by
  simp only [multiblockJumpSet_def, mem_insert_iff, mem_singleton_iff, not_or] at hz
  rcases hz with ⟨hm1, h01, h03, h45, h65, h80, h10, h15, h35, h50, h70⟩
  have hbox := fun (c r : ℝ) (h1 : z ≠ c - r) (h2 : z ≠ c + r) ↦
    eventually_abs_sub_le_const h1 h2
  filter_upwards [eventually_le_const hm1,
    hbox 0.2 0.1 (fun h ↦ h01 (by linarith)) (fun h ↦ h03 (by linarith)),
    hbox 0.55 0.1 (fun h ↦ h45 (by linarith)) (fun h ↦ h65 (by linarith)),
    hbox 0.9 0.1 (fun h ↦ h80 (by linarith)) (fun h ↦ h10 (by linarith)),
    hbox 1.25 0.1 (fun h ↦ h15 (by linarith)) (fun h ↦ h35 (by linarith)),
    hbox 1.6 0.1 (fun h ↦ h50 (by linarith)) (fun h ↦ h70 (by linarith))] with w hbm h1 h2 h3 h4 h5
  simp only [fivePlateauIC_def, hbm, h1, h2, h3, h4, h5]

/-- Classical PDE satisfaction of `multiblockExactSol` on any subset `S ⊆ ℝ × ℝ` avoiding
`multiblockJumpSet` (including smooth crossing of `x = 2 * t` for `t < 0.5`). -/
theorem multiblockExactSol_isClassicalAdvectionSolution_on {S : Set (ℝ × ℝ)}
    (hS : ∀ p ∈ S, p.1 - 2 * p.2 ∉ multiblockJumpSet) :
    IsClassicalAdvectionSolution (fun _ _ _ ↦ 2) (fun _ _ ↦ 0) S multiblockExactSol := by
  rw [isClassicalAdvectionSolution_iff]; intro x t hxt
  have hev := multiblockWave_eventuallyEq_const (hS (x, t) hxt)
  have ht_tend : Filter.Tendsto (fun s : ℝ ↦ x - 2 * s) (nhds t) (nhds (x - 2 * t)) :=
    ContinuousAt.sub continuousAt_const (continuousAt_const.mul continuousAt_id)
  have hx_tend : Filter.Tendsto (fun y : ℝ ↦ y - 2 * t) (nhds x) (nhds (x - 2 * t)) :=
    ContinuousAt.sub continuousAt_id continuousAt_const
  have hdt : HasDerivAt (fun s ↦ multiblockExactSol (x, s)) 0 t :=
    (hasDerivAt_const t _).congr_of_eventuallyEq ((ht_tend.eventually hev).mono fun s hs ↦ by
      dsimp only at hs ⊢; rw [multiblockExactSol_eq, hs])
  have hdx : HasDerivAt (fun y ↦ multiblockExactSol (y, t)) 0 x :=
    (hasDerivAt_const x _).congr_of_eventuallyEq ((hx_tend.eventually hev).mono fun y hy ↦ by
      dsimp only at hy ⊢; rw [multiblockExactSol_eq, hy])
  refine ⟨hdt.differentiableAt, hdx.differentiableAt, ?_⟩
  rw [advectionOp_apply, timePartial_apply, spacePartial_apply, hdt.deriv, hdx.deriv]; ring

/-- Classical PDE satisfaction of `multiblockExactSol` on any product region `Ω ×ˢ I` avoiding
`multiblockJumpSet`. -/
theorem multiblockExactSol_isClassicalAdvectionSolution_prod {Ω I : Set ℝ}
    (hreg : ∀ x ∈ Ω, ∀ t ∈ I, x - 2 * t ∉ multiblockJumpSet) :
    IsClassicalAdvectionSolution (fun _ _ _ ↦ 2) (fun _ _ ↦ 0) (Ω ×ˢ I) multiblockExactSol :=
  multiblockExactSol_isClassicalAdvectionSolution_on fun p hp ↦ hreg p.1 hp.1 p.2 hp.2

private lemma not_differentiableAt_multiblock_of_jump {x t : ℝ} (z₀ sgn : ℝ)
    (hz : x - 2 * t = z₀) (hsgn : |sgn| = 1)
    (hpos : (0.3 : ℝ) < if z₀ ≤ -1 then 1 else fivePlateauIC z₀)
    (hzero : ∀ δ : ℝ, 0 < δ → δ < 0.05 →
      (if z₀ + sgn * δ ≤ -1 then (1 : ℝ) else fivePlateauIC (z₀ + sgn * δ)) = 0) :
    ¬ DifferentiableAt ℝ (fun y ↦ multiblockExactSol (y, t)) x := by
  intro hdiff
  have hval : multiblockExactSol (x, t) = if z₀ ≤ -1 then 1 else fivePlateauIC z₀ := by
    rw [multiblockExactSol_eq, hz]
  have hten : Filter.Tendsto (fun y ↦ multiblockExactSol (y, t)) (nhds x)
      (nhds (if z₀ ≤ -1 then 1 else fivePlateauIC z₀)) := by
    have := hdiff.continuousAt.tendsto; rwa [hval] at this
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hten.eventually (Ioi_mem_nhds hpos))
  let ε : ℝ := min (δ / 2) 0.04
  have hε_pos : 0 < ε := lt_min (half_pos hδ) (by norm_num)
  have hdist : dist (x + sgn * ε) x < δ := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_mul, hsgn, one_mul, abs_of_pos hε_pos]
    dsimp only [ε]; linarith [hδ, min_le_left (δ / 2) (0.04 : ℝ)]
  have hgt := hball (y := x + sgn * ε) hdist
  rw [multiblockExactSol_eq, show x + sgn * ε - 2 * t = z₀ + sgn * ε by linarith,
    hzero ε hε_pos (lt_of_le_of_lt (min_le_right _ _) (by norm_num))] at hgt
  norm_num at hgt

private lemma not_diff_plateau_edge {x t : ℝ} (z₀ sgn : ℝ) (hz : x - 2 * t = z₀)
    (hz0 : 0.1 ≤ z₀) (hsgn : |sgn| = 1) (hplat : (0.3 : ℝ) < fivePlateauIC z₀)
    (hzero : ∀ δ : ℝ, 0 < δ → δ < 0.05 → fivePlateauIC (z₀ + sgn * δ) = 0) :
    ¬ DifferentiableAt ℝ (fun y ↦ multiblockExactSol (y, t)) x := by
  refine not_differentiableAt_multiblock_of_jump z₀ sgn hz hsgn
    (by rw [ite_eq_right_iff.mpr (fun h ↦ by linarith)]; exact hplat) fun δ h0 h5 ↦ ?_
  have hsgn_lb : -1 ≤ sgn := (abs_le.mp hsgn.le).1
  have hnotle : ¬ z₀ + sgn * δ ≤ -1 := by nlinarith
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnotle, hzero δ h0 h5]

/-- Discontinuity along the boundary-propagated jump line `x = 2 * t - 1` for `t > 0.5`:
`x ∈ (0, ∞)` and `multiblockExactSol` fails to be differentiable in both `x` and `t`. -/
theorem multiblockExactSol_not_differentiableAt_bc_jump {t : ℝ} (ht : 0.5 < t) :
    0 < 2 * t - 1 ∧
      ¬ DifferentiableAt ℝ (fun y ↦ multiblockExactSol (y, t)) (2 * t - 1) ∧
      ¬ DifferentiableAt ℝ (fun s ↦ multiblockExactSol (2 * t - 1, s)) t := by
  refine ⟨by linarith, ?_, ?_⟩
  · exact not_differentiableAt_multiblock_of_jump (-1) 1 (by ring) (by norm_num) (by norm_num)
      fun δ h0 _ ↦ by
        rw [ite_eq_right_iff.mpr (fun h ↦ by linarith), fivePlateauIC_zero_of_le_zero (by linarith)]
  · intro hdiff
    have hval : multiblockExactSol (2 * t - 1, t) = 1 := by
      rw [multiblockExactSol_eq, ite_eq_left_iff.mpr (fun h ↦ by linarith)]
    have hten : Filter.Tendsto (fun s ↦ multiblockExactSol (2 * t - 1, s)) (nhds t) (nhds 1) := by
      have := hdiff.continuousAt.tendsto; rwa [hval] at this
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      (hten.eventually (Ioi_mem_nhds (by norm_num : (0.5 : ℝ) < 1)))
    let ε : ℝ := min (δ / 2) 0.2
    have hε_pos : 0 < ε := lt_min (half_pos hδ) (by norm_num)
    have hdist : dist (t - ε) t < δ := by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hε_pos]
      dsimp only [ε]; linarith [hδ, min_le_left (δ / 2) (0.2 : ℝ)]
    have hgt := hball (y := t - ε) hdist
    have hle0 : (2 * t - 1) - 2 * (t - ε) ≤ 0 := by have : ε ≤ 0.2 := min_le_right _ _; linarith
    rw [multiblockExactSol_eq, ite_eq_right_iff.mpr (fun h ↦ by linarith),
      fivePlateauIC_zero_of_le_zero hle0] at hgt
    norm_num at hgt

/-- Sharpness witness for `multiblockJumpSet`: at every characteristic jump point
`x - 2 * t ∈ multiblockJumpSet`, `multiblockExactSol` fails to be differentiable in space. -/
theorem multiblockExactSol_not_differentiableAt_of_mem_jumpSet {x t : ℝ}
    (hjump : x - 2 * t ∈ multiblockJumpSet) :
    ¬ DifferentiableAt ℝ (fun y ↦ multiblockExactSol (y, t)) x := by
  simp only [multiblockJumpSet_def, mem_insert_iff, mem_singleton_iff] at hjump
  rcases hjump with h | h | h | h | h | h | h | h | h | h | h <;>
    (first
      | exact not_differentiableAt_multiblock_of_jump (-1) 1 h (by norm_num) (by norm_num)
          fun δ h0 _ ↦ by
            rw [ite_eq_right_iff.mpr (fun h1 ↦ by linarith),
              fivePlateauIC_zero_of_le_zero (by linarith)]
      | refine not_diff_plateau_edge 0.1 (-1) h (by norm_num) (by norm_num)
          (by rw [fivePlateauIC_plateau1 (by norm_num)]; norm_num) ?_
      | refine not_diff_plateau_edge 0.3 1 h (by norm_num) (by norm_num)
          (by rw [fivePlateauIC_plateau1 (by norm_num)]; norm_num) ?_
      | refine not_diff_plateau_edge 0.45 (-1) h (by norm_num) (by norm_num)
          (by rw [fivePlateauIC_plateau2 (by norm_num)]; norm_num) ?_
      | refine not_diff_plateau_edge 0.65 1 h (by norm_num) (by norm_num)
          (by rw [fivePlateauIC_plateau2 (by norm_num)]; norm_num) ?_
      | refine not_diff_plateau_edge 0.8 (-1) h (by norm_num) (by norm_num)
          (by rw [fivePlateauIC_plateau3 (by norm_num)]; norm_num) ?_
      | refine not_diff_plateau_edge 1.0 1 h (by norm_num) (by norm_num)
          (by rw [fivePlateauIC_plateau3 (by norm_num)]; norm_num) ?_
      | refine not_diff_plateau_edge 1.15 (-1) h (by norm_num) (by norm_num)
          (by rw [fivePlateauIC_plateau4 (by norm_num)]; norm_num) ?_
      | refine not_diff_plateau_edge 1.35 1 h (by norm_num) (by norm_num)
          (by rw [fivePlateauIC_plateau4 (by norm_num)]; norm_num) ?_
      | refine not_diff_plateau_edge 1.5 (-1) h (by norm_num) (by norm_num)
          (by rw [fivePlateauIC_plateau5 (by norm_num)]; norm_num) ?_
      | refine not_diff_plateau_edge 1.7 1 h (by norm_num) (by norm_num)
          (by rw [fivePlateauIC_plateau5 (by norm_num)]; norm_num) ?_) <;>
    (intro δ h0 h5; rw [fivePlateauIC_def]
     split_ifs <;> first | rfl | (rw [abs_le] at *; linarith))

/-- Snapshot formula at `t = 0.2` (Figure `\ref{fig:1d_filter}`): for `0 ≤ x`. -/
theorem multiblockExactSol_snapshot_point_two {x : ℝ} (hx : 0 ≤ x) :
    multiblockExactSol (x, 0.2) = fivePlateauIC (x - 0.4) := by
  rw [multiblockExactSol_eq, ite_eq_right_iff.mpr (fun h ↦ by linarith)]; ring_nf

/-- Snapshot formula at `t = 0.5` (Figure `\ref{fig:1d_filter}`): for `0 ≤ x`. -/
theorem multiblockExactSol_snapshot_point_five {x : ℝ} (hx : 0 ≤ x) :
    multiblockExactSol (x, 0.5) = if x = 0 then 1 else fivePlateauIC (x - 1) := by
  rw [multiblockExactSol_eq]
  simp only [show x - 2 * 0.5 ≤ -1 ↔ x = 0 by constructor <;> intro h <;> linarith]; ring_nf

/-- Snapshot formula at `t = 0.8` (Figure `\ref{fig:1d_filter}`). -/
theorem multiblockExactSol_snapshot_point_eight (x : ℝ) :
    multiblockExactSol (x, 0.8) = if x ≤ 0.6 then 1 else fivePlateauIC (x - 1.6) := by
  rw [multiblockExactSol_eq]
  simp only [show x - 2 * 0.8 ≤ -1 ↔ x ≤ 0.6 by constructor <;> intro h <;> linarith]; ring_nf

/-- Snapshot formula at final time `t = 1` on `x ≤ 2`. -/
theorem multiblockExactSol_snapshot_one {x : ℝ} (hx : x ≤ 2) :
    multiblockExactSol (x, 1) = if x ≤ 1 then 1 else 0 := by
  rw [multiblockExactSol_eq]; by_cases h1 : x ≤ 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ by linarith), ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ by linarith), ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
      fivePlateauIC_zero_of_le_zero (by linarith)]

/-- Combined snapshots at `t = 0.2, 0.5, 0.8` on `x ∈ [0, 2]` (Figure `\ref{fig:1d_filter}`). -/
theorem multiblockExactSol_snapshots {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 2) :
    multiblockExactSol (x, 0.2) = fivePlateauIC (x - 0.4) ∧
    multiblockExactSol (x, 0.5) = (if x = 0 then 1 else fivePlateauIC (x - 1)) ∧
    multiblockExactSol (x, 0.8) = (if x ≤ 0.6 then 1 else fivePlateauIC (x - 1.6)) :=
  ⟨multiblockExactSol_snapshot_point_two hx.1, multiblockExactSol_snapshot_point_five hx.1,
    multiblockExactSol_snapshot_point_eight x⟩

end BenchmarkSection42

end Papers.arxiv_2601_20978
