module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zichao Wendy Di, "Stochastic Multilevel
   Sampling for Inverse Problems via Coarse-Space Identifiability", arXiv:2611.12667 (v1),
   https://arxiv.org/abs/2611.12667v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_12667.Defs

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Probability.Concentration.MatrixChernoff
import Mathlib.Analysis.Normed.Lp.WithLp

/-!
# Exact and Sampled Coarse-Space Decrease Theorems

Formalization of Section 4.1 of `arXiv:2611.12667v1`: least-squares to quadratic reduction,
exact coarse-space decrease (`lem:exact-coarse-decrease`), coupled sampled-to-full transfer
(`thm:coupled-sampled-to-full-transfer`), relative Hessian error equivalence with two-sided
Loewner concentration (`as:concentration`, `eq:relative-hessian-error`), separate-error transfer
(`thm:sampled-to-full-transfer`), and a rank-deficient non-vacuity witness.

## Main declarations

* `lsqObj_eq_quadObj_add`, `quadGrad_lsq`, `posSemidef_transpose_mul_self_matrix`: reduction of
  linear least squares to the positive-semidefinite quadratic model.
* `exact_coarse_decrease`, `captureRatio_eq`, `captureRatio_pos_iff_energyNorm_lt`: exact
  coarse-space decrease and capture ratio characterizations.
* `coupled_sampled_to_full_transfer`, `coupled_captureRatio_ge`: coupled sampled-to-full transfer
  and capture bound.
* `relativeHessianError_le_iff_loewner`, `stabilityFactor_le_of_loewner`,
  `sampled_to_full_transfer`, `sampled_captureRatio_ge`, `coarse_transfer_rank_deficient_witness`:
  Loewner concentration equivalence, separate-error transfer, and rank-deficient witness.

## Source correspondence

* `stochastic_multilevel_sisc.tex` (`arXiv:2611.12667v1`):
  `lem:exact-coarse-decrease`, `thm:coupled-sampled-to-full-transfer`, `as:concentration`,
  `eq:relative-hessian-error`, `thm:sampled-to-full-transfer`.
-/

public section

namespace Papers.arxiv_2611_12667

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

section LeastSquaresReduction

/-- Linear least-squares objective equals the quadratic model with normal matrix `Aᵀ * A` and
right-hand side `Aᵀ *ᵥ b`, up to the constant `(1 / 2) * (b ⬝ᵥ b)`. -/
theorem lsqObj_eq_quadObj_add {ι μ : Type*} [Fintype ι] [Fintype μ] (A : Matrix μ ι ℝ)
    (b : μ → ℝ) (x : ι → ℝ) :
    lsqObj A b x = quadObj (Aᵀ * A) (Aᵀ *ᵥ b) x + (1 / 2 : ℝ) * (b ⬝ᵥ b) := by
  rw [lsqObj_def, quadObj_def]
  have h1 : x ⬝ᵥ (Aᵀ * A) *ᵥ x = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have h2 : (Aᵀ *ᵥ b) ⬝ᵥ x = b ⬝ᵥ (A *ᵥ x) := by
    rw [Matrix.mulVec_transpose, dotProduct_comm, Matrix.dotProduct_mulVec]
    simp only [dotProduct_comm]
  have hsum : ∑ i : μ, (A i ⬝ᵥ x - b i) ^ 2 =
      (A *ᵥ x) ⬝ᵥ (A *ᵥ x) - 2 * (b ⬝ᵥ (A *ᵥ x)) + b ⬝ᵥ b := by
    simp only [dotProduct, Matrix.mulVec]
    calc ∑ i : μ, (∑ j : ι, A i j * x j - b i) ^ 2
        = ∑ i : μ, ((∑ j : ι, A i j * x j) ^ 2 - 2 * (b i * ∑ j : ι, A i j * x j) +
            b i ^ 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ = ∑ i : μ, (∑ j : ι, A i j * x j) * (∑ j : ι, A i j * x j) -
            2 * ∑ i : μ, b i * ∑ j : ι, A i j * x j + ∑ i : μ, b i * b i := by
          simp only [sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [h1, h2, hsum]
  ring

/-- Gradient of the least-squares quadratic model `quadObj (Aᵀ * A) (Aᵀ *ᵥ b)` at `x`. -/
theorem quadGrad_lsq {ι μ : Type*} [Fintype ι] [Fintype μ] (A : Matrix μ ι ℝ) (b : μ → ℝ)
    (x : ι → ℝ) :
    quadGrad (Aᵀ * A) (Aᵀ *ᵥ b) x = Aᵀ *ᵥ (A *ᵥ x - b) := by
  rw [quadGrad_def, Matrix.mulVec_sub, Matrix.mulVec_mulVec]

/-- Normal matrix `Aᵀ * A` is positive semidefinite. -/
theorem posSemidef_transpose_mul_self_matrix {ι μ : Type*} [Finite ι] [Fintype μ]
    (A : Matrix μ ι ℝ) : (Aᵀ * A).PosSemidef := by
  simpa using Matrix.posSemidef_conjTranspose_mul_self A

end LeastSquaresReduction

section ExactCoarseDecrease

private lemma dotProduct_mulVec_of_isSymm {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) (u v : ι → ℝ) :
    u ⬝ᵥ M *ᵥ v = v ⬝ᵥ M *ᵥ u := by
  rw [Matrix.dotProduct_mulVec]
  nth_rw 1 [← hM.eq]
  rw [Matrix.vecMul_transpose, dotProduct_comm]

private lemma invEnergyNorm_sq_eq_neg_dot_exactStep {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : Matrix κ κ ℝ} (hB : B.PosDef) (c : κ → ℝ) :
    invEnergyNorm B c ^ 2 = -(c ⬝ᵥ exactCoarseStep B c) := by
  rw [invEnergyNorm_sq_of_posDef hB, energySq_def, exactCoarseStep_def, dotProduct_neg, neg_neg]

private lemma mulVec_exactCoarseStep {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : Matrix κ κ ℝ} (hB : B.PosDef) (c : κ → ℝ) :
    B *ᵥ exactCoarseStep B c = -c := by
  have hinv : B * B⁻¹ = 1 := mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB.det_pos.ne')
  rw [exactCoarseStep_def, mulVec_neg, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]

/-- Quadratic objective decrease along a coarse correction `P *ᵥ e`. -/
theorem quadObj_sub_add_proj_eq {ι κ : Type*} [Fintype ι] [Fintype κ] {H : Matrix ι ι ℝ}
    (hH : H.IsSymm) (h : ι → ℝ) (x : ι → ℝ) (P : Matrix ι κ ℝ) (e : κ → ℝ) :
    quadObj H h x - quadObj H h (x + P *ᵥ e) =
      -(projGrad P (quadGrad H h x) ⬝ᵥ e) - (1 / 2 : ℝ) * (e ⬝ᵥ projHessian P H *ᵥ e) := by
  rw [quadObj_def, quadObj_def, projGrad_def, quadGrad_def, projHessian_def]
  have hcross1 : x ⬝ᵥ H *ᵥ (P *ᵥ e) = (P *ᵥ e) ⬝ᵥ H *ᵥ x :=
    dotProduct_mulVec_of_isSymm hH x (P *ᵥ e)
  have hcross2 : (P *ᵥ e) ⬝ᵥ (H *ᵥ x - h) = (Pᵀ *ᵥ (H *ᵥ x - h)) ⬝ᵥ e := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hquad : (P *ᵥ e) ⬝ᵥ H *ᵥ (P *ᵥ e) = e ⬝ᵥ (Pᵀ * H * P) *ᵥ e := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      dotProduct_comm, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp only [mulVec_add, dotProduct_add, add_dotProduct]
  rw [hcross1]
  have hpe : (P *ᵥ e) ⬝ᵥ H *ᵥ x - h ⬝ᵥ (P *ᵥ e) = (Pᵀ *ᵥ (H *ᵥ x - h)) ⬝ᵥ e := by
    rw [← hcross2, dotProduct_sub, dotProduct_comm h (P *ᵥ e)]
  rw [hquad]
  linarith [hpe]

/-- Exact coarse-space decrease identity (`lem:exact-coarse-decrease`). -/
theorem exact_coarse_decrease {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {H : Matrix ι ι ℝ} (hH : H.PosSemidef) (h : ι → ℝ) (x : ι → ℝ) (P : Matrix ι κ ℝ)
    (hB : (projHessian P H).PosDef) (e : κ → ℝ) :
    quadObj H h x - quadObj H h (x + P *ᵥ e) =
      (1 / 2 : ℝ) * invEnergyNorm (projHessian P H) (projGrad P (quadGrad H h x)) ^ 2 -
        (1 / 2 : ℝ) * energyNorm (projHessian P H)
          (e - exactCoarseStep (projHessian P H) (projGrad P (quadGrad H h x))) ^ 2 := by
  set B := projHessian P H
  set c := projGrad P (quadGrad H h x)
  set e_star := exactCoarseStep B c
  rw [quadObj_sub_add_proj_eq hH.isHermitian.isSymm h x P e]
  rw [energyNorm_sq_of_posSemidef hB.posSemidef, energySq_def]
  rw [invEnergyNorm_sq_eq_neg_dot_exactStep hB c]
  have hBe : B *ᵥ e_star = -c := mulVec_exactCoarseStep hB c
  have hsym : B.IsSymm := hB.isHermitian.isSymm
  have h1 : e_star ⬝ᵥ B *ᵥ e = e ⬝ᵥ B *ᵥ e_star := dotProduct_mulVec_of_isSymm hsym e_star e
  have h2 : (e - e_star) ⬝ᵥ B *ᵥ (e - e_star) =
      e ⬝ᵥ B *ᵥ e + 2 * (c ⬝ᵥ e) - c ⬝ᵥ e_star := by
    simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, h1, hBe, dotProduct_neg]
    rw [dotProduct_comm e c, dotProduct_comm e_star c]
    ring
  rw [h2]
  ring

/-- The `B`-energy norm of the exact coarse step `e⋆ = -B⁻¹ c` equals `‖c‖_{B⁻¹}`. -/
theorem energyNorm_exactCoarseStep_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : Matrix κ κ ℝ} (hB : B.PosDef) (c : κ → ℝ) :
    energyNorm B (exactCoarseStep B c) = invEnergyNorm B c := by
  rw [exactCoarseStep_def, energyNorm_neg, energyNorm_inv_mulVec hB]

/-- Normalized capture ratio identity (`eq:exact-capture-ratio`). -/
theorem captureRatio_eq {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {H : Matrix ι ι ℝ} (hH : H.PosSemidef) (h : ι → ℝ) (x : ι → ℝ) (P : Matrix ι κ ℝ)
    (hB : (projHessian P H).PosDef) (hc : projGrad P (quadGrad H h x) ≠ 0) (e : κ → ℝ) :
    captureRatio (quadObj H h) x P (projHessian P H) (projGrad P (quadGrad H h x)) e =
      1 - energyNorm (projHessian P H)
        (e - exactCoarseStep (projHessian P H) (projGrad P (quadGrad H h x))) ^ 2 /
        energyNorm (projHessian P H)
          (exactCoarseStep (projHessian P H) (projGrad P (quadGrad H h x))) ^ 2 := by
  rw [captureRatio_def, exact_coarse_decrease hH h x P hB e,
    energyNorm_exactCoarseStep_eq hB (projGrad P (quadGrad H h x)),
    ← invEnergyNorm_sq_of_posDef hB (projGrad P (quadGrad H h x))]
  have hpos : 0 < invEnergyNorm (projHessian P H) (projGrad P (quadGrad H h x)) :=
    invEnergyNorm_pos_of_posDef hB hc
  have hne : invEnergyNorm (projHessian P H) (projGrad P (quadGrad H h x)) ≠ 0 := hpos.ne'
  field_simp

/-- The capture ratio never exceeds `1`. -/
theorem captureRatio_le_one {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {H : Matrix ι ι ℝ} (hH : H.PosSemidef) (h : ι → ℝ) (x : ι → ℝ) (P : Matrix ι κ ℝ)
    (hB : (projHessian P H).PosDef) (e : κ → ℝ) :
    captureRatio (quadObj H h) x P (projHessian P H) (projGrad P (quadGrad H h x)) e ≤ 1 := by
  by_cases hc : projGrad P (quadGrad H h x) = 0
  · rw [captureRatio_def, hc, energySq_zero, mul_zero, div_zero]
    norm_num
  · rw [captureRatio_eq hH h x P hB hc e]
    have hnn : 0 ≤ energyNorm (projHessian P H)
        (e - exactCoarseStep (projHessian P H) (projGrad P (quadGrad H h x))) ^ 2 /
        energyNorm (projHessian P H)
          (exactCoarseStep (projHessian P H) (projGrad P (quadGrad H h x))) ^ 2 := by
      positivity
    linarith

/-- Strict objective decrease holds iff the normalized capture ratio is positive. -/
theorem exact_coarse_descent_iff_captureRatio_pos {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (H : Matrix ι ι ℝ) (h : ι → ℝ) (x : ι → ℝ)
    (P : Matrix ι κ ℝ) (hB : (projHessian P H).PosDef)
    (hc : projGrad P (quadGrad H h x) ≠ 0) (e : κ → ℝ) :
    0 < quadObj H h x - quadObj H h (x + P *ᵥ e) ↔
      0 < captureRatio (quadObj H h) x P (projHessian P H) (projGrad P (quadGrad H h x)) e := by
  rw [captureRatio_def, ← invEnergyNorm_sq_of_posDef hB]
  have hden : 0 < (1 / 2 : ℝ) * invEnergyNorm (projHessian P H)
      (projGrad P (quadGrad H h x)) ^ 2 := by
    have hp : 0 < invEnergyNorm (projHessian P H) (projGrad P (quadGrad H h x)) :=
      invEnergyNorm_pos_of_posDef hB hc
    positivity
  exact (div_pos_iff_of_pos_right hden).symm

/-- The normalized capture ratio is positive iff `‖e - e⋆‖_B < ‖e⋆‖_B`. -/
theorem captureRatio_pos_iff_energyNorm_lt {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {H : Matrix ι ι ℝ} (hH : H.PosSemidef) (h : ι → ℝ) (x : ι → ℝ) (P : Matrix ι κ ℝ)
    (hB : (projHessian P H).PosDef) (hc : projGrad P (quadGrad H h x) ≠ 0) (e : κ → ℝ) :
    0 < captureRatio (quadObj H h) x P (projHessian P H) (projGrad P (quadGrad H h x)) e ↔
      energyNorm (projHessian P H)
        (e - exactCoarseStep (projHessian P H) (projGrad P (quadGrad H h x))) <
        energyNorm (projHessian P H)
          (exactCoarseStep (projHessian P H) (projGrad P (quadGrad H h x))) := by
  set B := projHessian P H
  set c := projGrad P (quadGrad H h x)
  set e_star := exactCoarseStep B c
  rw [captureRatio_eq hH h x P hB hc e, sub_pos]
  have hpos : 0 < energyNorm B e_star := by
    rw [energyNorm_exactCoarseStep_eq hB c]
    exact invEnergyNorm_pos_of_posDef hB hc
  have hsq_pos : 0 < energyNorm B e_star ^ 2 := sq_pos_of_pos hpos
  rw [div_lt_one hsq_pos]
  exact ⟨fun h ↦ lt_of_pow_lt_pow_left₀ 2 hpos.le h,
    fun h ↦ pow_lt_pow_left₀ h (energyNorm_nonneg B _) (by norm_num)⟩

end ExactCoarseDecrease

section CoupledTransfer

private lemma stabilityFactor_nonneg {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B B_S : Matrix κ κ ℝ) : 0 ≤ stabilityFactor B B_S := by
  rw [stabilityFactor_def]
  exact spectralNorm_nonneg _

/-- Exact normal-equation error identity `e_S - e⋆ = -B_S⁻¹ r_S`. -/
theorem sampledCoarseStep_sub_exact {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B B_S : Matrix κ κ ℝ} (hB : B.PosDef) (hBS : B_S.PosDef) (c c_S : κ → ℝ) :
    exactCoarseStep B_S c_S - exactCoarseStep B c =
      -(B_S⁻¹ *ᵥ coupledDefect B B_S c c_S (exactCoarseStep B c)) := by
  set e_star := exactCoarseStep B c
  have hBe : B *ᵥ e_star = -c := mulVec_exactCoarseStep hB c
  have hr : coupledDefect B B_S c c_S e_star = c_S + B_S *ᵥ e_star := by
    rw [coupledDefect_def, sub_mulVec, hBe]
    ext i
    simp [sub_eq_add_neg]
    ring
  have hinv : B_S⁻¹ * B_S = 1 := nonsing_inv_mul B_S (isUnit_iff_ne_zero.mpr hBS.det_pos.ne')
  rw [hr, mulVec_add, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, neg_add,
    ← exactCoarseStep_def, sub_eq_add_neg]

/-- Coupled step error bound `‖e_S - e⋆‖_B ≤ ω_S ‖r_S‖_{B⁻¹}`. -/
theorem energyNorm_sampledCoarseStep_sub_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B B_S : Matrix κ κ ℝ} (hB : B.PosDef) (hBS : B_S.PosDef) (c c_S : κ → ℝ) :
    energyNorm B (exactCoarseStep B_S c_S - exactCoarseStep B c) ≤
      stabilityFactor B B_S *
        invEnergyNorm B (coupledDefect B B_S c c_S (exactCoarseStep B c)) := by
  set r_S := coupledDefect B B_S c c_S (exactCoarseStep B c)
  rw [sampledCoarseStep_sub_exact hB hBS c c_S, energyNorm_neg]
  rw [← norm_covSqrt_mulVec_eq_energyNorm hB.posSemidef,
    ← norm_posDefInvSqrt_mulVec_eq_invEnergyNorm hB r_S, stabilityFactor_def]
  have hfac : covSqrt B * B_S⁻¹ * covSqrt B * posDefInvSqrt B = covSqrt B * B_S⁻¹ := by
    rw [Matrix.mul_assoc, hB.covSqrt_mul_posDefInvSqrt, Matrix.mul_one]
  have heq : (covSqrt B).toEuclideanLin (WithLp.toLp 2 (B_S⁻¹ *ᵥ r_S)) =
      (covSqrt B * B_S⁻¹ * covSqrt B).toEuclideanLin
        ((posDefInvSqrt B).toEuclideanLin (WithLp.toLp 2 r_S)) := by
    ext i
    have hl : ((covSqrt B).toEuclideanLin (WithLp.toLp 2 (B_S⁻¹ *ᵥ r_S))).ofLp i =
        ((covSqrt B * B_S⁻¹) *ᵥ r_S) i := by
      simp [Matrix.mulVec_mulVec]
    have hr : ((covSqrt B * B_S⁻¹ * covSqrt B).toEuclideanLin
        ((posDefInvSqrt B).toEuclideanLin (WithLp.toLp 2 r_S))).ofLp i =
        ((covSqrt B * B_S⁻¹ * covSqrt B * posDefInvSqrt B) *ᵥ r_S) i := by
      simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hl, hr, hfac]
  rw [heq]
  exact norm_toEuclideanLin_le_spectralNorm _ _

/-- Coupled sampled-to-full transfer theorem (`thm:coupled-sampled-to-full-transfer`). -/
theorem coupled_sampled_to_full_transfer {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {H : Matrix ι ι ℝ} (hH : H.PosSemidef) (h : ι → ℝ) (x : ι → ℝ) (P : Matrix ι κ ℝ)
    (hB : (projHessian P H).PosDef) {B_S : Matrix κ κ ℝ} (hBS : B_S.PosDef) (c_S : κ → ℝ) :
    quadObj H h x - quadObj H h (x + P *ᵥ exactCoarseStep B_S c_S) ≥
      (1 / 2 : ℝ) * invEnergyNorm (projHessian P H) (projGrad P (quadGrad H h x)) ^ 2 -
        (1 / 2 : ℝ) * (stabilityFactor (projHessian P H) B_S *
          invEnergyNorm (projHessian P H) (coupledDefect (projHessian P H) B_S
            (projGrad P (quadGrad H h x)) c_S
            (exactCoarseStep (projHessian P H) (projGrad P (quadGrad H h x))))) ^ 2 := by
  set B := projHessian P H
  set c := projGrad P (quadGrad H h x)
  set e_S := exactCoarseStep B_S c_S
  set e_star := exactCoarseStep B c
  set r_S := coupledDefect B B_S c c_S e_star
  rw [exact_coarse_decrease hH h x P hB e_S]
  have hle : energyNorm B (e_S - e_star) ≤ stabilityFactor B B_S * invEnergyNorm B r_S :=
    energyNorm_sampledCoarseStep_sub_le hB hBS c c_S
  have hsq : energyNorm B (e_S - e_star) ^ 2 ≤
      (stabilityFactor B B_S * invEnergyNorm B r_S) ^ 2 :=
    pow_le_pow_left₀ (energyNorm_nonneg B _) hle 2
  linarith

/-- Sufficient descent condition from the coupled transfer bound. -/
theorem coupled_sampled_descent_of_lt {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {H : Matrix ι ι ℝ} (hH : H.PosSemidef) (h : ι → ℝ) (x : ι → ℝ) (P : Matrix ι κ ℝ)
    (hB : (projHessian P H).PosDef) {B_S : Matrix κ κ ℝ} (hBS : B_S.PosDef) (c_S : κ → ℝ)
    (hlt : stabilityFactor (projHessian P H) B_S *
      invEnergyNorm (projHessian P H) (coupledDefect (projHessian P H) B_S
        (projGrad P (quadGrad H h x)) c_S
        (exactCoarseStep (projHessian P H) (projGrad P (quadGrad H h x)))) <
      invEnergyNorm (projHessian P H) (projGrad P (quadGrad H h x))) :
    quadObj H h (x + P *ᵥ exactCoarseStep B_S c_S) < quadObj H h x := by
  have hbd := coupled_sampled_to_full_transfer hH h x P hB hBS c_S
  have hnn : 0 ≤ stabilityFactor (projHessian P H) B_S *
      invEnergyNorm (projHessian P H) (coupledDefect (projHessian P H) B_S
        (projGrad P (quadGrad H h x)) c_S
        (exactCoarseStep (projHessian P H) (projGrad P (quadGrad H h x)))) :=
    mul_nonneg (stabilityFactor_nonneg _ _) (invEnergyNorm_nonneg _ _)
  have hsq : (stabilityFactor (projHessian P H) B_S *
      invEnergyNorm (projHessian P H) (coupledDefect (projHessian P H) B_S
        (projGrad P (quadGrad H h x)) c_S
        (exactCoarseStep (projHessian P H) (projGrad P (quadGrad H h x))))) ^ 2 <
      invEnergyNorm (projHessian P H) (projGrad P (quadGrad H h x)) ^ 2 :=
    pow_lt_pow_left₀ hlt hnn (by norm_num)
  linarith

/-- Normalized capture ratio lower bound (`eq:coupled-capture-bound`). -/
theorem coupled_captureRatio_ge {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {H : Matrix ι ι ℝ} (hH : H.PosSemidef) (h : ι → ℝ) (x : ι → ℝ) (P : Matrix ι κ ℝ)
    (hB : (projHessian P H).PosDef) (hc : projGrad P (quadGrad H h x) ≠ 0)
    {B_S : Matrix κ κ ℝ} (hBS : B_S.PosDef) (c_S : κ → ℝ) :
    captureRatio (quadObj H h) x P (projHessian P H) (projGrad P (quadGrad H h x))
        (exactCoarseStep B_S c_S) ≥
      1 - (stabilityFactor (projHessian P H) B_S *
        invEnergyNorm (projHessian P H) (coupledDefect (projHessian P H) B_S
          (projGrad P (quadGrad H h x)) c_S
          (exactCoarseStep (projHessian P H) (projGrad P (quadGrad H h x)))) /
        invEnergyNorm (projHessian P H) (projGrad P (quadGrad H h x))) ^ 2 := by
  set B := projHessian P H
  set c := projGrad P (quadGrad H h x)
  set r_S := coupledDefect B B_S c c_S (exactCoarseStep B c)
  have hbd := coupled_sampled_to_full_transfer hH h x P hB hBS c_S
  rw [captureRatio_def, ← invEnergyNorm_sq_of_posDef hB c]
  have hpos : 0 < invEnergyNorm B c := invEnergyNorm_pos_of_posDef hB hc
  have hden : 0 < (1 / 2 : ℝ) * invEnergyNorm B c ^ 2 := by positivity
  have hdiv := div_le_div_of_nonneg_right hbd hden.le
  have hne : invEnergyNorm B c ≠ 0 := hpos.ne'
  have hrhs : ((1 / 2 : ℝ) * invEnergyNorm B c ^ 2 -
      (1 / 2 : ℝ) * (stabilityFactor B B_S * invEnergyNorm B r_S) ^ 2) /
      ((1 / 2 : ℝ) * invEnergyNorm B c ^ 2) =
      1 - (stabilityFactor B B_S * invEnergyNorm B r_S / invEnergyNorm B c) ^ 2 := by
    field_simp
  linarith [hdiv, hrhs]

end CoupledTransfer

section LoewnerConcentration

private lemma posSemidef_add_posDef {κ : Type*} {M N : Matrix κ κ ℝ}
    (hM : M.PosSemidef) (hN : N.PosDef) : (M + N).PosDef := by
  refine ⟨hM.isHermitian.add hN.isHermitian, fun x hx ↦ ?_⟩
  have h1 : 0 ≤ x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * M i j * xj := hM.2 x
  have h2 : 0 < x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * N i j * xj := hN.2 hx
  have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (M + N) i j * xj) =
      (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * M i j * xj) +
        (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * N i j * xj) := by
    simp only [Matrix.add_apply, mul_add, add_mul, Finsupp.sum_add]
  rw [hsum]
  linarith

private lemma loewner_conj_iff_covSqrt {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : Matrix κ κ ℝ} (hB : B.PosDef) {M N : Matrix κ κ ℝ} :
    M ≤ N ↔ posDefInvSqrt B * M * posDefInvSqrt B ≤ posDefInvSqrt B * N * posDefInvSqrt B := by
  rw [Matrix.le_iff, Matrix.le_iff]
  have hsub1 : posDefInvSqrt B * N * posDefInvSqrt B - posDefInvSqrt B * M * posDefInvSqrt B =
      (posDefInvSqrt B)ᴴ * (N - M) * posDefInvSqrt B := by
    have hsym : (posDefInvSqrt B)ᴴ = posDefInvSqrt B := hB.posDef_posDefInvSqrt.isHermitian.eq
    rw [hsym, Matrix.mul_sub, Matrix.sub_mul]
  have hsub2 : N - M = (covSqrt B)ᴴ *
      (posDefInvSqrt B * N * posDefInvSqrt B - posDefInvSqrt B * M * posDefInvSqrt B) *
      covSqrt B := by
    have hsym : (covSqrt B)ᴴ = covSqrt B := hB.posDef_covSqrt.isHermitian.eq
    rw [hsym, Matrix.mul_sub, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
    have h1 : covSqrt B * (posDefInvSqrt B * (N * (posDefInvSqrt B * covSqrt B))) = N := by
      rw [← Matrix.mul_assoc (covSqrt B), hB.covSqrt_mul_posDefInvSqrt, Matrix.one_mul,
        hB.posDefInvSqrt_mul_covSqrt, Matrix.mul_one]
    have h2 : covSqrt B * (posDefInvSqrt B * (M * (posDefInvSqrt B * covSqrt B))) = M := by
      rw [← Matrix.mul_assoc (covSqrt B), hB.covSqrt_mul_posDefInvSqrt, Matrix.one_mul,
        hB.posDefInvSqrt_mul_covSqrt, Matrix.mul_one]
    rw [h1, h2]
  constructor
  · intro h
    rw [hsub1]
    exact h.conjTranspose_mul_mul_same _
  · intro h
    rw [hsub2]
    exact h.conjTranspose_mul_mul_same _

private lemma smul_inv_matrix_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : Matrix κ κ ℝ} (hB : B.PosDef) {c : ℝ} (hc : c ≠ 0) :
    (c • B)⁻¹ = c⁻¹ • B⁻¹ := by
  have hinv : (c • B) * (c⁻¹ • B⁻¹) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB.det_pos.ne')]
  exact Matrix.inv_eq_right_inv hinv

/-- Lower Loewner bound `(1 - δ) • B ≤ B_S` with `δ < 1` and `B.PosDef` implies `B_S.PosDef`. -/
theorem posDef_of_loewner_lower {κ : Type*} {B B_S : Matrix κ κ ℝ} {δ : ℝ}
    (hB : B.PosDef) (hδ : δ < 1) (hlo : (1 - δ) • B ≤ B_S) : B_S.PosDef := by
  have hpsd : (B_S - (1 - δ) • B).PosSemidef := Matrix.le_iff.mp hlo
  have hpd : ((1 - δ) • B).PosDef := hB.smul (sub_pos.mpr hδ)
  have heq : B_S = (B_S - (1 - δ) • B) + (1 - δ) • B := by abel
  rw [heq]
  exact posSemidef_add_posDef hpsd hpd

/-- Equivalence between `relativeHessianError B B_S ≤ δ` and the two-sided Loewner
sandwich `(1 - δ) • B ≤ B_S ∧ B_S ≤ (1 + δ) • B`. -/
theorem relativeHessianError_le_iff_loewner {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {B B_S : Matrix κ κ ℝ} (hB : B.PosDef) (hBS : B_S.IsSymm) (δ : ℝ) :
    relativeHessianError B B_S ≤ δ ↔ (1 - δ) • B ≤ B_S ∧ B_S ≤ (1 + δ) • B := by
  set A : Matrix κ κ ℝ := posDefInvSqrt B * B_S * posDefInvSqrt B
  have hA_symm : A.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      hB.isSymm_posDefInvSqrt.eq, hBS.eq, ← Matrix.mul_assoc]
  have hmid : posDefInvSqrt B * B * posDefInvSqrt B = 1 := by
    calc posDefInvSqrt B * B * posDefInvSqrt B
        = posDefInvSqrt B * (covSqrt B * covSqrt B) * posDefInvSqrt B := by
          rw [hB.posSemidef.covSqrt_mul_self]
      _ = (posDefInvSqrt B * covSqrt B) * (covSqrt B * posDefInvSqrt B) := by
          simp only [Matrix.mul_assoc]
      _ = 1 * 1 := by rw [hB.posDefInvSqrt_mul_covSqrt, hB.covSqrt_mul_posDefInvSqrt]
      _ = 1 := Matrix.one_mul 1
  have hsub : posDefInvSqrt B * (B_S - B) * posDefInvSqrt B = A - 1 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hmid]
  have hnorm : relativeHessianError B B_S = ‖A - 1‖ := by
    rw [relativeHessianError_def, hsub, spectralNorm_eq_l2OpNorm]
  rw [hnorm, hA_symm.norm_sub_one_le_iff_loewner δ]
  have hleft : (1 - δ) • (1 : Matrix κ κ ℝ) =
      posDefInvSqrt B * ((1 - δ) • B) * posDefInvSqrt B := by
    rw [Matrix.mul_smul, Matrix.smul_mul, hmid]
  have hright : (1 + δ) • (1 : Matrix κ κ ℝ) =
      posDefInvSqrt B * ((1 + δ) • B) * posDefInvSqrt B := by
    rw [Matrix.mul_smul, Matrix.smul_mul, hmid]
  rw [hleft, hright, ← loewner_conj_iff_covSqrt hB, ← loewner_conj_iff_covSqrt hB]

/-- Lower Loewner bound `(1 - δ) • B ≤ B_S` with `δ < 1` bounds the stability factor
`stabilityFactor B B_S ≤ (1 - δ)⁻¹`. -/
theorem stabilityFactor_le_of_loewner {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B B_S : Matrix κ κ ℝ} {δ : ℝ} (hB : B.PosDef) (hδ : δ < 1)
    (hlo : (1 - δ) • B ≤ B_S) :
    stabilityFactor B B_S ≤ (1 - δ)⁻¹ := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ
  have hpd_lo : ((1 - δ) • B).PosDef := hB.smul h1δ
  have hinv_le : B_S⁻¹ ≤ ((1 - δ) • B)⁻¹ := Matrix.PosDef.inv_le_inv hpd_lo hlo
  rw [smul_inv_matrix_eq hB h1δ.ne'] at hinv_le
  have hBS : B_S.PosDef := posDef_of_loewner_lower hB hδ hlo
  set M : Matrix κ κ ℝ := covSqrt B * B_S⁻¹ * covSqrt B
  have hM_psd : M.PosSemidef := by
    have hsym : (covSqrt B)ᴴ = covSqrt B := hB.posDef_covSqrt.isHermitian.eq
    have hconj : M = (covSqrt B)ᴴ * B_S⁻¹ * covSqrt B := by rw [hsym]
    rw [hconj]
    exact hBS.inv.posSemidef.conjTranspose_mul_mul_same _
  have hconj_id : covSqrt B * B⁻¹ * covSqrt B = 1 := by
    calc covSqrt B * B⁻¹ * covSqrt B
        = covSqrt B * (posDefInvSqrt B * posDefInvSqrt B) * covSqrt B := by
          rw [hB.posDefInvSqrt_mul_self]
      _ = (covSqrt B * posDefInvSqrt B) * (posDefInvSqrt B * covSqrt B) := by
          simp only [Matrix.mul_assoc]
      _ = 1 * 1 := by rw [hB.covSqrt_mul_posDefInvSqrt, hB.posDefInvSqrt_mul_covSqrt]
      _ = 1 := Matrix.one_mul 1
  have hM_le : M ≤ (1 - δ)⁻¹ • (1 : Matrix κ κ ℝ) := by
    have hpsd : ((1 - δ)⁻¹ • B⁻¹ - B_S⁻¹).PosSemidef := Matrix.le_iff.mp hinv_le
    have hsym : (covSqrt B)ᴴ = covSqrt B := hB.posDef_covSqrt.isHermitian.eq
    have hconj : (covSqrt B)ᴴ * ((1 - δ)⁻¹ • B⁻¹ - B_S⁻¹) * covSqrt B =
        (1 - δ)⁻¹ • (1 : Matrix κ κ ℝ) - M := by
      rw [hsym, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hconj_id]
    exact Matrix.le_iff.mpr (hconj ▸ hpsd.conjTranspose_mul_mul_same _)
  rw [stabilityFactor_def, spectralNorm_le_iff (by positivity)]
  intro x
  have hsymM : M.IsHermitian := hM_psd.isHermitian
  have h0_le : (0 : Matrix κ κ ℝ) ≤ M := Matrix.le_iff.mpr (by simpa using hM_psd)
  by_cases hne : IsEmpty κ
  · have hx0 : x = 0 := Subsingleton.elim _ _
    simp [hx0]
  · have : Nonempty κ := not_isEmpty_iff.mp hne
    have hlam : M.lambdaMax ≤ (1 - δ)⁻¹ := (hsymM.lambdaMax_le_iff_le_smul_one _).mpr hM_le
    have hneg_lam : (-M).lambdaMax ≤ (1 - δ)⁻¹ := by
      rw [hsymM.neg.lambdaMax_le_iff_le_smul_one]
      have hpos_sum : (0 : Matrix κ κ ℝ) ≤ (1 - δ)⁻¹ • (1 : Matrix κ κ ℝ) + M :=
        add_nonneg
          (Matrix.le_iff.mpr (by simpa using (Matrix.PosSemidef.one.smul (by positivity))))
          h0_le
      exact Matrix.le_iff.mpr (by simpa [sub_neg_eq_add] using Matrix.le_iff.mp hpos_sum)
    have hnormM : ‖M‖ ≤ (1 - δ)⁻¹ :=
      (hsymM.isSymm.norm_le_iff_lambdaMax_le _).mpr ⟨hlam, hneg_lam⟩
    rw [← spectralNorm_eq_l2OpNorm] at hnormM
    exact (norm_toEuclideanLin_le_spectralNorm M x).trans
      (mul_le_mul_of_nonneg_right hnormM (norm_nonneg x))

/-- Under two-sided Loewner concentration, `‖(B_S - B) u‖_{B⁻¹} ≤ δ ‖u‖_B`. -/
theorem invEnergyNorm_mulVec_sub_le_of_loewner {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B B_S : Matrix κ κ ℝ} {δ : ℝ} (hB : B.PosDef)
    (hlo : (1 - δ) • B ≤ B_S) (hhi : B_S ≤ (1 + δ) • B) (u : κ → ℝ) :
    invEnergyNorm B ((B_S - B) *ᵥ u) ≤ δ * energyNorm B u := by
  by_cases hne : IsEmpty κ
  · have hu : u = 0 := Subsingleton.elim _ _
    simp [hu]
  · have : Nonempty κ := not_isEmpty_iff.mp hne
    have hBS_symm : B_S.IsSymm := by
      have hpsd : (B_S - (1 - δ) • B).PosSemidef := Matrix.le_iff.mp hlo
      have heq : B_S = (B_S - (1 - δ) • B) + (1 - δ) • B := by abel
      rw [heq]
      have h1d : ((1 - δ) • B).IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_smul, hB.isHermitian.isSymm.eq]
      exact hpsd.isHermitian.isSymm.add h1d
    have hrel : relativeHessianError B B_S ≤ δ :=
      (relativeHessianError_le_iff_loewner hB hBS_symm δ).mpr ⟨hlo, hhi⟩
    set E : Matrix κ κ ℝ := posDefInvSqrt B * (B_S - B) * posDefInvSqrt B
    have hfac : E * covSqrt B = posDefInvSqrt B * (B_S - B) := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hB.posDefInvSqrt_mul_covSqrt, Matrix.mul_one]
    rw [← norm_posDefInvSqrt_mulVec_eq_invEnergyNorm hB,
      ← norm_covSqrt_mulVec_eq_energyNorm hB.posSemidef]
    have heq : (posDefInvSqrt B).toEuclideanLin (WithLp.toLp 2 ((B_S - B) *ᵥ u)) =
        E.toEuclideanLin ((covSqrt B).toEuclideanLin (WithLp.toLp 2 u)) := by
      ext i
      have hl : ((posDefInvSqrt B).toEuclideanLin (WithLp.toLp 2 ((B_S - B) *ᵥ u))).ofLp i =
          ((posDefInvSqrt B * (B_S - B)) *ᵥ u) i := by
        simp [Matrix.mulVec_mulVec]
      have hr : (E.toEuclideanLin ((covSqrt B).toEuclideanLin (WithLp.toLp 2 u))).ofLp i =
          ((E * covSqrt B) *ᵥ u) i := by
        simp [Matrix.mulVec_mulVec]
      rw [hl, hr, hfac]
    rw [heq]
    have hle1 : ‖E.toEuclideanLin ((covSqrt B).toEuclideanLin (WithLp.toLp 2 u))‖ ≤
        spectralNorm E * ‖(covSqrt B).toEuclideanLin (WithLp.toLp 2 u)‖ :=
      norm_toEuclideanLin_le_spectralNorm E _
    have hle2 : spectralNorm E ≤ δ := by
      rwa [← relativeHessianError_def]
    exact hle1.trans (mul_le_mul_of_nonneg_right hle2 (norm_nonneg _))

end LoewnerConcentration

section SeparateErrorTransfer

private lemma invEnergyNorm_add_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : Matrix κ κ ℝ} (hB : B.PosDef) (u v : κ → ℝ) :
    invEnergyNorm B (u + v) ≤ invEnergyNorm B u + invEnergyNorm B v := by
  rw [← norm_posDefInvSqrt_mulVec_eq_invEnergyNorm hB,
    ← norm_posDefInvSqrt_mulVec_eq_invEnergyNorm hB,
    ← norm_posDefInvSqrt_mulVec_eq_invEnergyNorm hB]
  have hadd : (WithLp.toLp 2 (u + v) : EuclideanSpace ℝ κ) =
      WithLp.toLp 2 u + WithLp.toLp 2 v := rfl
  rw [hadd, map_add]
  exact norm_add_le _ _

/-- Separate-error sampled-to-full transfer bound (`thm:sampled-to-full-transfer`). -/
theorem sampled_to_full_transfer {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {H : Matrix ι ι ℝ} (hH : H.PosSemidef) (h : ι → ℝ) (x : ι → ℝ) (P : Matrix ι κ ℝ)
    (hB : (projHessian P H).PosDef) {B_S : Matrix κ κ ℝ} {δ ε : ℝ}
    (hδ1 : δ < 1) (hlo : (1 - δ) • projHessian P H ≤ B_S)
    (hhi : B_S ≤ (1 + δ) • projHessian P H) (c_S : κ → ℝ)
    (hcS : invEnergyNorm (projHessian P H) (c_S - projGrad P (quadGrad H h x)) ≤ ε) :
    quadObj H h x - quadObj H h (x + P *ᵥ exactCoarseStep B_S c_S) ≥
      (1 / 2 : ℝ) * invEnergyNorm (projHessian P H) (projGrad P (quadGrad H h x)) ^ 2 -
        (1 / 2 : ℝ) * ((δ / (1 - δ)) *
          invEnergyNorm (projHessian P H) (projGrad P (quadGrad H h x)) +
          ε / (1 - δ)) ^ 2 := by
  set B := projHessian P H
  set c := projGrad P (quadGrad H h x)
  set e_star := exactCoarseStep B c
  set r_S := coupledDefect B B_S c c_S e_star
  have hBS : B_S.PosDef := posDef_of_loewner_lower hB hδ1 hlo
  have hω : stabilityFactor B B_S ≤ (1 - δ)⁻¹ := stabilityFactor_le_of_loewner hB hδ1 hlo
  have hζ : invEnergyNorm B r_S ≤ ε + δ * invEnergyNorm B c := by
    rw [show r_S = (c_S - c) + (B_S - B) *ᵥ e_star from coupledDefect_def B B_S c c_S e_star]
    refine (invEnergyNorm_add_le hB _ _).trans ?_
    have hmul : invEnergyNorm B ((B_S - B) *ᵥ e_star) ≤ δ * energyNorm B e_star :=
      invEnergyNorm_mulVec_sub_le_of_loewner hB hlo hhi e_star
    rw [energyNorm_exactCoarseStep_eq hB c] at hmul
    exact add_le_add hcS hmul
  have hprod : stabilityFactor B B_S * invEnergyNorm B r_S ≤
      (δ / (1 - δ)) * invEnergyNorm B c + ε / (1 - δ) := by
    have h1 : stabilityFactor B B_S * invEnergyNorm B r_S ≤
        (1 - δ)⁻¹ * (ε + δ * invEnergyNorm B c) :=
      mul_le_mul hω hζ (invEnergyNorm_nonneg B r_S) (by positivity)
    have heq : (1 - δ)⁻¹ * (ε + δ * invEnergyNorm B c) =
        (δ / (1 - δ)) * invEnergyNorm B c + ε / (1 - δ) := by ring
    exact h1.trans_eq heq
  have hsq : (stabilityFactor B B_S * invEnergyNorm B r_S) ^ 2 ≤
      ((δ / (1 - δ)) * invEnergyNorm B c + ε / (1 - δ)) ^ 2 :=
    pow_le_pow_left₀
      (mul_nonneg (stabilityFactor_nonneg B B_S) (invEnergyNorm_nonneg B r_S)) hprod 2
  have hcpl := coupled_sampled_to_full_transfer hH h x P hB hBS c_S
  linarith

/-- Normalized capture ratio lower bound from separate-error concentration. -/
theorem sampled_captureRatio_ge {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {H : Matrix ι ι ℝ} (hH : H.PosSemidef) (h : ι → ℝ) (x : ι → ℝ) (P : Matrix ι κ ℝ)
    (hB : (projHessian P H).PosDef) (hc : projGrad P (quadGrad H h x) ≠ 0)
    {B_S : Matrix κ κ ℝ} {δ ε : ℝ} (hδ1 : δ < 1)
    (hlo : (1 - δ) • projHessian P H ≤ B_S) (hhi : B_S ≤ (1 + δ) • projHessian P H)
    (c_S : κ → ℝ)
    (hcS : invEnergyNorm (projHessian P H) (c_S - projGrad P (quadGrad H h x)) ≤ ε) :
    captureRatio (quadObj H h) x P (projHessian P H) (projGrad P (quadGrad H h x))
        (exactCoarseStep B_S c_S) ≥
      1 - (δ / (1 - δ) + ε / ((1 - δ) *
        invEnergyNorm (projHessian P H) (projGrad P (quadGrad H h x)))) ^ 2 := by
  set B := projHessian P H
  set c := projGrad P (quadGrad H h x)
  have hbd := sampled_to_full_transfer hH h x P hB hδ1 hlo hhi c_S hcS
  rw [captureRatio_def, ← invEnergyNorm_sq_of_posDef hB c]
  have hpos : 0 < invEnergyNorm B c := invEnergyNorm_pos_of_posDef hB hc
  have hden : 0 < (1 / 2 : ℝ) * invEnergyNorm B c ^ 2 := by positivity
  have hdiv := div_le_div_of_nonneg_right hbd hden.le
  have hne : invEnergyNorm B c ≠ 0 := hpos.ne'
  have hrhs : ((1 / 2 : ℝ) * invEnergyNorm B c ^ 2 -
      (1 / 2 : ℝ) * ((δ / (1 - δ)) * invEnergyNorm B c + ε / (1 - δ)) ^ 2) /
      ((1 / 2 : ℝ) * invEnergyNorm B c ^ 2) =
      1 - (δ / (1 - δ) + ε / ((1 - δ) * invEnergyNorm B c)) ^ 2 := by
    field_simp
  linarith [hdiv, hrhs]

/-- Exact positivity criterion `2 * δ + ε / ‖c‖_{B⁻¹} < 1` for the separate-error capture
lower bound. -/
theorem sampled_captureRatio_lower_pos_iff {δ ε nrm : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hε : 0 ≤ ε) (hnrm : 0 < nrm) :
    0 < 1 - (δ / (1 - δ) + ε / ((1 - δ) * nrm)) ^ 2 ↔ 2 * δ + ε / nrm < 1 := by
  set q : ℝ := δ / (1 - δ) + ε / ((1 - δ) * nrm)
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hq_nn : 0 ≤ q := by positivity
  have hq_eq : q = (δ + ε / nrm) / (1 - δ) := by
    dsimp [q]
    field_simp
  have h1 : 0 < 1 - q ^ 2 ↔ q < 1 := by
    rw [sub_pos]
    constructor <;> intro h <;> nlinarith
  rw [h1, hq_eq, div_lt_one h1δ]
  constructor <;> intro h <;> linarith

end SeparateErrorTransfer

section NonVacuityWitness

/-- Explicit rank-deficient PSD witness (`H = diag(1, 2, 0)` not PD, `B = Pᵀ H P = diag(1, 2)` PD)
satisfying `as:concentration` with `δ = 1 / 4`, `ε = 1 / 8`, `2 * δ + ε / ‖c‖_{B⁻¹} < 1`,
and strict decrease of the full objective. -/
theorem coarse_transfer_rank_deficient_witness :
    ∃ (H : Matrix (Fin 3) (Fin 3) ℝ) (h x : Fin 3 → ℝ) (P : Matrix (Fin 3) (Fin 2) ℝ)
      (B_S : Matrix (Fin 2) (Fin 2) ℝ) (c_S : Fin 2 → ℝ),
      H.PosSemidef ∧ ¬ H.PosDef ∧ (projHessian P H).PosDef ∧
      (1 - (1 / 4 : ℝ)) • projHessian P H ≤ B_S ∧
      B_S ≤ (1 + (1 / 4 : ℝ)) • projHessian P H ∧
      invEnergyNorm (projHessian P H) (c_S - projGrad P (quadGrad H h x)) ≤ (1 / 8 : ℝ) ∧
      2 * (1 / 4 : ℝ) + (1 / 8 : ℝ) /
        invEnergyNorm (projHessian P H) (projGrad P (quadGrad H h x)) < 1 ∧
      quadObj H h (x + P *ᵥ exactCoarseStep B_S c_S) < quadObj H h x := by
  let H : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, 0]
  let h : Fin 3 → ℝ := ![-2, 0, 0]
  let x : Fin 3 → ℝ := 0
  let P : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0]
  let B_S : Matrix (Fin 2) (Fin 2) ℝ := (5 / 4 : ℝ) • projHessian P H
  let c_S : Fin 2 → ℝ := ![17 / 8, 0]
  have hB_eq : projHessian P H = Matrix.diagonal ![1, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [projHessian_def, H, P, Matrix.mul_apply, Fin.sum_univ_three]
  have hc_eq : projGrad P (quadGrad H h x) = ![2, 0] := by
    ext i
    fin_cases i <;>
      simp [projGrad_def, quadGrad_def, H, h, x, P, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hH_psd : H.PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hB_pd : (projHessian P H).PosDef := by
    rw [hB_eq]
    exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hlo : (1 - (1 / 4 : ℝ)) • projHessian P H ≤ B_S := by
    rw [Matrix.le_iff]
    have heq : B_S - (1 - (1 / 4 : ℝ)) • projHessian P H = (1 / 2 : ℝ) • projHessian P H := by
      dsimp [B_S]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    exact hB_pd.posSemidef.smul (by norm_num)
  have hhi : B_S ≤ (1 + (1 / 4 : ℝ)) • projHessian P H := by
    rw [Matrix.le_iff]
    have heq : (1 + (1 / 4 : ℝ)) • projHessian P H - B_S = 0 := by
      dsimp [B_S]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
      ring
    rw [heq]
    exact Matrix.PosSemidef.zero
  have hBinv : (Matrix.diagonal (![1, 2] : Fin 2 → ℝ))⁻¹ = Matrix.diagonal ![1, 1 / 2] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hcS :
      invEnergyNorm (projHessian P H) (c_S - projGrad P (quadGrad H h x)) ≤ (1 / 8 : ℝ) := by
    rw [hB_eq, hc_eq, invEnergyNorm_def, energyNorm_def, energySq_def, hBinv]
    have hsq : (c_S - ![2, 0]) ⬝ᵥ
        Matrix.diagonal (![1, 1 / 2] : Fin 2 → ℝ) *ᵥ (c_S - ![2, 0]) =
        (1 / 8 : ℝ) ^ 2 := by
      dsimp [c_S]
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]
  have hnrm : invEnergyNorm (projHessian P H) (projGrad P (quadGrad H h x)) = 2 := by
    rw [hB_eq, hc_eq, invEnergyNorm_def, energyNorm_def, energySq_def, hBinv]
    have hsq : (![2, 0] : Fin 2 → ℝ) ⬝ᵥ
        Matrix.diagonal (![1, 1 / 2] : Fin 2 → ℝ) *ᵥ ![2, 0] = 2 ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]
  refine ⟨H, h, x, P, B_S, c_S, hH_psd, ?_, hB_pd, hlo, hhi, hcS, ?_, ?_⟩
  · intro hpd
    have hv : (![0, 0, 1] : Fin 3 → ℝ) ≠ 0 := by
      intro h0
      have := congrFun h0 2
      norm_num at this
    have hpos := hpd.dotProduct_mulVec_pos hv
    simp [H, dotProduct, Matrix.mulVec, Fin.sum_univ_three] at hpos
  · rw [hnrm]
    norm_num
  · have htr := sampled_to_full_transfer hH_psd h x P hB_pd (by norm_num)
      hlo hhi c_S hcS
    rw [hnrm] at htr
    have hpos_rhs : (0 : ℝ) < (1 / 2 : ℝ) * (2 : ℝ) ^ 2 -
        (1 / 2 : ℝ) * ((1 / 4 : ℝ) / (1 - 1 / 4) * 2 + (1 / 8 : ℝ) / (1 - 1 / 4)) ^ 2 := by
      norm_num
    linarith [htr, hpos_rhs]

end NonVacuityWitness

end Papers.arxiv_2611_12667
