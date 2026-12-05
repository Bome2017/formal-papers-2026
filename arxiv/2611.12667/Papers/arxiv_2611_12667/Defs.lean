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

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Optimization.FirstOrder.ConvexProjection
public import PaperLib.Statistics.Whitening.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Normed.Lp.WithLp

/-!
# Definitions for Stochastic Multilevel Sampling via Coarse-Space Identifiability

Core mathematical definitions and definitional APIs for the quadratic model, linear
least-squares objective, importance-sampled estimators, weighted energy norms, projected
coarse-space quantities, leverage scores, coarse coherence, and projected Armijo line search.

## Main declarations

* `quadObj`, `quadGrad`, `lsqObj`: quadratic and linear least-squares objectives.
* `energySq`, `energyNorm`, `invEnergyNorm`: matrix-weighted inner-product squares and norms,
  with bridges to Euclidean norms of `Matrix.covSqrt` and `Matrix.posDefInvSqrt`.
* `projHessian`, `projGrad`, `exactCoarseStep`, `captureRatio`: projected coarse-space model
  and normalized coarse-decrease capture ratio.
* `sampledObjective`, `sampledMatrix`, `sampledRhs`, `sampledCoarseHessian`, `sampledCoarseGrad`:
  with-replacement importance-sampled finite-sum and least-squares quantities.
* `coarseRow`, `leverageScore`, `coarseCoherence`, `importanceMismatch`: coarse-space row
  vectors, leverage scores, coherence, and importance-sampling mismatch.
* `batchStepScale`, `candidateGrid`, `euclidProj`, `projPath`, `projDisp`, `exactLinearDecrease`,
  `sampledLinearDecrease`, `exactQuadTerm`, `sampledQuadTerm`, `armijoAccepted`:
  projected Armijo line-search quantities.

## Source correspondence

* `stochastic_multilevel_sisc.tex` (`arXiv:2611.12667v1`):
  `eq:finite-sum`, `eq:objective`, `eq:importance-objective`, `eq:sample-scaling`,
  `eq:correction-batch-scale`, `eq:projected-candidate-set`, `eq:projected-search-path`,
  `eq:quadratic-model`, `eq:projected-quantities`, `eq:exact-capture-ratio`,
  `eq:coarse-coherence`, `eq:importance-mismatch`, `eq:projected-displacement`,
  `eq:projected-linesearch-qh`, `eq:implemented-line-search`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2611_12667

open Matrix
open scoped MatrixOrder

section Objectives

/-- Quadratic objective `F(x) = (1 / 2) * ⟪x, H x⟫ - ⟪h, x⟫`. -/
noncomputable def quadObj {ι : Type*} [Fintype ι] (H : Matrix ι ι ℝ) (h x : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x ⬝ᵥ H *ᵥ x) - h ⬝ᵥ x

theorem quadObj_def {ι : Type*} [Fintype ι] (H : Matrix ι ι ℝ) (h x : ι → ℝ) :
    quadObj H h x = (1 / 2 : ℝ) * (x ⬝ᵥ H *ᵥ x) - h ⬝ᵥ x := by
  rfl

/-- Gradient of the quadratic objective `quadObj H h` at `x`, namely `H *ᵥ x - h`. -/
noncomputable def quadGrad {ι : Type*} [Fintype ι] (H : Matrix ι ι ℝ) (h x : ι → ℝ) : ι → ℝ :=
  H *ᵥ x - h

theorem quadGrad_def {ι : Type*} [Fintype ι] (H : Matrix ι ι ℝ) (h x : ι → ℝ) :
    quadGrad H h x = H *ᵥ x - h := by
  rfl

/-- Linear least-squares objective `F(x) = (1 / 2) * ∑ i, (A i ⬝ᵥ x - b i) ^ 2`. -/
noncomputable def lsqObj {ι μ : Type*} [Fintype ι] [Fintype μ] (A : Matrix μ ι ℝ)
    (b : μ → ℝ) (x : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : μ, (A i ⬝ᵥ x - b i) ^ 2

theorem lsqObj_def {ι μ : Type*} [Fintype ι] [Fintype μ] (A : Matrix μ ι ℝ)
    (b : μ → ℝ) (x : ι → ℝ) :
    lsqObj A b x = (1 / 2 : ℝ) * ∑ i : μ, (A i ⬝ᵥ x - b i) ^ 2 := by
  rfl

/-- Equivalence between `lsqObj` and the squared Euclidean norm `(1 / 2) * ‖A x - b‖₂²`. -/
theorem lsqObj_eq_half_norm_sq {ι μ : Type*} [Fintype ι] [Fintype μ] [DecidableEq ι]
    (A : Matrix μ ι ℝ) (b : μ → ℝ) (x : ι → ℝ) :
    lsqObj A b x =
      (1 / 2 : ℝ) * ‖A.toEuclideanLin (WithLp.toLp 2 x) - WithLp.toLp 2 b‖ ^ 2 := by
  rw [lsqObj_def, EuclideanSpace.norm_sq_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]
  rfl

end Objectives

section EnergyNorms

variable {κ : Type*} [Fintype κ]

/-- Weighted quadratic form `u ⬝ᵥ B *ᵥ u`. -/
noncomputable def energySq (B : Matrix κ κ ℝ) (u : κ → ℝ) : ℝ :=
  u ⬝ᵥ B *ᵥ u

theorem energySq_def (B : Matrix κ κ ℝ) (u : κ → ℝ) :
    energySq B u = u ⬝ᵥ B *ᵥ u := by
  rfl

/-- Weighted energy norm `‖u‖_B = √(u ⬝ᵥ B *ᵥ u)`. -/
noncomputable def energyNorm (B : Matrix κ κ ℝ) (u : κ → ℝ) : ℝ :=
  Real.sqrt (energySq B u)

theorem energyNorm_def (B : Matrix κ κ ℝ) (u : κ → ℝ) :
    energyNorm B u = Real.sqrt (energySq B u) := by
  rfl

/-- Inverse-weighted energy norm `‖u‖_{B⁻¹} = √(u ⬝ᵥ B⁻¹ *ᵥ u)`. -/
noncomputable def invEnergyNorm [DecidableEq κ] (B : Matrix κ κ ℝ) (u : κ → ℝ) : ℝ :=
  energyNorm B⁻¹ u

theorem invEnergyNorm_def [DecidableEq κ] (B : Matrix κ κ ℝ) (u : κ → ℝ) :
    invEnergyNorm B u = energyNorm B⁻¹ u := by
  rfl

@[simp]
theorem energySq_zero (B : Matrix κ κ ℝ) : energySq B 0 = 0 := by
  simp [energySq_def]

@[simp]
theorem energyNorm_zero (B : Matrix κ κ ℝ) : energyNorm B 0 = 0 := by
  simp [energyNorm_def]

@[simp]
theorem invEnergyNorm_zero [DecidableEq κ] (B : Matrix κ κ ℝ) : invEnergyNorm B 0 = 0 := by
  simp [invEnergyNorm_def]

theorem energyNorm_nonneg (B : Matrix κ κ ℝ) (u : κ → ℝ) : 0 ≤ energyNorm B u :=
  Real.sqrt_nonneg _

theorem invEnergyNorm_nonneg [DecidableEq κ] (B : Matrix κ κ ℝ) (u : κ → ℝ) :
    0 ≤ invEnergyNorm B u :=
  Real.sqrt_nonneg _

theorem energySq_nonneg_of_posSemidef {B : Matrix κ κ ℝ} (hB : B.PosSemidef) (u : κ → ℝ) :
    0 ≤ energySq B u := by
  rw [energySq_def]
  simpa using hB.re_dotProduct_nonneg u

theorem energyNorm_sq_of_posSemidef {B : Matrix κ κ ℝ} (hB : B.PosSemidef) (u : κ → ℝ) :
    energyNorm B u ^ 2 = energySq B u :=
  Real.sq_sqrt (energySq_nonneg_of_posSemidef hB u)

theorem invEnergyNorm_sq_of_posDef [DecidableEq κ] {B : Matrix κ κ ℝ} (hB : B.PosDef)
    (u : κ → ℝ) :
    invEnergyNorm B u ^ 2 = energySq B⁻¹ u :=
  energyNorm_sq_of_posSemidef hB.inv.posSemidef u

theorem energySq_pos_of_posDef {B : Matrix κ κ ℝ} (hB : B.PosDef) {u : κ → ℝ} (hu : u ≠ 0) :
    0 < energySq B u := by
  rw [energySq_def]
  simpa using hB.re_dotProduct_pos hu

theorem energyNorm_pos_of_posDef {B : Matrix κ κ ℝ} (hB : B.PosDef) {u : κ → ℝ} (hu : u ≠ 0) :
    0 < energyNorm B u :=
  Real.sqrt_pos.mpr (energySq_pos_of_posDef hB hu)

theorem invEnergyNorm_pos_of_posDef [DecidableEq κ] {B : Matrix κ κ ℝ} (hB : B.PosDef)
    {u : κ → ℝ} (hu : u ≠ 0) :
    0 < invEnergyNorm B u :=
  energyNorm_pos_of_posDef hB.inv hu

@[simp]
theorem energyNorm_neg (B : Matrix κ κ ℝ) (u : κ → ℝ) :
    energyNorm B (-u) = energyNorm B u := by
  simp [energyNorm_def, energySq_def, mulVec_neg]

@[simp]
theorem invEnergyNorm_neg [DecidableEq κ] (B : Matrix κ κ ℝ) (u : κ → ℝ) :
    invEnergyNorm B (-u) = invEnergyNorm B u := by
  simp [invEnergyNorm_def]

private lemma dotProduct_mulVec_left_aux (M : Matrix κ κ ℝ) (u w : κ → ℝ) :
    (M *ᵥ u) ⬝ᵥ w = u ⬝ᵥ (Mᵀ *ᵥ w) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- `‖u‖_B` equals the Euclidean norm `‖B^{1/2} u‖₂` for PSD `B`. -/
theorem norm_covSqrt_mulVec_eq_energyNorm [DecidableEq κ] {B : Matrix κ κ ℝ}
    (hB : B.PosSemidef) (u : κ → ℝ) :
    ‖(covSqrt B).toEuclideanLin (WithLp.toLp 2 u)‖ = energyNorm B u := by
  rw [energyNorm_def, energySq_def,
    ← Real.sqrt_sq (norm_nonneg ((covSqrt B).toEuclideanLin (WithLp.toLp 2 u)))]
  congr 1
  rw [← real_inner_self_eq_norm_sq]
  have hsym : (covSqrt B)ᵀ = covSqrt B := (isSymm_covSqrt B).eq
  have h1 : inner ℝ ((covSqrt B).toEuclideanLin (WithLp.toLp 2 u))
      ((covSqrt B).toEuclideanLin (WithLp.toLp 2 u)) =
      ((covSqrt B) *ᵥ u) ⬝ᵥ ((covSqrt B) *ᵥ u) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simp only [star_trivial]
    rfl
  rw [h1, dotProduct_mulVec_left_aux, hsym, Matrix.mulVec_mulVec, hB.covSqrt_mul_self]

/-- `‖u‖_{B⁻¹}` equals the Euclidean norm `‖B^{-1/2} u‖₂` for PD `B`. -/
theorem norm_posDefInvSqrt_mulVec_eq_invEnergyNorm [DecidableEq κ] {B : Matrix κ κ ℝ}
    (hB : B.PosDef) (u : κ → ℝ) :
    ‖(posDefInvSqrt B).toEuclideanLin (WithLp.toLp 2 u)‖ = invEnergyNorm B u := by
  rw [invEnergyNorm_def, hB.posSemidef.posDefInvSqrt_eq_covSqrt_inv]
  exact norm_covSqrt_mulVec_eq_energyNorm hB.inv.posSemidef u

/-- Weighted duality identity `‖B u‖_{B⁻¹} = ‖u‖_B` for PD `B`. -/
theorem invEnergyNorm_mulVec [DecidableEq κ] {B : Matrix κ κ ℝ} (hB : B.PosDef) (u : κ → ℝ) :
    invEnergyNorm B (B *ᵥ u) = energyNorm B u := by
  rw [invEnergyNorm_def, energyNorm_def, energyNorm_def, energySq_def, energySq_def]
  congr 1
  have hsym : Bᵀ = B := hB.isHermitian.eq
  have hinv : B * B⁻¹ = 1 := mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB.det_pos.ne')
  rw [dotProduct_mulVec_left_aux, hsym, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    hinv, Matrix.one_mul]

/-- Weighted duality identity `‖B⁻¹ u‖_B = ‖u‖_{B⁻¹}` for PD `B`. -/
theorem energyNorm_inv_mulVec [DecidableEq κ] {B : Matrix κ κ ℝ} (hB : B.PosDef) (u : κ → ℝ) :
    energyNorm B (B⁻¹ *ᵥ u) = invEnergyNorm B u := by
  rw [invEnergyNorm_def, energyNorm_def, energyNorm_def, energySq_def, energySq_def]
  congr 1
  have hsym : (B⁻¹)ᵀ = B⁻¹ := hB.inv.isHermitian.eq
  have hinv : B⁻¹ * B = 1 := nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB.det_pos.ne')
  rw [dotProduct_mulVec_left_aux, hsym, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    hinv, Matrix.one_mul]

end EnergyNorms

section CoarseModel

/-- Projected Hessian `B = Pᵀ * H * P`. -/
noncomputable def projHessian {ι κ : Type*} [Fintype ι] (P : Matrix ι κ ℝ)
    (H : Matrix ι ι ℝ) : Matrix κ κ ℝ :=
  Pᵀ * H * P

theorem projHessian_def {ι κ : Type*} [Fintype ι] (P : Matrix ι κ ℝ) (H : Matrix ι ι ℝ) :
    projHessian P H = Pᵀ * H * P := by
  rfl

/-- Projected gradient `c = Pᵀ *ᵥ g`. -/
noncomputable def projGrad {ι κ : Type*} [Fintype ι] (P : Matrix ι κ ℝ) (g : ι → ℝ) : κ → ℝ :=
  Pᵀ *ᵥ g

theorem projGrad_def {ι κ : Type*} [Fintype ι] (P : Matrix ι κ ℝ) (g : ι → ℝ) :
    projGrad P g = Pᵀ *ᵥ g := by
  rfl

/-- Exact coarse-space minimizer step `e⋆ = -B⁻¹ *ᵥ c`. -/
noncomputable def exactCoarseStep {κ : Type*} [Fintype κ] [DecidableEq κ] (B : Matrix κ κ ℝ)
    (c : κ → ℝ) : κ → ℝ :=
  -(B⁻¹ *ᵥ c)

theorem exactCoarseStep_def {κ : Type*} [Fintype κ] [DecidableEq κ] (B : Matrix κ κ ℝ)
    (c : κ → ℝ) :
    exactCoarseStep B c = -(B⁻¹ *ᵥ c) := by
  rfl

/-- Normalized coarse-decrease capture ratio
`κ(e; P, x) = (F(x) - F(x + P e)) / ((1 / 2) * ‖c‖_{B⁻¹}^2)`. -/
noncomputable def captureRatio {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (F : (ι → ℝ) → ℝ) (x : ι → ℝ) (P : Matrix ι κ ℝ) (B : Matrix κ κ ℝ)
    (c e : κ → ℝ) : ℝ :=
  (F x - F (x + P *ᵥ e)) / ((1 / 2 : ℝ) * energySq B⁻¹ c)

theorem captureRatio_def {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (F : (ι → ℝ) → ℝ) (x : ι → ℝ) (P : Matrix ι κ ℝ) (B : Matrix κ κ ℝ)
    (c e : κ → ℝ) :
    captureRatio F x P B c e = (F x - F (x + P *ᵥ e)) / ((1 / 2 : ℝ) * energySq B⁻¹ c) := by
  rfl

/-- Coupled normal-equation defect `r_S = (c_S - c) + (B_S - B) e⋆`. -/
noncomputable def coupledDefect {κ : Type*} [Fintype κ] (B B_S : Matrix κ κ ℝ)
    (c c_S e_star : κ → ℝ) : κ → ℝ :=
  (c_S - c) + (B_S - B) *ᵥ e_star

theorem coupledDefect_def {κ : Type*} [Fintype κ] (B B_S : Matrix κ κ ℝ)
    (c c_S e_star : κ → ℝ) :
    coupledDefect B B_S c c_S e_star = (c_S - c) + (B_S - B) *ᵥ e_star := by
  rfl

/-- Sampled-Hessian stability factor `ω_S = ‖B^{1/2} B_S⁻¹ B^{1/2}‖₂`. -/
noncomputable def stabilityFactor {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B B_S : Matrix κ κ ℝ) : ℝ :=
  Matrix.spectralNorm (covSqrt B * B_S⁻¹ * covSqrt B)

theorem stabilityFactor_def {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B B_S : Matrix κ κ ℝ) :
    stabilityFactor B B_S = Matrix.spectralNorm (covSqrt B * B_S⁻¹ * covSqrt B) := by
  rfl

/-- Relative sampled-Hessian error `δ_ℓ(S) = ‖B^{-1/2} (B_S - B) B^{-1/2}‖₂`. -/
noncomputable def relativeHessianError {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B B_S : Matrix κ κ ℝ) : ℝ :=
  Matrix.spectralNorm (posDefInvSqrt B * (B_S - B) * posDefInvSqrt B)

theorem relativeHessianError_def {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B B_S : Matrix κ κ ℝ) :
    relativeHessianError B B_S =
      Matrix.spectralNorm (posDefInvSqrt B * (B_S - B) * posDefInvSqrt B) := by
  rfl

end CoarseModel

section ImportanceSampling

/-- Importance-sampled finite-sum objective
`F̃_{S,p}(x) = (1 / s) * ∑ j : Fin s, f (S j) x / p (S j)`. -/
noncomputable def sampledObjective {ι μ : Type*} {s : ℕ} (f : μ → (ι → ℝ) → ℝ) (p : μ → ℝ)
    (S : Fin s → μ) (x : ι → ℝ) : ℝ :=
  (s : ℝ)⁻¹ * ∑ j : Fin s, f (S j) x / p (S j)

theorem sampledObjective_def {ι μ : Type*} {s : ℕ} (f : μ → (ι → ℝ) → ℝ) (p : μ → ℝ)
    (S : Fin s → μ) (x : ι → ℝ) :
    sampledObjective f p S x = (s : ℝ)⁻¹ * ∑ j : Fin s, f (S j) x / p (S j) := by
  rfl

/-- Row-scaled sampled matrix `(Ã_S)_{j,:} = a_{S j}ᵀ / √(s * p_{S j})`. -/
noncomputable def sampledMatrix {ι μ : Type*} {s : ℕ} (A : Matrix μ ι ℝ) (p : μ → ℝ)
    (S : Fin s → μ) : Matrix (Fin s) ι ℝ :=
  Matrix.of fun j col ↦ A (S j) col / Real.sqrt ((s : ℝ) * p (S j))

theorem sampledMatrix_def {ι μ : Type*} {s : ℕ} (A : Matrix μ ι ℝ) (p : μ → ℝ)
    (S : Fin s → μ) :
    sampledMatrix A p S = Matrix.of fun j col ↦ A (S j) col / Real.sqrt ((s : ℝ) * p (S j)) := by
  rfl

@[simp]
theorem sampledMatrix_apply {ι μ : Type*} {s : ℕ} (A : Matrix μ ι ℝ) (p : μ → ℝ)
    (S : Fin s → μ) (j : Fin s) (col : ι) :
    sampledMatrix A p S j col = A (S j) col / Real.sqrt ((s : ℝ) * p (S j)) := by
  rfl

/-- Scaled sampled observation vector `(b̃_S)_j = b_{S j} / √(s * p_{S j})`. -/
noncomputable def sampledRhs {μ : Type*} {s : ℕ} (b : μ → ℝ) (p : μ → ℝ) (S : Fin s → μ) :
    Fin s → ℝ :=
  fun j ↦ b (S j) / Real.sqrt ((s : ℝ) * p (S j))

theorem sampledRhs_def {μ : Type*} {s : ℕ} (b : μ → ℝ) (p : μ → ℝ) (S : Fin s → μ) :
    sampledRhs b p S = fun j ↦ b (S j) / Real.sqrt ((s : ℝ) * p (S j)) := by
  rfl

@[simp]
theorem sampledRhs_apply {μ : Type*} {s : ℕ} (b : μ → ℝ) (p : μ → ℝ) (S : Fin s → μ)
    (j : Fin s) :
    sampledRhs b p S j = b (S j) / Real.sqrt ((s : ℝ) * p (S j)) := by
  rfl

/-- Coarse row vector `v_i = Pᵀ *ᵥ a_i`. -/
noncomputable def coarseRow {ι κ μ : Type*} [Fintype ι] (P : Matrix ι κ ℝ)
    (A : Matrix μ ι ℝ) (i : μ) : κ → ℝ :=
  Pᵀ *ᵥ A i

theorem coarseRow_def {ι κ μ : Type*} [Fintype ι] (P : Matrix ι κ ℝ) (A : Matrix μ ι ℝ)
    (i : μ) :
    coarseRow P A i = Pᵀ *ᵥ A i := by
  rfl

/-- Unbiased importance-sampled projected Hessian
`B_{S,p} = (1 / s) * ∑ j : Fin s, (p_{S j})⁻¹ • (v_{S j} ⊗ v_{S j})`. -/
noncomputable def sampledCoarseHessian {μ κ : Type*} {s : ℕ} (v : μ → κ → ℝ) (p : μ → ℝ)
    (S : Fin s → μ) : Matrix κ κ ℝ :=
  (s : ℝ)⁻¹ • ∑ j : Fin s, (p (S j))⁻¹ • Matrix.vecMulVec (v (S j)) (v (S j))

theorem sampledCoarseHessian_def {μ κ : Type*} {s : ℕ} (v : μ → κ → ℝ) (p : μ → ℝ)
    (S : Fin s → μ) :
    sampledCoarseHessian v p S =
      (s : ℝ)⁻¹ • ∑ j : Fin s, (p (S j))⁻¹ • Matrix.vecMulVec (v (S j)) (v (S j)) := by
  rfl

/-- Unbiased importance-sampled projected gradient
`c_{S,p}(x) = (1 / s) * ∑ j : Fin s, (p_{S j})⁻¹ • (ξ_{S j}(x) • v_{S j})`. -/
noncomputable def sampledCoarseGrad {μ κ : Type*} {s : ℕ} (v : μ → κ → ℝ) (ξ : μ → ℝ)
    (p : μ → ℝ) (S : Fin s → μ) : κ → ℝ :=
  (s : ℝ)⁻¹ • ∑ j : Fin s, (p (S j))⁻¹ • (ξ (S j) • v (S j))

theorem sampledCoarseGrad_def {μ κ : Type*} {s : ℕ} (v : μ → κ → ℝ) (ξ : μ → ℝ) (p : μ → ℝ)
    (S : Fin s → μ) :
    sampledCoarseGrad v ξ p S =
      (s : ℝ)⁻¹ • ∑ j : Fin s, (p (S j))⁻¹ • (ξ (S j) • v (S j)) := by
  rfl

/-- Coarse leverage score `s_i = v_i ⬝ᵥ B⁻¹ *ᵥ v_i`. -/
noncomputable def leverageScore {μ κ : Type*} [Fintype κ] [DecidableEq κ] (B : Matrix κ κ ℝ)
    (v : μ → κ → ℝ) (i : μ) : ℝ :=
  energySq B⁻¹ (v i)

theorem leverageScore_def {μ κ : Type*} [Fintype κ] [DecidableEq κ] (B : Matrix κ κ ℝ)
    (v : μ → κ → ℝ) (i : μ) :
    leverageScore B v i = energySq B⁻¹ (v i) := by
  rfl

/-- Coarse-space coherence `μ_ℓ = (m / n_ℓ) * max_{i} s_i`. -/
noncomputable def coarseCoherence {μ κ : Type*} [Fintype μ] [Fintype κ] [DecidableEq κ]
    [Nonempty μ] (B : Matrix κ κ ℝ) (v : μ → κ → ℝ) : ℝ :=
  ((Fintype.card μ : ℝ) / (Fintype.card κ : ℝ)) *
    (Finset.univ.sup' Finset.univ_nonempty fun i : μ ↦ leverageScore B v i)

theorem coarseCoherence_def {μ κ : Type*} [Fintype μ] [Fintype κ] [DecidableEq κ]
    [Nonempty μ] (B : Matrix κ κ ℝ) (v : μ → κ → ℝ) :
    coarseCoherence B v = ((Fintype.card μ : ℝ) / (Fintype.card κ : ℝ)) *
      (Finset.univ.sup' Finset.univ_nonempty fun i : μ ↦ leverageScore B v i) := by
  rfl

/-- Coarse importance mismatch `Λ_ℓ(p) = max_i (s_i / p_i)`. -/
noncomputable def importanceMismatch {μ κ : Type*} [Fintype μ] [Fintype κ] [DecidableEq κ]
    [Nonempty μ] (B : Matrix κ κ ℝ) (v : μ → κ → ℝ) (p : μ → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : μ ↦ leverageScore B v i / p i

theorem importanceMismatch_def {μ κ : Type*} [Fintype μ] [Fintype κ] [DecidableEq κ]
    [Nonempty μ] (B : Matrix κ κ ℝ) (v : μ → κ → ℝ) (p : μ → ℝ) :
    importanceMismatch B v p =
      Finset.univ.sup' Finset.univ_nonempty fun i : μ ↦ leverageScore B v i / p i := by
  rfl

end ImportanceSampling

section LineSearch

open PaperLib

/-- Correction-batch step scale `ᾱ_S = max {0, r_S ⬝ᵥ (Ã_S *ᵥ d) / ‖Ã_S *ᵥ d‖₂²}`,
defaulting to `0` when the denominator vanishes. -/
noncomputable def batchStepScale {ι μ : Type*} [Fintype ι] [Fintype μ] (A_S : Matrix μ ι ℝ)
    (r_S : μ → ℝ) (d : ι → ℝ) : ℝ :=
  let v := A_S *ᵥ d
  if v ⬝ᵥ v = 0 then 0 else max 0 ((r_S ⬝ᵥ v) / (v ⬝ᵥ v))

theorem batchStepScale_def {ι μ : Type*} [Fintype ι] [Fintype μ] (A_S : Matrix μ ι ℝ)
    (r_S : μ → ℝ) (d : ι → ℝ) :
    batchStepScale A_S r_S d =
      let v := A_S *ᵥ d
      if v ⬝ᵥ v = 0 then 0 else max 0 ((r_S ⬝ᵥ v) / (v ⬝ᵥ v)) := by
  rfl

/-- Finite backtracking candidate step grid `{0, ᾱ, ᾱ/2, ..., ᾱ/2^J}`. -/
noncomputable def candidateGrid (alpha : ℝ) (J : ℕ) : Finset ℝ :=
  insert 0 ((Finset.range (J + 1)).image fun k ↦ alpha / (2 : ℝ) ^ k)

theorem candidateGrid_def (alpha : ℝ) (J : ℕ) :
    candidateGrid alpha J =
      insert 0 ((Finset.range (J + 1)).image fun k ↦ alpha / (2 : ℝ) ^ k) := by
  rfl

/-- Euclidean convex projection onto `C ⊆ EuclideanSpace ℝ ι`. -/
noncomputable def euclidProj {ι : Type*} [Fintype ι] (C : Set (EuclideanSpace ℝ ι))
    (x : ι → ℝ) : ι → ℝ :=
  (Optimization.convexProj C (WithLp.toLp 2 x)).ofLp

theorem euclidProj_def {ι : Type*} [Fintype ι] (C : Set (EuclideanSpace ℝ ι)) (x : ι → ℝ) :
    euclidProj C x = (Optimization.convexProj C (WithLp.toLp 2 x)).ofLp := by
  rfl

/-- Projected search path `z(β) = Π_C(x + β d)`. -/
noncomputable def projPath {ι : Type*} [Fintype ι] (C : Set (EuclideanSpace ℝ ι))
    (x d : ι → ℝ) (β : ℝ) : ι → ℝ :=
  euclidProj C (x + β • d)

theorem projPath_def {ι : Type*} [Fintype ι] (C : Set (EuclideanSpace ℝ ι)) (x d : ι → ℝ)
    (β : ℝ) :
    projPath C x d β = euclidProj C (x + β • d) := by
  rfl

/-- Projected displacement `s_β = z(β) - x`. -/
noncomputable def projDisp {ι : Type*} [Fintype ι] (C : Set (EuclideanSpace ℝ ι))
    (x d : ι → ℝ) (β : ℝ) : ι → ℝ :=
  projPath C x d β - x

theorem projDisp_def {ι : Type*} [Fintype ι] (C : Set (EuclideanSpace ℝ ι)) (x d : ι → ℝ)
    (β : ℝ) :
    projDisp C x d β = projPath C x d β - x := by
  rfl

/-- Exact linear decrease term `q_β = (b - A x) ⬝ᵥ (A s_β)`. -/
noncomputable def exactLinearDecrease {ι μ : Type*} [Fintype ι] [Fintype μ]
    (A : Matrix μ ι ℝ) (b : μ → ℝ) (x s_β : ι → ℝ) : ℝ :=
  (b - A *ᵥ x) ⬝ᵥ (A *ᵥ s_β)

theorem exactLinearDecrease_def {ι μ : Type*} [Fintype ι] [Fintype μ]
    (A : Matrix μ ι ℝ) (b : μ → ℝ) (x s_β : ι → ℝ) :
    exactLinearDecrease A b x s_β = (b - A *ᵥ x) ⬝ᵥ (A *ᵥ s_β) := by
  rfl

/-- Importance-sampled linear decrease estimator
`q̂_{β,C} = (1 / s_C) * ∑ j, (b_{C j} - a_{C j} ⬝ᵥ x) * (a_{C j} ⬝ᵥ s_β) / p_{C j}`. -/
noncomputable def sampledLinearDecrease {ι μ : Type*} [Fintype ι] {s_C : ℕ}
    (A : Matrix μ ι ℝ) (b : μ → ℝ) (p : μ → ℝ) (C_batch : Fin s_C → μ) (x s_β : ι → ℝ) : ℝ :=
  (s_C : ℝ)⁻¹ * ∑ j : Fin s_C, (b (C_batch j) - A (C_batch j) ⬝ᵥ x) *
    (A (C_batch j) ⬝ᵥ s_β) / p (C_batch j)

theorem sampledLinearDecrease_def {ι μ : Type*} [Fintype ι] {s_C : ℕ}
    (A : Matrix μ ι ℝ) (b : μ → ℝ) (p : μ → ℝ) (C_batch : Fin s_C → μ) (x s_β : ι → ℝ) :
    sampledLinearDecrease A b p C_batch x s_β =
      (s_C : ℝ)⁻¹ * ∑ j : Fin s_C, (b (C_batch j) - A (C_batch j) ⬝ᵥ x) *
        (A (C_batch j) ⬝ᵥ s_β) / p (C_batch j) := by
  rfl

/-- Exact quadratic step term `h_β = ‖A s_β‖₂²`. -/
noncomputable def exactQuadTerm {ι μ : Type*} [Fintype ι] [Fintype μ]
    (A : Matrix μ ι ℝ) (s_β : ι → ℝ) : ℝ :=
  (A *ᵥ s_β) ⬝ᵥ (A *ᵥ s_β)

theorem exactQuadTerm_def {ι μ : Type*} [Fintype ι] [Fintype μ]
    (A : Matrix μ ι ℝ) (s_β : ι → ℝ) :
    exactQuadTerm A s_β = (A *ᵥ s_β) ⬝ᵥ (A *ᵥ s_β) := by
  rfl

/-- Importance-sampled quadratic step estimator
`ĥ_{β,C} = (1 / s_C) * ∑ j, (a_{C j} ⬝ᵥ s_β) ^ 2 / p_{C j}`. -/
noncomputable def sampledQuadTerm {ι μ : Type*} [Fintype ι] {s_C : ℕ}
    (A : Matrix μ ι ℝ) (p : μ → ℝ) (C_batch : Fin s_C → μ) (s_β : ι → ℝ) : ℝ :=
  (s_C : ℝ)⁻¹ * ∑ j : Fin s_C, (A (C_batch j) ⬝ᵥ s_β) ^ 2 / p (C_batch j)

theorem sampledQuadTerm_def {ι μ : Type*} [Fintype ι] {s_C : ℕ}
    (A : Matrix μ ι ℝ) (p : μ → ℝ) (C_batch : Fin s_C → μ) (s_β : ι → ℝ) :
    sampledQuadTerm A p C_batch s_β =
      (s_C : ℝ)⁻¹ * ∑ j : Fin s_C, (A (C_batch j) ⬝ᵥ s_β) ^ 2 / p (C_batch j) := by
  rfl

/-- Projected Armijo acceptance predicate on the line-search batch:
`q̂ > 0 ∧ -q̂ + (1 / 2) * ĥ ≤ -c_armijo * q̂`. -/
def armijoAccepted (c_armijo q_hat h_hat : ℝ) : Prop :=
  0 < q_hat ∧ -q_hat + (1 / 2 : ℝ) * h_hat ≤ -c_armijo * q_hat

theorem armijoAccepted_iff (c_armijo q_hat h_hat : ℝ) :
    armijoAccepted c_armijo q_hat h_hat ↔
      0 < q_hat ∧ -q_hat + (1 / 2 : ℝ) * h_hat ≤ -c_armijo * q_hat := by
  rfl

end LineSearch

end Papers.arxiv_2611_12667
