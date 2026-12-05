module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibo Li, "Data-informed posterior
   approximation for Bayesian linear inverse problems", arXiv:2605.20770,
   https://arxiv.org/abs/2605.20770. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.LinearAlgebra.Matrix.Woodbury

import PaperLib.Analysis.Matrix.MetricEquivalence
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Bayesian Linear Inverse Problem Posterior and Data-Space Variational Formulation

This module sets up the parameter-space Gaussian posterior distribution `(x_λ, C_λ)` for a
linear observation model `y = Gx + η` with Gaussian prior `N(0, λ⁻¹ S)` and noise
`η ~ N(0, Γ)`, defines the data-space Gram matrix `M = G S Gᵀ`, establishes the Woodbury
primal-dual posterior formulas, and characterizes all minimizers of the data-space Tikhonov
objective as `z_λ + ker(M)`.

## Main declarations

* `Papers.arxiv_2605_20770.dataGram`, `Papers.arxiv_2605_20770.hessianMatrix`,
  `Papers.arxiv_2605_20770.posteriorCov`, `Papers.arxiv_2605_20770.posteriorMean`,
  `Papers.arxiv_2605_20770.paramObjective`, `Papers.arxiv_2605_20770.dataVar`,
  `Papers.arxiv_2605_20770.covUpdate`, `Papers.arxiv_2605_20770.dataNullspace`,
  `Papers.arxiv_2605_20770.dataObjective`: core matrices, posterior moments, parameter-space MAP
  objective, data-space variable, covariance update, data-space nullspace, and regularized
  data-space Tikhonov objective.
* `Papers.arxiv_2605_20770.ker_dataGram_eq_ker_transpose`,
  `Papers.arxiv_2605_20770.ker_hessianMatrix_eq_ker`,
  `Papers.arxiv_2605_20770.rank_dataGram_eq_rank`,
  `Papers.arxiv_2605_20770.rank_hessianMatrix_eq_rank`: nullspace and rank identities for
  `M = G S Gᵀ` and `H = Gᵀ Γ⁻¹ G`.
* `Papers.arxiv_2605_20770.posteriorCov_eq_woodbury`,
  `Papers.arxiv_2605_20770.posteriorMean_eq_dataVar`, `Papers.arxiv_2605_20770.covUpdate_eq`,
  `Papers.arxiv_2605_20770.range_covUpdate_le_range`,
  `Papers.arxiv_2605_20770.orthogonal_range_le_ker_covUpdate`: Woodbury dual representations of
  `C_λ`, `x_λ`, and `Δ`, and localization of `Δ` on `R(S Gᵀ)`.
* `Papers.arxiv_2605_20770.paramObjective_posteriorMean_le`,
  `Papers.arxiv_2605_20770.isMinOn_paramObjective_iff`,
  `Papers.arxiv_2605_20770.dataObjective_dataVar_le`,
  `Papers.arxiv_2605_20770.isMinOn_dataObjective_iff`,
  `Papers.arxiv_2605_20770.mulVec_transpose_eq_posteriorMean_of_sub_mem_nullspace`:
  characterization of unique parameter-space MAP minimizer `x_λ` and all data-space minimizers
  `z_λ + ker(M)`.

## Source correspondence

Corresponds to `arXiv:2605.20770v1`, Sections 1--2:
* Section 1--2 posterior moments, MAP objective, data Gram matrix, and data-space objective:
  `Papers.arxiv_2605_20770.posteriorMean`, `Papers.arxiv_2605_20770.posteriorCov`,
  `Papers.arxiv_2605_20770.paramObjective`, `Papers.arxiv_2605_20770.isMinOn_paramObjective_iff`,
  `Papers.arxiv_2605_20770.dataGram`, `Papers.arxiv_2605_20770.dataObjective`.
* Proposition 2.1: `Papers.arxiv_2605_20770.posteriorMean_eq_dataVar`,
  `Papers.arxiv_2605_20770.posteriorCov_eq_woodbury`.
* Proposition 2.2: `Papers.arxiv_2605_20770.isMinOn_dataObjective_iff`,
  `Papers.arxiv_2605_20770.mulVec_transpose_eq_posteriorMean_of_sub_mem_nullspace`.
* Prior-to-posterior covariance update localization (`Δ` range and nullspace):
  `Papers.arxiv_2605_20770.covUpdate`, `Papers.arxiv_2605_20770.covUpdate_eq`,
  `Papers.arxiv_2605_20770.range_covUpdate_le_range`,
  `Papers.arxiv_2605_20770.orthogonal_range_le_ker_covUpdate`.
-/

@[expose] public section

open scoped ComplexOrder Matrix InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2605_20770

section CoreDefinitions

variable {m n : ℕ}

/-- Data-space Gram matrix `M = G S Gᵀ`, where `G` is the forward matrix and `S` is the prior
covariance matrix. -/
noncomputable def dataGram (G : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  G * S * Gᵀ

/-- Definitional equation for `Papers.arxiv_2605_20770.dataGram`. -/
theorem dataGram_def (G : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    dataGram G S = G * S * Gᵀ := rfl

/-- Gauss--Newton data-misfit Hessian `H = Gᵀ Γ⁻¹ G`. -/
noncomputable def hessianMatrix (G : Matrix (Fin m) (Fin n) ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Gᵀ * Γ⁻¹ * G

/-- Definitional equation for `Papers.arxiv_2605_20770.hessianMatrix`. -/
theorem hessianMatrix_def (G : Matrix (Fin m) (Fin n) ℝ) (Γ : Matrix (Fin m) (Fin m) ℝ) :
    hessianMatrix G Γ = Gᵀ * Γ⁻¹ * G := rfl

/-- Exact posterior covariance `C_λ = (Gᵀ Γ⁻¹ G + λ S⁻¹)⁻¹`. -/
noncomputable def posteriorCov (G : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) (l : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (hessianMatrix G Γ + l • S⁻¹)⁻¹

/-- Definitional equation for `Papers.arxiv_2605_20770.posteriorCov`. -/
theorem posteriorCov_def (G : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) (l : ℝ) :
    posteriorCov G S Γ l = (hessianMatrix G Γ + l • S⁻¹)⁻¹ := rfl

/-- Exact posterior mean `x_λ = C_λ Gᵀ Γ⁻¹ y` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def posteriorMean (G : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) (l : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  (posteriorCov G S Γ l * Gᵀ * Γ⁻¹).toEuclideanLin y

/-- Definitional equation for `Papers.arxiv_2605_20770.posteriorMean`. -/
theorem posteriorMean_def (G : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) (l : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    posteriorMean G S Γ l y = (posteriorCov G S Γ l * Gᵀ * Γ⁻¹).toEuclideanLin y := rfl

/-- Parameter-space Tikhonov MAP objective `‖G x - y‖_{Γ⁻¹}² + λ ‖x‖_{S⁻¹}²`. -/
noncomputable def paramObjective (G : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) (l : ℝ) (y : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Matrix.weightedNorm Γ⁻¹ (G.toEuclideanLin x - y) ^ 2 + l * Matrix.weightedNorm S⁻¹ x ^ 2

/-- Definitional equation for `Papers.arxiv_2605_20770.paramObjective`. -/
theorem paramObjective_def (G : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) (l : ℝ) (y : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    paramObjective G S Γ l y x =
      Matrix.weightedNorm Γ⁻¹ (G.toEuclideanLin x - y) ^ 2 + l * Matrix.weightedNorm S⁻¹ x ^ 2 :=
  rfl

/-- Data-space variable `z_λ = (M + λ Γ)⁻¹ y` on `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def dataVar (G : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) (l : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  (dataGram G S + l • Γ)⁻¹.toEuclideanLin y

/-- Definitional equation for `Papers.arxiv_2605_20770.dataVar`. -/
theorem dataVar_def (G : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) (l : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    dataVar G S Γ l y = (dataGram G S + l • Γ)⁻¹.toEuclideanLin y := rfl

/-- Prior-to-posterior covariance update `Δ = λ⁻¹ S - C_λ`. -/
noncomputable def covUpdate (G : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) (l : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  l⁻¹ • S - posteriorCov G S Γ l

/-- Definitional equation for `Papers.arxiv_2605_20770.covUpdate`. -/
theorem covUpdate_def (G : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) (l : ℝ) :
    covUpdate G S Γ l = l⁻¹ • S - posteriorCov G S Γ l := rfl

/-- Data-space nullspace `ker(M)` in `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def dataNullspace (G : Matrix (Fin m) (Fin n) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
  LinearMap.ker (dataGram G S).toEuclideanLin

/-- Definitional equation for `Papers.arxiv_2605_20770.dataNullspace`. -/
theorem dataNullspace_def (G : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    dataNullspace G S = LinearMap.ker (dataGram G S).toEuclideanLin := rfl

/-- Data-space Tikhonov objective `J(z) = ‖M z - y‖_{Γ⁻¹}² + λ ⟨z, M z⟩`. -/
noncomputable def dataObjective (G : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) (l : ℝ) (y z : EuclideanSpace ℝ (Fin m)) : ℝ :=
  Matrix.weightedNorm Γ⁻¹ ((dataGram G S).toEuclideanLin z - y) ^ 2 +
    l * ⟪z, (dataGram G S).toEuclideanLin z⟫_ℝ

/-- Definitional equation for `Papers.arxiv_2605_20770.dataObjective`. -/
theorem dataObjective_def (G : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) (l : ℝ) (y z : EuclideanSpace ℝ (Fin m)) :
    dataObjective G S Γ l y z =
      Matrix.weightedNorm Γ⁻¹ ((dataGram G S).toEuclideanLin z - y) ^ 2 +
        l * ⟪z, (dataGram G S).toEuclideanLin z⟫_ℝ := rfl

end CoreDefinitions

section PositivityAndRank

variable {m n : ℕ}

private lemma inv_smul_eq_smul_inv_mat {p : ℕ} {c : ℝ} (hc : c ≠ 0)
    (A : Matrix (Fin p) (Fin p) ℝ) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hA : IsUnit A
  · refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)]
  · have hca : ¬ IsUnit (c • A).det := by
      rw [Matrix.det_smul, isUnit_iff_ne_zero, mul_ne_zero_iff]
      intro ⟨_, hdet⟩
      exact hA ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet))
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hca,
      Matrix.nonsing_inv_apply_not_isUnit _ (by rwa [← Matrix.isUnit_iff_isUnit_det]), smul_zero]

private lemma posDef_inner_toEuclideanLin_pos {p : ℕ} {P : Matrix (Fin p) (Fin p) ℝ}
    (hP : P.PosDef) {u : EuclideanSpace ℝ (Fin p)} (hu : u ≠ 0) :
    0 < ⟪u, P.toEuclideanLin u⟫_ℝ := by
  have hdot : 0 < u.ofLp ⬝ᵥ P *ᵥ u.ofLp := by
    simpa only [star_trivial] using
      hP.dotProduct_mulVec_pos (fun h ↦ hu (WithLp.ofLp_injective 2 h))
  simpa only [Matrix.toEuclideanCLM_apply] using
    (Matrix.inner_toEuclideanCLM P u u).symm ▸ hdot

/-- If `S` is positive semidefinite, then `dataGram G S = G S Gᵀ` is positive semidefinite. -/
theorem posSemidef_dataGram (G : Matrix (Fin m) (Fin n) ℝ) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) : (dataGram G S).PosSemidef := by
  rw [dataGram_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hS.mul_mul_conjTranspose_same G

/-- If `Γ` is positive definite, then `hessianMatrix G Γ = Gᵀ Γ⁻¹ G` is positive
semidefinite. -/
theorem posSemidef_hessianMatrix (G : Matrix (Fin m) (Fin n) ℝ)
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef) : (hessianMatrix G Γ).PosSemidef := by
  rw [hessianMatrix_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hΓ.inv.posSemidef.conjTranspose_mul_mul_same G

/-- For positive-definite `S, Γ` and `l > 0`, `Gᵀ Γ⁻¹ G + l • S⁻¹` is positive definite. -/
theorem posDef_posteriorPrecision (G : Matrix (Fin m) (Fin n) ℝ) {S : Matrix (Fin n) (Fin n) ℝ}
    {Γ : Matrix (Fin m) (Fin m) ℝ} {l : ℝ} (hS : S.PosDef) (hΓ : Γ.PosDef) (hl : 0 < l) :
    (hessianMatrix G Γ + l • S⁻¹).PosDef := by
  rw [add_comm]
  exact (hS.inv.smul hl).add_posSemidef (posSemidef_hessianMatrix G hΓ)

/-- For positive-definite `S, Γ` and `l > 0`, the posterior covariance `C_λ` is positive
definite. -/
theorem posDef_posteriorCov (G : Matrix (Fin m) (Fin n) ℝ) {S : Matrix (Fin n) (Fin n) ℝ}
    {Γ : Matrix (Fin m) (Fin m) ℝ} {l : ℝ} (hS : S.PosDef) (hΓ : Γ.PosDef) (hl : 0 < l) :
    (posteriorCov G S Γ l).PosDef := by
  rw [posteriorCov_def]
  exact (posDef_posteriorPrecision G hS hΓ hl).inv

/-- For positive-semidefinite `S`, positive-definite `Γ`, and `l > 0`, the data-space shifted
Gram matrix `M + l • Γ` is positive definite. -/
theorem posDef_dataGram_add_smul (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ} {l : ℝ}
    (hS : S.PosSemidef) (hΓ : Γ.PosDef) (hl : 0 < l) : (dataGram G S + l • Γ).PosDef := by
  rw [add_comm]
  exact (hΓ.smul hl).add_posSemidef (posSemidef_dataGram G hS)

/-- For positive-semidefinite `S`, positive-definite `Γ`, and `l > 0`, the marginal noise-plus-Gram
matrix `Γ + l⁻¹ • M` is positive definite. -/
theorem posDef_noise_add_inv_smul_dataGram (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ} {l : ℝ}
    (hS : S.PosSemidef) (hΓ : Γ.PosDef) (hl : 0 < l) :
    (Γ + l⁻¹ • dataGram G S).PosDef :=
  hΓ.add_posSemidef ((posSemidef_dataGram G hS).smul (inv_nonneg.mpr hl.le))

@[simp, grind =]
theorem mem_dataNullspace_iff (G : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin m)) :
    z ∈ dataNullspace G S ↔ (dataGram G S).toEuclideanLin z = 0 := by
  rw [dataNullspace_def, LinearMap.mem_ker]

/-- Equivalence between `z ∈ ker(M)`, `zᵀ M z = 0`, and `M z = 0` for positive-semidefinite `S`. -/
theorem mem_dataNullspace_iff_inner_eq_zero (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (z : EuclideanSpace ℝ (Fin m)) :
    z ∈ dataNullspace G S ↔ ⟪z, (dataGram G S).toEuclideanLin z⟫_ℝ = 0 := by
  have hM : (dataGram G S).PosSemidef := posSemidef_dataGram G hS
  rw [mem_dataNullspace_iff]
  refine ⟨fun hz ↦ by rw [hz, inner_zero_right], fun hzero ↦ ?_⟩
  have hquad : ∀ c t : ℝ, ∀ w : EuclideanSpace ℝ (Fin m),
      c ^ 2 * ⟪z, (dataGram G S).toEuclideanLin z⟫_ℝ +
        2 * c * t * ⟪(dataGram G S).toEuclideanLin z, w⟫_ℝ +
        t ^ 2 * ⟪w, (dataGram G S).toEuclideanLin w⟫_ℝ ≥ 0 := by
    intro c t w
    have hexp := Matrix.weightedNorm_add_sq_of_posSemidef hM (c • z) (t • w)
    rw [Matrix.weightedNorm_sq_of_posSemidef hM, Matrix.weightedNorm_sq_of_posSemidef hM,
      Matrix.weightedNorm_sq_of_posSemidef hM] at hexp
    simp only [map_smul, inner_smul_left, inner_smul_right, conj_trivial] at hexp
    have hnn : 0 ≤ Matrix.weightedNorm (dataGram G S) (c • z + t • w) ^ 2 := sq_nonneg _
    rw [Matrix.weightedNorm_sq_of_posSemidef hM] at hnn
    linarith
  apply ext_inner_right ℝ
  intro w
  by_contra hne
  simp only [inner_zero_left] at hne
  set b := ⟪(dataGram G S).toEuclideanLin z, w⟫_ℝ
  have ha : 0 ≤ ⟪w, (dataGram G S).toEuclideanLin w⟫_ℝ := by
    rw [← Matrix.weightedNorm_sq_of_posSemidef hM]
    exact sq_nonneg _
  set a := ⟪w, (dataGram G S).toEuclideanLin w⟫_ℝ
  have hlin := hquad (-(a + 1)) b w
  rw [hzero, mul_zero, zero_add] at hlin
  nlinarith [sq_pos_iff.mpr hne]

/-- For positive-definite `S`, `z ∈ ker(M)` holds if and only if `Gᵀ z = 0`. -/
theorem mem_dataNullspace_iff_transpose (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (z : EuclideanSpace ℝ (Fin m)) :
    z ∈ dataNullspace G S ↔ Gᵀ.toEuclideanLin z = 0 := by
  rw [mem_dataNullspace_iff]
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · have hq : ⟪Gᵀ.toEuclideanLin z, S.toEuclideanLin (Gᵀ.toEuclideanLin z)⟫_ℝ = 0 := by
      have hid := Matrix.inner_toEuclideanLin_toEuclideanLin Gᵀ S z
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] at hid
      rw [hid, ← dataGram_def, hz, inner_zero_right]
    by_contra hne
    linarith [posDef_inner_toEuclideanLin_pos hS hne]
  · rw [dataGram_def, Matrix.mul_toEuclideanLin_apply, Matrix.mul_toEuclideanLin_apply,
      hz, map_zero, map_zero]

/-- Nullspace equality `ker(M) = ker(Gᵀ)` for positive-definite `S`. -/
theorem ker_dataGram_eq_ker_transpose (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    LinearMap.ker (dataGram G S).toEuclideanLin = LinearMap.ker Gᵀ.toEuclideanLin := by
  ext z
  rw [LinearMap.mem_ker, LinearMap.mem_ker, ← mem_dataNullspace_iff G S z,
    mem_dataNullspace_iff_transpose G hS z]

/-- Nullspace equality `ker(H) = ker(G)` for positive-definite `Γ`. -/
theorem ker_hessianMatrix_eq_ker (G : Matrix (Fin m) (Fin n) ℝ)
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef) :
    LinearMap.ker (hessianMatrix G Γ).toEuclideanLin = LinearMap.ker G.toEuclideanLin := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hq : ⟪G.toEuclideanLin x, Γ⁻¹.toEuclideanLin (G.toEuclideanLin x)⟫_ℝ = 0 := by
      have hid := Matrix.inner_toEuclideanLin_toEuclideanLin G Γ⁻¹ x
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, ← hessianMatrix_def] at hid
      rw [hid, hx, inner_zero_right]
    by_contra hne
    linarith [posDef_inner_toEuclideanLin_pos hΓ.inv hne]
  · rw [hessianMatrix_def, Matrix.mul_toEuclideanLin_apply, Matrix.mul_toEuclideanLin_apply,
      hx, map_zero, map_zero]

/-- Rank identity `rank(M) = rank(G)` for positive-definite `S`. -/
theorem rank_dataGram_eq_rank (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) : (dataGram G S).rank = G.rank := by
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin, ← Matrix.rank_transpose,
    Matrix.rank_eq_finrank_range_toEuclideanLin]
  have hM := (dataGram G S).toEuclideanLin.finrank_range_add_finrank_ker
  have hG := Gᵀ.toEuclideanLin.finrank_range_add_finrank_ker
  rw [ker_dataGram_eq_ker_transpose G hS] at hM
  linarith

/-- Rank identity `rank(H) = rank(G)` for positive-definite `Γ`. -/
theorem rank_hessianMatrix_eq_rank (G : Matrix (Fin m) (Fin n) ℝ)
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef) : (hessianMatrix G Γ).rank = G.rank := by
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin, Matrix.rank_eq_finrank_range_toEuclideanLin]
  have hH := (hessianMatrix G Γ).toEuclideanLin.finrank_range_add_finrank_ker
  have hG := G.toEuclideanLin.finrank_range_add_finrank_ker
  rw [ker_hessianMatrix_eq_ker G hΓ] at hH
  linarith

end PositivityAndRank

section DualRepresentations

variable {m n : ℕ}

/-- **Woodbury dual covariance representation**: for positive-definite `S, Γ` and `l > 0`,
`C_λ = λ⁻¹ S - λ⁻² S Gᵀ (Γ + λ⁻¹ M)⁻¹ G S`. -/
theorem posteriorCov_eq_woodbury (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ} {l : ℝ}
    (hS : S.PosDef) (hΓ : Γ.PosDef) (hl : 0 < l) :
    posteriorCov G S Γ l =
      l⁻¹ • S - (l ^ 2)⁻¹ • (S * Gᵀ * (Γ + l⁻¹ • dataGram G S)⁻¹ * G * S) := by
  have hP : (l • S⁻¹).PosDef := hS.inv.smul hl
  have hQ : Γ⁻¹.PosDef := hΓ.inv
  have hPinv : (l • S⁻¹)⁻¹ = l⁻¹ • S := by
    rw [inv_smul_eq_smul_inv_mat hl.ne',
      Matrix.nonsing_inv_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit)]
  have hQinv : (Γ⁻¹)⁻¹ = Γ :=
    Matrix.nonsing_inv_nonsing_inv Γ ((Matrix.isUnit_iff_isUnit_det Γ).mp hΓ.isUnit)
  have hW := Matrix.PosDef.woodbury_inv_eq_sub hP hQ G
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, hPinv, hQinv] at hW
  have hcomm : hessianMatrix G Γ + l • S⁻¹ = l • S⁻¹ + Gᵀ * Γ⁻¹ * G := by
    rw [hessianMatrix_def, add_comm]
  rw [posteriorCov_def, hcomm, hW, dataGram_def]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  have hsq : l⁻¹ * l⁻¹ = (l ^ 2)⁻¹ := by ring
  rw [hsq]

/-- **Woodbury dual mean representation**: for positive-definite `S, Γ` and `l > 0`,
`x_λ = S Gᵀ (M + l Γ)⁻¹ y = S Gᵀ z_λ`. -/
theorem posteriorMean_eq_dataVar (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ} {l : ℝ}
    (hS : S.PosDef) (hΓ : Γ.PosDef) (hl : 0 < l) (y : EuclideanSpace ℝ (Fin m)) :
    posteriorMean G S Γ l y = (S * Gᵀ).toEuclideanLin (dataVar G S Γ l y) := by
  rw [posteriorMean_def, dataVar_def, ← Matrix.mul_toEuclideanLin_apply]
  refine LinearMap.congr_fun (congrArg Matrix.toEuclideanLin ?_) y
  set A := dataGram G S + l • Γ
  have hA : A.PosDef := posDef_dataGram_add_smul G hS.posSemidef hΓ hl
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hΓ_det : IsUnit Γ.det := (Matrix.isUnit_iff_isUnit_det Γ).mp hΓ.isUnit
  have hscale : Γ + l⁻¹ • dataGram G S = l⁻¹ • A := by
    simp only [A, smul_add, smul_smul, inv_mul_cancel₀ hl.ne', one_smul, add_comm]
  have hinv_scale : (Γ + l⁻¹ • dataGram G S)⁻¹ = l • A⁻¹ := by
    rw [hscale, inv_smul_eq_smul_inv_mat (inv_ne_zero hl.ne'), inv_inv]
  have hdiff : A⁻¹ * (A - dataGram G S) = l • (A⁻¹ * Γ) := by
    have hsub : A - dataGram G S = l • Γ := by simp [A]
    rw [hsub, Matrix.mul_smul]
  have hmid :
      l⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) -
          (l ^ 2)⁻¹ • ((Γ + l⁻¹ • dataGram G S)⁻¹ * dataGram G S) =
        A⁻¹ * Γ := by
    rw [hinv_scale, Matrix.smul_mul, smul_smul]
    have hl2 : (l ^ 2)⁻¹ * l = l⁻¹ := by field_simp [hl.ne']
    rw [hl2, ← smul_sub, show (1 : Matrix (Fin m) (Fin m) ℝ) - A⁻¹ * dataGram G S =
        A⁻¹ * (A - dataGram G S) by
      rw [Matrix.mul_sub, Matrix.nonsing_inv_mul A hA_det], hdiff, smul_smul,
      inv_mul_cancel₀ hl.ne', one_smul]
  rw [posteriorCov_eq_woodbury G hS hΓ hl]
  calc
    (l⁻¹ • S - (l ^ 2)⁻¹ • (S * Gᵀ * (Γ + l⁻¹ • dataGram G S)⁻¹ * G * S)) * Gᵀ * Γ⁻¹
        = (S * Gᵀ * (l⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) -
            (l ^ 2)⁻¹ • ((Γ + l⁻¹ • dataGram G S)⁻¹ * dataGram G S))) * Γ⁻¹ := by
          rw [dataGram_def]
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul,
            Matrix.mul_smul, Matrix.mul_assoc]
    _ = S * Gᵀ * (A⁻¹ * Γ) * Γ⁻¹ := by rw [hmid]
    _ = S * Gᵀ * A⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
            Matrix.mul_nonsing_inv Γ hΓ_det, Matrix.mul_one, Matrix.mul_assoc]

/-- Exact formula for the prior-to-posterior covariance update `Δ = λ⁻¹ S - C_λ`. -/
theorem covUpdate_eq (G : Matrix (Fin m) (Fin n) ℝ) {S : Matrix (Fin n) (Fin n) ℝ}
    {Γ : Matrix (Fin m) (Fin m) ℝ} {l : ℝ} (hS : S.PosDef) (hΓ : Γ.PosDef) (hl : 0 < l) :
    covUpdate G S Γ l =
      (l ^ 2)⁻¹ • (S * Gᵀ * (Γ + l⁻¹ • dataGram G S)⁻¹ * G * S) := by
  rw [covUpdate_def, posteriorCov_eq_woodbury G hS hΓ hl, sub_sub_cancel]

/-- The prior-to-posterior covariance update `Δ` is positive semidefinite for `S, Γ ≻ 0` and
`l > 0`. -/
theorem posSemidef_covUpdate (G : Matrix (Fin m) (Fin n) ℝ) {S : Matrix (Fin n) (Fin n) ℝ}
    {Γ : Matrix (Fin m) (Fin m) ℝ} {l : ℝ} (hS : S.PosDef) (hΓ : Γ.PosDef) (hl : 0 < l) :
    (covUpdate G S Γ l).PosSemidef := by
  rw [covUpdate_eq G hS hΓ hl]
  have hinner := (posDef_noise_add_inv_smul_dataGram G hS.posSemidef hΓ hl).inv.posSemidef
  have hsymS : Sᵀ = S := (Matrix.isHermitian_iff_isSymm.mp hS.isHermitian).eq
  have hcong :
      S * Gᵀ * (Γ + l⁻¹ • dataGram G S)⁻¹ * G * S =
        (S * Gᵀ) * (Γ + l⁻¹ • dataGram G S)⁻¹ * (S * Gᵀ)ᴴ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose, hsymS]
    simp only [Matrix.mul_assoc]
  rw [hcong]
  exact (hinner.mul_mul_conjTranspose_same (S * Gᵀ)).smul (inv_nonneg.mpr (sq_nonneg l))

/-- Range localization of the prior-to-posterior covariance update: `R(Δ) ⊆ R(S Gᵀ)`. -/
theorem range_covUpdate_le_range (G : Matrix (Fin m) (Fin n) ℝ) {S : Matrix (Fin n) (Fin n) ℝ}
    {Γ : Matrix (Fin m) (Fin m) ℝ} {l : ℝ} (hS : S.PosDef) (hΓ : Γ.PosDef) (hl : 0 < l) :
    LinearMap.range (covUpdate G S Γ l).toEuclideanLin ≤
      LinearMap.range (S * Gᵀ).toEuclideanLin := by
  rintro _ ⟨x, rfl⟩
  have hmat :
      (l ^ 2)⁻¹ • (S * Gᵀ * (Γ + l⁻¹ • dataGram G S)⁻¹ * G * S) =
        (S * Gᵀ) * ((l ^ 2)⁻¹ • ((Γ + l⁻¹ • dataGram G S)⁻¹ * G * S)) := by
    rw [Matrix.mul_smul]
    simp only [Matrix.mul_assoc]
  rw [covUpdate_eq G hS hΓ hl, hmat, Matrix.mul_toEuclideanLin_apply]
  exact ⟨_, rfl⟩

/-- Nullspace localization of the prior-to-posterior covariance update: `R(S Gᵀ)ᗮ ⊆ ker(Δ)`. -/
theorem orthogonal_range_le_ker_covUpdate (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ} {l : ℝ}
    (hS : S.PosDef) (hΓ : Γ.PosDef) (hl : 0 < l) :
    (LinearMap.range (S * Gᵀ).toEuclideanLin)ᗮ ≤
      LinearMap.ker (covUpdate G S Γ l).toEuclideanLin := by
  intro v hv
  rw [LinearMap.mem_ker]
  refine ext_inner_right ℝ fun u ↦ ?_
  rw [inner_zero_left, real_inner_comm,
    Matrix.inner_toEuclideanLin_comm (posSemidef_covUpdate G hS hΓ hl).isHermitian]
  exact hv ((covUpdate G S Γ l).toEuclideanLin u)
    (range_covUpdate_le_range G hS hΓ hl ⟨u, rfl⟩)

end DualRepresentations

section VariationalCharacterization

variable {m n : ℕ}

private lemma dataVar_eq_cancel (G : Matrix (Fin m) (Fin n) ℝ) {S : Matrix (Fin n) (Fin n) ℝ}
    {Γ : Matrix (Fin m) (Fin m) ℝ} {l : ℝ} (hS : S.PosSemidef) (hΓ : Γ.PosDef) (hl : 0 < l)
    (y : EuclideanSpace ℝ (Fin m)) :
    (dataGram G S).toEuclideanLin (dataVar G S Γ l y) - y =
      -(l • Γ.toEuclideanLin (dataVar G S Γ l y)) := by
  have hA := posDef_dataGram_add_smul G hS hΓ hl
  have hAdet : IsUnit (dataGram G S + l • Γ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit
  have hid :
      (dataGram G S + l • Γ).toEuclideanLin (dataVar G S Γ l y) = y := by
    rw [dataVar_def, ← Matrix.mul_toEuclideanLin_apply, Matrix.mul_nonsing_inv _ hAdet]
    simp [Matrix.toEuclideanLin]
  rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply] at hid
  conv_lhs => rhs; rw [← hid]
  abel

/-- Exact quadratic expansion of `J(z) - J(z_λ)` around `z_λ = (M + λ Γ)⁻¹ y`. -/
theorem dataObjective_sub_dataVar (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ} {l : ℝ}
    (hS : S.PosSemidef) (hΓ : Γ.PosDef) (hl : 0 < l)
    (y z : EuclideanSpace ℝ (Fin m)) :
    dataObjective G S Γ l y z - dataObjective G S Γ l y (dataVar G S Γ l y) =
      Matrix.weightedNorm Γ⁻¹ ((dataGram G S).toEuclideanLin (z - dataVar G S Γ l y)) ^ 2 +
        l * ⟪z - dataVar G S Γ l y,
          (dataGram G S).toEuclideanLin (z - dataVar G S Γ l y)⟫_ℝ := by
  set z0 := dataVar G S Γ l y
  set M := dataGram G S
  have hM : M.PosSemidef := posSemidef_dataGram G hS
  have hres : M.toEuclideanLin z0 - y = -(l • Γ.toEuclideanLin z0) :=
    dataVar_eq_cancel G hS hΓ hl y
  have hΓdet : IsUnit Γ.det := (Matrix.isUnit_iff_isUnit_det Γ).mp hΓ.isUnit
  have hMzz : M.toEuclideanLin z - y = M.toEuclideanLin (z - z0) + (M.toEuclideanLin z0 - y) := by
    rw [map_sub]; abel
  have hcross1 :
      ⟪Γ⁻¹.toEuclideanLin (M.toEuclideanLin z0 - y), M.toEuclideanLin (z - z0)⟫_ℝ =
        -(l * ⟪z0, M.toEuclideanLin (z - z0)⟫_ℝ) := by
    rw [hres, map_neg, map_smul, inner_neg_left, inner_smul_left,
      ← Matrix.mul_toEuclideanLin_apply, Matrix.nonsing_inv_mul Γ hΓdet]
    simp [Matrix.toEuclideanLin]
  have hcross2 :
      2 * ⟪Γ⁻¹.toEuclideanLin (M.toEuclideanLin z0 - y), M.toEuclideanLin (z - z0)⟫_ℝ +
        l * (⟪z - z0, M.toEuclideanLin z0⟫_ℝ + ⟪z0, M.toEuclideanLin (z - z0)⟫_ℝ) = 0 := by
    rw [hcross1, Matrix.inner_toEuclideanLin_comm hM.isHermitian (z - z0) z0,
      real_inner_comm (M.toEuclideanLin (z - z0)) z0]
    ring
  have hquad1 := Matrix.weightedNorm_add_sq_of_posSemidef hΓ.inv.posSemidef
    (M.toEuclideanLin (z - z0)) (M.toEuclideanLin z0 - y)
  have hflip :
      ⟪Γ⁻¹.toEuclideanLin (M.toEuclideanLin (z - z0)), M.toEuclideanLin z0 - y⟫_ℝ =
        ⟪Γ⁻¹.toEuclideanLin (M.toEuclideanLin z0 - y), M.toEuclideanLin (z - z0)⟫_ℝ := by
    rw [← Matrix.inner_toEuclideanLin_comm hΓ.inv.isHermitian, real_inner_comm]
  rw [← hMzz, hflip] at hquad1
  have hsplit : z = (z - z0) + z0 := by abel
  have hquad2 :
      ⟪z, M.toEuclideanLin z⟫_ℝ =
        ⟪z - z0, M.toEuclideanLin (z - z0)⟫_ℝ + ⟪z - z0, M.toEuclideanLin z0⟫_ℝ +
          ⟪z0, M.toEuclideanLin (z - z0)⟫_ℝ + ⟪z0, M.toEuclideanLin z0⟫_ℝ := by
    conv_lhs => rw [hsplit, map_add, inner_add_left, inner_add_right, inner_add_right]
    ring
  rw [dataObjective_def, dataObjective_def, hquad1, hquad2]
  linarith

/-- Global optimality of `z_λ`: `J(z_λ) ≤ J(z)` for all `z : EuclideanSpace ℝ (Fin m)`. -/
theorem dataObjective_dataVar_le (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ} {l : ℝ}
    (hS : S.PosSemidef) (hΓ : Γ.PosDef) (hl : 0 < l)
    (y z : EuclideanSpace ℝ (Fin m)) :
    dataObjective G S Γ l y (dataVar G S Γ l y) ≤ dataObjective G S Γ l y z := by
  have hdiff := dataObjective_sub_dataVar G hS hΓ hl y z
  have h1 : 0 ≤
      Matrix.weightedNorm Γ⁻¹ ((dataGram G S).toEuclideanLin (z - dataVar G S Γ l y)) ^ 2 :=
    sq_nonneg _
  have h2 : 0 ≤
      l * ⟪z - dataVar G S Γ l y, (dataGram G S).toEuclideanLin (z - dataVar G S Γ l y)⟫_ℝ := by
    refine mul_nonneg hl.le ?_
    rw [← Matrix.weightedNorm_sq_of_posSemidef (posSemidef_dataGram G hS)]
    exact sq_nonneg _
  linarith

/-- Characterization of all global minimizers of `dataObjective`: `z` minimizes `J` over `ℝ^m` if
and only if `z - z_λ ∈ ker(M)`. -/
theorem isMinOn_dataObjective_iff (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ} {l : ℝ}
    (hS : S.PosSemidef) (hΓ : Γ.PosDef) (hl : 0 < l)
    (y z : EuclideanSpace ℝ (Fin m)) :
    (∀ w : EuclideanSpace ℝ (Fin m), dataObjective G S Γ l y z ≤ dataObjective G S Γ l y w) ↔
      z - dataVar G S Γ l y ∈ dataNullspace G S := by
  set z0 := dataVar G S Γ l y
  have hM := posSemidef_dataGram G hS
  refine ⟨fun hmin ↦ ?_, fun hz w ↦ ?_⟩
  · have hle := hmin z0
    have hdiff := dataObjective_sub_dataVar G hS hΓ hl y z
    have h1 : 0 ≤ Matrix.weightedNorm Γ⁻¹ ((dataGram G S).toEuclideanLin (z - z0)) ^ 2 :=
      sq_nonneg _
    have h2 : 0 ≤ ⟪z - z0, (dataGram G S).toEuclideanLin (z - z0)⟫_ℝ := by
      rw [← Matrix.weightedNorm_sq_of_posSemidef hM]
      exact sq_nonneg _
    have hq : ⟪z - z0, (dataGram G S).toEuclideanLin (z - z0)⟫_ℝ = 0 := by nlinarith
    exact (mem_dataNullspace_iff_inner_eq_zero G hS (z - z0)).mpr hq
  · have hdiff := dataObjective_sub_dataVar G hS hΓ hl y z
    have hMz : (dataGram G S).toEuclideanLin (z - z0) = 0 :=
      (mem_dataNullspace_iff G S (z - z0)).mp hz
    rw [hMz, Matrix.weightedNorm_zero, inner_zero_right] at hdiff
    have hJz : dataObjective G S Γ l y z = dataObjective G S Γ l y z0 := by linarith
    rw [hJz]
    exact dataObjective_dataVar_le G hS hΓ hl y w

/-- Invariance of the parameter-space posterior mean across data-space minimizers: every `z`
satisfying `z - z_λ ∈ ker(M)` induces the exact posterior mean `S Gᵀ z = x_λ`. -/
theorem mulVec_transpose_eq_posteriorMean_of_sub_mem_nullspace (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ} {l : ℝ}
    (hS : S.PosDef) (hΓ : Γ.PosDef) (hl : 0 < l)
    {y z : EuclideanSpace ℝ (Fin m)} (hz : z - dataVar G S Γ l y ∈ dataNullspace G S) :
    (S * Gᵀ).toEuclideanLin z = posteriorMean G S Γ l y := by
  have hGt : Gᵀ.toEuclideanLin (z - dataVar G S Γ l y) = 0 :=
    (mem_dataNullspace_iff_transpose G hS (z - dataVar G S Γ l y)).mp hz
  have hSG : (S * Gᵀ).toEuclideanLin (z - dataVar G S Γ l y) = 0 := by
    rw [Matrix.mul_toEuclideanLin_apply, hGt, map_zero]
  rw [map_sub, sub_eq_zero] at hSG
  rw [hSG, ← posteriorMean_eq_dataVar G hS hΓ hl y]

private lemma posteriorMean_normal_eq (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ} {l : ℝ}
    (hS : S.PosDef) (hΓ : Γ.PosDef) (hl : 0 < l) (y : EuclideanSpace ℝ (Fin m)) :
    (Gᵀ * Γ⁻¹).toEuclideanLin (G.toEuclideanLin (posteriorMean G S Γ l y) - y) =
      -(l • S⁻¹.toEuclideanLin (posteriorMean G S Γ l y)) := by
  have hP := posDef_posteriorPrecision G hS hΓ hl
  have hPdet : IsUnit (hessianMatrix G Γ + l • S⁻¹).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit
  have hid :
      (hessianMatrix G Γ + l • S⁻¹).toEuclideanLin (posteriorMean G S Γ l y) =
        (Gᵀ * Γ⁻¹).toEuclideanLin y := by
    rw [posteriorMean_def, posteriorCov_def, Matrix.mul_assoc _ Gᵀ Γ⁻¹,
      ← Matrix.mul_toEuclideanLin_apply, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hPdet, Matrix.one_mul]
  rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hessianMatrix_def,
    Matrix.mul_toEuclideanLin_apply] at hid
  rw [map_sub]
  conv_lhs => rhs; rw [← hid]
  abel

/-- Exact quadratic expansion of the parameter-space MAP objective around `x_λ`. -/
theorem paramObjective_sub_posteriorMean (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ} {l : ℝ}
    (hS : S.PosDef) (hΓ : Γ.PosDef) (hl : 0 < l) (y : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    paramObjective G S Γ l y x - paramObjective G S Γ l y (posteriorMean G S Γ l y) =
      Matrix.weightedNorm Γ⁻¹ (G.toEuclideanLin (x - posteriorMean G S Γ l y)) ^ 2 +
        l * Matrix.weightedNorm S⁻¹ (x - posteriorMean G S Γ l y) ^ 2 := by
  set x0 := posteriorMean G S Γ l y
  have hGxx :
      G.toEuclideanLin x - y = G.toEuclideanLin (x - x0) + (G.toEuclideanLin x0 - y) := by
    rw [map_sub]; abel
  have hquad1 := Matrix.weightedNorm_add_sq_of_posSemidef hΓ.inv.posSemidef
    (G.toEuclideanLin (x - x0)) (G.toEuclideanLin x0 - y)
  have hflip1 :
      ⟪Γ⁻¹.toEuclideanLin (G.toEuclideanLin (x - x0)), G.toEuclideanLin x0 - y⟫_ℝ =
        ⟪Γ⁻¹.toEuclideanLin (G.toEuclideanLin x0 - y), G.toEuclideanLin (x - x0)⟫_ℝ := by
    rw [← Matrix.inner_toEuclideanLin_comm hΓ.inv.isHermitian, real_inner_comm]
  rw [← hGxx, hflip1] at hquad1
  have hcross1 :
      ⟪Γ⁻¹.toEuclideanLin (G.toEuclideanLin x0 - y), G.toEuclideanLin (x - x0)⟫_ℝ =
        -(l * ⟪S⁻¹.toEuclideanLin x0, x - x0⟫_ℝ) := by
    rw [Matrix.inner_toEuclideanLin_eq_inner_transpose, ← Matrix.mul_toEuclideanLin_apply,
      posteriorMean_normal_eq G hS hΓ hl y, inner_neg_left, inner_smul_left,
      starRingEnd_apply, star_trivial]
  have hsplit : x = (x - x0) + x0 := by abel
  have hquad2 := Matrix.weightedNorm_add_sq_of_posSemidef hS.inv.posSemidef (x - x0) x0
  have hflip2 : ⟪S⁻¹.toEuclideanLin (x - x0), x0⟫_ℝ = ⟪S⁻¹.toEuclideanLin x0, x - x0⟫_ℝ := by
    rw [← Matrix.inner_toEuclideanLin_comm hS.inv.isHermitian, real_inner_comm]
  rw [← hsplit, hflip2] at hquad2
  rw [paramObjective_def, paramObjective_def, hquad1, hcross1, hquad2]
  ring

/-- Global optimality of `x_λ` for the parameter-space MAP objective. -/
theorem paramObjective_posteriorMean_le (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ} {l : ℝ}
    (hS : S.PosDef) (hΓ : Γ.PosDef) (hl : 0 < l) (y : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    paramObjective G S Γ l y (posteriorMean G S Γ l y) ≤ paramObjective G S Γ l y x := by
  have hdiff := paramObjective_sub_posteriorMean G hS hΓ hl y x
  have h1 : 0 ≤ Matrix.weightedNorm Γ⁻¹ (G.toEuclideanLin (x - posteriorMean G S Γ l y)) ^ 2 :=
    sq_nonneg _
  have h2 : 0 ≤ l * Matrix.weightedNorm S⁻¹ (x - posteriorMean G S Γ l y) ^ 2 :=
    mul_nonneg hl.le (sq_nonneg _)
  linarith

/-- Uniqueness characterization of the parameter-space MAP minimizer: `x` globally minimizes
`paramObjective` if and only if `x = x_λ`. -/
theorem isMinOn_paramObjective_iff (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ} {l : ℝ}
    (hS : S.PosDef) (hΓ : Γ.PosDef) (hl : 0 < l) (y : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    (∀ w : EuclideanSpace ℝ (Fin n),
        paramObjective G S Γ l y x ≤ paramObjective G S Γ l y w) ↔
      x = posteriorMean G S Γ l y := by
  refine ⟨fun hmin ↦ ?_, fun hx w ↦ hx ▸ paramObjective_posteriorMean_le G hS hΓ hl y w⟩
  have hle := hmin (posteriorMean G S Γ l y)
  have hdiff := paramObjective_sub_posteriorMean G hS hΓ hl y x
  have h1 : 0 ≤ Matrix.weightedNorm Γ⁻¹ (G.toEuclideanLin (x - posteriorMean G S Γ l y)) ^ 2 :=
    sq_nonneg _
  have h2 : 0 ≤ Matrix.weightedNorm S⁻¹ (x - posteriorMean G S Γ l y) ^ 2 := sq_nonneg _
  have hsq : Matrix.weightedNorm S⁻¹ (x - posteriorMean G S Γ l y) ^ 2 = 0 := by nlinarith
  have hwn : Matrix.weightedNorm S⁻¹ (x - posteriorMean G S Γ l y) = 0 := sq_eq_zero_iff.mp hsq
  exact sub_eq_zero.mp ((Matrix.weightedNorm_eq_zero_iff_of_posDef hS.inv).mp hwn)

end VariationalCharacterization

end Papers.arxiv_2605_20770
