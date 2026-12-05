module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongru Li, Zeyan Zhuang, Zixin Wang,
   Hengtao He, Shenghui Song, Jun Zhang, Khaled B. Letaief, "Task-Oriented Precoding for Edge
   Inference over Large-Scale MIMO Systems", arXiv:2607.17877 (v1),
   https://arxiv.org/abs/2607.17877. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17877.Optimization
public import Papers.arxiv_2607_17877.ResolventAsymptotic
public import Papers.arxiv_2607_17877.ResolventStochasticMoment
import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.Matrix.SkewHermitianSpectral
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod


/-!
# MCR² Kronecker Reduction, Shannon Transform Integral Identity, and Envelope FTC

Formalization of the unnormalized-to-normalized MCR² cancellation (`03-system-model.tex`),
Kronecker Gaussian channel reduction (`appendix-de-proof.tex:101-107`), and Shannon transform
integral identity with deterministic-equivalent envelope FTC (`appendix-de-proof.tex:111-137`)
for Hongru Li et al., *Task-Oriented Precoding for Edge Inference over Large-Scale MIMO Systems*,
`arXiv:2607.17877v1`, using standard Lean axioms only.

## Main results

1. **Unnormalized-to-normalized MCR² cancellation** (`03-system-model.tex`):
   `unnormalizedMcrRateTerm`, `unnormalizedMcrUtility`,
   `unnormalizedMcrRateTerm_eq_add_mcrRateTerm`, `unnormalizedMcrUtility_eq_mcrUtility`.
2. **Kronecker Gaussian channel reduction** (`appendix-de-proof.tex:101-107`):
   `mcrLeftFactor`, `mcrRightFactor`, `mcrLeftFactor_mul_conjTranspose`,
   `mcrRightFactor_conjTranspose_mul`, `aggChannel_kron_mul_sqrt_eq_sumFactorMatrix`,
   `mcrRateTerm_eq_log_det_sumFactorMatrix`, `channelEnsembleMeasure_eq_stochGaussianMeasure`,
   `expectedMcrRateTerm_eq_integral_stochGaussianMeasure`.
3. **Shannon transform integral identity & deterministic-equivalent envelope FTC**
   (`appendix-de-proof.tex:111-137`):
   `log_det_one_add_mul_conjTranspose_eq_integral_Ioi`, `log_det_one_add_eq_integral_Ioi`,
   `log_det_one_add_eq_integral_Ioi_inv`, `mcrDetEquivRateAt`, `mcrDetEquivUtilityAt`,
   `contDiffAt_mcrDeltaPair_sigmaSq`, `hasDerivAt_mcrDetEquivRateAt`, `deriv_mcrDetEquivRateAt_eq`,
   `tendsto_mcrDetEquivRateAt_atTop`, `mcrDetEquivRateAt_eq_integral_Ioi`,
   `integrable_mcrRateTerm_sumFactorMatrix`,
   `abs_expectedMcrRateTerm_sub_mcrDetEquivRateAt_le_integral`.
-/

public section

namespace Papers.arxiv_2607_17877

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped BigOperators ComplexOrder ContDiff ENNReal Matrix MatrixOrder
  Matrix.Norms.L2Operator NNReal Polynomial Topology

/-- Local real normed-algebra instance on square complex matrices under the `ℓ²` operator norm. -/
local instance instMcrEqMatrixNormedAlgebraReal (n : Type*) [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

/-! ### 0. Private Spectral & Continuity Helpers -/

private lemma hermitian_spectral_unitary_eq {N_r : ℕ} {G : Matrix (Fin N_r) (Fin N_r) ℂ}
    (hG : G.IsHermitian) :
    G = (hG.eigenvectorUnitary : Matrix (Fin N_r) (Fin N_r) ℂ) *
      Matrix.diagonal (fun i ↦ (hG.eigenvalues i : ℂ)) *
      (hG.eigenvectorUnitary : Matrix (Fin N_r) (Fin N_r) ℂ)ᴴ := by
  simpa [Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id,
    Matrix.star_eq_conjTranspose] using hG.spectral_theorem

private lemma re_trace_resolventMat_eq_sum_eigenvalues {N_r : ℕ} {ιt : Type*} [Fintype ιt]
    (Z : Matrix (Fin N_r) ιt ℂ) {z : ℝ} (hz : z < 0) :
    (resolventMat Z z).trace.re =
      ∑ i : Fin N_r,
        ((Matrix.posSemidef_self_mul_conjTranspose Z).isHermitian.eigenvalues i - z)⁻¹ := by
  set hG := Matrix.posSemidef_self_mul_conjTranspose Z
  let U : Matrix (Fin N_r) (Fin N_r) ℂ := hG.isHermitian.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hG.isHermitian.eigenvectorUnitary.2
  have hUHU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hG.isHermitian.eigenvectorUnitary.2
  let d : Fin N_r → ℂ := fun i ↦ ((hG.isHermitian.eigenvalues i - z : ℝ) : ℂ)
  let dinv : Fin N_r → ℂ := fun i ↦ ((hG.isHermitian.eigenvalues i - z : ℝ) : ℂ)⁻¹
  have hd_ne : ∀ i, d i ≠ 0 := fun i ↦ by
    dsimp only [d]
    exact_mod_cast (show 0 < hG.isHermitian.eigenvalues i - z by
      linarith [hG.eigenvalues_nonneg i]).ne'
  have hmat : ((-z : ℝ) : ℂ) • (1 : Matrix (Fin N_r) (Fin N_r) ℂ) + Z * Zᴴ =
      U * Matrix.diagonal d * Uᴴ := by
    conv_lhs => rw [hermitian_spectral_unitary_eq hG.isHermitian]
    have h1 : ((-z : ℝ) : ℂ) • (1 : Matrix (Fin N_r) (Fin N_r) ℂ) =
        U * Matrix.diagonal (fun _ ↦ ((-z : ℝ) : ℂ)) * Uᴴ := by
      rw [← hUU, ← Matrix.smul_mul]
      congr 1; ext i j; simp [Matrix.mul_apply, Matrix.diagonal, mul_comm]
    rw [h1]
    change (U * Matrix.diagonal (fun _ ↦ ((-z : ℝ) : ℂ)) * Uᴴ) +
        (U * Matrix.diagonal (fun i ↦ (hG.isHermitian.eigenvalues i : ℂ)) * Uᴴ) =
      U * Matrix.diagonal d * Uᴴ
    rw [← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext i j
    by_cases h : i = j <;> simp [d, h, sub_eq_add_neg, add_comm]
  have hinv : resolventMat Z z = U * Matrix.diagonal dinv * Uᴴ := by
    rw [resolventMat_def, hmat]
    refine Matrix.inv_eq_right_inv ?_
    calc (U * Matrix.diagonal d * Uᴴ) * (U * Matrix.diagonal dinv * Uᴴ)
        = U * (Matrix.diagonal d * ((Uᴴ * U) * Matrix.diagonal dinv)) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ d i * dinv i) * Uᴴ := by
          rw [hUHU, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
      _ = U * (1 : Matrix (Fin N_r) (Fin N_r) ℂ) * Uᴴ := by
          congr 2; rw [← Matrix.diagonal_one]; congr 1; ext i; exact mul_inv_cancel₀ (hd_ne i)
      _ = 1 := by rw [Matrix.mul_one, hUU]
  have htr : (resolventMat Z z).trace = ∑ i : Fin N_r, dinv i := by
    rw [hinv, Matrix.trace_mul_cycle, hUHU, Matrix.one_mul, Matrix.trace_diagonal]
  rw [htr, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [dinv, ← Complex.ofReal_inv, Complex.ofReal_re]

private lemma log_det_one_add_eq_sum_eigenvalues {N_r : ℕ} {G : Matrix (Fin N_r) (Fin N_r) ℂ}
    (hG : G.PosSemidef) {x : ℝ} (hx : 0 < x) :
    Real.log (1 + (x : ℂ)⁻¹ • G).det.re =
      ∑ i : Fin N_r, Real.log (1 + hG.isHermitian.eigenvalues i / x) := by
  let U : Matrix (Fin N_r) (Fin N_r) ℂ := hG.isHermitian.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hG.isHermitian.eigenvectorUnitary.2
  let d : Fin N_r → ℝ := fun i ↦ 1 + hG.isHermitian.eigenvalues i / x
  have hmat : (1 : Matrix (Fin N_r) (Fin N_r) ℂ) + (x : ℂ)⁻¹ • G =
      U * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Uᴴ := by
    conv_lhs => rw [hermitian_spectral_unitary_eq hG.isHermitian]
    have h1 : (1 : Matrix (Fin N_r) (Fin N_r) ℂ) =
        U * Matrix.diagonal (fun _ ↦ (1 : ℂ)) * Uᴴ := by
      rw [Matrix.diagonal_one, Matrix.mul_one, hUU]
    have h2 : (x : ℂ)⁻¹ •
        ((hG.isHermitian.eigenvectorUnitary : Matrix (Fin N_r) (Fin N_r) ℂ) *
          Matrix.diagonal (fun i ↦ (hG.isHermitian.eigenvalues i : ℂ)) *
          (hG.isHermitian.eigenvectorUnitary : Matrix (Fin N_r) (Fin N_r) ℂ)ᴴ) =
        U * ((x : ℂ)⁻¹ • Matrix.diagonal (fun i ↦ (hG.isHermitian.eigenvalues i : ℂ))) * Uᴴ := by
      change (x : ℂ)⁻¹ • (U * Matrix.diagonal (fun i ↦ (hG.isHermitian.eigenvalues i : ℂ)) * Uᴴ) =
        _
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    rw [h1, h2, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext i j
    by_cases h : i = j <;> simp [d, h, div_eq_inv_mul]
  have hdet : (1 + (x : ℂ)⁻¹ • G).det = ((∏ i : Fin N_r, d i : ℝ) : ℂ) := by
    rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
      show U.det * (∏ i, (d i : ℂ)) * Uᴴ.det = (U.det * Uᴴ.det) * ∏ i, (d i : ℂ) by ring,
      ← Matrix.det_mul, hUU, Matrix.det_one, one_mul, Complex.ofReal_prod]
  rw [hdet, Complex.ofReal_re, Real.log_prod]
  intro i _
  exact (show 0 < d i by dsimp only [d]; have := hG.eigenvalues_nonneg i; positivity).ne'

private lemma contDiffAt_matrix_inv {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℂ} (hX : IsUnit X) : ContDiffAt ℝ ⊤ (fun Y : Matrix n n ℂ ↦ Y⁻¹) X := by
  obtain ⟨u, rfl⟩ := hX
  rw [show (fun Y : Matrix n n ℂ ↦ Y⁻¹) = Ring.inverse from
    funext Matrix.nonsing_inv_eq_ringInverse]
  exact contDiffAt_ringInverse ℝ u

/-! ### 1. Unnormalized-to-Normalized MCR² Cancellation -/

/-- Unnormalized coding-rate log-determinant term `log det(β I_{N_r} + α H V C V^H H^H)`. -/
def unnormalizedMcrRateTerm {K N_r : ℕ} {N_t d : Fin K → ℕ}
    (C : Matrix (FeatIdx K d) (FeatIdx K d) ℂ) (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ)
    (α β : ℝ) (H : Matrix (Fin N_r) (TxIdx K N_t) ℂ) : ℝ :=
  Real.log ((β : ℂ) • (1 : Matrix (Fin N_r) (Fin N_r) ℂ) +
    (α : ℂ) • (H * precodedCov C V * Hᴴ)).det.re

/-- Definitional equality for `unnormalizedMcrRateTerm`. -/
theorem unnormalizedMcrRateTerm_def {K N_r : ℕ} {N_t d : Fin K → ℕ}
    (C : Matrix (FeatIdx K d) (FeatIdx K d) ℂ) (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ)
    (α β : ℝ) (H : Matrix (Fin N_r) (TxIdx K N_t) ℂ) :
    unnormalizedMcrRateTerm C V α β H =
      Real.log ((β : ℂ) • (1 : Matrix (Fin N_r) (Fin N_r) ℂ) +
        (α : ℂ) • (H * precodedCov C V * Hᴴ)).det.re := by rfl

/-- Evaluation formula for `unnormalizedMcrRateTerm`. -/
@[simp]
theorem unnormalizedMcrRateTerm_apply {K N_r : ℕ} {N_t d : Fin K → ℕ}
    (C : Matrix (FeatIdx K d) (FeatIdx K d) ℂ) (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ)
    (α β : ℝ) (H : Matrix (Fin N_r) (TxIdx K N_t) ℂ) :
    unnormalizedMcrRateTerm C V α β H =
      Real.log ((β : ℂ) • (1 : Matrix (Fin N_r) (Fin N_r) ℂ) +
        (α : ℂ) • (H * precodedCov C V * Hᴴ)).det.re := by rfl

/-- Unnormalized instantaneous MCR² utility before cancelling `N_r log β`. -/
def unnormalizedMcrUtility {K N_r J : ℕ} {N_t d : Fin K → ℕ}
    (SigmaTot : Matrix (FeatIdx K d) (FeatIdx K d) ℂ)
    (SigmaCls : Fin J → Matrix (FeatIdx K d) (FeatIdx K d) ℂ)
    (p : Fin J → ℝ) (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ)
    (α β : ℝ) (H : Matrix (Fin N_r) (TxIdx K N_t) ℂ) : ℝ :=
  unnormalizedMcrRateTerm SigmaTot V α β H -
    ∑ j : Fin J, p j * unnormalizedMcrRateTerm (SigmaCls j) V α β H

/-- Definitional equality for `unnormalizedMcrUtility`. -/
theorem unnormalizedMcrUtility_def {K N_r J : ℕ} {N_t d : Fin K → ℕ}
    (SigmaTot : Matrix (FeatIdx K d) (FeatIdx K d) ℂ)
    (SigmaCls : Fin J → Matrix (FeatIdx K d) (FeatIdx K d) ℂ)
    (p : Fin J → ℝ) (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ)
    (α β : ℝ) (H : Matrix (Fin N_r) (TxIdx K N_t) ℂ) :
    unnormalizedMcrUtility SigmaTot SigmaCls p V α β H =
      unnormalizedMcrRateTerm SigmaTot V α β H -
        ∑ j : Fin J, p j * unnormalizedMcrRateTerm (SigmaCls j) V α β H := by rfl

/-- Evaluation formula for `unnormalizedMcrUtility`. -/
@[simp]
theorem unnormalizedMcrUtility_apply {K N_r J : ℕ} {N_t d : Fin K → ℕ}
    (SigmaTot : Matrix (FeatIdx K d) (FeatIdx K d) ℂ)
    (SigmaCls : Fin J → Matrix (FeatIdx K d) (FeatIdx K d) ℂ)
    (p : Fin J → ℝ) (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ)
    (α β : ℝ) (H : Matrix (Fin N_r) (TxIdx K N_t) ℂ) :
    unnormalizedMcrUtility SigmaTot SigmaCls p V α β H =
      unnormalizedMcrRateTerm SigmaTot V α β H -
        ∑ j : Fin J, p j * unnormalizedMcrRateTerm (SigmaCls j) V α β H := by rfl

/-- Factorization `log det(β I_{N_r} + α H P_C H^H) = N_r log β + mcrRateTerm C V (β / α) H`. -/
theorem unnormalizedMcrRateTerm_eq_add_mcrRateTerm {K N_r : ℕ} {N_t d : Fin K → ℕ}
    {C : Matrix (FeatIdx K d) (FeatIdx K d) ℂ} (hC : C.PosSemidef)
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (H : Matrix (Fin N_r) (TxIdx K N_t) ℂ) :
    unnormalizedMcrRateTerm C V α β H =
      (N_r : ℝ) * Real.log β + mcrRateTerm C V (β / α) H := by
  have hσ : 0 < β / α := div_pos hβ hα
  have hmat : (β : ℂ) • (1 : Matrix (Fin N_r) (Fin N_r) ℂ) +
      (α : ℂ) • (H * precodedCov C V * Hᴴ) =
      (β : ℂ) • (1 + ((β / α : ℝ) : ℂ)⁻¹ • (H * precodedCov C V * Hᴴ)) := by
    rw [smul_add, smul_smul]; congr 2; push_cast; field_simp [hα.ne', hβ.ne']
  have hdet : ((β : ℂ) • (1 : Matrix (Fin N_r) (Fin N_r) ℂ) +
      (α : ℂ) • (H * precodedCov C V * Hᴴ)).det =
      ((β ^ N_r * (1 + ((β / α : ℝ) : ℂ)⁻¹ • (H * precodedCov C V * Hᴴ)).det.re : ℝ) : ℂ) := by
    have hcoe : (1 + ((β / α : ℝ) : ℂ)⁻¹ • (H * precodedCov C V * Hᴴ)).det =
        ((1 + ((β / α : ℝ) : ℂ)⁻¹ • (H * precodedCov C V * Hᴴ)).det.re : ℂ) :=
      Complex.ext rfl (by simpa using det_one_add_mcrGram_im_eq_zero hC V hσ H)
    rw [hmat, Matrix.det_smul, Fintype.card_fin, hcoe]; push_cast; rfl
  rw [unnormalizedMcrRateTerm_apply, mcrRateTerm_apply, hdet, Complex.ofReal_re,
    Real.log_mul (pow_pos hβ N_r).ne' (det_one_add_mcrGram_pos hC V hσ H).ne', Real.log_pow]

/-- Cancellation of `N_r log β` between the total and class-conditional rate terms when
`∑ j, p j = 1` (`03-system-model.tex`). -/
theorem unnormalizedMcrUtility_eq_mcrUtility {K N_r J : ℕ} {N_t d : Fin K → ℕ}
    {SigmaTot : Matrix (FeatIdx K d) (FeatIdx K d) ℂ} (hTot : SigmaTot.PosSemidef)
    {SigmaCls : Fin J → Matrix (FeatIdx K d) (FeatIdx K d) ℂ}
    (hCls : ∀ j, (SigmaCls j).PosSemidef)
    {p : Fin J → ℝ} (hp : ∑ j : Fin J, p j = 1)
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (H : Matrix (Fin N_r) (TxIdx K N_t) ℂ) :
    unnormalizedMcrUtility SigmaTot SigmaCls p V α β H =
      mcrUtility SigmaTot SigmaCls p V (β / α) H := by
  rw [unnormalizedMcrUtility_apply, mcrUtility_def,
    unnormalizedMcrRateTerm_eq_add_mcrRateTerm hTot V hα hβ H]
  simp_rw [fun j ↦ unnormalizedMcrRateTerm_eq_add_mcrRateTerm (hCls j) V hα hβ H,
    mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp, one_mul]
  ring

/-! ### 2. Kronecker Gaussian Channel Reduction (`appendix-de-proof.tex:101-107`) -/

/-- Left deterministic factor `A_k = B_k^{1/2}` in the Kronecker Gaussian channel reduction. -/
def mcrLeftFactor {K N_r : ℕ} (B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ) (k : Fin K) :
    Matrix (Fin N_r) (Fin N_r) ℂ :=
  CFC.sqrt (B k)

/-- Definitional equality for `mcrLeftFactor`. -/
theorem mcrLeftFactor_def {K N_r : ℕ} (B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ) (k : Fin K) :
    mcrLeftFactor B k = CFC.sqrt (B k) := by rfl

/-- Evaluation formula for `mcrLeftFactor`. -/
@[simp]
theorem mcrLeftFactor_apply {K N_r : ℕ} (B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ) (k : Fin K) :
    mcrLeftFactor B k = CFC.sqrt (B k) := by rfl

/-- Right deterministic factor `\widetilde{A}_k = \Pi_k \mathcal{T}_k^{1/2} P^{1/2}`. -/
def mcrRightFactor {K : ℕ} {N_t : Fin K → ℕ}
    (T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ)
    (P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ) (k : Fin K) :
    Matrix (Fin (N_t k)) (TxIdx K N_t) ℂ :=
  selectionMatrix N_t k * CFC.sqrt (blockTxCorr T k) * CFC.sqrt P

/-- Definitional equality for `mcrRightFactor`. -/
theorem mcrRightFactor_def {K : ℕ} {N_t : Fin K → ℕ}
    (T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ)
    (P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ) (k : Fin K) :
    mcrRightFactor T P k =
      selectionMatrix N_t k * CFC.sqrt (blockTxCorr T k) * CFC.sqrt P := by rfl

/-- Evaluation formula for `mcrRightFactor`. -/
@[simp]
theorem mcrRightFactor_apply {K : ℕ} {N_t : Fin K → ℕ}
    (T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ)
    (P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ) (k : Fin K) :
    mcrRightFactor T P k =
      selectionMatrix N_t k * CFC.sqrt (blockTxCorr T k) * CFC.sqrt P := by rfl

private lemma cfcSqrt_blockTxCorr_eq {K : ℕ} {N_t : Fin K → ℕ}
    {T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ} (hT : ∀ k, (T k).PosSemidef) (k : Fin K) :
    CFC.sqrt (blockTxCorr T k) =
      (selectionMatrix N_t k)ᴴ * CFC.sqrt (T k) * selectionMatrix N_t k := by
  let S : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ :=
    (selectionMatrix N_t k)ᴴ * CFC.sqrt (T k) * selectionMatrix N_t k
  have hS_psd : S.PosSemidef :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (T k))).conjTranspose_mul_mul_same _
  have hS_sq : S * S = blockTxCorr T k := by
    rw [blockTxCorr_def]
    calc ((selectionMatrix N_t k)ᴴ * CFC.sqrt (T k) * selectionMatrix N_t k) *
          ((selectionMatrix N_t k)ᴴ * CFC.sqrt (T k) * selectionMatrix N_t k)
        = (selectionMatrix N_t k)ᴴ * (CFC.sqrt (T k) *
            ((selectionMatrix N_t k * (selectionMatrix N_t k)ᴴ) * CFC.sqrt (T k))) *
            selectionMatrix N_t k := by simp only [Matrix.mul_assoc]
      _ = (selectionMatrix N_t k)ᴴ * T k * selectionMatrix N_t k := by
          rw [selectionMatrix_mul_conjTranspose_self, Matrix.one_mul,
            CFC.sqrt_mul_sqrt_self (T k) (hT k).nonneg]
  exact (CFC.sqrt_eq_iff (blockTxCorr T k) S (blockTxCorr_posSemidef (hT k)).nonneg
    hS_psd.nonneg).mpr hS_sq

private lemma selectionMatrix_mul_cfcSqrt_blockTxCorr {K : ℕ} {N_t : Fin K → ℕ}
    {T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ} (hT : ∀ k, (T k).PosSemidef) (k : Fin K) :
    selectionMatrix N_t k * CFC.sqrt (blockTxCorr T k) =
      CFC.sqrt (T k) * selectionMatrix N_t k := by
  rw [cfcSqrt_blockTxCorr_eq hT k, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    selectionMatrix_mul_conjTranspose_self, Matrix.one_mul]

private lemma cfcSqrt_effectiveRxCorr_eq {N_r : ℕ} {β_k : ℝ} (hβ : 0 ≤ β_k)
    {R_k : Matrix (Fin N_r) (Fin N_r) ℂ} (hR : R_k.PosSemidef) :
    CFC.sqrt (effectiveRxCorr β_k R_k) = (Real.sqrt β_k : ℂ) • CFC.sqrt R_k := by
  let S : Matrix (Fin N_r) (Fin N_r) ℂ := (Real.sqrt β_k : ℂ) • CFC.sqrt R_k
  have hS_psd : S.PosSemidef := by
    have h1 : S = Real.sqrt β_k • CFC.sqrt R_k := by ext i j; simp [S, Complex.real_smul]
    rw [h1]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R_k)).smul (Real.sqrt_nonneg β_k)
  have hS_sq : S * S = effectiveRxCorr β_k R_k := by
    rw [effectiveRxCorr_def]
    calc ((Real.sqrt β_k : ℂ) • CFC.sqrt R_k) * ((Real.sqrt β_k : ℂ) • CFC.sqrt R_k)
        = ((Real.sqrt β_k * Real.sqrt β_k : ℝ) : ℂ) • (CFC.sqrt R_k * CFC.sqrt R_k) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]
      _ = (β_k : ℂ) • R_k := by
          rw [Real.mul_self_sqrt hβ, CFC.sqrt_mul_sqrt_self R_k hR.nonneg]
  exact (CFC.sqrt_eq_iff (effectiveRxCorr β_k R_k) S
    (effectiveRxCorr_posSemidef hβ hR).nonneg hS_psd.nonneg).mpr hS_sq

/-- `mcrLeftFactor B k * (mcrLeftFactor B k)ᴴ = B k` when `(B k).PosSemidef`. -/
theorem mcrLeftFactor_mul_conjTranspose {K N_r : ℕ}
    {B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ} (hB : ∀ k, (B k).PosSemidef) (k : Fin K) :
    mcrLeftFactor B k * (mcrLeftFactor B k)ᴴ = B k := by
  have hBh : (CFC.sqrt (B k)).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (B k))).isHermitian
  rw [mcrLeftFactor_apply, hBh.eq, CFC.sqrt_mul_sqrt_self (B k) (hB k).nonneg]

/-- `(mcrRightFactor T P k)ᴴ * mcrRightFactor T P k = mcrOmegaTilde T P k`. -/
theorem mcrRightFactor_conjTranspose_mul {K : ℕ} {N_t : Fin K → ℕ}
    {T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ} (hT : ∀ k, (T k).PosSemidef)
    {P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ} (_hP : P.PosSemidef) (k : Fin K) :
    (mcrRightFactor T P k)ᴴ * mcrRightFactor T P k = mcrOmegaTilde T P k := by
  rw [mcrRightFactor_apply, selectionMatrix_mul_cfcSqrt_blockTxCorr hT k, mcrOmegaTilde_def,
    blockTxCorr_def]
  have hTh : (CFC.sqrt (T k)).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (T k))).isHermitian
  have hPh : (CFC.sqrt P).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
  calc (CFC.sqrt (T k) * selectionMatrix N_t k * CFC.sqrt P)ᴴ *
        (CFC.sqrt (T k) * selectionMatrix N_t k * CFC.sqrt P)
      = CFC.sqrt P * (selectionMatrix N_t k)ᴴ * (CFC.sqrt (T k) * CFC.sqrt (T k)) *
          selectionMatrix N_t k * CFC.sqrt P := by
        simp only [Matrix.conjTranspose_mul, hTh.eq, hPh.eq, Matrix.mul_assoc]
    _ = CFC.sqrt P * ((selectionMatrix N_t k)ᴴ * T k * selectionMatrix N_t k) * CFC.sqrt P := by
        rw [CFC.sqrt_mul_sqrt_self (T k) (hT k).nonneg]; simp only [Matrix.mul_assoc]

/-- Exact Kronecker channel reduction: `aggChannel H * CFC.sqrt P = sumFactorMatrix A X Atilde`. -/
theorem aggChannel_kron_mul_sqrt_eq_sumFactorMatrix {K N_r : ℕ} {N_t : Fin K → ℕ}
    {β : Fin K → ℝ} (hβ : ∀ k, 0 ≤ β k)
    {R : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ} (hR : ∀ k, (R k).PosSemidef)
    {T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ} (hT : ∀ k, (T k).PosSemidef)
    {P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ}
    (X : ∀ k, Matrix (Fin N_r) (Fin (N_t k)) ℂ) :
    aggChannel (fun k ↦ kronChannelBlock (β k) (R k) (T k) (X k)) * CFC.sqrt P =
      sumFactorMatrix (mcrLeftFactor fun k ↦ effectiveRxCorr (β k) (R k)) X
        (mcrRightFactor T P) := by
  rw [aggChannel_eq_sum, Matrix.sum_mul, sumFactorMatrix_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [kronChannelBlock_def, mcrLeftFactor_apply, mcrRightFactor_apply,
    cfcSqrt_effectiveRxCorr_eq (hβ k) (hR k), selectionMatrix_mul_cfcSqrt_blockTxCorr hT k]
  simp only [Matrix.smul_mul, Matrix.mul_assoc]

/-- Sample-wise coding-rate term expressed via `sumFactorMatrix` of the Kronecker factors. -/
theorem mcrRateTerm_eq_log_det_sumFactorMatrix {K N_r : ℕ} {N_t d : Fin K → ℕ}
    {β : Fin K → ℝ} (hβ : ∀ k, 0 ≤ β k)
    {R : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ} (hR : ∀ k, (R k).PosSemidef)
    {T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ} (hT : ∀ k, (T k).PosSemidef)
    {C : Matrix (FeatIdx K d) (FeatIdx K d) ℂ} (hC : C.PosSemidef)
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ) (σsq : ℝ)
    (X : ∀ k, Matrix (Fin N_r) (Fin (N_t k)) ℂ) :
    mcrRateTerm C V σsq (aggChannel fun k ↦ kronChannelBlock (β k) (R k) (T k) (X k)) =
      Real.log (1 + (σsq : ℂ)⁻¹ •
        (sumFactorMatrix (mcrLeftFactor fun k ↦ effectiveRxCorr (β k) (R k)) X
            (mcrRightFactor T (precodedCov C V)) *
          (sumFactorMatrix (mcrLeftFactor fun k ↦ effectiveRxCorr (β k) (R k)) X
            (mcrRightFactor T (precodedCov C V)))ᴴ)).det.re := by
  let H := aggChannel fun k ↦ kronChannelBlock (β k) (R k) (T k) (X k)
  let P := precodedCov C V
  have hP : P.PosSemidef := precodedCov_posSemidef hC V
  have hPh : (CFC.sqrt P).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
  have hHP : H * P * Hᴴ = (H * CFC.sqrt P) * (H * CFC.sqrt P)ᴴ := by
    calc H * P * Hᴴ = H * (CFC.sqrt P * (CFC.sqrt P)ᴴ) * Hᴴ := by
          rw [hPh.eq, CFC.sqrt_mul_sqrt_self P hP.nonneg]
      _ = (H * CFC.sqrt P) * (H * CFC.sqrt P)ᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [mcrRateTerm_apply, hHP, aggChannel_kron_mul_sqrt_eq_sumFactorMatrix hβ hR hT X]

/-- Identification of `channelEnsembleMeasure K N_r N_t` with
`stochGaussianMeasure (fun _ ↦ N_r) N_t`. -/
theorem channelEnsembleMeasure_eq_stochGaussianMeasure (K N_r : ℕ) (N_t : Fin K → ℕ) :
    channelEnsembleMeasure K N_r N_t = stochGaussianMeasure (fun _ ↦ N_r) N_t := by
  rw [channelEnsembleMeasure_def, stochGaussianMeasure_def]
  symm
  exact ProbabilityTheory.complexGaussianMatrixPi_def (fun _ ↦ N_r) N_t _

/-- Expected coding-rate term rewritten as a Bochner integral over `stochGaussianMeasure`. -/
theorem expectedMcrRateTerm_eq_integral_stochGaussianMeasure {K N_r : ℕ} {N_t d : Fin K → ℕ}
    {β : Fin K → ℝ} (hβ : ∀ k, 0 ≤ β k)
    {R : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ} (hR : ∀ k, (R k).PosSemidef)
    {T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ} (hT : ∀ k, (T k).PosSemidef)
    {C : Matrix (FeatIdx K d) (FeatIdx K d) ℂ} (hC : C.PosSemidef)
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ) (σsq : ℝ) :
    expectedMcrRateTerm β R T C V σsq =
      ∫ X : ∀ k : Fin K, Matrix (Fin N_r) (Fin (N_t k)) ℂ,
        Real.log (1 + (σsq : ℂ)⁻¹ •
          (sumFactorMatrix (mcrLeftFactor fun k ↦ effectiveRxCorr (β k) (R k)) X
              (mcrRightFactor T (precodedCov C V)) *
            (sumFactorMatrix (mcrLeftFactor fun k ↦ effectiveRxCorr (β k) (R k)) X
              (mcrRightFactor T (precodedCov C V)))ᴴ)).det.re
        ∂stochGaussianMeasure (fun _ ↦ N_r) N_t := by
  rw [expectedMcrRateTerm_def, channelEnsembleMeasure_eq_stochGaussianMeasure]
  exact integral_congr_ae (Eventually.of_forall fun X ↦
    mcrRateTerm_eq_log_det_sumFactorMatrix hβ hR hT hC V σsq X)

/-! ### 3. Shannon Transform Integral Identity and Envelope FTC (`appendix-de-proof.tex:111-137`) -/

/-- Repaired deterministic-equivalent coding-rate functional `\overline{I}_{\mathcal{C}}(V; σ²)`
at block-diagonal precoder `V`. -/
def mcrDetEquivRateAt {K N_r : ℕ} {N_t d : Fin K → ℕ}
    (B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ)
    (T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ)
    (C : Matrix (FeatIdx K d) (FeatIdx K d) ℂ) (σsq : ℝ)
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ) : ℝ :=
  detEquivRateRepaired B T (precodedCov C V) σsq
    (mcrDelta B T (precodedCov C V) σsq) (mcrDeltaTilde B T (precodedCov C V) σsq)

/-- Definitional equality for `mcrDetEquivRateAt`. -/
theorem mcrDetEquivRateAt_def {K N_r : ℕ} {N_t d : Fin K → ℕ}
    (B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ)
    (T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ)
    (C : Matrix (FeatIdx K d) (FeatIdx K d) ℂ) (σsq : ℝ)
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ) :
    mcrDetEquivRateAt B T C σsq V =
      detEquivRateRepaired B T (precodedCov C V) σsq
        (mcrDelta B T (precodedCov C V) σsq) (mcrDeltaTilde B T (precodedCov C V) σsq) := by rfl

/-- Evaluation formula for `mcrDetEquivRateAt`. -/
@[simp]
theorem mcrDetEquivRateAt_apply {K N_r : ℕ} {N_t d : Fin K → ℕ}
    (B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ)
    (T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ)
    (C : Matrix (FeatIdx K d) (FeatIdx K d) ℂ) (σsq : ℝ)
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ) :
    mcrDetEquivRateAt B T C σsq V =
      detEquivRateRepaired B T (precodedCov C V) σsq
        (mcrDelta B T (precodedCov C V) σsq) (mcrDeltaTilde B T (precodedCov C V) σsq) := by rfl

/-- Repaired deterministic-equivalent MCR² utility `\overline{\Delta}(V; σ²)` at `V`. -/
def mcrDetEquivUtilityAt {K N_r J : ℕ} {N_t d : Fin K → ℕ}
    (B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ)
    (T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ)
    (SigmaTot : Matrix (FeatIdx K d) (FeatIdx K d) ℂ)
    (SigmaCls : Fin J → Matrix (FeatIdx K d) (FeatIdx K d) ℂ)
    (p : Fin J → ℝ) (σsq : ℝ) (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ) : ℝ :=
  mcrDetEquivRateAt B T SigmaTot σsq V -
    ∑ j : Fin J, p j * mcrDetEquivRateAt B T (SigmaCls j) σsq V

/-- Definitional equality for `mcrDetEquivUtilityAt`. -/
theorem mcrDetEquivUtilityAt_def {K N_r J : ℕ} {N_t d : Fin K → ℕ}
    (B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ)
    (T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ)
    (SigmaTot : Matrix (FeatIdx K d) (FeatIdx K d) ℂ)
    (SigmaCls : Fin J → Matrix (FeatIdx K d) (FeatIdx K d) ℂ)
    (p : Fin J → ℝ) (σsq : ℝ) (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ) :
    mcrDetEquivUtilityAt B T SigmaTot SigmaCls p σsq V =
      mcrDetEquivRateAt B T SigmaTot σsq V -
        ∑ j : Fin J, p j * mcrDetEquivRateAt B T (SigmaCls j) σsq V := by rfl

/-- Evaluation formula for `mcrDetEquivUtilityAt`. -/
@[simp]
theorem mcrDetEquivUtilityAt_apply {K N_r J : ℕ} {N_t d : Fin K → ℕ}
    (B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ)
    (T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ)
    (SigmaTot : Matrix (FeatIdx K d) (FeatIdx K d) ℂ)
    (SigmaCls : Fin J → Matrix (FeatIdx K d) (FeatIdx K d) ℂ)
    (p : Fin J → ℝ) (σsq : ℝ) (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ) :
    mcrDetEquivUtilityAt B T SigmaTot SigmaCls p σsq V =
      mcrDetEquivRateAt B T SigmaTot σsq V -
        ∑ j : Fin J, p j * mcrDetEquivRateAt B T (SigmaCls j) σsq V := by rfl

private lemma tendsto_finset_sum' {ι α E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → α → E} {l : Filter α} {b : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma shannon_term_nonneg {x lam : ℝ} (hx : 0 < x) (hlam : 0 ≤ lam) :
    0 ≤ x⁻¹ - (lam + x)⁻¹ := by
  have := inv_anti₀ hx (by linarith : x ≤ lam + x); linarith

private lemma shannon_term_le_div_sq {x lam : ℝ} (hx : 0 < x) (hlam : 0 ≤ lam) :
    x⁻¹ - (lam + x)⁻¹ ≤ lam / x ^ 2 := by
  have hlx : 0 < lam + x := by linarith
  have heq : x⁻¹ - (lam + x)⁻¹ = lam / (x * (lam + x)) := by field_simp [hx.ne', hlx.ne']; ring
  rw [heq]; exact div_le_div_of_nonneg_left hlam (sq_pos_of_pos hx) (by nlinarith [sq_nonneg x])

private lemma hasDerivAt_log_one_add_div {x lam : ℝ} (hx : 0 < x) (hlam : 0 ≤ lam) :
    HasDerivAt (fun t : ℝ ↦ Real.log (1 + lam / t)) (-(x⁻¹ - (lam + x)⁻¹)) x := by
  have h1 : 0 < 1 + lam / x := by positivity
  have hd : HasDerivAt (fun t : ℝ ↦ 1 + lam / t) (-lam / x ^ 2) x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_inv hx.ne').const_mul lam).const_add 1
  refine ((Real.hasDerivAt_log h1.ne').comp x hd).congr_deriv ?_
  have hlx : 0 < lam + x := by linarith
  field_simp [hx.ne', hlx.ne']; ring

private lemma tendsto_log_one_add_div_atTop (lam : ℝ) :
    Tendsto (fun x : ℝ ↦ Real.log (1 + lam / x)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ 1 + lam / x) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  rw [add_zero] at h1
  rw [← Real.log_one]; exact (Real.continuousAt_log one_ne_zero).tendsto.comp h1

private lemma integrableOn_Ioi_shannon_term {σsq lam : ℝ} (hσ : 0 < σsq) (hlam : 0 ≤ lam) :
    IntegrableOn (fun x : ℝ ↦ x⁻¹ - (lam + x)⁻¹) (Set.Ioi σsq) volume := by
  have hdom : IntegrableOn (fun x : ℝ ↦ lam * x ^ (-2 : ℝ)) (Set.Ioi σsq) volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hσ).const_mul lam
  refine hdom.mono' (measurable_id.inv.sub (measurable_id.const_add lam).inv).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ ?_)
  have hx_pos : 0 < x := hσ.trans hx
  rw [Real.norm_of_nonneg (shannon_term_nonneg hx_pos hlam)]
  exact (shannon_term_le_div_sq hx_pos hlam).trans_eq
    (by rw [Real.rpow_neg hx_pos.le, Real.rpow_two, div_eq_mul_inv])

/-- Improper integral identity for `log det(I + σ⁻² Z Z^H)` (`appendix-de-proof.tex:111-115`). -/
theorem log_det_one_add_mul_conjTranspose_eq_integral_Ioi {N_r : ℕ} {ιt : Type*} [Fintype ιt]
    (Z : Matrix (Fin N_r) ιt ℂ) {σsq : ℝ} (hσ : 0 < σsq) :
    Real.log (1 + (σsq : ℂ)⁻¹ • (Z * Zᴴ)).det.re =
      ∫ x in Set.Ioi σsq, ((N_r : ℝ) / x - (resolventMat Z (-x)).trace.re) := by
  let G := Z * Zᴴ
  have hG : G.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose Z
  let lam : Fin N_r → ℝ := fun i ↦ hG.isHermitian.eigenvalues i
  have hlam : ∀ i, 0 ≤ lam i := fun i ↦ hG.eigenvalues_nonneg i
  have hg_eq : ∀ x : ℝ, 0 < x →
      (N_r : ℝ) / x - (resolventMat Z (-x)).trace.re =
        ∑ i : Fin N_r, (x⁻¹ - (lam i + x)⁻¹) := fun x hx ↦ by
    have hsum : (N_r : ℝ) / x = ∑ _ : Fin N_r, x⁻¹ := by simp [div_eq_mul_inv]
    rw [re_trace_resolventMat_eq_sum_eigenvalues Z (neg_lt_zero.mpr hx), hsum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [lam, sub_neg_eq_add]
  have hderiv : ∀ x ∈ Set.Ici σsq,
      HasDerivAt (fun t : ℝ ↦ ∑ i : Fin N_r, Real.log (1 + lam i / t))
        (-((N_r : ℝ) / x - (resolventMat Z (-x)).trace.re)) x := fun x hx ↦ by
    have hx_pos : 0 < x := lt_of_lt_of_le hσ hx
    rw [hg_eq x hx_pos, ← Finset.sum_neg_distrib]
    exact HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_log_one_add_div hx_pos (hlam i)
  have hint : IntegrableOn (fun x : ℝ ↦ -((N_r : ℝ) / x - (resolventMat Z (-x)).trace.re))
      (Set.Ioi σsq) volume := by
    have hsum : IntegrableOn (fun x : ℝ ↦ ∑ i : Fin N_r, (x⁻¹ - (lam i + x)⁻¹))
        (Set.Ioi σsq) volume := by
      rw [IntegrableOn]
      exact integrable_finset_sum_fun Finset.univ fun i _ ↦
        integrableOn_Ioi_shannon_term hσ (hlam i)
    exact (hsum.congr_fun (fun x hx ↦ (hg_eq x (hσ.trans hx)).symm) measurableSet_Ioi).neg
  have htend : Tendsto (fun x : ℝ ↦ ∑ i : Fin N_r, Real.log (1 + lam i / x)) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum' Finset.univ fun i _ ↦ tendsto_log_one_add_div_atTop (lam i)
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  rw [zero_sub] at hftc
  have hneg := congrArg Neg.neg hftc
  simp only [MeasureTheory.integral_neg, neg_neg] at hneg
  rw [log_det_one_add_eq_sum_eigenvalues hG hσ]; exact hneg.symm

/-- Improper integral identity for `log det(I + σ⁻² G)` via `resolventMat (CFC.sqrt G) (-x)`. -/
theorem log_det_one_add_eq_integral_Ioi {N_r : ℕ} {G : Matrix (Fin N_r) (Fin N_r) ℂ}
    (hG : G.PosSemidef) {σsq : ℝ} (hσ : 0 < σsq) :
    Real.log (1 + (σsq : ℂ)⁻¹ • G).det.re =
      ∫ x in Set.Ioi σsq, ((N_r : ℝ) / x - (resolventMat (CFC.sqrt G) (-x)).trace.re) := by
  have hGh : (CFC.sqrt G).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)).isHermitian
  have hsq : CFC.sqrt G * (CFC.sqrt G)ᴴ = G := by
    rw [hGh.eq, CFC.sqrt_mul_sqrt_self G hG.nonneg]
  simpa only [hsq] using log_det_one_add_mul_conjTranspose_eq_integral_Ioi (CFC.sqrt G) hσ

/-- Improper integral identity for `log det(I + σ⁻² G)` via `(x I + G)⁻¹`. -/
theorem log_det_one_add_eq_integral_Ioi_inv {N_r : ℕ} {G : Matrix (Fin N_r) (Fin N_r) ℂ}
    (hG : G.PosSemidef) {σsq : ℝ} (hσ : 0 < σsq) :
    Real.log (1 + (σsq : ℂ)⁻¹ • G).det.re =
      ∫ x in Set.Ioi σsq,
        ((N_r : ℝ) / x - (((x : ℝ) : ℂ) • (1 : Matrix (Fin N_r) (Fin N_r) ℂ) + G)⁻¹.trace.re) := by
  have hGh : (CFC.sqrt G).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)).isHermitian
  have hsq : CFC.sqrt G * (CFC.sqrt G)ᴴ = G := by
    rw [hGh.eq, CFC.sqrt_mul_sqrt_self G hG.nonneg]
  rw [log_det_one_add_eq_integral_Ioi hG hσ]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [resolventMat_def, hsq, neg_neg]

private lemma mcr_integrand_nonneg {N_r : ℕ} {ιt : Type*} [Fintype ιt]
    (Z : Matrix (Fin N_r) ιt ℂ) {x : ℝ} (hx : 0 < x) :
    0 ≤ (N_r : ℝ) / x - (resolventMat Z (-x)).trace.re := by
  let G := Z * Zᴴ
  have hG : G.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose Z
  have hsum : (N_r : ℝ) / x = ∑ _ : Fin N_r, x⁻¹ := by simp [div_eq_mul_inv]
  rw [re_trace_resolventMat_eq_sum_eigenvalues Z (neg_lt_zero.mpr hx), hsum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_nonneg fun i _ ↦ by
    simpa [G, sub_neg_eq_add] using shannon_term_nonneg hx (hG.eigenvalues_nonneg i)

private lemma mcr_integrand_le_frobSq_div_sq {N_r : ℕ} {ιt : Type*} [Fintype ιt]
    (Z : Matrix (Fin N_r) ιt ℂ) {x : ℝ} (hx : 0 < x) :
    (N_r : ℝ) / x - (resolventMat Z (-x)).trace.re ≤ frobSq Z / x ^ 2 := by
  let G := Z * Zᴴ
  have hG : G.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose Z
  have htr_eig : G.trace.re = ∑ i : Fin N_r, hG.isHermitian.eigenvalues i := by
    rw [hG.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Complex.ofReal_re _
  have hsum : (N_r : ℝ) / x = ∑ _ : Fin N_r, x⁻¹ := by simp [div_eq_mul_inv]
  rw [re_trace_resolventMat_eq_sum_eigenvalues Z (neg_lt_zero.mpr hx), hsum,
    ← Finset.sum_sub_distrib, frobSq_def, Matrix.trace_mul_comm, htr_eig, Finset.sum_div]
  exact Finset.sum_le_sum fun i _ ↦ by
    simpa [G, sub_neg_eq_add] using shannon_term_le_div_sq hx (hG.eigenvalues_nonneg i)

/-- Real-analytic (`ContDiffAt ℝ ⊤`) smoothness of `t ↦ (mcrDelta B T P t, mcrDeltaTilde B T P t)`
at `x > 0`. -/
theorem contDiffAt_mcrDeltaPair_sigmaSq {K N_r : ℕ} [NeZero K] {N_t : Fin K → ℕ}
    {B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ}
    (hB : ∀ k, (B k).PosSemidef) (hB_tr : ∀ k, 0 < (B k).trace.re)
    {T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ} (hT : ∀ k, (T k).PosSemidef)
    {P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ} (hP : P.PosSemidef)
    (hTP_tr : ∀ k, 0 < (blockTxCorr T k * P).trace.re)
    (hNt : ∀ k, 0 < N_t k) {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ ⊤ (fun t : ℝ ↦ (mcrDelta B T P t, mcrDeltaTilde B T P t)) x := by
  have hfun : (fun t : ℝ ↦ (mcrDelta B T P t, mcrDeltaTilde B T P t)) =
      (fun z : ℝ ↦ (resolventDelta B (mcrOmegaTilde T P) N_t z,
        resolventDeltaTilde B (mcrOmegaTilde T P) N_t z)) ∘ Neg.neg := by
    funext t; rw [mcrDelta_def, mcrDeltaTilde_def]; rfl
  rw [hfun]
  exact (contDiffAt_resolventDeltaPair hB hB_tr (fun k ↦ mcrOmegaTilde_posSemidef hT hP k)
    (fun k ↦ (trace_mcrOmegaTilde_re T hP k).symm ▸ hTP_tr k) hNt (neg_lt_zero.mpr hx)).comp x
    contDiffAt_id.neg

/-- Envelope derivative of `t ↦ mcrDetEquivRateAt B T C t V` at `x > 0`
(`appendix-de-proof.tex:133`). -/
theorem hasDerivAt_mcrDetEquivRateAt {K N_r : ℕ} [NeZero K] {N_t d : Fin K → ℕ}
    {B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ}
    (hB : ∀ k, (B k).PosSemidef) (hB_tr : ∀ k, 0 < (B k).trace.re)
    {T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ} (hT : ∀ k, (T k).PosSemidef)
    {C : Matrix (FeatIdx K d) (FeatIdx K d) ℂ} (hC : C.PosSemidef)
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ)
    (hTP_tr : ∀ k, 0 < (blockTxCorr T k * precodedCov C V).trace.re)
    (hNt : ∀ k, 0 < N_t k) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ mcrDetEquivRateAt B T C t V)
      (-∑ k : Fin K, (N_t k : ℝ) * mcrDelta B T (precodedCov C V) x k *
        mcrDeltaTilde B T (precodedCov C V) x k) x := by
  let P := precodedCov C V
  have hP : P.PosSemidef := precodedCov_posSemidef hC V
  let δ : ℝ → Fin K → ℝ := fun t ↦ mcrDelta B T P t
  let δtilde : ℝ → Fin K → ℝ := fun t ↦ mcrDeltaTilde B T P t
  have hdiff := (contDiffAt_mcrDeltaPair_sigmaSq hB hB_tr hT hP hTP_tr hNt hx).differentiableAt
    (by simp)
  have hfp := isMcrFixedPoint_mcrDelta hB hB_tr hT hP hTP_tr hNt hx
  have hfd1 := (hasFDerivAt_detEquivRateRepaired_at_fixedPoint hB hT hP hfp).comp x
    ((hasFDerivAt_const P x).prodMk hdiff.hasFDerivAt)
  have hd1 : HasDerivAt (fun t : ℝ ↦ detEquivRateRepaired B T P x (δ t) (δtilde t)) 0 x := by
    refine hfd1.hasDerivAt.congr_deriv ?_
    simp [ContinuousLinearMap.comp_apply]
  let g : ℝ → ℝ := fun t ↦ ∑ k : Fin K, (N_t k : ℝ) * δ t k * δtilde t k
  have hg_diff : DifferentiableAt ℝ g x := DifferentiableAt.fun_sum fun k _ ↦
    ((differentiableAt_const _).mul ((differentiableAt_pi.mp hdiff.fst) k)).mul
      ((differentiableAt_pi.mp hdiff.snd) k)
  have hd2 : HasDerivAt (fun t : ℝ ↦ (t - x) * g t) (g x) x :=
    (((hasDerivAt_id x).sub_const x).mul hg_diff.hasDerivAt).congr_deriv (by simp)
  have hdecomp : (fun t : ℝ ↦ mcrDetEquivRateAt B T C t V) =
      fun t : ℝ ↦ detEquivRateRepaired B T P x (δ t) (δtilde t) - (t - x) * g t := by
    funext t
    simp only [mcrDetEquivRateAt_apply, detEquivRateRepaired_apply, g, P, δ, δtilde, Finset.mul_sum]
    rw [sub_sub, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hdecomp, show -∑ k : Fin K, (N_t k : ℝ) * mcrDelta B T P x k * mcrDeltaTilde B T P x k =
      0 - g x by simp [g, δ, δtilde]]
  exact hd1.sub hd2

/-- Algebraic identity equating the envelope derivative of `mcrDetEquivRateAt` to
`-(N_r / x - Re Tr Θ(-x))` (`appendix-de-proof.tex:133-135`). -/
theorem deriv_mcrDetEquivRateAt_eq {K N_r : ℕ} [NeZero K] {N_t d : Fin K → ℕ}
    {B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ}
    (hB : ∀ k, (B k).PosSemidef) (hB_tr : ∀ k, 0 < (B k).trace.re)
    {T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ} (hT : ∀ k, (T k).PosSemidef)
    {C : Matrix (FeatIdx K d) (FeatIdx K d) ℂ} (hC : C.PosSemidef)
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ)
    (hTP_tr : ∀ k, 0 < (blockTxCorr T k * precodedCov C V).trace.re)
    (hNt : ∀ k, 0 < N_t k) {x : ℝ} (hx : 0 < x) :
    -∑ k : Fin K, (N_t k : ℝ) * mcrDelta B T (precodedCov C V) x k *
        mcrDeltaTilde B T (precodedCov C V) x k =
      -((N_r : ℝ) / x -
        (thetaReceive B (-x) (mcrDeltaTilde B T (precodedCov C V) x)).trace.re) := by
  congr 1
  let P := precodedCov C V
  have hP : P.PosSemidef := precodedCov_posSemidef hC V
  obtain ⟨hpos, hδ_eq, _⟩ := (isMcrFixedPoint_iff B T P x _ _).mp
    (isMcrFixedPoint_mcrDelta hB hB_tr hT hP hTP_tr hNt hx)
  let δ := mcrDelta B T P x
  let δtilde := mcrDeltaTilde B T P x
  let S : Matrix (Fin N_r) (Fin N_r) ℂ := ∑ k : Fin K, (δtilde k : ℂ) • B k
  have h1S_pd : (1 + S).PosDef := Matrix.PosDef.one.add_posSemidef
    (Matrix.posSemidef_sum Finset.univ fun k _ ↦ by
      have h1' : (δtilde k : ℂ) • B k = δtilde k • B k := by ext i j; simp [Complex.real_smul]
      rw [h1']; exact (hB k).smul (hpos k).2.le)
  have h1S_inv : S * (1 + S)⁻¹ = 1 - (1 + S)⁻¹ := by
    have hunit : IsUnit (1 + S).det := (Matrix.isUnit_iff_isUnit_det _).mp h1S_pd.isUnit
    calc S * (1 + S)⁻¹ = ((1 + S) - 1) * (1 + S)⁻¹ := by simp
      _ = (1 + S) * (1 + S)⁻¹ - 1 * (1 + S)⁻¹ := sub_mul _ _ _
      _ = 1 - (1 + S)⁻¹ := by rw [Matrix.mul_nonsing_inv (1 + S) hunit, Matrix.one_mul]
  have hθ_eq : thetaReceive B (-x) δtilde = ((x⁻¹ : ℝ) : ℂ) • (1 + S)⁻¹ := by
    rw [thetaReceive_def]; congr 1; push_cast; ring
  have hterm : ∀ k : Fin K,
      (N_t k : ℝ) * δ k * δtilde k =
        (((δtilde k : ℂ) • B k) * thetaReceive B (-x) δtilde).trace.re := fun k ↦ by
    have hδk : δ k = (x * (N_t k : ℝ))⁻¹ * (B k * mcrThetaReceive B δtilde).trace.re := hδ_eq k
    rw [hδk, mcrThetaReceive_def, hθ_eq]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Complex.re_ofReal_mul]
    field_simp [hx.ne', (Nat.cast_pos.mpr (hNt k)).ne']; ring
  calc ∑ k : Fin K, (N_t k : ℝ) * δ k * δtilde k
      = ∑ k : Fin K, (((δtilde k : ℂ) • B k) * thetaReceive B (-x) δtilde).trace.re :=
        Finset.sum_congr rfl fun k _ ↦ hterm k
    _ = (S * thetaReceive B (-x) δtilde).trace.re := by
        rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul]
    _ = (N_r : ℝ) / x - (thetaReceive B (-x) δtilde).trace.re := by
        rw [hθ_eq, Matrix.mul_smul, h1S_inv, smul_sub, Matrix.trace_sub, Matrix.trace_smul,
          Matrix.trace_one, Fintype.card_fin, Complex.sub_re, smul_eq_mul,
          Complex.re_ofReal_mul, Complex.natCast_re, div_eq_mul_inv, mul_comm]

private lemma sup'_mul_const_of_nonneg {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (s.sup' hs fun i ↦ f i * c) = s.sup' hs f * c := by
  refine le_antisymm
    (Finset.sup'_le _ _ fun i hi ↦ mul_le_mul_of_nonneg_right (Finset.le_sup' f hi) hc) ?_
  obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_sup' hs f
  rw [heq]; exact Finset.le_sup' (fun i ↦ f i * c) hi₀

private lemma mcrDelta_box_upper {K N_r : ℕ} [NeZero K] {N_t d : Fin K → ℕ}
    {B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ}
    (hB : ∀ k, (B k).PosSemidef) (hB_tr : ∀ k, 0 < (B k).trace.re)
    {T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ} (hT : ∀ k, (T k).PosSemidef)
    {C : Matrix (FeatIdx K d) (FeatIdx K d) ℂ} (hC : C.PosSemidef)
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ)
    (hTP_tr : ∀ k, 0 < (blockTxCorr T k * precodedCov C V).trace.re)
    (hNt : ∀ k, 0 < N_t k) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ x : ℝ, 0 < x → ∀ k : Fin K,
      0 ≤ mcrDelta B T (precodedCov C V) x k ∧
        mcrDelta B T (precodedCov C V) x k ≤ C₀ * x⁻¹ ∧
      0 ≤ mcrDeltaTilde B T (precodedCov C V) x k ∧
        mcrDeltaTilde B T (precodedCov C V) x k ≤ C₀ * x⁻¹ := by
  let P := precodedCov C V
  have hP : P.PosSemidef := precodedCov_posSemidef hC V
  let C₀ : ℝ := max
    (Finset.univ.sup' Finset.univ_nonempty fun k ↦ (N_t k : ℝ)⁻¹ * (B k).trace.re)
    (Finset.univ.sup' Finset.univ_nonempty fun k ↦ (N_t k : ℝ)⁻¹ * (mcrOmegaTilde T P k).trace.re)
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le
    ((mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (hNt 0))) (hB_tr 0)).trans_le
      (Finset.le_sup' (f := fun k ↦ (N_t k : ℝ)⁻¹ * (B k).trace.re) (Finset.mem_univ 0)))
    (le_max_left _ _)
  refine ⟨C₀, hC₀_pos, fun x hx k ↦ ?_⟩
  have hU_eq : resolventUpperBound B (mcrOmegaTilde T P) N_t (-x) = C₀ * x⁻¹ := by
    rw [resolventUpperBound_def]
    have h1 : (Finset.univ.sup' Finset.univ_nonempty fun j ↦
        (-(-x) * (N_t j : ℝ))⁻¹ * (B j).trace.re) =
        (Finset.univ.sup' Finset.univ_nonempty fun j ↦ (N_t j : ℝ)⁻¹ * (B j).trace.re) * x⁻¹ := by
      simp_rw [show ∀ j : Fin K, (-(-x) * (N_t j : ℝ))⁻¹ * (B j).trace.re =
        ((N_t j : ℝ)⁻¹ * (B j).trace.re) * x⁻¹ from fun j ↦ by rw [neg_neg, mul_inv]; ring]
      exact sup'_mul_const_of_nonneg Finset.univ Finset.univ_nonempty _ (inv_nonneg.mpr hx.le)
    have h2 : (Finset.univ.sup' Finset.univ_nonempty fun j ↦
        (-(-x) * (N_t j : ℝ))⁻¹ * (mcrOmegaTilde T P j).trace.re) =
        (Finset.univ.sup' Finset.univ_nonempty fun j ↦
          (N_t j : ℝ)⁻¹ * (mcrOmegaTilde T P j).trace.re) * x⁻¹ := by
      simp_rw [show ∀ j : Fin K, (-(-x) * (N_t j : ℝ))⁻¹ * (mcrOmegaTilde T P j).trace.re =
        ((N_t j : ℝ)⁻¹ * (mcrOmegaTilde T P j).trace.re) * x⁻¹ from fun j ↦ by
        rw [neg_neg, mul_inv]; ring]
      exact sup'_mul_const_of_nonneg Finset.univ Finset.univ_nonempty _ (inv_nonneg.mpr hx.le)
    rw [h1, h2, max_mul_of_nonneg _ _ (inv_nonneg.mpr hx.le)]
  have hb := resolventDelta_mem_box hB hB_tr (fun l ↦ mcrOmegaTilde_posSemidef hT hP l)
    (fun l ↦ (trace_mcrOmegaTilde_re T hP l).symm ▸ hTP_tr l) hNt (neg_lt_zero.mpr hx) k
  have hL0 := (resolventLowerBound_pos_and_le hB_tr
    (fun l ↦ (trace_mcrOmegaTilde_re T hP l).symm ▸ hTP_tr l) hNt (neg_lt_zero.mpr hx)).1.le
  rw [mcrDelta_def, mcrDeltaTilde_def, ← hU_eq]
  exact ⟨hL0.trans hb.1.1, hb.1.2, hL0.trans hb.2.1, hb.2.2⟩

/-- Vanishing at `+∞`: `mcrDetEquivRateAt B T C x V → 0` as `x → +∞`. -/
theorem tendsto_mcrDetEquivRateAt_atTop {K N_r : ℕ} [NeZero K] {N_t d : Fin K → ℕ}
    {B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ}
    (hB : ∀ k, (B k).PosSemidef) (hB_tr : ∀ k, 0 < (B k).trace.re)
    {T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ} (hT : ∀ k, (T k).PosSemidef)
    {C : Matrix (FeatIdx K d) (FeatIdx K d) ℂ} (hC : C.PosSemidef)
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ)
    (hTP_tr : ∀ k, 0 < (blockTxCorr T k * precodedCov C V).trace.re)
    (hNt : ∀ k, 0 < N_t k) :
    Tendsto (fun x : ℝ ↦ mcrDetEquivRateAt B T C x V) atTop (𝓝 0) := by
  let P := precodedCov C V
  obtain ⟨C₀, _, hbox⟩ := mcrDelta_box_upper hB hB_tr hT hC V hTP_tr hNt
  have hC₀_tend : Tendsto (fun x : ℝ ↦ C₀ * x⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C₀)).mul tendsto_inv_atTop_zero
  have hδ_tend : ∀ k : Fin K, Tendsto (fun x : ℝ ↦ mcrDelta B T P x k) atTop (𝓝 0) := fun k ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC₀_tend
      ((eventually_gt_atTop 0).mono fun x hx ↦ (hbox x hx k).1)
      ((eventually_gt_atTop 0).mono fun x hx ↦ (hbox x hx k).2.1)
  have hδt_tend : ∀ k : Fin K, Tendsto (fun x : ℝ ↦ mcrDeltaTilde B T P x k) atTop (𝓝 0) :=
    fun k ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC₀_tend
      ((eventually_gt_atTop 0).mono fun x hx ↦ (hbox x hx k).2.2.1)
      ((eventually_gt_atTop 0).mono fun x hx ↦ (hbox x hx k).2.2.2)
  have hlog1 : Tendsto (fun x : ℝ ↦
      Real.log (1 + ∑ k : Fin K, (mcrDeltaTilde B T P x k : ℂ) • B k).det.re) atTop (𝓝 0) := by
    have hm : Tendsto (fun x : ℝ ↦
        (1 : Matrix (Fin N_r) (Fin N_r) ℂ) + ∑ k : Fin K, (mcrDeltaTilde B T P x k : ℂ) • B k)
        atTop (𝓝 1) := by
      have hs : Tendsto (fun x : ℝ ↦ ∑ k : Fin K, (mcrDeltaTilde B T P x k : ℂ) • B k)
          atTop (𝓝 0) := by
        simpa using tendsto_finset_sum' Finset.univ fun k _ ↦
          (Complex.continuous_ofReal.continuousAt.tendsto.comp (hδt_tend k)).smul_const (B k)
      simpa using tendsto_const_nhds.add hs
    have hdet : Tendsto (fun x : ℝ ↦
        (1 + ∑ k : Fin K, (mcrDeltaTilde B T P x k : ℂ) • B k).det.re) atTop (𝓝 1) := by
      simpa [Function.comp_def] using ((Complex.continuous_re.comp
        (Continuous.matrix_det continuous_id)).continuousAt.tendsto).comp hm
    rw [← Real.log_one]; exact (Real.continuousAt_log one_ne_zero).tendsto.comp hdet
  have hlog2 : Tendsto (fun x : ℝ ↦
      Real.log (1 + blockDeltaMat T (mcrDelta B T P x) * P).det.re) atTop (𝓝 0) := by
    have hm : Tendsto (fun x : ℝ ↦ 1 + blockDeltaMat T (mcrDelta B T P x) * P) atTop (𝓝 1) := by
      have hd : Tendsto (fun x : ℝ ↦ blockDeltaMat T (mcrDelta B T P x)) atTop (𝓝 0) := by
        simp_rw [blockDeltaMat_eq_sum_blockTxCorr]
        simpa using tendsto_finset_sum' Finset.univ fun k _ ↦
          (Complex.continuous_ofReal.continuousAt.tendsto.comp (hδ_tend k)).smul_const
            (blockTxCorr T k)
      simpa using tendsto_const_nhds.add (hd.mul_const P)
    have hdet : Tendsto (fun x : ℝ ↦
        (1 + blockDeltaMat T (mcrDelta B T P x) * P).det.re) atTop (𝓝 1) := by
      simpa [Function.comp_def] using ((Complex.continuous_re.comp
        (Continuous.matrix_det continuous_id)).continuousAt.tendsto).comp hm
    rw [← Real.log_one]; exact (Real.continuousAt_log one_ne_zero).tendsto.comp hdet
  have hsum_tend : Tendsto (fun x : ℝ ↦
      ∑ k : Fin K, x * (N_t k : ℝ) * mcrDelta B T P x k * mcrDeltaTilde B T P x k) atTop (𝓝 0) := by
    suffices hterm : ∀ k : Fin K, Tendsto (fun x : ℝ ↦
        x * (N_t k : ℝ) * mcrDelta B T P x k * mcrDeltaTilde B T P x k) atTop (𝓝 0) by
      simpa using tendsto_finset_sum' Finset.univ fun k _ ↦ hterm k
    intro k
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := (N_t k : ℝ) * C₀ ^ 2)).mul tendsto_inv_atTop_zero)
      ((eventually_gt_atTop 0).mono fun x hx ↦ by
        have hb := hbox x hx k
        exact mul_nonneg (mul_nonneg (mul_nonneg hx.le (Nat.cast_nonneg _)) hb.1) hb.2.2.1)
      ((eventually_gt_atTop 0).mono fun x hx ↦ by
        have hb := hbox x hx k
        calc x * (N_t k : ℝ) * mcrDelta B T P x k * mcrDeltaTilde B T P x k
            ≤ x * (N_t k : ℝ) * (C₀ * x⁻¹) * (C₀ * x⁻¹) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hb.2.1 (by positivity)) hb.2.2.2
                hb.2.2.1 (by positivity)
          _ = ((N_t k : ℝ) * C₀ ^ 2) * x⁻¹ := by field_simp [hx.ne'])
  have heq : (fun x : ℝ ↦ mcrDetEquivRateAt B T C x V) = fun x : ℝ ↦
      Real.log (1 + ∑ k : Fin K, (mcrDeltaTilde B T P x k : ℂ) • B k).det.re +
        Real.log (1 + blockDeltaMat T (mcrDelta B T P x) * P).det.re -
        ∑ k : Fin K, x * (N_t k : ℝ) * mcrDelta B T P x k * mcrDeltaTilde B T P x k := by
    funext x; simp [mcrDetEquivRateAt_apply, detEquivRateRepaired_apply, P]
  rw [heq]; simpa using (hlog1.add hlog2).sub hsum_tend

private lemma integrableOn_Ioi_detEquiv_integrand {K N_r : ℕ} [NeZero K] {N_t d : Fin K → ℕ}
    {B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ}
    (hB : ∀ k, (B k).PosSemidef) (hB_tr : ∀ k, 0 < (B k).trace.re)
    {T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ} (hT : ∀ k, (T k).PosSemidef)
    {C : Matrix (FeatIdx K d) (FeatIdx K d) ℂ} (hC : C.PosSemidef)
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ)
    (hTP_tr : ∀ k, 0 < (blockTxCorr T k * precodedCov C V).trace.re)
    (hNt : ∀ k, 0 < N_t k) {σsq : ℝ} (hσ : 0 < σsq) :
    IntegrableOn (fun x : ℝ ↦ (N_r : ℝ) / x -
      (thetaReceive B (-x) (mcrDeltaTilde B T (precodedCov C V) x)).trace.re)
      (Set.Ioi σsq) volume := by
  let g : ℝ → ℝ := fun x ↦
    (N_r : ℝ) / x - (thetaReceive B (-x) (mcrDeltaTilde B T (precodedCov C V) x)).trace.re
  obtain ⟨C₀, _, hbox⟩ := mcrDelta_box_upper hB hB_tr hT hC V hTP_tr hNt
  have hdom : IntegrableOn (fun x : ℝ ↦ (C₀ * ∑ k : Fin K, (B k).trace.re) * x ^ (-2 : ℝ))
      (Set.Ioi σsq) volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hσ).const_mul _
  have hcont : ContinuousOn g (Set.Ioi σsq) := fun x hx ↦ by
    have hx_pos : 0 < x := hσ.trans hx
    have hcd := (contDiffAt_mcrDeltaPair_sigmaSq hB hB_tr hT (precodedCov_posSemidef hC V)
      hTP_tr hNt hx_pos).continuousAt.snd
    have hpos := ((isMcrFixedPoint_iff B T (precodedCov C V) x _ _).mp
      (isMcrFixedPoint_mcrDelta hB hB_tr hT (precodedCov_posSemidef hC V) hTP_tr hNt hx_pos)).1
    have h1S_pd : (1 + ∑ k : Fin K, (mcrDeltaTilde B T (precodedCov C V) x k : ℂ) • B k).PosDef :=
      Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_sum Finset.univ fun k _ ↦ by
        have h1' : (mcrDeltaTilde B T (precodedCov C V) x k : ℂ) • B k =
            mcrDeltaTilde B T (precodedCov C V) x k • B k := by ext i j; simp [Complex.real_smul]
        rw [h1']; exact (hB k).smul (hpos k).2.le)
    have hinv_cont := (contDiffAt_matrix_inv h1S_pd.isUnit).continuousAt
    have hsum_cont : ContinuousAt
        (fun t : ℝ ↦ 1 + ∑ k : Fin K, (mcrDeltaTilde B T (precodedCov C V) t k : ℂ) • B k) x := by
      refine continuousAt_const.add ?_
      have hk : ∀ k : Fin K, ContinuousAt
          (fun t : ℝ ↦ (mcrDeltaTilde B T (precodedCov C V) t k : ℂ) • B k) x := fun k ↦
        (Complex.continuous_ofReal.continuousAt.comp
          ((continuousAt_pi.mp hcd) k)).smul continuousAt_const
      fun_prop
    have hinv_t : ContinuousAt
        (fun t : ℝ ↦ (1 + ∑ k : Fin K, (mcrDeltaTilde B T (precodedCov C V) t k : ℂ) • B k)⁻¹) x :=
      hinv_cont.comp (x := x) hsum_cont
    have hmat : ContinuousAt (fun t : ℝ ↦
        thetaReceive B (-t) (mcrDeltaTilde B T (precodedCov C V) t)) x := by
      have hfun : (fun t : ℝ ↦ thetaReceive B (-t) (mcrDeltaTilde B T (precodedCov C V) t)) =
          fun t ↦ ((-(-t)⁻¹ : ℝ) : ℂ) •
            (1 + ∑ k : Fin K, (mcrDeltaTilde B T (precodedCov C V) t k : ℂ) • B k)⁻¹ := by
        funext t; rw [thetaReceive_def]
      rw [hfun]
      exact (Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_id.neg.inv₀ (neg_ne_zero.mpr hx_pos.ne')).neg).smul hinv_t
    have htr_cont : Continuous (fun M : Matrix (Fin N_r) (Fin N_r) ℂ ↦ M.trace.re) :=
      Complex.continuous_re.comp
        (Matrix.traceLinearMap (Fin N_r) ℂ ℂ).continuous_of_finiteDimensional
    exact ((continuousAt_const.div continuousAt_id hx_pos.ne').sub
      (htr_cont.continuousAt.comp hmat)).continuousWithinAt
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ ?_)
  have hx_pos : 0 < x := hσ.trans hx
  obtain ⟨hpos, hδ_eq, _⟩ := (isMcrFixedPoint_iff B T (precodedCov C V) x _ _).mp
    (isMcrFixedPoint_mcrDelta hB hB_tr hT (precodedCov_posSemidef hC V) hTP_tr hNt hx_pos)
  have h1 := deriv_mcrDetEquivRateAt_eq hB hB_tr hT hC V hTP_tr hNt hx_pos
  have heq : g x = ∑ k : Fin K, (N_t k : ℝ) * mcrDelta B T (precodedCov C V) x k *
      mcrDeltaTilde B T (precodedCov C V) x k := by linarith
  have hnn : 0 ≤ g x := by
    rw [heq]; exact Finset.sum_nonneg fun k _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hbox x hx_pos k).1) (hbox x hx_pos k).2.2.1
  rw [Real.norm_of_nonneg hnn, heq]
  calc ∑ k : Fin K, (N_t k : ℝ) * mcrDelta B T (precodedCov C V) x k *
        mcrDeltaTilde B T (precodedCov C V) x k
      ≤ ∑ k : Fin K, (x⁻¹ * (B k).trace.re) * (C₀ * x⁻¹) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hS_psd : (∑ l : Fin K,
            (mcrDeltaTilde B T (precodedCov C V) x l : ℂ) • B l).PosSemidef :=
          Matrix.posSemidef_sum Finset.univ fun l _ ↦ by
            have h1' : (mcrDeltaTilde B T (precodedCov C V) x l : ℂ) • B l =
                mcrDeltaTilde B T (precodedCov C V) x l • B l := by
                  ext i j; simp [Complex.real_smul]
            rw [h1']; exact (hB l).smul (hpos l).2.le
        have hinv : mcrThetaReceive B (mcrDeltaTilde B T (precodedCov C V) x) ≤ 1 := by
          rw [mcrThetaReceive_def]
          simpa using (Matrix.PosDef.one (n := Fin N_r) (R := ℂ)).inv_le_inv
            (by rw [Matrix.le_iff, add_sub_cancel_left]; exact hS_psd)
        have hsub : 0 ≤ (B k * (1 - mcrThetaReceive B
            (mcrDeltaTilde B T (precodedCov C V) x))).trace.re := by
          simpa using (hB k).re_trace_mul_nonneg (Matrix.le_iff.mp hinv)
        rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re] at hsub
        have hδ_le : (N_t k : ℝ) * mcrDelta B T (precodedCov C V) x k ≤
            x⁻¹ * (B k).trace.re := by
          rw [hδ_eq k]
          calc (N_t k : ℝ) * ((x * (N_t k : ℝ))⁻¹ *
                (B k * mcrThetaReceive B (mcrDeltaTilde B T (precodedCov C V) x)).trace.re)
              = x⁻¹ * (B k * mcrThetaReceive B
                  (mcrDeltaTilde B T (precodedCov C V) x)).trace.re := by
                field_simp [hx_pos.ne', (Nat.cast_pos.mpr (hNt k)).ne']
            _ ≤ x⁻¹ * (B k).trace.re :=
                mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hx_pos.le)
        exact mul_le_mul hδ_le (hbox x hx_pos k).2.2.2 (hbox x hx_pos k).2.2.1
          (mul_nonneg (inv_nonneg.mpr hx_pos.le) (Complex.nonneg_iff.mp (hB k).trace_nonneg).1)
    _ = (C₀ * ∑ k : Fin K, (B k).trace.re) * x ^ (-2 : ℝ) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, Real.rpow_neg hx_pos.le, Real.rpow_two]; ring

/-- Fundamental theorem of calculus integral representation of `mcrDetEquivRateAt B T C σsq V`
(`appendix-de-proof.tex:137`). -/
theorem mcrDetEquivRateAt_eq_integral_Ioi {K N_r : ℕ} [NeZero K] {N_t d : Fin K → ℕ}
    {B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ}
    (hB : ∀ k, (B k).PosSemidef) (hB_tr : ∀ k, 0 < (B k).trace.re)
    {T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ} (hT : ∀ k, (T k).PosSemidef)
    {C : Matrix (FeatIdx K d) (FeatIdx K d) ℂ} (hC : C.PosSemidef)
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ)
    (hTP_tr : ∀ k, 0 < (blockTxCorr T k * precodedCov C V).trace.re)
    (hNt : ∀ k, 0 < N_t k) {σsq : ℝ} (hσ : 0 < σsq) :
    mcrDetEquivRateAt B T C σsq V =
      ∫ x in Set.Ioi σsq, ((N_r : ℝ) / x -
        (thetaReceive B (-x) (mcrDeltaTilde B T (precodedCov C V) x)).trace.re) := by
  have hderiv : ∀ x ∈ Set.Ici σsq, HasDerivAt (fun t : ℝ ↦ mcrDetEquivRateAt B T C t V)
      (-((N_r : ℝ) / x -
        (thetaReceive B (-x) (mcrDeltaTilde B T (precodedCov C V) x)).trace.re)) x :=
    fun x hx ↦ by
      have hx_pos : 0 < x := lt_of_lt_of_le hσ hx
      rw [← deriv_mcrDetEquivRateAt_eq hB hB_tr hT hC V hTP_tr hNt hx_pos]
      exact hasDerivAt_mcrDetEquivRateAt hB hB_tr hT hC V hTP_tr hNt hx_pos
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_Ioi_detEquiv_integrand hB hB_tr hT hC V hTP_tr hNt hσ).neg
    (tendsto_mcrDetEquivRateAt_atTop hB hB_tr hT hC V hTP_tr hNt)
  rw [zero_sub] at hftc
  have hneg := congrArg Neg.neg hftc
  simp only [MeasureTheory.integral_neg, neg_neg] at hneg
  exact hneg.symm

private lemma continuous_sumFactorMatrix_fn {K N_r : ℕ} {N_t : Fin K → ℕ} {ιt : Type*}
    (A : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ)
    (Atilde : ∀ k, Matrix (Fin (N_t k)) ιt ℂ) :
    Continuous (fun X : ∀ k, Matrix (Fin N_r) (Fin (N_t k)) ℂ ↦ sumFactorMatrix A X Atilde) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [sumFactorMatrix_apply, Matrix.mul_apply]
  refine continuous_finsetSum Finset.univ fun _ _ ↦ continuous_finsetSum Finset.univ fun _ _ ↦ ?_
  refine (continuous_finsetSum Finset.univ fun _ _ ↦ ?_).mul continuous_const
  exact continuous_const.mul ((continuous_apply _).comp ((continuous_apply _).comp
    (continuous_apply _)))

private lemma continuous_sumFactorMatrix_mul_conjTranspose {K N_r : ℕ} {N_t : Fin K → ℕ}
    {ιt : Type*} [Fintype ιt] (A : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ)
    (Atilde : ∀ k, Matrix (Fin (N_t k)) ιt ℂ) :
    Continuous (fun X : ∀ k, Matrix (Fin N_r) (Fin (N_t k)) ℂ ↦
      sumFactorMatrix A X Atilde * (sumFactorMatrix A X Atilde)ᴴ) := by
  have hZ := continuous_sumFactorMatrix_fn A Atilde
  exact hZ.matrix_mul hZ.matrix_conjTranspose

private lemma integrable_frobSq_sumFactorMatrix_mcr {K N_r : ℕ} {N_t : Fin K → ℕ}
    {ιt : Type*} [Fintype ιt] (A : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ)
    (Atilde : ∀ k, Matrix (Fin (N_t k)) ιt ℂ) :
    Integrable (fun X ↦ frobSq (sumFactorMatrix A X Atilde))
      (stochGaussianMeasure (fun _ : Fin K ↦ N_r) N_t) := by
  rw [show (fun X ↦ frobSq (sumFactorMatrix A X Atilde)) =
      fun X ↦ ∑ i : Fin N_r, ∑ j : ιt, ‖sumFactorMatrix A X Atilde i j‖ ^ 2 from
    funext fun X ↦ frobSq_eq_sum _]
  exact integrable_finset_sum_fun Finset.univ fun i _ ↦
    integrable_finset_sum_fun Finset.univ fun j _ ↦
      (memLp_sumFactorMatrix_entry A Atilde i j 2 (by simp)).norm.integrable_sq

/-- Integrability of the Gaussian MCR² coding-rate term `X ↦ log det(I + σ⁻² Z(X) Z(X)^H)`
under `stochGaussianMeasure`. -/
theorem integrable_mcrRateTerm_sumFactorMatrix {K N_r : ℕ} {N_t : Fin K → ℕ}
    (A : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ)
    (Atilde : ∀ k, Matrix (Fin (N_t k)) (TxIdx K N_t) ℂ)
    {σsq : ℝ} (hσ : 0 < σsq) :
    Integrable (fun X : ∀ k, Matrix (Fin N_r) (Fin (N_t k)) ℂ ↦
      Real.log (1 + (σsq : ℂ)⁻¹ •
        (sumFactorMatrix A X Atilde * (sumFactorMatrix A X Atilde)ᴴ)).det.re)
      (stochGaussianMeasure (fun _ : Fin K ↦ N_r) N_t) := by
  let g : (∀ k, Matrix (Fin N_r) (Fin (N_t k)) ℂ) → ℝ := fun X ↦
    Real.log (1 + (σsq : ℂ)⁻¹ •
      (sumFactorMatrix A X Atilde * (sumFactorMatrix A X Atilde)ᴴ)).det.re
  have hg_cont : Continuous g := by
    have hsmul : Continuous (fun X : ∀ k, Matrix (Fin N_r) (Fin (N_t k)) ℂ ↦
        (σsq : ℂ)⁻¹ • (sumFactorMatrix A X Atilde * (sumFactorMatrix A X Atilde)ᴴ)) :=
      (continuous_sumFactorMatrix_mul_conjTranspose A Atilde).const_smul (σsq : ℂ)⁻¹
    have hdet : Continuous (fun X ↦ (1 + (σsq : ℂ)⁻¹ •
        (sumFactorMatrix A X Atilde * (sumFactorMatrix A X Atilde)ᴴ)).det.re) :=
      Complex.continuous_re.comp ((Continuous.matrix_det continuous_id).comp
        (continuous_const.add hsmul))
    refine continuous_iff_continuousAt.mpr fun X ↦ ?_
    have hG := Matrix.posSemidef_self_mul_conjTranspose (sumFactorMatrix A X Atilde)
    have hpos : 0 < (1 + (σsq : ℂ)⁻¹ •
        (sumFactorMatrix A X Atilde * (sumFactorMatrix A X Atilde)ᴴ)).det.re := by
      have h1 : (1 + ((σsq⁻¹ : ℝ) : ℂ) •
          (sumFactorMatrix A X Atilde * (sumFactorMatrix A X Atilde)ᴴ)).PosDef :=
        Matrix.PosDef.one.add_posSemidef (by
          have h2 : ((σsq⁻¹ : ℝ) : ℂ) •
              (sumFactorMatrix A X Atilde * (sumFactorMatrix A X Atilde)ᴴ) =
              σsq⁻¹ • (sumFactorMatrix A X Atilde * (sumFactorMatrix A X Atilde)ᴴ) := by
            ext i j; simp [Complex.real_smul]
          rw [h2]; exact hG.smul (inv_nonneg.mpr hσ.le))
      simpa using (Complex.pos_iff.mp h1.det_pos).1
    exact (hdet.continuousAt (x := X)).log hpos.ne'
  refine ((integrable_frobSq_sumFactorMatrix_mcr A Atilde).const_mul σsq⁻¹).mono'
    hg_cont.aestronglyMeasurable (Eventually.of_forall fun X ↦ ?_)
  have hG := Matrix.posSemidef_self_mul_conjTranspose (sumFactorMatrix A X Atilde)
  have hnonneg : 0 ≤ g X := by
    dsimp only [g]; rw [log_det_one_add_eq_sum_eigenvalues hG hσ]
    exact Finset.sum_nonneg fun i _ ↦
      Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (hG.eigenvalues_nonneg i) hσ.le))
  rw [Real.norm_of_nonneg hnonneg]
  dsimp only [g]; rw [log_det_one_add_eq_sum_eigenvalues hG hσ]
  have htr_eig : (sumFactorMatrix A X Atilde * (sumFactorMatrix A X Atilde)ᴴ).trace.re =
      ∑ i : Fin N_r, hG.isHermitian.eigenvalues i := by
    rw [hG.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Complex.ofReal_re _
  calc ∑ i : Fin N_r, Real.log (1 + hG.isHermitian.eigenvalues i / σsq)
      ≤ ∑ i : Fin N_r, hG.isHermitian.eigenvalues i / σsq :=
        Finset.sum_le_sum fun i _ ↦
          (Real.log_le_sub_one_of_pos (by have := hG.eigenvalues_nonneg i; positivity)).trans_eq
            (add_sub_cancel_left 1 _)
    _ = σsq⁻¹ * frobSq (sumFactorMatrix A X Atilde) := by
        rw [frobSq_def, Matrix.trace_mul_comm, htr_eig, ← Finset.sum_div, div_eq_inv_mul]

/-- Fubini/Tonelli swap and triangle bound comparing `expectedMcrRateTerm` and `mcrDetEquivRateAt`
(`appendix-de-proof.tex:116-120`). -/
theorem abs_expectedMcrRateTerm_sub_mcrDetEquivRateAt_le_integral {K N_r : ℕ} [NeZero K]
    {N_t d : Fin K → ℕ} {β : Fin K → ℝ} (hβ : ∀ k, 0 ≤ β k)
    {R : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ} (hR : ∀ k, (R k).PosSemidef)
    (hB_tr : ∀ k, 0 < (effectiveRxCorr (β k) (R k)).trace.re)
    {T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ} (hT : ∀ k, (T k).PosSemidef)
    {C : Matrix (FeatIdx K d) (FeatIdx K d) ℂ} (hC : C.PosSemidef)
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ)
    (hTP_tr : ∀ k, 0 < (blockTxCorr T k * precodedCov C V).trace.re)
    (hNt : ∀ k, 0 < N_t k) {σsq : ℝ} (hσ : 0 < σsq) :
    |expectedMcrRateTerm β R T C V σsq -
        mcrDetEquivRateAt (fun k ↦ effectiveRxCorr (β k) (R k)) T C σsq V| ≤
      ∫ x in Set.Ioi σsq,
        |((∫ X, resolventMat (sumFactorMatrix
            (mcrLeftFactor fun k ↦ effectiveRxCorr (β k) (R k)) X
            (mcrRightFactor T (precodedCov C V))) (-x)
            ∂stochGaussianMeasure (fun _ : Fin K ↦ N_r) N_t) -
          thetaReceive (fun k ↦ effectiveRxCorr (β k) (R k)) (-x)
            (mcrDeltaTilde (fun k ↦ effectiveRxCorr (β k) (R k)) T
              (precodedCov C V) x)).trace.re| := by
  let B := fun k ↦ effectiveRxCorr (β k) (R k)
  let A := mcrLeftFactor B
  let Atilde := mcrRightFactor T (precodedCov C V)
  let μ := stochGaussianMeasure (fun _ : Fin K ↦ N_r) N_t
  change |expectedMcrRateTerm β R T C V σsq - mcrDetEquivRateAt B T C σsq V| ≤
    ∫ x in Set.Ioi σsq, |((∫ X, resolventMat (sumFactorMatrix A X Atilde) (-x) ∂μ) -
      thetaReceive B (-x) (mcrDeltaTilde B T (precodedCov C V) x)).trace.re|
  have hB : ∀ k, (B k).PosSemidef := fun k ↦ effectiveRxCorr_posSemidef (hβ k) (hR k)
  let ν : Measure ℝ := volume.restrict (Set.Ioi σsq)
  let g : (∀ k : Fin K, Matrix (Fin N_r) (Fin (N_t k)) ℂ) → ℝ → ℝ := fun X x ↦
    (N_r : ℝ) / x - (resolventMat (sumFactorMatrix A X Atilde) (-x)).trace.re
  have hZZh := continuous_sumFactorMatrix_mul_conjTranspose A Atilde
  have hg_cont : ContinuousOn (Function.uncurry g) (Set.univ ×ˢ Set.Ioi σsq) :=
    fun ⟨X₀, x₀⟩ hx₀ ↦ by
    have hx_pos : 0 < x₀ := hσ.trans hx₀.2
    have hM : Continuous (fun p : (∀ k, Matrix (Fin N_r) (Fin (N_t k)) ℂ) × ℝ ↦
        (((-(-p.2) : ℝ) : ℂ) • (1 : Matrix (Fin N_r) (Fin N_r) ℂ) +
          sumFactorMatrix A p.1 Atilde * (sumFactorMatrix A p.1 Atilde)ᴴ)) :=
      ((Complex.continuous_ofReal.comp continuous_snd.neg.neg).smul continuous_const).add
        (hZZh.comp continuous_fst)
    have hpd := posDef_neg_smul_add_mul_conjTranspose
      (sumFactorMatrix A X₀ Atilde) (neg_lt_zero.mpr hx_pos)
    have hinv_cont := (contDiffAt_matrix_inv hpd.isUnit).continuousAt
    have hQ : ContinuousAt (fun p : (∀ k, Matrix (Fin N_r) (Fin (N_t k)) ℂ) × ℝ ↦
        resolventMat (sumFactorMatrix A p.1 Atilde) (-p.2)) (X₀, x₀) := by
      have h1 : ContinuousAt (fun p : (∀ k, Matrix (Fin N_r) (Fin (N_t k)) ℂ) × ℝ ↦
          ((((-(-p.2) : ℝ) : ℂ) • (1 : Matrix (Fin N_r) (Fin N_r) ℂ) +
            sumFactorMatrix A p.1 Atilde * (sumFactorMatrix A p.1 Atilde)ᴴ))⁻¹) (X₀, x₀) :=
        hinv_cont.comp (x := (X₀, x₀)) (hM.continuousAt (x := (X₀, x₀)))
      simpa only [resolventMat_def] using h1
    have htr_cont : Continuous (fun M : Matrix (Fin N_r) (Fin N_r) ℂ ↦ M.trace.re) :=
      Complex.continuous_re.comp
        (Matrix.traceLinearMap (Fin N_r) ℂ ℂ).continuous_of_finiteDimensional
    exact ((continuousAt_const.div continuousAt_snd hx_pos.ne').sub
      (htr_cont.continuousAt.comp hQ)).continuousWithinAt
  have hinv2_int : Integrable (fun x : ℝ ↦ x ^ (-2 : ℝ)) ν :=
    integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hσ
  have hae_snd : ∀ᵐ p ∂(μ.prod ν), p.2 ∈ Set.Ioi σsq :=
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae (ae_restrict_mem measurableSet_Ioi)
  have hg_prod_int : Integrable (Function.uncurry g) (μ.prod ν) := by
    have haesm : AEStronglyMeasurable (Function.uncurry g) (μ.prod ν) := by
      have huniv : (μ.prod ν).restrict (Set.univ ×ˢ Set.Ioi σsq) = μ.prod ν := by
        rw [Measure.restrict_eq_self_of_ae_mem]
        exact hae_snd.mono fun p hp ↦ ⟨trivial, hp⟩
      rw [← huniv]
      exact hg_cont.aestronglyMeasurable (MeasurableSet.univ.prod measurableSet_Ioi)
    refine ((integrable_frobSq_sumFactorMatrix_mcr A Atilde).mul_prod hinv2_int).mono' haesm ?_
    refine hae_snd.mono fun p hp ↦ ?_
    have hx_pos : 0 < p.2 := hσ.trans hp
    dsimp only [Function.uncurry]
    rw [Real.norm_of_nonneg (mcr_integrand_nonneg _ hx_pos)]
    exact (mcr_integrand_le_frobSq_div_sq _ hx_pos).trans_eq
      (by rw [Real.rpow_neg hx_pos.le, Real.rpow_two, div_eq_mul_inv])
  have hswap : expectedMcrRateTerm β R T C V σsq = ∫ x in Set.Ioi σsq, ∫ X, g X x ∂μ := by
    rw [expectedMcrRateTerm_eq_integral_stochGaussianMeasure hβ hR hT hC V σsq]
    have hfun : (fun X : ∀ k : Fin K, Matrix (Fin N_r) (Fin (N_t k)) ℂ ↦
        Real.log (1 + (σsq : ℂ)⁻¹ •
          (sumFactorMatrix A X Atilde * (sumFactorMatrix A X Atilde)ᴴ)).det.re) =
        fun X ↦ ∫ x in Set.Ioi σsq, g X x := funext fun X ↦
      log_det_one_add_mul_conjTranspose_eq_integral_Ioi (sumFactorMatrix A X Atilde) hσ
    rw [hfun]
    exact MeasureTheory.integral_integral_swap hg_prod_int
  have hQ_int : ∀ x : ℝ, 0 < x →
      Integrable (fun X ↦ resolventMat (sumFactorMatrix A X Atilde) (-x)) μ := fun x hx ↦ by
    have hcont : Continuous (fun X ↦ resolventMat (sumFactorMatrix A X Atilde) (-x)) := by
      simp_rw [resolventMat_def]
      refine continuous_iff_continuousAt.mpr fun X ↦ ?_
      have hpd := posDef_neg_smul_add_mul_conjTranspose
        (sumFactorMatrix A X Atilde) (neg_lt_zero.mpr hx)
      have hinv := (contDiffAt_matrix_inv hpd.isUnit).continuousAt
      exact hinv.comp (x := X) ((continuous_const.add hZZh).continuousAt (x := X))
    refine Integrable.of_bound hcont.aestronglyMeasurable x⁻¹ (Eventually.of_forall fun X ↦ ?_)
    simpa [abs_of_pos hx] using l2_opNorm_resolventMat_le
      (sumFactorMatrix A X Atilde) (neg_lt_zero.mpr hx)
  have hinner : ∀ x : ℝ, 0 < x →
      ∫ X, g X x ∂μ =
        (N_r : ℝ) / x - (∫ X, resolventMat (sumFactorMatrix A X Atilde) (-x) ∂μ).trace.re :=
    fun x hx ↦ by
      let L : Matrix (Fin N_r) (Fin N_r) ℂ →L[ℝ] ℝ := Complex.reCLM.comp (Matrix.traceCLM (Fin N_r))
      have hsub : ∀ X, g X x =
          (N_r : ℝ) / x - L (resolventMat (sumFactorMatrix A X Atilde) (-x)) := fun _ ↦ rfl
      simp_rw [hsub]
      rw [integral_sub (integrable_const _) (L.integrable_comp (hQ_int x hx)), integral_const,
        probReal_univ, one_smul]
      congr 1; exact L.integral_comp_comm (hQ_int x hx)
  have hint_det : Integrable (fun x : ℝ ↦ (N_r : ℝ) / x -
      (thetaReceive B (-x) (mcrDeltaTilde B T (precodedCov C V) x)).trace.re) ν :=
    integrableOn_Ioi_detEquiv_integrand hB hB_tr hT hC V hTP_tr hNt hσ
  rw [hswap, mcrDetEquivRateAt_eq_integral_Ioi hB hB_tr hT hC V hTP_tr hNt hσ]
  change |(∫ x, ∫ X, g X x ∂μ ∂ν) - ∫ x, ((N_r : ℝ) / x -
    (thetaReceive B (-x) (mcrDeltaTilde B T (precodedCov C V) x)).trace.re) ∂ν| ≤ _
  have hleft_int : Integrable (fun x ↦ ∫ X, g X x ∂μ) ν := by
    simpa only [Function.uncurry] using hg_prod_int.integral_prod_right
  rw [← integral_sub hleft_int hint_det]
  have hcongr : ∫ x, ((∫ X, g X x ∂μ) - ((N_r : ℝ) / x -
      (thetaReceive B (-x) (mcrDeltaTilde B T (precodedCov C V) x)).trace.re)) ∂ν =
      ∫ x, -((∫ X, resolventMat (sumFactorMatrix A X Atilde) (-x) ∂μ) -
        thetaReceive B (-x) (mcrDeltaTilde B T (precodedCov C V) x)).trace.re ∂ν := by
    refine integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ ?_)
    dsimp only
    rw [hinner x (hσ.trans hx), Matrix.trace_sub, Complex.sub_re]; ring
  rw [hcongr]
  exact abs_integral_le_integral_abs.trans_eq
    (integral_congr_ae (Eventually.of_forall fun x ↦ abs_neg _))


end

end Papers.arxiv_2607_17877

end
