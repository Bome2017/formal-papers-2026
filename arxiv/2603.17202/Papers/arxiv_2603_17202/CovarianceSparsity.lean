module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyu Qiu, Filippos Fotiadis, Xinjie Liu,
   Christian Ellis, Jesse Milzman, Wesley Suttle, Ufuk Topcu, David Fridovich-Keil,
   "Linear-Quadratic Gaussian Games with Distributed Sparse Estimation", arXiv:2603.17202 (v1),
   https://arxiv.org/abs/2603.17202. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_17202.Model
public import Papers.arxiv_2603_17202.ErrorPropagation
public import Papers.arxiv_2603_17202.GroupLassoConic
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import PaperLib.LinearAlgebra.Matrix.MatrixSpectral
public import Mathlib.Analysis.InnerProductSpace.SingularValues

import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
import PaperLib.Analysis.Matrix.SubmatrixSingularValues
import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Frobenius
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Covariance–Sparsity Trade-Off and Reset Threshold Analysis
Section III.E (`Covariance-Sparsity Trade-Off`, Theorem 1) of Qiu et al. (`arXiv:2603.17202v1`),
with `thm1_case2_mixed_support_counterexample` refuting Case 2 (`\label{eqn:k=0}`).
-/

@[expose] public section
namespace Papers.arxiv_2603_17202
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Extremal singular values and positive-semidefinite matrix bounds -/

section
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
/-- Largest singular value `σ_max(A) = σ_0(A)` of a real matrix. -/
noncomputable abbrev sigmaMax (A : Matrix m n ℝ) : ℝ :=
  (Matrix.toEuclideanLin A).singularValues 0
theorem sigmaMax_def (A : Matrix m n ℝ) :
    sigmaMax A = (Matrix.toEuclideanLin A).singularValues 0 := rfl
/-- Smallest (domain-minimum) singular value `σ_min(A)` of a real matrix. -/
noncomputable abbrev sigmaMin (A : Matrix m n ℝ) : ℝ := Matrix.minSingularValue A
theorem sigmaMin_def (A : Matrix m n ℝ) : sigmaMin A =
    (Matrix.toEuclideanLin A).singularValues (Fintype.card n - 1) := Matrix.minSingularValue_def A
end

private lemma singularValues_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (i : Fin (Fintype.card ι)) :
    (Matrix.toEuclideanLin A).singularValues i = hA.isHermitian.eigenvalues₀ i := by
  let T := Matrix.toEuclideanLin A
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  have hadj : T.adjoint = T := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hA.isHermitian.eq]
  have heig : ∀ r, (T.adjoint ∘ₗ T) (b r) =
      ((hT.eigenvalues finrank_euclideanSpace r) ^ 2 : ℝ) • b r := fun r ↦ by
    dsimp only [b]; rw [hadj, LinearMap.comp_apply,
      hT.apply_eigenvectorBasis finrank_euclideanSpace r, map_smul,
      hT.apply_eigenvectorBasis finrank_euclideanSpace r, smul_smul,
      RCLike.real_smul_eq_coe_smul (K := ℝ), RCLike.ofReal_real_eq_id, ← sq]; simp only [id_eq]
  have hanti : Antitone (fun r ↦ (hT.eigenvalues finrank_euclideanSpace r) ^ 2) := fun r s h ↦ by
    have h1 : 0 ≤ hT.eigenvalues finrank_euclideanSpace s := hA.eigenvalues₀_nonneg s
    have h2 := hT.eigenvalues_antitone finrank_euclideanSpace h; nlinarith
  have hsq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    T.isSymmetric_adjoint_comp_self finrank_euclideanSpace b hanti heig
  have hnonneg : 0 ≤ hT.eigenvalues finrank_euclideanSpace i := hA.eigenvalues₀_nonneg i
  rw [T.singularValues_fin finrank_euclideanSpace i, congrFun hsq i, Real.sqrt_sq hnonneg]; rfl

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- For a nonempty real symmetric PSD matrix `A`, `σ_max(A) = λ_max(A)`. -/
theorem sigmaMax_eq_maxEigenvalue_of_posSemidef [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) : sigmaMax A = hA.isHermitian.maxEigenvalue := by
  rw [sigmaMax_def, singularValues_of_posSemidef hA ⟨0, Fintype.card_pos⟩]
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
  obtain ⟨i, hi⟩ := hA.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
  have hle : hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ hA.isHermitian.maxEigenvalue := by
    let v := hT.eigenvectorBasis finrank_euclideanSpace ⟨0, Fintype.card_pos⟩
    have hv_norm : ‖v‖ = 1 :=
      (hT.eigenvectorBasis finrank_euclideanSpace).norm_eq_one ⟨0, Fintype.card_pos⟩
    have hTv : Matrix.toEuclideanLin A v =
        hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ • v :=
      hT.apply_eigenvectorBasis finrank_euclideanSpace ⟨0, Fintype.card_pos⟩
    have hnonneg : 0 ≤ hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
      hA.eigenvalues₀_nonneg ⟨0, Fintype.card_pos⟩
    calc hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
        = ‖hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ • v‖ := by
          rw [norm_smul, Real.norm_of_nonneg hnonneg, hv_norm, mul_one]
      _ = ‖Matrix.toEuclideanLin A v‖ := by rw [hTv]
      _ ≤ Matrix.spectralNorm A * ‖v‖ := Matrix.norm_toEuclideanLin_le_spectralNorm A v
      _ = hA.isHermitian.maxEigenvalue := by
          rw [hv_norm, mul_one, Matrix.spectralNorm_eq_l2OpNorm, hA.l2_opNorm_eq_maxEigenvalue]
  have hge : hA.isHermitian.maxEigenvalue ≤ hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    rw [← hi]
    exact hT.eigenvalues_antitone finrank_euclideanSpace (Fin.zero_le _)
  exact le_antisymm hle hge
/-- For a nonempty real symmetric PSD matrix `A`, `σ_min(A) = λ_min(A)`. -/
theorem sigmaMin_eq_minEigenvalue_of_posSemidef [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) : sigmaMin A = hA.isHermitian.minEigenvalue := by
  rw [sigmaMin_def, Matrix.IsHermitian.minEigenvalue_eq_eigenvalues₀_last]
  exact singularValues_of_posSemidef hA ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
theorem sigmaMin_nonneg_of_posSemidef [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    0 ≤ sigmaMin A := (sigmaMin_eq_minEigenvalue_of_posSemidef hA).symm ▸
  hA.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hA
theorem sigmaMin_le_sigmaMax (A : Matrix ι ι ℝ) : sigmaMin A ≤ sigmaMax A := by
  rw [sigmaMin_def, sigmaMax_def]
  exact (Matrix.toEuclideanLin A).singularValues_antitone (Nat.zero_le _)
theorem sigmaMax_nonneg_of_posSemidef [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    0 ≤ sigmaMax A := (sigmaMin_nonneg_of_posSemidef hA).trans (sigmaMin_le_sigmaMax A)
theorem sigmaMin_add_ge_of_posSemidef [Nonempty ι] {A B : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) : sigmaMin A + sigmaMin B ≤ sigmaMin (A + B) := by
  rw [sigmaMin_eq_minEigenvalue_of_posSemidef hA, sigmaMin_eq_minEigenvalue_of_posSemidef hB,
    sigmaMin_eq_minEigenvalue_of_posSemidef (hA.add hB)]
  exact hA.isHermitian.le_minEigenvalue_add hB.isHermitian
theorem sigmaMax_add_le_of_posSemidef [Nonempty ι] {A B : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) : sigmaMax (A + B) ≤ sigmaMax A + sigmaMax B := by
  rw [sigmaMax_eq_maxEigenvalue_of_posSemidef (hA.add hB),
    sigmaMax_eq_maxEigenvalue_of_posSemidef hA, sigmaMax_eq_maxEigenvalue_of_posSemidef hB]
  exact hA.isHermitian.maxEigenvalue_add_le hB.isHermitian
theorem posDef_add_of_sigmaMin_pos [Nonempty ι] {A B : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hpos : 0 < sigmaMin A + sigmaMin B) : (A + B).PosDef :=
  (hA.add hB).isHermitian.posDef_iff_minEigenvalue_pos.mpr <|
    (sigmaMin_eq_minEigenvalue_of_posSemidef (hA.add hB)) ▸
      hpos.trans_le (sigmaMin_add_ge_of_posSemidef hA hB)
end

section
variable {m n m' n' : Type*} [Fintype m] [Fintype n] [Fintype m'] [Fintype n']

private lemma frobenius_norm_submatrix_equiv (A : Matrix m n ℝ) (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    ‖A.submatrix e₁ e₂‖ = ‖A‖ :=
  le_antisymm (Matrix.frobenius_norm_submatrix_le A e₁.injective e₂.injective) <| by
    have h := Matrix.frobenius_norm_submatrix_le (A.submatrix e₁ e₂)
      e₁.symm.injective e₂.symm.injective
    rwa [show (A.submatrix e₁ e₂).submatrix e₁.symm e₂.symm = A from by ext _ _; simp] at h

variable [DecidableEq n] [DecidableEq n']

private lemma singularValues_toEuclideanLin_submatrix_equiv
    (A : Matrix m n ℝ) (e₁ : m' ≃ m) (e₂ : n' ≃ n) (k : ℕ) :
    (A.submatrix e₁ e₂).toEuclideanLin.singularValues k = A.toEuclideanLin.singularValues k :=
  le_antisymm (Matrix.singularValues_submatrix_le A e₁.injective e₂.injective k) <| by
    have h := Matrix.le_singularValues_submatrix A e₁.injective e₂.injective k
    rwa [Fintype.card_congr e₁, Fintype.card_congr e₂, Nat.sub_self, Nat.sub_self,
      add_zero, add_zero] at h

theorem sigmaMax_submatrix_equiv (A : Matrix m n ℝ) (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    sigmaMax (A.submatrix e₁ e₂) = sigmaMax A := by
  rw [sigmaMax_def, singularValues_toEuclideanLin_submatrix_equiv, ← sigmaMax_def]
theorem sigmaMin_submatrix_equiv (A : Matrix m n ℝ) (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    sigmaMin (A.submatrix e₁ e₂) = sigmaMin A := by
  rw [sigmaMin_def, singularValues_toEuclideanLin_submatrix_equiv, Fintype.card_congr e₂,
    ← sigmaMin_def]
end

private lemma frobenius_norm_sq_eq_sum {a b : Type*} [Fintype a] [Fintype b]
    (X : Matrix a b ℝ) : ‖X‖ ^ 2 = ∑ i : a, ∑ j : b, X i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp

private lemma frobenius_norm_add_sq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (X Y : Matrix ι₁ ι₂ ℝ) : ‖X + Y‖ ^ 2 = ‖X‖ ^ 2 + 2 * (Xᵀ * Y).trace + ‖Y‖ ^ 2 := by
  simp only [frobenius_norm_sq_eq_sum, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, add_sq,
    Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset ι₂))]; ring
private lemma sum_sigmaMax_pos {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) (hS : (A + B).PosDef) :
    0 < sigmaMax A + sigmaMax B :=
  ((sigmaMax_eq_maxEigenvalue_of_posSemidef hS.posSemidef).symm ▸
    hS.minEigenvalue_pos.trans_le hS.isHermitian.minEigenvalue_le_maxEigenvalue).trans_le
    (sigmaMax_add_le_of_posSemidef hA hB)

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
/-- Submultiplicative bound `‖M * S⁻¹ * S⁻¹‖_F ≤ ‖M‖_F / σ_min(S)^2` for PD `S`. -/
theorem frobenius_mul_inv_sq_le {S : Matrix ι ι ℝ} (hS : S.PosDef) (M : Matrix ι ι ℝ) :
    ‖M * S⁻¹ * S⁻¹‖ ≤ ‖M‖ / sigmaMin S ^ 2 := by
  have hspec : Matrix.spectralNorm S⁻¹ = (sigmaMin S)⁻¹ := by
    rw [Matrix.spectralNorm_eq_l2OpNorm, hS.l2_opNorm_inv_eq_inv_minEigenvalue,
      ← sigmaMin_eq_minEigenvalue_of_posSemidef hS.posSemidef]
  rw [div_eq_mul_inv, sq, mul_inv, ← mul_assoc]
  exact (Matrix.frobenius_norm_mul_le_mul_spectralNorm (M * S⁻¹) S⁻¹).trans <| by
    rw [hspec]; exact mul_le_mul_of_nonneg_right ((Matrix.frobenius_norm_mul_le_mul_spectralNorm M
      S⁻¹).trans_eq (by rw [hspec])) (inv_nonneg.mpr (Matrix.minSingularValue_nonneg S))
/-- Lower Rayleigh bound `σ_min(A) / (σ_max(A) + σ_max(B)) ≤ ‖A (A + B)⁻¹ v‖₂` (`‖v‖ = 1`). -/
theorem sigmaMin_mul_inv_ge {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hS : (A + B).PosDef) (v : EuclideanSpace ℝ ι) (hv : ‖v‖ = 1) :
    sigmaMin A / (sigmaMax A + sigmaMax B) ≤ ‖Matrix.toEuclideanLin (A * (A + B)⁻¹) v‖ := by
  let S := A + B; let w : EuclideanSpace ℝ ι := Matrix.toEuclideanLin S⁻¹ v
  have hSw : Matrix.toEuclideanLin S w = v := WithLp.ofLp_injective 2 <| by
    change S *ᵥ (S⁻¹ *ᵥ v.ofLp) = v.ofLp; rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit), Matrix.one_mulVec]
  have hw_ge : 1 / (sigmaMax A + sigmaMax B) ≤ ‖w‖ := by
    rw [div_le_iff₀ (sum_sigmaMax_pos hA hB hS), mul_comm, ← hv, ← hSw]
    exact (Matrix.norm_toEuclideanLin_le_spectralNorm S w).trans (mul_le_mul_of_nonneg_right
      (by rw [Matrix.spectralNorm_eq_l2OpNorm, hS.posSemidef.l2_opNorm_eq_maxEigenvalue,
            ← sigmaMax_eq_maxEigenvalue_of_posSemidef hS.posSemidef]
          exact sigmaMax_add_le_of_posSemidef hA hB) (norm_nonneg w))
  rw [show Matrix.toEuclideanLin (A * S⁻¹) v = Matrix.toEuclideanLin A w from
    WithLp.ofLp_injective 2 <| by
      change (A * S⁻¹) *ᵥ v.ofLp = A *ᵥ (S⁻¹ *ᵥ v.ofLp); rw [Matrix.mulVec_mulVec],
    div_eq_mul_one_div]
  exact (mul_le_mul_of_nonneg_left hw_ge (Matrix.minSingularValue_nonneg A)).trans
    (Matrix.minSingularValue_mul_norm_le A w)
end

/-! ### 2. Interagent group lasso optimality, minimizer existence, and perturbation bound -/

/-- Extract the `ρ`-th sensor block column `K[ρ]` of `K : Matrix ι ι ℝ` under `e`. -/
def interagentBlock {ι : Type*} {P : ℕ} {sDim : Fin P → ℕ}
    (e : ((ρ : Fin P) × Fin (sDim ρ)) ≃ ι) (K : Matrix ι ι ℝ) (ρ : Fin P) :
    Matrix ι (Fin (sDim ρ)) ℝ := Matrix.of fun r c ↦ K r (e ⟨ρ, c⟩)

section
variable {ι : Type*} {P : ℕ} {sDim : Fin P → ℕ} (e : ((ρ : Fin P) × Fin (sDim ρ)) ≃ ι)
theorem interagentBlock_def (K : Matrix ι ι ℝ) (ρ : Fin P) :
    interagentBlock e K ρ = Matrix.of fun r c ↦ K r (e ⟨ρ, c⟩) := rfl
@[simp] theorem interagentBlock_apply (K : Matrix ι ι ℝ) (ρ : Fin P) (r : ι) (c : Fin (sDim ρ)) :
    interagentBlock e K ρ r c = K r (e ⟨ρ, c⟩) := rfl
@[simp] theorem interagentBlock_add (K₁ K₂ : Matrix ι ι ℝ) (ρ : Fin P) :
    interagentBlock e (K₁ + K₂) ρ = interagentBlock e K₁ ρ + interagentBlock e K₂ ρ := rfl
@[simp] theorem interagentBlock_sub (K₁ K₂ : Matrix ι ι ℝ) (ρ : Fin P) :
    interagentBlock e (K₁ - K₂) ρ = interagentBlock e K₁ ρ - interagentBlock e K₂ ρ := rfl
@[simp] theorem interagentBlock_neg (K : Matrix ι ι ℝ) (ρ : Fin P) :
    interagentBlock e (-K) ρ = -interagentBlock e K ρ := rfl
@[simp] theorem interagentBlock_smul (t : ℝ) (K : Matrix ι ι ℝ) (ρ : Fin P) :
    interagentBlock e (t • K) ρ = t • interagentBlock e K ρ := rfl
@[simp] theorem interagentBlock_zero (ρ : Fin P) : interagentBlock e 0 ρ = 0 := rfl
end

/-- Orthogonal Frobenius-norm decomposition: `‖K‖_F^2 = ∑ ρ, ‖K[ρ]‖_F^2`. -/
theorem frobenius_norm_sq_eq_sum_interagentBlock {ι : Type*} [Fintype ι] {P : ℕ}
    {sDim : Fin P → ℕ} (e : ((ρ : Fin P) × Fin (sDim ρ)) ≃ ι) (K : Matrix ι ι ℝ) :
    ‖K‖ ^ 2 = ∑ ρ : Fin P, ‖interagentBlock e K ρ‖ ^ 2 := by
  simp only [frobenius_norm_sq_eq_sum]
  simp_rw [fun r : ι ↦ show ∑ j : ι, (K r j) ^ 2 = ∑ ρ : Fin P, ∑ c : Fin (sDim ρ),
    (interagentBlock e K ρ r c) ^ 2 from by
      rw [← Equiv.sum_comp e (fun j ↦ (K r j) ^ 2), Fintype.sum_sigma]; rfl]
  rw [Finset.sum_comm]
/-- Each sensor block column satisfies `‖K[ρ]‖_F ≤ ‖K‖_F`. -/
theorem norm_interagentBlock_le {ι : Type*} [Fintype ι] {P : ℕ} {sDim : Fin P → ℕ}
    (e : ((ρ : Fin P) × Fin (sDim ρ)) ≃ ι) (K : Matrix ι ι ℝ) (ρ : Fin P) :
    ‖interagentBlock e K ρ‖ ≤ ‖K‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
  rw [frobenius_norm_sq_eq_sum_interagentBlock e K]
  exact Finset.single_le_sum (f := fun ρ' : Fin P ↦ ‖interagentBlock e K ρ'‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ρ)

section
variable {ι : Type*} {P : ℕ} {sDim : Fin P → ℕ} (e : ((ρ : Fin P) × Fin (sDim ρ)) ≃ ι)
private def singleInteragentBlock (ρ₀ : Fin P) (B : Matrix ι (Fin (sDim ρ₀)) ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun r j ↦ if h : (e.symm j).1 = ρ₀ then B r (h ▸ (e.symm j).2) else 0
private lemma interagentBlock_single_self (ρ₀ : Fin P) (B : Matrix ι (Fin (sDim ρ₀)) ℝ) :
    interagentBlock e (singleInteragentBlock e ρ₀ B) ρ₀ = B := by
  ext r c; simp only [interagentBlock_apply, singleInteragentBlock, Matrix.of_apply]
  have h := e.symm_apply_apply ⟨ρ₀, c⟩
  cases hp : e.symm (e ⟨ρ₀, c⟩) with | mk _ _ => rw [hp] at h; cases h; simp
private lemma interagentBlock_single_ne {ρ₀ ρ : Fin P} (hne : ρ ≠ ρ₀)
    (B : Matrix ι (Fin (sDim ρ₀)) ℝ) : interagentBlock e (singleInteragentBlock e ρ₀ B) ρ = 0 := by
  ext r c; simp [singleInteragentBlock, hne]
end

/-- Interagent group lasso objective `‖K (Σ + V) - Σ‖_F^2 + ∑ ρ, λ_ρ ‖K[ρ]‖_F`. -/
noncomputable def interagentGroupLassoObj {ι : Type*} [Fintype ι] {P : ℕ} {sDim : Fin P → ℕ}
    (SigmaPrior V : Matrix ι ι ℝ) (e : ((ρ : Fin P) × Fin (sDim ρ)) ≃ ι) (lam : Fin P → ℝ)
    (K : Matrix ι ι ℝ) : ℝ :=
  ‖K * (SigmaPrior + V) - SigmaPrior‖ ^ 2 + ∑ ρ : Fin P, lam ρ * ‖interagentBlock e K ρ‖
theorem interagentGroupLassoObj_def {ι : Type*} [Fintype ι] {P : ℕ} {sDim : Fin P → ℕ}
    (SigmaPrior V : Matrix ι ι ℝ) (e : ((ρ : Fin P) × Fin (sDim ρ)) ≃ ι) (lam : Fin P → ℝ)
    (K : Matrix ι ι ℝ) : interagentGroupLassoObj SigmaPrior V e lam K =
    ‖K * (SigmaPrior + V) - SigmaPrior‖ ^ 2 + ∑ ρ : Fin P, lam ρ * ‖interagentBlock e K ρ‖ := rfl

/-- Unification of `interagentGroupLassoObj` with `groupLassoObj` (`GroupLassoConic`). -/
theorem interagentGroupLassoObj_eq_groupLassoObj {ι : Type*} [Fintype ι] {n P : ℕ}
    {sDim : Fin P → ℕ} (SigmaPrior V : Matrix ι ι ℝ) (eRow : Fin n ≃ ι)
    (e : ((ρ : Fin P) × Fin (sDim ρ)) ≃ ι) (lam : Fin P → ℝ) (K : Matrix ι ι ℝ) :
    interagentGroupLassoObj SigmaPrior V e lam K = groupLassoObj ((SigmaPrior + V).submatrix e e)
      (SigmaPrior.submatrix eRow e) lam (K.submatrix eRow e) := by
  simp only [interagentGroupLassoObj_def, groupLassoObj_def,
    show (K.submatrix eRow e) * ((SigmaPrior + V).submatrix e e) - SigmaPrior.submatrix eRow e =
      (K * (SigmaPrior + V) - SigmaPrior).submatrix eRow e from by
      ext r q; simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.submatrix_apply]
      exact congrArg (· - _) (Fintype.sum_equiv e _ _ fun _ ↦ rfl),
    show ∀ ρ : Fin P, sensorColBlock (K.submatrix eRow e) ρ =
      (interagentBlock e K ρ).submatrix eRow (Equiv.refl _) from fun _ ↦ by ext _ _; rfl,
    frobenius_norm_submatrix_equiv]

/-- Existence of a global minimizer for `interagentGroupLassoObj`. -/
theorem exists_interagentGroupLasso_minimizer {ι : Type*} [Fintype ι] {P : ℕ} {sDim : Fin P → ℕ}
    {SigmaPrior V : Matrix ι ι ℝ} (hS : (SigmaPrior + V).PosDef)
    (e : ((ρ : Fin P) × Fin (sDim ρ)) ≃ ι) {lam : Fin P → ℝ} (hlam : ∀ ρ, 0 ≤ lam ρ) :
    ∃ KHat : Matrix ι ι ℝ, ∀ K, interagentGroupLassoObj SigmaPrior V e lam KHat ≤
      interagentGroupLassoObj SigmaPrior V e lam K := by
  classical
  let eRow : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  obtain ⟨KBar, hKBar⟩ := exists_groupLasso_minimizer (hS.submatrix e.injective).isUnit
    (SigmaPrior.submatrix eRow e) hlam
  refine ⟨KBar.submatrix eRow.symm e.symm, fun K ↦ ?_⟩
  rw [interagentGroupLassoObj_eq_groupLassoObj SigmaPrior V eRow e lam _, show
    (KBar.submatrix eRow.symm e.symm).submatrix eRow e = KBar from by ext _ _; simp,
    interagentGroupLassoObj_eq_groupLassoObj SigmaPrior V eRow e lam K]
  exact hKBar (K.submatrix eRow e)

private lemma trace_mul_symm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E S Δ : Matrix ι ι ℝ} (hS : S.IsSymm) :
    ((E * S)ᵀ * (Δ * S)).trace = ((E * S ^ 2)ᵀ * Δ).trace := by
  rw [show (E * S)ᵀ * (Δ * S) = S * (Eᵀ * Δ) * S by
      simp only [Matrix.transpose_mul, hS.eq, Matrix.mul_assoc], Matrix.trace_mul_cycle,
    show S * S * (Eᵀ * Δ) = (E * S ^ 2)ᵀ * Δ by
      simp only [sq, Matrix.transpose_mul, hS.eq, Matrix.mul_assoc]]
private lemma trace_grad_inner_block {ι : Type*} [Fintype ι] [DecidableEq ι] {P : ℕ}
    {sDim : Fin P → ℕ} (e : ((ρ : Fin P) × Fin (sDim ρ)) ≃ ι) {E S : Matrix ι ι ℝ}
    (hS : S.IsSymm) (ρ : Fin P) :
    ((E * S)ᵀ * (-(singleInteragentBlock e ρ (interagentBlock e (E * S ^ 2) ρ)) * S)).trace =
      -‖interagentBlock e (E * S ^ 2) ρ‖ ^ 2 := by
  let G := E * S ^ 2; let B := interagentBlock e G ρ; let Δ := -(singleInteragentBlock e ρ B)
  rw [trace_mul_symm_sq hS]; change (Gᵀ * Δ).trace = -‖B‖ ^ 2
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]; simp_rw [fun r : ι ↦ show ∑ j : ι, G r j * Δ r j = ∑ ρ' : Fin P,
    ∑ c : Fin (sDim ρ'), interagentBlock e G ρ' r c * interagentBlock e Δ ρ' r c from by
      rw [← Equiv.sum_comp e (fun j ↦ G r j * Δ r j), Fintype.sum_sigma]; rfl]
  rw [Finset.sum_comm, Finset.sum_eq_single ρ]
  · rw [show interagentBlock e Δ ρ = -B by simp [Δ, interagentBlock_single_self],
      frobenius_norm_sq_eq_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ by simp [B, interagentBlock_apply, sq]
  · intro ρ' _ hne; refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    simp [show Δ r (e ⟨ρ', c⟩) = 0 from by simp [Δ, singleInteragentBlock, hne]]
  · exact fun hmem ↦ (hmem (Finset.mem_univ ρ)).elim

/-- Directional first-order optimality: `‖((KHat - Σ (Σ + V)⁻¹) (Σ + V)^2)[ρ]‖_F ≤ λ_ρ / 2`. -/
theorem interagentGroupLasso_minimizer_grad_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : ℕ} {sDim : Fin P → ℕ} {SigmaPrior V : Matrix ι ι ℝ}
    (e : ((ρ : Fin P) × Fin (sDim ρ)) ≃ ι) {lam : Fin P → ℝ} (hlam : ∀ ρ, 0 ≤ lam ρ)
    (hS : (SigmaPrior + V).PosDef) {KHat : Matrix ι ι ℝ}
    (hmin : ∀ K, interagentGroupLassoObj SigmaPrior V e lam KHat ≤
      interagentGroupLassoObj SigmaPrior V e lam K)
    (ρ : Fin P) :
    ‖interagentBlock e ((KHat - SigmaPrior * (SigmaPrior + V)⁻¹) * (SigmaPrior + V) ^ 2) ρ‖ ≤
      lam ρ / 2 := by
  let S := SigmaPrior + V; let E := KHat - SigmaPrior * S⁻¹
  let B := interagentBlock e (E * S ^ 2) ρ; change ‖B‖ ≤ lam ρ / 2
  by_cases hB0 : ‖B‖ = 0; · rw [hB0]; exact div_nonneg (hlam ρ) (by norm_num)
  let Δ := -(singleInteragentBlock e ρ B)
  have hES : KHat * S - SigmaPrior = E * S := by rw [Matrix.sub_mul, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit), Matrix.mul_one]
  have hpert : ∀ t : ℝ, 0 < t → 2 * ‖B‖ ^ 2 ≤ lam ρ * ‖B‖ + t * ‖Δ * S‖ ^ 2 := fun t ht ↦ by
    have hopt := hmin (KHat + t • Δ)
    rw [interagentGroupLassoObj_def, interagentGroupLassoObj_def] at hopt
    have hquad : (KHat + t • Δ) * S - SigmaPrior = E * S + t • (Δ * S) := by
      rw [Matrix.add_mul, Matrix.smul_mul, ← hES]; abel
    have hqn : ‖E * S + t • (Δ * S)‖ ^ 2 =
        ‖E * S‖ ^ 2 + 2 * t * ((E * S)ᵀ * (Δ * S)).trace + t ^ 2 * ‖Δ * S‖ ^ 2 := by
      rw [frobenius_norm_add_sq, norm_smul, Real.norm_of_nonneg ht.le, mul_pow,
        Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring
    have hpen : ∑ ρ' : Fin P, lam ρ' * ‖interagentBlock e (KHat + t • Δ) ρ'‖ ≤
        (∑ ρ' : Fin P, lam ρ' * ‖interagentBlock e KHat ρ'‖) + t * (lam ρ * ‖B‖) := by
      have hself : ‖interagentBlock e (KHat + t • Δ) ρ‖ ≤ ‖interagentBlock e KHat ρ‖ + t * ‖B‖ := by
        simp only [interagentBlock_add, interagentBlock_smul, interagentBlock_neg,
          interagentBlock_single_self, Δ]
        exact (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_of_nonneg ht.le, norm_neg])
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ρ), ← Finset.add_sum_erase _
        (fun ρ' ↦ lam ρ' * ‖interagentBlock e KHat ρ'‖) (Finset.mem_univ ρ)]
      have hrest : ∑ ρ' ∈ Finset.univ.erase ρ, lam ρ' * ‖interagentBlock e (KHat + t • Δ) ρ'‖ =
          ∑ ρ' ∈ Finset.univ.erase ρ, lam ρ' * ‖interagentBlock e KHat ρ'‖ := Finset.sum_congr rfl
        fun ρ' hρ' ↦ by simp [Δ, interagentBlock_single_ne e (Finset.ne_of_mem_erase hρ')]
      rw [hrest]; nlinarith [mul_le_mul_of_nonneg_left hself (hlam ρ)]
    rw [hES, hquad, hqn, trace_grad_inner_block e hS.isHermitian.isSymm ρ] at hopt
    linarith [nonneg_of_mul_nonneg_right
      (show 0 ≤ t * (-2 * ‖B‖ ^ 2 + lam ρ * ‖B‖ + t * ‖Δ * S‖ ^ 2) by linarith) ht]
  by_contra! hlt; set δ := 2 * ‖B‖ ^ 2 - lam ρ * ‖B‖; let C := ‖Δ * S‖ ^ 2 + 1
  have hδ : 0 < δ := by nlinarith [lt_of_le_of_ne (norm_nonneg B) (Ne.symm hB0)]
  have hC : C ≠ 0 := by positivity
  have h1 := hpert (δ / (2 * C)) (div_pos hδ (by positivity))
  have h2 : (δ / (2 * C)) * ‖Δ * S‖ ^ 2 ≤ δ / 2 := (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right zero_le_one) (by positivity)).trans_eq (by dsimp [C]; field_simp)
  linarith

private lemma nonempty_of_sigmaMin_add_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hpos : 0 < sigmaMin A + sigmaMin B) : Nonempty ι :=
  not_isEmpty_iff.mp fun _ ↦ lt_irrefl (0 : ℝ) <| by
    simp [sigmaMin, Matrix.minSingularValue_of_isEmpty] at hpos

/-- Perturbation Frobenius bound: `‖(KHat - K*)[ρ]‖_F ≤ ‖KHat - K*‖_F ≤ √P·λ_max / (2 σ_min^2)`. -/
theorem interagentGroupLasso_perturbation_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : ℕ} {sDim : Fin P → ℕ} (hP : 0 < P) {SigmaPrior V : Matrix ι ι ℝ}
    (hSigma : SigmaPrior.PosSemidef) (hV : V.PosSemidef)
    (hpos : 0 < sigmaMin SigmaPrior + sigmaMin V) (e : ((ρ : Fin P) × Fin (sDim ρ)) ≃ ι)
    {lam : Fin P → ℝ} (hlam : ∀ ρ, 0 ≤ lam ρ) {KHat : Matrix ι ι ℝ}
    (hmin : ∀ K, interagentGroupLassoObj SigmaPrior V e lam KHat ≤
      interagentGroupLassoObj SigmaPrior V e lam K)
    (ρ : Fin P) :
    ‖interagentBlock e (KHat - SigmaPrior * (SigmaPrior + V)⁻¹) ρ‖ ≤
        ‖KHat - SigmaPrior * (SigmaPrior + V)⁻¹‖ ∧ ‖KHat - SigmaPrior * (SigmaPrior + V)⁻¹‖ ≤
      (Real.sqrt P * Finset.univ.sup' ⟨⟨0, hP⟩, Finset.mem_univ _⟩ lam) /
        (2 * (sigmaMin SigmaPrior + sigmaMin V) ^ 2) := by
  have : Nonempty ι := nonempty_of_sigmaMin_add_pos hpos
  let S := SigmaPrior + V; let KStar := SigmaPrior * S⁻¹; let G := (KHat - KStar) * S ^ 2
  let lamMax := Finset.univ.sup' ⟨⟨0, hP⟩, Finset.mem_univ _⟩ lam
  have hS : S.PosDef := posDef_add_of_sigmaMin_pos hSigma hV hpos
  have hSS : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit)
  have hdecomp : KHat - KStar = G * S⁻¹ * S⁻¹ := by dsimp only [G]; rw [sq,
    ← Matrix.mul_assoc (KHat - KStar), Matrix.mul_assoc ((KHat - KStar) * S) S S⁻¹, hSS,
    Matrix.mul_one, Matrix.mul_assoc, hSS, Matrix.mul_one]
  have hlamMax : 0 ≤ lamMax := (hlam ⟨0, hP⟩).trans (Finset.le_sup' lam (Finset.mem_univ ⟨0, hP⟩))
  have hG_norm : ‖G‖ ≤ Real.sqrt P * lamMax / 2 := (sq_le_sq₀ (norm_nonneg G)
      (by positivity)).mp <| by
    rw [frobenius_norm_sq_eq_sum_interagentBlock e G]
    have hblk : ∀ ρ' : Fin P, ‖interagentBlock e G ρ'‖ ^ 2 ≤ (lamMax / 2) ^ 2 := fun ρ' ↦
      pow_le_pow_left₀ (norm_nonneg _) ((interagentGroupLasso_minimizer_grad_bound e hlam hS hmin
        ρ').trans (div_le_div_of_nonneg_right (Finset.le_sup' lam (Finset.mem_univ ρ'))
        (by norm_num))) 2
    exact (Finset.sum_le_sum fun ρ' _ ↦ hblk ρ').trans_eq <| by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg P)]; ring
  refine ⟨norm_interagentBlock_le e (KHat - KStar) ρ, ?_⟩
  rw [hdecomp, ← div_div]
  exact (frobenius_mul_inv_sq_le hS G).trans ((div_le_div_of_nonneg_right hG_norm
    (sq_nonneg _)).trans (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hpos)
    (pow_le_pow_left₀ hpos.le (sigmaMin_add_ge_of_posSemidef hSigma hV) 2)))

/-! ### 3. Optimal dense block lower bound, reset rule, and Case-2 counterexample -/

/-- Interagent specialization (`C = 1`) of `optimalGain` from `ErrorPropagation`. -/
theorem optimalGain_one {ι : Type*} [Fintype ι] [DecidableEq ι] (SigmaPrior V : Matrix ι ι ℝ) :
    optimalGain (1 : Matrix ι ι ℝ) SigmaPrior V = SigmaPrior * (SigmaPrior + V)⁻¹ := by
  rw [optimalGain_def, ProbabilityTheory.kalmanFilterGain_def]
  simp
/-- **Optimal dense block lower bound**: `σ_min(Σ) / (σ_max(Σ) + σ_max(V)) ≤ ‖K*[ρ]‖_F`. -/
theorem optimalGain_interagentBlock_norm_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : ℕ} {sDim : Fin P → ℕ} {SigmaPrior V : Matrix ι ι ℝ} (hSigma : SigmaPrior.PosSemidef)
    (hV : V.PosSemidef) (hS : (SigmaPrior + V).PosDef) (e : ((ρ : Fin P) × Fin (sDim ρ)) ≃ ι)
    {ρ : Fin P} (hρ : 0 < sDim ρ) : sigmaMin SigmaPrior / (sigmaMax SigmaPrior + sigmaMax V) ≤
      ‖interagentBlock e (SigmaPrior * (SigmaPrior + V)⁻¹) ρ‖ := by
  let j₀ : ι := e ⟨ρ, ⟨0, hρ⟩⟩; have : Nonempty ι := ⟨j₀⟩
  let KStar := SigmaPrior * (SigmaPrior + V)⁻¹; let v₀ : EuclideanSpace ℝ ι := PiLp.single 2 j₀ 1
  refine (sigmaMin_mul_inv_ge hSigma hV hS v₀ (by simp [v₀])).trans
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_)
  rw [EuclideanSpace.norm_sq_eq, frobenius_norm_sq_eq_sum]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  rw [show (Matrix.toEuclideanLin KStar v₀).ofLp r = interagentBlock e KStar ρ r ⟨0, hρ⟩ by
    simp [v₀, j₀, Matrix.mulVec_single], Real.norm_eq_abs, sq_abs]
  exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (⟨0, hρ⟩ : Fin (sDim ρ)))

/-- **Sufficient condition for full reset** (Theorem 1): `r_th ‖K*[ρ]‖_F ≤ ‖KHat[ρ]‖_F`. -/
theorem reset_triggered_of_regularization_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : ℕ} {sDim : Fin P → ℕ} (hP : 0 < P) (hsDim : ∀ ρ : Fin P, 0 < sDim ρ)
    {SigmaPrior V : Matrix ι ι ℝ} (hSigma : SigmaPrior.PosSemidef) (hV : V.PosSemidef)
    (hS : (SigmaPrior + V).PosDef) {rTh : ℝ} (hr1 : rTh ≤ 1)
    (e : ((ρ : Fin P) × Fin (sDim ρ)) ≃ ι) {lam : Fin P → ℝ} (hlam : ∀ ρ, 0 ≤ lam ρ)
    {KHat : Matrix ι ι ℝ}
    (hmin : ∀ K, interagentGroupLassoObj SigmaPrior V e lam KHat ≤
      interagentGroupLassoObj SigmaPrior V e lam K)
    (hreg : Finset.univ.sup' ⟨⟨0, hP⟩, Finset.mem_univ _⟩ lam ≤
      (2 * (1 - rTh) / Real.sqrt P) * (sigmaMin SigmaPrior *
        (sigmaMin SigmaPrior + sigmaMin V) ^ 2 / (sigmaMax SigmaPrior + sigmaMax V)))
    (ρ : Fin P) :
    rTh * ‖interagentBlock e (SigmaPrior * (SigmaPrior + V)⁻¹) ρ‖ ≤ ‖interagentBlock e KHat ρ‖ := by
  have : Nonempty ι := ⟨e ⟨⟨0, hP⟩, ⟨0, hsDim ⟨0, hP⟩⟩⟩⟩
  let S := SigmaPrior + V; let KStar := SigmaPrior * S⁻¹
  by_cases hpos : 0 < sigmaMin SigmaPrior + sigmaMin V
  · have hsqrtP : 0 < Real.sqrt P := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hP)
    have hpert_step : (Real.sqrt P * Finset.univ.sup' ⟨⟨0, hP⟩, Finset.mem_univ _⟩ lam) /
        (2 * (sigmaMin SigmaPrior + sigmaMin V) ^ 2) ≤ (1 - rTh) * (sigmaMin SigmaPrior /
        (sigmaMax SigmaPrior + sigmaMax V)) :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hreg hsqrtP.le)
        (by positivity)).trans_eq
        (by have := hsqrtP.ne'; have := hpos.ne'; have := (sum_sigmaMax_pos hSigma hV hS).ne'
            field_simp)
    have hopt_blk := optimalGain_interagentBlock_norm_ge hSigma hV hS e (hsDim ρ)
    have hpert_all := interagentGroupLasso_perturbation_bound hP hSigma hV hpos e hlam hmin ρ
    have htri := norm_sub_norm_le (interagentBlock e KStar ρ) (interagentBlock e KHat ρ)
    rw [← interagentBlock_sub, ← neg_sub KHat KStar, interagentBlock_neg, norm_neg] at htri
    linarith [mul_le_mul_of_nonneg_left hopt_blk (sub_nonneg.mpr hr1),
      (hpert_all.1.trans hpert_all.2).trans hpert_step, show rTh * ‖interagentBlock e KStar ρ‖ =
        ‖interagentBlock e KStar ρ‖ - (1 - rTh) * ‖interagentBlock e KStar ρ‖ by ring]
  · have hSig0 : sigmaMin SigmaPrior = 0 := by
      linarith [sigmaMin_nonneg_of_posSemidef hSigma, sigmaMin_nonneg_of_posSemidef hV]
    have hsup_le : Finset.univ.sup' ⟨⟨0, hP⟩, Finset.mem_univ _⟩ lam ≤ 0 := by
      simpa [hSig0] using hreg
    have hlam0 : ∀ ρ' : Fin P, lam ρ' = 0 := fun ρ' ↦
      le_antisymm ((Finset.le_sup' lam (Finset.mem_univ ρ')).trans hsup_le) (hlam ρ')
    have hunit : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
    have hopt := hmin KStar
    have hKStar_eq : KStar * S - SigmaPrior = 0 := by
      simp only [KStar, Matrix.mul_assoc, Matrix.nonsing_inv_mul S hunit, Matrix.mul_one, sub_self]
    rw [interagentGroupLassoObj_def, interagentGroupLassoObj_def] at hopt
    change ‖KHat * S - SigmaPrior‖ ^ 2 + ∑ ρ' : Fin P, lam ρ' * ‖interagentBlock e KHat ρ'‖ ≤
      ‖KStar * S - SigmaPrior‖ ^ 2 + ∑ ρ' : Fin P, lam ρ' * ‖interagentBlock e KStar ρ'‖ at hopt
    simp only [hlam0, zero_mul, Finset.sum_const_zero, add_zero, hKStar_eq, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hopt
    have hKHat_sq0 : ‖KHat * S - SigmaPrior‖ ^ 2 = 0 := le_antisymm hopt (sq_nonneg _)
    have hKHat_sub0 : KHat * S - SigmaPrior = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hKHat_sq0)
    have hKHat_eq : KHat = KStar := by
      calc KHat = (KHat * S) * S⁻¹ := by
            rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv S hunit, Matrix.mul_one]
        _ = KStar := by rw [sub_eq_zero.mp hKHat_sub0]
    rw [hKHat_eq]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hr1 (norm_nonneg _)

/-- Specialization of `reset_triggered_of_regularization_le` to `playerBlockFinEquiv stateDim`. -/
theorem reset_triggered_playerBlock {N : ℕ} {stateDim : Fin N → ℕ}
    (hN : 0 < N) (hDim : ∀ j : Fin N, 0 < stateDim j)
    {SigmaPrior V : Matrix (Fin (jointDim stateDim)) (Fin (jointDim stateDim)) ℝ}
    (hSigma : SigmaPrior.PosSemidef) (hV : V.PosSemidef)
    (hS : (SigmaPrior + V).PosDef) {rTh : ℝ} (hr1 : rTh ≤ 1) {lam : Fin N → ℝ}
    (hlam : ∀ j, 0 ≤ lam j) {KHat : Matrix (Fin (jointDim stateDim)) (Fin (jointDim stateDim)) ℝ}
    (hmin : ∀ K, interagentGroupLassoObj SigmaPrior V (playerBlockFinEquiv stateDim) lam KHat ≤
      interagentGroupLassoObj SigmaPrior V (playerBlockFinEquiv stateDim) lam K)
    (hreg : Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ lam ≤ (2 * (1 - rTh) / Real.sqrt N) *
      (sigmaMin SigmaPrior * (sigmaMin SigmaPrior + sigmaMin V) ^ 2 /
        (sigmaMax SigmaPrior + sigmaMax V))) (j : Fin N) :
    rTh * ‖interagentBlock (playerBlockFinEquiv stateDim) (SigmaPrior * (SigmaPrior + V)⁻¹) j‖ ≤
      ‖interagentBlock (playerBlockFinEquiv stateDim) KHat j‖ :=
  reset_triggered_of_regularization_le hN hDim hSigma hV hS hr1
    (playerBlockFinEquiv stateDim) hlam hmin hreg j

/-- Full hard-thresholding reset of **Theorem 1** via `thresholdResetBlock`/`thresholdResetGain`. -/
theorem thresholdReset_triggered_of_regularization_le {n P : ℕ} {sDim : Fin P → ℕ}
    (hP : 0 < P) (hsDim : ∀ ρ : Fin P, 0 < sDim ρ) {SigmaPrior V : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : SigmaPrior.PosSemidef) (hV : V.PosSemidef)
    (hS : (SigmaPrior + V).PosDef) {rTh : ℝ} (hr1 : rTh ≤ 1)
    (e : ((ρ : Fin P) × Fin (sDim ρ)) ≃ Fin n) {lam : Fin P → ℝ} (hlam : ∀ ρ, 0 ≤ lam ρ)
    {KHat : Matrix (Fin n) (Fin n) ℝ}
    (hmin : ∀ K, interagentGroupLassoObj SigmaPrior V e lam KHat ≤
      interagentGroupLassoObj SigmaPrior V e lam K)
    (hreg : Finset.univ.sup' ⟨⟨0, hP⟩, Finset.mem_univ _⟩ lam ≤
      (2 * (1 - rTh) / Real.sqrt P) * (sigmaMin SigmaPrior *
        (sigmaMin SigmaPrior + sigmaMin V) ^ 2 / (sigmaMax SigmaPrior + sigmaMax V))) :
    let KStar := optimalGain (1 : Matrix (Fin n) (Fin n) ℝ) SigmaPrior V
    (∀ ρ : Fin P, thresholdResetBlock rTh (interagentBlock e KHat ρ)
      (interagentBlock e KStar ρ) = interagentBlock e KStar ρ) ∧
    thresholdResetGain rTh (KHat.submatrix id e) (KStar.submatrix id e) = KStar.submatrix id e := by
  intro KStar
  have hge : ∀ ρ : Fin P, rTh * ‖interagentBlock e KStar ρ‖ ≤ ‖interagentBlock e KHat ρ‖ :=
    fun ρ ↦ by simpa only [KStar, optimalGain_one] using
      reset_triggered_of_regularization_le hP hsDim hSigma hV hS hr1 e hlam hmin hreg ρ
  refine ⟨fun ρ ↦ thresholdResetBlock_of_ge (hge ρ),
    thresholdResetGain_eq_self_of_all_ge fun ρ ↦ ?_⟩
  simpa only [show ∀ M : Matrix (Fin n) (Fin n) ℝ,
    sensorColBlock (M.submatrix id e) ρ = interagentBlock e M ρ from fun _ ↦ rfl] using hge ρ

private lemma sensorColBlock_submatrix_eq_interagentBlock {n P : ℕ} {sDim : Fin P → ℕ}
    (e : PlayerBlockIdx sDim ≃ Fin n)
    (M : Matrix (PlayerBlockIdx sDim) (PlayerBlockIdx sDim) ℝ) (j : Fin P) :
    ‖sensorColBlock (M.submatrix e.symm id) j‖ = ‖interagentBlock (Equiv.refl _) M j‖ := by
  rw [show sensorColBlock (M.submatrix e.symm id) j = (interagentBlock (Equiv.refl _) M
    j).submatrix e.symm (Equiv.refl _) from by ext _ _; rfl, frobenius_norm_submatrix_equiv]

/-- Full `thresholdResetGain` specialization on `PlayerBlockIdx stateDim` (`e = Equiv.refl _`). -/
theorem thresholdResetGain_playerBlock {N : ℕ} {stateDim : Fin N → ℕ} (hN : 0 < N)
    (hDim : ∀ j : Fin N, 0 < stateDim j)
    {SigmaPrior V : Matrix (PlayerBlockIdx stateDim) (PlayerBlockIdx stateDim) ℝ}
    (hSigma : SigmaPrior.PosSemidef) (hV : V.PosSemidef)
    (hS : (SigmaPrior + V).PosDef) {rTh : ℝ} (hr1 : rTh ≤ 1) {lam : Fin N → ℝ}
    (hlam : ∀ j, 0 ≤ lam j) {KHat : Matrix (PlayerBlockIdx stateDim) (PlayerBlockIdx stateDim) ℝ}
    (hmin : ∀ K, interagentGroupLassoObj SigmaPrior V (Equiv.refl _) lam KHat ≤
      interagentGroupLassoObj SigmaPrior V (Equiv.refl _) lam K) (hreg : Finset.univ.sup' ⟨⟨0, hN⟩,
      Finset.mem_univ _⟩ lam ≤ (2 * (1 - rTh) / Real.sqrt N) * (sigmaMin SigmaPrior *
      (sigmaMin SigmaPrior + sigmaMin V) ^ 2 / (sigmaMax SigmaPrior + sigmaMax V))) :
    let eRow := (playerBlockFinEquiv stateDim).symm
    let KStar := optimalGain
      (1 : Matrix (PlayerBlockIdx stateDim) (PlayerBlockIdx stateDim) ℝ) SigmaPrior V
    thresholdResetGain rTh (KHat.submatrix eRow id) (KStar.submatrix eRow id) =
      KStar.submatrix eRow id := by
  intro eRow KStar; refine thresholdResetGain_eq_self_of_all_ge fun j ↦ ?_
  have hge := reset_triggered_of_regularization_le hN hDim hSigma hV hS hr1 (Equiv.refl _)
    hlam hmin hreg j
  rw [← optimalGain_one SigmaPrior V] at hge
  simpa only [eRow, sensorColBlock_submatrix_eq_interagentBlock (playerBlockFinEquiv stateDim)]
    using hge

private def permMat {α β : Type*} [DecidableEq β] (e : α ≃ β) : Matrix β α ℝ :=
  Matrix.of fun r p ↦ if r = e p then 1 else 0
private lemma permMat_mul {α β γ : Type*} [Fintype α] [DecidableEq β]
    (e : α ≃ β) (A : Matrix α γ ℝ) : permMat e * A = A.submatrix e.symm id := by
  ext i j; simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (e.symm i)]
  · simp
  · exact fun b _ hb ↦ by simp [show i ≠ e b from fun h ↦ hb (e.eq_symm_apply.mpr h.symm)]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim
private lemma mul_permMat_transpose {α β γ : Type*} [Fintype α] [DecidableEq β]
    (e : α ≃ β) (A : Matrix γ α ℝ) : A * (permMat e)ᵀ = A.submatrix id e.symm :=
  Matrix.transpose_inj.mp <| by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, permMat_mul]; rfl
private lemma permMat_mul_mul_transpose {α β : Type*} [Fintype α] [DecidableEq β]
    (e : α ≃ β) (A : Matrix α α ℝ) : permMat e * A * (permMat e)ᵀ = A.submatrix e.symm e.symm := by
  rw [permMat_mul, mul_permMat_transpose]; rfl
private lemma optimalGain_permMat_submatrix {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (eState : α ≃ γ) (eObs : β ≃ α) (SigmaP : Matrix α α ℝ) (V : Matrix β β ℝ) :
    (optimalGain (permMat eObs.symm) SigmaP V).submatrix eState.symm eObs.symm =
      (SigmaP * (SigmaP + V.submatrix eObs.symm eObs.symm)⁻¹).submatrix eState.symm id := by
  rw [optimalGain_def, ProbabilityTheory.kalmanFilterGain_def, permMat_mul_mul_transpose,
    mul_permMat_transpose, Equiv.symm_symm,
    show V = (V.submatrix eObs.symm eObs.symm).submatrix eObs eObs from by ext _ _; simp,
    show SigmaP.submatrix eObs eObs + (V.submatrix eObs.symm eObs.symm).submatrix eObs eObs =
      (SigmaP + V.submatrix eObs.symm eObs.symm).submatrix eObs eObs from rfl,
    Matrix.inv_submatrix_equiv]
  ext k q; simp only [Matrix.submatrix_apply, Matrix.mul_apply, id_eq]
  exact Fintype.sum_equiv eObs _ _ fun _ ↦ by simp
private lemma interagent_min_of_groupLasso_permMat {n m P : ℕ} {sDim : Fin P → ℕ}
    (eState : PlayerBlockIdx sDim ≃ Fin n) (eObs : Fin m ≃ PlayerBlockIdx sDim)
    (SigmaP : Matrix (PlayerBlockIdx sDim) (PlayerBlockIdx sDim) ℝ) (V : Matrix (Fin m) (Fin m) ℝ)
    (lam : Fin P → ℝ) (KHat : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ)
    (hmin :
      let Ci := (permMat eObs.symm).submatrix eObs.symm eState.symm
      let SigmaBar := SigmaP.submatrix eState.symm eState.symm
      let Vi := V.submatrix eObs.symm eObs.symm
      ∀ K, groupLassoObj (Ci * SigmaBar * Ciᵀ + Vi) (SigmaBar * Ciᵀ) lam KHat ≤
        groupLassoObj (Ci * SigmaBar * Ciᵀ + Vi) (SigmaBar * Ciᵀ) lam K) :
    ∀ K, interagentGroupLassoObj SigmaP (V.submatrix eObs.symm eObs.symm) (Equiv.refl _) lam
        (KHat.submatrix eState id) ≤
      interagentGroupLassoObj SigmaP (V.submatrix eObs.symm eObs.symm) (Equiv.refl _) lam K := by
  have hCi : (permMat eObs.symm).submatrix eObs.symm eState.symm = permMat eState.symm := by
    ext p k; simp [Matrix.submatrix_apply, permMat, eObs.symm.injective.eq_iff]
  have hconv (L : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ) :
      groupLassoObj (SigmaP + V.submatrix eObs.symm eObs.symm)
          (SigmaP.submatrix eState.symm id) lam L =
        interagentGroupLassoObj SigmaP (V.submatrix eObs.symm eObs.symm) (Equiv.refl _) lam
          (L.submatrix eState id) := by
    rw [interagentGroupLassoObj_eq_groupLassoObj SigmaP (V.submatrix eObs.symm eObs.symm)
        eState.symm (Equiv.refl _) lam (L.submatrix eState id),
      show (SigmaP + V.submatrix eObs.symm eObs.symm).submatrix (Equiv.refl _) (Equiv.refl _) =
        SigmaP + V.submatrix eObs.symm eObs.symm from by ext _ _; rfl,
      show SigmaP.submatrix eState.symm (Equiv.refl _) = SigmaP.submatrix eState.symm id from rfl,
      show (L.submatrix eState id).submatrix eState.symm (Equiv.refl _) = L from by ext _ _; simp]
  have hS_eq : permMat eState.symm * (SigmaP.submatrix eState.symm eState.symm) *
      (permMat eState.symm)ᵀ = SigmaP := by
    rw [permMat_mul_mul_transpose]; ext _ _; simp
  have hM_eq : (SigmaP.submatrix eState.symm eState.symm) * (permMat eState.symm)ᵀ =
      SigmaP.submatrix eState.symm id := by
    rw [mul_permMat_transpose]; ext _ _; simp
  intro K; have hK := hmin (K.submatrix eState.symm id)
  change groupLassoObj _ _ lam KHat ≤ groupLassoObj _ _ lam (K.submatrix eState.symm id) at hK
  rw [hCi, hS_eq, hM_eq, hconv KHat, hconv (K.submatrix eState.symm id)] at hK
  simpa only [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id,
    Function.comp_id] using hK
private lemma sensorColBlock_eq_interagentBlock_submatrix {n P : ℕ} {sDim : Fin P → ℕ}
    (e : PlayerBlockIdx sDim ≃ Fin n) (K : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ) (j : Fin P) :
    ‖sensorColBlock K j‖ = ‖interagentBlock (Equiv.refl _) (K.submatrix e id) j‖ := by
  have h : sensorColBlock K j = (interagentBlock (Equiv.refl _) (K.submatrix e id) j).submatrix
      e.symm (Equiv.refl _) := by ext _ _; simp [sensorColBlock_apply, interagentBlock_apply]
  rw [h, frobenius_norm_submatrix_equiv]

namespace LQGame
/-- **Theorem 1 for `LQGame` in the interagent measurement case (`C_t^i = I_n`)**: any
`groupLassoObj` minimizer triggers full reset to `optimalGain` via `thresholdResetGain`. -/
theorem interagent_reset_triggered {N : ℕ} (G : LQGame N) (t : Fin (G.horizon + 1)) (i : Fin N)
    (hN : 0 < N) (hDim : ∀ j : Fin N, 0 < G.stateDim j) {priorCov : Matrix
    (Fin N × PlayerBlockIdx G.stateDim) (Fin N × PlayerBlockIdx G.stateDim) ℝ}
    (hcov : priorCov.PosSemidef) (eObs : Fin (G.obsDim i) ≃ PlayerBlockIdx G.stateDim)
    (hC : G.indC t i = Matrix.of fun r p ↦ if eObs r = p then 1 else 0)
    (hS : (G.indC t i * indPriorCov i priorCov * (G.indC t i)ᵀ + G.indV t i).PosDef)
    {rTh : ℝ} (hr1 : rTh ≤ 1) {lam : Fin N → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    {KHat : Matrix (Fin (jointDim G.stateDim)) (PlayerBlockIdx G.stateDim) ℝ}
    (hmin :
      let eState := playerBlockFinEquiv G.stateDim
      let Ci := (G.indC t i).submatrix eObs.symm eState.symm
      let SigmaBar := (indPriorCov i priorCov).submatrix eState.symm eState.symm
      let Vi := (G.indV t i).submatrix eObs.symm eObs.symm
      ∀ K, groupLassoObj (Ci * SigmaBar * Ciᵀ + Vi) (SigmaBar * Ciᵀ) lam KHat ≤
        groupLassoObj (Ci * SigmaBar * Ciᵀ + Vi) (SigmaBar * Ciᵀ) lam K)
    (hreg : Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ lam ≤ (2 * (1 - rTh) / Real.sqrt N) *
      (sigmaMin (indPriorCov i priorCov) * (sigmaMin (indPriorCov i priorCov) +
      sigmaMin (G.indV t i)) ^ 2 / (sigmaMax (indPriorCov i priorCov) + sigmaMax (G.indV t i)))) :
    let eState := playerBlockFinEquiv G.stateDim
    let KStar := (optimalGain (G.indC t i) (indPriorCov i priorCov)
      (G.indV t i)).submatrix eState.symm eObs.symm
    (∀ j : Fin N, rTh * ‖sensorColBlock KStar j‖ ≤ ‖sensorColBlock KHat j‖) ∧
    (∀ j : Fin N, thresholdResetBlock rTh (sensorColBlock KHat j) (sensorColBlock KStar j) =
      sensorColBlock KStar j) ∧ thresholdResetGain rTh KHat KStar = KStar := by
  dsimp only; let eState := playerBlockFinEquiv G.stateDim
  let SigmaP := indPriorCov i priorCov; let Vi := (G.indV t i).submatrix eObs.symm eObs.symm
  have hC_eq : G.indC t i = permMat eObs.symm := by
    ext r p; rw [hC, Matrix.of_apply, permMat, Matrix.of_apply]; simp [Equiv.eq_symm_apply]
  have hS_sub : (SigmaP + Vi).PosDef := by
    have h_eq : SigmaP + Vi =
        (G.indC t i * SigmaP * (G.indC t i)ᵀ + G.indV t i).submatrix eObs.symm eObs.symm := by
      rw [hC_eq, permMat_mul_mul_transpose, Equiv.symm_symm]
      ext _ _; simp [Vi]
    rw [h_eq]
    exact hS.submatrix eObs.symm.injective
  have hge : ∀ j : Fin N, rTh * ‖sensorColBlock ((optimalGain (G.indC t i) SigmaP
      (G.indV t i)).submatrix eState.symm eObs.symm) j‖ ≤ ‖sensorColBlock KHat j‖ := fun j ↦ by
    rw [show (optimalGain (G.indC t i) SigmaP (G.indV t i)).submatrix eState.symm eObs.symm =
        (SigmaP * (SigmaP + Vi)⁻¹).submatrix eState.symm id from by
        rw [hC_eq]; exact optimalGain_permMat_submatrix eState eObs SigmaP (G.indV t i),
      sensorColBlock_submatrix_eq_interagentBlock, sensorColBlock_eq_interagentBlock_submatrix]
    exact reset_triggered_of_regularization_le hN hDim (indPriorCov_posSemidef i hcov)
      ((G.indV_posSemidef t i).submatrix eObs.symm) hS_sub hr1
      (Equiv.refl _) hlam (interagent_min_of_groupLasso_permMat eState eObs SigmaP (G.indV t i) lam
        KHat (by simpa only [hC_eq] using hmin))
      (by rwa [sigmaMin_submatrix_equiv, sigmaMax_submatrix_equiv]) j
  exact ⟨hge, fun j ↦ thresholdResetBlock_of_ge (hge j), thresholdResetGain_eq_self_of_all_ge hge⟩
end LQGame

private lemma fin21_norm_sq (M : Matrix (Fin 2) (Fin 1) ℝ) : ‖M‖ ^ 2 = M 0 0 ^ 2 + M 1 0 ^ 2 := by
  simp [frobenius_norm_sq_eq_sum, Fin.sum_univ_two]
/-- Formal 0-axiom counterexample refuting Theorem 1 Case 2 inequality (`\label{eqn:k=0}`). -/
theorem thm1_case2_mixed_support_counterexample :
    let sDim : Fin 2 → ℕ := fun _ ↦ 1; let e : ((ρ : Fin 2) × Fin (sDim ρ)) ≃ Fin 2 :=
      ⟨fun p ↦ p.1, fun ρ ↦ ⟨ρ, 0⟩, fun ⟨_, c⟩ ↦ by fin_cases c; rfl, fun _ ↦ rfl⟩
    let SigmaPrior : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1 / 2; 1 / 2, 1]
    let V : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1 / 2; 1 / 2, 1]; let S := SigmaPrior + V
    let KStar := optimalGain (1 : Matrix (Fin 2) (Fin 2) ℝ) SigmaPrior V
    let KHat : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 10 : ℝ), 0; (2 / 25 : ℝ), 0]
    let lam : Fin 2 → ℝ := ![‖2 • interagentBlock e ((KHat - KStar) * S ^ 2) 0‖, 6]
    SigmaPrior.PosDef ∧ V.PosDef ∧ (∀ ρ, 0 ≤ lam ρ) ∧ interagentBlock e KHat 0 ≠ 0 ∧
      interagentBlock e KHat 1 = 0 ∧ (∀ K, interagentGroupLassoObj SigmaPrior V e lam KHat ≤
      interagentGroupLassoObj SigmaPrior V e lam K) ∧ (∀ K, K ≠ KHat → interagentGroupLassoObj
      SigmaPrior V e lam KHat < interagentGroupLassoObj SigmaPrior V e lam K) ∧ lam 1 <
      ‖2 • interagentBlock e (KStar * S ^ 2) 1‖ ∧
      ‖interagentBlock e ((KHat - KStar) * S ^ 2) 1‖ ≤ lam 1 / 2 := by
  intro sDim e SigmaPrior V S KStar KHat lam
  have hSigmaPD : SigmaPrior.PosDef := (Matrix.isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i
    <;> fin_cases j <;> simp [SigmaPrior])).posDef_fin_two_iff_trace_pos_and_det_pos.mpr
    ⟨by simp [SigmaPrior, Matrix.trace], by simp [SigmaPrior, Matrix.det_fin_two]; norm_num⟩
  have hS_eq : S = !![(2 : ℝ), 1; 1, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, SigmaPrior, V] <;> norm_num
  have hS_pd : S.PosDef := hSigmaPD.add hSigmaPD
  have hS_unit := (Matrix.isUnit_iff_isUnit_det S).mp hS_pd.isUnit
  have hS_inv : S⁻¹ = !![(2 / 3 : ℝ), -(1 / 3); -(1 / 3), 2 / 3] := Matrix.inv_eq_right_inv <| by
    rw [hS_eq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hKStar : KStar = !![(1 / 2 : ℝ), 0; 0, 1 / 2] := by
    dsimp [KStar]; rw [optimalGain_one, hS_inv]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [SigmaPrior, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hS2 : S ^ 2 = !![(5 : ℝ), 4; 4, 5] := by
    rw [sq, hS_eq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hG : (KHat - KStar) * S ^ 2 = !![(-2 : ℝ), -(8 / 5); -(8 / 5), -(109 / 50)] := by
    rw [hKStar, hS2]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [KHat, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hKS2 : KStar * S ^ 2 = !![(5 / 2 : ℝ), 2; 2, 5 / 2] := by
    rw [hKStar, hS2]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hlam0_eq : lam 0 = 40 * ‖interagentBlock e KHat 0‖ := by
    rw [show lam 0 = ‖(-40 : ℝ) • interagentBlock e KHat 0‖ from congrArg norm <| by
      rw [hG]; ext r c; fin_cases r <;> fin_cases c <;>
        simp [interagentBlock, e, KHat] <;> norm_num,
      norm_smul, Real.norm_eq_abs]; norm_num
  have hblk1 : interagentBlock e KHat 1 = 0 := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [interagentBlock, e, KHat]
  have hsq_2G1 : ‖2 • interagentBlock e (KStar * S ^ 2) 1‖ ^ 2 = 41 := by
    rw [fin21_norm_sq]; simp [interagentBlock_apply, e, hKS2]; norm_num
  have hsq_G1 : ‖interagentBlock e ((KHat - KStar) * S ^ 2) 1‖ ^ 2 = 18281 / 2500 := by
    rw [fin21_norm_sq]; simp [interagentBlock_apply, e, hG]; norm_num
  have hopt_diff : ∀ K : Matrix (Fin 2) (Fin 2) ℝ,
      interagentGroupLassoObj SigmaPrior V e lam KHat + ‖(K - KHat) * S‖ ^ 2 ≤
        interagentGroupLassoObj SigmaPrior V e lam K := fun K ↦ by
    let Δ := K - KHat; let E := KHat - KStar; let G := E * S ^ 2
    have hES : KHat * S - SigmaPrior = E * S := by
      rw [Matrix.sub_mul, show KStar * S = SigmaPrior from by
        dsimp [KStar]; rw [optimalGain_one, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hS_unit,
          Matrix.mul_one]]
    have hKS_add : K * S - SigmaPrior = E * S + Δ * S := by
      rw [show K = KHat + Δ from (add_sub_cancel KHat K).symm, Matrix.add_mul, ← hES]; abel
    have hG_ent : G 0 0 = -2 ∧ G 1 0 = -(8 / 5) ∧ G 0 1 = -(8 / 5) ∧ G 1 1 = -(109 / 50) := by
      rw [show G = (KHat - KStar) * S ^ 2 from rfl, hG]; norm_num
    let u₀ := interagentBlock e KHat 0; let v₀ := interagentBlock e K 0
    let v₁ := interagentBlock e K 1
    have hcs₀ : u₀ 0 0 * v₀ 0 0 + u₀ 1 0 * v₀ 1 0 ≤ ‖u₀‖ * ‖v₀‖ := le_of_sq_le_sq (by
      rw [mul_pow, fin21_norm_sq, fin21_norm_sq]
      nlinarith [sq_nonneg (u₀ 0 0 * v₀ 1 0 - u₀ 1 0 * v₀ 0 0)]) (by positivity)
    have hcs₁ : -(3 * ‖v₁‖) ≤ G 0 1 * Δ 0 1 + G 1 1 * Δ 1 1 := neg_le_of_abs_le
      ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mp <| by
        rw [sq_abs, mul_pow, fin21_norm_sq, hG_ent.2.2.1, hG_ent.2.2.2,
          show Δ 0 1 = v₁ 0 0 by simp [Δ, v₁, interagentBlock_apply, e, KHat],
          show Δ 1 1 = v₁ 1 0 by simp [Δ, v₁, interagentBlock_apply, e, KHat]]
        nlinarith [sq_nonneg ((-(8 / 5 : ℝ)) * v₁ 1 0 - (-(109 / 50 : ℝ)) * v₁ 0 0),
          sq_nonneg (v₁ 0 0), sq_nonneg (v₁ 1 0)])
    have htr : 2 * ((E * S)ᵀ * (Δ * S)).trace = 40 * (‖u₀‖ ^ 2 - (u₀ 0 0 * v₀ 0 0 +
        u₀ 1 0 * v₀ 1 0)) + 2 * (G 0 1 * Δ 0 1 + G 1 1 * Δ 1 1) := by
      rw [trace_mul_symm_sq hS_pd.isHermitian.isSymm]; change 2 * (Gᵀ * Δ).trace = _
      rw [show (Gᵀ * Δ).trace = (G 0 0 * Δ 0 0 + G 1 0 * Δ 1 0) + (G 0 1 * Δ 0 1 + G 1 1 *
        Δ 1 1) from by simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Fin.sum_univ_two], hG_ent.1, hG_ent.2.1, fin21_norm_sq]
      simp only [Δ, Matrix.sub_apply, u₀, v₀, interagentBlock_apply, e, KHat]; norm_num; ring
    rw [interagentGroupLassoObj_def, interagentGroupLassoObj_def, hKS_add, frobenius_norm_add_sq,
      htr, ← hES, Fin.sum_univ_two, Fin.sum_univ_two, hblk1, norm_zero, hlam0_eq,
      show lam 1 = 6 from rfl]
    change _ ≤ _ + (40 * ‖u₀‖ * ‖v₀‖ + 6 * ‖v₁‖); nlinarith
  refine ⟨hSigmaPD, hSigmaPD, fun ρ ↦ by fin_cases ρ <;> [exact norm_nonneg _; norm_num [lam]],
    fun h0 ↦ by have := congrFun (congrFun h0 0) 0; simp [interagentBlock, e, KHat] at this, hblk1,
    fun K ↦ by linarith [hopt_diff K, sq_nonneg ‖(K - KHat) * S‖], fun K hne ↦ ?_,
    (sq_lt_sq₀ (by norm_num [lam]) (norm_nonneg _)).mp (by rw [hsq_2G1]; norm_num [lam]),
    (sq_le_sq₀ (norm_nonneg _) (by norm_num [lam])).mp (by rw [hsq_G1]; norm_num [lam])⟩
  have hmul_ne : (K - KHat) * S ≠ 0 := fun h0 ↦ hne <| sub_eq_zero.mp <| by
    rw [show K - KHat = ((K - KHat) * S) * S⁻¹ by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv S hS_unit, Matrix.mul_one], h0, Matrix.zero_mul]
  linarith [hopt_diff K, sq_pos_of_pos (norm_pos_iff.mpr hmul_ne)]
end Papers.arxiv_2603_17202
