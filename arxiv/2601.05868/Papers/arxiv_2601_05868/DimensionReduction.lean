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

public import Papers.arxiv_2601_05868.LaplaceReward

import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Dual Dimension Reduction: Active Subspace Parameter Projection and PCA State Basis

This module formalizes Section 5.1 (`\label{subsection: Dimension reduction}`, lines 455–491)
and the PCA variance-explained metric of Section 7.1 (lines 889–892) of Kaichen Shen and Peng Chen,
*Sequential Bayesian Optimal Experimental Design in Infinite Dimensions via Policy Gradient
Reinforcement Learning* (`arXiv:2601.05868v1`), under standard Lean axioms, building on
`Papers.arxiv_2601_05868.LaplaceReward`.

## Main declarations

- **Active subspace parameter reduction**: `expectedCumulJacobian`, `mcCumulJacobian`,
  `IsActiveSubspaceBasis`, `exists_isActiveSubspaceBasis_of_posSemidef`, `asProject`,
  `asReconstruct`, `asObliqueProjector`, `asObliqueProjector_mul_self`,
  `quadForm_inv_asReconstruct_sub`, `quadForm_inv_sub_asReconstruct_eq_add`,
  `quadForm_inv_sub_asReconstruct_asProject_le`, `map_asProject_multivariateGaussian`.
- **PCA state reduction**: `snapshotMatrix`, `snapshotMean`, `centeredSnapshotMatrix`,
  `sum_centeredSnapshotMatrix_eq_zero`, `IsPcaBasis`, `pcaProject`, `pcaReconstruct`,
  `norm_sq_sub_pcaReconstruct_eq_add`, `norm_toLp_sub_pcaReconstruct_pcaProject_le`,
  `frobeniusNormSq`, `truncatedSvdMatrix`, `frobeniusNormSq_sub_truncatedSvdMatrix_castLE`,
  `pcaVarianceExplainedRatio`, `one_sub_pcaVarianceExplainedRatio_eq_frobenius_ratio`.

## Source correspondence

From `main-r1.tex`: Subsection 5.1 (lines 455–491,
`\eqref{eq: active subspace}`–`\eqref{eq: state projection}`) and Subsection 7.1
(lines 889–892, cumulative PCA variance ratio and Frobenius projection residual).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ContDiff InnerProductSpace Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2601_05868

/-! ### 1. Dual Dimension Reduction: Active Subspace Parameter Projection and PCA State Basis -/

section DualDimensionReduction
private lemma dotProduct_mulVec_transpose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (u : n → ℝ) (w : m → ℝ) : (A *ᵥ u) ⬝ᵥ w = u ⬝ᵥ (Aᵀ *ᵥ w) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
private lemma norm_sq_toLp_eq_sum_sq {n : ℕ} (v : Fin n → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = ∑ j : Fin n, (v j) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
private lemma sum_castLE_eq_sum_filter {R r_u : ℕ} (hr : r_u ≤ R) (f : Fin R → ℝ) :
    (∑ k : Fin r_u, f (Fin.castLE hr k)) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin R ↦ j.val < r_u), f j :=
  Finset.sum_bij (fun (k : Fin r_u) _ ↦ Fin.castLE hr k) (fun k _ ↦ by simp [k.isLt])
    (fun _ _ _ _ h ↦ Fin.castLE_injective hr h)
    (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

variable {d_m d_u r_m r_u K M_s M_P N_snap : ℕ}
/-- Entrywise expected cumulative state-Jacobian Gram matrix over `μ_prior`. -/
def expectedCumulJacobian (μ_prior : Measure (EuclideanSpace ℝ (Fin d_m)))
    (Ju : Fin K → EuclideanSpace ℝ (Fin d_m) → Matrix (Fin d_u) (Fin d_m) ℝ) :
    Matrix (Fin d_m) (Fin d_m) ℝ :=
  Matrix.of fun i j ↦ ∫ m, (∑ k : Fin K, (Ju k m)ᵀ * Ju k m) i j ∂μ_prior
/-- Definitional unfolding of `expectedCumulJacobian`. -/
theorem expectedCumulJacobian_def (μ_prior : Measure (EuclideanSpace ℝ (Fin d_m)))
    (Ju : Fin K → EuclideanSpace ℝ (Fin d_m) → Matrix (Fin d_u) (Fin d_m) ℝ) :
    expectedCumulJacobian μ_prior Ju =
      Matrix.of fun i j ↦ ∫ m, (∑ k : Fin K, (Ju k m)ᵀ * Ju k m) i j ∂μ_prior := by rfl
@[simp, grind =] theorem expectedCumulJacobian_apply
    (μ_prior : Measure (EuclideanSpace ℝ (Fin d_m)))
    (Ju : Fin K → EuclideanSpace ℝ (Fin d_m) → Matrix (Fin d_u) (Fin d_m) ℝ) (i j : Fin d_m) :
    expectedCumulJacobian μ_prior Ju i j =
      ∫ m, (∑ k : Fin K, (Ju k m)ᵀ * Ju k m) i j ∂μ_prior := by rfl
/-- Monte Carlo cumulative state-Jacobian Gram matrix $(1 / M_s) \sum_s \sum_k J_{u,k}^\top
J_{u,k}$. -/
def mcCumulJacobian (Ju : Fin K → (Fin d_m → ℝ) → Matrix (Fin d_u) (Fin d_m) ℝ)
    (m_samp : Fin M_s → Fin d_m → ℝ) : Matrix (Fin d_m) (Fin d_m) ℝ :=
  (1 / (M_s : ℝ)) • ∑ s : Fin M_s, ∑ k : Fin K, (Ju k (m_samp s))ᵀ * Ju k (m_samp s)
/-- Definitional unfolding of `mcCumulJacobian`. -/
theorem mcCumulJacobian_def (Ju : Fin K → (Fin d_m → ℝ) → Matrix (Fin d_u) (Fin d_m) ℝ)
    (m_samp : Fin M_s → Fin d_m → ℝ) : mcCumulJacobian Ju m_samp =
      (1 / (M_s : ℝ)) • ∑ s : Fin M_s, ∑ k : Fin K, (Ju k (m_samp s))ᵀ * Ju k (m_samp s) := by rfl
private lemma posSemidef_sum_gram (G : Fin K → Matrix (Fin d_u) (Fin d_m) ℝ) :
    (∑ k : Fin K, (G k)ᵀ * G k).PosSemidef :=
  Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.PosSemidef.zero
    fun k _ ↦ by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] using
      (Matrix.PosSemidef.one (n := Fin d_u) (R := ℝ)).conjTranspose_mul_mul_same (G k)
/-- Symmetry of `mcCumulJacobian Ju m_samp`. -/
theorem isSymm_mcCumulJacobian (Ju : Fin K → (Fin d_m → ℝ) → Matrix (Fin d_u) (Fin d_m) ℝ)
    (m_samp : Fin M_s → Fin d_m → ℝ) : (mcCumulJacobian Ju m_samp).IsSymm := by
  rw [mcCumulJacobian_def, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_sum]
  congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Matrix.transpose_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
/-- Positive semidefiniteness of `mcCumulJacobian Ju m_samp`. -/
theorem posSemidef_mcCumulJacobian (Ju : Fin K → (Fin d_m → ℝ) → Matrix (Fin d_u) (Fin d_m) ℝ)
    (m_samp : Fin M_s → Fin d_m → ℝ) : (mcCumulJacobian Ju m_samp).PosSemidef :=
  (Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.PosSemidef.zero
    fun s _ ↦ posSemidef_sum_gram (fun k ↦ Ju k (m_samp s))).smul (by positivity)
/-- Symmetry of `expectedCumulJacobian μ_prior Ju`. -/
theorem isSymm_expectedCumulJacobian (μ_prior : Measure (EuclideanSpace ℝ (Fin d_m)))
    (Ju : Fin K → EuclideanSpace ℝ (Fin d_m) → Matrix (Fin d_u) (Fin d_m) ℝ) :
    (expectedCumulJacobian μ_prior Ju).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, expectedCumulJacobian_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun m ↦ ?_)
  simpa [Matrix.transpose_apply] using
    congrFun (congrFun (posSemidef_sum_gram (fun k ↦ Ju k m)).isHermitian.isSymm i) j
/-- Positive semidefiniteness of `expectedCumulJacobian μ_prior Ju` under entrywise integrability.
-/
theorem posSemidef_expectedCumulJacobian {μ_prior : Measure (EuclideanSpace ℝ (Fin d_m))}
    {Ju : Fin K → EuclideanSpace ℝ (Fin d_m) → Matrix (Fin d_u) (Fin d_m) ℝ}
    (hInt : ∀ i j : Fin d_m, Integrable (fun m ↦ (∑ k : Fin K, (Ju k m)ᵀ * Ju k m) i j) μ_prior) :
    (expectedCumulJacobian μ_prior Ju).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_expectedCumulJacobian μ_prior Ju), fun v ↦ ?_⟩
  simp only [star_trivial]; let G := fun m ↦ ∑ k : Fin K, (Ju k m)ᵀ * Ju k m
  have hquad : v ⬝ᵥ (expectedCumulJacobian μ_prior Ju *ᵥ v) = ∫ m, (v ⬝ᵥ (G m *ᵥ v)) ∂μ_prior := by
    calc v ⬝ᵥ (expectedCumulJacobian μ_prior Ju *ᵥ v)
        = ∑ i : Fin d_m, ∑ j : Fin d_m, v i * ((∫ m, G m i j ∂μ_prior) * v j) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, expectedCumulJacobian_apply]; rfl
      _ = ∑ i : Fin d_m, ∑ j : Fin d_m, ∫ m, v i * (G m i j * v j) ∂μ_prior :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [← integral_mul_const, ← integral_const_mul]
      _ = ∑ i : Fin d_m, ∫ m, (∑ j : Fin d_m, v i * (G m i j * v j)) ∂μ_prior :=
          Finset.sum_congr rfl fun i _ ↦
            (integral_finsetSum _ fun j _ ↦ ((hInt i j).mul_const (v j)).const_mul (v i)).symm
      _ = ∫ m, (∑ i : Fin d_m, ∑ j : Fin d_m, v i * (G m i j * v j)) ∂μ_prior :=
          (integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
            ((hInt i j).mul_const (v j)).const_mul (v i)).symm
      _ = ∫ m, (v ⬝ᵥ (G m *ᵥ v)) ∂μ_prior := integral_congr_ae (Filter.Eventually.of_forall
          fun m ↦ by simp only [dotProduct, Matrix.mulVec, Finset.mul_sum])
  rw [hquad]; refine integral_nonneg fun m ↦ ?_; dsimp only [Pi.zero_apply]
  simpa only [star_trivial] using (posSemidef_sum_gram (fun k ↦ Ju k m)).dotProduct_mulVec_nonneg v
/-- Active subspace basis predicate asserting $\mathbf{C}_{\mathrm{prior}}^{-1}$-orthonormality,
$\bar{\mathbf{J}} \boldsymbol{\Psi}_m = \mathbf{C}_{\mathrm{prior}}^{-1} \boldsymbol{\Psi}_m
\mathrm{diag}(\boldsymbol{\lambda})$, and `Antitone lam`. -/
def IsActiveSubspaceBasis (C_prior J_bar : Matrix (Fin d_m) (Fin d_m) ℝ)
    (Ψ_m : Matrix (Fin d_m) (Fin r_m) ℝ) (lam : Fin r_m → ℝ) : Prop :=
  Ψ_mᵀ * C_prior⁻¹ * Ψ_m = 1 ∧ J_bar * Ψ_m = C_prior⁻¹ * Ψ_m * Matrix.diagonal lam ∧ Antitone lam
/-- Definitional unfolding of `IsActiveSubspaceBasis`. -/
theorem isActiveSubspaceBasis_def (C_prior J_bar : Matrix (Fin d_m) (Fin d_m) ℝ)
    (Ψ_m : Matrix (Fin d_m) (Fin r_m) ℝ) (lam : Fin r_m → ℝ) :
    IsActiveSubspaceBasis C_prior J_bar Ψ_m lam = (Ψ_mᵀ * C_prior⁻¹ * Ψ_m = 1 ∧
      J_bar * Ψ_m = C_prior⁻¹ * Ψ_m * Matrix.diagonal lam ∧ Antitone lam) := by rfl
@[simp, grind =] theorem isActiveSubspaceBasis_iff {C_prior J_bar : Matrix (Fin d_m) (Fin d_m) ℝ}
    {Ψ_m : Matrix (Fin d_m) (Fin r_m) ℝ} {lam : Fin r_m → ℝ} :
    IsActiveSubspaceBasis C_prior J_bar Ψ_m lam ↔ Ψ_mᵀ * C_prior⁻¹ * Ψ_m = 1 ∧
      J_bar * Ψ_m = C_prior⁻¹ * Ψ_m * Matrix.diagonal lam ∧ Antitone lam := by rfl
/-- Columnwise $\mathbf{C}_{\mathrm{prior}}^{-1}$-orthonormality of an active subspace basis. -/
theorem IsActiveSubspaceBasis.col_orthonormal {C_prior J_bar : Matrix (Fin d_m) (Fin d_m) ℝ}
    {Ψ_m : Matrix (Fin d_m) (Fin r_m) ℝ} {lam : Fin r_m → ℝ}
    (h : IsActiveSubspaceBasis C_prior J_bar Ψ_m lam) (j j' : Fin r_m) :
    (fun i ↦ Ψ_m i j) ⬝ᵥ (C_prior⁻¹ *ᵥ fun i ↦ Ψ_m i j') = if j = j' then 1 else 0 := by
  have hentry := congrFun (congrFun h.1 j) j'; rw [Matrix.mul_assoc, Matrix.one_apply] at hentry
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct] using hentry
/-- Columnwise generalized eigenvalue equation of an active subspace basis. -/
theorem IsActiveSubspaceBasis.mulVec_col {C_prior J_bar : Matrix (Fin d_m) (Fin d_m) ℝ}
    {Ψ_m : Matrix (Fin d_m) (Fin r_m) ℝ} {lam : Fin r_m → ℝ}
    (h : IsActiveSubspaceBasis C_prior J_bar Ψ_m lam) (j : Fin r_m) :
    J_bar *ᵥ (fun i ↦ Ψ_m i j) = lam j • (C_prior⁻¹ *ᵥ fun i ↦ Ψ_m i j) := by
  ext p; have hentry := congrFun (congrFun h.2.1 p) j; rw [Matrix.mul_diagonal] at hentry
  simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
    mul_comm (lam j)] using hentry
/-- Each column of `Ψ_m` in `IsActiveSubspaceBasis` forms a nonzero `Matrix.IsPencilEigenpair`. -/
theorem IsActiveSubspaceBasis.isPencilEigenpair {C_prior J_bar : Matrix (Fin d_m) (Fin d_m) ℝ}
    {Ψ_m : Matrix (Fin d_m) (Fin r_m) ℝ} {lam : Fin r_m → ℝ}
    (h : IsActiveSubspaceBasis C_prior J_bar Ψ_m lam) (j : Fin r_m) :
    Matrix.IsPencilEigenpair J_bar C_prior⁻¹ (lam j) (fun i ↦ Ψ_m i j) :=
  Matrix.isPencilEigenpair_iff.mpr
    ⟨fun hzero ↦ by have h1 := h.col_orthonormal j j; simp [hzero] at h1, h.mulVec_col j⟩
/-- Nonnegativity of active subspace generalized eigenvalues for `C_prior.PosDef` and
`J_bar.PosSemidef`. -/
theorem IsActiveSubspaceBasis.lam_nonneg {C_prior J_bar : Matrix (Fin d_m) (Fin d_m) ℝ}
    {Ψ_m : Matrix (Fin d_m) (Fin r_m) ℝ} {lam : Fin r_m → ℝ}
    (h : IsActiveSubspaceBasis C_prior J_bar Ψ_m lam) (hC : C_prior.PosDef) (hJ : J_bar.PosSemidef)
    (j : Fin r_m) : 0 ≤ lam j := generalizedEigenvalue_nonneg hC hJ (h.isPencilEigenpair j)
/-- **Existence of a sorted active subspace basis** of any rank `r_m ≤ d_m`. -/
theorem exists_isActiveSubspaceBasis_of_posSemidef {C_prior J_bar : Matrix (Fin d_m) (Fin d_m) ℝ}
    (hC : C_prior.PosDef) (hJ : J_bar.PosSemidef) (hr : r_m ≤ d_m) :
    ∃ (Ψ_m : Matrix (Fin d_m) (Fin r_m) ℝ) (lam : Fin r_m → ℝ),
      IsActiveSubspaceBasis C_prior J_bar Ψ_m lam ∧ ∀ j : Fin r_m, 0 ≤ lam j := by
  obtain ⟨W, lam_full, hW, _, hJW, hnn, hanti⟩ := exists_sorted_isPencilEigenbasis hC hJ
  refine ⟨W.submatrix id (Fin.castLE hr), fun j ↦ lam_full (Fin.castLE hr j),
    ⟨hW.transpose_submatrix_mul_mul_eq_one (Fin.castLE_injective hr), ?_,
      fun _ _ hij ↦ hanti (Fin.le_def.mpr hij)⟩, fun j ↦ hnn (Fin.castLE hr j)⟩
  ext i j; have hentry := congrFun (congrFun hJW i) (Fin.castLE hr j)
  rw [Matrix.mul_diagonal] at hentry; rw [Matrix.mul_diagonal]
  simpa only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq] using hentry
/-- Active subspace parameter projection $\boldsymbol{\Psi}_m^\top \mathbf{C}_{\mathrm{prior}}^{-1}
(\mathbf{m} - \mathbf{m}_{\mathrm{prior}})$. -/
def asProject (C_prior : Matrix (Fin d_m) (Fin d_m) ℝ) (m_prior : Fin d_m → ℝ)
    (Ψ_m : Matrix (Fin d_m) (Fin r_m) ℝ) (m : Fin d_m → ℝ) : Fin r_m → ℝ :=
  Ψ_mᵀ *ᵥ (C_prior⁻¹ *ᵥ (m - m_prior))
/-- Definitional unfolding of `asProject`. -/
theorem asProject_def (C_prior : Matrix (Fin d_m) (Fin d_m) ℝ) (m_prior : Fin d_m → ℝ)
    (Ψ_m : Matrix (Fin d_m) (Fin r_m) ℝ) (m : Fin d_m → ℝ) :
    asProject C_prior m_prior Ψ_m m = Ψ_mᵀ *ᵥ (C_prior⁻¹ *ᵥ (m - m_prior)) := by rfl
@[simp, grind =] theorem asProject_apply (C_prior : Matrix (Fin d_m) (Fin d_m) ℝ)
    (m_prior : Fin d_m → ℝ) (Ψ_m : Matrix (Fin d_m) (Fin r_m) ℝ) (m : Fin d_m → ℝ) (j : Fin r_m) :
    asProject C_prior m_prior Ψ_m m j = (Ψ_mᵀ *ᵥ (C_prior⁻¹ *ᵥ (m - m_prior))) j := by rfl
@[simp, grind =] theorem asProject_self (C_prior : Matrix (Fin d_m) (Fin d_m) ℝ)
    (m_prior : Fin d_m → ℝ) (Ψ_m : Matrix (Fin d_m) (Fin r_m) ℝ) :
    asProject C_prior m_prior Ψ_m m_prior = 0 := by simp [asProject_def]
/-- Active subspace parameter reconstruction $\mathbf{m}_{\mathrm{prior}} + \boldsymbol{\Psi}_m
\boldsymbol{\beta}_m$. -/
def asReconstruct (m_prior : Fin d_m → ℝ) (Ψ_m : Matrix (Fin d_m) (Fin r_m) ℝ)
    (β_m : Fin r_m → ℝ) : Fin d_m → ℝ := m_prior + Ψ_m *ᵥ β_m
/-- Definitional unfolding of `asReconstruct`. -/
theorem asReconstruct_def (m_prior : Fin d_m → ℝ) (Ψ_m : Matrix (Fin d_m) (Fin r_m) ℝ)
    (β_m : Fin r_m → ℝ) : asReconstruct m_prior Ψ_m β_m = m_prior + Ψ_m *ᵥ β_m := by rfl
@[simp, grind =] theorem asReconstruct_apply (m_prior : Fin d_m → ℝ)
    (Ψ_m : Matrix (Fin d_m) (Fin r_m) ℝ) (β_m : Fin r_m → ℝ) (i : Fin d_m) :
    asReconstruct m_prior Ψ_m β_m i = m_prior i + (Ψ_m *ᵥ β_m) i := by rfl
@[simp, grind =] theorem asReconstruct_zero (m_prior : Fin d_m → ℝ)
    (Ψ_m : Matrix (Fin d_m) (Fin r_m) ℝ) : asReconstruct m_prior Ψ_m 0 = m_prior := by
  simp [asReconstruct_def]
/-- **Left-inverse recovery**: `asProject` is a left inverse to `asReconstruct` under
`Ψ_mᵀ * C_prior⁻¹ * Ψ_m = 1`. -/
theorem asProject_asReconstruct {C_prior : Matrix (Fin d_m) (Fin d_m) ℝ}
    {Ψ_m : Matrix (Fin d_m) (Fin r_m) ℝ} (hΨ : Ψ_mᵀ * C_prior⁻¹ * Ψ_m = 1)
    (m_prior : Fin d_m → ℝ) (β_m : Fin r_m → ℝ) :
    asProject C_prior m_prior Ψ_m (asReconstruct m_prior Ψ_m β_m) = β_m := by
  rw [asProject_def, asReconstruct_def, add_sub_cancel_left, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, hΨ, Matrix.one_mulVec]
/-- Oblique $\mathbf{C}_{\mathrm{prior}}^{-1}$-orthogonal active subspace projector. -/
def asObliqueProjector (C_prior : Matrix (Fin d_m) (Fin d_m) ℝ)
    (Ψ_m : Matrix (Fin d_m) (Fin r_m) ℝ) : Matrix (Fin d_m) (Fin d_m) ℝ := Ψ_m * Ψ_mᵀ * C_prior⁻¹
/-- Definitional unfolding of `asObliqueProjector`. -/
theorem asObliqueProjector_def (C_prior : Matrix (Fin d_m) (Fin d_m) ℝ)
    (Ψ_m : Matrix (Fin d_m) (Fin r_m) ℝ) :
    asObliqueProjector C_prior Ψ_m = Ψ_m * Ψ_mᵀ * C_prior⁻¹ := by rfl
/-- Bridge identifying `asObliqueProjector` with `Matrix.pencilProjector C_prior⁻¹ Ψ_m`. -/
theorem asObliqueProjector_eq_pencilProjector (C_prior : Matrix (Fin d_m) (Fin d_m) ℝ)
    (Ψ_m : Matrix (Fin d_m) (Fin r_m) ℝ) :
    asObliqueProjector C_prior Ψ_m = Matrix.pencilProjector C_prior⁻¹ Ψ_m := by
  rw [asObliqueProjector_def, Matrix.pencilProjector_def]
/-- Centered reconstruction equals action of `asObliqueProjector C_prior Ψ_m` on `m - m_prior`. -/
theorem asReconstruct_asProject_sub (C_prior : Matrix (Fin d_m) (Fin d_m) ℝ)
    (m_prior : Fin d_m → ℝ) (Ψ_m : Matrix (Fin d_m) (Fin r_m) ℝ) (m : Fin d_m → ℝ) :
    asReconstruct m_prior Ψ_m (asProject C_prior m_prior Ψ_m m) - m_prior =
      asObliqueProjector C_prior Ψ_m *ᵥ (m - m_prior) := by
  rw [asReconstruct_def, asProject_def, asObliqueProjector_def, add_sub_cancel_left,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
/-- **Idempotence of `asObliqueProjector`** under `Ψ_mᵀ * C_prior⁻¹ * Ψ_m = 1`. -/
theorem asObliqueProjector_mul_self {C_prior : Matrix (Fin d_m) (Fin d_m) ℝ}
    {Ψ_m : Matrix (Fin d_m) (Fin r_m) ℝ} (hΨ : Ψ_mᵀ * C_prior⁻¹ * Ψ_m = 1) :
    asObliqueProjector C_prior Ψ_m * asObliqueProjector C_prior Ψ_m =
      asObliqueProjector C_prior Ψ_m := by
  rw [asObliqueProjector_eq_pencilProjector]; exact Matrix.pencilProjector_mul_self hΨ
/-- **Prior-precision isometric whitening** of `asReconstruct m_prior Ψ_m β_m - m_prior`. -/
theorem quadForm_inv_asReconstruct_sub {C_prior : Matrix (Fin d_m) (Fin d_m) ℝ}
    {Ψ_m : Matrix (Fin d_m) (Fin r_m) ℝ} (hΨ : Ψ_mᵀ * C_prior⁻¹ * Ψ_m = 1)
    (m_prior : Fin d_m → ℝ) (β_m : Fin r_m → ℝ) :
    quadForm C_prior⁻¹ (asReconstruct m_prior Ψ_m β_m - m_prior) = ∑ j : Fin r_m, (β_m j) ^ 2 := by
  rw [quadForm_def, asReconstruct_def, add_sub_cancel_left, dotProduct_mulVec_transpose,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hΨ, Matrix.one_mulVec]; simp [dotProduct, sq]
/-- **Exact $\mathbf{C}_{\mathrm{prior}}^{-1}$-Pythagorean decomposition** around `asProject`. -/
theorem quadForm_inv_sub_asReconstruct_eq_add {C_prior : Matrix (Fin d_m) (Fin d_m) ℝ}
    {Ψ_m : Matrix (Fin d_m) (Fin r_m) ℝ} (hC : C_prior.IsSymm)
    (hΨ : Ψ_mᵀ * C_prior⁻¹ * Ψ_m = 1) (m_prior m : Fin d_m → ℝ) (β_m : Fin r_m → ℝ) :
    let β_hat := asProject C_prior m_prior Ψ_m m
    quadForm C_prior⁻¹ (m - asReconstruct m_prior Ψ_m β_m) =
      quadForm C_prior⁻¹ (m - asReconstruct m_prior Ψ_m β_hat) +
        ∑ j : Fin r_m, (β_hat j - β_m j) ^ 2 := by
  intro β_hat
  have hCinv : C_prior⁻¹.IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hC.eq]
  let r := m - asReconstruct m_prior Ψ_m β_hat; let δ := β_hat - β_m
  have hsplit : m - asReconstruct m_prior Ψ_m β_m = r + Ψ_m *ᵥ δ := by
    simp only [r, δ, asReconstruct_def, Matrix.mulVec_sub]; abel
  have hortho : (Ψ_m *ᵥ δ) ⬝ᵥ (C_prior⁻¹ *ᵥ r) = 0 := by
    have hr : r = (m - m_prior) - Ψ_m *ᵥ β_hat := by simp only [r, asReconstruct_def]; abel
    rw [dotProduct_mulVec_transpose, hr, Matrix.mulVec_sub, Matrix.mulVec_sub, ← asProject_def,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hΨ, Matrix.one_mulVec, sub_self, dotProduct_zero]
  have hnorm_δ : quadForm C_prior⁻¹ (Ψ_m *ᵥ δ) = ∑ j : Fin r_m, (δ j) ^ 2 := by
    simpa [asReconstruct_def] using quadForm_inv_asReconstruct_sub hΨ 0 δ
  rw [hsplit, quadForm_add_of_isSymm hCinv, hortho, hnorm_δ]
  dsimp only [r, δ]; simp only [Pi.sub_apply]; ring
/-- **Exact $\mathbf{C}_{\mathrm{prior}}^{-1}$-norm decomposition of `m - m_prior`**. -/
theorem quadForm_inv_sub_eq_sum_sq_add {C_prior : Matrix (Fin d_m) (Fin d_m) ℝ}
    {Ψ_m : Matrix (Fin d_m) (Fin r_m) ℝ} (hC : C_prior.IsSymm)
    (hΨ : Ψ_mᵀ * C_prior⁻¹ * Ψ_m = 1) (m_prior m : Fin d_m → ℝ) :
    quadForm C_prior⁻¹ (m - m_prior) = (∑ j : Fin r_m, (asProject C_prior m_prior Ψ_m m j) ^ 2) +
      quadForm C_prior⁻¹ (m - asReconstruct m_prior Ψ_m (asProject C_prior m_prior Ψ_m m)) := by
  have h := quadForm_inv_sub_asReconstruct_eq_add hC hΨ m_prior m 0
  simp only [asReconstruct_zero, Pi.zero_apply, sub_zero] at h; linarith
/-- **Best $\mathbf{C}_{\mathrm{prior}}^{-1}$-norm subspace approximation** by `asProject`. -/
theorem quadForm_inv_sub_asReconstruct_asProject_le {C_prior : Matrix (Fin d_m) (Fin d_m) ℝ}
    {Ψ_m : Matrix (Fin d_m) (Fin r_m) ℝ} (hC : C_prior.IsSymm)
    (hΨ : Ψ_mᵀ * C_prior⁻¹ * Ψ_m = 1) (m_prior m : Fin d_m → ℝ) (β_m : Fin r_m → ℝ) :
    quadForm C_prior⁻¹ (m - asReconstruct m_prior Ψ_m (asProject C_prior m_prior Ψ_m m)) ≤
      quadForm C_prior⁻¹ (m - asReconstruct m_prior Ψ_m β_m) := by
  rw [quadForm_inv_sub_asReconstruct_eq_add hC hΨ m_prior m β_m]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
/-- **Exact Gaussian prior whitening pushforward** under `asProject` to `multivariateGaussian 0 1`.
-/
theorem map_asProject_multivariateGaussian {C_prior : Matrix (Fin d_m) (Fin d_m) ℝ}
    {Ψ_m : Matrix (Fin d_m) (Fin r_m) ℝ} (hC : C_prior.PosDef)
    (hΨ : Ψ_mᵀ * C_prior⁻¹ * Ψ_m = 1) (m_prior : Fin d_m → ℝ) :
    (multivariateGaussian (WithLp.toLp 2 m_prior) C_prior).map
        (fun m : EuclideanSpace ℝ (Fin d_m) ↦
          WithLp.toLp 2 (asProject C_prior m_prior Ψ_m m.ofLp)) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin r_m)) (1 : Matrix (Fin r_m) (Fin r_m) ℝ) := by
  let μ₀ : EuclideanSpace ℝ (Fin d_m) := WithLp.toLp 2 m_prior
  let P : Measure (EuclideanSpace ℝ (Fin d_m)) := multivariateGaussian μ₀ C_prior
  let A : Matrix (Fin r_m) (Fin d_m) ℝ := Ψ_mᵀ * C_prior⁻¹
  let L : EuclideanSpace ℝ (Fin d_m) →L[ℝ] EuclideanSpace ℝ (Fin r_m) :=
    A.toEuclideanLin.toContinuousLinearMap
  have hf_eq : (fun m : EuclideanSpace ℝ (Fin d_m) ↦
      WithLp.toLp 2 (asProject C_prior m_prior Ψ_m m.ofLp)) = L ∘ (fun m ↦ m - μ₀) := by
    ext m j; change asProject C_prior m_prior Ψ_m m.ofLp j = (A *ᵥ (m.ofLp - m_prior)) j
    rw [asProject_def, ← Matrix.mulVec_mulVec]
  have hmap_eq : (multivariateGaussian μ₀ C_prior).map (L ∘ (fun m ↦ m - μ₀)) =
      (P.map (fun m ↦ m - μ₀)).map L :=
    (Measure.map_map L.measurable (measurable_id.sub_const μ₀)).symm
  rw [hf_eq]; dsimp only [μ₀] at hmap_eq; rw [hmap_eq]; apply IsGaussian.ext
  · have hmean : ∫ x, x ∂P.map (fun m ↦ m - μ₀) = 0 := by
      rw [integral_map_of_stronglyMeasurable (φ := fun m ↦ m - μ₀) (f := fun x ↦ x)
          (measurable_id.sub_const μ₀) stronglyMeasurable_id,
        integral_sub (f := fun x ↦ x) (g := fun _ ↦ μ₀)
          IsGaussian.integrable_id (integrable_const μ₀)]
      have h1 : ∫ x, x ∂P = μ₀ := by simpa only [id_eq] using integral_id_multivariateGaussian
      rw [h1, integral_const, probReal_univ, one_smul, sub_self]
    have hmeanL : ∫ x, id x ∂(P.map (fun m ↦ m - μ₀)).map L = 0 := by
      change ∫ x, x ∂(P.map (fun m ↦ m - μ₀)).map L = 0
      rw [ContinuousLinearMap.integral_id_map IsGaussian.integrable_id L, hmean, map_zero]
    rw [hmeanL]; exact (integral_id_multivariateGaussian).symm
  · ext x y
    rw [covarianceBilin_map IsGaussian.memLp_two_id L,
      covarianceBilin_multivariateGaussian Matrix.PosSemidef.one]
    have hshift : covarianceBilin (P.map (fun m ↦ m - μ₀)) = covarianceBilin P := by
      ext u v; have hsub : (fun m : EuclideanSpace ℝ (Fin d_m) ↦ m - μ₀) = fun m ↦ -μ₀ + m := by
        ext m; simp [sub_eq_add_neg, add_comm]
      rw [hsub, covarianceBilin_map_const_add]
    rw [hshift, covarianceBilin_multivariateGaussian hC.posSemidef]
    have hadj : ∀ u : EuclideanSpace ℝ (Fin r_m), (L.adjoint u).ofLp = Aᵀ *ᵥ u.ofLp := fun u ↦ by
      have hlin : ContinuousLinearMap.adjoint L =
          (LinearMap.adjoint A.toEuclideanLin).toContinuousLinearMap := rfl
      rw [hlin, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial]; rfl
    rw [hadj x, hadj y]
    have hC_det : IsUnit C_prior.det := isUnit_iff_ne_zero.mpr hC.det_pos.ne'
    have hAT : Aᵀ = C_prior⁻¹ * Ψ_m := by
      simp only [A, Matrix.transpose_mul, Matrix.transpose_transpose, hC.inv.isHermitian.isSymm.eq]
    have hACA : A * C_prior * Aᵀ = 1 := by
      calc A * C_prior * Aᵀ = Ψ_mᵀ * (C_prior⁻¹ * C_prior) * C_prior⁻¹ * Ψ_m := by
            rw [hAT]; simp only [A, Matrix.mul_assoc]
        _ = 1 := by rw [Matrix.nonsing_inv_mul C_prior hC_det, Matrix.mul_one, hΨ]
    calc (Aᵀ *ᵥ x.ofLp) ⬝ᵥ (C_prior *ᵥ (Aᵀ *ᵥ y.ofLp))
        = x.ofLp ⬝ᵥ ((A * C_prior * Aᵀ) *ᵥ y.ofLp) := by
          rw [dotProduct_mulVec_transpose Aᵀ, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
            Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = x.ofLp ⬝ᵥ (1 *ᵥ y.ofLp) := by rw [hACA]
/-- State snapshot matrix $\mathbf{U} \in \mathbb{R}^{d_u \times M_P K}$ via `finProdFinEquiv`. -/
def snapshotMatrix (u_traj : Fin M_P → Fin K → Fin d_u → ℝ) : Matrix (Fin d_u) (Fin (M_P * K)) ℝ :=
  Matrix.of fun i q ↦ u_traj (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 i
/-- Definitional unfolding of `snapshotMatrix`. -/
theorem snapshotMatrix_def (u_traj : Fin M_P → Fin K → Fin d_u → ℝ) : snapshotMatrix u_traj =
    Matrix.of fun i q ↦ u_traj (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 i := by rfl
@[simp, grind =] theorem snapshotMatrix_apply (u_traj : Fin M_P → Fin K → Fin d_u → ℝ)
    (i : Fin d_u) (q : Fin (M_P * K)) : snapshotMatrix u_traj i q =
      u_traj (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 i := by rfl
/-- Entrywise evaluation of `snapshotMatrix` at a product index `finProdFinEquiv (s, k)`. -/
theorem snapshotMatrix_finProdFinEquiv (u_traj : Fin M_P → Fin K → Fin d_u → ℝ)
    (i : Fin d_u) (s : Fin M_P) (k : Fin K) :
    snapshotMatrix u_traj i (finProdFinEquiv (s, k)) = u_traj s k i := by
  rw [snapshotMatrix_apply, Equiv.symm_apply_apply]
/-- Empirical snapshot mean vector $\bar{\mathbf{u}} = (1 / N_{\mathrm{snap}}) \sum_q \mathbf{U}_q$.
-/
def snapshotMean (U : Matrix (Fin d_u) (Fin N_snap) ℝ) (i : Fin d_u) : ℝ :=
  (1 / (N_snap : ℝ)) * ∑ q : Fin N_snap, U i q
/-- Definitional unfolding of `snapshotMean`. -/
theorem snapshotMean_def (U : Matrix (Fin d_u) (Fin N_snap) ℝ) :
    snapshotMean U = fun i ↦ (1 / (N_snap : ℝ)) * ∑ q : Fin N_snap, U i q := by rfl
@[simp, grind =] theorem snapshotMean_apply (U : Matrix (Fin d_u) (Fin N_snap) ℝ) (i : Fin d_u) :
    snapshotMean U i = (1 / (N_snap : ℝ)) * ∑ q : Fin N_snap, U i q := by rfl
/-- Centered snapshot matrix $\hat{\mathbf{U}} = \mathbf{U} - \bar{\mathbf{u}} \mathbf{1}^\top$. -/
def centeredSnapshotMatrix (U : Matrix (Fin d_u) (Fin N_snap) ℝ) :
    Matrix (Fin d_u) (Fin N_snap) ℝ := Matrix.of fun i q ↦ U i q - snapshotMean U i
/-- Definitional unfolding of `centeredSnapshotMatrix`. -/
theorem centeredSnapshotMatrix_def (U : Matrix (Fin d_u) (Fin N_snap) ℝ) :
    centeredSnapshotMatrix U = Matrix.of fun i q ↦ U i q - snapshotMean U i := by rfl
@[simp, grind =] theorem centeredSnapshotMatrix_apply (U : Matrix (Fin d_u) (Fin N_snap) ℝ)
    (i : Fin d_u) (q : Fin N_snap) :
    centeredSnapshotMatrix U i q = U i q - snapshotMean U i := by rfl
/-- Every row of `centeredSnapshotMatrix U` has zero column sum whenever `0 < N_snap`. -/
theorem sum_centeredSnapshotMatrix_eq_zero (hN : 0 < N_snap) (U : Matrix (Fin d_u) (Fin N_snap) ℝ)
    (i : Fin d_u) : ∑ q : Fin N_snap, centeredSnapshotMatrix U i q = 0 := by
  have hN0 : (N_snap : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [centeredSnapshotMatrix_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, snapshotMean_apply]; field_simp [hN0]; ring
/-- Orthonormal PCA state basis predicate $\boldsymbol{\Psi}_u^\top \boldsymbol{\Psi}_u =
\mathbf{I}_{r_u}$. -/
def IsPcaBasis (Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ) : Prop := Ψ_uᵀ * Ψ_u = 1
/-- Definitional unfolding of `IsPcaBasis`. -/
theorem isPcaBasis_def (Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ) :
    IsPcaBasis Ψ_u = (Ψ_uᵀ * Ψ_u = 1) := by rfl
@[simp, grind =] theorem isPcaBasis_iff {Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ} :
    IsPcaBasis Ψ_u ↔ Ψ_uᵀ * Ψ_u = 1 := by rfl
/-- PCA state projection $\boldsymbol{\Psi}_u^\top (\mathbf{u} - \bar{\mathbf{u}})$. -/
def pcaProject (u_bar : Fin d_u → ℝ) (Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ) (u : Fin d_u → ℝ) :
    Fin r_u → ℝ := Ψ_uᵀ *ᵥ (u - u_bar)
/-- Definitional unfolding of `pcaProject`. -/
theorem pcaProject_def (u_bar : Fin d_u → ℝ) (Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ)
    (u : Fin d_u → ℝ) : pcaProject u_bar Ψ_u u = Ψ_uᵀ *ᵥ (u - u_bar) := by rfl
@[simp, grind =] theorem pcaProject_apply (u_bar : Fin d_u → ℝ) (Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ)
    (u : Fin d_u → ℝ) (j : Fin r_u) : pcaProject u_bar Ψ_u u j = (Ψ_uᵀ *ᵥ (u - u_bar)) j := by rfl
/-- PCA state reconstruction $\bar{\mathbf{u}} + \boldsymbol{\Psi}_u \boldsymbol{\beta}_u$. -/
def pcaReconstruct (u_bar : Fin d_u → ℝ) (Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ) (β_u : Fin r_u → ℝ) :
    Fin d_u → ℝ := u_bar + Ψ_u *ᵥ β_u
/-- Definitional unfolding of `pcaReconstruct`. -/
theorem pcaReconstruct_def (u_bar : Fin d_u → ℝ) (Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ)
    (β_u : Fin r_u → ℝ) : pcaReconstruct u_bar Ψ_u β_u = u_bar + Ψ_u *ᵥ β_u := by rfl
@[simp, grind =] theorem pcaReconstruct_apply (u_bar : Fin d_u → ℝ)
    (Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ) (β_u : Fin r_u → ℝ) (i : Fin d_u) :
    pcaReconstruct u_bar Ψ_u β_u i = u_bar i + (Ψ_u *ᵥ β_u) i := by rfl
/-- Left-inverse recovery `pcaProject u_bar Ψ_u (pcaReconstruct u_bar Ψ_u β_u) = β_u`. -/
theorem pcaProject_pcaReconstruct {Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ} (hΨ : IsPcaBasis Ψ_u)
    (u_bar : Fin d_u → ℝ) (β_u : Fin r_u → ℝ) :
    pcaProject u_bar Ψ_u (pcaReconstruct u_bar Ψ_u β_u) = β_u := by
  rw [pcaProject_def, pcaReconstruct_def, add_sub_cancel_left, Matrix.mulVec_mulVec,
    isPcaBasis_iff.mp hΨ, Matrix.one_mulVec]
/-- **Euclidean Pythagorean decomposition for PCA reconstruction**. -/
theorem norm_sq_sub_pcaReconstruct_eq_add {Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ} (hΨ : IsPcaBasis Ψ_u)
    (u_bar u : Fin d_u → ℝ) (β_u : Fin r_u → ℝ) :
    let β_hat := pcaProject u_bar Ψ_u u
    ‖WithLp.toLp 2 (u - pcaReconstruct u_bar Ψ_u β_u)‖ ^ 2 =
      ‖WithLp.toLp 2 (u - pcaReconstruct u_bar Ψ_u β_hat)‖ ^ 2 +
        ∑ j : Fin r_u, (β_hat j - β_u j) ^ 2 := by
  intro β_hat
  have h1 : ∀ w : Fin d_u → ℝ,
      ‖WithLp.toLp 2 w‖ ^ 2 = quadForm (1 : Matrix (Fin d_u) (Fin d_u) ℝ) w :=
    fun w ↦ by rw [norm_sq_toLp_eq_sum_sq, quadForm_def, Matrix.one_mulVec]; simp [dotProduct, sq]
  have hΨ1 : Ψ_uᵀ * (1 : Matrix (Fin d_u) (Fin d_u) ℝ)⁻¹ * Ψ_u = 1 := by
    simpa only [inv_one, Matrix.mul_one] using isPcaBasis_iff.mp hΨ
  have hbeta : β_hat = asProject 1 u_bar Ψ_u u := by
    simp [β_hat, pcaProject_def, asProject_def, inv_one]
  rw [h1, h1, hbeta]
  simpa [pcaReconstruct_def, asReconstruct_def] using
    quadForm_inv_sub_asReconstruct_eq_add Matrix.isSymm_one hΨ1 u_bar u β_u
/-- **Euclidean best-approximation optimality of PCA projection**. -/
theorem norm_toLp_sub_pcaReconstruct_pcaProject_le {Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ}
    (hΨ : IsPcaBasis Ψ_u) (u_bar u : Fin d_u → ℝ) (β_u : Fin r_u → ℝ) :
    ‖WithLp.toLp 2 (u - pcaReconstruct u_bar Ψ_u (pcaProject u_bar Ψ_u u))‖ ≤
      ‖WithLp.toLp 2 (u - pcaReconstruct u_bar Ψ_u β_u)‖ := by
  have hsq : ‖WithLp.toLp 2 (u - pcaReconstruct u_bar Ψ_u (pcaProject u_bar Ψ_u u))‖ ^ 2 ≤
      ‖WithLp.toLp 2 (u - pcaReconstruct u_bar Ψ_u β_u)‖ ^ 2 := by
    rw [norm_sq_sub_pcaReconstruct_eq_add hΨ u_bar u β_u]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq
/-- Squared Frobenius norm $\|M\|_F^2 = \sum_{i, j} M_{ij}^2$ of a real matrix. -/
def frobeniusNormSq {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) : ℝ :=
  ∑ i : m, ∑ j : n, (M i j) ^ 2
/-- Definitional unfolding of `frobeniusNormSq`. -/
theorem frobeniusNormSq_def {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    frobeniusNormSq M = ∑ i : m, ∑ j : n, (M i j) ^ 2 := by rfl
/-- Nonnegativity of `frobeniusNormSq`. -/
theorem frobeniusNormSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    0 ≤ frobeniusNormSq M := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
@[simp, grind =] theorem frobeniusNormSq_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : frobeniusNormSq M = 0 ↔ M = 0 := by
  constructor
  · intro h; rw [frobeniusNormSq_def] at h
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (s := (Finset.univ : Finset m))
      (f := fun i ↦ ∑ j : n, (M i j) ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp h
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (s := (Finset.univ : Finset n))
      (f := fun j ↦ (M i j) ^ 2) (fun _ _ ↦ sq_nonneg _)).mp (hall i (Finset.mem_univ i))
    exact sq_eq_zero_iff.mp (hi j (Finset.mem_univ j))
  · rintro rfl; simp [frobeniusNormSq_def]
/-- Trace identity `frobeniusNormSq M = (Mᵀ * M).trace`. -/
theorem frobeniusNormSq_eq_trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : frobeniusNormSq M = (Mᵀ * M).trace := by
  rw [frobeniusNormSq_def, Matrix.trace, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.mul_apply, sq]
/-- Rank-`r` SVD factorized matrix $\boldsymbol{\Psi}\,\mathrm{diag}(\boldsymbol{\sigma})\,
\boldsymbol{\Phi}^\top$. -/
def truncatedSvdMatrix {r : ℕ} (Ψ : Matrix (Fin d_u) (Fin r) ℝ) (σ : Fin r → ℝ)
    (Φ : Matrix (Fin N_snap) (Fin r) ℝ) : Matrix (Fin d_u) (Fin N_snap) ℝ :=
  Ψ * Matrix.diagonal σ * Φᵀ
/-- Definitional unfolding of `truncatedSvdMatrix`. -/
theorem truncatedSvdMatrix_def {r : ℕ} (Ψ : Matrix (Fin d_u) (Fin r) ℝ) (σ : Fin r → ℝ)
    (Φ : Matrix (Fin N_snap) (Fin r) ℝ) :
    truncatedSvdMatrix Ψ σ Φ = Ψ * Matrix.diagonal σ * Φᵀ := by rfl
/-- Squared Frobenius norm of `truncatedSvdMatrix Ψ σ Φ` equals `∑ j, (σ j) ^ 2`. -/
theorem frobeniusNormSq_truncatedSvdMatrix {r : ℕ} {Ψ : Matrix (Fin d_u) (Fin r) ℝ}
    {Φ : Matrix (Fin N_snap) (Fin r) ℝ} (hΨ : Ψᵀ * Ψ = 1) (hΦ : Φᵀ * Φ = 1) (σ : Fin r → ℝ) :
    frobeniusNormSq (truncatedSvdMatrix Ψ σ Φ) = ∑ j : Fin r, (σ j) ^ 2 := by
  rw [frobeniusNormSq_eq_trace_transpose_mul, truncatedSvdMatrix_def]
  have htr : ((Ψ * Matrix.diagonal σ * Φᵀ)ᵀ * (Ψ * Matrix.diagonal σ * Φᵀ)).trace =
      (Matrix.diagonal (fun j : Fin r ↦ (σ j) ^ 2)).trace := by
    calc ((Ψ * Matrix.diagonal σ * Φᵀ)ᵀ * (Ψ * Matrix.diagonal σ * Φᵀ)).trace
        = (Φ * (Matrix.diagonal σ * (Ψᵀ * Ψ) * Matrix.diagonal σ * Φᵀ)).trace := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
            Matrix.mul_assoc]
      _ = (Matrix.diagonal σ * Matrix.diagonal σ * (Φᵀ * Φ)).trace := by
          rw [hΨ, Matrix.mul_one, Matrix.trace_mul_comm Φ]; simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun j : Fin r ↦ (σ j) ^ 2)).trace := by
          rw [hΦ, Matrix.mul_one, Matrix.diagonal_mul_diagonal]; congr 2; ext j; ring
  rw [htr, Matrix.trace_diagonal]
/-- **Eckart–Young–type exact Frobenius squared-norm residual** at truncation rank `r_u ≤ R`. -/
theorem frobeniusNormSq_sub_truncatedSvdMatrix_castLE {R : ℕ} {Ψ : Matrix (Fin d_u) (Fin R) ℝ}
    {Φ : Matrix (Fin N_snap) (Fin R) ℝ} (hΨ : Ψᵀ * Ψ = 1) (hΦ : Φᵀ * Φ = 1) (σ : Fin R → ℝ)
    (hr : r_u ≤ R) : frobeniusNormSq (truncatedSvdMatrix Ψ σ Φ -
      truncatedSvdMatrix (Ψ.submatrix id (Fin.castLE hr)) (fun k ↦ σ (Fin.castLE hr k))
        (Φ.submatrix id (Fin.castLE hr))) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin R ↦ r_u ≤ j.val), (σ j) ^ 2 := by
  have hsub : truncatedSvdMatrix (Ψ.submatrix id (Fin.castLE hr)) (fun k ↦ σ (Fin.castLE hr k))
      (Φ.submatrix id (Fin.castLE hr)) =
      truncatedSvdMatrix Ψ (fun j : Fin R ↦ if j.val < r_u then σ j else 0) Φ := by
    ext i q; rw [truncatedSvdMatrix_def, truncatedSvdMatrix_def, Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.submatrix_apply, id_eq, Matrix.transpose_apply]
    rw [sum_castLE_eq_sum_filter hr (fun j ↦ Ψ i j * σ j * Φ q j), Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  have hdiff : truncatedSvdMatrix Ψ σ Φ -
      truncatedSvdMatrix Ψ (fun j : Fin R ↦ if j.val < r_u then σ j else 0) Φ =
      truncatedSvdMatrix Ψ (fun j : Fin R ↦ if j.val < r_u then 0 else σ j) Φ := by
    simp only [truncatedSvdMatrix_def, ← Matrix.sub_mul, ← Matrix.mul_sub]; congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq]; split_ifs <;> ring
    · simp [hij]
  rw [hsub, hdiff, frobeniusNormSq_truncatedSvdMatrix hΨ hΦ]
  have hcompl : Finset.univ.filter (fun j : Fin R ↦ r_u ≤ j.val) =
      Finset.univ.filter (fun j : Fin R ↦ ¬ j.val < r_u) := by ext j; simp [not_lt]
  rw [hcompl, Finset.sum_filter]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
/-- Cumulative PCA variance-explained ratio $(\sum_{k < r_u} \sigma_k^2) / \sum_{j < R} \sigma_j^2$.
-/
def pcaVarianceExplainedRatio {R : ℕ} (σ : Fin R → ℝ) (r_u : ℕ) (hr : r_u ≤ R) : ℝ :=
  (∑ k : Fin r_u, (σ (Fin.castLE hr k)) ^ 2) / ∑ j : Fin R, (σ j) ^ 2
/-- Definitional unfolding of `pcaVarianceExplainedRatio`. -/
theorem pcaVarianceExplainedRatio_def {R : ℕ} (σ : Fin R → ℝ) (r_u : ℕ) (hr : r_u ≤ R) :
    pcaVarianceExplainedRatio σ r_u hr =
      (∑ k : Fin r_u, (σ (Fin.castLE hr k)) ^ 2) / ∑ j : Fin R, (σ j) ^ 2 := by rfl
/-- `pcaVarianceExplainedRatio σ r_u hr` lies in `[0, 1]`. -/
theorem pcaVarianceExplainedRatio_mem_Icc {R : ℕ} (σ : Fin R → ℝ) (r_u : ℕ) (hr : r_u ≤ R) :
    pcaVarianceExplainedRatio σ r_u hr ∈ Set.Icc 0 1 := by
  rw [pcaVarianceExplainedRatio_def]
  have hle : (∑ k : Fin r_u, (σ (Fin.castLE hr k)) ^ 2) ≤ ∑ j : Fin R, (σ j) ^ 2 := by
    rw [sum_castLE_eq_sum_filter hr (fun j ↦ (σ j) ^ 2)]
    exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg (σ j)
  exact ⟨div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    div_le_one_of_le₀ hle (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)⟩
/-- Relative squared Frobenius error equals `1 - pcaVarianceExplainedRatio σ r_u hr`. -/
theorem one_sub_pcaVarianceExplainedRatio_eq_frobenius_ratio {R : ℕ}
    {Ψ : Matrix (Fin d_u) (Fin R) ℝ} {Φ : Matrix (Fin N_snap) (Fin R) ℝ}
    (hΨ : Ψᵀ * Ψ = 1) (hΦ : Φᵀ * Φ = 1) {σ : Fin R → ℝ} (hσ : 0 < ∑ j : Fin R, (σ j) ^ 2)
    (hr : r_u ≤ R) : 1 - pcaVarianceExplainedRatio σ r_u hr =
      frobeniusNormSq (truncatedSvdMatrix Ψ σ Φ -
        truncatedSvdMatrix (Ψ.submatrix id (Fin.castLE hr)) (fun k ↦ σ (Fin.castLE hr k))
          (Φ.submatrix id (Fin.castLE hr))) / frobeniusNormSq (truncatedSvdMatrix Ψ σ Φ) := by
  rw [pcaVarianceExplainedRatio_def, frobeniusNormSq_sub_truncatedSvdMatrix_castLE hΨ hΦ σ hr,
    frobeniusNormSq_truncatedSvdMatrix hΨ hΦ σ]
  have hcompl : Finset.univ.filter (fun j : Fin R ↦ r_u ≤ j.val) =
      Finset.univ.filter (fun j : Fin R ↦ ¬ j.val < r_u) := by ext j; simp [not_lt]
  have hpart := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin R)))
    (p := fun j : Fin R ↦ j.val < r_u) (f := fun j ↦ (σ j) ^ 2)
  rw [← hcompl, ← sum_castLE_eq_sum_filter hr (fun j ↦ (σ j) ^ 2)] at hpart
  field_simp [hσ.ne']; linarith
end DualDimensionReduction

end Papers.arxiv_2601_05868
