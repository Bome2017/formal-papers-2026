module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Dimitrios G. Patsatzis, Alessandro Della Pia,
Lucia Russo, and Constantinos Siettos, "RANDSMAPs: Random-Feature/multi-Scale Neural Decoders
with Mass Preservation", arXiv:2601.14794 (v1), https://arxiv.org/abs/2601.14794. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2601_14794.RandomFeatureKernels

import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Topology.Instances.Matrix

/-!
# Random-Feature Neural Decoders: Tikhonov Duality, SVD Filter, and Convergence to DDM

Formalizes the unconstrained RFNN decoder, Tikhonov duality, compact-SVD filter, zero-damping
Moore–Penrose limit, RKHS kernel-ridge equivalence, and deterministic + in-probability convergence
to Double Diffusion Maps (`ddmReconstruct`) in Sections 4.1a and 4.1b of Dimitrios G. Patsatzis,
Alessandro Della Pia, Lucia Russo, and Constantinos Siettos, *RANDSMAPs: Random-Feature/multi-Scale
Neural Decoders with Mass Preservation* (`arXiv:2601.14794v1`), all placed in
`namespace Papers.arxiv_2601_14794`.

## Main declarations

- `Papers.arxiv_2601_14794.rfnnFeatureMatrix`, `Papers.arxiv_2601_14794.rfnnRecon`,
  `Papers.arxiv_2601_14794.rfnnRecon_rfnnFeatureMatrix_apply`,
  `Papers.arxiv_2601_14794.rfnnObjective`, `Papers.arxiv_2601_14794.rfnnVanillaTikhonov`,
  `Papers.arxiv_2601_14794.rfnnDualTikhonov`,
  `Papers.arxiv_2601_14794.rfnnVanillaTikhonov_eq_dual`,
  `Papers.arxiv_2601_14794.isLeast_rfnnObjective`,
  `Papers.arxiv_2601_14794.rfnnObjective_eq_iff`,
  `Papers.arxiv_2601_14794.rfnnSVDTikhonov_eq_vanillaTikhonov`,
  `Papers.arxiv_2601_14794.rfnnSVDTikhonov_eq_sum_vecMulVec`,
  `Papers.arxiv_2601_14794.tendsto_rfnnVanillaTikhonov_zero`,
  `Papers.arxiv_2601_14794.rfnnSVDPinv_eq_pinv_mul`.
- `Papers.arxiv_2601_14794.rfnnKernelRegRecon`,
  `Papers.arxiv_2601_14794.rfnnRkhsCoeffs`,
  `Papers.arxiv_2601_14794.transpose_mul_rfnnRkhsCoeffs_eq_dual`,
  `Papers.arxiv_2601_14794.rfnnKernelRegRecon_eq_transpose_rkhsCoeffs_mul`,
  `Papers.arxiv_2601_14794.rfnnDualTikhonov_recon_eq_kernelReg`,
  `Papers.arxiv_2601_14794.rfnnRecon_rfnnDualTikhonov_eq_kernelReg`,
  `Papers.arxiv_2601_14794.rffPinv_recon_eq_kernelPinv`,
  `Papers.arxiv_2601_14794.tendsto_rfnnKernelRegRecon_of_tendsto`,
  `Papers.arxiv_2601_14794.ddmReconstruct_eq_mul_inv_mul`,
  `Papers.arxiv_2601_14794.gaussianRbfCrossKernelMatrix`,
  `Papers.arxiv_2601_14794.tendsto_pinv_recon_ddmReconstruct`,
  `Papers.arxiv_2601_14794.tendsto_rfnnKernelRegRecon_nhdsWithin_zero_ddmReconstruct`,
  `Papers.arxiv_2601_14794.tendsto_pinv_recon_ddmReconstruct_isotropic`,
  `Papers.arxiv_2601_14794.tendsto_pinv_recon_ddmReconstruct_gaussianRbf`,
  `Papers.arxiv_2601_14794.prob_norm_rffKernelRegRecon_sub_tendsto_zero`,
  `Papers.arxiv_2601_14794.prob_norm_rffPinvRecon_sub_ddmReconstruct_tendsto_zero`,
  `Papers.arxiv_2601_14794.prob_norm_rffFeaturePinvRecon_sub_ddmReconstruct_tendsto_zero`,
  `Papers.arxiv_2601_14794.prob_norm_rffPinvRecon_sub_ddmReconstruct_gaussianRbf_tendsto_zero`,
  and `prob_norm_rffFeaturePinvRecon_sub_ddmReconstruct_gaussianRbf_tendsto_zero`.
- `Papers.arxiv_2601_14794.exists_rff_witness_fin_two`,
  `Papers.arxiv_2601_14794.exists_rff_prob_convergence_witness`.

## Source correspondence

- Section 4.1 (`template.tex`, lines 310–561): `\label{eq:RFNNBasis}`–`\label{eq:RFNN_dec}`, and
  `\label{eq:DoubleDMs_mat_main}`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_14794

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix Topology

/-! ## Section 1: Unconstrained RFNN Decoder, Tikhonov Duality, and SVD Limit -/

section UnconstrainedRFNN

/-- Augmented RFNN feature matrix `Φ_S = [1_n | ΦTilde] : Matrix (Fin n) (Fin (P + 1)) ℝ`. -/
@[expose] def rfnnFeatureMatrix {n P : ℕ} (ΦTilde : Matrix (Fin n) (Fin P) ℝ) :
    Matrix (Fin n) (Fin (P + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.cases (1 : ℝ) (fun k ↦ ΦTilde i k) j

/-- Definitional formula for `Papers.arxiv_2601_14794.rfnnFeatureMatrix`. -/
theorem rfnnFeatureMatrix_def {n P : ℕ} (ΦTilde : Matrix (Fin n) (Fin P) ℝ) :
    rfnnFeatureMatrix ΦTilde = Matrix.of fun i j ↦ Fin.cases (1 : ℝ) (fun k ↦ ΦTilde i k) j :=
  rfl

/-- First (bias) column of `Papers.arxiv_2601_14794.rfnnFeatureMatrix` equals `1`. -/
@[simp, grind =] theorem rfnnFeatureMatrix_apply_zero {n P : ℕ}
    (ΦTilde : Matrix (Fin n) (Fin P) ℝ) (i : Fin n) : rfnnFeatureMatrix ΦTilde i 0 = 1 := rfl

/-- Non-bias columns of `Papers.arxiv_2601_14794.rfnnFeatureMatrix` agree with `ΦTilde`. -/
@[simp, grind =] theorem rfnnFeatureMatrix_apply_succ {n P : ℕ}
    (ΦTilde : Matrix (Fin n) (Fin P) ℝ) (i : Fin n) (k : Fin P) :
    rfnnFeatureMatrix ΦTilde i k.succ = ΦTilde i k := rfl

/-- Batch RFNN decoder reconstruction `X_hat^* = A_Sᵀ * ΦStarᵀ : Matrix (Fin M) (Fin L) ℝ`. -/
@[expose] def rfnnRecon {M L P : ℕ} (A_S : Matrix (Fin (P + 1)) (Fin M) ℝ)
    (ΦStar : Matrix (Fin L) (Fin (P + 1)) ℝ) : Matrix (Fin M) (Fin L) ℝ := A_Sᵀ * ΦStarᵀ

/-- Definitional formula for `Papers.arxiv_2601_14794.rfnnRecon`. -/
theorem rfnnRecon_def {M L P : ℕ} (A_S : Matrix (Fin (P + 1)) (Fin M) ℝ)
    (ΦStar : Matrix (Fin L) (Fin (P + 1)) ℝ) : rfnnRecon A_S ΦStar = A_Sᵀ * ΦStarᵀ := rfl

/-- **Entrywise RFNN reconstruction (`\eqref{eq:RFNN}` + `\eqref{eq:RFNN_dec}`):** evaluating
`rfnnRecon A_S (rfnnFeatureMatrix ΦTildeStar)` at output coordinate `j` and test point `l`
separates the bias `A_S 0 j` from the linear combination of random features. -/
theorem rfnnRecon_rfnnFeatureMatrix_apply {M L P : ℕ}
    (A_S : Matrix (Fin (P + 1)) (Fin M) ℝ) (ΦTildeStar : Matrix (Fin L) (Fin P) ℝ)
    (j : Fin M) (l : Fin L) :
    rfnnRecon A_S (rfnnFeatureMatrix ΦTildeStar) j l =
      A_S 0 j + ∑ k : Fin P, A_S k.succ j * ΦTildeStar l k := by
  rw [rfnnRecon_def, Matrix.mul_apply, Fin.sum_univ_succ]
  simp [rfnnFeatureMatrix_apply_zero, rfnnFeatureMatrix_apply_succ]

open scoped Matrix.Norms.Frobenius in
/-- Frobenius-squared Tikhonov objective `‖X_Sᵀ - Φ_S * A_S‖_F ^ 2 + lam * ‖A_S‖_F ^ 2`. -/
@[expose] def rfnnObjective {n M P : ℕ} (Φ_S : Matrix (Fin n) (Fin (P + 1)) ℝ)
    (X_S : Matrix (Fin M) (Fin n) ℝ) (lam : ℝ) (A_S : Matrix (Fin (P + 1)) (Fin M) ℝ) : ℝ :=
  ‖X_Sᵀ - Φ_S * A_S‖ ^ 2 + lam * ‖A_S‖ ^ 2

open scoped Matrix.Norms.Frobenius in
/-- Definitional formula for `Papers.arxiv_2601_14794.rfnnObjective`. -/
theorem rfnnObjective_def {n M P : ℕ} (Φ_S : Matrix (Fin n) (Fin (P + 1)) ℝ)
    (X_S : Matrix (Fin M) (Fin n) ℝ) (lam : ℝ) (A_S : Matrix (Fin (P + 1)) (Fin M) ℝ) :
    rfnnObjective Φ_S X_S lam A_S = ‖X_Sᵀ - Φ_S * A_S‖ ^ 2 + lam * ‖A_S‖ ^ 2 := rfl

/-- Primal Tikhonov regularized solution `A_S = (Φ_Sᵀ * Φ_S + lam • 1)⁻¹ * Φ_Sᵀ * X_Sᵀ`. -/
@[expose] def rfnnVanillaTikhonov {n M Q : ℕ} (Φ_S : Matrix (Fin n) (Fin Q) ℝ)
    (X_S : Matrix (Fin M) (Fin n) ℝ) (lam : ℝ) : Matrix (Fin Q) (Fin M) ℝ :=
  (Φ_Sᵀ * Φ_S + lam • 1)⁻¹ * Φ_Sᵀ * X_Sᵀ

/-- Definitional formula for `Papers.arxiv_2601_14794.rfnnVanillaTikhonov`. -/
theorem rfnnVanillaTikhonov_def {n M Q : ℕ} (Φ_S : Matrix (Fin n) (Fin Q) ℝ)
    (X_S : Matrix (Fin M) (Fin n) ℝ) (lam : ℝ) :
    rfnnVanillaTikhonov Φ_S X_S lam = (Φ_Sᵀ * Φ_S + lam • 1)⁻¹ * Φ_Sᵀ * X_Sᵀ := rfl

/-- Expresses `rfnnVanillaTikhonov` via `Matrix.tikhonovMatrix`. -/
theorem rfnnVanillaTikhonov_eq_tikhonovMatrix_mul {n M Q : ℕ} (Φ_S : Matrix (Fin n) (Fin Q) ℝ)
    (X_S : Matrix (Fin M) (Fin n) ℝ) (lam : ℝ) :
    rfnnVanillaTikhonov Φ_S X_S lam = Φ_S.tikhonovMatrix lam * X_Sᵀ := by
  rw [rfnnVanillaTikhonov_def, tikhonovMatrix_def, conjTranspose_eq_transpose_of_trivial]
  simp only [RCLike.ofReal_real_eq_id, id_eq]

/-- Dual Tikhonov regularized solution `A_S = Φ_Sᵀ * (Φ_S * Φ_Sᵀ + lam • 1)⁻¹ * X_Sᵀ`. -/
@[expose] def rfnnDualTikhonov {n M Q : ℕ} (Φ_S : Matrix (Fin n) (Fin Q) ℝ)
    (X_S : Matrix (Fin M) (Fin n) ℝ) (lam : ℝ) : Matrix (Fin Q) (Fin M) ℝ :=
  Φ_Sᵀ * (Φ_S * Φ_Sᵀ + lam • 1)⁻¹ * X_Sᵀ

/-- Definitional formula for `Papers.arxiv_2601_14794.rfnnDualTikhonov`. -/
theorem rfnnDualTikhonov_def {n M Q : ℕ} (Φ_S : Matrix (Fin n) (Fin Q) ℝ)
    (X_S : Matrix (Fin M) (Fin n) ℝ) (lam : ℝ) :
    rfnnDualTikhonov Φ_S X_S lam = Φ_Sᵀ * (Φ_S * Φ_Sᵀ + lam • 1)⁻¹ * X_Sᵀ := rfl

/-- **Primal-dual Tikhonov equivalence:** for `0 < lam`, `rfnnVanillaTikhonov = rfnnDualTikhonov`.
-/
theorem rfnnVanillaTikhonov_eq_dual {n M Q : ℕ} (Φ_S : Matrix (Fin n) (Fin Q) ℝ)
    (X_S : Matrix (Fin M) (Fin n) ℝ) {lam : ℝ} (hlam : 0 < lam) :
    rfnnVanillaTikhonov Φ_S X_S lam = rfnnDualTikhonov Φ_S X_S lam := by
  rw [rfnnVanillaTikhonov_eq_tikhonovMatrix_mul, tikhonovMatrix_eq_conjTranspose_mul_inv Φ_S hlam,
    conjTranspose_eq_transpose_of_trivial, rfnnDualTikhonov_def]
  simp only [RCLike.ofReal_real_eq_id, id_eq]

private lemma frobenius_norm_sq_eq_sum_col {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    (open scoped Matrix.Norms.Frobenius in ‖B‖ ^ 2) =
      ∑ j : Fin n, ‖WithLp.toLp 2 (fun i : Fin m ↦ B i j)‖ ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  rw [norm_sq_eq_re_inner (𝕜 := ℝ) B, frobenius_real_inner_eq_sum_mul, RCLike.re_to_real,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq]

private lemma rfnnObjective_eq_sum_tikhonovObjective {n M P : ℕ}
    (Φ_S : Matrix (Fin n) (Fin (P + 1)) ℝ) (X_S : Matrix (Fin M) (Fin n) ℝ)
    (lam : ℝ) (A_S : Matrix (Fin (P + 1)) (Fin M) ℝ) :
    rfnnObjective Φ_S X_S lam A_S =
      ∑ j : Fin M, Φ_S.tikhonovObjective (WithLp.toLp 2 (fun i : Fin n ↦ X_Sᵀ i j)) lam
        (WithLp.toLp 2 (fun k : Fin (P + 1) ↦ A_S k j)) := by
  rw [rfnnObjective_def, frobenius_norm_sq_eq_sum_col, frobenius_norm_sq_eq_sum_col,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [tikhonovObjective_def]
  have hcol : WithLp.toLp 2 (fun i : Fin n ↦ (X_Sᵀ - Φ_S * A_S) i j) =
      -(Φ_S.toEuclideanLin (WithLp.toLp 2 (fun k ↦ A_S k j)) -
        WithLp.toLp 2 (fun i ↦ X_Sᵀ i j)) := by
    ext i; simp [toLpLin_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hcol, norm_neg]

private lemma col_rfnnVanillaTikhonov {n M Q : ℕ} (Φ_S : Matrix (Fin n) (Fin Q) ℝ)
    (X_S : Matrix (Fin M) (Fin n) ℝ) (lam : ℝ) (j : Fin M) :
    WithLp.toLp 2 (fun k : Fin Q ↦ rfnnVanillaTikhonov Φ_S X_S lam k j) =
      (Φ_S.tikhonovMatrix lam).toEuclideanLin (WithLp.toLp 2 (fun i : Fin n ↦ X_Sᵀ i j)) := by
  ext k; simp [rfnnVanillaTikhonov_eq_tikhonovMatrix_mul, toLpLin_apply, Matrix.mul_apply,
    Matrix.mulVec, dotProduct]

/-- **Global variational attainment:** for `0 < lam`, `rfnnVanillaTikhonov Φ_S X_S lam` minimizes
`rfnnObjective Φ_S X_S lam` over all coefficient matrices `A_S`. -/
theorem isLeast_rfnnObjective {n M P : ℕ} (Φ_S : Matrix (Fin n) (Fin (P + 1)) ℝ)
    (X_S : Matrix (Fin M) (Fin n) ℝ) {lam : ℝ} (hlam : 0 < lam) :
    IsLeast (Set.range (rfnnObjective Φ_S X_S lam))
      (rfnnObjective Φ_S X_S lam (rfnnVanillaTikhonov Φ_S X_S lam)) := by
  refine ⟨⟨rfnnVanillaTikhonov Φ_S X_S lam, rfl⟩, ?_⟩
  rintro _ ⟨A_S, rfl⟩
  rw [rfnnObjective_eq_sum_tikhonovObjective, rfnnObjective_eq_sum_tikhonovObjective]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [col_rfnnVanillaTikhonov]
  exact (isLeast_tikhonovObjective Φ_S (WithLp.toLp 2 (fun i ↦ X_Sᵀ i j)) hlam).2 ⟨_, rfl⟩

/-- **Unique global minimization:** for `0 < lam`, `A_S` attains the minimum Tikhonov objective if
and only if `A_S = rfnnVanillaTikhonov Φ_S X_S lam`. -/
theorem rfnnObjective_eq_iff {n M P : ℕ} (Φ_S : Matrix (Fin n) (Fin (P + 1)) ℝ)
    (X_S : Matrix (Fin M) (Fin n) ℝ) {lam : ℝ} (hlam : 0 < lam)
    (A_S : Matrix (Fin (P + 1)) (Fin M) ℝ) :
    rfnnObjective Φ_S X_S lam A_S =
      rfnnObjective Φ_S X_S lam (rfnnVanillaTikhonov Φ_S X_S lam) ↔
      A_S = rfnnVanillaTikhonov Φ_S X_S lam := by
  refine ⟨fun heq ↦ ?_, fun h ↦ congrArg (rfnnObjective Φ_S X_S lam) h⟩
  rw [rfnnObjective_eq_sum_tikhonovObjective, rfnnObjective_eq_sum_tikhonovObjective] at heq
  have hle : ∀ j ∈ (Finset.univ : Finset (Fin M)),
      Φ_S.tikhonovObjective (WithLp.toLp 2 (fun i : Fin n ↦ X_Sᵀ i j)) lam
          (WithLp.toLp 2 (fun k : Fin (P + 1) ↦ rfnnVanillaTikhonov Φ_S X_S lam k j)) ≤
        Φ_S.tikhonovObjective (WithLp.toLp 2 (fun i : Fin n ↦ X_Sᵀ i j)) lam
          (WithLp.toLp 2 (fun k : Fin (P + 1) ↦ A_S k j)) := fun j _ ↦ by
    rw [col_rfnnVanillaTikhonov]
    exact (isLeast_tikhonovObjective Φ_S (WithLp.toLp 2 (fun i ↦ X_Sᵀ i j)) hlam).2 ⟨_, rfl⟩
  have hcol := (Finset.sum_eq_sum_iff_of_le hle).mp heq.symm
  ext k j
  have hj := hcol j (Finset.mem_univ j)
  rw [col_rfnnVanillaTikhonov] at hj
  have hveq := (tikhonovObjective_eq_iff Φ_S (WithLp.toLp 2 (fun i ↦ X_Sᵀ i j)) hlam
    (WithLp.toLp 2 (fun k ↦ A_S k j))).mp hj.symm
  exact (congrArg (fun v : EuclideanSpace ℝ (Fin (P + 1)) ↦ v k) hveq).trans
    (congrArg (fun v : EuclideanSpace ℝ (Fin (P + 1)) ↦ v k)
      (col_rfnnVanillaTikhonov Φ_S X_S lam j)).symm

/-- **Compact-SVD spectral filter form:** for `IsCompactSVD Φ_S U σ V` and `0 < lam`,
`V * (diagonal σ ^ 2 + lam • 1)⁻¹ * diagonal σ * Uᵀ * X_Sᵀ = rfnnVanillaTikhonov Φ_S X_S lam`. -/
theorem rfnnSVDTikhonov_eq_vanillaTikhonov {n M Q r : ℕ}
    {Φ_S : Matrix (Fin n) (Fin Q) ℝ} {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ}
    {V : Matrix (Fin Q) (Fin r) ℝ} (hsvd : IsCompactSVD Φ_S U σ V)
    (X_S : Matrix (Fin M) (Fin n) ℝ) {lam : ℝ} (hlam : 0 < lam) :
    V * (diagonal σ ^ 2 + lam • 1)⁻¹ * diagonal σ * Uᵀ * X_Sᵀ =
      rfnnVanillaTikhonov Φ_S X_S lam := by
  have hdiag_eq : diagonal σ ^ 2 + lam • (1 : Matrix (Fin r) (Fin r) ℝ) =
      diagonal fun i ↦ σ i ^ 2 + lam := by
    ext i j; by_cases hij : i = j <;> simp [sq, diagonal_mul_diagonal, hij]
  have hinv_diag : (diagonal fun i ↦ σ i ^ 2 + lam)⁻¹ =
      diagonal fun i ↦ (σ i ^ 2 + lam)⁻¹ := by
    refine inv_eq_right_inv ?_; rw [diagonal_mul_diagonal]; ext i j
    by_cases hij : i = j
    · subst hij; simp [(add_pos (sq_pos_of_pos (hsvd.pos_sv i)) hlam).ne']
    · simp [hij]
  have hfilt : (diagonal σ ^ 2 + lam • (1 : Matrix (Fin r) (Fin r) ℝ))⁻¹ * diagonal σ =
      diagonal fun i ↦ σ i / (σ i ^ 2 + lam) := by
    rw [hdiag_eq, hinv_diag, diagonal_mul_diagonal]; congr 1; funext i; ring
  calc V * (diagonal σ ^ 2 + lam • 1)⁻¹ * diagonal σ * Uᵀ * X_Sᵀ
      = (V * ((diagonal σ ^ 2 + lam • 1)⁻¹ * diagonal σ) * Uᵀ) * X_Sᵀ := by
          simp only [Matrix.mul_assoc]
    _ = Φ_S.tikhonovMatrix lam * X_Sᵀ := by rw [hfilt, hsvd.tikhonovMatrix_eq hlam]
    _ = rfnnVanillaTikhonov Φ_S X_S lam := (rfnnVanillaTikhonov_eq_tikhonovMatrix_mul _ _ _).symm

/-- **Compact-SVD rank-1 spectral sum (`template.tex`, lines 400–402):** for
`IsCompactSVD Φ_S U σ V` and `0 < lam`, `rfnnVanillaTikhonov Φ_S X_S lam` decomposes as a sum of
rank-1 outer-product terms `∑ i : Fin r, (σ i / (σ i ^ 2 + lam)) • (vecMulVec v_i u_i * X_Sᵀ)`.
-/
theorem rfnnSVDTikhonov_eq_sum_vecMulVec {n M Q r : ℕ}
    {Φ_S : Matrix (Fin n) (Fin Q) ℝ} {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ}
    {V : Matrix (Fin Q) (Fin r) ℝ} (hsvd : IsCompactSVD Φ_S U σ V)
    (X_S : Matrix (Fin M) (Fin n) ℝ) {lam : ℝ} (hlam : 0 < lam) :
    rfnnVanillaTikhonov Φ_S X_S lam =
      ∑ i : Fin r, (σ i / (σ i ^ 2 + lam)) •
        (vecMulVec (fun k ↦ V k i) (fun j ↦ U j i) * X_Sᵀ) := by
  rw [rfnnVanillaTikhonov_eq_tikhonovMatrix_mul, ← hsvd.tikhonovMatrix_eq hlam]
  have hL (k : Fin Q) (j : Fin n) :
      (V * diagonal (fun i ↦ σ i / (σ i ^ 2 + lam)) * Uᵀ) k j =
        ∑ i : Fin r, (σ i / (σ i ^ 2 + lam)) * (V k i * U j i) := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]; ring
  ext k m
  rw [Matrix.mul_apply]
  simp only [hL, Finset.sum_mul, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Zero-damping Moore–Penrose limit:** `rfnnVanillaTikhonov Φ_S X_S lam → Φ_S.pinv * X_Sᵀ`. -/
theorem tendsto_rfnnVanillaTikhonov_zero {n M Q : ℕ} (Φ_S : Matrix (Fin n) (Fin Q) ℝ)
    (X_S : Matrix (Fin M) (Fin n) ℝ) :
    Tendsto (fun lam : ℝ ↦ rfnnVanillaTikhonov Φ_S X_S lam) (𝓝[>] 0)
      (𝓝 (Φ_S.pinv * X_Sᵀ)) := by
  simp_rw [rfnnVanillaTikhonov_eq_tikhonovMatrix_mul]
  exact (continuous_id.matrix_mul continuous_const).continuousAt.tendsto.comp
    (tendsto_tikhonovMatrix_nhdsWithin_zero Φ_S)

/-- Compact-SVD Moore–Penrose identity:
`V * diagonal (fun i ↦ (σ i)⁻¹) * Uᵀ * X_Sᵀ = Φ_S.pinv * X_Sᵀ`. -/
theorem rfnnSVDPinv_eq_pinv_mul {n M Q r : ℕ} {Φ_S : Matrix (Fin n) (Fin Q) ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ} {V : Matrix (Fin Q) (Fin r) ℝ}
    (hsvd : IsCompactSVD Φ_S U σ V) (X_S : Matrix (Fin M) (Fin n) ℝ) :
    V * diagonal (fun i ↦ (σ i)⁻¹) * Uᵀ * X_Sᵀ = Φ_S.pinv * X_Sᵀ := by rw [hsvd.pinv_eq]

end UnconstrainedRFNN

/-! ## Section 2: Kernel Ridge Equivalence and Convergence to DDM -/

section KernelRidgeAndDdmLimit

/-- RKHS kernel ridge regression reconstruction `X_S * (K_S + lam • 1)⁻¹ * KStarᵀ`. -/
@[expose] def rfnnKernelRegRecon {M n L : ℕ} (X_S : Matrix (Fin M) (Fin n) ℝ)
    (K_S : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (KStar : Matrix (Fin L) (Fin n) ℝ) :
    Matrix (Fin M) (Fin L) ℝ := X_S * (K_S + lam • 1)⁻¹ * KStarᵀ

/-- Definitional formula for `Papers.arxiv_2601_14794.rfnnKernelRegRecon`. -/
theorem rfnnKernelRegRecon_def {M n L : ℕ} (X_S : Matrix (Fin M) (Fin n) ℝ)
    (K_S : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (KStar : Matrix (Fin L) (Fin n) ℝ) :
    rfnnKernelRegRecon X_S K_S lam KStar = X_S * (K_S + lam • 1)⁻¹ * KStarᵀ := rfl

/-- Explicit RKHS kernel-ridge representer coefficients
`A_S^{\mathcal{H}_k} = (K_S + lam • 1)⁻¹ * X_Sᵀ` (`\eqref{eq:ridge3}`, `template.tex`,
lines 467–468). -/
@[expose] def rfnnRkhsCoeffs {n M : ℕ} (K_S : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (X_S : Matrix (Fin M) (Fin n) ℝ) : Matrix (Fin n) (Fin M) ℝ :=
  (K_S + lam • 1)⁻¹ * X_Sᵀ

/-- Definitional formula for `Papers.arxiv_2601_14794.rfnnRkhsCoeffs`. -/
theorem rfnnRkhsCoeffs_def {n M : ℕ} (K_S : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (X_S : Matrix (Fin M) (Fin n) ℝ) :
    rfnnRkhsCoeffs K_S lam X_S = (K_S + lam • 1)⁻¹ * X_Sᵀ := rfl

/-- **RKHS-to-feature lifting (`\eqref{eq:RFNNcoefs}`, `template.tex`, lines 472–473):**
`Φ_Sᵀ * rfnnRkhsCoeffs (Φ_S * Φ_Sᵀ) lam X_S = rfnnDualTikhonov Φ_S X_S lam`. -/
theorem transpose_mul_rfnnRkhsCoeffs_eq_dual {n M Q : ℕ} (Φ_S : Matrix (Fin n) (Fin Q) ℝ)
    (X_S : Matrix (Fin M) (Fin n) ℝ) (lam : ℝ) :
    Φ_Sᵀ * rfnnRkhsCoeffs (Φ_S * Φ_Sᵀ) lam X_S = rfnnDualTikhonov Φ_S X_S lam := by
  rw [rfnnRkhsCoeffs_def, rfnnDualTikhonov_def, Matrix.mul_assoc]

/-- **Kernel-ridge reconstruction via RKHS coefficients (`\eqref{eq:RFNN_kernel_reg_sol}`):**
whenever `K_S.IsSymm`,
`rfnnKernelRegRecon X_S K_S lam KStar = (rfnnRkhsCoeffs K_S lam X_S)ᵀ * KStarᵀ`. -/
theorem rfnnKernelRegRecon_eq_transpose_rkhsCoeffs_mul {M n L : ℕ}
    (X_S : Matrix (Fin M) (Fin n) ℝ) {K_S : Matrix (Fin n) (Fin n) ℝ} (hK : K_S.IsSymm)
    (lam : ℝ) (KStar : Matrix (Fin L) (Fin n) ℝ) :
    rfnnKernelRegRecon X_S K_S lam KStar = (rfnnRkhsCoeffs K_S lam X_S)ᵀ * KStarᵀ := by
  have hsymm : (K_S + lam • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ = K_S + lam • 1 := by
    rw [transpose_add, hK.eq, transpose_smul, transpose_one]
  rw [rfnnKernelRegRecon_def, rfnnRkhsCoeffs_def, transpose_mul, transpose_transpose,
    transpose_nonsing_inv, hsymm]

/-- **Dual RFNN to kernel ridge equivalence (`\eqref{eq:RFNN_kernel_reg_sol}`):**
`(rfnnDualTikhonov Φ_S X_S lam)ᵀ * ΦStarᵀ = rfnnKernelRegRecon X_S (Φ_S * Φ_Sᵀ) lam (ΦStar * Φ_Sᵀ)`.
-/
theorem rfnnDualTikhonov_recon_eq_kernelReg {n M L Q : ℕ} (Φ_S : Matrix (Fin n) (Fin Q) ℝ)
    (ΦStar : Matrix (Fin L) (Fin Q) ℝ) (X_S : Matrix (Fin M) (Fin n) ℝ) (lam : ℝ) :
    (rfnnDualTikhonov Φ_S X_S lam)ᵀ * ΦStarᵀ =
      rfnnKernelRegRecon X_S (Φ_S * Φ_Sᵀ) lam (ΦStar * Φ_Sᵀ) := by
  have hsymm : (Φ_S * Φ_Sᵀ + lam • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ =
      Φ_S * Φ_Sᵀ + lam • 1 := by
    rw [transpose_add, transpose_mul, transpose_transpose, transpose_smul, transpose_one]
  rw [rfnnDualTikhonov_def, rfnnKernelRegRecon_def, transpose_mul, transpose_mul,
    transpose_transpose, transpose_transpose, transpose_nonsing_inv, hsymm, transpose_mul,
    transpose_transpose]
  simp only [Matrix.mul_assoc]

/-- Biased `rfnnRecon` version of `Papers.arxiv_2601_14794.rfnnDualTikhonov_recon_eq_kernelReg`.
-/
theorem rfnnRecon_rfnnDualTikhonov_eq_kernelReg {n M L P : ℕ}
    (Φ_S : Matrix (Fin n) (Fin (P + 1)) ℝ) (ΦStar : Matrix (Fin L) (Fin (P + 1)) ℝ)
    (X_S : Matrix (Fin M) (Fin n) ℝ) (lam : ℝ) :
    rfnnRecon (rfnnDualTikhonov Φ_S X_S lam) ΦStar =
      rfnnKernelRegRecon X_S (Φ_S * Φ_Sᵀ) lam (ΦStar * Φ_Sᵀ) := by
  rw [rfnnRecon_def, rfnnDualTikhonov_recon_eq_kernelReg]

/-- **Zero-damping (`λ = 0`) feature-space to kernel pseudoinverse equivalence
(`\eqref{eq:MoorePenrose}`):**
`(Φ_S.pinv * X_Sᵀ)ᵀ * ΦStarᵀ = X_S * (Φ_S * Φ_Sᵀ).pinv * (ΦStar * Φ_Sᵀ)ᵀ`. -/
theorem rffPinv_recon_eq_kernelPinv {n M L Q : ℕ} (Φ_S : Matrix (Fin n) (Fin Q) ℝ)
    (ΦStar : Matrix (Fin L) (Fin Q) ℝ) (X_S : Matrix (Fin M) (Fin n) ℝ) :
    (Φ_S.pinv * X_Sᵀ)ᵀ * ΦStarᵀ = X_S * (Φ_S * Φ_Sᵀ).pinv * (ΦStar * Φ_Sᵀ)ᵀ := by
  obtain ⟨U, σ, V, hsvd⟩ := exists_isCompactSVD Φ_S
  have hgram_eq : Φ_S * Φ_Sᵀ = U * diagonal (fun i ↦ σ i ^ 2) * Uᵀ := by
    calc Φ_S * Φ_Sᵀ
        = (U * diagonal σ * Vᵀ) * (U * diagonal σ * Vᵀ)ᵀ :=
            congrArg₂ (fun A B ↦ A * Bᵀ) hsvd.eq_mul hsvd.eq_mul
      _ = U * diagonal σ * (Vᵀ * V) * (diagonal σ * Uᵀ) := by
            rw [transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose]
            simp only [Matrix.mul_assoc]
      _ = U * (diagonal σ * diagonal σ) * Uᵀ := by
            rw [hsvd.right_orth, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * diagonal (fun i ↦ σ i ^ 2) * Uᵀ := by
            rw [diagonal_mul_diagonal, show (fun i ↦ σ i * σ i) = fun i ↦ σ i ^ 2 from
              funext fun i ↦ (sq (σ i)).symm]
  have hgram_svd : IsCompactSVD (Φ_S * Φ_Sᵀ) U (fun i ↦ σ i ^ 2) U :=
    ⟨hgram_eq, hsvd.left_orth, hsvd.left_orth, fun i ↦ sq_pos_of_pos (hsvd.pos_sv i),
      fun _ _ hab ↦ pow_le_pow_left₀ (hsvd.pos_sv _).le (hsvd.antitone_sv hab) 2⟩
  have hpinvT : Φ_S.pinvᵀ = U * diagonal (fun i ↦ (σ i)⁻¹) * Vᵀ := by
    rw [← hsvd.pinv_eq, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose,
      Matrix.mul_assoc]
  have hdiag_mul : diagonal (fun i ↦ (σ i ^ 2)⁻¹) * diagonal σ =
      diagonal (fun i ↦ (σ i)⁻¹) := by
    rw [diagonal_mul_diagonal]
    congr 1; funext i
    have hne : σ i ≠ 0 := (hsvd.pos_sv i).ne'
    field_simp [hne]
  have hright : U * diagonal σ * Vᵀ * ΦStarᵀ = (ΦStar * Φ_Sᵀ)ᵀ := by
    rw [transpose_mul, transpose_transpose]; exact congrArg (· * ΦStarᵀ) hsvd.eq_mul.symm
  calc (Φ_S.pinv * X_Sᵀ)ᵀ * ΦStarᵀ
      = X_S * (U * diagonal (fun i ↦ (σ i)⁻¹) * Vᵀ) * ΦStarᵀ := by
          rw [transpose_mul, transpose_transpose, hpinvT]
    _ = X_S * (U * (diagonal (fun i ↦ (σ i ^ 2)⁻¹) * (Uᵀ * U) * diagonal σ) * Vᵀ) * ΦStarᵀ := by
          rw [hsvd.left_orth, Matrix.mul_one, hdiag_mul]
    _ = X_S * (U * diagonal (fun i ↦ (σ i ^ 2)⁻¹) * Uᵀ) *
          (U * diagonal σ * Vᵀ * ΦStarᵀ) := by simp only [Matrix.mul_assoc]
    _ = X_S * (Φ_S * Φ_Sᵀ).pinv * (ΦStar * Φ_Sᵀ)ᵀ := by
          rw [hgram_svd.pinv_eq, hright]

private lemma tendsto_matrix_mul {ι : Type*} {F : Filter ι} {m n l : ℕ}
    {A : ι → Matrix (Fin m) (Fin n) ℝ} {B : ι → Matrix (Fin n) (Fin l) ℝ}
    {A0 : Matrix (Fin m) (Fin n) ℝ} {B0 : Matrix (Fin n) (Fin l) ℝ}
    (hA : Tendsto A F (𝓝 A0)) (hB : Tendsto B F (𝓝 B0)) :
    Tendsto (fun p ↦ A p * B p) F (𝓝 (A0 * B0)) :=
  (continuous_fst.matrix_mul continuous_snd).continuousAt.tendsto.comp (hA.prodMk_nhds hB)

/-- **Deterministic kernel-ridge continuity limit:** if `K → K_bar` and `KStar → KStar_bar` along
`F`, with `K_bar.PosSemidef` and `0 < lam`, then
`rfnnKernelRegRecon X (K p) lam (KStar p) → rfnnKernelRegRecon X K_bar lam KStar_bar`. -/
theorem tendsto_rfnnKernelRegRecon_of_tendsto {ι : Type*} {F : Filter ι} {M n L : ℕ}
    (X : Matrix (Fin M) (Fin n) ℝ) {K : ι → Matrix (Fin n) (Fin n) ℝ}
    {KStar : ι → Matrix (Fin L) (Fin n) ℝ} {K_bar : Matrix (Fin n) (Fin n) ℝ}
    {KStar_bar : Matrix (Fin L) (Fin n) ℝ} (hK : K_bar.PosSemidef) {lam : ℝ} (hlam : 0 < lam)
    (hlimK : Tendsto K F (𝓝 K_bar)) (hlimKStar : Tendsto KStar F (𝓝 KStar_bar)) :
    Tendsto (fun p ↦ rfnnKernelRegRecon X (K p) lam (KStar p)) F
      (𝓝 (rfnnKernelRegRecon X K_bar lam KStar_bar)) := by
  have hpos : (K_bar + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
    PosDef.posSemidef_add hK (PosDef.one.smul hlam)
  have hInv : Tendsto (fun p ↦ (K p + lam • 1)⁻¹) F (𝓝 (K_bar + lam • 1)⁻¹) :=
    ((continuousAt_id.add continuousAt_const).matrix_inv hpos.det_pos.ne').tendsto.comp hlimK
  have hT : Tendsto (fun p ↦ (KStar p)ᵀ) F (𝓝 KStar_barᵀ) :=
    continuous_id.matrix_transpose.continuousAt.tendsto.comp hlimKStar
  simpa only [rfnnKernelRegRecon_def] using
    tendsto_matrix_mul (tendsto_matrix_mul tendsto_const_nhds hInv) hT

/-- **Full-eigendecomposition DDM inverse identity:** for `IsPosEigendecomp K_bar V eig`,
`ddmReconstruct X V eig KStar = X * K_bar⁻¹ * KStarᵀ`. -/
theorem ddmReconstruct_eq_mul_inv_mul {M n L : ℕ} (X : Matrix (Fin M) (Fin n) ℝ)
    {K_bar V : Matrix (Fin n) (Fin n) ℝ} {eig : Fin n → ℝ}
    (hEig : IsPosEigendecomp K_bar V eig) (KStar : Matrix (Fin L) (Fin n) ℝ) :
    ddmReconstruct X V eig KStar = X * K_bar⁻¹ * KStarᵀ := by
  have hVV : Vᵀ * V = 1 := hEig.left_orth
  have hVV' : V * Vᵀ = 1 := mul_eq_one_comm.mp hVV
  have hK : K_bar = V * diagonal eig * Vᵀ := by
    calc K_bar = K_bar * (V * Vᵀ) := by rw [hVV', Matrix.mul_one]
      _ = (K_bar * V) * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = V * diagonal eig * Vᵀ := by rw [hEig.mul_eq]
  have hKinv : K_bar⁻¹ = V * diagonal (fun i ↦ (eig i)⁻¹) * Vᵀ := by
    refine inv_eq_right_inv ?_; rw [hK]
    have hdiag : diagonal eig * diagonal (fun i ↦ (eig i)⁻¹) = 1 := by
      rw [diagonal_mul_diagonal]; ext i j
      by_cases hij : i = j
      · subst hij; simp [(hEig.pos_eigvals i).ne']
      · simp [hij]
    calc (V * diagonal eig * Vᵀ) * (V * diagonal (fun i ↦ (eig i)⁻¹) * Vᵀ)
        = V * (diagonal eig * ((Vᵀ * V) * diagonal (fun i ↦ (eig i)⁻¹))) * Vᵀ := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hVV, Matrix.one_mul, hdiag, Matrix.mul_one, hVV']
  rw [ddmReconstruct_def, hKinv]; simp only [Matrix.mul_assoc]

/-- **Deterministic RFNN → DDM limit (`\eqref{eq:DoubleDMs_mat_main}`):** if `K_bar.PosDef` and
`IsPosEigendecomp K_bar V eig`, and `K → K_bar`, `KStar → KStar_bar`, then
`X * (K p).pinv * (KStar p)ᵀ → ddmReconstruct X V eig KStar_bar`. -/
theorem tendsto_pinv_recon_ddmReconstruct {ι : Type*} {F : Filter ι} {M n L : ℕ}
    (X : Matrix (Fin M) (Fin n) ℝ) {K : ι → Matrix (Fin n) (Fin n) ℝ}
    {KStar : ι → Matrix (Fin L) (Fin n) ℝ} {K_bar V : Matrix (Fin n) (Fin n) ℝ}
    {eig : Fin n → ℝ} {KStar_bar : Matrix (Fin L) (Fin n) ℝ}
    (hK : K_bar.PosDef) (hEig : IsPosEigendecomp K_bar V eig)
    (hlimK : Tendsto K F (𝓝 K_bar)) (hlimKStar : Tendsto KStar F (𝓝 KStar_bar)) :
    Tendsto (fun p ↦ X * (K p).pinv * (KStar p)ᵀ) F
      (𝓝 (ddmReconstruct X V eig KStar_bar)) := by
  have hopen : IsOpen {A : Matrix (Fin n) (Fin n) ℝ | A.det ≠ 0} :=
    isOpen_compl_singleton.preimage continuous_id.matrix_det
  have hev_eq : ∀ᶠ p in F, X * (K p)⁻¹ * (KStar p)ᵀ = X * (K p).pinv * (KStar p)ᵀ := by
    filter_upwards [hlimK (hopen.mem_nhds hK.det_pos.ne')] with p hp
    rw [IsUnit.pinv_eq_inv ((isUnit_iff_isUnit_det _).mpr (Ne.isUnit hp))]
  have hInv : Tendsto (fun p ↦ (K p)⁻¹) F (𝓝 K_bar⁻¹) :=
    (continuousAt_id.matrix_inv hK.det_pos.ne').tendsto.comp hlimK
  have hT : Tendsto (fun p ↦ (KStar p)ᵀ) F (𝓝 KStar_barᵀ) :=
    continuous_id.matrix_transpose.continuousAt.tendsto.comp hlimKStar
  rw [ddmReconstruct_eq_mul_inv_mul X hEig KStar_bar]
  exact (tendsto_matrix_mul (tendsto_matrix_mul tendsto_const_nhds hInv) hT).congr' hev_eq

/-- Deterministic zero-damping limit of kernel ridge regression to DDM when `K_bar.PosDef`. -/
theorem tendsto_rfnnKernelRegRecon_nhdsWithin_zero_ddmReconstruct {M n L : ℕ}
    (X : Matrix (Fin M) (Fin n) ℝ) {K_bar V : Matrix (Fin n) (Fin n) ℝ} {eig : Fin n → ℝ}
    (KStar : Matrix (Fin L) (Fin n) ℝ) (hK : K_bar.PosDef)
    (hEig : IsPosEigendecomp K_bar V eig) :
    Tendsto (fun lam : ℝ ↦ rfnnKernelRegRecon X K_bar lam KStar) (𝓝[>] 0)
      (𝓝 (ddmReconstruct X V eig KStar)) := by
  have hcont : ContinuousAt (fun lam : ℝ ↦ (K_bar + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹) 0 :=
    ContinuousAt.matrix_inv (continuousAt_const.add (continuousAt_id.smul continuousAt_const))
      (by simpa using hK.det_pos.ne')
  have hInv : Tendsto (fun lam : ℝ ↦ (K_bar + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹)
      (𝓝[>] 0) (𝓝 K_bar⁻¹) := by
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  rw [ddmReconstruct_eq_mul_inv_mul X hEig KStar]
  simpa only [rfnnKernelRegRecon_def] using
    tendsto_matrix_mul (tendsto_matrix_mul tendsto_const_nhds hInv) tendsto_const_nhds

/-- Anisotropic Gaussian RBF cross-kernel matrix
`K^*_{ij} = exp (-(1/2) * (yStar_i - y_j) ⬝ᵥ Sw *ᵥ (yStar_i - y_j))`. -/
@[expose] def gaussianRbfCrossKernelMatrix {d L n : ℕ} (Sw : Matrix (Fin d) (Fin d) ℝ)
    (yStar : Fin L → EuclideanSpace ℝ (Fin d))
    (y : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin L) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    Real.exp (-(1 / 2 : ℝ) * ((yStar i - y j).ofLp ⬝ᵥ Sw *ᵥ (yStar i - y j).ofLp))

/-- Definitional formula for `Papers.arxiv_2601_14794.gaussianRbfCrossKernelMatrix`. -/
theorem gaussianRbfCrossKernelMatrix_def {d L n : ℕ} (Sw : Matrix (Fin d) (Fin d) ℝ)
    (yStar : Fin L → EuclideanSpace ℝ (Fin d))
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    gaussianRbfCrossKernelMatrix Sw yStar y =
      Matrix.of fun i j ↦
        Real.exp (-(1 / 2 : ℝ) * ((yStar i - y j).ofLp ⬝ᵥ Sw *ᵥ (yStar i - y j).ofLp)) :=
  rfl

/-- Entrywise formula for `Papers.arxiv_2601_14794.gaussianRbfCrossKernelMatrix`. -/
@[simp, grind =] theorem gaussianRbfCrossKernelMatrix_apply {d L n : ℕ}
    (Sw : Matrix (Fin d) (Fin d) ℝ) (yStar : Fin L → EuclideanSpace ℝ (Fin d))
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin L) (j : Fin n) :
    gaussianRbfCrossKernelMatrix Sw yStar y i j =
      Real.exp (-(1 / 2 : ℝ) * ((yStar i - y j).ofLp ⬝ᵥ Sw *ᵥ (yStar i - y j).ofLp)) :=
  rfl

/-- Self cross-kernel specialization `gaussianRbfCrossKernelMatrix Sw y y` equals
`gaussianRbfKernelMatrix Sw y`. -/
theorem gaussianRbfCrossKernelMatrix_eq_self {d n : ℕ} (Sw : Matrix (Fin d) (Fin d) ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    gaussianRbfCrossKernelMatrix Sw y y = gaussianRbfKernelMatrix Sw y := rfl

private lemma gaussianRbfCrossKernelMatrix_smul_one {d L n : ℕ} (σ_w : ℝ)
    (yStar : Fin L → EuclideanSpace ℝ (Fin d))
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    gaussianRbfCrossKernelMatrix (σ_w ^ 2 • 1) yStar y =
      isotropicGaussianCrossKernelMatrix σ_w yStar y := by
  ext i j
  simp only [gaussianRbfCrossKernelMatrix_apply, isotropicGaussianCrossKernelMatrix_apply,
    smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  have hdot (v : EuclideanSpace ℝ (Fin d)) : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [hdot (yStar i - y j)]
  ring_nf

/-- **Anisotropic Gaussian RBF specialization of deterministic RFNN → DDM limit
(Proposition 4.1, `template.tex`, lines 428–435, `\eqref{eq:DoubleDMs_mat_main}`):** whenever
`Sw.PosDef`, `Function.Injective y`, `IsPosEigendecomp (gaussianRbfKernelMatrix Sw y) V eig`,
`K → gaussianRbfKernelMatrix Sw y`, and `KStar → gaussianRbfCrossKernelMatrix Sw yStar y`,
the kernel pseudoinverse reconstruction converges to
`ddmReconstruct X V eig (gaussianRbfCrossKernelMatrix Sw yStar y)`. -/
theorem tendsto_pinv_recon_ddmReconstruct_gaussianRbf {ι : Type*} {F : Filter ι}
    {d M n L : ℕ} (X : Matrix (Fin M) (Fin n) ℝ) {Sw : Matrix (Fin d) (Fin d) ℝ}
    (hSw : Sw.PosDef) {y : Fin n → EuclideanSpace ℝ (Fin d)} (hy : Function.Injective y)
    (yStar : Fin L → EuclideanSpace ℝ (Fin d))
    {K : ι → Matrix (Fin n) (Fin n) ℝ} {KStar : ι → Matrix (Fin L) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin n) ℝ} {eig : Fin n → ℝ}
    (hEig : IsPosEigendecomp (gaussianRbfKernelMatrix Sw y) V eig)
    (hlimK : Tendsto K F (𝓝 (gaussianRbfKernelMatrix Sw y)))
    (hlimKStar : Tendsto KStar F (𝓝 (gaussianRbfCrossKernelMatrix Sw yStar y))) :
    Tendsto (fun p ↦ X * (K p).pinv * (KStar p)ᵀ) F
      (𝓝 (ddmReconstruct X V eig (gaussianRbfCrossKernelMatrix Sw yStar y))) :=
  tendsto_pinv_recon_ddmReconstruct X (posDef_gaussianRbfKernelMatrix hSw hy) hEig hlimK hlimKStar

/-- **Isotropic Gaussian specialization of deterministic RFNN → DDM limit.** -/
theorem tendsto_pinv_recon_ddmReconstruct_isotropic {ι : Type*} {F : Filter ι} {d M n L : ℕ}
    (X : Matrix (Fin M) (Fin n) ℝ) {σ_w : ℝ} (hσ : 0 < σ_w)
    {y : Fin n → EuclideanSpace ℝ (Fin d)} (hy : Function.Injective y)
    (yStar : Fin L → EuclideanSpace ℝ (Fin d))
    {K : ι → Matrix (Fin n) (Fin n) ℝ} {KStar : ι → Matrix (Fin L) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin n) ℝ} {eig : Fin n → ℝ}
    (hEig : IsPosEigendecomp (gaussianKernelMatrix y (Real.sqrt 2 / σ_w)) V eig)
    (hlimK : Tendsto K F (𝓝 (isotropicGaussianKernelMatrix σ_w y)))
    (hlimKStar : Tendsto KStar F (𝓝 (isotropicGaussianCrossKernelMatrix σ_w yStar y))) :
    Tendsto (fun p ↦ X * (K p).pinv * (KStar p)ᵀ) F
      (𝓝 (ddmReconstruct X V eig (gaussianCrossKernelMatrix yStar y (Real.sqrt 2 / σ_w)))) := by
  have hK : (isotropicGaussianKernelMatrix σ_w y).PosDef :=
    posDef_isotropicGaussianKernelMatrix hσ.ne' hy
  rw [← isotropicGaussianKernelMatrix_eq_gaussianKernelMatrix hσ y] at hEig
  rw [← isotropicGaussianCrossKernelMatrix_eq_gaussianCrossKernelMatrix hσ yStar y]
  exact tendsto_pinv_recon_ddmReconstruct X hK hEig hlimK hlimKStar

section ProbabilisticConvergence
open scoped Matrix.Norms.L2Operator

private def concatLatent {d n L : ℕ} (y : Fin n → EuclideanSpace ℝ (Fin d))
    (yStar : Fin L → EuclideanSpace ℝ (Fin d)) : Fin (n + L) → EuclideanSpace ℝ (Fin d) :=
  Fin.addCases y yStar

private lemma rff_concat_blocks {d n L P : ℕ} (w : Fin P → EuclideanSpace ℝ (Fin d))
    (b : Fin P → ℝ) (y : Fin n → EuclideanSpace ℝ (Fin d))
    (yStar : Fin L → EuclideanSpace ℝ (Fin d)) :
    let K_comb := rffKernelMatrix P w b (concatLatent y yStar)
    K_comb.submatrix (Fin.castAdd L) (Fin.castAdd L) = rffKernelMatrix P w b y ∧
      K_comb.submatrix (Fin.natAdd n) (Fin.castAdd L) = rffCrossKernelMatrix P w b yStar y :=
  ⟨by ext i j; simp [rffKernelMatrix_apply, concatLatent, Fin.addCases_left],
   by ext i j; simp [rffKernelMatrix_apply, rffCrossKernelMatrix_apply, concatLatent,
     Fin.addCases_left, Fin.addCases_right]⟩

private lemma gaussianRbf_concat_blocks {d n L : ℕ} (Sw : Matrix (Fin d) (Fin d) ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (yStar : Fin L → EuclideanSpace ℝ (Fin d)) :
    let K_comb := gaussianRbfKernelMatrix Sw (concatLatent y yStar)
    K_comb.submatrix (Fin.castAdd L) (Fin.castAdd L) = gaussianRbfKernelMatrix Sw y ∧
      K_comb.submatrix (Fin.natAdd n) (Fin.castAdd L) =
        gaussianRbfCrossKernelMatrix Sw yStar y :=
  ⟨by ext i j; simp [concatLatent, Fin.addCases_left],
   by ext i j; simp [concatLatent, Fin.addCases_left, Fin.addCases_right]⟩

private lemma prob_norm_sub_tendsto_zero_of_continuousAt_gaussianRbf {d M n L : ℕ}
    {Sw : Matrix (Fin d) (Fin d) ℝ} (hSw : Sw.PosSemidef)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (yStar : Fin L → EuclideanSpace ℝ (Fin d))
    {Ω : ℕ → Type*} [∀ P, MeasurableSpace (Ω P)] {μ : ∀ P, Measure (Ω P)}
    [∀ P, IsProbabilityMeasure (μ P)]
    {w : ∀ P, Ω P → Fin P → EuclideanSpace ℝ (Fin d)} {b : ∀ P, Ω P → Fin P → ℝ}
    (h_ind : ∀ P, iIndepFun (fun k ω ↦ (w P ω k, b P ω k)) (μ P))
    (h_law : ∀ P (k : Fin P), HasLaw (fun ω ↦ (w P ω k, b P ω k))
      ((multivariateGaussian 0 Sw).prod
        (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))) (μ P))
    {Φ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin L) (Fin n) ℝ → Matrix (Fin M) (Fin L) ℝ}
    (hΦ : ContinuousAt (Function.uncurry Φ)
      (gaussianRbfKernelMatrix Sw y, gaussianRbfCrossKernelMatrix Sw yStar y))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun P ↦ (μ P).real {ω | ε ≤ ‖Φ (rffKernelMatrix P (w P ω) (b P ω) y)
      (rffCrossKernelMatrix P (w P ω) (b P ω) yStar y) -
      Φ (gaussianRbfKernelMatrix Sw y) (gaussianRbfCrossKernelMatrix Sw yStar y)‖})
      atTop (𝓝 0) := by
  let z := concatLatent y yStar
  let K_bar_comb := gaussianRbfKernelMatrix Sw z
  let proj : Matrix (Fin (n + L)) (Fin (n + L)) ℝ →
      Matrix (Fin n) (Fin n) ℝ × Matrix (Fin L) (Fin n) ℝ :=
    fun K ↦ (K.submatrix (Fin.castAdd L) (Fin.castAdd L),
      K.submatrix (Fin.natAdd n) (Fin.castAdd L))
  have hproj_cont : Continuous proj :=
    (continuous_matrix fun i j ↦ continuous_id.matrix_elem _ _).prodMk
      (continuous_matrix fun i j ↦ continuous_id.matrix_elem _ _)
  have hcomp_cont : ContinuousAt (fun K ↦ (Function.uncurry Φ) (proj K)) K_bar_comb :=
    hΦ.comp_of_eq hproj_cont.continuousAt (Prod.ext (gaussianRbf_concat_blocks Sw y yStar).1
      (gaussianRbf_concat_blocks Sw y yStar).2)
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hcomp_cont ε hε
  have hsub (P : ℕ) : {ω | ε ≤ ‖Φ (rffKernelMatrix P (w P ω) (b P ω) y)
      (rffCrossKernelMatrix P (w P ω) (b P ω) yStar y) -
      Φ (gaussianRbfKernelMatrix Sw y) (gaussianRbfCrossKernelMatrix Sw yStar y)‖} ⊆
      {ω | δ ≤ ‖rffKernelMatrix P (w P ω) (b P ω) z - K_bar_comb‖} := by
    intro ω hω
    by_contra hlt
    have hlt_eps := hδ_ball (by simpa only [dist_eq_norm] using not_le.mp hlt)
    have hblocks := rff_concat_blocks (w P ω) (b P ω) y yStar
    have hbars := gaussianRbf_concat_blocks Sw y yStar
    simp only [Set.mem_ofPred_eq] at hω
    dsimp only [Function.uncurry, proj] at hlt_eps
    change dist (Φ _ _) (Φ _ _) < ε at hlt_eps
    rw [hblocks.1, hblocks.2, hbars.1, hbars.2, dist_eq_norm] at hlt_eps
    linarith
  have hint (P : ℕ) : Integrable (fun ω ↦ ‖rffKernelMatrix P (w P ω) (b P ω) z - K_bar_comb‖)
      (μ P) :=
    ((integrable_rffCrossKernelMatrix (fun k ↦ (h_law P k).aemeasurable) z z).sub
      (integrable_const _)).norm
  have hmarkov (P : ℕ) : (μ P).real {ω | ε ≤ ‖Φ (rffKernelMatrix P (w P ω) (b P ω) y)
      (rffCrossKernelMatrix P (w P ω) (b P ω) yStar y) -
      Φ (gaussianRbfKernelMatrix Sw y) (gaussianRbfCrossKernelMatrix Sw yStar y)‖} ≤
      (∫ ω, ‖rffKernelMatrix P (w P ω) (b P ω) z - K_bar_comb‖ ∂(μ P)) / δ :=
    (measureReal_mono (hsub P)).trans <| (le_div_iff₀' hδ).mpr
      (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (hint P) δ)
  have hlim : Tendsto (fun P ↦
      (∫ ω, ‖rffKernelMatrix P (w P ω) (b P ω) z - K_bar_comb‖ ∂(μ P)) / δ) atTop (𝓝 0) := by
    simpa using
      (tendsto_integral_l2_opNorm_rffKernelMatrix_sub_gaussianRbf hSw z h_ind h_law).div_const δ
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall hmarkov)

private lemma prob_norm_sub_tendsto_zero_of_continuousAt {d M n L : ℕ} (σ_w : ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (yStar : Fin L → EuclideanSpace ℝ (Fin d))
    {Ω : ℕ → Type*} [∀ P, MeasurableSpace (Ω P)] {μ : ∀ P, Measure (Ω P)}
    [∀ P, IsProbabilityMeasure (μ P)]
    {w : ∀ P, Ω P → Fin P → EuclideanSpace ℝ (Fin d)} {b : ∀ P, Ω P → Fin P → ℝ}
    (h_ind : ∀ P, iIndepFun (fun k ω ↦ (w P ω k, b P ω k)) (μ P))
    (h_law : ∀ P (k : Fin P), HasLaw (fun ω ↦ (w P ω k, b P ω k))
      ((multivariateGaussian 0 (σ_w ^ 2 • 1)).prod
        (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))) (μ P))
    {Φ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin L) (Fin n) ℝ → Matrix (Fin M) (Fin L) ℝ}
    (hΦ : ContinuousAt (Function.uncurry Φ)
      (isotropicGaussianKernelMatrix σ_w y, isotropicGaussianCrossKernelMatrix σ_w yStar y))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun P ↦ (μ P).real {ω | ε ≤ ‖Φ (rffKernelMatrix P (w P ω) (b P ω) y)
      (rffCrossKernelMatrix P (w P ω) (b P ω) yStar y) -
      Φ (isotropicGaussianKernelMatrix σ_w y)
        (isotropicGaussianCrossKernelMatrix σ_w yStar y)‖}) atTop (𝓝 0) := by
  rw [← gaussianRbfKernelMatrix_smul_one σ_w y,
    ← gaussianRbfCrossKernelMatrix_smul_one σ_w yStar y] at hΦ ⊢
  exact prob_norm_sub_tendsto_zero_of_continuousAt_gaussianRbf
    (PosDef.one.posSemidef.smul (sq_nonneg σ_w)) y yStar h_ind h_law hΦ hε

private lemma continuousAt_pinv_recon {M n L : ℕ} (X : Matrix (Fin M) (Fin n) ℝ)
    {K_bar : Matrix (Fin n) (Fin n) ℝ} (hK : K_bar.PosDef)
    (KStar_bar : Matrix (Fin L) (Fin n) ℝ) :
    ContinuousAt
      (Function.uncurry fun (K : Matrix (Fin n) (Fin n) ℝ) (KStar : Matrix (Fin L) (Fin n) ℝ) ↦
        X * K.pinv * KStarᵀ)
      (K_bar, KStar_bar) := by
  have hInv : ContinuousAt (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin L) (Fin n) ℝ ↦
      p.1⁻¹) (K_bar, KStar_bar) := continuousAt_fst.matrix_inv hK.det_pos.ne'
  have hT : ContinuousAt (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin L) (Fin n) ℝ ↦
      p.2ᵀ) (K_bar, KStar_bar) := continuous_id.matrix_transpose.continuousAt.comp continuousAt_snd
  have hcont0 : ContinuousAt (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin L) (Fin n) ℝ ↦
      X * p.1⁻¹ * p.2ᵀ) (K_bar, KStar_bar) :=
    (continuous_fst.matrix_mul continuous_snd).continuousAt.comp
      (((continuous_fst.matrix_mul continuous_snd).continuousAt.comp
        (continuousAt_const.prodMk hInv)).prodMk hT)
  have hopen : IsOpen {p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin L) (Fin n) ℝ | p.1.det ≠ 0} :=
    isOpen_compl_singleton.preimage continuous_fst.matrix_det
  refine hcont0.congr ?_
  filter_upwards [hopen.mem_nhds hK.det_pos.ne'] with p hp
  dsimp only [Function.uncurry]
  rw [IsUnit.pinv_eq_inv ((isUnit_iff_isUnit_det _).mpr (Ne.isUnit hp))]

/-- **In-probability convergence of the RFF kernel-ridge decoder:** for `0 < lam`, under i.i.d.
`(w_k, b_k) ~ N(0, σ_w^2 I_d) × U[0, 2π)`, the RFF kernel-ridge reconstruction converges in
probability as `P → ∞` to the Gaussian RBF kernel-ridge reconstruction. -/
theorem prob_norm_rffKernelRegRecon_sub_tendsto_zero {d M n L : ℕ}
    (X : Matrix (Fin M) (Fin n) ℝ) (σ_w : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (yStar : Fin L → EuclideanSpace ℝ (Fin d))
    {Ω : ℕ → Type*} [∀ P, MeasurableSpace (Ω P)] {μ : ∀ P, Measure (Ω P)}
    [∀ P, IsProbabilityMeasure (μ P)]
    {w : ∀ P, Ω P → Fin P → EuclideanSpace ℝ (Fin d)} {b : ∀ P, Ω P → Fin P → ℝ}
    (h_ind : ∀ P, iIndepFun (fun k ω ↦ (w P ω k, b P ω k)) (μ P))
    (h_law : ∀ P (k : Fin P), HasLaw (fun ω ↦ (w P ω k, b P ω k))
      ((multivariateGaussian 0 (σ_w ^ 2 • 1)).prod
        (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))) (μ P))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun P ↦ (μ P).real {ω | ε ≤
      ‖rfnnKernelRegRecon X (rffKernelMatrix P (w P ω) (b P ω) y) lam
          (rffCrossKernelMatrix P (w P ω) (b P ω) yStar y) -
        rfnnKernelRegRecon X (isotropicGaussianKernelMatrix σ_w y) lam
          (isotropicGaussianCrossKernelMatrix σ_w yStar y)‖})
      atTop (𝓝 0) := by
  have hpos : (isotropicGaussianKernelMatrix σ_w y + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
    PosDef.posSemidef_add (posSemidef_isotropicGaussianKernelMatrix σ_w y) (PosDef.one.smul hlam)
  have hcont : ContinuousAt
      (Function.uncurry fun K KStar ↦ rfnnKernelRegRecon X K lam KStar)
      (isotropicGaussianKernelMatrix σ_w y, isotropicGaussianCrossKernelMatrix σ_w yStar y) := by
    have hInv : ContinuousAt (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin L) (Fin n) ℝ ↦
        (p.1 + lam • 1)⁻¹)
        (isotropicGaussianKernelMatrix σ_w y, isotropicGaussianCrossKernelMatrix σ_w yStar y) :=
      ContinuousAt.matrix_inv (continuousAt_fst.add continuousAt_const) hpos.det_pos.ne'
    have hT : ContinuousAt (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin L) (Fin n) ℝ ↦
        p.2ᵀ)
        (isotropicGaussianKernelMatrix σ_w y, isotropicGaussianCrossKernelMatrix σ_w yStar y) :=
      continuous_id.matrix_transpose.continuousAt.comp continuousAt_snd
    exact (continuous_fst.matrix_mul continuous_snd).continuousAt.comp
      (((continuous_fst.matrix_mul continuous_snd).continuousAt.comp
        (continuousAt_const.prodMk hInv)).prodMk hT)
  exact prob_norm_sub_tendsto_zero_of_continuousAt σ_w y yStar h_ind h_law hcont hε

/-- **In-probability convergence of the anisotropic RFF pseudoinverse decoder to DDM
(Proposition 4.1, `template.tex`, lines 428–435, `\eqref{eq:DoubleDMs_mat_main}`):** when
`Sw.PosDef`, `Function.Injective y`, and `hEig` is a full positive eigendecomposition of
`gaussianRbfKernelMatrix Sw y`, the RFF pseudoinverse decoder converges in probability as `P → ∞`
to `ddmReconstruct X V eig (gaussianRbfCrossKernelMatrix Sw yStar y)`. -/
theorem prob_norm_rffPinvRecon_sub_ddmReconstruct_gaussianRbf_tendsto_zero {d M n L : ℕ}
    (X : Matrix (Fin M) (Fin n) ℝ) {Sw : Matrix (Fin d) (Fin d) ℝ} (hSw : Sw.PosDef)
    {y : Fin n → EuclideanSpace ℝ (Fin d)} (hy : Function.Injective y)
    (yStar : Fin L → EuclideanSpace ℝ (Fin d))
    {V : Matrix (Fin n) (Fin n) ℝ} {eig : Fin n → ℝ}
    (hEig : IsPosEigendecomp (gaussianRbfKernelMatrix Sw y) V eig)
    {Ω : ℕ → Type*} [∀ P, MeasurableSpace (Ω P)] {μ : ∀ P, Measure (Ω P)}
    [∀ P, IsProbabilityMeasure (μ P)]
    {w : ∀ P, Ω P → Fin P → EuclideanSpace ℝ (Fin d)} {b : ∀ P, Ω P → Fin P → ℝ}
    (h_ind : ∀ P, iIndepFun (fun k ω ↦ (w P ω k, b P ω k)) (μ P))
    (h_law : ∀ P (k : Fin P), HasLaw (fun ω ↦ (w P ω k, b P ω k))
      ((multivariateGaussian 0 Sw).prod
        (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))) (μ P))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun P ↦ (μ P).real {ω | ε ≤
      ‖X * (rffKernelMatrix P (w P ω) (b P ω) y).pinv *
          (rffCrossKernelMatrix P (w P ω) (b P ω) yStar y)ᵀ -
        ddmReconstruct X V eig (gaussianRbfCrossKernelMatrix Sw yStar y)‖})
      atTop (𝓝 0) := by
  let K_bar := gaussianRbfKernelMatrix Sw y
  let KStar_bar := gaussianRbfCrossKernelMatrix Sw yStar y
  have hK : K_bar.PosDef := posDef_gaussianRbfKernelMatrix hSw hy
  have hddm : ddmReconstruct X V eig KStar_bar = X * K_bar⁻¹ * KStar_barᵀ :=
    ddmReconstruct_eq_mul_inv_mul X hEig KStar_bar
  have heq_target : (fun P ↦ (μ P).real {ω | ε ≤
      ‖X * (rffKernelMatrix P (w P ω) (b P ω) y).pinv *
          (rffCrossKernelMatrix P (w P ω) (b P ω) yStar y)ᵀ -
        ddmReconstruct X V eig KStar_bar‖}) =
      fun P ↦ (μ P).real {ω | ε ≤
        ‖X * (rffKernelMatrix P (w P ω) (b P ω) y).pinv *
            (rffCrossKernelMatrix P (w P ω) (b P ω) yStar y)ᵀ -
          (fun K KStar ↦ X * K.pinv * KStarᵀ) K_bar KStar_bar‖} := by
    funext P; rw [hddm, ← IsUnit.pinv_eq_inv hK.isUnit]
  rw [heq_target]
  exact prob_norm_sub_tendsto_zero_of_continuousAt_gaussianRbf hSw.posSemidef y yStar h_ind h_law
    (continuousAt_pinv_recon X hK KStar_bar) hε

/-- **In-probability convergence of the anisotropic feature-space Moore–Penrose RFNN decoder
(`\eqref{eq:MoorePenrose}`) to DDM (`\eqref{eq:DoubleDMs_mat_main}`):** when `Sw.PosDef`,
`Function.Injective y`, and `hEig : IsPosEigendecomp (gaussianRbfKernelMatrix Sw y) V eig`, the
bias-free RFNN pseudoinverse reconstruction `((Φ_S.pinv * Xᵀ)ᵀ * ΦStarᵀ)` converges in probability
as `P → ∞` to `ddmReconstruct X V eig (gaussianRbfCrossKernelMatrix Sw yStar y)`. -/
theorem prob_norm_rffFeaturePinvRecon_sub_ddmReconstruct_gaussianRbf_tendsto_zero {d M n L : ℕ}
    (X : Matrix (Fin M) (Fin n) ℝ) {Sw : Matrix (Fin d) (Fin d) ℝ} (hSw : Sw.PosDef)
    {y : Fin n → EuclideanSpace ℝ (Fin d)} (hy : Function.Injective y)
    (yStar : Fin L → EuclideanSpace ℝ (Fin d))
    {V : Matrix (Fin n) (Fin n) ℝ} {eig : Fin n → ℝ}
    (hEig : IsPosEigendecomp (gaussianRbfKernelMatrix Sw y) V eig)
    {Ω : ℕ → Type*} [∀ P, MeasurableSpace (Ω P)] {μ : ∀ P, Measure (Ω P)}
    [∀ P, IsProbabilityMeasure (μ P)]
    {w : ∀ P, Ω P → Fin P → EuclideanSpace ℝ (Fin d)} {b : ∀ P, Ω P → Fin P → ℝ}
    (h_ind : ∀ P, iIndepFun (fun k ω ↦ (w P ω k, b P ω k)) (μ P))
    (h_law : ∀ P (k : Fin P), HasLaw (fun ω ↦ (w P ω k, b P ω k))
      ((multivariateGaussian 0 Sw).prod
        (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))) (μ P))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun P ↦ (μ P).real {ω | ε ≤
      ‖((rffFeatureMatrix (w P ω) (b P ω) y).pinv * Xᵀ)ᵀ *
          (rffFeatureMatrix (w P ω) (b P ω) yStar)ᵀ -
        ddmReconstruct X V eig (gaussianRbfCrossKernelMatrix Sw yStar y)‖})
      atTop (𝓝 0) := by
  simp_rw [rffPinv_recon_eq_kernelPinv, ← rffKernelMatrix_def, ← rffCrossKernelMatrix_def]
  exact prob_norm_rffPinvRecon_sub_ddmReconstruct_gaussianRbf_tendsto_zero X hSw hy yStar hEig
    h_ind h_law hε

/-- **In-probability convergence of the RFF pseudoinverse decoder to DDM
(`\eqref{eq:DoubleDMs_mat_main}`):** when `0 < σ_w`, `Function.Injective y`, and `hEig` is a full
positive eigendecomposition of `gaussianKernelMatrix y (√2 / σ_w)`, the RFF pseudoinverse decoder
converges in probability as `P → ∞` to `ddmReconstruct`. -/
theorem prob_norm_rffPinvRecon_sub_ddmReconstruct_tendsto_zero {d M n L : ℕ}
    (X : Matrix (Fin M) (Fin n) ℝ) {σ_w : ℝ} (hσ : 0 < σ_w)
    {y : Fin n → EuclideanSpace ℝ (Fin d)} (hy : Function.Injective y)
    (yStar : Fin L → EuclideanSpace ℝ (Fin d))
    {V : Matrix (Fin n) (Fin n) ℝ} {eig : Fin n → ℝ}
    (hEig : IsPosEigendecomp (gaussianKernelMatrix y (Real.sqrt 2 / σ_w)) V eig)
    {Ω : ℕ → Type*} [∀ P, MeasurableSpace (Ω P)] {μ : ∀ P, Measure (Ω P)}
    [∀ P, IsProbabilityMeasure (μ P)]
    {w : ∀ P, Ω P → Fin P → EuclideanSpace ℝ (Fin d)} {b : ∀ P, Ω P → Fin P → ℝ}
    (h_ind : ∀ P, iIndepFun (fun k ω ↦ (w P ω k, b P ω k)) (μ P))
    (h_law : ∀ P (k : Fin P), HasLaw (fun ω ↦ (w P ω k, b P ω k))
      ((multivariateGaussian 0 (σ_w ^ 2 • 1)).prod
        (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))) (μ P))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun P ↦ (μ P).real {ω | ε ≤
      ‖X * (rffKernelMatrix P (w P ω) (b P ω) y).pinv *
          (rffCrossKernelMatrix P (w P ω) (b P ω) yStar y)ᵀ -
        ddmReconstruct X V eig (gaussianCrossKernelMatrix yStar y (Real.sqrt 2 / σ_w))‖})
      atTop (𝓝 0) := by
  have hSw : (σ_w ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
    PosDef.one.smul (sq_pos_of_ne_zero hσ.ne')
  have hEig' : IsPosEigendecomp (gaussianRbfKernelMatrix (σ_w ^ 2 • 1) y) V eig := by
    rwa [gaussianRbfKernelMatrix_smul_one, isotropicGaussianKernelMatrix_eq_gaussianKernelMatrix hσ]
  rw [← isotropicGaussianCrossKernelMatrix_eq_gaussianCrossKernelMatrix hσ yStar y,
    ← gaussianRbfCrossKernelMatrix_smul_one σ_w yStar y]
  exact prob_norm_rffPinvRecon_sub_ddmReconstruct_gaussianRbf_tendsto_zero X hSw hy yStar hEig'
    h_ind h_law hε

/-- **In-probability convergence of the feature-space Moore–Penrose RFNN decoder
(`\eqref{eq:MoorePenrose}`) to DDM (`\eqref{eq:DoubleDMs_mat_main}`):** for `0 < σ_w`,
`Function.Injective y`, and
`hEig : IsPosEigendecomp (gaussianKernelMatrix y (√2 / σ_w)) V eig`, the bias-free RFNN
pseudoinverse reconstruction `((Φ_S.pinv * Xᵀ)ᵀ * ΦStarᵀ)` converges in probability as
`P → ∞` to `ddmReconstruct X V eig (gaussianCrossKernelMatrix yStar y (√2 / σ_w))`. -/
theorem prob_norm_rffFeaturePinvRecon_sub_ddmReconstruct_tendsto_zero {d M n L : ℕ}
    (X : Matrix (Fin M) (Fin n) ℝ) {σ_w : ℝ} (hσ : 0 < σ_w)
    {y : Fin n → EuclideanSpace ℝ (Fin d)} (hy : Function.Injective y)
    (yStar : Fin L → EuclideanSpace ℝ (Fin d))
    {V : Matrix (Fin n) (Fin n) ℝ} {eig : Fin n → ℝ}
    (hEig : IsPosEigendecomp (gaussianKernelMatrix y (Real.sqrt 2 / σ_w)) V eig)
    {Ω : ℕ → Type*} [∀ P, MeasurableSpace (Ω P)] {μ : ∀ P, Measure (Ω P)}
    [∀ P, IsProbabilityMeasure (μ P)]
    {w : ∀ P, Ω P → Fin P → EuclideanSpace ℝ (Fin d)} {b : ∀ P, Ω P → Fin P → ℝ}
    (h_ind : ∀ P, iIndepFun (fun k ω ↦ (w P ω k, b P ω k)) (μ P))
    (h_law : ∀ P (k : Fin P), HasLaw (fun ω ↦ (w P ω k, b P ω k))
      ((multivariateGaussian 0 (σ_w ^ 2 • 1)).prod
        (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))) (μ P))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun P ↦ (μ P).real {ω | ε ≤
      ‖((rffFeatureMatrix (w P ω) (b P ω) y).pinv * Xᵀ)ᵀ *
          (rffFeatureMatrix (w P ω) (b P ω) yStar)ᵀ -
        ddmReconstruct X V eig (gaussianCrossKernelMatrix yStar y (Real.sqrt 2 / σ_w))‖})
      atTop (𝓝 0) := by
  simp_rw [rffPinv_recon_eq_kernelPinv, ← rffKernelMatrix_def, ← rffCrossKernelMatrix_def]
  exact prob_norm_rffPinvRecon_sub_ddmReconstruct_tendsto_zero X hσ hy yStar hEig h_ind h_law hε

end ProbabilisticConvergence

end KernelRidgeAndDdmLimit

/-! ## Section 3: Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete `Fin 2` non-vacuity witness for Sections 4.1a and 4.1b: `isotropicGaussianKernelMatrix`
on distinct points `![0, 1]` with `σ_w = 1` is strictly positive definite, and its Tikhonov
objective minimizer agrees with `rfnnDualTikhonov`. -/
theorem exists_rff_witness_fin_two :
    let y : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1]]
    let ΦTilde : Matrix (Fin 2) (Fin 1) ℝ := rffFeatureMatrix ![WithLp.toLp 2 ![1]] ![0] y
    let Φ_S : Matrix (Fin 2) (Fin 2) ℝ := rfnnFeatureMatrix ΦTilde
    let X_S : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 2]]
    (isotropicGaussianKernelMatrix 1 y).PosDef ∧
      rfnnVanillaTikhonov Φ_S X_S 1 = rfnnDualTikhonov Φ_S X_S 1 ∧
      IsLeast (Set.range (rfnnObjective Φ_S X_S 1))
        (rfnnObjective Φ_S X_S 1 (rfnnVanillaTikhonov Φ_S X_S 1)) := by
  intro y ΦTilde Φ_S X_S
  have hy : Function.Injective y := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [y] at hij ⊢
  exact ⟨posDef_isotropicGaussianKernelMatrix one_ne_zero hy,
    rfnnVanillaTikhonov_eq_dual Φ_S X_S zero_lt_one,
    isLeast_rfnnObjective Φ_S X_S zero_lt_one⟩

open scoped Matrix.Norms.L2Operator in
/-- **Joint probabilistic `Measure.pi` witness for Proposition 4.1
(`\eqref{eq:DoubleDMs_mat_main}`):** on `Ω P := Fin P → EuclideanSpace ℝ (Fin d) × ℝ` equipped
with the product probability measure `Measure.pi`, the coordinate projections `(w P, b P)` are
i.i.d. with law `N(0, Sw) × U[0, 2π)`, `gaussianRbfKernelMatrix Sw y` admits a positive
orthonormal eigendecomposition `(V, eig)`, and the feature-space Moore–Penrose RFNN decoder
converges in probability as `P → ∞` to `ddmReconstruct X V eig`. -/
theorem exists_rff_prob_convergence_witness {d M n L : ℕ}
    (X : Matrix (Fin M) (Fin n) ℝ) {Sw : Matrix (Fin d) (Fin d) ℝ} (hSw : Sw.PosDef)
    {y : Fin n → EuclideanSpace ℝ (Fin d)} (hy : Function.Injective y)
    (yStar : Fin L → EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε) :
    let ν : Measure (EuclideanSpace ℝ (Fin d) × ℝ) :=
      (multivariateGaussian 0 Sw).prod
        (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))
    let Ω := fun P : ℕ ↦ Fin P → EuclideanSpace ℝ (Fin d) × ℝ
    let μ : ∀ P, Measure (Ω P) := fun P ↦ Measure.pi fun _ : Fin P ↦ ν
    let w : ∀ P, Ω P → Fin P → EuclideanSpace ℝ (Fin d) := fun _ ω k ↦ (ω k).1
    let b : ∀ P, Ω P → Fin P → ℝ := fun _ ω k ↦ (ω k).2
    (∀ P, IsProbabilityMeasure (μ P)) ∧
      (∀ P, iIndepFun (fun k ω ↦ (w P ω k, b P ω k)) (μ P)) ∧
      (∀ P (k : Fin P), HasLaw (fun ω ↦ (w P ω k, b P ω k)) ν (μ P)) ∧
      ∃ (V : Matrix (Fin n) (Fin n) ℝ) (eig : Fin n → ℝ),
        IsPosEigendecomp (gaussianRbfKernelMatrix Sw y) V eig ∧
        Tendsto (fun P ↦ (μ P).real {ω | ε ≤
          ‖((rffFeatureMatrix (w P ω) (b P ω) y).pinv * Xᵀ)ᵀ *
              (rffFeatureMatrix (w P ω) (b P ω) yStar)ᵀ -
            ddmReconstruct X V eig (gaussianRbfCrossKernelMatrix Sw yStar y)‖})
          atTop (𝓝 0) := by
  intro ν Ω μ w b
  have hUnif : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by positivity)
  have hNu : IsProbabilityMeasure ν := inferInstance
  have h_prob (P : ℕ) : IsProbabilityMeasure (μ P) := inferInstance
  have h_ind (P : ℕ) : iIndepFun (fun k ω ↦ (w P ω k, b P ω k)) (μ P) := by
    simpa only [w, b, Prod.mk.eta, id_eq] using
      iIndepFun_pi (X := fun _ : Fin P ↦ (id : EuclideanSpace ℝ (Fin d) × ℝ → _))
        fun _ ↦ aemeasurable_id
  have h_law (P : ℕ) (k : Fin P) : HasLaw (fun ω ↦ (w P ω k, b P ω k)) ν (μ P) := by
    simpa only [w, b, Prod.mk.eta] using
      (measurePreserving_eval (fun _ : Fin P ↦ ν) k).hasLaw
  obtain ⟨V, eig, hEig⟩ := exists_isPosEigendecomp_of_posDef
    (posDef_gaussianRbfKernelMatrix hSw hy)
  refine ⟨h_prob, h_ind, h_law, V, eig, hEig, ?_⟩
  exact prob_norm_rffFeaturePinvRecon_sub_ddmReconstruct_gaussianRbf_tendsto_zero
    X hSw hy yStar hEig h_ind h_law hε

end Witnesses

end Papers.arxiv_2601_14794
