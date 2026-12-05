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

public import Papers.arxiv_2601_14794.RandomFeatureDecoders

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Topology.Instances.Matrix

/-!
# RANDSMAP: Constrained Mass-Preserving Random-Feature Neural Decoders

Formalizes Section 4.3 of Dimitrios G. Patsatzis, Alessandro Della Pia,
Lucia Russo, and Constantinos Siettos, *RANDSMAPs: Random-Feature/multi-Scale Neural Decoders with
Mass Preservation* (`arXiv:2601.14794v1`), all placed in `namespace Papers.arxiv_2601_14794`:

1. **Bias vector and augmented feature range (`section BiasAndFeatureRange`)**: canonical bias
   unit vector `randsmapBiasVec`, column-space decomposition `rfnnFeatureMatrix_mulVec`, and
   exact preimage identity `rfnnFeatureMatrix_mulVec_randsmapBiasVec` showing
   `1_n ∈ \mathcal{R}(rfnnFeatureMatrix ΦTilde)`.
2. **KKT system, Schur complement, variational optimality, and limits (`section KKTAndSchur`)**:
   Lagrangian `randsmapLagrangian`, KKT optimality predicate `IsRandsmapKKTSol`, Schur multiplier
   `randsmapMultiplier`, closed-form constrained coefficients `randsmapCoeffs`, decoder
   reconstruction `randsmapRecon`, explicit Schur-complement elimination lemmas
   `tikhonovMatrix_sub_multiplier_mulVec_onesVec` and `shur_dual_mulVec_randsmapMultiplier`,
   SVD-independence `randsmapCoeffs_congr_svd`, KKT satisfaction `isRandsmapKKTSol_randsmapCoeffs`,
   unique constrained variational optimality (`isLeast_randsmapObjective`,
   `randsmapObjective_eq_iff`), in-sample mass preservation for both `λ > 0` and vanishing
   regularization `λ = 0` (`isMassPreserving_randsmapRecon`, `isMassPreserving_randsmapRecon_pinv`),
   unconditional zero-damping limit `tendsto_randsmapCoeffs_zero`, and large-`M` Frobenius
   convergence to unconstrained Tikhonov
   `tendsto_frobenius_norm_randsmapCoeffs_sub_rfnnVanillaTikhonov`.
3. **Out-of-sample mass preservation and sharpness (`section OutOfSampleConservation`)**:
   minimum-norm characterization `pinv_rfnnFeatureMatrix_mulVec_onesVec_eq_randsmapBiasVec`,
   out-of-sample mass conservation under `1_n ∉ \mathcal{R}(\widetilde{\Phi}_S)` for both `λ > 0`
   (`isMassPreserving_randsmapRecon_outOfSample`) and `λ = 0`
   (`isMassPreserving_randsmapRecon_pinv_outOfSample`), and the `Fin 2` sharpness counterexample
   `not_isMassPreserving_randsmapRecon_outOfSample_of_mem_range`.
4. **Vanilla Tikhonov non-conservation and zero-damping repair
   (`section VanillaTikhonovAnalysis`)**:
   universal failure of mass preservation for unconstrained Tikhonov regularization at every
   `λ > 0` (`not_isMassPreserving_rfnnVanillaTikhonov_of_pos`), concrete full-rank `Fin 2`
   counterexample at `λ = 1` (`exists_fullRank_not_isMassPreserving_rfnnVanillaTikhonov`), exact
   range criterion at `λ = 0` (`isMassPreserving_randsmapRecon_pinv_iff`), and strictly
   rank-deficient `n = 3, P = 2, M = 2` conservation witness with
   `1_3 ∉ \mathcal{R}(\widetilde{\Phi}_S)` (`exists_rankDeficient_isMassPreserving_rfnnPinv`).
5. **Joint non-vacuity witness on random Fourier features (`section Witnesses`)**: concrete
   `Fin 2` RFF feature matrix and unseen test matrix simultaneously instantiating KKT optimality,
   in-sample and out-of-sample RANDSMAP mass conservation, and unconstrained Tikhonov failure.

## Main declarations

- `Papers.arxiv_2601_14794.randsmapBiasVec`,
  `Papers.arxiv_2601_14794.rfnnFeatureMatrix_mulVec_randsmapBiasVec`,
  `Papers.arxiv_2601_14794.onesVec_mem_colRange_rfnnFeatureMatrix`.
- `Papers.arxiv_2601_14794.randsmapLagrangian`, `Papers.arxiv_2601_14794.IsRandsmapKKTSol`,
  `Papers.arxiv_2601_14794.randsmapMultiplier`, `Papers.arxiv_2601_14794.randsmapCoeffs`,
  `Papers.arxiv_2601_14794.randsmapRecon`,
  `Papers.arxiv_2601_14794.tikhonovMatrix_sub_multiplier_mulVec_onesVec`,
  `Papers.arxiv_2601_14794.shur_dual_mulVec_randsmapMultiplier`,
  `Papers.arxiv_2601_14794.isRandsmapKKTSol_randsmapCoeffs`,
  `Papers.arxiv_2601_14794.isLeast_randsmapObjective`,
  `Papers.arxiv_2601_14794.randsmapObjective_eq_iff`,
  `Papers.arxiv_2601_14794.isMassPreserving_randsmapRecon`,
  `Papers.arxiv_2601_14794.isMassPreserving_randsmapRecon_pinv`,
  `Papers.arxiv_2601_14794.tendsto_randsmapCoeffs_zero`,
  `Papers.arxiv_2601_14794.tendsto_frobenius_norm_randsmapCoeffs_sub_rfnnVanillaTikhonov`.
- `Papers.arxiv_2601_14794.pinv_rfnnFeatureMatrix_mulVec_onesVec_eq_randsmapBiasVec`,
  `Papers.arxiv_2601_14794.isMassPreserving_randsmapRecon_outOfSample`,
  `Papers.arxiv_2601_14794.isMassPreserving_randsmapRecon_pinv_outOfSample`,
  `Papers.arxiv_2601_14794.not_isMassPreserving_randsmapRecon_outOfSample_of_mem_range`.
- `Papers.arxiv_2601_14794.not_isMassPreserving_rfnnVanillaTikhonov_of_pos`,
  `Papers.arxiv_2601_14794.exists_fullRank_not_isMassPreserving_rfnnVanillaTikhonov`,
  `Papers.arxiv_2601_14794.isMassPreserving_randsmapRecon_pinv_iff`,
  `Papers.arxiv_2601_14794.exists_rankDeficient_isMassPreserving_rfnnPinv`,
  `Papers.arxiv_2601_14794.exists_randsmap_rff_witness_fin_two`.

## Source correspondence

- Section 4.3 (`template.tex`, lines 763–925):
  - `\label{sb:RANDSMAP}`, `\label{eq:UrUrt}`:
    `randsmapBiasVec`, `rfnnFeatureMatrix_mulVec_randsmapBiasVec`,
    `onesVec_mem_colRange_rfnnFeatureMatrix`, `randsmapLagrangian`, `IsRandsmapKKTSol`,
    `randsmapMultiplier`, `randsmapCoeffs`, `randsmapRecon`,
    `tikhonovMatrix_sub_multiplier_mulVec_onesVec`, `shur_dual_mulVec_randsmapMultiplier`,
    `isRandsmapKKTSol_randsmapCoeffs`, `isLeast_randsmapObjective`, `randsmapObjective_eq_iff`,
    `isMassPreserving_randsmapRecon`, `isMassPreserving_randsmapRecon_pinv`,
    `tendsto_randsmapCoeffs_zero`,
    `tendsto_frobenius_norm_randsmapCoeffs_sub_rfnnVanillaTikhonov`.
  - Out-of-sample discussion (`template.tex`, line 863):
    `pinv_rfnnFeatureMatrix_mulVec_onesVec_eq_randsmapBiasVec`,
    `isMassPreserving_randsmapRecon_outOfSample`, `isMassPreserving_randsmapRecon_pinv_outOfSample`,
    `not_isMassPreserving_randsmapRecon_outOfSample_of_mem_range`.
  - Unconstrained Tikhonov corollary (`template.tex`, lines 916–925):
    `not_isMassPreserving_rfnnVanillaTikhonov_of_pos`,
    `exists_fullRank_not_isMassPreserving_rfnnVanillaTikhonov`,
    `isMassPreserving_randsmapRecon_pinv_iff`, `exists_rankDeficient_isMassPreserving_rfnnPinv`.

## Formalization notes

- Section 4.3 (`template.tex`, lines 916–925, `arXiv:2601.14794v1`): the unlabelled corollary
  states that the vanilla Tikhonov solution `A_S = (\Phi_S^\top \Phi_S + \lambda I_{P+1})^{-1}
  \Phi_S^\top X_S^\top` (or its dual form) renders the RFNN reconstruction mass-preserving only
  when `\Phi_S` is full rank, arguing in the proof that `\lambda` can then be set to zero. For any
  strictly positive regularization `\lambda > 0` (`0 < n`, `0 < M`, `X_S` mass-preserving),
  vanilla Tikhonov never preserves mass, even when `\Phi_S = rfnnFeatureMatrix \widetilde{\Phi}_S`
  has full rank (`not_isMassPreserving_rfnnVanillaTikhonov_of_pos`,
  `exists_fullRank_not_isMassPreserving_rfnnVanillaTikhonov`). Conversely, in the zero-damping
  pseudoinverse limit `\lambda = 0` (`A_S = \Phi_S^+ X_S^\top`), in-sample mass preservation holds
  if and only if `1_n \in \mathcal{R}(\Phi_S)` (`isMassPreserving_randsmapRecon_pinv_iff`), which
  holds automatically for every bias-augmented feature matrix `rfnnFeatureMatrix \widetilde{\Phi}_S`
  regardless of rank deficiency (`exists_rankDeficient_isMassPreserving_rfnnPinv`).
-/

public section

noncomputable section

namespace Papers.arxiv_2601_14794

open Filter Matrix
open scoped InnerProductSpace Matrix Topology

/-! ## Section 1: Bias Vector and Augmented Feature Range -/

section BiasAndFeatureRange

/-- Canonical bias coordinate vector `e_bias = [1, 0, …, 0]ᵀ : Fin (P + 1) → ℝ` selecting the
leading constant column of an augmented RFNN feature matrix. -/
@[expose] def randsmapBiasVec (P : ℕ) : Fin (P + 1) → ℝ :=
  Fin.cases 1 (fun _ ↦ 0)

/-- Definitional formula for `Papers.arxiv_2601_14794.randsmapBiasVec`. -/
theorem randsmapBiasVec_def (P : ℕ) :
    randsmapBiasVec P = Fin.cases 1 (fun _ ↦ 0) := rfl

@[simp, grind =] theorem randsmapBiasVec_zero (P : ℕ) : randsmapBiasVec P 0 = 1 := rfl

@[simp, grind =] theorem randsmapBiasVec_succ (P : ℕ) (k : Fin P) :
    randsmapBiasVec P k.succ = 0 := rfl

/-- The squared entries of `randsmapBiasVec P` sum to `1`. -/
@[simp] theorem sum_sq_randsmapBiasVec (P : ℕ) :
    ∑ j : Fin (P + 1), randsmapBiasVec P j ^ 2 = 1 := by
  rw [Fin.sum_univ_succ, randsmapBiasVec_zero]
  simp

/-- The Euclidean `L_2` norm of `randsmapBiasVec P` equals `1`. -/
@[simp, grind =] theorem norm_toLp_randsmapBiasVec (P : ℕ) :
    ‖WithLp.toLp 2 (randsmapBiasVec P)‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 (randsmapBiasVec P)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (WithLp.toLp 2 (randsmapBiasVec P))]

/-- Decomposes `rfnnFeatureMatrix ΦTilde *ᵥ w` into its bias component `w 0 • onesVec n` and its
random-feature component `ΦTilde *ᵥ (fun k ↦ w k.succ)`. -/
theorem rfnnFeatureMatrix_mulVec {n P : ℕ} (ΦTilde : Matrix (Fin n) (Fin P) ℝ)
    (w : Fin (P + 1) → ℝ) :
    rfnnFeatureMatrix ΦTilde *ᵥ w = w 0 • onesVec n + ΦTilde *ᵥ fun k ↦ w k.succ := by
  ext i
  simp only [mulVec, dotProduct, Fin.sum_univ_succ, rfnnFeatureMatrix_apply_zero,
    rfnnFeatureMatrix_apply_succ, Pi.add_apply, Pi.smul_apply, onesVec_apply, smul_eq_mul,
    one_mul, mul_one]

/-- Applying an augmented RFNN feature matrix `rfnnFeatureMatrix ΦTilde` to `randsmapBiasVec P`
recovers the all-ones vector `onesVec n`. -/
@[simp, grind =] theorem rfnnFeatureMatrix_mulVec_randsmapBiasVec {n P : ℕ}
    (ΦTilde : Matrix (Fin n) (Fin P) ℝ) :
    rfnnFeatureMatrix ΦTilde *ᵥ randsmapBiasVec P = onesVec n := by
  rw [rfnnFeatureMatrix_mulVec, randsmapBiasVec_zero, one_smul]
  have h0 : (fun k : Fin P ↦ randsmapBiasVec P k.succ) = 0 := by ext k; simp
  rw [h0, mulVec_zero, add_zero]

/-- Because of the leading bias column, `onesVec n` always belongs to the column space of
`rfnnFeatureMatrix ΦTilde`. -/
theorem onesVec_mem_colRange_rfnnFeatureMatrix {n P : ℕ} (ΦTilde : Matrix (Fin n) (Fin P) ℝ) :
    ∃ w : Fin (P + 1) → ℝ, rfnnFeatureMatrix ΦTilde *ᵥ w = onesVec n :=
  ⟨randsmapBiasVec P, rfnnFeatureMatrix_mulVec_randsmapBiasVec ΦTilde⟩

end BiasAndFeatureRange

/-! ## Section 2: KKT System, Schur Complement, Variational Optimality, and Limits -/

section KKTAndSchur

open scoped Matrix.Norms.Frobenius in
/-- Lagrangian functional `(1 / 2) * ‖X_Sᵀ - Φ_S * A_S‖_F ^ 2 + (lam / 2) * ‖A_S‖_F ^ 2 +
μ ⬝ᵥ ((Φ_S * A_S) *ᵥ 1_M - 1_n)` for the linearly constrained RANDSMAP optimization problem. -/
@[expose] def randsmapLagrangian {n M Q : ℕ} (Φ_S : Matrix (Fin n) (Fin Q) ℝ)
    (X_S : Matrix (Fin M) (Fin n) ℝ) (lam : ℝ) (A_S : Matrix (Fin Q) (Fin M) ℝ)
    (μ : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖X_Sᵀ - Φ_S * A_S‖ ^ 2 + (lam / 2) * ‖A_S‖ ^ 2 +
    μ ⬝ᵥ ((Φ_S * A_S) *ᵥ onesVec M - onesVec n)

open scoped Matrix.Norms.Frobenius in
/-- Definitional formula for `Papers.arxiv_2601_14794.randsmapLagrangian`. -/
theorem randsmapLagrangian_def {n M Q : ℕ} (Φ_S : Matrix (Fin n) (Fin Q) ℝ)
    (X_S : Matrix (Fin M) (Fin n) ℝ) (lam : ℝ) (A_S : Matrix (Fin Q) (Fin M) ℝ)
    (μ : Fin n → ℝ) :
    randsmapLagrangian Φ_S X_S lam A_S μ =
      (1 / 2 : ℝ) * ‖X_Sᵀ - Φ_S * A_S‖ ^ 2 + (lam / 2) * ‖A_S‖ ^ 2 +
        μ ⬝ᵥ ((Φ_S * A_S) *ᵥ onesVec M - onesVec n) := rfl

/-- Relates `randsmapLagrangian` on `Fin (P + 1)` to half of `rfnnObjective` plus the Lagrange
multiplier pairing. -/
theorem randsmapLagrangian_eq_half_rfnnObjective_add {n M P : ℕ}
    (Φ_S : Matrix (Fin n) (Fin (P + 1)) ℝ) (X_S : Matrix (Fin M) (Fin n) ℝ) (lam : ℝ)
    (A_S : Matrix (Fin (P + 1)) (Fin M) ℝ) (μ : Fin n → ℝ) :
    randsmapLagrangian Φ_S X_S lam A_S μ =
      (1 / 2 : ℝ) * rfnnObjective Φ_S X_S lam A_S +
        μ ⬝ᵥ ((Φ_S * A_S) *ᵥ onesVec M - onesVec n) := by
  rw [randsmapLagrangian_def, rfnnObjective_def]
  ring

/-- On any mass-feasible coefficient matrix `A_S` satisfying `(Φ_S * A_S) *ᵥ onesVec M = onesVec n`,
`randsmapLagrangian` coincides with `(1 / 2) * rfnnObjective`. -/
theorem randsmapLagrangian_of_feasible {n M P : ℕ}
    (Φ_S : Matrix (Fin n) (Fin (P + 1)) ℝ) (X_S : Matrix (Fin M) (Fin n) ℝ) (lam : ℝ)
    {A_S : Matrix (Fin (P + 1)) (Fin M) ℝ} (hfeas : (Φ_S * A_S) *ᵥ onesVec M = onesVec n)
    (μ : Fin n → ℝ) :
    randsmapLagrangian Φ_S X_S lam A_S μ = (1 / 2 : ℝ) * rfnnObjective Φ_S X_S lam A_S := by
  rw [randsmapLagrangian_eq_half_rfnnObjective_add, hfeas, sub_self, dotProduct_zero, add_zero]

/-- First-order KKT optimality system `(Φ_Sᵀ * Φ_S + lam • 1) * A_S + Φ_Sᵀ * (μ 1_Mᵀ) = Φ_Sᵀ * X_Sᵀ`
and `(Φ_S * A_S) *ᵥ 1_M = 1_n` for the constrained RANDSMAP optimization problem. -/
@[expose] def IsRandsmapKKTSol {n M Q : ℕ} (Φ_S : Matrix (Fin n) (Fin Q) ℝ)
    (X_S : Matrix (Fin M) (Fin n) ℝ) (lam : ℝ)
    (A_S : Matrix (Fin Q) (Fin M) ℝ) (μ : Fin n → ℝ) : Prop :=
  (Φ_Sᵀ * Φ_S + lam • 1) * A_S + Φ_Sᵀ * vecMulVec μ (onesVec M) = Φ_Sᵀ * X_Sᵀ ∧
    (Φ_S * A_S) *ᵥ onesVec M = onesVec n

/-- Definitional unfolding of `Papers.arxiv_2601_14794.IsRandsmapKKTSol`. -/
theorem isRandsmapKKTSol_def {n M Q : ℕ} (Φ_S : Matrix (Fin n) (Fin Q) ℝ)
    (X_S : Matrix (Fin M) (Fin n) ℝ) (lam : ℝ)
    (A_S : Matrix (Fin Q) (Fin M) ℝ) (μ : Fin n → ℝ) :
    IsRandsmapKKTSol Φ_S X_S lam A_S μ ↔
      (Φ_Sᵀ * Φ_S + lam • 1) * A_S + Φ_Sᵀ * vecMulVec μ (onesVec M) = Φ_Sᵀ * X_Sᵀ ∧
        (Φ_S * A_S) *ᵥ onesVec M = onesVec n := Iff.rfl

@[simp, grind =] theorem isRandsmapKKTSol_iff {n M Q : ℕ} {Φ_S : Matrix (Fin n) (Fin Q) ℝ}
    {X_S : Matrix (Fin M) (Fin n) ℝ} {lam : ℝ}
    {A_S : Matrix (Fin Q) (Fin M) ℝ} {μ : Fin n → ℝ} :
    IsRandsmapKKTSol Φ_S X_S lam A_S μ ↔
      (Φ_Sᵀ * Φ_S + lam • 1) * A_S + Φ_Sᵀ * vecMulVec μ (onesVec M) = Φ_Sᵀ * X_Sᵀ ∧
        (Φ_S * A_S) *ᵥ onesVec M = onesVec n := Iff.rfl

/-- Projects the primal stationarity equation from `IsRandsmapKKTSol`. -/
theorem IsRandsmapKKTSol.stationarity {n M Q : ℕ} {Φ_S : Matrix (Fin n) (Fin Q) ℝ}
    {X_S : Matrix (Fin M) (Fin n) ℝ} {lam : ℝ}
    {A_S : Matrix (Fin Q) (Fin M) ℝ} {μ : Fin n → ℝ}
    (h : IsRandsmapKKTSol Φ_S X_S lam A_S μ) :
    (Φ_Sᵀ * Φ_S + lam • 1) * A_S + Φ_Sᵀ * vecMulVec μ (onesVec M) = Φ_Sᵀ * X_Sᵀ := h.1

/-- Projects the linear mass-conservation constraint from `IsRandsmapKKTSol`. -/
theorem IsRandsmapKKTSol.feasibility {n M Q : ℕ} {Φ_S : Matrix (Fin n) (Fin Q) ℝ}
    {X_S : Matrix (Fin M) (Fin n) ℝ} {lam : ℝ}
    {A_S : Matrix (Fin Q) (Fin M) ℝ} {μ : Fin n → ℝ}
    (h : IsRandsmapKKTSol Φ_S X_S lam A_S μ) :
    (Φ_S * A_S) *ᵥ onesVec M = onesVec n := h.2

/-- Closed-form RANDSMAP Lagrange multiplier
`μ = (1 / M) • ((1 - U * (1 + lam • diagonal (σ⁻²)) * Uᵀ) *ᵥ 1_n)` derived via Schur complement and
compact SVD. -/
@[expose] def randsmapMultiplier {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) (σ : Fin r → ℝ)
    (M : ℕ) (lam : ℝ) : Fin n → ℝ :=
  (1 / (M : ℝ)) •
    ((1 - U * (1 + lam • diagonal (fun i ↦ (σ i ^ 2)⁻¹)) * Uᵀ) *ᵥ onesVec n)

/-- Definitional formula for `Papers.arxiv_2601_14794.randsmapMultiplier`. -/
theorem randsmapMultiplier_def {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) (σ : Fin r → ℝ)
    (M : ℕ) (lam : ℝ) :
    randsmapMultiplier U σ M lam =
      (1 / (M : ℝ)) •
        ((1 - U * (1 + lam • diagonal (fun i ↦ (σ i ^ 2)⁻¹)) * Uᵀ) *ᵥ onesVec n) := rfl

@[simp, grind =] theorem randsmapMultiplier_apply {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ)
    (σ : Fin r → ℝ) (M : ℕ) (lam : ℝ) (i : Fin n) :
    randsmapMultiplier U σ M lam i =
      (1 / (M : ℝ)) *
        (((1 - U * (1 + lam • diagonal (fun k ↦ (σ k ^ 2)⁻¹)) * Uᵀ) *ᵥ onesVec n) i) := rfl

/-- Closed-form RANDSMAP coefficient matrix `A_S` expressed in terms of a compact SVD `(U, σ, V)`
of the feature matrix `Φ_S`, training data `X_S`, and regularization parameter `lam`. -/
@[expose] def randsmapCoeffs {n M Q r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) (σ : Fin r → ℝ)
    (V : Matrix (Fin Q) (Fin r) ℝ) (X_S : Matrix (Fin M) (Fin n) ℝ) (lam : ℝ) :
    Matrix (Fin Q) (Fin M) ℝ :=
  V * (diagonal σ ^ 2 + lam • 1)⁻¹ * diagonal σ * Uᵀ *
    (X_Sᵀ - (1 / (M : ℝ)) •
      ((1 - U * (1 + lam • diagonal (fun i ↦ (σ i ^ 2)⁻¹)) * Uᵀ) *
        vecMulVec (onesVec n) (onesVec M)))

/-- Definitional formula for `Papers.arxiv_2601_14794.randsmapCoeffs`. -/
theorem randsmapCoeffs_def {n M Q r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) (σ : Fin r → ℝ)
    (V : Matrix (Fin Q) (Fin r) ℝ) (X_S : Matrix (Fin M) (Fin n) ℝ) (lam : ℝ) :
    randsmapCoeffs U σ V X_S lam =
      V * (diagonal σ ^ 2 + lam • 1)⁻¹ * diagonal σ * Uᵀ *
        (X_Sᵀ - (1 / (M : ℝ)) •
          ((1 - U * (1 + lam • diagonal (fun i ↦ (σ i ^ 2)⁻¹)) * Uᵀ) *
            vecMulVec (onesVec n) (onesVec M))) := rfl

/-- Batch RANDSMAP decoder reconstruction `A_Sᵀ * ΦStarᵀ : Matrix (Fin M) (Fin L) ℝ`. -/
@[expose] def randsmapRecon {M L Q : ℕ} (A_S : Matrix (Fin Q) (Fin M) ℝ)
    (ΦStar : Matrix (Fin L) (Fin Q) ℝ) : Matrix (Fin M) (Fin L) ℝ :=
  A_Sᵀ * ΦStarᵀ

/-- Definitional formula for `Papers.arxiv_2601_14794.randsmapRecon`. -/
theorem randsmapRecon_def {M L Q : ℕ} (A_S : Matrix (Fin Q) (Fin M) ℝ)
    (ΦStar : Matrix (Fin L) (Fin Q) ℝ) :
    randsmapRecon A_S ΦStar = A_Sᵀ * ΦStarᵀ := rfl

@[simp, grind =] theorem randsmapRecon_apply {M L Q : ℕ} (A_S : Matrix (Fin Q) (Fin M) ℝ)
    (ΦStar : Matrix (Fin L) (Fin Q) ℝ) (j : Fin M) (l : Fin L) :
    randsmapRecon A_S ΦStar j l = (A_Sᵀ * ΦStarᵀ) j l := rfl

/-- On `Fin (P + 1)` feature columns, `randsmapRecon` agrees with `rfnnRecon`. -/
theorem randsmapRecon_eq_rfnnRecon {M L P : ℕ} (A_S : Matrix (Fin (P + 1)) (Fin M) ℝ)
    (ΦStar : Matrix (Fin L) (Fin (P + 1)) ℝ) :
    randsmapRecon A_S ΦStar = rfnnRecon A_S ΦStar := by
  rw [randsmapRecon_def, rfnnRecon_def]

/-- `randsmapRecon A_S ΦStar` is mass-preserving if and only if `(ΦStar * A_S) *ᵥ 1_M = 1_L`. -/
@[grind =] theorem isMassPreserving_randsmapRecon_iff {M L Q : ℕ}
    {A_S : Matrix (Fin Q) (Fin M) ℝ} {ΦStar : Matrix (Fin L) (Fin Q) ℝ} :
    IsMassPreserving (randsmapRecon A_S ΦStar) ↔ (ΦStar * A_S) *ᵥ onesVec M = onesVec L := by
  rw [isMassPreserving_iff_transpose_mulVec, randsmapRecon_def, transpose_mul,
    transpose_transpose, transpose_transpose]

private lemma svd_tikhonov_filter_eq {n Q r : ℕ} {Φ_S : Matrix (Fin n) (Fin Q) ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ} {V : Matrix (Fin Q) (Fin r) ℝ}
    (hsvd : IsCompactSVD Φ_S U σ V) {lam : ℝ} (hlam : 0 < lam) :
    V * (diagonal σ ^ 2 + lam • 1)⁻¹ * diagonal σ * Uᵀ = Φ_S.tikhonovMatrix lam := by
  have h1 := rfnnSVDTikhonov_eq_vanillaTikhonov hsvd (1 : Matrix (Fin n) (Fin n) ℝ) hlam
  rw [rfnnVanillaTikhonov_eq_tikhonovMatrix_mul, transpose_one, Matrix.mul_one,
    Matrix.mul_one] at h1
  exact h1

private lemma vecMulVec_randsmapMultiplier {n M r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ)
    (σ : Fin r → ℝ) (lam : ℝ) :
    (1 / (M : ℝ)) •
      ((1 - U * (1 + lam • diagonal (fun i ↦ (σ i ^ 2)⁻¹)) * Uᵀ) *
        vecMulVec (onesVec n) (onesVec M)) =
      vecMulVec (randsmapMultiplier U σ M lam) (onesVec M) := by
  ext i j
  simp [randsmapMultiplier_def, vecMulVec_apply, Matrix.mul_apply, mulVec, dotProduct,
    Finset.sum_mul, mul_assoc]

/-- Schur-complement primal elimination: for mass-preserving `X_S` and
`0 < lam`, eliminating `A_S = (Φ_Sᵀ * Φ_S + lam • 1)⁻¹ * (Φ_Sᵀ * X_Sᵀ - Φ_Sᵀ * μ 1_Mᵀ)` into
`(Φ_S * A_S) *ᵥ 1_M` yields the dual reduced operator
`(Φ_S * Φ_Sᵀ) * (Φ_S * Φ_Sᵀ + lam • 1)⁻¹ *ᵥ (1_n - M • μ)`. -/
theorem tikhonovMatrix_sub_multiplier_mulVec_onesVec {n M Q : ℕ} (Φ_S : Matrix (Fin n) (Fin Q) ℝ)
    {X_S : Matrix (Fin M) (Fin n) ℝ} (hX : IsMassPreserving X_S) (μ : Fin n → ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    (Φ_S * (Φ_Sᵀ * Φ_S + lam • 1)⁻¹ * (Φ_Sᵀ * X_Sᵀ - Φ_Sᵀ * vecMulVec μ (onesVec M))) *ᵥ
        onesVec M =
      ((Φ_S * Φ_Sᵀ) * (Φ_S * Φ_Sᵀ + lam • 1)⁻¹) *ᵥ (onesVec n - (M : ℝ) • μ) := by
  have hdual : (Φ_Sᵀ * Φ_S + lam • 1)⁻¹ * Φ_Sᵀ = Φ_Sᵀ * (Φ_S * Φ_Sᵀ + lam • 1)⁻¹ := by
    simpa [tikhonovMatrix_def, conjTranspose_eq_transpose_of_trivial] using
      tikhonovMatrix_eq_conjTranspose_mul_inv Φ_S hlam
  have hvec_mul : vecMulVec μ (onesVec M) *ᵥ onesVec M = (M : ℝ) • μ := by
    ext i
    simp [mulVec, dotProduct, vecMulVec_apply]
  calc (Φ_S * (Φ_Sᵀ * Φ_S + lam • 1)⁻¹ * (Φ_Sᵀ * X_Sᵀ - Φ_Sᵀ * vecMulVec μ (onesVec M))) *ᵥ
        onesVec M
      = (Φ_S * ((Φ_Sᵀ * Φ_S + lam • 1)⁻¹ * Φ_Sᵀ) * (X_Sᵀ - vecMulVec μ (onesVec M))) *ᵥ
          onesVec M := by
          rw [← Matrix.mul_sub]
          simp only [Matrix.mul_assoc]
    _ = ((Φ_S * Φ_Sᵀ) * (Φ_S * Φ_Sᵀ + lam • 1)⁻¹) *ᵥ
          ((X_Sᵀ - vecMulVec μ (onesVec M)) *ᵥ onesVec M) := by
          rw [hdual, ← Matrix.mul_assoc Φ_S Φ_Sᵀ, ← mulVec_mulVec]
    _ = ((Φ_S * Φ_Sᵀ) * (Φ_S * Φ_Sᵀ + lam • 1)⁻¹) *ᵥ (onesVec n - (M : ℝ) • μ) := by
          rw [sub_mulVec, hX.transpose_mulVec, hvec_mul]

/-- Schur-complement reduced equation: for `0 < M`, `0 < lam`,
`IsCompactSVD Φ_S U σ V`, and `1_n ∈ \mathcal{R}(Φ_S)`, substituting `randsmapMultiplier U σ M lam`
solves `((Φ_S * Φ_Sᵀ) * (Φ_S * Φ_Sᵀ + lam • 1)⁻¹) *ᵥ (1_n - M • μ) = 1_n`. -/
theorem shur_dual_mulVec_randsmapMultiplier {n M Q r : ℕ} {Φ_S : Matrix (Fin n) (Fin Q) ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ} {V : Matrix (Fin Q) (Fin r) ℝ}
    (hM : 0 < M) (hsvd : IsCompactSVD Φ_S U σ V)
    (hrange : ∃ w : Fin Q → ℝ, Φ_S *ᵥ w = onesVec n) {lam : ℝ} (hlam : 0 < lam) :
    ((Φ_S * Φ_Sᵀ) * (Φ_S * Φ_Sᵀ + lam • 1)⁻¹) *ᵥ
        (onesVec n - (M : ℝ) • randsmapMultiplier U σ M lam) =
      onesVec n := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  let Dlam : Matrix (Fin r) (Fin r) ℝ := diagonal fun i ↦ σ i ^ 2 + lam
  have hDlam_eq : diagonal (fun i ↦ σ i ^ 2) + lam • (1 : Matrix (Fin r) (Fin r) ℝ) = Dlam := by
    ext i j
    by_cases hij : i = j <;> simp [Dlam, hij]
  have hDlam_inv : Dlam⁻¹ = diagonal fun i ↦ (σ i ^ 2 + lam)⁻¹ := by
    refine inv_eq_right_inv ?_
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [(add_pos (sq_pos_of_pos (hsvd.pos_sv i)) hlam).ne']
    · simp [hij]
  have hK : Φ_S * Φ_Sᵀ = U * diagonal (fun i ↦ σ i ^ 2) * Uᵀ := by
    calc Φ_S * Φ_Sᵀ
        = (U * diagonal σ * Vᵀ) * (U * diagonal σ * Vᵀ)ᵀ :=
            congrArg₂ (fun A B ↦ A * Bᵀ) hsvd.eq_mul hsvd.eq_mul
      _ = U * diagonal σ * (Vᵀ * V) * (diagonal σ * Uᵀ) := by
            rw [transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose]
            simp only [Matrix.mul_assoc]
      _ = U * (diagonal σ * diagonal σ) * Uᵀ := by
            rw [hsvd.right_orth, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = U * diagonal (fun i ↦ σ i ^ 2) * Uᵀ := by
            rw [diagonal_mul_diagonal]
            simp_rw [sq]
  have hK_mul_U : (Φ_S * Φ_Sᵀ + lam • 1) * U = U * Dlam := by
    calc (Φ_S * Φ_Sᵀ + lam • 1) * U
        = U * diagonal (fun i ↦ σ i ^ 2) * (Uᵀ * U) + lam • U := by
            rw [Matrix.add_mul, hK, Matrix.mul_assoc, Matrix.mul_assoc,
              Matrix.smul_mul, Matrix.one_mul]
      _ = U * (diagonal (fun i ↦ σ i ^ 2) + lam • 1) := by
            rw [hsvd.left_orth, Matrix.mul_one, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
      _ = U * Dlam := by rw [hDlam_eq]
  have hinv_U : (Φ_S * Φ_Sᵀ + lam • 1)⁻¹ * U = U * Dlam⁻¹ := by
    have hdet : IsUnit (Φ_S * Φ_Sᵀ + lam • 1).det := by
      simpa [conjTranspose_eq_transpose_of_trivial] using
        (isUnit_iff_isUnit_det _).mp (isUnit_self_mul_conjTranspose_add_smul_one Φ_S hlam)
    calc (Φ_S * Φ_Sᵀ + lam • 1)⁻¹ * U
        = (Φ_S * Φ_Sᵀ + lam • 1)⁻¹ * (U * (Dlam * Dlam⁻¹)) := by
            rw [mul_nonsing_inv _ (by
              rw [det_diagonal]
              exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦
                (add_pos (sq_pos_of_pos (hsvd.pos_sv i)) hlam).ne')),
              Matrix.mul_one]
      _ = ((Φ_S * Φ_Sᵀ + lam • 1)⁻¹ * (U * Dlam)) * Dlam⁻¹ := by simp only [Matrix.mul_assoc]
      _ = ((Φ_S * Φ_Sᵀ + lam • 1)⁻¹ * ((Φ_S * Φ_Sᵀ + lam • 1) * U)) * Dlam⁻¹ := by rw [hK_mul_U]
      _ = U * Dlam⁻¹ := by
            rw [← Matrix.mul_assoc ((Φ_S * Φ_Sᵀ + lam • 1)⁻¹), nonsing_inv_mul _ hdet,
              Matrix.one_mul]
  have hrhs : onesVec n - (M : ℝ) • randsmapMultiplier U σ M lam =
      (U * (1 + lam • diagonal (fun i ↦ (σ i ^ 2)⁻¹)) * Uᵀ) *ᵥ onesVec n := by
    rw [randsmapMultiplier_def, smul_smul, mul_one_div_cancel hM_ne, one_smul, sub_mulVec,
      one_mulVec, sub_sub_cancel]
  have hprod :
      (Φ_S * Φ_Sᵀ) * (Φ_S * Φ_Sᵀ + lam • 1)⁻¹ *
        (U * (1 + lam • diagonal (fun i ↦ (σ i ^ 2)⁻¹)) * Uᵀ) = U * Uᵀ := by
    have hdiag_id : diagonal (fun i ↦ σ i ^ 2) * Dlam⁻¹ *
        (1 + lam • diagonal (fun i ↦ (σ i ^ 2)⁻¹)) = (1 : Matrix (Fin r) (Fin r) ℝ) := by
      rw [hDlam_inv]
      ext i j
      by_cases hij : i = j
      · subst hij
        have hpos : σ i ≠ 0 := (hsvd.pos_sv i).ne'
        have hden : σ i ^ 2 + lam ≠ 0 := (add_pos (sq_pos_of_pos (hsvd.pos_sv i)) hlam).ne'
        simp only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, diagonal_mul_diagonal,
          Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, diagonal_apply_eq, smul_eq_mul]
        field_simp [hpos, hden]
      · simp [diagonal_mul_diagonal, hij]
    calc (Φ_S * Φ_Sᵀ) * (Φ_S * Φ_Sᵀ + lam • 1)⁻¹ *
          (U * (1 + lam • diagonal (fun i ↦ (σ i ^ 2)⁻¹)) * Uᵀ)
        = (Φ_S * Φ_Sᵀ) * ((Φ_S * Φ_Sᵀ + lam • 1)⁻¹ * U) *
            (1 + lam • diagonal (fun i ↦ (σ i ^ 2)⁻¹)) * Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = (U * diagonal (fun i ↦ σ i ^ 2) * Uᵀ) * (U * Dlam⁻¹) *
            (1 + lam • diagonal (fun i ↦ (σ i ^ 2)⁻¹)) * Uᵀ := by rw [hinv_U, hK]
      _ = U * (diagonal (fun i ↦ σ i ^ 2) * (Uᵀ * U) * Dlam⁻¹ *
            (1 + lam • diagonal (fun i ↦ (σ i ^ 2)⁻¹))) * Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U * Uᵀ := by rw [hsvd.left_orth, Matrix.mul_one, hdiag_id, Matrix.mul_one]
  rw [hrhs, mulVec_mulVec, hprod]
  exact (hsvd.mul_transpose_mulVec_eq_self_iff (onesVec n)).mpr hrange

/-- Schur-complement representation of `randsmapCoeffs`: for `0 < lam` and
`IsCompactSVD Φ_S U σ V`,
`randsmapCoeffs U σ V X_S lam = Φ_S.tikhonovMatrix lam * (X_Sᵀ - μ 1_Mᵀ)`. -/
theorem randsmapCoeffs_eq_tikhonovMatrix_sub_multiplier {n M Q r : ℕ}
    {Φ_S : Matrix (Fin n) (Fin Q) ℝ} {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ}
    {V : Matrix (Fin Q) (Fin r) ℝ} (hsvd : IsCompactSVD Φ_S U σ V)
    (X_S : Matrix (Fin M) (Fin n) ℝ) {lam : ℝ} (hlam : 0 < lam) :
    randsmapCoeffs U σ V X_S lam =
      Φ_S.tikhonovMatrix lam *
        (X_Sᵀ - vecMulVec (randsmapMultiplier U σ M lam) (onesVec M)) := by
  rw [randsmapCoeffs_def, svd_tikhonov_filter_eq hsvd hlam, vecMulVec_randsmapMultiplier]

/-- Decomposition of `randsmapCoeffs` into unconstrained Tikhonov coefficients plus a rank-one
mass-correction term independent of the choice of compact SVD. -/
theorem randsmapCoeffs_eq_vanillaTikhonov_add {n M Q r : ℕ}
    {Φ_S : Matrix (Fin n) (Fin Q) ℝ} {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ}
    {V : Matrix (Fin Q) (Fin r) ℝ} (hsvd : IsCompactSVD Φ_S U σ V)
    (X_S : Matrix (Fin M) (Fin n) ℝ) {lam : ℝ} (hlam : 0 < lam) :
    randsmapCoeffs U σ V X_S lam =
      rfnnVanillaTikhonov Φ_S X_S lam +
        (1 / (M : ℝ)) •
          ((Φ_S.pinv - Φ_S.tikhonovMatrix lam) * vecMulVec (onesVec n) (onesVec M)) := by
  have hfilt : V * (diagonal σ ^ 2 + lam • 1)⁻¹ * diagonal σ * Uᵀ =
      V * diagonal (fun i ↦ σ i / (σ i ^ 2 + lam)) * Uᵀ := by
    rw [svd_tikhonov_filter_eq hsvd hlam, hsvd.tikhonovMatrix_eq hlam]
  have hUcorr : Uᵀ * (1 - U * (1 + lam • diagonal (fun i ↦ (σ i ^ 2)⁻¹)) * Uᵀ) =
      -(lam • diagonal (fun i ↦ (σ i ^ 2)⁻¹)) * Uᵀ := by
    calc Uᵀ * (1 - U * (1 + lam • diagonal (fun i ↦ (σ i ^ 2)⁻¹)) * Uᵀ)
        = Uᵀ - (Uᵀ * U) * (1 + lam • diagonal (fun i ↦ (σ i ^ 2)⁻¹)) * Uᵀ := by
            rw [Matrix.mul_sub, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (1 - (1 + lam • diagonal (fun i ↦ (σ i ^ 2)⁻¹))) * Uᵀ := by
            rw [hsvd.left_orth, Matrix.one_mul, Matrix.sub_mul, Matrix.one_mul]
      _ = -(lam • diagonal (fun i ↦ (σ i ^ 2)⁻¹)) * Uᵀ := by
            rw [sub_add_cancel_left]
  have hdiag_diff : diagonal (fun i ↦ σ i / (σ i ^ 2 + lam)) *
      (lam • diagonal (fun i ↦ (σ i ^ 2)⁻¹)) =
      diagonal (fun i ↦ (σ i)⁻¹) - diagonal (fun i ↦ σ i / (σ i ^ 2 + lam)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have hpos : (σ i) ≠ 0 := (hsvd.pos_sv i).ne'
      have hden : σ i ^ 2 + lam ≠ 0 := (add_pos (sq_pos_of_pos (hsvd.pos_sv i)) hlam).ne'
      simp only [Matrix.mul_smul, diagonal_mul_diagonal, Matrix.smul_apply, Matrix.sub_apply,
        diagonal_apply_eq, smul_eq_mul]
      field_simp [hpos, hden]
      ring
    · simp [hij]
  have hcorr :
      (V * (diagonal σ ^ 2 + lam • 1)⁻¹ * diagonal σ * Uᵀ) *
        (1 - U * (1 + lam • diagonal (fun i ↦ (σ i ^ 2)⁻¹)) * Uᵀ) =
      -(Φ_S.pinv - Φ_S.tikhonovMatrix lam) := by
    calc (V * (diagonal σ ^ 2 + lam • 1)⁻¹ * diagonal σ * Uᵀ) *
          (1 - U * (1 + lam • diagonal (fun i ↦ (σ i ^ 2)⁻¹)) * Uᵀ)
        = V * diagonal (fun i ↦ σ i / (σ i ^ 2 + lam)) *
            (Uᵀ * (1 - U * (1 + lam • diagonal (fun i ↦ (σ i ^ 2)⁻¹)) * Uᵀ)) := by
            rw [hfilt]; simp only [Matrix.mul_assoc]
      _ = -(V * (diagonal (fun i ↦ σ i / (σ i ^ 2 + lam)) *
            (lam • diagonal (fun i ↦ (σ i ^ 2)⁻¹))) * Uᵀ) := by
            rw [hUcorr]; simp only [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg]
      _ = -(V * diagonal (fun i ↦ (σ i)⁻¹) * Uᵀ -
            V * diagonal (fun i ↦ σ i / (σ i ^ 2 + lam)) * Uᵀ) := by
            rw [hdiag_diff, Matrix.mul_sub, Matrix.sub_mul]
      _ = -(Φ_S.pinv - Φ_S.tikhonovMatrix lam) := by
            rw [hsvd.pinv_eq, hsvd.tikhonovMatrix_eq hlam]
  rw [randsmapCoeffs_def, Matrix.mul_sub, Matrix.mul_smul,
    ← Matrix.mul_assoc _ _ (vecMulVec (onesVec n) (onesVec M)), hcorr,
    svd_tikhonov_filter_eq hsvd hlam, rfnnVanillaTikhonov_eq_tikhonovMatrix_mul,
    Matrix.neg_mul, smul_neg, sub_neg_eq_add]

/-- For `0 < lam`, `randsmapCoeffs` is independent of the choice of compact orthonormal SVD of
`Φ_S`. -/
theorem randsmapCoeffs_congr_svd {n M Q r₁ r₂ : ℕ} {Φ_S : Matrix (Fin n) (Fin Q) ℝ}
    {U₁ : Matrix (Fin n) (Fin r₁) ℝ} {σ₁ : Fin r₁ → ℝ} {V₁ : Matrix (Fin Q) (Fin r₁) ℝ}
    {U₂ : Matrix (Fin n) (Fin r₂) ℝ} {σ₂ : Fin r₂ → ℝ} {V₂ : Matrix (Fin Q) (Fin r₂) ℝ}
    (hsvd₁ : IsCompactSVD Φ_S U₁ σ₁ V₁) (hsvd₂ : IsCompactSVD Φ_S U₂ σ₂ V₂)
    (X_S : Matrix (Fin M) (Fin n) ℝ) {lam : ℝ} (hlam : 0 < lam) :
    randsmapCoeffs U₁ σ₁ V₁ X_S lam = randsmapCoeffs U₂ σ₂ V₂ X_S lam := by
  rw [randsmapCoeffs_eq_vanillaTikhonov_add hsvd₁ X_S hlam,
    randsmapCoeffs_eq_vanillaTikhonov_add hsvd₂ X_S hlam]

private lemma vecMulVec_onesVec_mulVec_onesVec {n M : ℕ} :
    vecMulVec (onesVec n) (onesVec M) *ᵥ onesVec M = (M : ℝ) • onesVec n := by
  ext i
  simp [mulVec, dotProduct, vecMulVec_apply]

/-- For `0 < M`, `0 < lam`, mass-preserving training data `X_S`, and `IsCompactSVD Φ_S U σ V`,
`randsmapCoeffs U σ V X_S lam *ᵥ onesVec M` collapses to `Φ_S.pinv *ᵥ onesVec n` independently of
`lam`. -/
theorem randsmapCoeffs_mulVec_onesVec {n M Q r : ℕ} {Φ_S : Matrix (Fin n) (Fin Q) ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ} {V : Matrix (Fin Q) (Fin r) ℝ}
    (hM : 0 < M) (hsvd : IsCompactSVD Φ_S U σ V) {X_S : Matrix (Fin M) (Fin n) ℝ}
    (hX : IsMassPreserving X_S) {lam : ℝ} (hlam : 0 < lam) :
    randsmapCoeffs U σ V X_S lam *ᵥ onesVec M = Φ_S.pinv *ᵥ onesVec n := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [randsmapCoeffs_eq_vanillaTikhonov_add hsvd X_S hlam, add_mulVec, smul_mulVec,
    rfnnVanillaTikhonov_eq_tikhonovMatrix_mul, ← mulVec_mulVec, hX.transpose_mulVec,
    ← mulVec_mulVec, vecMulVec_onesVec_mulVec_onesVec, mulVec_smul, smul_smul,
    one_div_mul_cancel hM_ne, one_smul, sub_mulVec, add_sub_cancel]

/-- **KKT satisfaction of the RANDSMAP closed-form solution.** Whenever `0 < M`, `0 < lam`, `X_S`
is mass-preserving, `IsCompactSVD Φ_S U σ V`, and `onesVec n` lies in the column space of `Φ_S`,
the pair `(randsmapCoeffs U σ V X_S lam, randsmapMultiplier U σ M lam)` solves `IsRandsmapKKTSol`.
-/
theorem isRandsmapKKTSol_randsmapCoeffs {n M Q r : ℕ} {Φ_S : Matrix (Fin n) (Fin Q) ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ} {V : Matrix (Fin Q) (Fin r) ℝ}
    (hM : 0 < M) (hsvd : IsCompactSVD Φ_S U σ V) {X_S : Matrix (Fin M) (Fin n) ℝ}
    (hX : IsMassPreserving X_S) (hrange : ∃ w : Fin Q → ℝ, Φ_S *ᵥ w = onesVec n)
    {lam : ℝ} (hlam : 0 < lam) :
    IsRandsmapKKTSol Φ_S X_S lam (randsmapCoeffs U σ V X_S lam)
      (randsmapMultiplier U σ M lam) := by
  refine ⟨?_, ?_⟩
  · have hdet : IsUnit (Φ_Sᵀ * Φ_S + lam • 1).det := by
      simpa [conjTranspose_eq_transpose_of_trivial] using
        (isUnit_iff_isUnit_det _).mp (isUnit_conjTranspose_mul_self_add_smul_one Φ_S hlam)
    have hmul_tikh : (Φ_Sᵀ * Φ_S + lam • 1) * Φ_S.tikhonovMatrix lam = Φ_Sᵀ := by
      rw [tikhonovMatrix_def, conjTranspose_eq_transpose_of_trivial]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
      rw [← Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.one_mul]
    rw [randsmapCoeffs_eq_tikhonovMatrix_sub_multiplier hsvd X_S hlam,
      ← Matrix.mul_assoc, hmul_tikh, Matrix.mul_sub, sub_add_cancel]
  · rw [← mulVec_mulVec, randsmapCoeffs_mulVec_onesVec hM hsvd hX hlam, mulVec_mulVec,
      ← hsvd.mul_transpose_eq_mul_pinv]
    exact (hsvd.mul_transpose_mulVec_eq_self_iff (onesVec n)).mpr hrange

/-- Specialization of `isRandsmapKKTSol_randsmapCoeffs` to any bias-augmented feature matrix
`rfnnFeatureMatrix ΦTilde`. -/
theorem isRandsmapKKTSol_randsmapCoeffs_rfnnFeatureMatrix {n M P r : ℕ}
    (ΦTilde : Matrix (Fin n) (Fin P) ℝ) {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ}
    {V : Matrix (Fin (P + 1)) (Fin r) ℝ} (hM : 0 < M)
    (hsvd : IsCompactSVD (rfnnFeatureMatrix ΦTilde) U σ V) {X_S : Matrix (Fin M) (Fin n) ℝ}
    (hX : IsMassPreserving X_S) {lam : ℝ} (hlam : 0 < lam) :
    IsRandsmapKKTSol (rfnnFeatureMatrix ΦTilde) X_S lam (randsmapCoeffs U σ V X_S lam)
      (randsmapMultiplier U σ M lam) :=
  isRandsmapKKTSol_randsmapCoeffs hM hsvd hX (onesVec_mem_colRange_rfnnFeatureMatrix ΦTilde) hlam

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_inner_mul_right {m n l : ℕ} (A : Matrix (Fin m) (Fin l) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin n) (Fin l) ℝ) :
    ⟪A, B * C⟫_ℝ = ⟪Bᵀ * A, C⟫_ℝ := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial,
    transpose_mul, transpose_transpose, Matrix.mul_assoc]

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_inner_vecMulVec_onesVec {n M : ℕ} (μ : Fin n → ℝ)
    (B : Matrix (Fin n) (Fin M) ℝ) :
    ⟪vecMulVec μ (onesVec M), B⟫_ℝ = μ ⬝ᵥ (B *ᵥ onesVec M) := by
  rw [frobenius_real_inner_eq_sum_mul]
  simp [dotProduct, mulVec, vecMulVec_apply, Finset.mul_sum]

open scoped Matrix.Norms.Frobenius in
/-- **Exact constrained quadratic excess identity.** If `(A_star, μ)` solves `IsRandsmapKKTSol`,
then every mass-feasible matrix `A` satisfying `(Φ_S * A) *ᵥ onesVec M = onesVec n` satisfies
`rfnnObjective Φ_S X_S lam A - rfnnObjective Φ_S X_S lam A_star =
  ‖Φ_S * (A - A_star)‖_F ^ 2 + lam * ‖A - A_star‖_F ^ 2`. -/
theorem rfnnObjective_sub_of_isRandsmapKKTSol {n M P : ℕ}
    {Φ_S : Matrix (Fin n) (Fin (P + 1)) ℝ} {X_S : Matrix (Fin M) (Fin n) ℝ} {lam : ℝ}
    {A_star : Matrix (Fin (P + 1)) (Fin M) ℝ} {μ : Fin n → ℝ}
    (hkkt : IsRandsmapKKTSol Φ_S X_S lam A_star μ)
    {A : Matrix (Fin (P + 1)) (Fin M) ℝ} (hfeas : (Φ_S * A) *ᵥ onesVec M = onesVec n) :
    rfnnObjective Φ_S X_S lam A - rfnnObjective Φ_S X_S lam A_star =
      ‖Φ_S * (A - A_star)‖ ^ 2 + lam * ‖A - A_star‖ ^ 2 := by
  set D := A - A_star
  have hA : A = A_star + D := (add_sub_cancel A_star A).symm
  have hD_null : (Φ_S * D) *ᵥ onesVec M = 0 := by
    rw [Matrix.mul_sub, sub_mulVec, hfeas, hkkt.feasibility, sub_self]
  have hstat : (Φ_Sᵀ * Φ_S + lam • 1) * A_star - Φ_Sᵀ * X_Sᵀ =
      -(Φ_Sᵀ * vecMulVec μ (onesVec M)) := by
    have h1 := hkkt.stationarity
    calc (Φ_Sᵀ * Φ_S + lam • 1) * A_star - Φ_Sᵀ * X_Sᵀ
        = (Φ_Sᵀ * Φ_S + lam • 1) * A_star -
            ((Φ_Sᵀ * Φ_S + lam • 1) * A_star + Φ_Sᵀ * vecMulVec μ (onesVec M)) := by rw [h1]
      _ = -(Φ_Sᵀ * vecMulVec μ (onesVec M)) := sub_add_cancel_left _ _
  have hcross : lam * ⟪A_star, D⟫_ℝ - ⟪X_Sᵀ - Φ_S * A_star, Φ_S * D⟫_ℝ = 0 := by
    rw [frobenius_inner_mul_right, Matrix.mul_sub]
    have hlin : lam * ⟪A_star, D⟫_ℝ - ⟪Φ_Sᵀ * X_Sᵀ - Φ_Sᵀ * (Φ_S * A_star), D⟫_ℝ =
        ⟪(Φ_Sᵀ * Φ_S + lam • 1) * A_star - Φ_Sᵀ * X_Sᵀ, D⟫_ℝ := by
      have hsmul : ⟪(lam • (1 : Matrix (Fin (P + 1)) (Fin (P + 1)) ℝ)) * A_star, D⟫_ℝ =
          lam * ⟪A_star, D⟫_ℝ := by
        rw [Matrix.smul_mul, Matrix.one_mul, frobenius_inner_smul_left, RCLike.conj_to_real]
      rw [Matrix.add_mul, ← Matrix.mul_assoc Φ_Sᵀ Φ_S A_star, inner_sub_left, inner_sub_left,
        inner_add_left, hsmul]
      ring
    rw [hlin, hstat, inner_neg_left, ← frobenius_inner_mul_right,
      frobenius_inner_vecMulVec_onesVec, hD_null, dotProduct_zero, neg_zero]
  have hsq1 : ‖X_Sᵀ - Φ_S * A‖ ^ 2 =
      ‖X_Sᵀ - Φ_S * A_star‖ ^ 2 - 2 * ⟪X_Sᵀ - Φ_S * A_star, Φ_S * D⟫_ℝ + ‖Φ_S * D‖ ^ 2 := by
    have hsplit : X_Sᵀ - Φ_S * A = (X_Sᵀ - Φ_S * A_star) - Φ_S * D := by
      rw [hA, Matrix.mul_add, sub_add_eq_sub_sub]
    rw [hsplit, norm_sub_sq_real]
  have hsq2 : ‖A‖ ^ 2 = ‖A_star‖ ^ 2 + 2 * ⟪A_star, D⟫_ℝ + ‖D‖ ^ 2 := by
    conv_lhs => rw [hA]
    exact norm_add_sq_real A_star D
  rw [rfnnObjective_def, rfnnObjective_def, hsq1, hsq2]
  linarith

/-- **Constrained variational optimality of RANDSMAP.** For `0 < M`, `0 < lam`, mass-preserving
`X_S`, `IsCompactSVD Φ_S U σ V`, and `∃ w, Φ_S *ᵥ w = onesVec n`, `randsmapCoeffs U σ V X_S lam`
globally minimizes `rfnnObjective Φ_S X_S lam` over all mass-feasible matrices
`{A | (Φ_S * A) *ᵥ onesVec M = onesVec n}`. -/
theorem isLeast_randsmapObjective {n M P r : ℕ} {Φ_S : Matrix (Fin n) (Fin (P + 1)) ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ} {V : Matrix (Fin (P + 1)) (Fin r) ℝ}
    (hM : 0 < M) (hsvd : IsCompactSVD Φ_S U σ V) {X_S : Matrix (Fin M) (Fin n) ℝ}
    (hX : IsMassPreserving X_S) (hrange : ∃ w : Fin (P + 1) → ℝ, Φ_S *ᵥ w = onesVec n)
    {lam : ℝ} (hlam : 0 < lam) :
    IsLeast (rfnnObjective Φ_S X_S lam '' {A | (Φ_S * A) *ᵥ onesVec M = onesVec n})
      (rfnnObjective Φ_S X_S lam (randsmapCoeffs U σ V X_S lam)) := by
  have hkkt := isRandsmapKKTSol_randsmapCoeffs hM hsvd hX hrange hlam
  refine ⟨⟨randsmapCoeffs U σ V X_S lam, hkkt.feasibility, rfl⟩, ?_⟩
  rintro _ ⟨A, hfeas, rfl⟩
  open scoped Matrix.Norms.Frobenius in
  have hex := rfnnObjective_sub_of_isRandsmapKKTSol hkkt hfeas
  open scoped Matrix.Norms.Frobenius in
  have hnn : 0 ≤ ‖Φ_S * (A - randsmapCoeffs U σ V X_S lam)‖ ^ 2 +
      lam * ‖A - randsmapCoeffs U σ V X_S lam‖ ^ 2 := by positivity
  linarith

/-- **Unique constrained minimization of RANDSMAP.** Among mass-feasible coefficient matrices `A`
satisfying `(Φ_S * A) *ᵥ onesVec M = onesVec n`, equality of `rfnnObjective Φ_S X_S lam` with
`randsmapCoeffs U σ V X_S lam` holds if and only if `A = randsmapCoeffs U σ V X_S lam`. -/
theorem randsmapObjective_eq_iff {n M P r : ℕ} {Φ_S : Matrix (Fin n) (Fin (P + 1)) ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ} {V : Matrix (Fin (P + 1)) (Fin r) ℝ}
    (hM : 0 < M) (hsvd : IsCompactSVD Φ_S U σ V) {X_S : Matrix (Fin M) (Fin n) ℝ}
    (hX : IsMassPreserving X_S) (hrange : ∃ w : Fin (P + 1) → ℝ, Φ_S *ᵥ w = onesVec n)
    {lam : ℝ} (hlam : 0 < lam) {A : Matrix (Fin (P + 1)) (Fin M) ℝ}
    (hfeas : (Φ_S * A) *ᵥ onesVec M = onesVec n) :
    rfnnObjective Φ_S X_S lam A = rfnnObjective Φ_S X_S lam (randsmapCoeffs U σ V X_S lam) ↔
      A = randsmapCoeffs U σ V X_S lam := by
  refine ⟨fun heq ↦ ?_, fun h ↦ congrArg (rfnnObjective Φ_S X_S lam) h⟩
  open scoped Matrix.Norms.Frobenius in
  have hex := rfnnObjective_sub_of_isRandsmapKKTSol
    (isRandsmapKKTSol_randsmapCoeffs hM hsvd hX hrange hlam) hfeas
  rw [heq, sub_self] at hex
  open scoped Matrix.Norms.Frobenius in
  have h1 : 0 ≤ ‖Φ_S * (A - randsmapCoeffs U σ V X_S lam)‖ ^ 2 := sq_nonneg _
  open scoped Matrix.Norms.Frobenius in
  have h2 : 0 ≤ ‖A - randsmapCoeffs U σ V X_S lam‖ ^ 2 := sq_nonneg _
  open scoped Matrix.Norms.Frobenius in
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith)))

/-- **In-sample mass preservation of RANDSMAP (`λ > 0`).** Whenever `0 < M`, `0 < lam`, `X_S` is
mass-preserving, `IsCompactSVD Φ_S U σ V`, and `onesVec n` belongs to the column space of `Φ_S`,
the reconstructed training fields `randsmapRecon (randsmapCoeffs U σ V X_S lam) Φ_S` preserve mass.
-/
theorem isMassPreserving_randsmapRecon {n M Q r : ℕ} {Φ_S : Matrix (Fin n) (Fin Q) ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ} {V : Matrix (Fin Q) (Fin r) ℝ}
    (hM : 0 < M) (hsvd : IsCompactSVD Φ_S U σ V) {X_S : Matrix (Fin M) (Fin n) ℝ}
    (hX : IsMassPreserving X_S) (hrange : ∃ w : Fin Q → ℝ, Φ_S *ᵥ w = onesVec n)
    {lam : ℝ} (hlam : 0 < lam) :
    IsMassPreserving (randsmapRecon (randsmapCoeffs U σ V X_S lam) Φ_S) :=
  isMassPreserving_randsmapRecon_iff.mpr
    (isRandsmapKKTSol_randsmapCoeffs hM hsvd hX hrange hlam).feasibility

/-- Bias-augmented specialization of `isMassPreserving_randsmapRecon`: for
`Φ_S = rfnnFeatureMatrix ΦTilde`, in-sample mass preservation holds without any rank assumption. -/
theorem isMassPreserving_randsmapRecon_rfnnFeatureMatrix {n M P r : ℕ}
    (ΦTilde : Matrix (Fin n) (Fin P) ℝ) {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ}
    {V : Matrix (Fin (P + 1)) (Fin r) ℝ} (hM : 0 < M)
    (hsvd : IsCompactSVD (rfnnFeatureMatrix ΦTilde) U σ V) {X_S : Matrix (Fin M) (Fin n) ℝ}
    (hX : IsMassPreserving X_S) {lam : ℝ} (hlam : 0 < lam) :
    IsMassPreserving (randsmapRecon (randsmapCoeffs U σ V X_S lam) (rfnnFeatureMatrix ΦTilde)) :=
  isMassPreserving_randsmapRecon hM hsvd hX (onesVec_mem_colRange_rfnnFeatureMatrix ΦTilde) hlam

/-- **In-sample mass preservation in the vanishing-regularization limit (`λ = 0`).** Whenever `X_S`
is mass-preserving and `onesVec n` lies in the column space of `Φ_S`, the Moore–Penrose
pseudoinverse decoder `randsmapRecon (Φ_S.pinv * X_Sᵀ) Φ_S` is mass-preserving. -/
theorem isMassPreserving_randsmapRecon_pinv {n M Q : ℕ} {Φ_S : Matrix (Fin n) (Fin Q) ℝ}
    {X_S : Matrix (Fin M) (Fin n) ℝ} (hX : IsMassPreserving X_S)
    (hrange : ∃ w : Fin Q → ℝ, Φ_S *ᵥ w = onesVec n) :
    IsMassPreserving (randsmapRecon (Φ_S.pinv * X_Sᵀ) Φ_S) := by
  obtain ⟨U, σ, V, hsvd⟩ := exists_isCompactSVD Φ_S
  rw [isMassPreserving_randsmapRecon_iff, ← mulVec_mulVec, ← mulVec_mulVec, hX.transpose_mulVec,
    mulVec_mulVec, ← hsvd.mul_transpose_eq_mul_pinv]
  exact (hsvd.mul_transpose_mulVec_eq_self_iff (onesVec n)).mpr hrange

/-- Bias-augmented specialization of `isMassPreserving_randsmapRecon_pinv` for
`Φ_S = rfnnFeatureMatrix ΦTilde`. -/
theorem isMassPreserving_randsmapRecon_pinv_rfnnFeatureMatrix {n M P : ℕ}
    (ΦTilde : Matrix (Fin n) (Fin P) ℝ) {X_S : Matrix (Fin M) (Fin n) ℝ}
    (hX : IsMassPreserving X_S) :
    IsMassPreserving
      (randsmapRecon ((rfnnFeatureMatrix ΦTilde).pinv * X_Sᵀ) (rfnnFeatureMatrix ΦTilde)) :=
  isMassPreserving_randsmapRecon_pinv hX (onesVec_mem_colRange_rfnnFeatureMatrix ΦTilde)

/-- **Unconditional vanishing-regularization limit.** For any `IsCompactSVD Φ_S U σ V` and any
matrix `X_S`, as `lam → 0⁺`, `randsmapCoeffs U σ V X_S lam` converges to the Moore–Penrose
pseudoinverse solution `Φ_S.pinv * X_Sᵀ`. -/
theorem tendsto_randsmapCoeffs_zero {n M Q r : ℕ} {Φ_S : Matrix (Fin n) (Fin Q) ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ} {V : Matrix (Fin Q) (Fin r) ℝ}
    (hsvd : IsCompactSVD Φ_S U σ V) (X_S : Matrix (Fin M) (Fin n) ℝ) :
    Tendsto (fun lam : ℝ ↦ randsmapCoeffs U σ V X_S lam) (𝓝[>] 0)
      (𝓝 (Φ_S.pinv * X_Sᵀ)) := by
  have hev : ∀ᶠ lam : ℝ in 𝓝[>] 0,
      rfnnVanillaTikhonov Φ_S X_S lam +
        (1 / (M : ℝ)) •
          ((Φ_S.pinv - Φ_S.tikhonovMatrix lam) * vecMulVec (onesVec n) (onesVec M)) =
        randsmapCoeffs U σ V X_S lam :=
    eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun lam hlam ↦
      (randsmapCoeffs_eq_vanillaTikhonov_add hsvd X_S (Set.mem_Ioi.mp hlam)).symm
  have h1 : Tendsto (fun lam : ℝ ↦ rfnnVanillaTikhonov Φ_S X_S lam) (𝓝[>] 0)
      (𝓝 (Φ_S.pinv * X_Sᵀ)) := tendsto_rfnnVanillaTikhonov_zero Φ_S X_S
  have hdiff : Tendsto (fun lam : ℝ ↦ Φ_S.pinv - Φ_S.tikhonovMatrix lam) (𝓝[>] 0) (𝓝 0) := by
    simpa only [sub_self] using
      (tendsto_const_nhds (x := Φ_S.pinv)).sub (tendsto_tikhonovMatrix_nhdsWithin_zero Φ_S)
  have h2 : Tendsto (fun lam : ℝ ↦ (1 / (M : ℝ)) •
      ((Φ_S.pinv - Φ_S.tikhonovMatrix lam) * vecMulVec (onesVec n) (onesVec M)))
      (𝓝[>] 0) (𝓝 0) := by
    have hmul : Continuous fun B : Matrix (Fin Q) (Fin n) ℝ ↦
        (1 / (M : ℝ)) • (B * vecMulVec (onesVec n) (onesVec M)) :=
      (continuous_const (y := (1 / (M : ℝ)))).smul
        (continuous_id.matrix_mul (continuous_const (y := vecMulVec (onesVec n) (onesVec M))))
    simpa only [Function.comp_def, Matrix.zero_mul, smul_zero] using
      hmul.continuousAt.tendsto.comp hdiff
  simpa only [add_zero] using (h1.add h2).congr' hev

/-- Exact entrywise difference between `randsmapCoeffs` and unconstrained `rfnnVanillaTikhonov` for
`0 < lam`, decaying at rate `1 / M` in every column. -/
theorem randsmapCoeffs_sub_rfnnVanillaTikhonov {n M Q r : ℕ} {Φ_S : Matrix (Fin n) (Fin Q) ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ} {V : Matrix (Fin Q) (Fin r) ℝ}
    (hsvd : IsCompactSVD Φ_S U σ V) (X_S : Matrix (Fin M) (Fin n) ℝ) {lam : ℝ} (hlam : 0 < lam) :
    randsmapCoeffs U σ V X_S lam - rfnnVanillaTikhonov Φ_S X_S lam =
      (1 / (M : ℝ)) •
        ((Φ_S.pinv - Φ_S.tikhonovMatrix lam) * vecMulVec (onesVec n) (onesVec M)) := by
  rw [randsmapCoeffs_eq_vanillaTikhonov_add hsvd X_S hlam, add_sub_cancel_left]

open scoped Matrix.Norms.Frobenius in
/-- Exact squared Frobenius discrepancy between `randsmapCoeffs` and `rfnnVanillaTikhonov`:
`‖randsmapCoeffs U σ V X_S lam - rfnnVanillaTikhonov Φ_S X_S lam‖_F ^ 2 =
  (∑ k, ((Φ_S.pinv - Φ_S.tikhonovMatrix lam) *ᵥ onesVec n) k ^ 2) / M`. -/
theorem frobenius_norm_randsmapCoeffs_sub_rfnnVanillaTikhonov_sq {n M Q r : ℕ}
    {Φ_S : Matrix (Fin n) (Fin Q) ℝ} {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ}
    {V : Matrix (Fin Q) (Fin r) ℝ} (hsvd : IsCompactSVD Φ_S U σ V)
    (X_S : Matrix (Fin M) (Fin n) ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ‖randsmapCoeffs U σ V X_S lam - rfnnVanillaTikhonov Φ_S X_S lam‖ ^ 2 =
      (∑ k : Fin Q, ((Φ_S.pinv - Φ_S.tikhonovMatrix lam) *ᵥ onesVec n) k ^ 2) / (M : ℝ) := by
  let w : Fin Q → ℝ := (Φ_S.pinv - Φ_S.tikhonovMatrix lam) *ᵥ onesVec n
  have hentry : ∀ (k : Fin Q) (j : Fin M),
      (randsmapCoeffs U σ V X_S lam - rfnnVanillaTikhonov Φ_S X_S lam) k j =
        (1 / (M : ℝ)) * w k := fun k j ↦ by
    rw [randsmapCoeffs_sub_rfnnVanillaTikhonov hsvd X_S hlam]
    simp [w, Matrix.mul_apply, mulVec, dotProduct, vecMulVec_apply]
  rw [norm_sq_eq_re_inner (𝕜 := ℝ), frobenius_real_inner_eq_sum_mul, RCLike.re_to_real]
  calc ∑ k : Fin Q, ∑ j : Fin M,
        (randsmapCoeffs U σ V X_S lam - rfnnVanillaTikhonov Φ_S X_S lam) k j *
          (randsmapCoeffs U σ V X_S lam - rfnnVanillaTikhonov Φ_S X_S lam) k j
      = ∑ k : Fin Q, (M : ℝ) * ((1 / (M : ℝ)) ^ 2 * w k ^ 2) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hconst : ∑ _j : Fin M, ((1 / (M : ℝ)) * w k) * ((1 / (M : ℝ)) * w k) =
              (M : ℝ) * (((1 / (M : ℝ)) * w k) * ((1 / (M : ℝ)) * w k)) := by
            simp
          simpa only [hentry k] using hconst.trans (by ring)
    _ = ((M : ℝ) * (1 / (M : ℝ)) ^ 2) * ∑ k : Fin Q, w k ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (∑ k : Fin Q, w k ^ 2) / (M : ℝ) := by
          rcases eq_or_ne M 0 with rfl | hM
          · simp
          · have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
            field_simp [hMr]

open scoped Matrix.Norms.Frobenius in
/-- **Large-`M` limit of RANDSMAP.** For `0 < lam` and `IsCompactSVD Φ_S U σ V`, as the ambient
spatial dimension `M → ∞`, the Frobenius norm of
`randsmapCoeffs U σ V (X_S M) lam - rfnnVanillaTikhonov Φ_S (X_S M) lam` converges to `0` at rate
`O(M^{-1/2})` uniformly over any sequence of data matrices `X_S`. -/
theorem tendsto_frobenius_norm_randsmapCoeffs_sub_rfnnVanillaTikhonov {n Q r : ℕ}
    {Φ_S : Matrix (Fin n) (Fin Q) ℝ} {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ}
    {V : Matrix (Fin Q) (Fin r) ℝ} (hsvd : IsCompactSVD Φ_S U σ V)
    (X_S : ∀ M : ℕ, Matrix (Fin M) (Fin n) ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun M : ℕ ↦ ‖randsmapCoeffs U σ V (X_S M) lam - rfnnVanillaTikhonov Φ_S (X_S M) lam‖)
      atTop (𝓝 0) := by
  let C : ℝ := ∑ k : Fin Q, ((Φ_S.pinv - Φ_S.tikhonovMatrix lam) *ᵥ onesVec n) k ^ 2
  have hnorm_eq : ∀ M : ℕ,
      ‖randsmapCoeffs U σ V (X_S M) lam - rfnnVanillaTikhonov Φ_S (X_S M) lam‖ =
        Real.sqrt (C / (M : ℝ)) := fun M ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _),
      frobenius_norm_randsmapCoeffs_sub_rfnnVanillaTikhonov_sq hsvd (X_S M) hlam]
  simp_rw [hnorm_eq]
  have hdiv : Tendsto (fun M : ℕ ↦ C / (M : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hdiv

end KKTAndSchur

/-! ## Section 3: Out-of-Sample Mass Preservation and Sharpness -/

section OutOfSampleConservation

/-- **Minimum-norm bias collapse.** When `onesVec n` does not belong to the column space of the
bias-free feature block `ΦTilde`, the minimum-norm preimage `(rfnnFeatureMatrix ΦTilde).pinv *ᵥ 1_n`
collapses identically to `randsmapBiasVec P`. -/
theorem pinv_rfnnFeatureMatrix_mulVec_onesVec_eq_randsmapBiasVec {n P : ℕ}
    {ΦTilde : Matrix (Fin n) (Fin P) ℝ}
    (hnot : ¬ ∃ v : Fin P → ℝ, ΦTilde *ᵥ v = onesVec n) :
    (rfnnFeatureMatrix ΦTilde).pinv *ᵥ onesVec n = randsmapBiasVec P := by
  let Φ_S := rfnnFeatureMatrix ΦTilde
  let w : Fin (P + 1) → ℝ := Φ_S.pinv *ᵥ onesVec n
  have hbias_eq : Φ_S.toEuclideanLin (WithLp.toLp 2 (randsmapBiasVec P)) = onesEuclid n := by
    ext i
    have hi := congrFun (rfnnFeatureMatrix_mulVec_randsmapBiasVec ΦTilde) i
    simpa only [Φ_S, toEuclideanLin, toLpLin_apply, WithLp.ofLp_toLp, onesEuclid_apply,
      onesVec_apply] using hi
  have hbias_ls : Φ_S.IsLeastSquaresSol (onesEuclid n) (WithLp.toLp 2 (randsmapBiasVec P)) :=
    isLeastSquaresSol_of_toEuclideanLin_eq hbias_eq
  have hw_euclid : Φ_S.pinv.toEuclideanLin (onesEuclid n) = WithLp.toLp 2 w := by
    ext j; simp [w, toLpLin_apply, ofLp_onesEuclid]
  have hnorm_le : ‖WithLp.toLp 2 w‖ ≤ 1 := by
    calc ‖WithLp.toLp 2 w‖
        = ‖Φ_S.pinv.toEuclideanLin (onesEuclid n)‖ := by rw [hw_euclid]
      _ ≤ ‖WithLp.toLp 2 (randsmapBiasVec P)‖ := norm_pinv_toEuclideanLin_le hbias_ls
      _ = 1 := norm_toLp_randsmapBiasVec P
  have hsum_le : w 0 ^ 2 + ∑ k : Fin P, w k.succ ^ 2 ≤ 1 := by
    have hsq : ‖WithLp.toLp 2 w‖ ^ 2 ≤ 1 ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  have hΦw : Φ_S *ᵥ w = onesVec n := by
    obtain ⟨U, σ, V, hsvd⟩ := exists_isCompactSVD Φ_S
    have hw_mul : Φ_S *ᵥ w = (Φ_S * Φ_S.pinv) *ᵥ onesVec n := by
      dsimp [w]; rw [mulVec_mulVec]
    rw [hw_mul, ← hsvd.mul_transpose_eq_mul_pinv]
    exact (hsvd.mul_transpose_mulVec_eq_self_iff (onesVec n)).mpr
      (onesVec_mem_colRange_rfnnFeatureMatrix ΦTilde)
  have hdecomp : w 0 • onesVec n + ΦTilde *ᵥ (fun k ↦ w k.succ) = onesVec n := by
    simpa only [Φ_S, rfnnFeatureMatrix_mulVec] using hΦw
  have hw0 : w 0 = 1 := by
    by_contra hne
    have h1 : (1 - w 0) ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have htail : ΦTilde *ᵥ (fun k ↦ w k.succ) = (1 - w 0) • onesVec n := by
      ext i
      have hi := congrFun hdecomp i
      simp only [Pi.add_apply, Pi.smul_apply, onesVec_apply, smul_eq_mul] at hi ⊢
      linarith
    exact hnot ⟨(1 - w 0)⁻¹ • fun k ↦ w k.succ, by
      rw [mulVec_smul, htail, smul_smul, inv_mul_cancel₀ h1, one_smul]⟩
  have htail_zero : ∀ k : Fin P, w k.succ = 0 := by
    have hsum_zero : ∑ k : Fin P, w k.succ ^ 2 ≤ 0 := by
      rw [hw0, one_pow] at hsum_le; linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (w k.succ)).mp
      (le_antisymm hsum_zero (Finset.sum_nonneg fun k _ ↦ sq_nonneg _))
    exact fun k ↦ sq_eq_zero_iff.mp (hall k (Finset.mem_univ k))
  ext j
  refine Fin.cases ?_ ?_ j
  · simpa using hw0
  · intro k; simpa using htail_zero k

/-- **Out-of-sample mass preservation of RANDSMAP (`λ > 0`).** If `0 < M`, `0 < lam`, `X_S` is
mass-preserving, `IsCompactSVD (rfnnFeatureMatrix ΦTilde) U σ V`, and `onesVec n` does not lie in
the column space of `ΦTilde`, then for every unseen feature matrix `rfnnFeatureMatrix ΦTildeStar`,
`randsmapRecon (randsmapCoeffs U σ V X_S lam) (rfnnFeatureMatrix ΦTildeStar)` is mass-preserving. -/
theorem isMassPreserving_randsmapRecon_outOfSample {n M L P r : ℕ}
    {ΦTilde : Matrix (Fin n) (Fin P) ℝ} (ΦTildeStar : Matrix (Fin L) (Fin P) ℝ)
    {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ} {V : Matrix (Fin (P + 1)) (Fin r) ℝ}
    (hM : 0 < M) (hsvd : IsCompactSVD (rfnnFeatureMatrix ΦTilde) U σ V)
    {X_S : Matrix (Fin M) (Fin n) ℝ} (hX : IsMassPreserving X_S)
    (hnot : ¬ ∃ v : Fin P → ℝ, ΦTilde *ᵥ v = onesVec n) {lam : ℝ} (hlam : 0 < lam) :
    IsMassPreserving
      (randsmapRecon (randsmapCoeffs U σ V X_S lam) (rfnnFeatureMatrix ΦTildeStar)) := by
  rw [isMassPreserving_randsmapRecon_iff, ← mulVec_mulVec,
    randsmapCoeffs_mulVec_onesVec hM hsvd hX hlam,
    pinv_rfnnFeatureMatrix_mulVec_onesVec_eq_randsmapBiasVec hnot,
    rfnnFeatureMatrix_mulVec_randsmapBiasVec]

/-- **Out-of-sample mass preservation in the vanishing-regularization limit (`λ = 0`).** Under
`IsMassPreserving X_S` and `¬ ∃ v, ΦTilde *ᵥ v = onesVec n`, the pseudoinverse decoder
`randsmapRecon ((rfnnFeatureMatrix ΦTilde).pinv * X_Sᵀ) (rfnnFeatureMatrix ΦTildeStar)` is
mass-preserving for every unseen feature matrix `ΦTildeStar`. -/
theorem isMassPreserving_randsmapRecon_pinv_outOfSample {n M L P : ℕ}
    {ΦTilde : Matrix (Fin n) (Fin P) ℝ} (ΦTildeStar : Matrix (Fin L) (Fin P) ℝ)
    {X_S : Matrix (Fin M) (Fin n) ℝ} (hX : IsMassPreserving X_S)
    (hnot : ¬ ∃ v : Fin P → ℝ, ΦTilde *ᵥ v = onesVec n) :
    IsMassPreserving
      (randsmapRecon ((rfnnFeatureMatrix ΦTilde).pinv * X_Sᵀ) (rfnnFeatureMatrix ΦTildeStar)) := by
  rw [isMassPreserving_randsmapRecon_iff, ← mulVec_mulVec, ← mulVec_mulVec,
    hX.transpose_mulVec, pinv_rfnnFeatureMatrix_mulVec_onesVec_eq_randsmapBiasVec hnot,
    rfnnFeatureMatrix_mulVec_randsmapBiasVec]

/-- **Sharpness of `1_n ∉ \mathcal{R}(ΦTilde)` for out-of-sample conservation.** On
non-`Subsingleton` dimensions `n = 2, P = 1, M = 2, L = 2` with `ΦTilde = ![1, 1]ᵀ`
(`1_2 ∈ \mathcal{R}(ΦTilde)`) and `ΦTildeStar = ![0, 2]ᵀ`, there is a nontrivial mass-preserving
`X_S ≠ 1` such that out-of-sample mass preservation fails for both `randsmapCoeffs` at every
`0 < lam` and the pseudoinverse decoder at `lam = 0`. -/
theorem not_isMassPreserving_randsmapRecon_outOfSample_of_mem_range :
    ∃ (ΦTilde ΦTildeStar : Matrix (Fin 2) (Fin 1) ℝ) (X_S : Matrix (Fin 2) (Fin 2) ℝ)
      (U : Matrix (Fin 2) (Fin 1) ℝ) (σ : Fin 1 → ℝ) (V : Matrix (Fin 2) (Fin 1) ℝ),
      X_S ≠ 1 ∧ IsMassPreserving X_S ∧
      IsCompactSVD (rfnnFeatureMatrix ΦTilde) U σ V ∧
      (∃ v : Fin 1 → ℝ, ΦTilde *ᵥ v = onesVec 2) ∧
      (∀ {lam : ℝ}, 0 < lam →
        ¬ IsMassPreserving
            (randsmapRecon (randsmapCoeffs U σ V X_S lam) (rfnnFeatureMatrix ΦTildeStar))) ∧
      ¬ IsMassPreserving
          (randsmapRecon ((rfnnFeatureMatrix ΦTilde).pinv * X_Sᵀ)
            (rfnnFeatureMatrix ΦTildeStar)) := by
  obtain ⟨X_S, hX_ne, hX⟩ := exists_isMassPreserving_fin_two_nontrivial
  let ΦTilde : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![1]]
  let ΦTildeStar : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(0 : ℝ)], ![2]]
  let U : Matrix (Fin 2) (Fin 1) ℝ :=
    Matrix.of ![![1 / Real.sqrt 2], ![1 / Real.sqrt 2]]
  let σ : Fin 1 → ℝ := fun _ ↦ 2
  let V : Matrix (Fin 2) (Fin 1) ℝ :=
    Matrix.of ![![1 / Real.sqrt 2], ![1 / Real.sqrt 2]]
  have hhalf_sq : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt zero_le_two]
  have hhalf_mul2 : (1 / Real.sqrt 2) * 2 * (1 / Real.sqrt 2) = 1 := by
    calc (1 / Real.sqrt 2) * 2 * (1 / Real.sqrt 2)
        = 2 * ((1 / Real.sqrt 2) * (1 / Real.sqrt 2)) := by ring
      _ = 2 * (1 / 2) := by rw [hhalf_sq]
      _ = 1 := by norm_num
  have hU_entry : ∀ i : Fin 2, U i 0 = 1 / Real.sqrt 2 :=
    Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
  have hV_entry : ∀ i : Fin 2, V i 0 = 1 / Real.sqrt 2 :=
    Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
  have hU_orth : Uᵀ * U = 1 := by
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi; subst hj
    simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_two, hU_entry 0, hU_entry 1,
      hhalf_sq, Matrix.one_apply_eq]
    norm_num
  have hsvd : IsCompactSVD (rfnnFeatureMatrix ΦTilde) U σ V := by
    rw [isCompactSVD_iff]
    refine ⟨?_, hU_orth, hU_orth, fun _ ↦ zero_lt_two, antitone_const⟩
    have hprod_entry : ∀ a b : Fin 2,
        (U * diagonal σ * Vᵀ) a b = 1 := fun a b ↦ by
      simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_one, diagonal_apply_eq,
        hU_entry a, hV_entry b, σ, hhalf_mul2]
    have hmat_entry : ∀ a b : Fin 2, rfnnFeatureMatrix ΦTilde a b = 1 := fun a b ↦ by
      refine Fin.cases ?_ (fun k ↦ ?_) b
      · exact rfnnFeatureMatrix_apply_zero ΦTilde a
      · have hk : k = 0 := Subsingleton.elim k 0
        subst hk
        rw [rfnnFeatureMatrix_apply_succ]
        fin_cases a <;> rfl
    ext i j
    rw [hmat_entry i j, hprod_entry i j]
  have hpinv_ones : (rfnnFeatureMatrix ΦTilde).pinv *ᵥ onesVec 2 = ![(1 / 2 : ℝ), 1 / 2] := by
    rw [← hsvd.pinv_eq]
    have hpinv_entry : ∀ a b : Fin 2,
        (V * diagonal (fun i ↦ (σ i)⁻¹) * Uᵀ) a b = 1 / 4 := fun a b ↦ by
      simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_one, diagonal_apply_eq,
        hV_entry a, hU_entry b, σ]
      calc (1 / Real.sqrt 2) * (2 : ℝ)⁻¹ * (1 / Real.sqrt 2)
          = (2 : ℝ)⁻¹ * ((1 / Real.sqrt 2) * (1 / Real.sqrt 2)) := by ring
        _ = (2 : ℝ)⁻¹ * (1 / 2) := by rw [hhalf_sq]
        _ = 1 / 4 := by norm_num
    ext j
    rw [mulVec, dotProduct, Fin.sum_univ_two, onesVec_apply, onesVec_apply, mul_one, mul_one,
      hpinv_entry j 0, hpinv_entry j 1]
    fin_cases j <;> norm_num
  have hstar_ne : rfnnFeatureMatrix ΦTildeStar *ᵥ ![(1 / 2 : ℝ), 1 / 2] ≠ onesVec 2 := by
    intro h
    have h0 := congrFun h 0
    rw [rfnnFeatureMatrix_mulVec] at h0
    simp [ΦTildeStar, dotProduct] at h0
  refine ⟨ΦTilde, ΦTildeStar, X_S, U, σ, V, hX_ne, hX, hsvd, ⟨![1], ?_⟩, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [ΦTilde, mulVec, dotProduct]
  · intro lam hlam hmp
    rw [isMassPreserving_randsmapRecon_iff, ← mulVec_mulVec,
      randsmapCoeffs_mulVec_onesVec Nat.two_pos hsvd hX hlam, hpinv_ones] at hmp
    exact hstar_ne hmp
  · intro hmp
    rw [isMassPreserving_randsmapRecon_iff, ← mulVec_mulVec, ← mulVec_mulVec,
      hX.transpose_mulVec, hpinv_ones] at hmp
    exact hstar_ne hmp

end OutOfSampleConservation

/-! ## Section 4: Vanilla Tikhonov Non-Conservation and Zero-Damping Repair -/

section VanillaTikhonovAnalysis

/-- **Universal failure of mass preservation for vanilla Tikhonov at `λ > 0` (general `Q`).** For
`0 < n`, `0 < lam`, and any mass-preserving `X_S`, unconstrained Tikhonov regularization
`rfnnVanillaTikhonov Φ_S X_S lam` never produces a mass-preserving in-sample reconstruction,
regardless of the rank of `Φ_S`. -/
theorem not_isMassPreserving_randsmapRecon_rfnnVanillaTikhonov_of_pos {n M Q : ℕ}
    (hn : 0 < n) (Φ_S : Matrix (Fin n) (Fin Q) ℝ) {X_S : Matrix (Fin M) (Fin n) ℝ}
    (hX : IsMassPreserving X_S) {lam : ℝ} (hlam : 0 < lam) :
    ¬ IsMassPreserving (randsmapRecon (rfnnVanillaTikhonov Φ_S X_S lam) Φ_S) := by
  intro hmp
  rw [isMassPreserving_randsmapRecon_iff, rfnnVanillaTikhonov_eq_dual Φ_S X_S hlam,
    rfnnDualTikhonov_def, ← mulVec_mulVec, ← mulVec_mulVec, hX.transpose_mulVec] at hmp
  set K := Φ_S * Φ_Sᵀ
  let u : Fin n → ℝ := (K + lam • 1)⁻¹ *ᵥ onesVec n
  have hKu : K *ᵥ u = onesVec n := by
    simpa only [K, u, Matrix.mul_assoc, mulVec_mulVec] using hmp
  have hdet : IsUnit (K + lam • 1).det := by
    simpa [K, conjTranspose_eq_transpose_of_trivial] using
      (isUnit_iff_isUnit_det _).mp (isUnit_self_mul_conjTranspose_add_smul_one Φ_S hlam)
  have hinv_u : (K + lam • 1) *ᵥ u = onesVec n := by
    dsimp [u]
    rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hlam_u : lam • u = 0 := by
    rw [add_mulVec, smul_mulVec, one_mulVec, hKu] at hinv_u
    ext i
    have hi := congrFun hinv_u i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply] at hi ⊢
    linarith
  have hu_zero : u = 0 := (smul_eq_zero.mp hlam_u).resolve_left hlam.ne'
  rw [hu_zero, mulVec_zero] at hinv_u
  have h01 := congrFun hinv_u ⟨0, hn⟩
  simp at h01

/-- **Universal failure of mass preservation for the unconstrained RFNN Tikhonov decoder
(`λ > 0`).** Whenever `0 < n`, `0 < lam`, and `X_S` is mass-preserving, neither
`rfnnVanillaTikhonov` nor `rfnnDualTikhonov` preserves mass on any feature matrix `Φ_S`. -/
theorem not_isMassPreserving_rfnnVanillaTikhonov_of_pos {n M P : ℕ}
    (hn : 0 < n) (Φ_S : Matrix (Fin n) (Fin (P + 1)) ℝ) {X_S : Matrix (Fin M) (Fin n) ℝ}
    (hX : IsMassPreserving X_S) {lam : ℝ} (hlam : 0 < lam) :
    ¬ IsMassPreserving (rfnnRecon (rfnnVanillaTikhonov Φ_S X_S lam) Φ_S) := by
  rw [← randsmapRecon_eq_rfnnRecon]
  exact not_isMassPreserving_randsmapRecon_rfnnVanillaTikhonov_of_pos hn Φ_S hX hlam

/-- Dual-form counterpart of `not_isMassPreserving_rfnnVanillaTikhonov_of_pos`. -/
theorem not_isMassPreserving_rfnnDualTikhonov_of_pos {n M P : ℕ}
    (hn : 0 < n) (Φ_S : Matrix (Fin n) (Fin (P + 1)) ℝ) {X_S : Matrix (Fin M) (Fin n) ℝ}
    (hX : IsMassPreserving X_S) {lam : ℝ} (hlam : 0 < lam) :
    ¬ IsMassPreserving (rfnnRecon (rfnnDualTikhonov Φ_S X_S lam) Φ_S) := by
  rw [← rfnnVanillaTikhonov_eq_dual Φ_S X_S hlam]
  exact not_isMassPreserving_rfnnVanillaTikhonov_of_pos hn Φ_S hX hlam

/-- **Full-rank counterexample at `λ = 1 > 0`.** On `n = 2, P = 1, M = 2`, there exist a
mass-preserving matrix `X_S ≠ 1` and a bias-augmented feature matrix
`Φ_S = rfnnFeatureMatrix ΦTilde` of full rank `Φ_S.rank = 2` for which
`rfnnVanillaTikhonov Φ_S X_S 1` fails to preserve mass. -/
theorem exists_fullRank_not_isMassPreserving_rfnnVanillaTikhonov :
    ∃ (ΦTilde : Matrix (Fin 2) (Fin 1) ℝ) (X_S : Matrix (Fin 2) (Fin 2) ℝ),
      X_S ≠ 1 ∧ IsMassPreserving X_S ∧
      (rfnnFeatureMatrix ΦTilde).rank = 2 ∧
      ¬ IsMassPreserving
          (rfnnRecon (rfnnVanillaTikhonov (rfnnFeatureMatrix ΦTilde) X_S 1)
            (rfnnFeatureMatrix ΦTilde)) := by
  obtain ⟨X_S, hX_ne, hX⟩ := exists_isMassPreserving_fin_two_nontrivial
  let ΦTilde : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(0 : ℝ)], ![1]]
  have h01 : rfnnFeatureMatrix ΦTilde 0 1 = 0 := rfnnFeatureMatrix_apply_succ ΦTilde 0 0
  have h11 : rfnnFeatureMatrix ΦTilde 1 1 = 1 := rfnnFeatureMatrix_apply_succ ΦTilde 1 0
  have hdet : (rfnnFeatureMatrix ΦTilde).det = 1 := by
    rw [det_fin_two, rfnnFeatureMatrix_apply_zero, rfnnFeatureMatrix_apply_zero, h01, h11]
    ring
  have hunit : IsUnit (rfnnFeatureMatrix ΦTilde) :=
    (isUnit_iff_isUnit_det _).mpr (by rw [hdet]; exact isUnit_one)
  have hrank : (rfnnFeatureMatrix ΦTilde).rank = 2 := by
    simpa using rank_of_isUnit (rfnnFeatureMatrix ΦTilde) hunit
  exact ⟨ΦTilde, X_S, hX_ne, hX, hrank,
    not_isMassPreserving_rfnnVanillaTikhonov_of_pos Nat.two_pos (rfnnFeatureMatrix ΦTilde) hX
      zero_lt_one⟩

/-- **Exact column-space criterion at zero damping (`λ = 0`).** For mass-preserving `X_S`, the
pseudoinverse reconstruction `randsmapRecon (Φ_S.pinv * X_Sᵀ) Φ_S` preserves mass if and only if
`onesVec n` lies in the column space of `Φ_S` (no full-rank hypothesis required). -/
theorem isMassPreserving_randsmapRecon_pinv_iff {n M Q : ℕ} {Φ_S : Matrix (Fin n) (Fin Q) ℝ}
    {X_S : Matrix (Fin M) (Fin n) ℝ} (hX : IsMassPreserving X_S) :
    IsMassPreserving (randsmapRecon (Φ_S.pinv * X_Sᵀ) Φ_S) ↔
      ∃ w : Fin Q → ℝ, Φ_S *ᵥ w = onesVec n := by
  obtain ⟨U, σ, V, hsvd⟩ := exists_isCompactSVD Φ_S
  rw [isMassPreserving_randsmapRecon_iff, ← mulVec_mulVec, ← mulVec_mulVec, hX.transpose_mulVec,
    mulVec_mulVec, ← hsvd.mul_transpose_eq_mul_pinv]
  exact hsvd.mul_transpose_mulVec_eq_self_iff (onesVec n)

/-- **Rank-deficient conservation witness at `λ = 0` with `1_3 ∉ \mathcal{R}(ΦTilde)`.** On
`n = 3, P = 2, M = 2`, there exist a nontrivial mass-preserving matrix `X_S` with non-constant
columns and a nonzero feature block `ΦTilde` with `¬ ∃ v, ΦTilde *ᵥ v = onesVec 3` such that
`Φ_S = rfnnFeatureMatrix ΦTilde` is strictly rank-deficient (`Φ_S.rank = 2 < 3`), yet the
pseudoinverse RFNN decoder `rfnnRecon (Φ_S.pinv * X_Sᵀ) Φ_S` preserves mass. -/
theorem exists_rankDeficient_isMassPreserving_rfnnPinv :
    ∃ (ΦTilde : Matrix (Fin 3) (Fin 2) ℝ) (X_S : Matrix (Fin 2) (Fin 3) ℝ),
      ΦTilde ≠ 0 ∧ (¬ ∃ v : Fin 2 → ℝ, ΦTilde *ᵥ v = onesVec 3) ∧ IsMassPreserving X_S ∧
      (rfnnFeatureMatrix ΦTilde).rank = 2 ∧
      IsMassPreserving
        (rfnnRecon ((rfnnFeatureMatrix ΦTilde).pinv * X_Sᵀ) (rfnnFeatureMatrix ΦTilde)) := by
  let ΦTilde : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 2], ![0, 0], ![1, 2]]
  let X_S : Matrix (Fin 2) (Fin 3) ℝ :=
    Matrix.of ![![(1 / 3 : ℝ), 1 / 4, 1 / 5], ![2 / 3, 3 / 4, 4 / 5]]
  have hΦTilde_ne : ΦTilde ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [ΦTilde] at h00
  have hnot : ¬ ∃ v : Fin 2 → ℝ, ΦTilde *ᵥ v = onesVec 3 := by
    rintro ⟨v, hv⟩
    have h1 := congrFun hv 1
    simp [ΦTilde, mulVec, dotProduct] at h1
  have hX : IsMassPreserving X_S := by
    rw [isMassPreserving_iff_col_sum]
    intro j
    fin_cases j <;> simp [X_S, Fin.sum_univ_two] <;> norm_num
  let L : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![1, 0], ![1, 1]]
  let R : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![(1 : ℝ), 0, 0], ![0, 1, 2]]
  have hfact : rfnnFeatureMatrix ΦTilde = L * R := by
    ext i j
    refine Fin.cases ?_ ?_ j
    · fin_cases i <;> simp [L, R, Matrix.mul_apply]
    · intro k
      rw [rfnnFeatureMatrix_apply_succ]
      fin_cases i <;> fin_cases k <;> simp [ΦTilde, L, R, Matrix.mul_apply]
  have hrank_le : (rfnnFeatureMatrix ΦTilde).rank ≤ 2 := by
    rw [hfact]
    exact (rank_mul_le_left L R).trans ((rank_le_card_width L).trans_eq (Fintype.card_fin 2))
  have hrank_ge : 2 ≤ (rfnnFeatureMatrix ΦTilde).rank := by
    let P_row : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![(1 : ℝ), 0, 0], ![0, 1, 0]]
    let Q_col : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 1], ![0, 0]]
    have h01 : rfnnFeatureMatrix ΦTilde 0 1 = 1 := rfnnFeatureMatrix_apply_succ ΦTilde 0 0
    have h11 : rfnnFeatureMatrix ΦTilde 1 1 = 0 := rfnnFeatureMatrix_apply_succ ΦTilde 1 0
    have hsub : P_row * (rfnnFeatureMatrix ΦTilde * Q_col) =
        Matrix.of ![![(1 : ℝ), 1], ![1, 0]] := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [P_row, Q_col, Matrix.mul_apply, Fin.sum_univ_three, h01, h11]
    have hdet_sub : (P_row * (rfnnFeatureMatrix ΦTilde * Q_col)).det = -1 := by
      rw [hsub, det_fin_two]
      norm_num
    have hunit_sub : IsUnit (P_row * (rfnnFeatureMatrix ΦTilde * Q_col)) :=
      (isUnit_iff_isUnit_det _).mpr (by rw [hdet_sub]; exact Ne.isUnit (by norm_num))
    have h2 : (P_row * (rfnnFeatureMatrix ΦTilde * Q_col)).rank = 2 := by
      simpa using rank_of_isUnit _ hunit_sub
    calc 2 = (P_row * (rfnnFeatureMatrix ΦTilde * Q_col)).rank := h2.symm
      _ ≤ (rfnnFeatureMatrix ΦTilde).rank := (rank_mul_le_right _ _).trans (rank_mul_le_left _ _)
  have hrank : (rfnnFeatureMatrix ΦTilde).rank = 2 := le_antisymm hrank_le hrank_ge
  have hmp : IsMassPreserving
      (rfnnRecon ((rfnnFeatureMatrix ΦTilde).pinv * X_Sᵀ) (rfnnFeatureMatrix ΦTilde)) := by
    rw [← randsmapRecon_eq_rfnnRecon]
    exact isMassPreserving_randsmapRecon_pinv_rfnnFeatureMatrix ΦTilde hX
  exact ⟨ΦTilde, X_S, hΦTilde_ne, hnot, hX, hrank, hmp⟩

end VanillaTikhonovAnalysis

/-! ## Section 5: Joint Non-Vacuity Witness on Random Fourier Features -/

section Witnesses

/-- **Joint non-vacuity witness on genuine random Fourier features (`n = 2, P = 1, M = 2, L = 2`).**
Constructs a bias-augmented RFF decoder `Φ_S = rfnnFeatureMatrix (rffFeatureMatrix w b y)` and an
unseen RFF test matrix `ΦStar = rfnnFeatureMatrix (rffFeatureMatrix w b yStar)` together with a
nontrivial mass-preserving data matrix `X_S ≠ 1` simultaneously satisfying:
1. `1_2 ∉ \mathcal{R}(ΦTilde)` (`¬ ∃ v, ΦTilde *ᵥ v = onesVec 2`),
2. `Φ_S` has full rank `2`,
3. `IsRandsmapKKTSol`, constrained variational optimality, and both in-sample and out-of-sample
   RANDSMAP mass preservation at `lam = 1`, and
4. strict failure of mass preservation for unconstrained `rfnnVanillaTikhonov` at `lam = 1`. -/
theorem exists_randsmap_rff_witness_fin_two :
    let w : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![1]]
    let b : Fin 1 → ℝ := ![0]
    let y : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![Real.pi / 2]]
    let yStar : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 ![Real.pi / 4], WithLp.toLp 2 ![Real.pi]]
    let ΦTilde : Matrix (Fin 2) (Fin 1) ℝ := rffFeatureMatrix w b y
    let ΦTildeStar : Matrix (Fin 2) (Fin 1) ℝ := rffFeatureMatrix w b yStar
    let Φ_S : Matrix (Fin 2) (Fin 2) ℝ := rfnnFeatureMatrix ΦTilde
    let ΦStar : Matrix (Fin 2) (Fin 2) ℝ := rfnnFeatureMatrix ΦTildeStar
    ∃ (X_S : Matrix (Fin 2) (Fin 2) ℝ) (U : Matrix (Fin 2) (Fin Φ_S.rank) ℝ)
      (σ : Fin Φ_S.rank → ℝ) (V : Matrix (Fin 2) (Fin Φ_S.rank) ℝ),
      X_S ≠ 1 ∧ IsMassPreserving X_S ∧
      (¬ ∃ v : Fin 1 → ℝ, ΦTilde *ᵥ v = onesVec 2) ∧
      Φ_S.rank = 2 ∧
      IsCompactSVD Φ_S U σ V ∧
      IsRandsmapKKTSol Φ_S X_S 1 (randsmapCoeffs U σ V X_S 1)
        (randsmapMultiplier U σ 2 1) ∧
      IsMassPreserving (randsmapRecon (randsmapCoeffs U σ V X_S 1) Φ_S) ∧
      IsMassPreserving (randsmapRecon (randsmapCoeffs U σ V X_S 1) ΦStar) ∧
      ¬ IsMassPreserving (rfnnRecon (rfnnVanillaTikhonov Φ_S X_S 1) Φ_S) := by
  intro w b y yStar ΦTilde ΦTildeStar Φ_S ΦStar
  obtain ⟨X_S, hX_ne, hX⟩ := exists_isMassPreserving_fin_two_nontrivial
  have hΦ0 : ΦTilde 0 0 = Real.sqrt 2 := by
    have hinner0 : ⟪w 0, y 0⟫_ℝ + b 0 = 0 := by simp [w, b, y, PiLp.inner_apply]
    rw [show ΦTilde 0 0 = rffFeature 1 (w 0) (b 0) (y 0) from rffFeatureMatrix_apply w b y 0 0,
      rffFeature_def, hinner0, Real.cos_zero, mul_one, Nat.cast_one, div_one]
  have hΦ1 : ΦTilde 1 0 = 0 := by
    have hinner : ⟪w 0, y 1⟫_ℝ + b 0 = Real.pi / 2 := by
      simp [w, b, y, PiLp.inner_apply]
    rw [show ΦTilde 1 0 = rffFeature 1 (w 0) (b 0) (y 1) from rffFeatureMatrix_apply w b y 1 0,
      rffFeature_def, hinner, Real.cos_pi_div_two, mul_zero]
  have hnot : ¬ ∃ v : Fin 1 → ℝ, ΦTilde *ᵥ v = onesVec 2 := by
    rintro ⟨v, hv⟩
    have h1 := congrFun hv 1
    simp [mulVec, dotProduct, hΦ1] at h1
  have hdet : Φ_S.det ≠ 0 := by
    have h00 : Φ_S 0 0 = 1 := rfnnFeatureMatrix_apply_zero ΦTilde 0
    have h10 : Φ_S 1 0 = 1 := rfnnFeatureMatrix_apply_zero ΦTilde 1
    have h01 : Φ_S 0 1 = Real.sqrt 2 := (rfnnFeatureMatrix_apply_succ ΦTilde 0 0).trans hΦ0
    have h11 : Φ_S 1 1 = 0 := (rfnnFeatureMatrix_apply_succ ΦTilde 1 0).trans hΦ1
    rw [det_fin_two, h00, h10, h01, h11]
    linarith [Real.sqrt_pos.mpr zero_lt_two]
  have hrank : Φ_S.rank = 2 := by
    simpa using rank_of_isUnit Φ_S ((isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet))
  let U := compactSVDU Φ_S
  let σ := compactSVDSigma Φ_S
  let V := compactSVDV Φ_S
  have hsvd : IsCompactSVD Φ_S U σ V := isCompactSVD_compactSVD Φ_S
  exact ⟨X_S, U, σ, V, hX_ne, hX, hnot, hrank, hsvd,
    isRandsmapKKTSol_randsmapCoeffs_rfnnFeatureMatrix ΦTilde Nat.two_pos hsvd hX zero_lt_one,
    isMassPreserving_randsmapRecon_rfnnFeatureMatrix ΦTilde Nat.two_pos hsvd hX zero_lt_one,
    isMassPreserving_randsmapRecon_outOfSample ΦTildeStar Nat.two_pos hsvd hX hnot zero_lt_one,
    not_isMassPreserving_rfnnVanillaTikhonov_of_pos Nat.two_pos Φ_S hX zero_lt_one⟩

end Witnesses

end Papers.arxiv_2601_14794
