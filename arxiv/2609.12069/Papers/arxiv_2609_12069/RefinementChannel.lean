module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fay, Oron Sabag, "Feedback Capacity
   of Stationary Gaussian Channels: An Optimal Schalkwijk-Kailath Scheme", arXiv:2609.12069
   (v1), https://arxiv.org/abs/2609.12069. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12069.ActiveModes
public import Papers.arxiv_2609_12069.OptimalInputLaw
public import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# Refinement Phase Dynamics and Effective Gaussian Channel

Formalizes Section IV-C Lemma 7 of *Feedback Capacity of Stationary
Gaussian Channels: An Optimal Schalkwijk–Kailath Scheme* (David Fay and Oron Sabag,
`arXiv:2609.12069v1`) under standard Lean axioms:

1. **Refinement mismatch and decoder statistic recursions**:
   - One-step mismatch `skRefinementMismatchStep` and iterated sequence `skRefinementMismatch`
     ($\Delta_{i+1} = (F - K_Y \tilde{H}) \Delta_i + (K_p - K_Y) e_i$), linked to observer–decoder
     error by `skRefinementMismatchStep_eq_observerState_sub_decoderEstimateStep`.
   - Decoder statistic `skDecoderStatStep` / `skDecoderStat` and modal covariance recursion
     `refinementCovSeq` ($\Xi_{k+1} = J_Y \Xi_k J_Y^\top + \Psi B_Y B_Y^\top$).
2. **Effective-channel invariance, Loewner covariance bounds, and Gaussian law (Lemma 7)**:
   - Subspace preservation $(W W^\dagger) \Delta_{d+1+k} = \Delta_{d+1+k}$ and linear channel
     identity $\mathbf{w}_{d+1+k} = \mathbf{a} - J^{-k} W^\dagger \Delta_{d+1+k}$
     (`effective_channel_invariant`).
   - Loewner covariance sandwich $0 \preceq \Xi_k \preceq W^\dagger \widehat{\Sigma}
     W^{\dagger\top}$ (`refinementCovSeq_loewner_sandwich`) and modal feedback covariance projection
     (`modal_feedback_cov_identity`).
   - Conditional Gaussian law of projected mismatch (`effective_channel_proj_hasLaw`) and decoder
     statistic `effective_channel_gaussian_law`:
     $(\mathbf{w}_{d+1+k} - \mathbf{a})_j \sim
     \mathcal{N}(-(J^{-k} J_Y^k \mathbf{a})_j, (J^{-k} \Xi_k J^{-k\top})_{j,j})$.

## Main declarations

- `Papers.arxiv_2609_12069.skRefinementMismatchStep`,
  `Papers.arxiv_2609_12069.skRefinementMismatch`,
  `Papers.arxiv_2609_12069.skDecoderStatStep`, `Papers.arxiv_2609_12069.skDecoderStat`,
  `Papers.arxiv_2609_12069.refinementCovSeq`.
- `Papers.arxiv_2609_12069.psd_quad_mul_transpose_diag_nonneg`,
  `Papers.arxiv_2609_12069.modal_feedback_cov_identity`.
- `Papers.arxiv_2609_12069.effective_channel_invariant`,
  `Papers.arxiv_2609_12069.refinementCovSeq_loewner_sandwich`,
  `Papers.arxiv_2609_12069.effective_channel_proj_hasLaw`,
  `Papers.arxiv_2609_12069.effective_channel_gaussian_law`.

## Source correspondence

- Section III-A & Section IV-C Lemma 7 (`\label{lem:refinement}`,
  `\eqref{eq:lemma_w_law}`, `\eqref{eq:effective_identity}`, `\eqref{eq:refinement_dynamics}`,
  `\eqref{eq:refinement_covariance}`): all declarations in this module.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology Matrix MatrixOrder NNReal ENNReal

namespace Papers.arxiv_2609_12069

/-! ### Section 1: Refinement mismatch, decoder statistic, and error covariance recursions -/

section RefinementDefs

variable {d r : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (H : Matrix (Fin 1) (Fin d) ℝ)
  (Kp KY : Matrix (Fin d) (Fin 1) ℝ) (Γ : Matrix (Fin 1) (Fin d) ℝ)
  (Sigmahat : Matrix (Fin d) (Fin d) ℝ)

/-- One-step refinement mismatch recursion:
$\Delta_{i+1} = (F - K_Y \tilde{H})\Delta_i + (K_p - K_Y) e_i$. -/
noncomputable def skRefinementMismatchStep (Δ : Fin d → ℝ) (e : ℝ) : Fin d → ℝ :=
  ((F - KY * activeFeedbackH H Γ Sigmahat) *ᵥ Δ) + ((Kp - KY) *ᵥ fun _ ↦ e)

/-- Definitional formula for `skRefinementMismatchStep`. -/
theorem skRefinementMismatchStep_def (Δ : Fin d → ℝ) (e : ℝ) :
    skRefinementMismatchStep F H Kp KY Γ Sigmahat Δ e =
      ((F - KY * activeFeedbackH H Γ Sigmahat) *ᵥ Δ) + ((Kp - KY) *ᵥ fun _ ↦ e) := rfl

/-- Connection between `skRefinementMismatchStep` and
`observerState_sub_decoderEstimateStep_of_m_zero`. -/
theorem skRefinementMismatchStep_eq_observerState_sub_decoderEstimateStep
    (s₁ : Fin d → ℝ) (e : ℕ → ℝ) (shathat : Fin d → ℝ) (i : ℕ) :
    let shat := observerState F Kp s₁ e i; let x := stationaryInputLaw Γ Sigmahat shat shathat 0
    let z := observerOutput F H Kp s₁ e i; let y := channelOutput x z
    observerState F Kp s₁ e (i + 1) - decoderEstimateStep F H KY shathat y =
      skRefinementMismatchStep F H Kp KY Γ Sigmahat (shat - shathat) (e i) := by
  intro shat x z y; rw [observerState_sub_decoderEstimateStep_of_m_zero F H Kp KY Γ Sigmahat s₁ e
    shathat i, skRefinementMismatchStep, activeFeedbackH_def]
  congr 1; ext j; simp [mulVec, dotProduct, mul_comm]

/-- Iterated refinement mismatch sequence $\Delta_{d+1+k}$ initialized at $\Delta_{d+1} = W a$. -/
noncomputable def skRefinementMismatch (W : Matrix (Fin d) (Fin r) ℝ) (a : Fin r → ℝ)
    (e : ℕ → ℝ) : ℕ → Fin d → ℝ
  | 0 => W *ᵥ a
  | k + 1 => skRefinementMismatchStep F H Kp KY Γ Sigmahat (skRefinementMismatch W a e k) (e k)

/-- Initial condition of `skRefinementMismatch`. -/
@[simp, grind =] theorem skRefinementMismatch_zero (W : Matrix (Fin d) (Fin r) ℝ)
    (a : Fin r → ℝ) (e : ℕ → ℝ) : skRefinementMismatch F H Kp KY Γ Sigmahat W a e 0 = W *ᵥ a := rfl

/-- One-step recursion of `skRefinementMismatch`. -/
@[simp, grind =] theorem skRefinementMismatch_succ (W : Matrix (Fin d) (Fin r) ℝ)
    (a : Fin r → ℝ) (e : ℕ → ℝ) (k : ℕ) :
    skRefinementMismatch F H Kp KY Γ Sigmahat W a e (k + 1) = skRefinementMismatchStep F H Kp KY
      Γ Sigmahat (skRefinementMismatch F H Kp KY Γ Sigmahat W a e k) (e k) := rfl

/-- One-step decoder statistic update during refinement:
$\mathbf{w}_{d+2+k} = \mathbf{w}_{d+1+k} - J^{-(k+1)} W^\dagger (K_p - K_Y)
(y_{d+1+k} - H\hat{\hat{s}}_{d+1+k})$. -/
noncomputable def skDecoderStatStep (H : Matrix (Fin 1) (Fin d) ℝ)
    (KY Kp : Matrix (Fin d) (Fin 1) ℝ) (Γ : Matrix (Fin 1) (Fin d) ℝ)
    (Sigmahat : Matrix (Fin d) (Fin d) ℝ) (W : Matrix (Fin d) (Fin r) ℝ)
    (J : Matrix (Fin r) (Fin r) ℝ) (w : Fin r → ℝ) (Δ : Fin d → ℝ) (e : ℝ) (k : ℕ) : Fin r → ℝ :=
  w - ((J⁻¹ ^ (k + 1) * modalLeftPseudoInverse W * (Kp - KY)) *ᵥ
    fun _ ↦ ((activeFeedbackH H Γ Sigmahat *ᵥ Δ) 0 + e))

/-- Definitional formula for `skDecoderStatStep`. -/
theorem skDecoderStatStep_def (H : Matrix (Fin 1) (Fin d) ℝ)
    (KY Kp : Matrix (Fin d) (Fin 1) ℝ) (Γ : Matrix (Fin 1) (Fin d) ℝ)
    (Sigmahat : Matrix (Fin d) (Fin d) ℝ) (W : Matrix (Fin d) (Fin r) ℝ)
    (J : Matrix (Fin r) (Fin r) ℝ) (w : Fin r → ℝ) (Δ : Fin d → ℝ) (e : ℝ) (k : ℕ) :
    skDecoderStatStep H KY Kp Γ Sigmahat W J w Δ e k =
      w - ((J⁻¹ ^ (k + 1) * modalLeftPseudoInverse W * (Kp - KY)) *ᵥ
        fun _ ↦ ((activeFeedbackH H Γ Sigmahat *ᵥ Δ) 0 + e)) := rfl

/-- Iterated decoder statistic $\mathbf{w}_{d+1+k}$ initialized at $\mathbf{w}_{d+1} = 0$. -/
noncomputable def skDecoderStat (W : Matrix (Fin d) (Fin r) ℝ) (J : Matrix (Fin r) (Fin r) ℝ)
    (a : Fin r → ℝ) (e : ℕ → ℝ) : ℕ → Fin r → ℝ
  | 0 => 0
  | k + 1 => skDecoderStatStep H KY Kp Γ Sigmahat W J (skDecoderStat W J a e k)
      (skRefinementMismatch F H Kp KY Γ Sigmahat W a e k) (e k) k

/-- Initial condition of `skDecoderStat`. -/
@[simp, grind =] theorem skDecoderStat_zero (W : Matrix (Fin d) (Fin r) ℝ)
    (J : Matrix (Fin r) (Fin r) ℝ) (a : Fin r → ℝ) (e : ℕ → ℝ) :
    skDecoderStat F H Kp KY Γ Sigmahat W J a e 0 = 0 := rfl

/-- One-step recursion of `skDecoderStat`. -/
@[simp, grind =] theorem skDecoderStat_succ (W : Matrix (Fin d) (Fin r) ℝ)
    (J : Matrix (Fin r) (Fin r) ℝ) (a : Fin r → ℝ) (e : ℕ → ℝ) (k : ℕ) :
    skDecoderStat F H Kp KY Γ Sigmahat W J a e (k + 1) = skDecoderStatStep H KY Kp Γ Sigmahat W J
      (skDecoderStat F H Kp KY Γ Sigmahat W J a e k)
      (skRefinementMismatch F H Kp KY Γ Sigmahat W a e k) (e k) k := rfl

end RefinementDefs

/-- Modal refinement error covariance recursion
$\Xi_{k+1} = J_Y \Xi_k J_Y^\top + \Psi B_Y B_Y^\top$ initialized at $\Xi_0 = 0$. -/
def refinementCovSeq {r : ℕ} (JY : Matrix (Fin r) (Fin r) ℝ)
    (BY : Matrix (Fin r) (Fin 1) ℝ) (Ψ : ℝ) : ℕ → Matrix (Fin r) (Fin r) ℝ
  | 0 => 0
  | k + 1 => JY * refinementCovSeq JY BY Ψ k * JYᵀ + Ψ • (BY * BYᵀ)

/-- Initial condition of `refinementCovSeq`. -/
@[simp, grind =] theorem refinementCovSeq_zero {r : ℕ} (JY : Matrix (Fin r) (Fin r) ℝ)
    (BY : Matrix (Fin r) (Fin 1) ℝ) (Ψ : ℝ) : refinementCovSeq JY BY Ψ 0 = 0 := rfl

/-- One-step recursion of `refinementCovSeq`. -/
@[simp, grind =] theorem refinementCovSeq_succ {r : ℕ} (JY : Matrix (Fin r) (Fin r) ℝ)
    (BY : Matrix (Fin r) (Fin 1) ℝ) (Ψ : ℝ) (k : ℕ) :
    refinementCovSeq JY BY Ψ (k + 1) = JY * refinementCovSeq JY BY Ψ k * JYᵀ + Ψ • (BY * BYᵀ) := rfl

/-- Congruence `B * M * Bᵀ` preserves positive semidefiniteness for real finite matrices. -/
theorem posSemidef_mul_mul_transpose {m n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (B : Matrix (Fin m) (Fin n) ℝ) : (B * M * Bᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
    Matrix.PosSemidef.conjTranspose_mul_mul_same hM Bᵀ

/-- Every diagonal entry of a congruent PSD matrix `B * M * Bᵀ` is nonnegative. -/
theorem psd_quad_mul_transpose_diag_nonneg {m n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (B : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) : 0 ≤ (B * M * Bᵀ) i i :=
  (posSemidef_mul_mul_transpose hM B).diag_nonneg

/-! ### Section 2: Modal invariant, Loewner covariance sandwich, and Gaussian law -/

private structure ModalRefinementCtx {d r : ℕ} (F : Matrix (Fin d) (Fin d) ℝ)
    (H : Matrix (Fin 1) (Fin d) ℝ) (Kp : Matrix (Fin d) (Fin 1) ℝ) (Ψ P : ℝ)
    (Γ : Matrix (Fin 1) (Fin d) ℝ) (Sigmahat : Matrix (Fin d) (Fin d) ℝ)
    (U : Matrix (Fin d) (Fin r) ℝ) (Lambda T J : Matrix (Fin r) (Fin r) ℝ) : Prop where
  hQ : (decisionMatrix P Γ Sigmahat).PosSemidef
  hΨ : 0 < Ψ
  hM0 : feedbackIndepVar P Γ Sigmahat = 0
  hUtU : Uᵀ * U = 1
  hLambda_pos : Lambda.PosDef
  hSigma_fac : Sigmahat = U * Lambda * Uᵀ
  hSigma_range : U * Uᵀ = Sigmahat.hermitianRangeProj
  hSigma_pinv : Sigmahat.hermitianPseudoInverse = U * Lambda⁻¹ * Uᵀ
  hT_unit : IsUnit T
  hFpW : activeClosedLoopFp F H Kp Γ Sigmahat * (U * T) = (U * T) * J

section ModalHelpers

variable {d r : ℕ} {F : Matrix (Fin d) (Fin d) ℝ} {H : Matrix (Fin 1) (Fin d) ℝ}
  {Kp : Matrix (Fin d) (Fin 1) ℝ} {Ψ P : ℝ} {Γ : Matrix (Fin 1) (Fin d) ℝ}
  {Sigmahat : Matrix (Fin d) (Fin d) ℝ} {U : Matrix (Fin d) (Fin r) ℝ}
  {Lambda T J : Matrix (Fin r) (Fin r) ℝ}

local notation "MRC" => ModalRefinementCtx F H Kp Ψ P Γ Sigmahat U Lambda T J

private lemma ModalRefinementCtx.sigma_psd (hd : MRC) : Sigmahat.PosSemidef :=
  (posSemidef_decisionMatrix_iff.mp hd.hQ).1

private lemma ModalRefinementCtx.sigma_isSymm (hd : MRC) : Sigmahat.IsSymm :=
  hd.sigma_psd.isHermitian.isSymm

private lemma ModalRefinementCtx.pinv_transpose (hd : MRC) :
    Sigmahat.hermitianPseudoInverseᵀ = Sigmahat.hermitianPseudoInverse := by
  rw [hd.hSigma_pinv, transpose_mul, transpose_mul, transpose_transpose,
    hd.hLambda_pos.inv.isHermitian.isSymm.eq, Matrix.mul_assoc]

private lemma ModalRefinementCtx.pinv_mul_sigma (hd : MRC) :
    Sigmahat.hermitianPseudoInverse * Sigmahat = U * Uᵀ := by
  rw [hd.hSigma_pinv, hd.hSigma_fac]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U,
    hd.hUtU, Matrix.one_mul, ← Matrix.mul_assoc Lambda⁻¹,
    nonsing_inv_mul Lambda hd.hLambda_pos.det_pos.ne'.isUnit]

private lemma ModalRefinementCtx.pinv_mul_sigma_comm (hd : MRC) :
    Sigmahat * Sigmahat.hermitianPseudoInverse = Sigmahat.hermitianPseudoInverse * Sigmahat := by
  rw [hd.pinv_mul_sigma, hd.hSigma_pinv, hd.hSigma_fac]; simp only [Matrix.mul_assoc,
    ← Matrix.mul_assoc Uᵀ U, hd.hUtU, Matrix.one_mul, ← Matrix.mul_assoc Lambda,
    mul_nonsing_inv Lambda hd.hLambda_pos.det_pos.ne'.isUnit]

private lemma ModalRefinementCtx.pinv_mul_sigma_mul_pinv (hd : MRC) :
    Sigmahat.hermitianPseudoInverse * Sigmahat * Sigmahat.hermitianPseudoInverse =
      Sigmahat.hermitianPseudoInverse := by
  rw [hd.pinv_mul_sigma, hd.hSigma_pinv]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U,
    hd.hUtU, Matrix.one_mul]

private lemma ModalRefinementCtx.wwpinv_sigma (hd : MRC) :
    ((U * T) * modalLeftPseudoInverse (U * T)) * Sigmahat = Sigmahat := by
  rw [self_mul_modalLeftPseudoInverse hd.hUtU hd.hT_unit, hd.hSigma_fac]; simp only [
    Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hd.hUtU, Matrix.one_mul]

private lemma ModalRefinementCtx.sigma_wwpinvt (hd : MRC) :
    Sigmahat * ((U * T) * modalLeftPseudoInverse (U * T))ᵀ = Sigmahat := by
  simpa only [transpose_mul, hd.sigma_isSymm.eq, Matrix.mul_assoc] using congrArg
    Matrix.transpose hd.wwpinv_sigma

private lemma gain_diff_range_factor (hd : MRC) :
    let W := U * T; let KY := gainY F H Kp Ψ P Γ Sigmahat
    let Htilde := activeFeedbackH H Γ Sigmahat; let ΨY := psiY H Ψ P Γ Sigmahat
    Kp - KY = W * (-((ΨY⁻¹ • (J * (T⁻¹ * Lambda * Tᵀ⁻¹) * Wᵀ * Htildeᵀ)))) ∧
    Htilde * Sigmahat * Htildeᵀ = RMat (ΨY - Ψ) ∧ ΨY • KY = F * Sigmahat * Htildeᵀ + Ψ • Kp := by
  intro W KY Htilde ΨY
  have hGamma_abs := mul_hermitianPseudoInverse_eq_of_posSemidef_decisionMatrix hd.hQ
  have hΨY_pos := psiY_pos H hd.hQ hd.hΨ
  have hT_det : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hd.hT_unit
  have hTt_det : IsUnit Tᵀ.det := by rwa [det_transpose]
  have hSigma_Htilde : Sigmahat * Htildeᵀ = Sigmahat * Hᵀ + Γᵀ := by
    have ht := congrArg Matrix.transpose hGamma_abs
    rw [transpose_mul, transpose_mul, hd.sigma_isSymm.eq, hd.pinv_transpose, ← Matrix.mul_assoc,
      ← hd.pinv_mul_sigma_comm, Matrix.mul_assoc] at ht
    dsimp only [Htilde]; rw [activeFeedbackH_def, transpose_add, transpose_mul, Matrix.mul_add]
    simpa only [hd.pinv_transpose] using congrArg (Sigmahat * Hᵀ + ·) ht
  have hHtilde_Sigma_Htilde : Htilde * Sigmahat * Htildeᵀ = RMat (ΨY - Ψ) := by
    have hP_eq : RMat P = Γ * Sigmahat.hermitianPseudoInverse * Γᵀ := by
      have hM := hd.hM0
      rw [feedbackIndepVar_def, schurQ_def, sub_eq_zero] at hM; rw [hM, ← eq_RMat]
    rw [Matrix.mul_assoc, hSigma_Htilde]
    change (H + Γ * Sigmahat.hermitianPseudoInverse) * (Sigmahat * Hᵀ + Γᵀ) = RMat (ΨY - Ψ)
    simp only [Matrix.add_mul, Matrix.mul_add]
    rw [← Matrix.mul_assoc (Γ * Sigmahat.hermitianPseudoInverse) Sigmahat Hᵀ,
      Matrix.mul_assoc Γ Sigmahat.hermitianPseudoInverse Sigmahat,
      hd.pinv_mul_sigma, hd.hSigma_range, hermitianRangeProj_def,
      ← Matrix.mul_assoc Γ Sigmahat, hGamma_abs, ← hP_eq,
      show H * (Sigmahat * Hᵀ) + Γ * Hᵀ + (H * Γᵀ + RMat P) =
        (H * Sigmahat * Hᵀ + Γ * Hᵀ + H * Γᵀ) + RMat P by simp only [Matrix.mul_assoc]; abel,
      eq_RMat (H * Sigmahat * Hᵀ + Γ * Hᵀ + H * Γᵀ)]
    simp only [Matrix.add_apply, ← RMat_add, ΨY, psiY_def]; congr 1; ring
  have hΨY_KY : ΨY • KY = F * Sigmahat * Htildeᵀ + Ψ • Kp := by
    dsimp only [KY]; rw [gainY_def, smul_smul, mul_inv_cancel₀ hΨY_pos.ne', one_smul,
      Matrix.mul_assoc F Sigmahat Htildeᵀ, hSigma_Htilde, Matrix.mul_add]
    simp only [Matrix.mul_assoc]; abel
  refine ⟨?_, hHtilde_Sigma_Htilde, hΨY_KY⟩
  have hFp_S_H : activeClosedLoopFp F H Kp Γ Sigmahat * Sigmahat * Htildeᵀ =
      F * Sigmahat * Htildeᵀ - (ΨY - Ψ) • Kp := by
    rw [activeClosedLoopFp_def]
    change (F - Kp * Htilde) * Sigmahat * Htildeᵀ = F * Sigmahat * Htildeᵀ - (ΨY - Ψ) • Kp
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc Kp, Matrix.mul_assoc Kp,
      hHtilde_Sigma_Htilde, mul_RMat]
  rw [show Kp - KY = -(ΨY⁻¹ • (activeClosedLoopFp F H Kp Γ Sigmahat * Sigmahat * Htildeᵀ)) by
    have hKY : KY = ΨY⁻¹ • (F * Sigmahat * Htildeᵀ + Ψ • Kp) := by
      rw [← hΨY_KY, smul_smul, inv_mul_cancel₀ hΨY_pos.ne', one_smul]
    have hΨY_ne : ΨY ≠ 0 := hΨY_pos.ne'
    rw [hKY, hFp_S_H]; ext i j
    simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hΨY_ne]; ring]
  nth_rw 2 [← show W * (T⁻¹ * Lambda * Tᵀ⁻¹) * Wᵀ = Sigmahat by
    dsimp only [W]; rw [transpose_mul, hd.hSigma_fac]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc T T⁻¹, mul_nonsing_inv T hT_det,
      Matrix.one_mul, ← Matrix.mul_assoc Tᵀ⁻¹ Tᵀ, nonsing_inv_mul Tᵀ hTt_det]]
  simp only [← Matrix.mul_assoc]; rw [hd.hFpW]; dsimp only [W]
  simp only [Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_assoc]

private lemma refinementCovSeq_quad_eq_sum (JY : Matrix (Fin r) (Fin r) ℝ)
    (BY : Matrix (Fin r) (Fin 1) ℝ) (Ψ : ℝ) {m : ℕ} (M : Matrix (Fin m) (Fin r) ℝ)
    (i : Fin m) (k : ℕ) : (M * refinementCovSeq JY BY Ψ k * Mᵀ) i i =
      ∑ s ∈ Finset.range k, ((M * JY ^ (k - 1 - s) * BY) i 0) ^ 2 * Ψ := by
  induction k generalizing M with | zero => simp | succ k ih =>
    rw [refinementCovSeq_succ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, show M * (JY * refinementCovSeq JY BY Ψ k *
        JYᵀ) * Mᵀ = (M * JY) * refinementCovSeq JY BY Ψ k * (M * JY)ᵀ by
        rw [transpose_mul]; simp only [Matrix.mul_assoc], ih (M * JY),
      show (M * (BY * BYᵀ) * Mᵀ) i i = ((M * BY) i 0) ^ 2 by
        rw [show M * (BY * BYᵀ) * Mᵀ = (M * BY) * (M * BY)ᵀ by
          rw [transpose_mul]; simp only [Matrix.mul_assoc],
          sq, Matrix.mul_apply, Fin.sum_univ_one, transpose_apply],
      Finset.sum_range_succ, show k + 1 - 1 - k = 0 by omega, pow_zero, Matrix.mul_one, mul_comm Ψ]
    congr 1; refine Finset.sum_congr rfl fun s hs ↦ ?_; have hsk : s < k := Finset.mem_range.mp hs
    rw [Matrix.mul_assoc M JY (JY ^ (k - 1 - s)), ← pow_succ',
      show k - 1 - s + 1 = k - s by omega, show k + 1 - 1 - s = k - s by omega]

private lemma linear_comb_iid_gaussianReal_hasLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {e : ℕ → Ω → ℝ} {Ψ : ℝ} (hΨ : 0 ≤ Ψ) (he_indep : iIndepFun e P)
    (he_law : ∀ m : ℕ, HasLaw (e m) (gaussianReal 0 ⟨Ψ, hΨ⟩) P) (c : ℕ → ℝ) (N : ℕ) :
    HasLaw (fun ω ↦ ∑ m ∈ Finset.range N, c m * e m ω)
      (gaussianReal 0 ⟨∑ m ∈ Finset.range N, c m ^ 2 * Ψ,
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) hΨ⟩) P := by
  have : IsProbabilityMeasure P := he_indep.isProbabilityMeasure; induction N with
  | zero =>
    have hv0 : (⟨∑ m ∈ Finset.range 0, c m ^ 2 * Ψ,
          Finset.sum_nonneg fun m _ ↦ mul_nonneg (sq_nonneg _) hΨ⟩ : ℝ≥0) = 0 :=
      Subtype.ext (by simp)
    have hdir : HasLaw (fun ω ↦ ∑ m ∈ Finset.range 0, c m * e m ω) (Measure.dirac 0) P :=
      hasLaw_dirac_of_ae_eq (Eventually.of_forall fun _ ↦ by simp)
    refine ⟨hdir.aemeasurable, hdir.map_eq.trans ?_⟩
    rw [hv0]; exact (gaussianReal_zero_var (μ := (0 : ℝ))).symm
  | succ N ih =>
    have hterm : HasLaw (fun ω ↦ c N * e N ω)
        (gaussianReal 0 ⟨c N ^ 2 * Ψ, mul_nonneg (sq_nonneg _) hΨ⟩) P := by
      have h1 := gaussianReal_const_mul (he_law N) (c N); rwa [mul_zero] at h1
    have hadd := gaussianReal_add_gaussianReal_of_indepFun (((he_indep.indepFun_finset₀
        (Finset.range N) {N} (Finset.disjoint_singleton_right.mpr Finset.notMem_range_self)
        fun m ↦ (he_law m).aemeasurable).comp
      (φ := fun x : Finset.range N → ℝ ↦ ∑ m : Finset.range N, c m.1 * x m)
      (ψ := fun x : ({N} : Finset ℕ) → ℝ ↦ c N * x ⟨N, Finset.mem_singleton_self N⟩)
      (by fun_prop) (by fun_prop)).congr
      (Eventually.of_forall fun ω ↦ Finset.sum_attach (Finset.range N) (fun m ↦ c m * e m ω))
      (Eventually.of_forall fun _ ↦ rfl)) ih hterm
    have hv_eq : (⟨∑ m ∈ Finset.range N, c m ^ 2 * Ψ,
          Finset.sum_nonneg fun m _ ↦ mul_nonneg (sq_nonneg _) hΨ⟩ : ℝ≥0) +
        ⟨c N ^ 2 * Ψ, mul_nonneg (sq_nonneg _) hΨ⟩ =
        ⟨∑ m ∈ Finset.range (N + 1), c m ^ 2 * Ψ,
          Finset.sum_nonneg fun m _ ↦ mul_nonneg (sq_nonneg _) hΨ⟩ :=
      Subtype.ext (by simp [Finset.sum_range_succ])
    have heq_fn : (fun ω ↦ ∑ m ∈ Finset.range (N + 1), c m * e m ω) =ᵐ[P]
        (fun ω ↦ ∑ x ∈ Finset.range N, c x * e x ω) +
          (fun x : ({N} : Finset ℕ) → ℝ ↦ c N * x ⟨N, Finset.mem_singleton_self N⟩) ∘
            fun a (i : ({N} : Finset ℕ)) ↦ e i.1 a :=
      Eventually.of_forall fun ω ↦ by simp [Finset.sum_range_succ]
    exact ⟨(ih.aemeasurable.add hterm.aemeasurable).congr heq_fn.symm,
      (Measure.map_congr heq_fn).trans (hadd.trans (by
        rw [zero_add]; exact congrArg (gaussianReal 0) hv_eq))⟩

private lemma ModalRefinementCtx.effective_channel_inv (hd : MRC) (hJ_unit : IsUnit J)
    (a : Fin r → ℝ) (e : ℕ → ℝ) (k : ℕ) :
    let W := U * T; let W_pinv := modalLeftPseudoInverse W; let KY := gainY F H Kp Ψ P Γ Sigmahat
    let Δ := skRefinementMismatch F H Kp KY Γ Sigmahat W a e k
    let w := skDecoderStat F H Kp KY Γ Sigmahat W J a e k
    (W * W_pinv) *ᵥ Δ = Δ ∧ w = a - ((J⁻¹ ^ k * W_pinv) *ᵥ Δ) := by
  intro W W_pinv KY; set Fp := activeClosedLoopFp F H Kp Γ Sigmahat
  set Htilde := activeFeedbackH H Γ Sigmahat
  have hWpinvW : W_pinv * W = 1 := modalLeftPseudoInverse_mul_self hd.hUtU hd.hT_unit
  have hWpinv_Fp : W_pinv * (Fp * W) = J := by
    rw [show Fp * W = W * J from hd.hFpW, ← Matrix.mul_assoc, hWpinvW, Matrix.one_mul]
  have hJ_det : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det J).mp hJ_unit
  have hKp_KY_fac : Kp - KY =
      W * (-((psiY H Ψ P Γ Sigmahat)⁻¹ • (J * (T⁻¹ * Lambda * Tᵀ⁻¹) * Wᵀ * Htildeᵀ))) := by
    dsimp only [W, Htilde]; exact (gain_diff_range_factor hd).1
  induction k with
  | zero => dsimp only; rw [skRefinementMismatch_zero, skDecoderStat_zero, pow_zero, Matrix.one_mul,
      mulVec_mulVec, Matrix.mul_assoc W W_pinv W, hWpinvW, Matrix.mul_one, mulVec_mulVec,
      hWpinvW, one_mulVec, sub_self]; exact ⟨rfl, rfl⟩
  | succ k ih =>
    rcases ih with ⟨ih_proj, ih_w⟩; set Δ_k := skRefinementMismatch F H Kp KY Γ Sigmahat W a e k
    have hΔ_next : skRefinementMismatch F H Kp KY Γ Sigmahat W a e (k + 1) =
        Fp *ᵥ Δ_k + (Kp - KY) *ᵥ fun _ ↦ ((Htilde *ᵥ Δ_k) 0 + e k) := by
      rw [skRefinementMismatch_succ, skRefinementMismatchStep,
        show F - KY * Htilde = Fp + (Kp - KY) * Htilde by
          dsimp only [Fp]; rw [activeClosedLoopFp_def, Matrix.sub_mul]; abel, add_mulVec, add_assoc]
      congr 1; ext i; simp only [mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_one,
        Pi.add_apply, mul_assoc, ← Finset.mul_sum]; ring
    have h1 : (W * W_pinv) *ᵥ (Fp *ᵥ Δ_k) = Fp *ᵥ Δ_k := by
      nth_rw 1 [← ih_proj]; nth_rw 2 [← ih_proj]; rw [mulVec_mulVec, mulVec_mulVec, mulVec_mulVec]
      congr 1; rw [show W * W_pinv * Fp * (W * W_pinv) = W * (W_pinv * (Fp * W)) * W_pinv by
        simp only [Matrix.mul_assoc], hWpinv_Fp, ← show Fp * W = W * J from hd.hFpW,
        Matrix.mul_assoc]
    have h2 : (W * W_pinv) *ᵥ ((Kp - KY) *ᵥ fun _ ↦ ((Htilde *ᵥ Δ_k) 0 + e k)) =
        (Kp - KY) *ᵥ fun _ ↦ ((Htilde *ᵥ Δ_k) 0 + e k) := by
      rw [hKp_KY_fac, mulVec_mulVec, ← Matrix.mul_assoc (W * W_pinv), Matrix.mul_assoc W W_pinv W,
        hWpinvW, Matrix.mul_one]
    have hJ_step : (J⁻¹ ^ (k + 1) * W_pinv) *ᵥ (Fp *ᵥ Δ_k) = (J⁻¹ ^ k * W_pinv) *ᵥ Δ_k := by
      nth_rw 1 [← ih_proj]; rw [mulVec_mulVec, mulVec_mulVec]; congr 1
      rw [show J⁻¹ ^ (k + 1) * W_pinv * Fp * (W * W_pinv) =
          J⁻¹ ^ k * (J⁻¹ * (W_pinv * (Fp * W))) * W_pinv by
            rw [pow_succ]; simp only [Matrix.mul_assoc],
        hWpinv_Fp, nonsing_inv_mul J hJ_det, Matrix.mul_one]
    exact ⟨by rw [hΔ_next, mulVec_add, h1, h2], by rw [skDecoderStat_succ, skDecoderStatStep,
      ih_w, hΔ_next, mulVec_add, hJ_step, mulVec_mulVec, sub_sub]⟩

private lemma ModalRefinementCtx.loewner_sandwich (hd : MRC)
    (hschurLMI : schurLMI F H Kp Ψ P Γ Sigmahat = 0) (k : ℕ) :
    let W := U * T; let W_pinv := modalLeftPseudoInverse W; let KY := gainY F H Kp Ψ P Γ Sigmahat
    let Htilde := activeFeedbackH H Γ Sigmahat; let JY := W_pinv * (F - KY * Htilde) * W
    let BY := W_pinv * (Kp - KY); let Ξ_k := refinementCovSeq JY BY Ψ k
    Ξ_k.PosSemidef ∧ (W_pinv * Sigmahat * W_pinvᵀ - Ξ_k).PosSemidef := by
  intro W W_pinv KY Htilde JY BY; set ΨY := psiY H Ψ P Γ Sigmahat
  obtain ⟨_, hHtilde_Sigma_Htilde, hΨY_KY⟩ := gain_diff_range_factor hd
  have hΨY_KYt : ΨY • KYᵀ = Htilde * Sigmahat * Fᵀ + Ψ • Kpᵀ := by
    simpa only [transpose_smul, transpose_add, transpose_mul, transpose_transpose,
      hd.sigma_isSymm.eq, Matrix.mul_assoc] using congrArg Matrix.transpose hΨY_KY
  have hSigma_lyap : Sigmahat =
      (F - KY * Htilde) * Sigmahat * (F - KY * Htilde)ᵀ + Ψ • ((Kp - KY) * (Kp - KY)ᵀ) := by
    have h0 := congrArg (· + Sigmahat) hschurLMI; rw [schurLMI_def, zero_add] at h0
    have hcross1 : KY * (Htilde * Sigmahat * Fᵀ) + Ψ • (KY * Kpᵀ) = ΨY • (KY * KYᵀ) := by
      rw [← Matrix.mul_smul, ← Matrix.mul_add, ← hΨY_KYt, Matrix.mul_smul]
    have hcross2 : (F * Sigmahat * Htildeᵀ) * KYᵀ + Ψ • (Kp * KYᵀ) = ΨY • (KY * KYᵀ) := by
      rw [← Matrix.smul_mul, ← Matrix.add_mul, ← hΨY_KY, Matrix.smul_mul]
    simp only [transpose_sub, transpose_mul, Matrix.sub_mul, Matrix.mul_sub, smul_sub]
    rw [← Matrix.mul_assoc (KY * Htilde * Sigmahat) Htildeᵀ KYᵀ,
      Matrix.mul_assoc (KY * Htilde) Sigmahat Htildeᵀ,
      Matrix.mul_assoc KY Htilde (Sigmahat * Htildeᵀ),
      ← Matrix.mul_assoc Htilde Sigmahat Htildeᵀ, hHtilde_Sigma_Htilde, mul_RMat, Matrix.smul_mul]
    ext i j; have hc1 := congrFun (congrFun hcross1 i) j
    have hc2 := congrFun (congrFun hcross2 i) j; have hs0 := congrFun (congrFun h0 i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ΨY, KY,
      Matrix.mul_assoc] at hc1 hc2 hs0 ⊢; linarith
  set S_W := W_pinv * Sigmahat * W_pinvᵀ
  have hSW_stein : S_W = JY * S_W * JYᵀ + Ψ • (BY * BYᵀ) := by
    dsimp only [S_W, JY, BY, W, W_pinv]; nth_rw 1 [hSigma_lyap]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, transpose_mul]; congr 1
    · nth_rw 1 [← hd.wwpinv_sigma, ← hd.sigma_wwpinvt]; simp only [transpose_mul, Matrix.mul_assoc]
    · simp only [transpose_mul, Matrix.mul_assoc]
  have hBY_psd : (Ψ • (BY * BYᵀ)).PosSemidef := by
    simpa only [Matrix.mul_one] using
      (posSemidef_mul_mul_transpose (PosDef.one (n := Fin 1) (R := ℝ)).posSemidef BY).smul hd.hΨ.le
  induction k with
  | zero => dsimp only; rw [refinementCovSeq_zero, sub_zero]
            exact ⟨PosSemidef.zero, posSemidef_mul_mul_transpose hd.sigma_psd W_pinv⟩
  | succ k ih =>
    rcases ih with ⟨ih_nn, ih_ub⟩
    exact ⟨by rw [refinementCovSeq_succ]; exact (posSemidef_mul_mul_transpose ih_nn JY).add hBY_psd,
      by rw [show S_W - refinementCovSeq JY BY Ψ (k + 1) =
            JY * (S_W - refinementCovSeq JY BY Ψ k) * JYᵀ by
          rw [refinementCovSeq_succ]; nth_rw 1 [hSW_stein]
          rw [Matrix.mul_sub, Matrix.sub_mul]; abel]
         exact posSemidef_mul_mul_transpose ih_ub JY⟩

private lemma modal_mismatch_unroll (hd : MRC) (hJ_unit : IsUnit J)
    (a : Fin r → ℝ) (e : ℕ → ℝ) (k : ℕ) :
    let W := U * T; let W_pinv := modalLeftPseudoInverse W; let KY := gainY F H Kp Ψ P Γ Sigmahat
    let Htilde := activeFeedbackH H Γ Sigmahat; let JY := W_pinv * (F - KY * Htilde) * W
    let BY := W_pinv * (Kp - KY); W_pinv *ᵥ skRefinementMismatch F H Kp KY Γ Sigmahat W a e k =
      (JY ^ k) *ᵥ a + ∑ m ∈ Finset.range k, ((JY ^ (k - 1 - m) * BY) *ᵥ fun _ : Fin 1 ↦ e m) := by
  intro W W_pinv KY Htilde JY BY; induction k with
  | zero => dsimp only [W_pinv, W]; rw [skRefinementMismatch_zero, pow_zero, Finset.range_zero,
      Finset.sum_empty, add_zero, one_mulVec, mulVec_mulVec,
      modalLeftPseudoInverse_mul_self hd.hUtU hd.hT_unit, one_mulVec]
  | succ k ih =>
    have hinv := (hd.effective_channel_inv hJ_unit a e k).1
    rw [skRefinementMismatch_succ, skRefinementMismatchStep, mulVec_add,
      show W_pinv *ᵥ ((F - KY * Htilde) *ᵥ skRefinementMismatch F H Kp KY Γ Sigmahat W a e k) =
          JY *ᵥ (W_pinv *ᵥ skRefinementMismatch F H Kp KY Γ Sigmahat W a e k) by
        dsimp only [W, W_pinv, KY, JY] at hinv ⊢; nth_rw 1 [← hinv]
        rw [mulVec_mulVec, mulVec_mulVec, mulVec_mulVec]; simp only [Matrix.mul_assoc],
      ih, mulVec_add, mulVec_mulVec, ← pow_succ', mulVec_sum, Nat.add_sub_cancel, add_assoc,
      Finset.sum_range_succ, Nat.sub_self, pow_zero, Matrix.one_mul, mulVec_mulVec]
    congr 2; refine Finset.sum_congr rfl fun m hm ↦ ?_; have hmk : m < k := Finset.mem_range.mp hm
    rw [mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ', show k - 1 - m + 1 = k - m by omega]

private lemma refinement_proj_entry_hasLaw (hd : MRC)
    (hschurLMI : schurLMI F H Kp Ψ P Γ Sigmahat = 0) (hJ_unit : IsUnit J)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {Prob : Measure Ω} {e : ℕ → Ω → ℝ}
    (he_indep : iIndepFun e Prob)
    (he_law : ∀ m : ℕ, HasLaw (e m) (gaussianReal 0 ⟨Ψ, hd.hΨ.le⟩) Prob)
    (a : Fin r → ℝ) (k : ℕ) {m : ℕ} (M : Matrix (Fin m) (Fin r) ℝ) (i : Fin m) :
    let W := U * T; let W_pinv := modalLeftPseudoInverse W; let KY := gainY F H Kp Ψ P Γ Sigmahat
    let Htilde := activeFeedbackH H Γ Sigmahat; let JY := W_pinv * (F - KY * Htilde) * W
    let BY := W_pinv * (Kp - KY); let Ξ_k := refinementCovSeq JY BY Ψ k
    HasLaw (fun ω ↦ ((M * W_pinv) *ᵥ
        skRefinementMismatch F H Kp KY Γ Sigmahat W a (fun s ↦ e s ω) k) i)
      (gaussianReal (((M * JY ^ k) *ᵥ a) i) ⟨(M * Ξ_k * Mᵀ) i i,
          psd_quad_mul_transpose_diag_nonneg (hd.loewner_sandwich hschurLMI k).1 M i⟩) Prob := by
  intro W W_pinv KY Htilde JY BY Ξ_k; let c : ℕ → ℝ := fun s ↦ (M * JY ^ (k - 1 - s) * BY) i 0
  have hsh := gaussianReal_add_const
    (linear_comb_iid_gaussianReal_hasLaw hd.hΨ.le he_indep he_law c k) (((M * JY ^ k) *ᵥ a) i)
  rw [zero_add,
    show (⟨∑ s ∈ Finset.range k, c s ^ 2 * Ψ, _⟩ : ℝ≥0) = ⟨(M * Ξ_k * Mᵀ) i i, _⟩ from
      NNReal.eq (refinementCovSeq_quad_eq_sum JY BY Ψ M i k).symm] at hsh
  refine hsh.congr (Eventually.of_forall fun ω ↦ ?_); dsimp only [c, W, W_pinv, KY, Htilde, JY, BY]
  rw [← mulVec_mulVec, modal_mismatch_unroll hd hJ_unit a (fun s ↦ e s ω) k, mulVec_add,
    Pi.add_apply, mulVec_sum, Finset.sum_apply, add_comm, mulVec_mulVec]
  congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc]; simp [mulVec, dotProduct, mul_comm]

private lemma ModalRefinementCtx.gaussian_law (hd : MRC)
    (hschurLMI : schurLMI F H Kp Ψ P Γ Sigmahat = 0) (hJ_unit : IsUnit J)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {Prob : Measure Ω} {e : ℕ → Ω → ℝ}
    (he_indep : iIndepFun e Prob)
    (he_law : ∀ m : ℕ, HasLaw (e m) (gaussianReal 0 ⟨Ψ, hd.hΨ.le⟩) Prob)
    (a : Fin r → ℝ) (k : ℕ) (j : Fin r) :
    let W := U * T; let W_pinv := modalLeftPseudoInverse W; let KY := gainY F H Kp Ψ P Γ Sigmahat
    let Htilde := activeFeedbackH H Γ Sigmahat; let JY := W_pinv * (F - KY * Htilde) * W
    let BY := W_pinv * (Kp - KY); let Ξ_k := refinementCovSeq JY BY Ψ k
    let μ_jk := -(((J⁻¹ ^ k * JY ^ k) *ᵥ a) j)
    ∃ v_jk : ℝ≥0, (v_jk : ℝ) = (J⁻¹ ^ k * Ξ_k * (J⁻¹ ^ k)ᵀ) j j ∧
      HasLaw (fun ω ↦ skDecoderStat F H Kp KY Γ Sigmahat W J a (fun m ↦ e m ω) k j - a j)
        (gaussianReal μ_jk v_jk) Prob := by
  intro W W_pinv KY Htilde JY BY Ξ_k μ_jk; refine ⟨⟨(J⁻¹ ^ k * Ξ_k * (J⁻¹ ^ k)ᵀ) j j,
    psd_quad_mul_transpose_diag_nonneg (hd.loewner_sandwich hschurLMI k).1 (J⁻¹ ^ k) j⟩, rfl, ?_⟩
  have hproj := refinement_proj_entry_hasLaw hd hschurLMI hJ_unit he_indep he_law a k (-J⁻¹ ^ k) j
  simp only [Matrix.neg_mul, neg_mulVec, Pi.neg_apply, transpose_neg, Matrix.mul_neg, neg_neg]
    at hproj
  refine hproj.congr (Eventually.of_forall fun ω ↦ ?_); dsimp only [W, KY]
  rw [congrFun (hd.effective_channel_inv hJ_unit a (fun m ↦ e m ω) k).2 j, Pi.sub_apply,
    sub_sub_cancel_left]

end ModalHelpers

section EffectiveChannelPublic

variable {d r : ℕ} {F : Matrix (Fin d) (Fin d) ℝ} {H : Matrix (Fin 1) (Fin d) ℝ}
  {Kp : Matrix (Fin d) (Fin 1) ℝ} {Ψ P : ℝ} {Γ : Matrix (Fin 1) (Fin d) ℝ}
  {Sigmahat : Matrix (Fin d) (Fin d) ℝ} {U : Matrix (Fin d) (Fin r) ℝ}
  {Lambda T J : Matrix (Fin r) (Fin r) ℝ}

/-- Modal feedback covariance projection identity: for $W = U T$ with $U \Lambda U^\top =
\widehat{\Sigma}$ and $\widehat{\Sigma}^\dagger = U \Lambda^{-1} U^\top$, pulling back
$W^\dagger \widehat{\Sigma} W^{\dagger\top}$ through $\Gamma \widehat{\Sigma}^\dagger W$
recovers $\Gamma \widehat{\Sigma}^\dagger \Gamma^\top$. -/
theorem modal_feedback_cov_identity (hUtU : Uᵀ * U = 1) (hLambda_pos : Lambda.PosDef)
    (hSigma_fac : Sigmahat = U * Lambda * Uᵀ)
    (hSigma_pinv : Sigmahat.hermitianPseudoInverse = U * Lambda⁻¹ * Uᵀ) (hT_unit : IsUnit T) :
    let W := U * T; let W_pinv := modalLeftPseudoInverse W
    let g_row := Γ * Sigmahat.hermitianPseudoInverse * W
    g_row * (W_pinv * Sigmahat * W_pinvᵀ) * g_rowᵀ =
      Γ * Sigmahat.hermitianPseudoInverse * Γᵀ := by
  intro W W_pinv g_row
  have hSigma_symm : Sigmahat.IsSymm := by
    rw [hSigma_fac, IsSymm, transpose_mul, transpose_mul, transpose_transpose,
      hLambda_pos.isHermitian.isSymm.eq, Matrix.mul_assoc]
  have hpinv_tr : Sigmahat.hermitianPseudoInverseᵀ = Sigmahat.hermitianPseudoInverse := by
    rw [hSigma_pinv, transpose_mul, transpose_mul, transpose_transpose,
      hLambda_pos.inv.isHermitian.isSymm.eq, Matrix.mul_assoc]
  have hww_sigma : (W * W_pinv) * Sigmahat = Sigmahat := by
    rw [show W * W_pinv = U * Uᵀ from self_mul_modalLeftPseudoInverse hUtU hT_unit, hSigma_fac]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hUtU, Matrix.one_mul]
  have hsigma_wwt : Sigmahat * (W * W_pinv)ᵀ = Sigmahat := by
    simpa only [transpose_mul, hSigma_symm.eq, Matrix.mul_assoc] using congrArg
      Matrix.transpose hww_sigma
  have hpinv_idem :
      Sigmahat.hermitianPseudoInverse * Sigmahat * Sigmahat.hermitianPseudoInverse =
        Sigmahat.hermitianPseudoInverse := by
    rw [hSigma_pinv, hSigma_fac]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hUtU,
      Matrix.one_mul, ← Matrix.mul_assoc Lambda⁻¹,
      nonsing_inv_mul Lambda hLambda_pos.det_pos.ne'.isUnit, Matrix.one_mul]
  calc g_row * (W_pinv * Sigmahat * W_pinvᵀ) * g_rowᵀ
      = Γ * Sigmahat.hermitianPseudoInverse * ((W * W_pinv) * Sigmahat) *
          (W * W_pinv)ᵀ * Sigmahat.hermitianPseudoInverseᵀ * Γᵀ := by
        dsimp only [g_row]; simp only [transpose_mul, Matrix.mul_assoc]
    _ = Γ * Sigmahat.hermitianPseudoInverse * (Sigmahat * (W * W_pinv)ᵀ) *
          Sigmahat.hermitianPseudoInverseᵀ * Γᵀ := by
        rw [hww_sigma]; simp only [Matrix.mul_assoc]
    _ = Γ * Sigmahat.hermitianPseudoInverse * Γᵀ := by
        rw [hsigma_wwt, hpinv_tr, Matrix.mul_assoc Γ, Matrix.mul_assoc Γ, hpinv_idem]

variable (hQ : (decisionMatrix P Γ Sigmahat).PosSemidef) (hΨ : 0 < Ψ)
  (hM0 : feedbackIndepVar P Γ Sigmahat = 0) (hUtU : Uᵀ * U = 1) (hLambda_pos : Lambda.PosDef)
  (hSigma_fac : Sigmahat = U * Lambda * Uᵀ) (hSigma_range : U * Uᵀ = Sigmahat.hermitianRangeProj)
  (hSigma_pinv : Sigmahat.hermitianPseudoInverse = U * Lambda⁻¹ * Uᵀ) (hT_unit : IsUnit T)
  (hFpW : activeClosedLoopFp F H Kp Γ Sigmahat * (U * T) = (U * T) * J)

include hQ hΨ hM0 hUtU hLambda_pos hSigma_fac hSigma_range hSigma_pinv hT_unit hFpW

local notation "MRC" => ModalRefinementCtx F H Kp Ψ P Γ Sigmahat U Lambda T J

/-- Throughout the refinement phase, the encoder–decoder mismatch remains in the active modal
subspace ($\Delta_{d+1+k} = W W^\dagger \Delta_{d+1+k}$) and the decoder statistic satisfies
$\mathbf{w}_{d+1+k} = \mathbf{a} - J^{-k} W^\dagger \Delta_{d+1+k}$. -/
theorem effective_channel_invariant (hJ_unit : IsUnit J) (a : Fin r → ℝ) (e : ℕ → ℝ) (k : ℕ) :
    let W := U * T; let W_pinv := modalLeftPseudoInverse W; let KY := gainY F H Kp Ψ P Γ Sigmahat
    let Δ := skRefinementMismatch F H Kp KY Γ Sigmahat W a e k
    let w := skDecoderStat F H Kp KY Γ Sigmahat W J a e k
    (W * W_pinv) *ᵥ Δ = Δ ∧ w = a - ((J⁻¹ ^ k * W_pinv) *ᵥ Δ) :=
  (⟨hQ, hΨ, hM0, hUtU, hLambda_pos, hSigma_fac, hSigma_range, hSigma_pinv, hT_unit, hFpW⟩ :
    MRC).effective_channel_inv hJ_unit a e k

/-- Loewner covariance sandwich $0 \preceq \Xi_k \preceq W^\dagger \widehat{\Sigma} W^{\dagger\top}$
for every refinement step $k \in \mathbb{N}$ when $\mathrm{Schur}(\mathcal{L}(Q)) = 0$. -/
theorem refinementCovSeq_loewner_sandwich
    (hschurLMI : schurLMI F H Kp Ψ P Γ Sigmahat = 0) (k : ℕ) :
    let W := U * T; let W_pinv := modalLeftPseudoInverse W; let KY := gainY F H Kp Ψ P Γ Sigmahat
    let Htilde := activeFeedbackH H Γ Sigmahat; let JY := W_pinv * (F - KY * Htilde) * W
    let BY := W_pinv * (Kp - KY); let Ξ_k := refinementCovSeq JY BY Ψ k
    Ξ_k.PosSemidef ∧ (W_pinv * Sigmahat * W_pinvᵀ - Ξ_k).PosSemidef :=
  (⟨hQ, hΨ, hM0, hUtU, hLambda_pos, hSigma_fac, hSigma_range, hSigma_pinv, hT_unit, hFpW⟩ :
    MRC).loewner_sandwich hschurLMI k

/-- Under i.i.d. innovations $e_m \sim \mathcal{N}(0, \Psi)$, any linear projection
$(M W^\dagger \Delta_{d+1+k})_i$ of the modal refinement mismatch is Gaussian with mean
$(M J_Y^k \mathbf{a})_i$ and variance $(M \Xi_k M^\top)_{i,i}$. -/
theorem effective_channel_proj_hasLaw (hschurLMI : schurLMI F H Kp Ψ P Γ Sigmahat = 0)
    (hJ_unit : IsUnit J) {Ω : Type*} {mΩ : MeasurableSpace Ω} {Prob : Measure Ω} {e : ℕ → Ω → ℝ}
    (he_indep : iIndepFun e Prob) (he_law : ∀ m : ℕ, HasLaw (e m) (gaussianReal 0 ⟨Ψ, hΨ.le⟩) Prob)
    (a : Fin r → ℝ) (k : ℕ) {m : ℕ} (M : Matrix (Fin m) (Fin r) ℝ) (i : Fin m) :
    let W := U * T; let W_pinv := modalLeftPseudoInverse W; let KY := gainY F H Kp Ψ P Γ Sigmahat
    let Htilde := activeFeedbackH H Γ Sigmahat; let JY := W_pinv * (F - KY * Htilde) * W
    let BY := W_pinv * (Kp - KY); let Ξ_k := refinementCovSeq JY BY Ψ k
    HasLaw (fun ω ↦ ((M * W_pinv) *ᵥ
        skRefinementMismatch F H Kp KY Γ Sigmahat W a (fun s ↦ e s ω) k) i)
      (gaussianReal (((M * JY ^ k) *ᵥ a) i) ⟨(M * Ξ_k * Mᵀ) i i,
          psd_quad_mul_transpose_diag_nonneg
            (refinementCovSeq_loewner_sandwich hQ hΨ hM0 hUtU hLambda_pos hSigma_fac hSigma_range
              hSigma_pinv hT_unit hFpW hschurLMI k).1 M i⟩) Prob :=
  refinement_proj_entry_hasLaw
    ⟨hQ, hΨ, hM0, hUtU, hLambda_pos, hSigma_fac, hSigma_range, hSigma_pinv, hT_unit, hFpW⟩
    hschurLMI hJ_unit he_indep he_law a k M i

/-- For i.i.d. innovations $e_m \sim \mathcal{N}(0, \Psi)$, the centered decoder statistic
$(\mathbf{w}_{d+1+k} - \mathbf{a})_j$ is distributed as
$\mathcal{N}(-(J^{-k} J_Y^k \mathbf{a})_j, (J^{-k} \Xi_k J^{-k\top})_{j,j})$. -/
theorem effective_channel_gaussian_law (hschurLMI : schurLMI F H Kp Ψ P Γ Sigmahat = 0)
    (hJ_unit : IsUnit J) {Ω : Type*} {mΩ : MeasurableSpace Ω} {Prob : Measure Ω} {e : ℕ → Ω → ℝ}
    (he_indep : iIndepFun e Prob) (he_law : ∀ m : ℕ, HasLaw (e m) (gaussianReal 0 ⟨Ψ, hΨ.le⟩) Prob)
    (a : Fin r → ℝ) (k : ℕ) (j : Fin r) :
    let W := U * T; let W_pinv := modalLeftPseudoInverse W; let KY := gainY F H Kp Ψ P Γ Sigmahat
    let Htilde := activeFeedbackH H Γ Sigmahat; let JY := W_pinv * (F - KY * Htilde) * W
    let BY := W_pinv * (Kp - KY); let Ξ_k := refinementCovSeq JY BY Ψ k
    let μ_jk := -(((J⁻¹ ^ k * JY ^ k) *ᵥ a) j)
    ∃ v_jk : ℝ≥0, (v_jk : ℝ) = (J⁻¹ ^ k * Ξ_k * (J⁻¹ ^ k)ᵀ) j j ∧
      HasLaw (fun ω ↦ skDecoderStat F H Kp KY Γ Sigmahat W J a (fun m ↦ e m ω) k j - a j)
        (gaussianReal μ_jk v_jk) Prob :=
  (⟨hQ, hΨ, hM0, hUtU, hLambda_pos, hSigma_fac, hSigma_range, hSigma_pinv, hT_unit, hFpW⟩ :
    MRC).gaussian_law hschurLMI hJ_unit he_indep he_law a k j

end EffectiveChannelPublic

end Papers.arxiv_2609_12069
