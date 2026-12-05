module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ionel Popescu and Tushar Vaidya,
"Rank-One Fluctuations in Averaging-Learning Dynamics", arXiv:2607.18690 (v1),
https://arxiv.org/abs/2607.18690. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
Section 5). Modifications: mathematical statements and proofs translated and
formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2607_18690.BackwardProductLimit
public import Papers.arxiv_2607_18690.CesaroGaussian
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2607_18690.SummablePerturbations

/-!
# Rank-One Central Limit Theorem for Averaging-Learning Dynamics

Formalization of Section 5 of Ionel Popescu and Tushar Vaidya, *Rank-One Fluctuations in
Averaging-Learning Dynamics* (`arXiv:2607.18690v1`), covering both proof mechanisms for the
central limit theorem and an explicit two-agent non-Gaussian Rademacher witness.

1. **Scalar projection and transverse disagreement identities**:
   consensus projection $Y_t = \nu_{t+1} X_t$ (`scalarProjection`), telescoped perturbation
   expansion via $\nu_s = \nu_{s+1} B_s$, transverse decomposition
   $X_t - Y_t \mathbf{1} = R_t - (\nu_{t+1} R_t)\mathbf{1}$, and centered formulas for
   $X_t - \mathbb{E}[X_t]$ and $Y_t - \mathbb{E}[Y_t]$.
2. **First proof — finite-time covariance matrix identity and rank-one covariance asymptotics**:
   $\Gamma_t = \sum_{s=1}^t (B_{t:s+1}\mathcal{E}_s)\Sigma(B_{t:s+1}\mathcal{E}_s)^\top$ and
   $t^{-1}\Gamma_t \to \sigma^2 J$ with
   $\sigma^2 = \mathrm{Tr}(\mathcal{C}\mathcal{E}_\infty\Sigma\mathcal{E}_\infty^\top)$ and
   $J = \mathbf{1}\mathbf{1}^\top$.
3. **Second proof — transverse $L^1$/in-probability vanishing and Slutsky lifting**:
   diffusive-scale $L^1$ and in-probability negligibility of the transverse residual, weak and
   distributional convergence to $N(0, \sigma^2 J)$ with agreement-line support, and end-to-end
   specializations to row-stochastic averaging and learning-source matrices (where
   `HasBoundedLearningNorm E` and `HasBoundedSystemNorm B` hold automatically).
4. **Concrete two-agent (`Fin 2`) Rademacher witness**:
   joint verification of all hypotheses, limiting weights $(1/2, 1/2)$, $\sigma^2 = 1/32$, weak
   convergence to $N(0, (1/32) J)$, and exact topological support equal to `agreementLine (Fin 2)`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2607_18690`.

* `hasBoundedLearningNorm_of_tendsto`, `hasBoundedSystemNorm_learningSystemMatrix`
* `scalarProjection`, `scalarProjection_def`, `scalarProjection_zero`,
  `scalarProjection_succ`, `scalarProjection_eq_add_sum`,
  `averagingLearningSeq_sub_scalarProjection_smul_one`,
  `norm_averagingLearningSeq_sub_scalarProjection_smul_one_le`
* `averagingLearningSeq_sub_integral_eq_sum`,
  `scalarProjection_sub_integral_eq_sum`,
  `covMatrix_averagingLearningSeq_eq_sum`,
  `tendsto_cesaro_backwardProd_covSum`,
  `tendsto_inv_smul_covMatrix_averagingLearningSeq`
* `tendsto_inv_sqrt_mul_integral_norm_sub_scalarProjection`,
  `tendsto_integral_norm_centered_sub_scalarProjection`,
  `tendstoInMeasure_centered_sub_scalarProjection`
* `tendsto_probabilityMeasure_centered_averagingLearningSeq`,
  `tendstoInDistribution_centered_averagingLearningSeq`,
  `fluctuation_clt_and_line_support`,
  `tendsto_probabilityMeasure_centered_avm2`,
  `tendstoInDistribution_centered_avm2`,
  `finTwo_rademacher_averagingLearning_clt`

## Source correspondence

* Section 5, Theorem 5.2 (Eqs. (5.1)–(5.2)):
  * First proof: `averagingLearningSeq_sub_integral_eq_sum`,
    `covMatrix_averagingLearningSeq_eq_sum`,
    `tendsto_cesaro_backwardProd_covSum`,
    `tendsto_inv_smul_covMatrix_averagingLearningSeq`.
  * Second proof and line support: `scalarProjection`, `scalarProjection_eq_add_sum`,
    `averagingLearningSeq_sub_scalarProjection_smul_one`,
    `norm_averagingLearningSeq_sub_scalarProjection_smul_one_le`,
    `scalarProjection_sub_integral_eq_sum`,
    `tendsto_inv_sqrt_mul_integral_norm_sub_scalarProjection`,
    `tendsto_integral_norm_centered_sub_scalarProjection`,
    `tendstoInMeasure_centered_sub_scalarProjection`,
    `tendsto_probabilityMeasure_centered_averagingLearningSeq`,
    `tendstoInDistribution_centered_averagingLearningSeq`,
    `fluctuation_clt_and_line_support`.
  * Endogenous recursion (Eqs. (1.2)–(1.3)) and witness:
    `hasBoundedLearningNorm_of_tendsto`, `hasBoundedSystemNorm_learningSystemMatrix`,
    `tendsto_probabilityMeasure_centered_avm2`,
    `tendstoInDistribution_centered_avm2`,
    `finTwo_rademacher_averagingLearning_clt`.
-/

@[expose] public section

open Filter MeasureTheory Matrix
open scoped BigOperators ENNReal Matrix Matrix.Norms.Operator NNReal Topology

namespace Papers.arxiv_2607_18690

/-! ### 1. Automatic Norm Bounds, Scalar Projection, and Transverse Identities -/

section NormBounds

variable {ι : Type*} [Fintype ι]

/-- Any convergent sequence of learning matrices `E t → E_infty` has uniformly bounded `ℓ^∞`
operator norm (`HasBoundedLearningNorm E`). -/
theorem hasBoundedLearningNorm_of_tendsto {E : ℕ → Matrix ι ι ℝ} {E_infty : Matrix ι ι ℝ}
    (hE : Tendsto E atTop (𝓝 E_infty)) :
    HasBoundedLearningNorm E := by
  rw [hasBoundedLearningNorm_def]
  exact ((continuous_norm.tendsto E_infty).comp hE).bddAbove_range.mono
    (Set.image_subset_range _ _)

private lemma linfty_opNorm_le_one_of_mem_rowStochastic [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M ∈ rowStochastic ℝ ι) : ‖M‖ ≤ 1 := by
  rw [Matrix.linfty_opNorm_def]
  have hsup : (Finset.univ.sup fun i : ι ↦ ∑ j : ι, ‖M i j‖₊) ≤ 1 := by
    refine Finset.sup_le fun i _ ↦ ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_sum, NNReal.coe_one]
    have hrow : ∑ j : ι, (‖M i j‖₊ : ℝ) = ∑ j : ι, M i j :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [coe_nnNorm, Real.norm_of_nonneg (nonneg_of_mem_rowStochastic hM)]
    rw [hrow, sum_row_of_mem_rowStochastic hM i]
  exact_mod_cast hsup

/-- If `A t` and `Δ t` are row-stochastic (`t ≥ 1`), `B t = learningSystemMatrix (A t) (Δ t) (E t)`
(`t ≥ 1`), and `HasBoundedLearningNorm E`, then `HasBoundedSystemNorm B` holds automatically. -/
theorem hasBoundedSystemNorm_learningSystemMatrix [DecidableEq ι]
    {A Δ B E : ℕ → Matrix ι ι ℝ}
    (hA_stoch : ∀ t ≥ 1, A t ∈ rowStochastic ℝ ι)
    (hΔ_stoch : ∀ t ≥ 1, Δ t ∈ rowStochastic ℝ ι)
    (hB : ∀ t ≥ 1, B t = learningSystemMatrix (A t) (Δ t) (E t))
    (hK : HasBoundedLearningNorm E) :
    HasBoundedSystemNorm B := by
  obtain ⟨K, hK0, hEK⟩ := hasBoundedLearningNorm_iff.mp hK
  rw [hasBoundedSystemNorm_iff]
  refine ⟨1 + 2 * K, by linarith, fun t ht ↦ ?_⟩
  rw [hB t ht, learningSystemMatrix_def]
  have hA1 : ‖A t‖ ≤ 1 := linfty_opNorm_le_one_of_mem_rowStochastic (hA_stoch t ht)
  have hΔ1 : ‖Δ t‖ ≤ 1 := linfty_opNorm_le_one_of_mem_rowStochastic (hΔ_stoch t ht)
  have hI1 : ‖(1 : Matrix ι ι ℝ)‖ ≤ 1 :=
    linfty_opNorm_le_one_of_mem_rowStochastic (Submonoid.one_mem _)
  have hsub : ‖Δ t - 1‖ ≤ 2 := (norm_sub_le (Δ t) 1).trans (by linarith)
  calc
    ‖A t + E t * (Δ t - 1)‖ ≤ ‖A t‖ + ‖E t‖ * ‖Δ t - 1‖ :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _))
    _ ≤ 1 + K * 2 := add_le_add hA1 (mul_le_mul (hEK t ht) hsub (norm_nonneg _) hK0)
    _ = 1 + 2 * K := by ring

end NormBounds

section ScalarProjection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Effective scalar consensus projection
`limitRowWeight B (t + 1) ⬝ᵥ averagingLearningSeq B E X₀ γ t` at step `t`. -/
noncomputable def scalarProjection (B E : ℕ → Matrix ι ι ℝ) (X₀ : ι → ℝ) (γ : ℕ → ι → ℝ)
    (t : ℕ) : ℝ :=
  limitRowWeight B (t + 1) ⬝ᵥ averagingLearningSeq B E X₀ γ t

theorem scalarProjection_def (B E : ℕ → Matrix ι ι ℝ) (X₀ : ι → ℝ) (γ : ℕ → ι → ℝ) (t : ℕ) :
    scalarProjection B E X₀ γ t =
      limitRowWeight B (t + 1) ⬝ᵥ averagingLearningSeq B E X₀ γ t := rfl

@[simp, grind =]
theorem scalarProjection_zero (B E : ℕ → Matrix ι ι ℝ) (X₀ : ι → ℝ) (γ : ℕ → ι → ℝ) :
    scalarProjection B E X₀ γ 0 = limitRowWeight B 1 ⬝ᵥ X₀ := rfl

section Nonempty

variable [Nonempty ι]

/-- Single-step recursion for `scalarProjection` derived from row-weight consistency
`limitRowWeight B (t + 1) = limitRowWeight B (t + 2) ᵥ* B (t + 1)`. -/
theorem scalarProjection_succ {B : ℕ → Matrix ι ι ℝ}
    (hB1 : ∀ t ≥ 1, B t *ᵥ 1 = 1) (hA : HasUniformDobrushinSum B)
    (hL : HasBoundedSystemNorm B) (E : ℕ → Matrix ι ι ℝ) (X₀ : ι → ℝ) (γ : ℕ → ι → ℝ)
    (t : ℕ) :
    scalarProjection B E X₀ γ (t + 1) =
      scalarProjection B E X₀ γ t +
        limitRowWeight B (t + 2) ⬝ᵥ (E (t + 1) *ᵥ γ (t + 1)) := by
  rw [scalarProjection_def, averagingLearningSeq_succ, dotProduct_add, dotProduct_mulVec,
    ← limitRowWeight_eq_vecMul hB1 hA hL (Nat.succ_pos t), ← scalarProjection_def]

/-- Exact telescoped representation of `scalarProjection B E X₀ γ t` as an initial projection plus
the sum of projected perturbations `∑_{s = 1}^t limitRowWeight B (s + 1) ⬝ᵥ (E s *ᵥ γ s)`. -/
theorem scalarProjection_eq_add_sum {B : ℕ → Matrix ι ι ℝ}
    (hB1 : ∀ t ≥ 1, B t *ᵥ 1 = 1) (hA : HasUniformDobrushinSum B)
    (hL : HasBoundedSystemNorm B) (E : ℕ → Matrix ι ι ℝ) (X₀ : ι → ℝ) (γ : ℕ → ι → ℝ)
    (t : ℕ) :
    scalarProjection B E X₀ γ t =
      limitRowWeight B 1 ⬝ᵥ X₀ +
        ∑ s ∈ Finset.Icc 1 t, limitRowWeight B (s + 1) ⬝ᵥ (E s *ᵥ γ s) := by
  induction t with
  | zero =>
    rw [scalarProjection_zero, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty,
      add_zero]
  | succ t ih =>
    have hicc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [scalarProjection_succ hB1 hA hL E X₀ γ t, ih, hicc, Finset.sum_insert (by simp)]
    ring

/-- Transverse decomposition `X_t - Y_t • 1 = R_t - (ν_{t+1} ⬝ᵥ R_t) • 1` expressing the residual
off the scalar consensus projection purely in terms of `disagreementPart (X_t)`. -/
theorem averagingLearningSeq_sub_scalarProjection_smul_one {B : ℕ → Matrix ι ι ℝ}
    (hB1 : ∀ t ≥ 1, B t *ᵥ 1 = 1) (hA : HasUniformDobrushinSum B)
    (hL : HasBoundedSystemNorm B) (E : ℕ → Matrix ι ι ℝ) (X₀ : ι → ℝ) (γ : ℕ → ι → ℝ)
    (t : ℕ) :
    averagingLearningSeq B E X₀ γ t - scalarProjection B E X₀ γ t • (1 : ι → ℝ) =
      disagreementPart (averagingLearningSeq B E X₀ γ t) -
        (limitRowWeight B (t + 1) ⬝ᵥ
          disagreementPart (averagingLearningSeq B E X₀ γ t)) • (1 : ι → ℝ) := by
  have hY : scalarProjection B E X₀ γ t =
      vecMean (averagingLearningSeq B E X₀ γ t) +
        limitRowWeight B (t + 1) ⬝ᵥ disagreementPart (averagingLearningSeq B E X₀ γ t) := by
    rw [scalarProjection_def]
    conv_lhs => rw [eq_vecMean_smul_add_disagreementPart (averagingLearningSeq B E X₀ γ t)]
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul,
      limitRowWeight_dotProduct_one hB1 hA hL (Nat.succ_pos t), mul_one]
  conv_lhs => rw [eq_vecMean_smul_add_disagreementPart (averagingLearningSeq B E X₀ γ t)]
  rw [hY, add_smul]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  ring

/-- Supremum-norm bound on `X_t - Y_t • 1` in terms of `‖limitRowWeight B (t + 1)‖` and
`‖disagreementPart (X_t)‖`. -/
theorem norm_averagingLearningSeq_sub_scalarProjection_smul_one_le {B : ℕ → Matrix ι ι ℝ}
    (hB1 : ∀ t ≥ 1, B t *ᵥ 1 = 1) (hA : HasUniformDobrushinSum B)
    (hL : HasBoundedSystemNorm B) (E : ℕ → Matrix ι ι ℝ) (X₀ : ι → ℝ) (γ : ℕ → ι → ℝ)
    (t : ℕ) :
    ‖averagingLearningSeq B E X₀ γ t - scalarProjection B E X₀ γ t • (1 : ι → ℝ)‖ ≤
      (1 + (Fintype.card ι : ℝ) * ‖limitRowWeight B (t + 1)‖) *
        ‖disagreementPart (averagingLearningSeq B E X₀ γ t)‖ := by
  set Rt := disagreementPart (averagingLearningSeq B E X₀ γ t)
  set ν := limitRowWeight B (t + 1)
  have hdot : |ν ⬝ᵥ Rt| ≤ (Fintype.card ι : ℝ) * ‖ν‖ * ‖Rt‖ := by
    calc
      |ν ⬝ᵥ Rt| ≤ ∑ i : ι, |ν i * Rt i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, ‖ν‖ * ‖Rt‖ := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]
          exact mul_le_mul (norm_le_pi_norm ν i) (norm_le_pi_norm Rt i) (abs_nonneg _)
            (norm_nonneg ν)
      _ = (Fintype.card ι : ℝ) * ‖ν‖ * ‖Rt‖ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  rw [averagingLearningSeq_sub_scalarProjection_smul_one hB1 hA hL E X₀ γ t]
  calc
    ‖Rt - (ν ⬝ᵥ Rt) • (1 : ι → ℝ)‖ ≤ ‖Rt‖ + ‖(ν ⬝ᵥ Rt) • (1 : ι → ℝ)‖ := norm_sub_le _ _
    _ = ‖Rt‖ + |ν ⬝ᵥ Rt| := by rw [norm_smul, Real.norm_eq_abs, norm_one, mul_one]
    _ ≤ ‖Rt‖ + (Fintype.card ι : ℝ) * ‖ν‖ * ‖Rt‖ := add_le_add le_rfl hdot
    _ = (1 + (Fintype.card ι : ℝ) * ‖ν‖) * ‖Rt‖ := by ring

end Nonempty

end ScalarProjection

/-! ### 2. Centered Expansions, Finite-Time Covariance, and Rank-One Covariance Limit -/

section CovarianceMatrixHelpers

variable {ι : Type*} [Fintype ι]

private lemma linfty_opNorm_le_card_mul_of_entry_le (M : Matrix ι ι ℝ) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i j : ι, |M i j| ≤ b) : ‖M‖ ≤ (Fintype.card ι : ℝ) * b := by
  rw [Matrix.linfty_opNorm_def]
  have hcb : 0 ≤ (Fintype.card ι : ℝ) * b := mul_nonneg (Nat.cast_nonneg _) hb
  have hsup : (Finset.univ.sup fun i : ι ↦ ∑ j : ι, ‖M i j‖₊) ≤
      Real.toNNReal ((Fintype.card ι : ℝ) * b) := by
    refine Finset.sup_le fun i _ ↦ ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_sum, Real.coe_toNNReal _ hcb]
    calc
      ∑ j : ι, (‖M i j‖₊ : ℝ) = ∑ j : ι, |M i j| := by simp [coe_nnNorm, Real.norm_eq_abs]
      _ ≤ ∑ _j : ι, b := Finset.sum_le_sum fun j _ ↦ h i j
      _ = (Fintype.card ι : ℝ) * b := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (NNReal.coe_le_coe.mpr hsup).trans_eq (Real.coe_toNNReal _ hcb)

private lemma linfty_opNorm_transpose_le (M : Matrix ι ι ℝ) :
    ‖Mᵀ‖ ≤ (Fintype.card ι : ℝ) * ‖M‖ :=
  linfty_opNorm_le_card_mul_of_entry_le Mᵀ (norm_nonneg M) fun i j ↦ by
    simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_linfty_opNorm M j i

private lemma linfty_opNorm_limitBackwardMatrix_le [DecidableEq ι]
    (B : ℕ → Matrix ι ι ℝ) (u : ℕ) :
    ‖limitBackwardMatrix B u‖ ≤ (Fintype.card ι : ℝ) * ‖limitRowWeight B u‖ :=
  linfty_opNorm_le_card_mul_of_entry_le _ (norm_nonneg _) fun _ j ↦
    norm_le_pi_norm (limitRowWeight B u) j

private lemma limitBackwardMatrix_mul_transpose_eq_smul_onesMatrix [DecidableEq ι]
    (B : ℕ → Matrix ι ι ℝ) (Q : Matrix ι ι ℝ) (u : ℕ) :
    limitBackwardMatrix B u * Q * (limitBackwardMatrix B u)ᵀ =
      (limitRowWeight B u ⬝ᵥ (Q *ᵥ limitRowWeight B u)) • onesMatrix ι := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, limitBackwardMatrix_apply, Matrix.smul_apply,
    onesMatrix_apply, smul_eq_mul, mul_one, dotProduct, Matrix.mulVec, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

private lemma tendsto_zero_of_norm_tendsto_zero {M : ℕ → Matrix ι ι ℝ}
    (h : Tendsto (fun t ↦ ‖M t‖) atTop (𝓝 0)) :
    Tendsto M atTop (𝓝 0) :=
  tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
    squeeze_zero_norm (fun t ↦ Matrix.norm_apply_le_linfty_opNorm (M t) i j) h

end CovarianceMatrixHelpers

section DeterministicCovarianceAsymptotics

private lemma sum_Icc_pred_exp_neg_sub_le {c : ℝ} (hc : 0 < c) (t : ℕ) :
    ∑ s ∈ Finset.Icc 1 (t - 1), Real.exp (-c * ((t : ℝ) - s)) ≤ (1 - Real.exp (-c))⁻¹ := by
  have hρ0 : 0 ≤ Real.exp (-c) := (Real.exp_pos _).le
  have hgeom := hasSum_geometric_of_lt_one hρ0 (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc))
  have hbij : ∑ s ∈ Finset.Icc 1 (t - 1), Real.exp (-c * ((t : ℝ) - s)) =
      ∑ m ∈ Finset.Icc 1 (t - 1), (Real.exp (-c)) ^ m :=
    Finset.sum_bij (fun s _ ↦ t - s)
      (fun s hs ↦ by
        obtain ⟨_, _⟩ := Finset.mem_Icc.mp hs
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun _ hs₁ _ hs₂ _ ↦ by
        have := (Finset.mem_Icc.mp hs₁).2; have := (Finset.mem_Icc.mp hs₂).2; omega)
      (fun m hm ↦ by
        obtain ⟨_, _⟩ := Finset.mem_Icc.mp hm
        exact ⟨t - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun s hs ↦ by
        have hst : s ≤ t := (Finset.mem_Icc.mp hs).2.trans (Nat.sub_le t 1)
        rw [← Nat.cast_sub hst, mul_comm (-c), Real.exp_nat_mul])
  rw [hbij, ← hgeom.tsum_eq]
  exact hgeom.summable.sum_le_tsum _ fun m _ ↦ pow_nonneg hρ0 m

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private lemma norm_covCrossDiagTerm_le {B Q : ℕ → Matrix ι ι ℝ} {K_Q C₁ c : ℝ}
    (hKQ_nn : 0 ≤ K_Q) (hC₁_pos : 0 < C₁) (hc : 0 < c) (hQ_le : ∀ s : ℕ, ‖Q s‖ ≤ K_Q)
    {t s : ℕ} (hs : s ∈ Finset.Icc 1 (t - 1))
    (hWs : ‖backwardProd B t (s + 1) - limitBackwardMatrix B (s + 1)‖ ≤
      C₁ * Real.exp (-c * ((t : ℝ) - s))) :
    let W_ts := backwardProd B t (s + 1) - limitBackwardMatrix B (s + 1)
    let F_s1 := limitBackwardMatrix B (s + 1)
    let n_r : ℝ := Fintype.card ι
    ‖W_ts * Q s * F_s1ᵀ + F_s1 * Q s * W_tsᵀ + W_ts * Q s * W_tsᵀ‖ ≤
      (2 * n_r ^ 2 * K_Q * C₁) * ‖limitRowWeight B (s + 1)‖ * Real.exp (-c * ((t : ℝ) - s)) +
        (n_r * K_Q * C₁ ^ 2) * Real.exp (-c * ((t : ℝ) - s)) := by
  intro W_ts F_s1 n_r
  have hFs := linfty_opNorm_limitBackwardMatrix_le B (s + 1)
  have hFT : ‖F_s1ᵀ‖ ≤ n_r ^ 2 * ‖limitRowWeight B (s + 1)‖ :=
    (linfty_opNorm_transpose_le _).trans
      ((mul_le_mul_of_nonneg_left hFs (Nat.cast_nonneg _)).trans_eq (by ring))
  have hWT : ‖W_tsᵀ‖ ≤ n_r * (C₁ * Real.exp (-c * ((t : ℝ) - s))) :=
    (linfty_opNorm_transpose_le _).trans (mul_le_mul_of_nonneg_left hWs (Nat.cast_nonneg _))
  have hmul3 (X Y Z : Matrix ι ι ℝ) : ‖X * Y * Z‖ ≤ ‖X‖ * ‖Y‖ * ‖Z‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  have h1 : ‖W_ts * Q s * F_s1ᵀ‖ ≤
      n_r ^ 2 * K_Q * C₁ * ‖limitRowWeight B (s + 1)‖ * Real.exp (-c * ((t : ℝ) - s)) :=
    (hmul3 _ _ _).trans ((mul_le_mul (mul_le_mul hWs (hQ_le s) (norm_nonneg _) (by positivity))
      hFT (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have h2 : ‖F_s1 * Q s * W_tsᵀ‖ ≤
      n_r ^ 2 * K_Q * C₁ * ‖limitRowWeight B (s + 1)‖ * Real.exp (-c * ((t : ℝ) - s)) :=
    (hmul3 _ _ _).trans ((mul_le_mul (mul_le_mul hFs (hQ_le s) (norm_nonneg _) (by positivity))
      hWT (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hexp_le1 : Real.exp (-c * ((t : ℝ) - s)) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    have hst : (s : ℝ) ≤ t := Nat.cast_le.mpr ((Finset.mem_Icc.mp hs).2.trans (Nat.sub_le t 1))
    nlinarith
  have h3 : ‖W_ts * Q s * W_tsᵀ‖ ≤ (n_r * K_Q * C₁ ^ 2) * Real.exp (-c * ((t : ℝ) - s)) := by
    calc
      ‖W_ts * Q s * W_tsᵀ‖
          ≤ (C₁ * Real.exp (-c * ((t : ℝ) - s))) * K_Q *
              (n_r * (C₁ * Real.exp (-c * ((t : ℝ) - s)))) :=
        (hmul3 _ _ _).trans (mul_le_mul (mul_le_mul hWs (hQ_le s) (norm_nonneg _) (by positivity))
          hWT (norm_nonneg _) (by positivity))
      _ = (n_r * K_Q * C₁ ^ 2) * Real.exp (-c * ((t : ℝ) - s)) * Real.exp (-c * ((t : ℝ) - s)) := by
        ring
      _ ≤ (n_r * K_Q * C₁ ^ 2) * Real.exp (-c * ((t : ℝ) - s)) * 1 :=
        mul_le_mul_of_nonneg_left hexp_le1 (by positivity)
      _ = (n_r * K_Q * C₁ ^ 2) * Real.exp (-c * ((t : ℝ) - s)) := mul_one _
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)

private lemma tendsto_inv_smul_covRemainder_zero {B Q : ℕ → Matrix ι ι ℝ} {C_mat : Matrix ι ι ℝ}
    {K_Q C₁ c : ℝ} (hKQ_nn : 0 ≤ K_Q) (hC₁_pos : 0 < C₁) (hc : 0 < c)
    (hQ_le : ∀ s : ℕ, ‖Q s‖ ≤ K_Q)
    (hW_le : ∀ t s : ℕ, s ∈ Finset.Icc 1 (t - 1) →
      ‖backwardProd B t (s + 1) - limitBackwardMatrix B (s + 1)‖ ≤
        C₁ * Real.exp (-c * ((t : ℝ) - s)))
    (hC : Tendsto (fun t : ℕ ↦
      (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, vecMulVec (limitRowWeight B s) (limitRowWeight B s))
      atTop (𝓝 C_mat)) :
    let F := limitBackwardMatrix B
    let W := fun t s ↦ backwardProd B t (s + 1) - F (s + 1)
    Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ • (Q t + ∑ s ∈ Finset.Icc 1 (t - 1),
        (W t s * Q s * (F (s + 1))ᵀ + F (s + 1) * Q s * (W t s)ᵀ + W t s * Q s * (W t s)ᵀ)))
      atTop (𝓝 0) := by
  intro F W; refine tendsto_zero_of_norm_tendsto_zero ?_
  let ν : ℕ → ι → ℝ := limitRowWeight B
  let n_r : ℝ := Fintype.card ι
  let K_cross : ℝ := 2 * n_r ^ 2 * K_Q * C₁
  let K_diag : ℝ := n_r * K_Q * C₁ ^ 2
  have hKc_nn : 0 ≤ K_cross := by positivity
  have hKd_nn : 0 ≤ K_diag := by positivity
  let M_fold : ℕ → ℝ := fun t ↦ ((Finset.Icc 1 t).fold max 0 fun u ↦ ‖ν (u + 1)‖) / √(t : ℝ)
  let g_maj : ℕ → ℝ := fun t ↦ (t : ℝ)⁻¹ * (K_Q + K_diag * (1 - Real.exp (-c))⁻¹) +
    K_cross * (1 - Real.exp (-c))⁻¹ * ((√(t : ℝ))⁻¹ * M_fold t)
  have hinv : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hinv_sqrt : Tendsto (fun t : ℕ ↦ (√(t : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hmaj_tendsto : Tendsto g_maj atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * (K_Q + K_diag * (1 - Real.exp (-c))⁻¹))
        atTop (𝓝 0) := by
      rw [show (0 : ℝ) = 0 * (K_Q + K_diag * (1 - Real.exp (-c))⁻¹) by ring]; exact hinv.mul_const _
    have h2 : Tendsto (fun t : ℕ ↦ K_cross * (1 - Real.exp (-c))⁻¹ * ((√(t : ℝ))⁻¹ * M_fold t))
        atTop (𝓝 0) := by
      rw [show (0 : ℝ) = K_cross * (1 - Real.exp (-c))⁻¹ * (0 * 0) by ring]
      exact (hinv_sqrt.mul (tendsto_fold_max_norm_pi_succ_div_sqrt_zero hC)).const_mul _
    rw [show (0 : ℝ) = 0 + 0 by norm_num]; exact h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj_tendsto
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hsqrt_pos : 0 < √(t : ℝ) := Real.sqrt_pos.mpr ht_pos
  have hν_le_fold : ∀ s ∈ Finset.Icc 1 (t - 1), (t : ℝ)⁻¹ * ‖ν (s + 1)‖ ≤
      (√(t : ℝ))⁻¹ * M_fold t := fun s hs ↦ by
    have hs_t : s ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hs).1, (Finset.mem_Icc.mp hs).2.trans (Nat.sub_le t 1)⟩
    have hle_sup : ‖ν (s + 1)‖ / √(t : ℝ) ≤ M_fold t := by
      dsimp only [M_fold]; rw [← sup'_div_sqrt_eq_fold_max (a := fun u ↦ ‖ν (u + 1)‖)
        (fun _ _ ↦ norm_nonneg _) ht]
      exact Finset.le_sup' (fun u ↦ ‖ν (u + 1)‖ / √(t : ℝ)) hs_t
    rw [show (t : ℝ)⁻¹ * ‖ν (s + 1)‖ = (√(t : ℝ))⁻¹ * (‖ν (s + 1)‖ / √(t : ℝ)) by
      rw [div_eq_mul_inv, mul_left_comm, ← mul_inv, Real.mul_self_sqrt ht_pos.le, mul_comm]]
    exact mul_le_mul_of_nonneg_left hle_sup (inv_nonneg.mpr hsqrt_pos.le)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
  have hR_norm : ‖Q t + ∑ s ∈ Finset.Icc 1 (t - 1),
      (W t s * Q s * (F (s + 1))ᵀ + F (s + 1) * Q s * (W t s)ᵀ + W t s * Q s * (W t s)ᵀ)‖ ≤
      K_Q + ∑ s ∈ Finset.Icc 1 (t - 1),
        (K_cross * ‖ν (s + 1)‖ * Real.exp (-c * ((t : ℝ) - s)) +
          K_diag * Real.exp (-c * ((t : ℝ) - s))) :=
    (norm_add_le _ _).trans (add_le_add (hQ_le t) ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun s hs ↦
        norm_covCrossDiagTerm_le hKQ_nn hC₁_pos hc hQ_le hs (hW_le t s hs))))
  have hm_nn : 0 ≤ M_fold t := by
    dsimp only [M_fold]; rw [← sup'_div_sqrt_eq_fold_max (a := fun u ↦ ‖ν (u + 1)‖)
      (fun _ _ ↦ norm_nonneg _) ht]
    exact (div_nonneg (norm_nonneg _) hsqrt_pos.le).trans
      (Finset.le_sup' (fun u ↦ ‖ν (u + 1)‖ / √(t : ℝ)) (Finset.mem_Icc.mpr ⟨le_rfl, ht⟩))
  have hsum_cross : (t : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 (t - 1),
        K_cross * ‖ν (s + 1)‖ * Real.exp (-c * ((t : ℝ) - s)) ≤
      K_cross * (1 - Real.exp (-c))⁻¹ * ((√(t : ℝ))⁻¹ * M_fold t) := by
    rw [Finset.mul_sum]
    calc
      ∑ s ∈ Finset.Icc 1 (t - 1),
          (t : ℝ)⁻¹ * (K_cross * ‖ν (s + 1)‖ * Real.exp (-c * ((t : ℝ) - s)))
          ≤ ∑ s ∈ Finset.Icc 1 (t - 1),
              K_cross * ((√(t : ℝ))⁻¹ * M_fold t) * Real.exp (-c * ((t : ℝ) - s)) :=
        Finset.sum_le_sum fun s hs ↦ by
          rw [show (t : ℝ)⁻¹ * (K_cross * ‖ν (s + 1)‖ * Real.exp (-c * ((t : ℝ) - s))) =
              K_cross * ((t : ℝ)⁻¹ * ‖ν (s + 1)‖) * Real.exp (-c * ((t : ℝ) - s)) by ring]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hν_le_fold s hs) hKc_nn) (Real.exp_nonneg _)
      _ ≤ K_cross * ((√(t : ℝ))⁻¹ * M_fold t) * (1 - Real.exp (-c))⁻¹ := by
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (sum_Icc_pred_exp_neg_sub_le hc t)
          (mul_nonneg hKc_nn (mul_nonneg (inv_nonneg.mpr hsqrt_pos.le) hm_nn))
      _ = K_cross * (1 - Real.exp (-c))⁻¹ * ((√(t : ℝ))⁻¹ * M_fold t) := by ring
  have hsum_diag : ∑ s ∈ Finset.Icc 1 (t - 1), K_diag * Real.exp (-c * ((t : ℝ) - s)) ≤
      K_diag * (1 - Real.exp (-c))⁻¹ := by
    rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (sum_Icc_pred_exp_neg_sub_le hc t) hKd_nn
  have hd := mul_le_mul_of_nonneg_left hsum_diag (inv_nonneg.mpr ht_pos.le)
  refine (mul_le_mul_of_nonneg_left hR_norm (inv_nonneg.mpr ht_pos.le)).trans ?_
  rw [Finset.sum_add_distrib]; dsimp only [g_maj]; linarith

/-- Deterministic matrix Cesàro limit underlying the first proof of the fluctuation theorem:
under `B t *ᵥ 1 = 1` (`t ≥ 1`), `HasUniformDobrushinSum B`, `HasBoundedSystemNorm B`,
`E t → E_infty`, and Cesàro convergence
`(1 / t) • ∑_{s=1}^t vecMulVec (limitRowWeight B s) (limitRowWeight B s) → C_mat`, for every matrix
`S` the rescaled sum `(1 / t) • ∑_{s=1}^t (backwardProd B t (s + 1) * E s) * S *
(backwardProd B t (s + 1) * E s)ᵀ` converges to `asymptoticFluctuationVar C_mat E_infty S •
onesMatrix ι`. -/
theorem tendsto_cesaro_backwardProd_covSum {B E : ℕ → Matrix ι ι ℝ}
    {C_mat E_infty : Matrix ι ι ℝ}
    (hB1 : ∀ t ≥ 1, B t *ᵥ 1 = 1) (hA : HasUniformDobrushinSum B)
    (hL : HasBoundedSystemNorm B) (hE : Tendsto E atTop (𝓝 E_infty))
    (hC : Tendsto (fun t : ℕ ↦
      (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, vecMulVec (limitRowWeight B s) (limitRowWeight B s))
      atTop (𝓝 C_mat))
    (S : Matrix ι ι ℝ) :
    Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t,
        (backwardProd B t (s + 1) * E s) * S * (backwardProd B t (s + 1) * E s)ᵀ)
      atTop (𝓝 (asymptoticFluctuationVar C_mat E_infty S • onesMatrix ι)) := by
  let Q : ℕ → Matrix ι ι ℝ := fun s ↦ E s * S * (E s)ᵀ
  have hQ_tendsto : Tendsto Q atTop (𝓝 (E_infty * S * E_inftyᵀ)) := by
    have hmul1 : Continuous fun M : Matrix ι ι ℝ ↦ M * S :=
      continuous_pi fun i ↦ continuous_pi fun j ↦ by simp only [Matrix.mul_apply]; fun_prop
    have htr : Continuous fun M : Matrix ι ι ℝ ↦ Mᵀ :=
      continuous_pi fun i ↦ continuous_pi fun j ↦ by simp only [Matrix.transpose_apply]; fun_prop
    have hmul2 : Continuous fun p : Matrix ι ι ℝ × Matrix ι ι ℝ ↦ p.1 * p.2 :=
      continuous_pi fun i ↦ continuous_pi fun j ↦ by simp only [Matrix.mul_apply]; fun_prop
    exact (hmul2.tendsto (E_infty * S, E_inftyᵀ)).comp
      (((hmul1.tendsto E_infty).comp hE).prodMk_nhds ((htr.tendsto E_infty).comp hE))
  obtain ⟨M_Q, hM_Q⟩ := ((continuous_norm.tendsto _).comp hQ_tendsto).bddAbove_range
  let K_Q : ℝ := max M_Q 0
  have hQ_le : ∀ s : ℕ, ‖Q s‖ ≤ K_Q := fun s ↦ (hM_Q ⟨s, rfl⟩).trans (le_max_left _ _)
  obtain ⟨C₀, hC₀, c, hc, hW_exp⟩ := exists_norm_backwardProd_sub_limitBackwardMatrix_le hB1 hA hL
  let F : ℕ → Matrix ι ι ℝ := limitBackwardMatrix B
  let W : ℕ → ℕ → Matrix ι ι ℝ := fun t s ↦ backwardProd B t (s + 1) - F (s + 1)
  have hW_le : ∀ t s : ℕ, s ∈ Finset.Icc 1 (t - 1) →
      ‖W t s‖ ≤ (C₀ * Real.exp c) * Real.exp (-c * ((t : ℝ) - s)) := fun t s hs ↦ by
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp hs
    refine (hW_exp (s + 1) t (by omega) (by omega)).trans_eq ?_
    rw [show -c * ((t : ℝ) - ((s + 1 : ℕ) : ℝ)) = c + (-c * ((t : ℝ) - s)) by push_cast; ring,
      Real.exp_add]; ring
  let V : ℕ → Matrix ι ι ℝ := fun t ↦ ∑ s ∈ Finset.Icc 1 (t - 1), F (s + 1) * Q s * (F (s + 1))ᵀ
  have hV_tendsto : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ • V t) atTop
      (𝓝 (asymptoticFluctuationVar C_mat E_infty S • onesMatrix ι)) := by
    rw [asymptoticFluctuationVar_def]
    refine ((tendsto_cesaro_shifted_pred_quadForm (S := S) hE hC).smul_const (onesMatrix ι)).congr
      fun t ↦ ?_
    dsimp only [V, F]; simp_rw [limitBackwardMatrix_mul_transpose_eq_smul_onesMatrix B _ _]
    rw [← Finset.sum_smul, smul_smul]
  have hcomb := hV_tendsto.add (tendsto_inv_smul_covRemainder_zero (le_max_right _ _)
    (mul_pos hC₀ (Real.exp_pos _)) hc hQ_le hW_le hC)
  rw [add_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  rw [← smul_add]; congr 1
  have hsplit : Finset.Icc 1 t = insert t (Finset.Icc 1 (t - 1)) := by
    ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp; omega),
    show (backwardProd B t (t + 1) * E t) * S * (backwardProd B t (t + 1) * E t)ᵀ = Q t by
      rw [backwardProd_of_lt B (Nat.lt_succ_self t), Matrix.one_mul]]
  have hsum_decomp : ∑ s ∈ Finset.Icc 1 (t - 1),
      (backwardProd B t (s + 1) * E s) * S * (backwardProd B t (s + 1) * E s)ᵀ =
      V t + ∑ s ∈ Finset.Icc 1 (t - 1),
        (W t s * Q s * (F (s + 1))ᵀ + F (s + 1) * Q s * (W t s)ᵀ + W t s * Q s * (W t s)ᵀ) := by
    dsimp only [V]; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hBW : backwardProd B t (s + 1) = F (s + 1) + W t s := by dsimp only [W]; abel
    have hquad : (backwardProd B t (s + 1) * E s) * S * (backwardProd B t (s + 1) * E s)ᵀ =
        backwardProd B t (s + 1) * Q s * (backwardProd B t (s + 1))ᵀ := by
      dsimp only [Q]; rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    rw [hquad, hBW, Matrix.transpose_add]; noncomm_ring
  rw [hsum_decomp]; abel

end DeterministicCovarianceAsymptotics

open ProbabilityTheory

section LinearCLMHelpers

private noncomputable def mulVecCLM {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)

private noncomputable def dotMulVecCLM {ι : Type*} [Fintype ι] (u : ι → ℝ) (M : Matrix ι ι ℝ) :
    (ι → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ u ⬝ᵥ (M *ᵥ v)
      map_add' := fun x y ↦ by rw [mulVec_add, dotProduct_add]
      map_smul' := fun c x ↦ by rw [mulVec_smul, dotProduct_smul, RingHom.id_apply] }

private lemma norm_toLp_le_sqrt_card_mul_norm {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖WithLp.toLp 2 v‖ ≤ √(Fintype.card ι : ℝ) * ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
    EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc
    ∑ i : ι, (WithLp.toLp 2 v).ofLp i ^ 2
        ≤ ∑ _i : ι, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          change v i ^ 2 ≤ ‖v‖ ^ 2
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm v i) 2
    _ = (Fintype.card ι : ℝ) * ‖v‖ ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma integrable_averagingLearningSeq_of_identDistrib
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι]
    (B E : ℕ → Matrix ι ι ℝ) (X₀ : ι → ℝ) {γ : ℕ → Ω → ι → ℝ}
    (hident : ∀ t ≥ 1, IdentDistrib (γ t) (γ 1) P P) (hint : Integrable (γ 1) P) (t : ℕ) :
    Integrable (fun ω ↦ averagingLearningSeq B E X₀ (fun s ↦ γ s ω) t) P := by
  classical
  have heq : (fun ω ↦ averagingLearningSeq B E X₀ (fun s ↦ γ s ω) t) =
      fun ω ↦ backwardProd B t 1 *ᵥ X₀ +
        ∑ s ∈ Finset.Icc 1 t, mulVecCLM (backwardProd B t (s + 1) * E s) (γ s ω) := by
    ext ω i
    rw [averagingLearningSeq_eq_backwardProd_add_sum]
    simp only [mulVecCLM, LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, mulVec_mulVec]
  rw [heq]
  refine (integrable_const _).add (integrable_finsetSum _ fun s hs ↦ ?_)
  exact (mulVecCLM (backwardProd B t (s + 1) * E s)).integrable_comp
    ((hident s (Finset.mem_Icc.mp hs).1).integrable_iff.mpr hint)

private lemma integrable_centered_averagingLearningSeq_toLp
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι]
    (B E : ℕ → Matrix ι ι ℝ) (X₀ : ι → ℝ) {γ : ℕ → Ω → ι → ℝ}
    (hident : ∀ t ≥ 1, IdentDistrib (γ t) (γ 1) P P) (hint : Integrable (γ 1) P) (t : ℕ) :
    Integrable (fun ω ↦ (√(t : ℝ))⁻¹ • WithLp.toLp 2
      (averagingLearningSeq B E X₀ (fun s ↦ γ s ω) t -
        ∫ ω', averagingLearningSeq B E X₀ (fun s ↦ γ s ω') t ∂P)) P :=
  ((((EuclideanSpace.equiv ι ℝ).symm : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι).integrable_comp
    ((integrable_averagingLearningSeq_of_identDistrib B E X₀ hident hint t).sub
      (integrable_const _))).smul ((√(t : ℝ))⁻¹ : ℝ))

private lemma centered_clm_sum_eq
    {Ω ι F : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {γ : ℕ → Ω → ι → ℝ} (hident : ∀ t ≥ 1, IdentDistrib (γ t) (γ 1) P P)
    (hint : Integrable (γ 1) P) {t : ℕ} (c : F) (L : ℕ → (ι → ℝ) →L[ℝ] F) (Z : Ω → F)
    (hZ : ∀ ω', Z ω' = c + ∑ s ∈ Finset.Icc 1 t, L s (γ s ω')) (ω : Ω) :
    Z ω - ∫ ω', Z ω' ∂P = ∑ s ∈ Finset.Icc 1 t, L s (γ s ω - ∫ ω', γ 1 ω' ∂P) := by
  have hterm_int : ∀ s ∈ Finset.Icc 1 t, Integrable (fun ω' ↦ L s (γ s ω')) P := fun s hs ↦
    (L s).integrable_comp ((hident s (Finset.mem_Icc.mp hs).1).integrable_iff.mpr hint)
  have hint_Z : ∫ ω', Z ω' ∂P = c + ∑ s ∈ Finset.Icc 1 t, L s (∫ ω', γ 1 ω' ∂P) := by
    simp_rw [hZ]
    rw [integral_add (integrable_const _) (integrable_finsetSum _ hterm_int),
      integral_const, probReal_univ, one_smul, integral_finsetSum _ hterm_int]
    congr 1; refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs1 := (Finset.mem_Icc.mp hs).1
    rw [(L s).integral_comp_comm ((hident s hs1).integrable_iff.mpr hint),
      (hident s hs1).integral_eq]
  rw [hZ ω, hint_Z, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ (map_sub (L s) _ _).symm

end LinearCLMHelpers

section CenteredAndCovariance

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype ι] [DecidableEq ι]

/-- Centered backward-product representation of `averagingLearningSeq`: for identically distributed
integrable perturbations `(γ t)_{t ≥ 1}`,
`X t ω - ∫ X t = ∑_{s = 1}^t backwardProd B t (s + 1) *ᵥ (E s *ᵥ (γ s ω - ∫ γ 1))`. -/
theorem averagingLearningSeq_sub_integral_eq_sum
    (B E : ℕ → Matrix ι ι ℝ) (X₀ : ι → ℝ) {γ : ℕ → Ω → ι → ℝ}
    (hident : ∀ t ≥ 1, IdentDistrib (γ t) (γ 1) P P) (hint : Integrable (γ 1) P)
    (t : ℕ) (ω : Ω) :
    averagingLearningSeq B E X₀ (fun s ↦ γ s ω) t -
        ∫ ω', averagingLearningSeq B E X₀ (fun s ↦ γ s ω') t ∂P =
      ∑ s ∈ Finset.Icc 1 t,
        backwardProd B t (s + 1) *ᵥ (E s *ᵥ (γ s ω - ∫ ω', γ 1 ω' ∂P)) := by
  let L : ℕ → (ι → ℝ) →L[ℝ] (ι → ℝ) := fun s ↦ mulVecCLM (backwardProd B t (s + 1) * E s)
  have hL : ∀ (s : ℕ) (v : ι → ℝ), L s v = backwardProd B t (s + 1) *ᵥ (E s *ᵥ v) :=
    fun s v ↦ (mulVec_mulVec v (backwardProd B t (s + 1)) (E s)).symm
  exact (centered_clm_sum_eq hident hint (backwardProd B t 1 *ᵥ X₀) L
    (fun ω' ↦ averagingLearningSeq B E X₀ (fun s ↦ γ s ω') t)
    (fun ω' ↦ by rw [averagingLearningSeq_eq_backwardProd_add_sum]; simp_rw [hL]) ω).trans
    (Finset.sum_congr rfl fun s _ ↦ hL s _)

/-- Centered perturbation-sum representation of `scalarProjection`: under `B t *ᵥ 1 = 1` (`t ≥ 1`),
`HasUniformDobrushinSum B`, `HasBoundedSystemNorm B`, and identically distributed integrable
perturbations `(γ t)_{t ≥ 1}`,
`Y t ω - ∫ Y t = ∑_{s = 1}^t limitRowWeight B (s + 1) ⬝ᵥ (E s *ᵥ (γ s ω - ∫ γ 1))`. -/
theorem scalarProjection_sub_integral_eq_sum [Nonempty ι]
    {B : ℕ → Matrix ι ι ℝ} (hB1 : ∀ t ≥ 1, B t *ᵥ 1 = 1)
    (hA : HasUniformDobrushinSum B) (hL : HasBoundedSystemNorm B)
    (E : ℕ → Matrix ι ι ℝ) (X₀ : ι → ℝ) {γ : ℕ → Ω → ι → ℝ}
    (hident : ∀ t ≥ 1, IdentDistrib (γ t) (γ 1) P P) (hint : Integrable (γ 1) P)
    (t : ℕ) (ω : Ω) :
    scalarProjection B E X₀ (fun s ↦ γ s ω) t -
        ∫ ω', scalarProjection B E X₀ (fun s ↦ γ s ω') t ∂P =
      ∑ s ∈ Finset.Icc 1 t,
        limitRowWeight B (s + 1) ⬝ᵥ (E s *ᵥ (γ s ω - ∫ ω', γ 1 ω' ∂P)) :=
  centered_clm_sum_eq hident hint (limitRowWeight B 1 ⬝ᵥ X₀)
    (fun s ↦ dotMulVecCLM (limitRowWeight B (s + 1)) (E s))
    (fun ω' ↦ scalarProjection B E X₀ (fun s ↦ γ s ω') t)
    (fun ω' ↦ scalarProjection_eq_add_sum hB1 hA hL E X₀ (fun s ↦ γ s ω') t) ω

/-- **Finite-time covariance matrix identity**: for independent, identically distributed `L²(P)`
perturbations `(γ t)_{t ≥ 1}` with Euclidean covariance matrix
`S_cov = TauCeti.covMatrix (P.map (fun ω ↦ WithLp.toLp 2 (γ 1 ω)))`, the Euclidean covariance
matrix of `averagingLearningSeq B E X₀ (fun s ↦ γ s ω) t` equals
`∑_{s = 1}^t (backwardProd B t (s + 1) * E s) * S_cov * (backwardProd B t (s + 1) * E s)ᵀ`. -/
theorem covMatrix_averagingLearningSeq_eq_sum
    (B E : ℕ → Matrix ι ι ℝ) (X₀ : ι → ℝ) {γ : ℕ → Ω → ι → ℝ}
    (hindep : iIndepFun (fun k : ℕ ↦ γ (k + 1)) P)
    (hident : ∀ t ≥ 1, IdentDistrib (γ t) (γ 1) P P)
    (hmem : MemLp (γ 1) 2 P) (t : ℕ) :
    TauCeti.covMatrix
        (P.map (fun ω ↦ WithLp.toLp 2 (averagingLearningSeq B E X₀ (fun s ↦ γ s ω) t))) =
      ∑ s ∈ Finset.Icc 1 t,
        (backwardProd B t (s + 1) * E s) *
          TauCeti.covMatrix (P.map (fun ω ↦ WithLp.toLp 2 (γ 1 ω))) *
          (backwardProd B t (s + 1) * E s)ᵀ := by
  let M : ℕ → Matrix ι ι ℝ := fun s ↦ backwardProd B t (s + 1) * E s
  let Z_t : Ω → EuclideanSpace ℝ ι :=
    fun ω ↦ WithLp.toLp 2 (averagingLearningSeq B E X₀ (fun s ↦ γ s ω) t)
  let Z_1 : Ω → EuclideanSpace ℝ ι := fun ω ↦ WithLp.toLp 2 (γ 1 ω)
  let S_cov : Matrix ι ι ℝ := TauCeti.covMatrix (P.map Z_1)
  have hγ_mem : ∀ s ≥ 1, MemLp (γ s) 2 P := fun s hs ↦ (hident s hs).memLp_iff.mpr hmem
  have hγ_coord_mem : ∀ s ≥ 1, ∀ k : ι, MemLp (fun ω ↦ γ s ω k) 2 P := fun s hs k ↦
    memLp_pi_iff.mp (hγ_mem s hs) k
  have hZ1_aem : AEMeasurable Z_1 P :=
    (((EuclideanSpace.equiv ι ℝ).symm : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι).comp_memLp'
      hmem).aemeasurable
  have hZt_aem : AEMeasurable Z_t P := by
    have hcont : Continuous fun v : ι → ℝ ↦ WithLp.toLp 2 v :=
      ((EuclideanSpace.equiv ι ℝ).symm : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι).continuous
    exact (hcont.comp_aestronglyMeasurable
      (integrable_averagingLearningSeq_of_identDistrib B E X₀ hident
        (hmem.integrable one_le_two) t).aestronglyMeasurable).aemeasurable
  let W : ℕ → ι → Ω → ℝ := fun s r ω ↦ (M s *ᵥ γ s ω) r
  have hW_mem : ∀ s ∈ Finset.Icc 1 t, ∀ r : ι, MemLp (W s r) 2 P := fun s hs r ↦
    memLp_pi_iff.mp ((mulVecCLM (M s)).comp_memLp' (hγ_mem s (Finset.mem_Icc.mp hs).1)) r
  have hS_entry : ∀ s ≥ 1, ∀ k l : ι,
      cov[fun ω ↦ γ s ω k, fun ω ↦ γ s ω l; P] = S_cov k l := fun s hs k l ↦ by
    have heq1 : cov[fun ω ↦ γ s ω k, fun ω ↦ γ s ω l; P] =
        cov[fun ω ↦ γ 1 ω k, fun ω ↦ γ 1 ω l; P] := by
      rw [← covariance_map_fun (X := fun v : ι → ℝ ↦ v k) (Y := fun v : ι → ℝ ↦ v l)
          (continuous_apply k).aestronglyMeasurable (continuous_apply l).aestronglyMeasurable
          (hγ_mem s hs).aemeasurable,
        (hident s hs).map_eq,
        covariance_map_fun (X := fun v : ι → ℝ ↦ v k) (Y := fun v : ι → ℝ ↦ v l)
          (continuous_apply k).aestronglyMeasurable (continuous_apply l).aestronglyMeasurable
          hmem.aemeasurable]
    rw [heq1]
    dsimp only [S_cov]
    rw [TauCeti.covMatrix_apply,
      covariance_map_fun (X := fun z : EuclideanSpace ℝ ι ↦ z k)
        (Y := fun z : EuclideanSpace ℝ ι ↦ z l)
        (EuclideanSpace.proj k).continuous.aestronglyMeasurable
        (EuclideanSpace.proj l).continuous.aestronglyMeasurable hZ1_aem]
  ext i j
  rw [TauCeti.covMatrix_apply,
    covariance_map_fun (X := fun z : EuclideanSpace ℝ ι ↦ z i)
      (Y := fun z : EuclideanSpace ℝ ι ↦ z j)
      (EuclideanSpace.proj i).continuous.aestronglyMeasurable
      (EuclideanSpace.proj j).continuous.aestronglyMeasurable hZt_aem]
  have hcoord_eq : ∀ r : ι, (fun ω ↦ Z_t ω r) =
      fun ω ↦ (backwardProd B t 1 *ᵥ X₀) r + ∑ s ∈ Finset.Icc 1 t, W s r ω := fun r ↦ by
    ext ω
    change averagingLearningSeq B E X₀ (fun s ↦ γ s ω) t r = _
    rw [averagingLearningSeq_eq_backwardProd_add_sum]
    simp only [Pi.add_apply, Finset.sum_apply, W, M, mulVec_mulVec]
  rw [hcoord_eq i, hcoord_eq j]
  have hsum_i_int : Integrable (fun ω ↦ ∑ s ∈ Finset.Icc 1 t, W s i ω) P :=
    integrable_finsetSum _ fun s hs ↦ (hW_mem s hs i).integrable one_le_two
  have hsum_j_int : Integrable (fun ω ↦ ∑ s ∈ Finset.Icc 1 t, W s j ω) P :=
    integrable_finsetSum _ fun s hs ↦ (hW_mem s hs j).integrable one_le_two
  rw [covariance_const_add_left hsum_i_int _, covariance_const_add_right hsum_j_int _,
    covariance_fun_sum_fun_sum' (fun s hs ↦ hW_mem s hs i) (fun s hs ↦ hW_mem s hs j),
    Matrix.sum_apply]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
  rw [Finset.sum_eq_single s]
  · have hW_expand : ∀ r : ι, W s r = fun ω ↦ ∑ k : ι, M s r k * γ s ω k := fun r ↦ by
      ext ω; simp [W, Matrix.mulVec, dotProduct]
    rw [hW_expand i, hW_expand j,
      covariance_fun_sum_fun_sum (fun k ↦ (hγ_coord_mem s hs1 k).const_mul _)
        (fun l ↦ (hγ_coord_mem s hs1 l).const_mul _)]
    change (∑ k : ι, ∑ l : ι, cov[fun ω ↦ M s i k * γ s ω k, fun ω ↦ M s j l * γ s ω l; P]) =
      (M s * S_cov * (M s)ᵀ) i j
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right, hS_entry s hs1 k l]
    ring
  · intro s' hs' hne
    have hs'1 : 1 ≤ s' := (Finset.mem_Icc.mp hs').1
    have hind_γ : IndepFun (γ s) (γ s') P := by
      simpa only [Nat.sub_add_cancel hs1, Nat.sub_add_cancel hs'1] using
        hindep.indepFun (i := s - 1) (j := s' - 1) (by omega)
    have hm_i : Measurable fun v : ι → ℝ ↦ (M s *ᵥ v) i :=
      ((continuous_apply i).comp (mulVecCLM (M s)).continuous).measurable
    have hm_j : Measurable fun v : ι → ℝ ↦ (M s' *ᵥ v) j :=
      ((continuous_apply j).comp (mulVecCLM (M s')).continuous).measurable
    exact (hind_γ.comp hm_i hm_j).covariance_eq_zero (hW_mem s hs i) (hW_mem s' hs' j)
  · intro hnot; exact absurd hs hnot

/-- **Asymptotic rank-one covariance limit (`Γ_t / t → σ² J`)**: under `B t *ᵥ 1 = 1` (`t ≥ 1`),
`HasUniformDobrushinSum B`, `HasBoundedSystemNorm B`, independent identically distributed `L²(P)`
perturbations `(γ t)_{t ≥ 1}`, `E t → E_infty`, and Cesàro outer-product convergence
`(1 / t) • ∑_{s=1}^t vecMulVec (limitRowWeight B s) (limitRowWeight B s) → C_mat`, the rescaled
covariance matrices `(1 / t) • Γ_t` of `averagingLearningSeq B E X₀ (fun s ↦ γ s ω) t` converge to
`asymptoticFluctuationVar C_mat E_infty S_cov • onesMatrix ι`. -/
theorem tendsto_inv_smul_covMatrix_averagingLearningSeq [Nonempty ι]
    {B E : ℕ → Matrix ι ι ℝ} {C_mat E_infty : Matrix ι ι ℝ} {X₀ : ι → ℝ}
    {γ : ℕ → Ω → ι → ℝ}
    (hB1 : ∀ t ≥ 1, B t *ᵥ 1 = 1) (hA : HasUniformDobrushinSum B)
    (hL : HasBoundedSystemNorm B)
    (hindep : iIndepFun (fun k : ℕ ↦ γ (k + 1)) P)
    (hident : ∀ t ≥ 1, IdentDistrib (γ t) (γ 1) P P)
    (hmem : MemLp (γ 1) 2 P) (hE : Tendsto E atTop (𝓝 E_infty))
    (hC : Tendsto (fun t : ℕ ↦
      (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, vecMulVec (limitRowWeight B s) (limitRowWeight B s))
      atTop (𝓝 C_mat)) :
    Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ • TauCeti.covMatrix
        (P.map (fun ω ↦ WithLp.toLp 2 (averagingLearningSeq B E X₀ (fun s ↦ γ s ω) t))))
      atTop
      (𝓝 (asymptoticFluctuationVar C_mat E_infty
        (TauCeti.covMatrix (P.map (fun ω ↦ WithLp.toLp 2 (γ 1 ω)))) • onesMatrix ι)) := by
  simp_rw [covMatrix_averagingLearningSeq_eq_sum B E X₀ hindep hident hmem]
  exact tendsto_cesaro_backwardProd_covSum hB1 hA hL hE hC _

end CenteredAndCovariance

/-! ### 3. Transverse Vanishing, Rank-One Fluctuation CLT, and Row-Stochastic Specialization -/

section TransverseAndCLT

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype ι] [DecidableEq ι]

private lemma integrable_scalarProjection_of_identDistrib
    (B E : ℕ → Matrix ι ι ℝ) (X₀ : ι → ℝ) {γ : ℕ → Ω → ι → ℝ}
    (hident : ∀ t ≥ 1, IdentDistrib (γ t) (γ 1) P P) (hint : Integrable (γ 1) P) (t : ℕ) :
    Integrable (fun ω ↦ scalarProjection B E X₀ (fun s ↦ γ s ω) t) P := by
  have heq : (fun ω ↦ scalarProjection B E X₀ (fun s ↦ γ s ω) t) =
      fun ω ↦ dotMulVecCLM (limitRowWeight B (t + 1)) 1
        (averagingLearningSeq B E X₀ (fun s ↦ γ s ω) t) := by
    ext ω
    rw [scalarProjection_def]
    change _ = limitRowWeight B (t + 1) ⬝ᵥ ((1 : Matrix ι ι ℝ) *ᵥ _)
    rw [one_mulVec]
  rw [heq]
  exact (dotMulVecCLM (limitRowWeight B (t + 1)) 1).integrable_comp
    (integrable_averagingLearningSeq_of_identDistrib B E X₀ hident hint t)

variable [Nonempty ι]

/-- Diffusive-scale $L^1$ vanishing of the uncentered transverse residual
`(√t)⁻¹ * ∫ ω, ‖X t ω - scalarProjection B E X₀ (γ · ω) t • 1‖ ∂P → 0`. -/
theorem tendsto_inv_sqrt_mul_integral_norm_sub_scalarProjection
    {B E : ℕ → Matrix ι ι ℝ} {C_mat : Matrix ι ι ℝ} (X₀ : ι → ℝ) {γ : ℕ → Ω → ι → ℝ}
    (hB1 : ∀ t ≥ 1, B t *ᵥ 1 = 1) (hA : HasUniformDobrushinSum B)
    (hL : HasBoundedSystemNorm B) (hK : HasBoundedLearningNorm E)
    (hC : Tendsto (fun t : ℕ ↦
      (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, vecMulVec (limitRowWeight B s) (limitRowWeight B s))
      atTop (𝓝 C_mat))
    (hident : ∀ t ≥ 1, IdentDistrib (γ t) (γ 1) P P)
    (hmem : MemLp (γ 1) 2 P) :
    Tendsto (fun t : ℕ ↦ (√(t : ℝ))⁻¹ * ∫ ω,
        ‖averagingLearningSeq B E X₀ (fun s ↦ γ s ω) t -
          scalarProjection B E X₀ (fun s ↦ γ s ω) t • (1 : ι → ℝ)‖ ∂P)
      atTop (𝓝 0) := by
  have hγ1_int : Integrable (γ 1) P := hmem.integrable one_le_two
  obtain ⟨hint_R, ⟨M_R, hM_R⟩⟩ :=
    bddAbove_integral_norm_disagreementPart_of_identDistrib hB1 hA hK
      (X₀ := fun _ : Ω ↦ X₀) (integrable_const _) aestronglyMeasurable_const
      hident hγ1_int.norm
  let B_R : ℝ := max M_R 0
  have hBR_le : ∀ t : ℕ,
      ∫ ω, ‖disagreementPart (averagingLearningSeq B E X₀ (fun s ↦ γ s ω) t)‖ ∂P ≤ B_R :=
    fun t ↦ (hM_R ⟨t, Nat.zero_le t, rfl⟩).trans (le_max_left _ _)
  have hint_diff : ∀ t : ℕ, Integrable (fun ω ↦
      ‖averagingLearningSeq B E X₀ (fun s ↦ γ s ω) t -
        scalarProjection B E X₀ (fun s ↦ γ s ω) t • (1 : ι → ℝ)‖) P := fun t ↦
    ((integrable_averagingLearningSeq_of_identDistrib B E X₀ hident hγ1_int t).sub
      ((integrable_scalarProjection_of_identDistrib B E X₀ hident hγ1_int t).smul_const
        (1 : ι → ℝ))).norm
  have hinv_sqrt : Tendsto (fun t : ℕ ↦ (√(t : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hmaj : Tendsto (fun t : ℕ ↦
      ((√(t : ℝ))⁻¹ + (Fintype.card ι : ℝ) * (‖limitRowWeight B (t + 1)‖ / √(t : ℝ))) * B_R)
      atTop (𝓝 0) := by
    simpa using (hinv_sqrt.add
      ((tendsto_norm_pi_succ_div_sqrt_zero hC).const_mul (Fintype.card ι : ℝ))).mul_const B_R
  refine squeeze_zero (fun _ ↦ mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (integral_nonneg fun _ ↦ norm_nonneg _)) (fun t ↦ ?_) hmaj
  have hint_le : ∫ ω, ‖averagingLearningSeq B E X₀ (fun s ↦ γ s ω) t -
        scalarProjection B E X₀ (fun s ↦ γ s ω) t • (1 : ι → ℝ)‖ ∂P ≤
      (1 + (Fintype.card ι : ℝ) * ‖limitRowWeight B (t + 1)‖) * B_R :=
    (integral_mono (hint_diff t) ((hint_R t).const_mul _) fun ω ↦
      norm_averagingLearningSeq_sub_scalarProjection_smul_one_le hB1 hA hL E X₀
        (fun s ↦ γ s ω) t).trans
      ((integral_const_mul _ _).trans_le
        (mul_le_mul_of_nonneg_left (hBR_le t) (by positivity)))
  refine (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq ?_
  rw [div_eq_mul_inv]; ring

/-- Diffusive-scale $L^1$ vanishing of the centered Euclidean transverse difference
`∫ ω, ‖(√t)⁻¹ • toLp 2 (X t ω - ∫ X t) - ((√t)⁻¹ * (Y t ω - ∫ Y t)) • toLp 2 1‖ ∂P → 0`. -/
theorem tendsto_integral_norm_centered_sub_scalarProjection
    {B E : ℕ → Matrix ι ι ℝ} {C_mat : Matrix ι ι ℝ} (X₀ : ι → ℝ) {γ : ℕ → Ω → ι → ℝ}
    (hB1 : ∀ t ≥ 1, B t *ᵥ 1 = 1) (hA : HasUniformDobrushinSum B)
    (hL : HasBoundedSystemNorm B) (hK : HasBoundedLearningNorm E)
    (hC : Tendsto (fun t : ℕ ↦
      (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, vecMulVec (limitRowWeight B s) (limitRowWeight B s))
      atTop (𝓝 C_mat))
    (hident : ∀ t ≥ 1, IdentDistrib (γ t) (γ 1) P P)
    (hmem : MemLp (γ 1) 2 P) :
    Tendsto (fun t : ℕ ↦ ∫ ω,
        ‖(√(t : ℝ))⁻¹ • WithLp.toLp 2
            (averagingLearningSeq B E X₀ (fun s ↦ γ s ω) t -
              ∫ ω', averagingLearningSeq B E X₀ (fun s ↦ γ s ω') t ∂P) -
          ((√(t : ℝ))⁻¹ *
            (scalarProjection B E X₀ (fun s ↦ γ s ω) t -
              ∫ ω', scalarProjection B E X₀ (fun s ↦ γ s ω') t ∂P)) •
            WithLp.toLp 2 (1 : ι → ℝ)‖ ∂P)
      atTop (𝓝 0) := by
  have hγ1_int : Integrable (γ 1) P := hmem.integrable one_le_two
  have hmaj : Tendsto (fun t : ℕ ↦ 2 * √(Fintype.card ι : ℝ) * ((√(t : ℝ))⁻¹ * ∫ ω,
      ‖averagingLearningSeq B E X₀ (fun s ↦ γ s ω) t -
        scalarProjection B E X₀ (fun s ↦ γ s ω) t • (1 : ι → ℝ)‖ ∂P)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_sqrt_mul_integral_norm_sub_scalarProjection X₀ hB1 hA hL hK hC hident
      hmem).const_mul (2 * √(Fintype.card ι : ℝ))
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hmaj
  let X_t : Ω → ι → ℝ := fun ω ↦ averagingLearningSeq B E X₀ (fun s ↦ γ s ω) t
  let Y_t : Ω → ℝ := fun ω ↦ scalarProjection B E X₀ (fun s ↦ γ s ω) t
  let Δ_t : Ω → ι → ℝ := fun ω ↦ X_t ω - Y_t ω • (1 : ι → ℝ)
  have hX_int := integrable_averagingLearningSeq_of_identDistrib B E X₀ hident hγ1_int t
  have hY_int := integrable_scalarProjection_of_identDistrib B E X₀ hident hγ1_int t
  have hΔ_int : Integrable Δ_t P := hX_int.sub (hY_int.smul_const (1 : ι → ℝ))
  have hΔ_mean : ∫ ω', Δ_t ω' ∂P = (∫ ω', X_t ω' ∂P) - (∫ ω', Y_t ω' ∂P) • (1 : ι → ℝ) := by
    dsimp only [Δ_t]; rw [integral_sub hX_int (hY_int.smul_const (1 : ι → ℝ)), integral_smul_const]
  let U_t : Ω → EuclideanSpace ℝ ι := fun ω ↦
    (√(t : ℝ))⁻¹ • WithLp.toLp 2 (X_t ω - ∫ ω', X_t ω' ∂P) -
      ((√(t : ℝ))⁻¹ * (Y_t ω - ∫ ω', Y_t ω' ∂P)) • WithLp.toLp 2 (1 : ι → ℝ)
  have hU_eq : ∀ ω : Ω, U_t ω = (√(t : ℝ))⁻¹ • WithLp.toLp 2 (Δ_t ω - ∫ ω', Δ_t ω' ∂P) :=
    fun ω ↦ by
      ext i; have hm := congrFun hΔ_mean i
      simp only [U_t, Δ_t, PiLp.sub_apply, PiLp.smul_apply, Pi.sub_apply, Pi.smul_apply,
        Pi.one_apply, smul_eq_mul, mul_one] at hm ⊢
      rw [hm]; ring
  have hU_int : Integrable (fun ω ↦ ‖U_t ω‖) P :=
    ((integrable_centered_averagingLearningSeq_toLp B E X₀ hident hγ1_int t).sub
      (((hY_int.sub (integrable_const _)).const_mul _).smul_const _)).norm
  have hpt : ∀ ω : Ω, ‖U_t ω‖ ≤
      (√(t : ℝ))⁻¹ * √(Fintype.card ι : ℝ) * (‖Δ_t ω‖ + ∫ ω', ‖Δ_t ω'‖ ∂P) := fun ω ↦ by
    rw [hU_eq ω, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    have htri := (norm_sub_le (Δ_t ω) (∫ ω', Δ_t ω' ∂P)).trans
      (add_le_add le_rfl (norm_integral_le_integral_norm _))
    exact (mul_le_mul_of_nonneg_left ((norm_toLp_le_sqrt_card_mul_norm _).trans
      (mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg _)))
      (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq (by ring)
  have hrhs_int : Integrable (fun ω ↦
      (√(t : ℝ))⁻¹ * √(Fintype.card ι : ℝ) * (‖Δ_t ω‖ + ∫ ω', ‖Δ_t ω'‖ ∂P)) P :=
    (hΔ_int.norm.add (integrable_const _)).const_mul _
  refine (integral_mono hU_int hrhs_int hpt).trans_eq ?_
  rw [integral_const_mul, integral_add hΔ_int.norm (integrable_const _),
    integral_const, probReal_univ, one_smul]; ring

/-- Convergence in probability to `0` of the centered Euclidean transverse difference
`(√t)⁻¹ • toLp 2 (X t ω - ∫ X t) - ((√t)⁻¹ * (Y t ω - ∫ Y t)) • toLp 2 1`, proved via Markov's
inequality from $L^1$ convergence. -/
theorem tendstoInMeasure_centered_sub_scalarProjection
    {B E : ℕ → Matrix ι ι ℝ} {C_mat : Matrix ι ι ℝ} (X₀ : ι → ℝ) {γ : ℕ → Ω → ι → ℝ}
    (hB1 : ∀ t ≥ 1, B t *ᵥ 1 = 1) (hA : HasUniformDobrushinSum B)
    (hL : HasBoundedSystemNorm B) (hK : HasBoundedLearningNorm E)
    (hC : Tendsto (fun t : ℕ ↦
      (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, vecMulVec (limitRowWeight B s) (limitRowWeight B s))
      atTop (𝓝 C_mat))
    (hident : ∀ t ≥ 1, IdentDistrib (γ t) (γ 1) P P)
    (hmem : MemLp (γ 1) 2 P) :
    TendstoInMeasure P
      (fun (t : ℕ) ω ↦
        (√(t : ℝ))⁻¹ • WithLp.toLp 2
            (averagingLearningSeq B E X₀ (fun s ↦ γ s ω) t -
              ∫ ω', averagingLearningSeq B E X₀ (fun s ↦ γ s ω') t ∂P) -
          ((√(t : ℝ))⁻¹ *
            (scalarProjection B E X₀ (fun s ↦ γ s ω) t -
              ∫ ω', scalarProjection B E X₀ (fun s ↦ γ s ω') t ∂P)) •
            WithLp.toLp 2 (1 : ι → ℝ))
      atTop 0 := by
  have hγ1_int : Integrable (γ 1) P := hmem.integrable one_le_two
  let U : ℕ → Ω → EuclideanSpace ℝ ι := fun t ω ↦
    (√(t : ℝ))⁻¹ • WithLp.toLp 2
        (averagingLearningSeq B E X₀ (fun s ↦ γ s ω) t -
          ∫ ω', averagingLearningSeq B E X₀ (fun s ↦ γ s ω') t ∂P) -
      ((√(t : ℝ))⁻¹ *
        (scalarProjection B E X₀ (fun s ↦ γ s ω) t -
          ∫ ω', scalarProjection B E X₀ (fun s ↦ γ s ω') t ∂P)) •
        WithLp.toLp 2 (1 : ι → ℝ)
  have hU_int : ∀ t : ℕ, Integrable (fun ω ↦ ‖U t ω‖) P := fun t ↦
    ((integrable_centered_averagingLearningSeq_toLp B E X₀ hident hγ1_int t).sub
      ((((integrable_scalarProjection_of_identDistrib B E X₀ hident hγ1_int t).sub
        (integrable_const _)).const_mul _).smul_const _)).norm
  have hL1 := tendsto_integral_norm_centered_sub_scalarProjection X₀ hB1 hA hL hK hC hident hmem
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  simp only [Pi.zero_apply, sub_zero]
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun t ↦ ?_)
    (by simpa using hL1.const_mul ε⁻¹)
  rw [inv_mul_eq_div, le_div_iff₀' hε]
  exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (hU_int t) ε

/-- **Rank-one central limit theorem (`ProbabilityMeasure` weak-convergence form)**:
under `B t *ᵥ 1 = 1` (`t ≥ 1`), `HasUniformDobrushinSum B`, `HasBoundedSystemNorm B`, independent
identically distributed `L²(P)` perturbations `(γ t)_{t ≥ 1}`, `E t → E_infty`, and Cesàro
outer-product convergence `(1 / t) • ∑_{s=1}^t vecMulVec (limitRowWeight B s) (limitRowWeight B s)
→ C_mat`, the laws of `(√t)⁻¹ • toLp 2 (X t ω - ∫ X t)` converge weakly in
`ProbabilityMeasure (EuclideanSpace ℝ ι)` to
`multivariateGaussian 0 (asymptoticFluctuationVar C_mat E_infty S_cov • onesMatrix ι)`. -/
theorem tendsto_probabilityMeasure_centered_averagingLearningSeq
    {B E : ℕ → Matrix ι ι ℝ} {C_mat E_infty : Matrix ι ι ℝ} {X₀ : ι → ℝ}
    {γ : ℕ → Ω → ι → ℝ}
    (hB1 : ∀ t ≥ 1, B t *ᵥ 1 = 1) (hA : HasUniformDobrushinSum B)
    (hL : HasBoundedSystemNorm B)
    (hindep : iIndepFun (fun k : ℕ ↦ γ (k + 1)) P)
    (hident : ∀ t ≥ 1, IdentDistrib (γ t) (γ 1) P P)
    (hmem : MemLp (γ 1) 2 P) (hE : Tendsto E atTop (𝓝 E_infty))
    (hC : Tendsto (fun t : ℕ ↦
      (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, vecMulVec (limitRowWeight B s) (limitRowWeight B s))
      atTop (𝓝 C_mat)) :
    Tendsto (β := ProbabilityMeasure (EuclideanSpace ℝ ι))
      (fun t : ℕ ↦ ⟨P.map (fun ω ↦
        (√(t : ℝ))⁻¹ • WithLp.toLp 2
          (averagingLearningSeq B E X₀ (fun s ↦ γ s ω) t -
            ∫ ω', averagingLearningSeq B E X₀ (fun s ↦ γ s ω') t ∂P)),
        inferInstance⟩)
      atTop
      (𝓝 ⟨multivariateGaussian 0
        (asymptoticFluctuationVar C_mat E_infty
          (TauCeti.covMatrix (P.map (fun ω ↦ WithLp.toLp 2 (γ 1 ω)))) • onesMatrix ι),
        inferInstance⟩) := by
  let S_cov : Matrix ι ι ℝ := TauCeti.covMatrix (P.map (fun ω ↦ WithLp.toLp 2 (γ 1 ω)))
  let σ_sq : ℝ := asymptoticFluctuationVar C_mat E_infty S_cov
  have hσ_nn : 0 ≤ σ_sq := asymptoticFluctuationVar_covMatrix_nonneg hmem hC E_infty
  let μ_sc : Measure ℝ := gaussianReal 0 (NNReal.mk σ_sq hσ_nn)
  let g : ℝ → EuclideanSpace ℝ ι := fun r ↦ r • WithLp.toLp 2 (1 : ι → ℝ)
  have hg_cont : Continuous g := continuous_id.smul continuous_const
  have hγ1_int : Integrable (γ 1) P := hmem.integrable one_le_two
  have hsc_clt : TendstoInDistribution
      (fun (t : ℕ) ω ↦ (√(t : ℝ))⁻¹ *
        (scalarProjection B E X₀ (fun s ↦ γ s ω) t -
          ∫ ω', scalarProjection B E X₀ (fun s ↦ γ s ω') t ∂P))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) μ_sc := by
    have hraw := tendstoInDistribution_scalarProjection (P' := μ_sc) (Z := id) (hσ_nn := hσ_nn)
      hindep hident hmem hE hC ⟨aemeasurable_id, Measure.map_id⟩
    refine hraw.congr (fun t ↦ ae_of_all _ fun ω ↦ ?_) EventuallyEq.rfl
    dsimp only
    rw [← scalarProjection_sub_integral_eq_sum hB1 hA hL E X₀ hident hγ1_int t ω]
  have hproj_clt : TendstoInDistribution
      (fun (t : ℕ) ω ↦ ((√(t : ℝ))⁻¹ *
        (scalarProjection B E X₀ (fun s ↦ γ s ω) t -
          ∫ ω', scalarProjection B E X₀ (fun s ↦ γ s ω') t ∂P)) •
        WithLp.toLp 2 (1 : ι → ℝ))
      atTop g (fun _ ↦ P) μ_sc :=
    TendstoInDistribution.continuous_comp (F := EuclideanSpace ℝ ι) (g := g) hg_cont hsc_clt
  let Y_vec : ℕ → Ω → EuclideanSpace ℝ ι := fun t ω ↦
    (√(t : ℝ))⁻¹ • WithLp.toLp 2
      (averagingLearningSeq B E X₀ (fun s ↦ γ s ω) t -
        ∫ ω', averagingLearningSeq B E X₀ (fun s ↦ γ s ω') t ∂P)
  have hY_aem : ∀ t : ℕ, AEMeasurable (Y_vec t) P := fun t ↦
    (integrable_centered_averagingLearningSeq_toLp B E X₀ hident hγ1_int t).aemeasurable
  have hdiff_inMeas := tendstoInMeasure_centered_sub_scalarProjection X₀ hB1 hA hL
    (hasBoundedLearningNorm_of_tendsto hE) hC hident hmem
  have hY_clt : TendstoInDistribution Y_vec atTop g (fun _ ↦ P) μ_sc :=
    tendstoInDistribution_of_tendstoInMeasure_sub Y_vec g hproj_clt hdiff_inMeas hY_aem
  have hmap_eq : μ_sc.map g = multivariateGaussian 0 (σ_sq • onesMatrix ι) := by
    rw [onesMatrix_eq_vecMulVec]; exact map_smul_one_gaussianReal hσ_nn
  have hpm_eq : (⟨μ_sc.map g, inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ ι)) =
      ⟨multivariateGaussian 0 (σ_sq • onesMatrix ι), inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective hmap_eq
  exact hpm_eq ▸ hY_clt.tendsto

/-- **Rank-one central limit theorem (`TendstoInDistribution` form)**:
under the hypotheses of `tendsto_probabilityMeasure_centered_averagingLearningSeq`, the diffusive
centered vectors `(√t)⁻¹ • toLp 2 (X t ω - ∫ X t)` converge in distribution to any random vector
`Z : Ω' → EuclideanSpace ℝ ι` having law `multivariateGaussian 0 (σ_sq • onesMatrix ι)`. -/
theorem tendstoInDistribution_centered_averagingLearningSeq
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {B E : ℕ → Matrix ι ι ℝ} {C_mat E_infty : Matrix ι ι ℝ} {X₀ : ι → ℝ}
    {γ : ℕ → Ω → ι → ℝ} {Z : Ω' → EuclideanSpace ℝ ι}
    (hB1 : ∀ t ≥ 1, B t *ᵥ 1 = 1) (hA : HasUniformDobrushinSum B)
    (hL : HasBoundedSystemNorm B)
    (hindep : iIndepFun (fun k : ℕ ↦ γ (k + 1)) P)
    (hident : ∀ t ≥ 1, IdentDistrib (γ t) (γ 1) P P)
    (hmem : MemLp (γ 1) 2 P) (hE : Tendsto E atTop (𝓝 E_infty))
    (hC : Tendsto (fun t : ℕ ↦
      (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, vecMulVec (limitRowWeight B s) (limitRowWeight B s))
      atTop (𝓝 C_mat))
    (hZ : HasLaw Z (multivariateGaussian 0
      (asymptoticFluctuationVar C_mat E_infty
        (TauCeti.covMatrix (P.map (fun ω ↦ WithLp.toLp 2 (γ 1 ω)))) • onesMatrix ι)) P') :
    TendstoInDistribution
      (fun (t : ℕ) ω ↦ (√(t : ℝ))⁻¹ • WithLp.toLp 2
        (averagingLearningSeq B E X₀ (fun s ↦ γ s ω) t -
          ∫ ω', averagingLearningSeq B E X₀ (fun s ↦ γ s ω') t ∂P))
      atTop Z (fun _ ↦ P) P' where
  forall_aemeasurable t :=
    (integrable_centered_averagingLearningSeq_toLp B E X₀ hident
      (hmem.integrable one_le_two) t).aemeasurable
  aemeasurable_limit := hZ.aemeasurable
  tendsto := by
    have hpm_eq : (⟨multivariateGaussian 0
        (asymptoticFluctuationVar C_mat E_infty
          (TauCeti.covMatrix (P.map (fun ω ↦ WithLp.toLp 2 (γ 1 ω)))) • onesMatrix ι),
        inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ ι)) =
        ⟨P'.map Z, inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective hZ.map_eq.symm
    exact hpm_eq ▸ tendsto_probabilityMeasure_centered_averagingLearningSeq
      (X₀ := X₀) hB1 hA hL hindep hident hmem hE hC

/-- **Fluctuation theorem and agreement-line support**: packages weak convergence of
`(√t)⁻¹ • toLp 2 (X t ω - ∫ X t)` to `multivariateGaussian 0 (σ_sq • onesMatrix ι)` together with
full probability `1` on `agreementLine ι`, topological support containment in `agreementLine ι`,
and exact topological support equality `= agreementLine ι` whenever `0 < σ_sq`. -/
theorem fluctuation_clt_and_line_support
    {B E : ℕ → Matrix ι ι ℝ} {C_mat E_infty : Matrix ι ι ℝ} {X₀ : ι → ℝ}
    {γ : ℕ → Ω → ι → ℝ}
    (hB1 : ∀ t ≥ 1, B t *ᵥ 1 = 1) (hA : HasUniformDobrushinSum B)
    (hL : HasBoundedSystemNorm B)
    (hindep : iIndepFun (fun k : ℕ ↦ γ (k + 1)) P)
    (hident : ∀ t ≥ 1, IdentDistrib (γ t) (γ 1) P P)
    (hmem : MemLp (γ 1) 2 P) (hE : Tendsto E atTop (𝓝 E_infty))
    (hC : Tendsto (fun t : ℕ ↦
      (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, vecMulVec (limitRowWeight B s) (limitRowWeight B s))
      atTop (𝓝 C_mat)) :
    let σ_sq := asymptoticFluctuationVar C_mat E_infty
      (TauCeti.covMatrix (P.map (fun ω ↦ WithLp.toLp 2 (γ 1 ω))))
    let μ_lim := multivariateGaussian 0 (σ_sq • onesMatrix ι)
    Tendsto (β := ProbabilityMeasure (EuclideanSpace ℝ ι))
      (fun t : ℕ ↦ ⟨P.map (fun ω ↦
        (√(t : ℝ))⁻¹ • WithLp.toLp 2
          (averagingLearningSeq B E X₀ (fun s ↦ γ s ω) t -
            ∫ ω', averagingLearningSeq B E X₀ (fun s ↦ γ s ω') t ∂P)),
        inferInstance⟩)
      atTop (𝓝 ⟨μ_lim, inferInstance⟩) ∧
    μ_lim (agreementLine ι : Set (EuclideanSpace ℝ ι)) = 1 ∧
    μ_lim.support ⊆ (agreementLine ι : Set (EuclideanSpace ℝ ι)) ∧
    (0 < σ_sq → μ_lim.support = (agreementLine ι : Set (EuclideanSpace ℝ ι))) := by
  intro σ_sq μ_lim
  have hσ_nn : 0 ≤ σ_sq := asymptoticFluctuationVar_covMatrix_nonneg hmem hC E_infty
  refine ⟨tendsto_probabilityMeasure_centered_averagingLearningSeq
      hB1 hA hL hindep hident hmem hE hC, ?_, ?_, fun hσ_pos ↦ ?_⟩
  · dsimp only [μ_lim]; rw [onesMatrix_eq_vecMulVec]
    exact multivariateGaussian_rankOne_agreementLine_eq_one hσ_nn
  · dsimp only [μ_lim]; rw [onesMatrix_eq_vecMulVec]
    exact support_multivariateGaussian_rankOne_subset hσ_nn
  · dsimp only [μ_lim]; rw [onesMatrix_eq_vecMulVec]
    exact support_multivariateGaussian_rankOne_eq hσ_pos

/-- **Endogenous averaging-learning central limit theorem (`ProbabilityMeasure` form)**:
for row-stochastic averaging matrices `A t` and learning-source matrices `Δ t` (`t ≥ 1`) with
`B t = learningSystemMatrix (A t) (Δ t) (E t)` (`t ≥ 1`), both `B t *ᵥ 1 = 1` and
`HasBoundedSystemNorm B` hold automatically under `E t → E_infty`, yielding weak convergence of
`(√t)⁻¹ • toLp 2 (X t ω - ∫ X t)` to `multivariateGaussian 0 (σ_sq • onesMatrix ι)`. -/
theorem tendsto_probabilityMeasure_centered_avm2
    {A Δ B E : ℕ → Matrix ι ι ℝ} {C_mat E_infty : Matrix ι ι ℝ} {X₀ : ι → ℝ}
    {γ : ℕ → Ω → ι → ℝ}
    (hA_stoch : ∀ t ≥ 1, A t ∈ rowStochastic ℝ ι)
    (hΔ_stoch : ∀ t ≥ 1, Δ t ∈ rowStochastic ℝ ι)
    (hB : ∀ t ≥ 1, B t = learningSystemMatrix (A t) (Δ t) (E t))
    (hD : HasUniformDobrushinSum B)
    (hindep : iIndepFun (fun k : ℕ ↦ γ (k + 1)) P)
    (hident : ∀ t ≥ 1, IdentDistrib (γ t) (γ 1) P P)
    (hmem : MemLp (γ 1) 2 P) (hE : Tendsto E atTop (𝓝 E_infty))
    (hC : Tendsto (fun t : ℕ ↦
      (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, vecMulVec (limitRowWeight B s) (limitRowWeight B s))
      atTop (𝓝 C_mat)) :
    Tendsto (β := ProbabilityMeasure (EuclideanSpace ℝ ι))
      (fun t : ℕ ↦ ⟨P.map (fun ω ↦
        (√(t : ℝ))⁻¹ • WithLp.toLp 2
          (averagingLearningSeq B E X₀ (fun s ↦ γ s ω) t -
            ∫ ω', averagingLearningSeq B E X₀ (fun s ↦ γ s ω') t ∂P)),
        inferInstance⟩)
      atTop
      (𝓝 ⟨multivariateGaussian 0
        (asymptoticFluctuationVar C_mat E_infty
          (TauCeti.covMatrix (P.map (fun ω ↦ WithLp.toLp 2 (γ 1 ω)))) • onesMatrix ι),
        inferInstance⟩) :=
  tendsto_probabilityMeasure_centered_averagingLearningSeq
    (fun t ht ↦ hB t ht ▸ learningSystemMatrix_mulVec_one_of_mem_rowStochastic
      (hA_stoch t ht) (hΔ_stoch t ht) (E t))
    hD
    (hasBoundedSystemNorm_learningSystemMatrix hA_stoch hΔ_stoch hB
      (hasBoundedLearningNorm_of_tendsto hE))
    hindep hident hmem hE hC

/-- **Endogenous averaging-learning central limit theorem (`TendstoInDistribution` form)**:
distributional counterpart of `tendsto_probabilityMeasure_centered_avm2` to any random vector
`Z : Ω' → EuclideanSpace ℝ ι` having law `multivariateGaussian 0 (σ_sq • onesMatrix ι)`. -/
theorem tendstoInDistribution_centered_avm2
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {A Δ B E : ℕ → Matrix ι ι ℝ} {C_mat E_infty : Matrix ι ι ℝ} {X₀ : ι → ℝ}
    {γ : ℕ → Ω → ι → ℝ} {Z : Ω' → EuclideanSpace ℝ ι}
    (hA_stoch : ∀ t ≥ 1, A t ∈ rowStochastic ℝ ι)
    (hΔ_stoch : ∀ t ≥ 1, Δ t ∈ rowStochastic ℝ ι)
    (hB : ∀ t ≥ 1, B t = learningSystemMatrix (A t) (Δ t) (E t))
    (hD : HasUniformDobrushinSum B)
    (hindep : iIndepFun (fun k : ℕ ↦ γ (k + 1)) P)
    (hident : ∀ t ≥ 1, IdentDistrib (γ t) (γ 1) P P)
    (hmem : MemLp (γ 1) 2 P) (hE : Tendsto E atTop (𝓝 E_infty))
    (hC : Tendsto (fun t : ℕ ↦
      (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, vecMulVec (limitRowWeight B s) (limitRowWeight B s))
      atTop (𝓝 C_mat))
    (hZ : HasLaw Z (multivariateGaussian 0
      (asymptoticFluctuationVar C_mat E_infty
        (TauCeti.covMatrix (P.map (fun ω ↦ WithLp.toLp 2 (γ 1 ω)))) • onesMatrix ι)) P') :
    TendstoInDistribution
      (fun (t : ℕ) ω ↦ (√(t : ℝ))⁻¹ • WithLp.toLp 2
        (averagingLearningSeq B E X₀ (fun s ↦ γ s ω) t -
          ∫ ω', averagingLearningSeq B E X₀ (fun s ↦ γ s ω') t ∂P))
      atTop Z (fun _ ↦ P) P' :=
  tendstoInDistribution_centered_averagingLearningSeq
    (fun t ht ↦ hB t ht ▸ learningSystemMatrix_mulVec_one_of_mem_rowStochastic
      (hA_stoch t ht) (hΔ_stoch t ht) (E t))
    hD
    (hasBoundedSystemNorm_learningSystemMatrix hA_stoch hΔ_stoch hB
      (hasBoundedLearningNorm_of_tendsto hE))
    hindep hident hmem hE hC hZ

end TransverseAndCLT

/-! ### 4. Concrete Two-Agent (`Fin 2`) Non-Gaussian Rademacher Witness -/

section FinTwoRademacherWitness

private lemma finTwo_rowStochastic_threeFourths :
    Matrix.of ![![(3 / 4 : ℝ), 1 / 4], ![1 / 4, 3 / 4]] ∈ Matrix.rowStochastic ℝ (Fin 2) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num
  · fin_cases i <;> simp [Fin.sum_univ_two] <;> norm_num

private lemma finTwo_rowTvDobrushin_symm {a b : ℝ} (hab : b ≤ a) :
    rowTvDobrushin (Matrix.of ![![a, b], ![b, a]] : Matrix (Fin 2) (Fin 2) ℝ) = a - b := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a, b], ![b, a]]
  have h01 : ProbabilityTheory.tvDistVec (M 0) (M 1) = a - b := by
    rw [ProbabilityTheory.tvDistVec_apply]
    simp only [M, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show b - a = -(a - b) by ring, abs_neg, abs_of_nonneg (by linarith)]
    ring
  rw [rowTvDobrushin_def]
  refine le_antisymm (Finset.sup'_le _ _ fun p _ ↦ ?_) ?_
  · rcases p with ⟨i, j⟩
    fin_cases i <;> fin_cases j
    · rw [ProbabilityTheory.tvDistVec_self]; linarith
    · exact h01.le
    · rw [Fin.mk_one, Fin.zero_eta, ProbabilityTheory.tvDistVec_comm]; exact h01.le
    · rw [ProbabilityTheory.tvDistVec_self]; linarith
  · exact h01.symm.trans_le
      (Finset.le_sup' (f := fun p : Fin 2 × Fin 2 ↦ ProbabilityTheory.tvDistVec (M p.1) (M p.2))
        (Finset.mem_univ ((0 : Fin 2), (1 : Fin 2))))

private lemma finTwo_learningSystemMatrix_eq :
    learningSystemMatrix
      (Matrix.of ![![(3 / 4 : ℝ), 1 / 4], ![1 / 4, 3 / 4]])
      ((2 : ℝ)⁻¹ • onesMatrix (Fin 2))
      (Matrix.diagonal fun _ : Fin 2 ↦ (1 / 4 : ℝ)) =
      Matrix.of ![![(5 / 8 : ℝ), 3 / 8], ![3 / 8, 5 / 8]] := by
  ext i j
  rw [learningSystemMatrix_def]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.diagonal_apply] <;> norm_num

private lemma finTwo_covMatrix_rademacherVec :
    let ν₂ : Measure (Fin 2 → ℝ) :=
      Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure
    let P : Measure (ℕ → Fin 2 → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ν₂
    TauCeti.covMatrix (P.map (fun ω ↦ WithLp.toLp 2 (ω 1))) = 1 := by
  intro ν₂ P
  have hm_eval1 : Measurable (fun ω : ℕ → Fin 2 → ℝ ↦ ω 1) := measurable_pi_apply 1
  have hm_toLp : Measurable (fun x : Fin 2 → ℝ ↦ WithLp.toLp 2 x) :=
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm :
      (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).continuous.measurable
  have hmap_law : P.map (fun ω ↦ WithLp.toLp 2 (ω 1)) = ν₂.map (fun x ↦ WithLp.toLp 2 x) := by
    rw [← Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν₂) 1, Measure.map_map hm_toLp hm_eval1]; rfl
  have hcoord_mem : ∀ k : Fin 2, MemLp (fun x : Fin 2 → ℝ ↦ x k) 2 ν₂ := fun k ↦ by
    have hpres : MeasurePreserving (fun x : Fin 2 → ℝ ↦ x k) ν₂
        TauCeti.Probability.rademacherMeasure :=
      MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure) k
    have hrad_mem : MemLp (id : ℝ → ℝ) 2 TauCeti.Probability.rademacherMeasure :=
      (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr
        (TauCeti.Probability.integrable_rademacherMeasure _)
    exact hrad_mem.comp_measurePreserving hpres
  have hindep_coord : iIndepFun (fun k (x : Fin 2 → ℝ) ↦ x k) ν₂ :=
    iIndepFun_pi (μ := fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure)
      fun _ ↦ aemeasurable_id
  ext i j
  rw [hmap_law, TauCeti.covMatrix_apply,
    covariance_map_fun (X := fun z : EuclideanSpace ℝ (Fin 2) ↦ z i)
      (Y := fun z : EuclideanSpace ℝ (Fin 2) ↦ z j)
      (EuclideanSpace.proj i).continuous.aestronglyMeasurable
      (EuclideanSpace.proj j).continuous.aestronglyMeasurable hm_toLp.aemeasurable]
  change cov[fun x : Fin 2 → ℝ ↦ x i, fun x : Fin 2 → ℝ ↦ x j; ν₂] =
    (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq, covariance_self (measurable_pi_apply i).aemeasurable]
    have hmap_i : ν₂.map (fun x : Fin 2 → ℝ ↦ x i) = TauCeti.Probability.rademacherMeasure :=
      (MeasureTheory.measurePreserving_eval
        (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure) i).map_eq
    change Var[(id : ℝ → ℝ) ∘ (fun x : Fin 2 → ℝ ↦ x i); ν₂] = 1
    rw [← variance_map aemeasurable_id (measurable_pi_apply i).aemeasurable, hmap_i,
      TauCeti.Probability.variance_id_rademacherMeasure]
  · rw [Matrix.one_apply_ne hij]
    exact (hindep_coord.indepFun hij).covariance_eq_zero (hcoord_mem i) (hcoord_mem j)

/-- **Concrete two-agent (`Fin 2`) non-Gaussian Rademacher non-vacuity witness**:
for the endogenous averaging-learning system with symmetric averaging matrix
`A_t = [[3/4, 1/4], [1/4, 3/4]]`, uniform learning-source matrix `Δ_t = (1/2) J`, diagonal learning
intensity `E_t = diag(1/4, 1/4)`, non-consensus initial state `X₀ = (1, -1)` (`osc(X₀) = 2`), and
independent symmetric `±1` Rademacher vector perturbations on `(ℕ → Fin 2 → ℝ, P)`, all structural
hypotheses hold simultaneously, the limiting row weights equal `(1/2, 1/2)` with Cesàro limit
`C_mat = (1/4) J` and asymptotic variance `σ² = 1/32`, the diffusive centered trajectory converges
weakly to `N(0, (1/32) J)`, and the limiting Gaussian law has exact topological support equal to
`agreementLine (Fin 2)`. -/
theorem finTwo_rademacher_averagingLearning_clt :
    let A : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of ![![(3 / 4 : ℝ), 1 / 4], ![1 / 4, 3 / 4]]
    let Δ : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ (2 : ℝ)⁻¹ • onesMatrix (Fin 2)
    let E : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.diagonal fun _ : Fin 2 ↦ (1 / 4 : ℝ)
    let B : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun t ↦ learningSystemMatrix (A t) (Δ t) (E t)
    let X₀ : Fin 2 → ℝ := ![(1 : ℝ), -1]
    let P : Measure (ℕ → Fin 2 → ℝ) :=
      Measure.infinitePi fun _ : ℕ ↦
        Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure
    let γ : ℕ → (ℕ → Fin 2 → ℝ) → Fin 2 → ℝ := fun t ω ↦ ω t
    let C_mat : Matrix (Fin 2) (Fin 2) ℝ := (1 / 4 : ℝ) • onesMatrix (Fin 2)
    let E_infty : Matrix (Fin 2) (Fin 2) ℝ := (1 / 4 : ℝ) • 1
    let S_cov : Matrix (Fin 2) (Fin 2) ℝ :=
      TauCeti.covMatrix (P.map (fun ω ↦ WithLp.toLp 2 (γ 1 ω)))
    (∀ t : ℕ, A t ∈ Matrix.rowStochastic ℝ (Fin 2) ∧
      rowTvDobrushin (A t) = 1 / 2 ∧
      Δ t ∈ Matrix.rowStochastic ℝ (Fin 2) ∧
      rowTvDobrushin (B t) = 1 / 4) ∧
    Matrix.spanSeminorm X₀ = 2 ∧
    (HasUniformDobrushinSum B ∧
      HasBoundedSystemNorm B ∧
      HasBoundedLearningNorm E) ∧
    (∀ s ≥ 1, limitRowWeight B s = ![(1 / 2 : ℝ), 1 / 2]) ∧
    Tendsto (fun t : ℕ ↦
      (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t,
        Matrix.vecMulVec (limitRowWeight B s) (limitRowWeight B s))
      atTop (𝓝 C_mat) ∧
    Tendsto E atTop (𝓝 E_infty) ∧
    S_cov = 1 ∧
    asymptoticFluctuationVar C_mat E_infty S_cov = 1 / 32 ∧
    Tendsto (β := ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)))
      (fun t : ℕ ↦ ⟨P.map (fun ω ↦
        (√(t : ℝ))⁻¹ • WithLp.toLp 2
          (averagingLearningSeq B E X₀ (fun s ↦ γ s ω) t -
            ∫ ω', averagingLearningSeq B E X₀ (fun s ↦ γ s ω') t ∂P)),
        inferInstance⟩)
      atTop
      (𝓝 ⟨multivariateGaussian 0 ((1 / 32 : ℝ) • onesMatrix (Fin 2)),
        inferInstance⟩) ∧
    (multivariateGaussian 0 ((1 / 32 : ℝ) • onesMatrix (Fin 2))).support =
      (agreementLine (Fin 2) : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro A Δ E B X₀ P γ C_mat E_infty S_cov
  have hA_stoch : ∀ t : ℕ, A t ∈ Matrix.rowStochastic ℝ (Fin 2) :=
    fun _ ↦ finTwo_rowStochastic_threeFourths
  have hΔ_stoch : ∀ t : ℕ, Δ t ∈ Matrix.rowStochastic ℝ (Fin 2) := fun _ ↦ by
    simpa [Fintype.card_fin] using inv_card_smul_onesMatrix_mem_rowStochastic (ι := Fin 2)
  have hA_dob : ∀ t : ℕ, rowTvDobrushin (A t) = 1 / 2 := fun _ ↦ by
    dsimp only [A]; rw [finTwo_rowTvDobrushin_symm (by norm_num)]; norm_num
  have hB_mat : ∀ t : ℕ, B t = Matrix.of ![![(5 / 8 : ℝ), 3 / 8], ![3 / 8, 5 / 8]] :=
    fun _ ↦ finTwo_learningSystemMatrix_eq
  have hB_dob : ∀ t : ℕ, rowTvDobrushin (B t) = 1 / 4 := fun t ↦ by
    rw [hB_mat t, finTwo_rowTvDobrushin_symm (by norm_num)]; norm_num
  have hX₀_osc : Matrix.spanSeminorm X₀ = 2 := by
    rw [Matrix.spanSeminorm_def]
    have hsup : Finset.univ.sup' Finset.univ_nonempty X₀ = 1 :=
      le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> simp [X₀])
        (Finset.le_sup' (f := X₀) (Finset.mem_univ (0 : Fin 2)))
    have hinf : Finset.univ.inf' Finset.univ_nonempty X₀ = -1 :=
      le_antisymm (Finset.inf'_le (f := X₀) (Finset.mem_univ (1 : Fin 2)))
        (Finset.le_inf' _ _ fun i _ ↦ by fin_cases i <;> simp [X₀])
    rw [hsup, hinf]; norm_num
  have hE_eq : ∀ t : ℕ, E t = E_infty := fun _ ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E, E_infty]
  have hE_tendsto : Tendsto E atTop (𝓝 E_infty) := by
    simpa only [funext hE_eq] using (tendsto_const_nhds (x := E_infty))
  have hK : HasBoundedLearningNorm E := hasBoundedLearningNorm_of_tendsto hE_tendsto
  have hL : HasBoundedSystemNorm B :=
    hasBoundedSystemNorm_learningSystemMatrix
      (fun t _ ↦ hA_stoch t) (fun t _ ↦ hΔ_stoch t) (fun _ _ ↦ rfl) hK
  have hD : HasUniformDobrushinSum B := by
    rw [hasUniformDobrushinSum_iff]
    refine ⟨(1 - (1 / 4 : ℝ))⁻¹, by norm_num, fun t _ ↦ ?_⟩
    have hgeom := hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
    have hbij : ∑ k ∈ Finset.Icc 1 t, dobProd B t k =
        ∑ m ∈ Finset.Icc 1 t, (1 / 4 : ℝ) ^ m :=
      Finset.sum_bij (fun k _ ↦ t + 1 - k)
        (fun k hk ↦ by
          obtain ⟨_, _⟩ := Finset.mem_Icc.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun _ hk₁ _ hk₂ _ ↦ by
          have := (Finset.mem_Icc.mp hk₁).2; have := (Finset.mem_Icc.mp hk₂).2; omega)
        (fun m hm ↦ by
          obtain ⟨_, _⟩ := Finset.mem_Icc.mp hm
          exact ⟨t + 1 - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun _ _ ↦ by
          rw [dobProd_def, Finset.prod_congr rfl fun u _ ↦ hB_dob u, Finset.prod_const,
            Nat.card_Icc])
    rw [hbij, ← hgeom.tsum_eq]
    exact hgeom.summable.sum_le_tsum _ fun _ _ ↦ by positivity
  have hB1 : ∀ t ≥ 1, B t *ᵥ 1 = 1 := fun t _ ↦
    learningSystemMatrix_mulVec_one_of_mem_rowStochastic (hA_stoch t) (hΔ_stoch t) (E t)
  let ν₀ : Fin 2 → ℝ := ![(1 / 2 : ℝ), 1 / 2]
  have hν₀_step : ∀ u : ℕ, ν₀ ᵥ* B u = ν₀ := fun u ↦ by
    rw [hB_mat u]; ext j
    fin_cases j <;> simp [ν₀, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hν₀_prod : ∀ s t : ℕ, s ≤ t → ν₀ ᵥ* backwardProd B t s = ν₀ := fun s t hst ↦ by
    induction t, hst using Nat.le_induction with
    | base => rw [backwardProd_self, hν₀_step s]
    | succ t hst ih =>
      rw [backwardProd_succ_left B (Nat.le_succ_of_le hst), ← Matrix.vecMul_vecMul,
        hν₀_step (t + 1), ih]
  have hν_eq : ∀ s ≥ 1, limitRowWeight B s = ν₀ := fun s hs ↦ by
    have hcont : Continuous fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ ν₀ ᵥ* M :=
      continuous_pi fun j ↦ by simp only [Matrix.vecMul, dotProduct]; fun_prop
    have hlim1 := (hcont.tendsto _).comp
      (tendsto_backwardProd_limitBackwardMatrix hB1 hD hL hs)
    have hev : (fun t ↦ ν₀ ᵥ* backwardProd B t s) =ᶠ[atTop] fun _ ↦ ν₀ := by
      filter_upwards [eventually_ge_atTop s] with t hst using hν₀_prod s t hst
    have hfix := tendsto_nhds_unique hlim1 (tendsto_const_nhds.congr' hev.symm)
    ext j; have hj := congrFun hfix j
    simp only [ν₀, Matrix.vecMul, dotProduct, limitBackwardMatrix_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hj ⊢
    fin_cases j <;> linarith
  have hC_tendsto : Tendsto (fun t : ℕ ↦
      (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t,
        Matrix.vecMulVec (limitRowWeight B s) (limitRowWeight B s))
      atTop (𝓝 C_mat) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hterm : ∀ s ∈ Finset.Icc 1 t,
        Matrix.vecMulVec (limitRowWeight B s) (limitRowWeight B s) = C_mat :=
      fun s hs ↦ by
        rw [hν_eq s (Finset.mem_Icc.mp hs).1]; ext i j
        fin_cases i <;> fin_cases j <;> simp [ν₀, C_mat, Matrix.vecMulVec_apply] <;> norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ ht0, one_smul]
  let ν₂ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure
  have hindep : iIndepFun (fun k : ℕ ↦ γ (k + 1)) P :=
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν₂) (X := fun _ u ↦ u) fun _ ↦ measurable_id).precomp
      fun _ _ h ↦ Nat.succ.inj h
  have hident : ∀ t ≥ 1, IdentDistrib (γ t) (γ 1) P P := fun t _ ↦
    { aemeasurable_fst := (measurable_pi_apply t).aemeasurable
      aemeasurable_snd := (measurable_pi_apply 1).aemeasurable
      map_eq := by
        dsimp only [P, γ]
        rw [Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν₂) t,
          Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν₂) 1] }
  have hmem : MemLp (γ 1) 2 P := memLp_pi_iff.mpr fun i ↦
    ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr
      (TauCeti.Probability.integrable_rademacherMeasure _)).comp_measurePreserving
      ((MeasureTheory.measurePreserving_eval
        (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure) i).comp
        ⟨measurable_pi_apply 1, Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν₂) 1⟩)
  have hS_eq : S_cov = 1 := finTwo_covMatrix_rademacherVec
  have hσ_val : asymptoticFluctuationVar C_mat E_infty S_cov = 1 / 32 := by
    rw [asymptoticFluctuationVar_def, hS_eq]
    simp only [C_mat, E_infty, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, onesMatrix_apply,
      Matrix.one_apply, smul_eq_mul]; norm_num
  obtain ⟨hclt, _, _, hsupp_eq⟩ :=
    fluctuation_clt_and_line_support hB1 hD hL hindep hident hmem hE_tendsto hC_tendsto
  rw [hσ_val] at hclt hsupp_eq
  exact ⟨fun t ↦ ⟨hA_stoch t, hA_dob t, hΔ_stoch t, hB_dob t⟩, hX₀_osc, ⟨hD, hL, hK⟩,
    hν_eq, hC_tendsto, hE_tendsto, hS_eq, hσ_val, hclt, hsupp_eq (by norm_num)⟩

end FinTwoRademacherWitness

end Papers.arxiv_2607_18690
