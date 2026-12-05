module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoki Koike, Benjamin Peherstorfer,
   Elizabeth Qian, "Greedy Orthogonal Polynomial Manifolds with Lipschitz Control for
   Dimensionality Reduction and Reduced Modeling", arXiv:2610.33784 (v1),
   https://arxiv.org/abs/2610.33784. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33784.DecoderLipschitz

import Mathlib.Topology.Order.IntermediateValue

/-!
# Weighted Group-`ℓ_{2,1}` Ball Projection and Lipschitz-Controlled Greedy-OPM

Formalizes the reduction of sensitivity-constrained orthogonal polynomial manifold fitting to
Euclidean projection onto the weighted group-`ℓ_{2,1}` ball, the group soft-thresholding
operator, existence and uniqueness of the dual Lagrange multiplier, active feature set
equivalence, preservation of encoder-column orthogonality, and the guaranteed decoder Lipschitz
bound `L_Γ^2 ≤ 1 + P^2` (`arXiv:2610.33784v1`).

## Main declarations

- **Weighted group-`ℓ_{2,1}` norm & constraint equivalence**:
  `Papers.«arxiv-2610.33784».weightedGroupL21Norm`,
  `Papers.«arxiv-2610.33784».sensitivity_constraint_iff_weightedGroupL21Norm_le`.
- **Group soft-thresholding & dual root equation**:
  `Papers.«arxiv-2610.33784».groupSoftThresholdCol`,
  `Papers.«arxiv-2610.33784».groupSoftThreshold`,
  `Papers.«arxiv-2610.33784».dualRootFn`,
  `Papers.«arxiv-2610.33784».existsUnique_lagrangeMultiplier`,
  `Papers.«arxiv-2610.33784».optimalLagrangeMultiplier`,
  `Papers.«arxiv-2610.33784».greedyOPMCoeffs`.
- **Exact projection, active-set equivalence & guaranteed Lipschitz bound**:
  `Papers.«arxiv-2610.33784».greedyOPMCoeffs_feasible`,
  `Papers.«arxiv-2610.33784».greedyOPMCoeffs_is_unique_projection`,
  `Papers.«arxiv-2610.33784».greedyOPMCoeffs_minimizes_constrained_obj`,
  `Papers.«arxiv-2610.33784».norm_colVec_groupSoftThreshold_pos_iff`,
  `Papers.«arxiv-2610.33784».activeOPMFeatureSet`,
  `Papers.«arxiv-2610.33784».activeOPMFeatureSet_eq_filter_featureImportance`,
  `Papers.«arxiv-2610.33784».featureDecoder_greedyOPM_eq_sum_active`,
  `Papers.«arxiv-2610.33784».dualRootFn_eq_affine_on_interval`,
  `Papers.«arxiv-2610.33784».transpose_mul_groupSoftThreshold_eq_zero`,
  `Papers.«arxiv-2610.33784».opNorm_decoderJacobianCLM_greedyOPM_sq_le`,
  `Papers.«arxiv-2610.33784».lipschitzOnWith_greedyOPMDecoder_of_convex`,
  `Papers.«arxiv-2610.33784».lipschitzOnWith_greedyOPMDecoder_of_optimalCoeffs`.

## Source correspondence

- `sections/method.tex` (`\label{sec:opm:greedy_lipschitz}`):
  - `\label{eq:greedy_sensitivity_full}`: `sensitivity_constraint_iff_weightedGroupL21Norm_le`,
    `greedyOPMCoeffs_minimizes_constrained_obj`
  - `\label{eq:greedy_sensitivity_inner}`: `weightedGroupL21Norm`, `greedyOPMCoeffs_feasible`,
    `greedyOPMCoeffs_is_unique_projection`
  - `\label{eq:soft-threshold}`: `groupSoftThresholdCol`, `groupSoftThreshold`,
    `dualRootFn`, `dualRootFn_eq_affine_on_interval`, `existsUnique_lagrangeMultiplier`,
    `optimalLagrangeMultiplier`
  - `\label{eq:lipschitz_active_set_candidate}`: `norm_colVec_groupSoftThreshold_pos_iff`,
    `activeOPMFeatureSet`, `activeOPMFeatureSet_eq_filter_featureImportance`,
    `featureDecoder_greedyOPM_eq_sum_active`
  - Lipschitz guarantee `L_Γ^2 ≤ 1 + P^2`: `transpose_mul_groupSoftThreshold_eq_zero`,
    `opNorm_decoderJacobianCLM_greedyOPM_sq_le`, `lipschitzOnWith_greedyOPMDecoder_of_convex`,
    `lipschitzOnWith_greedyOPMDecoder_of_optimalCoeffs`

## Formalization notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal

namespace Papers.arxiv_2610_33784

/-! ### 1. Weighted group-`ℓ_{2,1}` norm and group soft-thresholding -/

section SoftThreshold

variable {N M m : ℕ}

/-- The weighted group-`ℓ_{2,1}` norm `‖B‖_{2,1,η} = ∑_{k=1}^m η_k ‖b_k‖_2`. -/
def weightedGroupL21Norm (η : Fin m → ℝ) (B : Matrix (Fin N) (Fin m) ℝ) : ℝ :=
  ∑ k : Fin m, η k * ‖colVec B k‖

theorem weightedGroupL21Norm_def (η : Fin m → ℝ) (B : Matrix (Fin N) (Fin m) ℝ) :
    weightedGroupL21Norm η B = ∑ k : Fin m, η k * ‖colVec B k‖ := by
  rfl

theorem weightedGroupL21Norm_nonneg {η : Fin m → ℝ} (hη : ∀ k, 0 ≤ η k)
    (B : Matrix (Fin N) (Fin m) ℝ) :
    0 ≤ weightedGroupL21Norm η B :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (hη k) (norm_nonneg (colVec B k))

/-- Equivalence of the sensitivity constraint `√(2 / M) ∑_k η_k √a_k(B) ≤ P` with the
weighted group-`ℓ_{2,1}` ball constraint `‖B‖_{2,1,η} ≤ P`. -/
theorem sensitivity_constraint_iff_weightedGroupL21Norm_le (hM : 0 < M)
    (η : Fin m → ℝ) (B : Matrix (Fin N) (Fin m) ℝ) (P : ℝ) :
    Real.sqrt (2 / (M : ℝ)) * ∑ k : Fin m, η k * Real.sqrt (featureImportance M B k) ≤ P ↔
      weightedGroupL21Norm η B ≤ P := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  have hsum :
      Real.sqrt (2 / (M : ℝ)) * ∑ k : Fin m, η k * Real.sqrt (featureImportance M B k) =
        weightedGroupL21Norm η B := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsqrt : Real.sqrt (2 / (M : ℝ)) * Real.sqrt (featureImportance M B k) = ‖colVec B k‖ := by
      rw [featureImportance_def, ← Real.sqrt_mul (by positivity),
        ← Real.sqrt_sq (norm_nonneg (colVec B k))]
      congr 1
      field_simp
      exact Real.sq_sqrt (sq_nonneg _)
    calc Real.sqrt (2 / (M : ℝ)) * (η k * Real.sqrt (featureImportance M B k))
        = η k * (Real.sqrt (2 / (M : ℝ)) * Real.sqrt (featureImportance M B k)) := by ring
      _ = η k * ‖colVec B k‖ := by rw [hsqrt]
  rw [hsum]

/-- Columnwise group soft-thresholding `(1 - λ η / ‖b‖)_+ b` (returning `0` when `b = 0`). -/
def groupSoftThresholdCol (η lam : ℝ) (b : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  if ‖b‖ = 0 then 0 else max (1 - lam * η / ‖b‖) 0 • b

theorem groupSoftThresholdCol_def (η lam : ℝ) (b : EuclideanSpace ℝ (Fin N)) :
    groupSoftThresholdCol η lam b =
      if ‖b‖ = 0 then 0 else max (1 - lam * η / ‖b‖) 0 • b := by
  rfl

/-- Matrixwise group soft-thresholding `B̄_P` applying `groupSoftThresholdCol` to each column. -/
def groupSoftThreshold (η : Fin m → ℝ) (lam : ℝ) (Bbar : Matrix (Fin N) (Fin m) ℝ) :
    Matrix (Fin N) (Fin m) ℝ :=
  Matrix.of fun i k ↦ (groupSoftThresholdCol (η k) lam (colVec Bbar k)).ofLp i

theorem groupSoftThreshold_def (η : Fin m → ℝ) (lam : ℝ) (Bbar : Matrix (Fin N) (Fin m) ℝ) :
    groupSoftThreshold η lam Bbar =
      Matrix.of fun i k ↦ (groupSoftThresholdCol (η k) lam (colVec Bbar k)).ofLp i := by
  rfl

@[simp]
theorem colVec_groupSoftThreshold (η : Fin m → ℝ) (lam : ℝ) (Bbar : Matrix (Fin N) (Fin m) ℝ)
    (k : Fin m) :
    colVec (groupSoftThreshold η lam Bbar) k = groupSoftThresholdCol (η k) lam (colVec Bbar k) := by
  ext i
  simp [colVec_ofLp, groupSoftThreshold_def]

@[simp]
theorem groupSoftThresholdCol_zero_lam (η : ℝ) (b : EuclideanSpace ℝ (Fin N)) :
    groupSoftThresholdCol η 0 b = b := by
  rw [groupSoftThresholdCol_def]
  split_ifs with hb
  · exact (norm_eq_zero.mp hb).symm
  · simp

@[simp]
theorem groupSoftThreshold_zero_lam (η : Fin m → ℝ) (Bbar : Matrix (Fin N) (Fin m) ℝ) :
    groupSoftThreshold η 0 Bbar = Bbar := by
  ext i k
  simp [groupSoftThreshold_def, Matrix.of_apply, colVec_ofLp]

/-- Euclidean norm of a soft-thresholded column: `‖groupSoftThresholdCol η λ b‖_2 = (‖b‖_2 - λ η)_+`
for `λ ≥ 0` and `η ≥ 0`. -/
theorem norm_groupSoftThresholdCol {η lam : ℝ} (hη : 0 ≤ η) (hlam : 0 ≤ lam)
    (b : EuclideanSpace ℝ (Fin N)) :
    ‖groupSoftThresholdCol η lam b‖ = max (‖b‖ - lam * η) 0 := by
  rw [groupSoftThresholdCol_def]
  split_ifs with hb
  · rw [hb, norm_zero, zero_sub, max_eq_right]
    nlinarith
  · have hb_pos : 0 < ‖b‖ := lt_of_le_of_ne (norm_nonneg b) (Ne.symm hb)
    rw [norm_smul, Real.norm_of_nonneg (le_max_right _ _)]
    by_cases hle : ‖b‖ ≤ lam * η
    · have h1 : 1 - lam * η / ‖b‖ ≤ 0 := by
        rw [sub_nonpos, le_div_iff₀ hb_pos]
        linarith
      rw [max_eq_right h1, zero_mul, max_eq_right (sub_nonpos.mpr hle)]
    · push Not at hle
      have h1 : 0 ≤ 1 - lam * η / ‖b‖ := by
        rw [sub_nonneg, div_le_iff₀ hb_pos]
        linarith
      rw [max_eq_left h1, max_eq_left (sub_nonneg.mpr (le_of_lt hle))]
      field_simp

/-- Subgradient norm bound `‖b - groupSoftThresholdCol η λ b‖_2 ≤ λ η` for `λ ≥ 0`, `η ≥ 0`. -/
theorem norm_sub_groupSoftThresholdCol_le {η lam : ℝ} (hη : 0 ≤ η) (hlam : 0 ≤ lam)
    (b : EuclideanSpace ℝ (Fin N)) :
    ‖b - groupSoftThresholdCol η lam b‖ ≤ lam * η := by
  rw [groupSoftThresholdCol_def]
  split_ifs with hb
  · rw [sub_zero, hb]
    exact mul_nonneg hlam hη
  · have hb_pos : 0 < ‖b‖ := lt_of_le_of_ne (norm_nonneg b) (Ne.symm hb)
    by_cases hle : ‖b‖ ≤ lam * η
    · have h1 : 1 - lam * η / ‖b‖ ≤ 0 := by
        rw [sub_nonpos, le_div_iff₀ hb_pos]
        linarith
      rw [max_eq_right h1, zero_smul, sub_zero]
      exact hle
    · push Not at hle
      have h1 : 0 ≤ 1 - lam * η / ‖b‖ := by
        rw [sub_nonneg, div_le_iff₀ hb_pos]
        linarith
      rw [max_eq_left h1]
      have hdiff : b - (1 - lam * η / ‖b‖) • b = (lam * η / ‖b‖) • b := by
        rw [sub_smul, one_smul]
        abel
      rw [hdiff, norm_smul, Real.norm_of_nonneg (div_nonneg (mul_nonneg hlam hη) (le_of_lt hb_pos))]
      field_simp
      exact le_rfl

/-- Complementary slackness identity `⟨b - b_P, b_P⟩ = λ η ‖b_P‖_2` for `λ ≥ 0`, `η ≥ 0`. -/
theorem inner_sub_groupSoftThresholdCol_self {η lam : ℝ} (hη : 0 ≤ η) (hlam : 0 ≤ lam)
    (b : EuclideanSpace ℝ (Fin N)) :
    ⟪b - groupSoftThresholdCol η lam b, groupSoftThresholdCol η lam b⟫_ℝ =
      lam * η * ‖groupSoftThresholdCol η lam b‖ := by
  rw [norm_groupSoftThresholdCol hη hlam b, groupSoftThresholdCol_def]
  split_ifs with hb
  · simp [hb, max_eq_right (show -(lam * η) ≤ 0 by nlinarith)]
  · have hb_pos : 0 < ‖b‖ := lt_of_le_of_ne (norm_nonneg b) (Ne.symm hb)
    by_cases hle : ‖b‖ ≤ lam * η
    · have h1 : 1 - lam * η / ‖b‖ ≤ 0 := by
        rw [sub_nonpos, le_div_iff₀ hb_pos]
        linarith
      rw [max_eq_right h1, zero_smul, inner_zero_right,
        max_eq_right (sub_nonpos.mpr hle), mul_zero]
    · push Not at hle
      have h1 : 0 ≤ 1 - lam * η / ‖b‖ := by
        rw [sub_nonneg, div_le_iff₀ hb_pos]
        linarith
      rw [max_eq_left h1, max_eq_left (sub_nonneg.mpr (le_of_lt hle))]
      have hdiff : b - (1 - lam * η / ‖b‖) • b = (lam * η / ‖b‖) • b := by
        rw [sub_smul, one_smul]
        abel
      rw [hdiff, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
      simp only [RCLike.conj_to_real]
      field_simp

/-- Distance between a vector `b` and its group soft-thresholded image:
`‖groupSoftThresholdCol η λ b - b‖_2 = min ‖b‖_2 (λ η)` for `λ ≥ 0`, `η ≥ 0`. -/
theorem norm_groupSoftThresholdCol_sub_self {η lam : ℝ} (hη : 0 ≤ η) (hlam : 0 ≤ lam)
    (b : EuclideanSpace ℝ (Fin N)) :
    ‖groupSoftThresholdCol η lam b - b‖ = min ‖b‖ (lam * η) := by
  rw [groupSoftThresholdCol_def]
  split_ifs with hb
  · rw [zero_sub, norm_neg, hb, min_eq_left (mul_nonneg hlam hη)]
  · have hb_pos : 0 < ‖b‖ := lt_of_le_of_ne (norm_nonneg b) (Ne.symm hb)
    by_cases hle : ‖b‖ ≤ lam * η
    · have h1 : 1 - lam * η / ‖b‖ ≤ 0 := by
        rw [sub_nonpos, le_div_iff₀ hb_pos]
        linarith
      rw [max_eq_right h1, zero_smul, zero_sub, norm_neg, min_eq_left hle]
    · push Not at hle
      have h1 : 0 ≤ 1 - lam * η / ‖b‖ := by
        rw [sub_nonneg, div_le_iff₀ hb_pos]
        linarith
      rw [max_eq_left h1]
      have hdiff : (1 - lam * η / ‖b‖) • b - b = (-(lam * η / ‖b‖)) • b := by
        module
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (div_nonneg (mul_nonneg hlam hη) (le_of_lt hb_pos)),
        div_mul_cancel₀ _ (ne_of_gt hb_pos), min_eq_right (le_of_lt hle)]

end SoftThreshold

/-! ### 2. Dual scalar equation and Lagrange multiplier existence/uniqueness -/

section DualEquation

variable {N m : ℕ}

/-- The dual piecewise-linear scalar function `ψ(λ) = ∑_{k=1}^m η_k (‖b̄_k‖_2 - λ η_k)_+`. -/
def dualRootFn (η : Fin m → ℝ) (Bbar : Matrix (Fin N) (Fin m) ℝ) (lam : ℝ) : ℝ :=
  ∑ k : Fin m, η k * max (‖colVec Bbar k‖ - lam * η k) 0

theorem dualRootFn_def (η : Fin m → ℝ) (Bbar : Matrix (Fin N) (Fin m) ℝ) (lam : ℝ) :
    dualRootFn η Bbar lam = ∑ k : Fin m, η k * max (‖colVec Bbar k‖ - lam * η k) 0 := by
  rfl

/-- Piecewise-linear representation of `ψ(λ)` on any interval `[a, b]` between breakpoints
`‖b̄_k‖_2 / η_k` with active index set `I`: `ψ(λ) = ∑_{k ∈ I} η_k ‖b̄_k‖_2 - λ ∑_{k ∈ I} η_k^2`. -/
theorem dualRootFn_eq_affine_on_interval (η : Fin m → ℝ) (Bbar : Matrix (Fin N) (Fin m) ℝ)
    (I : Finset (Fin m)) {a b lam : ℝ} (hlam : lam ∈ Set.Icc a b)
    (hact : ∀ k ∈ I, ∀ t ∈ Set.Icc a b, t * η k ≤ ‖colVec Bbar k‖)
    (hinact : ∀ k ∉ I, ∀ t ∈ Set.Icc a b, ‖colVec Bbar k‖ ≤ t * η k) :
    dualRootFn η Bbar lam =
      (∑ k ∈ I, η k * ‖colVec Bbar k‖) - lam * (∑ k ∈ I, η k ^ 2) := by
  rw [dualRootFn_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ I)]
  have h1 :
      ∑ k ∈ Finset.univ.filter (· ∈ I), η k * max (‖colVec Bbar k‖ - lam * η k) 0 =
        ∑ k ∈ I, (η k * ‖colVec Bbar k‖ - lam * η k ^ 2) := by
    have hfilt : Finset.univ.filter (· ∈ I) = I := by
      ext k
      simp
    rw [hfilt]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [max_eq_left (sub_nonneg.mpr (hact k hk lam hlam))]
    ring
  have h2 :
      ∑ k ∈ Finset.univ.filter (· ∉ I), η k * max (‖colVec Bbar k‖ - lam * η k) 0 = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk' : k ∉ I := (Finset.mem_filter.mp hk).2
    rw [max_eq_right (sub_nonpos.mpr (hinact k hk' lam hlam)), mul_zero]
  rw [h1, h2, add_zero, Finset.sum_sub_distrib, Finset.mul_sum]

/-- For `λ ≥ 0` and `η ≥ 0`, `ψ(λ) = ‖groupSoftThreshold η λ B̄‖_{2,1,η}`. -/
theorem dualRootFn_eq_weightedGroupL21Norm {η : Fin m → ℝ} (hη : ∀ k, 0 ≤ η k)
    {lam : ℝ} (hlam : 0 ≤ lam) (Bbar : Matrix (Fin N) (Fin m) ℝ) :
    dualRootFn η Bbar lam = weightedGroupL21Norm η (groupSoftThreshold η lam Bbar) := by
  rw [dualRootFn_def, weightedGroupL21Norm_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [colVec_groupSoftThreshold, norm_groupSoftThresholdCol (hη k) hlam]

/-- At `λ = 0`, `ψ(0) = ‖B̄‖_{2,1,η}` when `η ≥ 0`. -/
theorem dualRootFn_zero {η : Fin m → ℝ} (hη : ∀ k, 0 ≤ η k)
    (Bbar : Matrix (Fin N) (Fin m) ℝ) :
    dualRootFn η Bbar 0 = weightedGroupL21Norm η Bbar := by
  rw [dualRootFn_eq_weightedGroupL21Norm hη le_rfl, groupSoftThreshold_zero_lam]

/-- `ψ` is continuous on `ℝ`. -/
theorem continuous_dualRootFn (η : Fin m → ℝ) (Bbar : Matrix (Fin N) (Fin m) ℝ) :
    Continuous (dualRootFn η Bbar) := by
  unfold dualRootFn
  fun_prop

/-- `ψ` is monotone non-increasing on `ℝ` when `η ≥ 0`. -/
theorem antitone_dualRootFn {η : Fin m → ℝ} (hη : ∀ k, 0 ≤ η k)
    (Bbar : Matrix (Fin N) (Fin m) ℝ) :
    Antitone (dualRootFn η Bbar) := by
  intro lam₁ lam₂ hlam
  rw [dualRootFn_def, dualRootFn_def]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (hη k)
  exact max_le_max_right 0 (sub_le_sub_left (mul_le_mul_of_nonneg_right hlam (hη k)) _)

/-- `ψ` is strictly decreasing wherever `ψ(λ₁) > 0`. -/
theorem strictAntiOn_dualRootFn_pos {η : Fin m → ℝ} (hη : ∀ k, 0 ≤ η k)
    (Bbar : Matrix (Fin N) (Fin m) ℝ) {lam₁ lam₂ : ℝ} (hlt : lam₁ < lam₂)
    (hpos : 0 < dualRootFn η Bbar lam₁) :
    dualRootFn η Bbar lam₂ < dualRootFn η Bbar lam₁ := by
  rw [dualRootFn_def] at hpos ⊢
  have hex : ∃ k ∈ Finset.univ, 0 < η k * max (‖colVec Bbar k‖ - lam₁ * η k) 0 := by
    by_contra! hall
    have hle : ∑ k : Fin m, η k * max (‖colVec Bbar k‖ - lam₁ * η k) 0 ≤ 0 :=
      Finset.sum_nonpos hall
    linarith
  obtain ⟨k₀, _, hk₀⟩ := hex
  have hη₀ : 0 < η k₀ := by
    by_contra! hle0
    have heq0 : η k₀ = 0 := le_antisymm hle0 (hη k₀)
    simp [heq0] at hk₀
  have hm₀ : 0 < max (‖colVec Bbar k₀‖ - lam₁ * η k₀) 0 :=
    pos_of_mul_pos_right hk₀ (le_of_lt hη₀)
  have hsub₀ : 0 < ‖colVec Bbar k₀‖ - lam₁ * η k₀ := by
    by_contra! hle
    rw [max_eq_right hle] at hm₀
    exact lt_irrefl 0 hm₀
  refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
  · refine mul_le_mul_of_nonneg_left ?_ (hη k)
    exact max_le_max_right 0 (sub_le_sub_left (mul_le_mul_of_nonneg_right (le_of_lt hlt) (hη k)) _)
  · refine mul_lt_mul_of_pos_left ?_ hη₀
    rw [max_eq_left (le_of_lt hsub₀)]
    exact max_lt (by nlinarith) hsub₀

/-- Explicit finite threshold `Λ ≥ 0` above which `ψ(Λ) = 0`. -/
def dualZeroThreshold (η : Fin m → ℝ) (Bbar : Matrix (Fin N) (Fin m) ℝ) : ℝ :=
  ∑ k : Fin m, if η k = 0 then 0 else ‖colVec Bbar k‖ / η k

theorem dualZeroThreshold_def (η : Fin m → ℝ) (Bbar : Matrix (Fin N) (Fin m) ℝ) :
    dualZeroThreshold η Bbar = ∑ k : Fin m, if η k = 0 then 0 else ‖colVec Bbar k‖ / η k := by
  rfl

theorem dualZeroThreshold_nonneg {η : Fin m → ℝ} (hη : ∀ k, 0 ≤ η k)
    (Bbar : Matrix (Fin N) (Fin m) ℝ) :
    0 ≤ dualZeroThreshold η Bbar := by
  refine Finset.sum_nonneg fun k _ ↦ ?_
  split_ifs with h0
  · exact le_rfl
  · exact div_nonneg (norm_nonneg _) (hη k)

theorem dualRootFn_dualZeroThreshold {η : Fin m → ℝ} (hη : ∀ k, 0 ≤ η k)
    (Bbar : Matrix (Fin N) (Fin m) ℝ) :
    dualRootFn η Bbar (dualZeroThreshold η Bbar) = 0 := by
  rw [dualRootFn_def]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases h0 : η k = 0
  · simp [h0]
  · have hη_pos : 0 < η k := lt_of_le_of_ne (hη k) (Ne.symm h0)
    have hterm_le : ‖colVec Bbar k‖ / η k ≤ dualZeroThreshold η Bbar := by
      have hsingle := Finset.single_le_sum
        (f := fun j : Fin m ↦ if η j = 0 then 0 else ‖colVec Bbar j‖ / η j)
        (fun j _ ↦ by
          split_ifs
          · exact le_rfl
          · exact div_nonneg (norm_nonneg _) (hη j))
        (Finset.mem_univ k)
      simpa [dualZeroThreshold_def, h0] using hsingle
    have hmul : ‖colVec Bbar k‖ ≤ dualZeroThreshold η Bbar * η k := (div_le_iff₀ hη_pos).mp hterm_le
    rw [max_eq_right (sub_nonpos.mpr hmul), mul_zero]

/-- Whenever `0 < P < ‖B̄‖_{2,1,η}`, there exists a unique Lagrange multiplier `λ > 0` such
that `ψ(λ) = P`. -/
theorem existsUnique_lagrangeMultiplier {η : Fin m → ℝ} (hη : ∀ k, 0 ≤ η k)
    (Bbar : Matrix (Fin N) (Fin m) ℝ) {P : ℝ} (hP0 : 0 < P)
    (hP : P < weightedGroupL21Norm η Bbar) :
    ∃! lam : ℝ, 0 < lam ∧ dualRootFn η Bbar lam = P := by
  set Λ := dualZeroThreshold η Bbar
  have hΛ_nonneg : 0 ≤ Λ := dualZeroThreshold_nonneg hη Bbar
  have hΛ0 : dualRootFn η Bbar Λ = 0 := dualRootFn_dualZeroThreshold hη Bbar
  have h0 : dualRootFn η Bbar 0 = weightedGroupL21Norm η Bbar := dualRootFn_zero hη Bbar
  have hΛ_pos : 0 < Λ := by
    by_contra! hle
    have heq : Λ = 0 := le_antisymm hle hΛ_nonneg
    rw [heq, h0] at hΛ0
    linarith
  have hmem : P ∈ Set.Icc (dualRootFn η Bbar Λ) (dualRootFn η Bbar 0) :=
    ⟨by linarith, by linarith⟩
  obtain ⟨lam, hlam_mem, hlam_eq⟩ :=
    intermediate_value_Icc' (le_of_lt hΛ_pos) (continuous_dualRootFn η Bbar).continuousOn hmem
  have hlam_pos : 0 < lam := by
    rcases eq_or_lt_of_le hlam_mem.1 with rfl | hpos
    · rw [h0] at hlam_eq
      linarith
    · exact hpos
  refine ⟨lam, ⟨hlam_pos, hlam_eq⟩, ?_⟩
  intro lam' ⟨_, hlam'_eq⟩
  rcases lt_trichotomy lam' lam with hlt | rfl | hgt
  · have hpos' : 0 < dualRootFn η Bbar lam' := by linarith
    have hstrict := strictAntiOn_dualRootFn_pos hη Bbar hlt hpos'
    linarith
  · rfl
  · have hpos : 0 < dualRootFn η Bbar lam := by linarith
    have hstrict := strictAntiOn_dualRootFn_pos hη Bbar hgt hpos
    linarith

/-- The optimal Lagrange multiplier `λ ≥ 0` for projection onto the weighted group-`ℓ_{2,1}`
ball of radius `P`: `0` when `‖B̄‖_{2,1,η} ≤ P`, `dualZeroThreshold η B̄` when
`P ≤ 0 < ‖B̄‖_{2,1,η}`, and the unique root `λ > 0` of `ψ(λ) = P` when `0 < P < ‖B̄‖_{2,1,η}`. -/
def optimalLagrangeMultiplier (η : Fin m → ℝ) (Bbar : Matrix (Fin N) (Fin m) ℝ)
    (P : ℝ) : ℝ :=
  if h1 : weightedGroupL21Norm η Bbar ≤ P then 0
  else if hP0 : 0 < P then
    if hη : ∀ k, 0 ≤ η k then
      Classical.choose (existsUnique_lagrangeMultiplier hη Bbar hP0 (lt_of_not_ge h1)).exists
    else 0
  else dualZeroThreshold η Bbar

theorem optimalLagrangeMultiplier_def (η : Fin m → ℝ) (Bbar : Matrix (Fin N) (Fin m) ℝ)
    (P : ℝ) :
    optimalLagrangeMultiplier η Bbar P =
      if h1 : weightedGroupL21Norm η Bbar ≤ P then 0
      else if hP0 : 0 < P then
        if hη : ∀ k, 0 ≤ η k then
          Classical.choose (existsUnique_lagrangeMultiplier hη Bbar hP0 (lt_of_not_ge h1)).exists
        else 0
      else dualZeroThreshold η Bbar := by
  rfl

theorem optimalLagrangeMultiplier_nonneg {η : Fin m → ℝ} (hη : ∀ k, 0 ≤ η k)
    (Bbar : Matrix (Fin N) (Fin m) ℝ) {P : ℝ} :
    0 ≤ optimalLagrangeMultiplier η Bbar P := by
  by_cases h1 : weightedGroupL21Norm η Bbar ≤ P
  · simp [optimalLagrangeMultiplier_def, h1]
  · by_cases hP0 : 0 < P
    · simp only [optimalLagrangeMultiplier_def, dite_eq_right h1, dite_eq_left hP0,
        dite_eq_left hη]
      exact le_of_lt (Classical.choose_spec
        (existsUnique_lagrangeMultiplier hη Bbar hP0 (lt_of_not_ge h1)).exists).1
    · simp only [optimalLagrangeMultiplier_def, dite_eq_right h1, dite_eq_right hP0]
      exact dualZeroThreshold_nonneg hη Bbar

/-- The sensitivity-constrained coefficient matrix `B̄_P` computed by group soft-thresholding
at the optimal Lagrange multiplier `λ(P)`. -/
def greedyOPMCoeffs (η : Fin m → ℝ) (Bbar : Matrix (Fin N) (Fin m) ℝ) (P : ℝ) :
    Matrix (Fin N) (Fin m) ℝ :=
  groupSoftThreshold η (optimalLagrangeMultiplier η Bbar P) Bbar

theorem greedyOPMCoeffs_def (η : Fin m → ℝ) (Bbar : Matrix (Fin N) (Fin m) ℝ) (P : ℝ) :
    greedyOPMCoeffs η Bbar P =
      groupSoftThreshold η (optimalLagrangeMultiplier η Bbar P) Bbar := by
  rfl

end DualEquation

/-! ### 3. Exact Euclidean projection, active-set equivalence & Lipschitz guarantee -/

section ProjectionAndLipschitz

variable {N n M m : ℕ}

/-- Feasibility of `B̄_P`: `‖B̄_P‖_{2,1,η} ≤ P` for every `P ≥ 0` and `η ≥ 0`. -/
theorem greedyOPMCoeffs_feasible {η : Fin m → ℝ} (hη : ∀ k, 0 ≤ η k)
    (Bbar : Matrix (Fin N) (Fin m) ℝ) {P : ℝ} (hP : 0 ≤ P) :
    weightedGroupL21Norm η (greedyOPMCoeffs η Bbar P) ≤ P := by
  by_cases h1 : weightedGroupL21Norm η Bbar ≤ P
  · simp [greedyOPMCoeffs_def, optimalLagrangeMultiplier_def, h1]
  · by_cases hP0 : 0 < P
    · simp only [greedyOPMCoeffs_def, optimalLagrangeMultiplier_def,
        dite_eq_right h1, dite_eq_left hP0, dite_eq_left hη]
      have hspec := Classical.choose_spec
        (existsUnique_lagrangeMultiplier hη Bbar hP0 (lt_of_not_ge h1)).exists
      rw [← dualRootFn_eq_weightedGroupL21Norm hη (le_of_lt hspec.1), hspec.2]
    · simp only [greedyOPMCoeffs_def, optimalLagrangeMultiplier_def,
        dite_eq_right h1, dite_eq_right hP0]
      have hPeq : P = 0 := le_antisymm (le_of_not_gt hP0) hP
      rw [← dualRootFn_eq_weightedGroupL21Norm hη (dualZeroThreshold_nonneg hη Bbar),
        dualRootFn_dualZeroThreshold hη Bbar, hPeq]

/-- Complementary slackness for `B̄_P`: `λ(P) * (‖B̄_P‖_{2,1,η} - P) = 0`. -/
theorem optimalLagrangeMultiplier_mul_slack {η : Fin m → ℝ} (hη : ∀ k, 0 ≤ η k)
    (Bbar : Matrix (Fin N) (Fin m) ℝ) {P : ℝ} (hP : 0 ≤ P) :
    optimalLagrangeMultiplier η Bbar P *
      (weightedGroupL21Norm η (greedyOPMCoeffs η Bbar P) - P) = 0 := by
  by_cases h1 : weightedGroupL21Norm η Bbar ≤ P
  · simp [greedyOPMCoeffs_def, optimalLagrangeMultiplier_def, h1]
  · by_cases hP0 : 0 < P
    · simp only [greedyOPMCoeffs_def, optimalLagrangeMultiplier_def,
        dite_eq_right h1, dite_eq_left hP0, dite_eq_left hη]
      have hspec := Classical.choose_spec
        (existsUnique_lagrangeMultiplier hη Bbar hP0 (lt_of_not_ge h1)).exists
      rw [← dualRootFn_eq_weightedGroupL21Norm hη (le_of_lt hspec.1), hspec.2, sub_self, mul_zero]
    · simp only [greedyOPMCoeffs_def, optimalLagrangeMultiplier_def,
        dite_eq_right h1, dite_eq_right hP0]
      have hPeq : P = 0 := le_antisymm (le_of_not_gt hP0) hP
      rw [← dualRootFn_eq_weightedGroupL21Norm hη (dualZeroThreshold_nonneg hη Bbar),
        dualRootFn_dualZeroThreshold hη Bbar, hPeq, sub_self, mul_zero]

/-- Exact Euclidean projection optimality and strict uniqueness of `B̄_P` onto the weighted
group-`ℓ_{2,1}` ball `{ B | ‖B‖_{2,1,η} ≤ P }`. -/
theorem greedyOPMCoeffs_is_unique_projection {η : Fin m → ℝ} (hη : ∀ k, 0 ≤ η k)
    (Bbar : Matrix (Fin N) (Fin m) ℝ) {P : ℝ} (hP : 0 ≤ P)
    {B : Matrix (Fin N) (Fin m) ℝ} (hB : weightedGroupL21Norm η B ≤ P) :
    (1 / 2 : ℝ) * ‖greedyOPMCoeffs η Bbar P - Bbar‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖B - Bbar‖ ^ 2 ∧
      ((1 / 2 : ℝ) * ‖B - Bbar‖ ^ 2 = (1 / 2 : ℝ) * ‖greedyOPMCoeffs η Bbar P - Bbar‖ ^ 2 ↔
        B = greedyOPMCoeffs η Bbar P) := by
  set BbarP := greedyOPMCoeffs η Bbar P
  set lam := optimalLagrangeMultiplier η Bbar P
  have hlam : 0 ≤ lam := optimalLagrangeMultiplier_nonneg hη Bbar
  have hinner_le : ⟪Bbar - BbarP, B - BbarP⟫_ℝ ≤ 0 := by
    have hsum_eq :
        ⟪Bbar - BbarP, B - BbarP⟫_ℝ =
          ∑ k : Fin m, ⟪colVec Bbar k - colVec BbarP k, colVec B k - colVec BbarP k⟫_ℝ := by
      rw [Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [colVec_ofLp]
      ring
    rw [hsum_eq]
    calc ∑ k : Fin m, ⟪colVec Bbar k - colVec BbarP k, colVec B k - colVec BbarP k⟫_ℝ
        = ∑ k : Fin m, (⟪colVec Bbar k - colVec BbarP k, colVec B k⟫_ℝ -
            ⟪colVec Bbar k - colVec BbarP k, colVec BbarP k⟫_ℝ) := by
          refine Finset.sum_congr rfl fun k _ ↦ inner_sub_right _ _ _
      _ ≤ ∑ k : Fin m, (lam * η k * ‖colVec B k‖ - lam * η k * ‖colVec BbarP k‖) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hcolBbarP : colVec BbarP k = groupSoftThresholdCol (η k) lam (colVec Bbar k) := by
            simp only [BbarP, greedyOPMCoeffs_def, lam, colVec_groupSoftThreshold]
          have hcs : ⟪colVec Bbar k - colVec BbarP k, colVec B k⟫_ℝ ≤
              lam * η k * ‖colVec B k‖ := by
            rw [hcolBbarP]
            exact (real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_right
                (norm_sub_groupSoftThresholdCol_le (hη k) hlam (colVec Bbar k))
                (norm_nonneg (colVec B k)))
          have hslack : ⟪colVec Bbar k - colVec BbarP k, colVec BbarP k⟫_ℝ =
              lam * η k * ‖colVec BbarP k‖ := by
            rw [hcolBbarP]
            exact inner_sub_groupSoftThresholdCol_self (hη k) hlam (colVec Bbar k)
          linarith
      _ = lam * (weightedGroupL21Norm η B - weightedGroupL21Norm η BbarP) := by
          rw [weightedGroupL21Norm_def, weightedGroupL21Norm_def, ← Finset.sum_sub_distrib,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ lam * (P - weightedGroupL21Norm η BbarP) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_right hB _) hlam
      _ = 0 := by
          have hsl := optimalLagrangeMultiplier_mul_slack hη Bbar hP
          linarith
  have hpyth :
      ‖B - Bbar‖ ^ 2 =
        ‖B - BbarP‖ ^ 2 + ‖BbarP - Bbar‖ ^ 2 - 2 * ⟪Bbar - BbarP, B - BbarP⟫_ℝ := by
    have hsplit : B - Bbar = (B - BbarP) + (BbarP - Bbar) := by abel
    rw [hsplit, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    have hneg1 : ⟪B - BbarP, BbarP - Bbar⟫_ℝ = -⟪Bbar - BbarP, B - BbarP⟫_ℝ := by
      rw [real_inner_comm, show BbarP - Bbar = -(Bbar - BbarP) by abel, inner_neg_left]
    have hneg2 : ⟪BbarP - Bbar, B - BbarP⟫_ℝ = -⟪Bbar - BbarP, B - BbarP⟫_ℝ := by
      rw [show BbarP - Bbar = -(Bbar - BbarP) by abel, inner_neg_left]
    rw [hneg1, hneg2]
    ring
  refine ⟨by nlinarith [sq_nonneg ‖B - BbarP‖], ?_⟩
  constructor
  · intro heq
    have hsq0 : ‖B - BbarP‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖B - BbarP‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
  · rintro rfl
    rfl

/-- Combined with completing the square, `B̄_P` is the unique global minimizer of the
sensitivity-constrained orthogonal polynomial manifold reconstruction objective. -/
theorem greedyOPMCoeffs_minimizes_constrained_obj (hM : 0 < M)
    {Q : Matrix (Fin m) (Fin M) ℝ} (hQ : IsEmpiricalOrthonormalFeatures M Q)
    (E : Matrix (Fin N) (Fin M) ℝ) {η : Fin m → ℝ} (hη : ∀ k, 0 ≤ η k)
    {P : ℝ} (hP : 0 ≤ P) {B : Matrix (Fin N) (Fin m) ℝ}
    (hB : Real.sqrt (2 / (M : ℝ)) * ∑ k : Fin m, η k * Real.sqrt (featureImportance M B k) ≤ P) :
    (1 / 2 : ℝ) * ‖E - greedyOPMCoeffs η (optimalCoeffs M E Q) P * Q‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖E - B * Q‖ ^ 2 := by
  have hB' : weightedGroupL21Norm η B ≤ P :=
    (sensitivity_constraint_iff_weightedGroupL21Norm_le hM η B P).mp hB
  have hproj := (greedyOPMCoeffs_is_unique_projection hη (optimalCoeffs M E Q) hP hB').1
  rw [frobenius_obj_complete_square hM hQ E (greedyOPMCoeffs η (optimalCoeffs M E Q) P),
    frobenius_obj_complete_square hM hQ E B]
  have hM_nonneg : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
  nlinarith

/-- Active feature set characterization: `‖b̄_{P, k}‖_2 > 0 ↔ a_k(B̄) > M (λ η_k)^2 / 2`. -/
theorem norm_colVec_groupSoftThreshold_pos_iff (hM : 0 < M)
    {η : Fin m → ℝ} (hη : ∀ k, 0 ≤ η k) {lam : ℝ} (hlam : 0 ≤ lam)
    (Bbar : Matrix (Fin N) (Fin m) ℝ) (k : Fin m) :
    0 < ‖colVec (groupSoftThreshold η lam Bbar) k‖ ↔
      ((M : ℝ) * (lam * η k) ^ 2) / 2 < featureImportance M Bbar k := by
  rw [colVec_groupSoftThreshold, norm_groupSoftThresholdCol (hη k) hlam, featureImportance_def]
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hprod : 0 ≤ lam * η k := mul_nonneg hlam (hη k)
  have hnorm : 0 ≤ ‖colVec Bbar k‖ := norm_nonneg _
  constructor
  · intro hpos
    have hgt : lam * η k < ‖colVec Bbar k‖ := by
      by_contra! hle
      rw [max_eq_right (sub_nonpos.mpr hle)] at hpos
      exact lt_irrefl 0 hpos
    have hsq : (lam * η k) ^ 2 < ‖colVec Bbar k‖ ^ 2 := by nlinarith
    nlinarith
  · intro hgt
    have hsq : (lam * η k) ^ 2 < ‖colVec Bbar k‖ ^ 2 := by nlinarith
    have hlt : lam * η k < ‖colVec Bbar k‖ := by nlinarith
    rw [max_eq_left (sub_nonneg.mpr (le_of_lt hlt))]
    linarith

/-- The active nonlinear feature set `𝒜_P = { k | ‖b̄_{P, k}‖_2 > 0 }` selected by Greedy-OPM. -/
def activeOPMFeatureSet (η : Fin m → ℝ) (Bbar : Matrix (Fin N) (Fin m) ℝ) (P : ℝ) :
    Finset (Fin m) :=
  Finset.univ.filter fun k ↦ 0 < ‖colVec (greedyOPMCoeffs η Bbar P) k‖

theorem activeOPMFeatureSet_def (η : Fin m → ℝ) (Bbar : Matrix (Fin N) (Fin m) ℝ) (P : ℝ) :
    activeOPMFeatureSet η Bbar P =
      Finset.univ.filter fun k ↦ 0 < ‖colVec (greedyOPMCoeffs η Bbar P) k‖ := by
  rfl

/-- Active-set equivalence (`\label{eq:lipschitz_active_set_candidate}`):
`𝒜_P = { k | a_k(B̄) > M (λ η_k)^2 / 2 }`. -/
theorem activeOPMFeatureSet_eq_filter_featureImportance (hM : 0 < M)
    {η : Fin m → ℝ} (hη : ∀ k, 0 ≤ η k) (Bbar : Matrix (Fin N) (Fin m) ℝ) (P : ℝ) :
    activeOPMFeatureSet η Bbar P =
      Finset.univ.filter fun k ↦
        ((M : ℝ) * (optimalLagrangeMultiplier η Bbar P * η k) ^ 2) / 2 <
          featureImportance M Bbar k := by
  ext k
  simp only [activeOPMFeatureSet_def, greedyOPMCoeffs_def, Finset.mem_filter, Finset.mem_univ,
    true_and]
  exact norm_colVec_groupSoftThreshold_pos_iff hM hη
    (optimalLagrangeMultiplier_nonneg hη Bbar) Bbar k

/-- Retaining only the nonlinear features indexed by `𝒜_P` produces the exact same decoder
evaluation `Γ_P(ŝ)` as summing over all `m` candidate features. -/
theorem featureDecoder_greedyOPM_eq_sum_active (sref : EuclideanSpace ℝ (Fin N))
    (V : Matrix (Fin N) (Fin n) ℝ) (η : Fin m → ℝ) (Bbar : Matrix (Fin N) (Fin m) ℝ)
    (P : ℝ) (q : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (shat : EuclideanSpace ℝ (Fin n)) :
    featureDecoder sref V (greedyOPMCoeffs η Bbar P) q shat =
      sref + V.toEuclideanLin shat +
        ∑ k ∈ activeOPMFeatureSet η Bbar P,
          q k shat • colVec (greedyOPMCoeffs η Bbar P) k := by
  rw [featureDecoder_def, activeOPMFeatureSet_def]
  congr 1
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
  have hle : ¬(0 < ‖colVec (greedyOPMCoeffs η Bbar P) k‖) := by
    simpa using hk
  have hcol0 : colVec (greedyOPMCoeffs η Bbar P) k = 0 :=
    norm_eq_zero.mp (le_antisymm (le_of_not_gt hle) (norm_nonneg _))
  simp [hcol0]

/-- Group soft-thresholding only rescales columns of `B̄`, so `Vᵀ * B̄ = 0` implies
`Vᵀ * groupSoftThreshold η λ B̄ = 0`. -/
theorem transpose_mul_groupSoftThreshold_eq_zero {V : Matrix (Fin N) (Fin n) ℝ}
    {Bbar : Matrix (Fin N) (Fin m) ℝ} (hVB : Vᵀ * Bbar = 0)
    (η : Fin m → ℝ) (lam : ℝ) :
    Vᵀ * groupSoftThreshold η lam Bbar = 0 := by
  ext r k
  simp only [Matrix.mul_apply, Matrix.zero_apply, groupSoftThreshold_def, Matrix.of_apply,
    groupSoftThresholdCol_def]
  split_ifs with hb
  · simp
  · have hrow : ∑ i : Fin N, Vᵀ r i * Bbar i k = 0 := by
      have := congr_fun (congr_fun hVB r) k
      simpa [Matrix.mul_apply] using this
    calc ∑ i : Fin N, Vᵀ r i * (max (1 - lam * η k / ‖colVec Bbar k‖) 0 • colVec Bbar k).ofLp i
        = max (1 - lam * η k / ‖colVec Bbar k‖) 0 * ∑ i : Fin N, Vᵀ r i * Bbar i k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [colVec_ofLp]
          ring
      _ = 0 := by rw [hrow, mul_zero]

/-- Guaranteed Jacobian operator-norm bound `‖J_{Γ_P}(ŝ)‖^2 ≤ 1 + P^2` for Greedy-OPM. -/
theorem opNorm_decoderJacobianCLM_greedyOPM_sq_le (hM : 0 < M)
    {V : Matrix (Fin N) (Fin n) ℝ} (hV : V.IsOrthonormalCols)
    {Bbar : Matrix (Fin N) (Fin m) ℝ} (hVB : Vᵀ * Bbar = 0)
    {η : Fin m → ℝ} (hη : ∀ k, 0 ≤ η k) {P : ℝ} (hP : 0 ≤ P)
    {g : Fin m → EuclideanSpace ℝ (Fin n)} (hg : ∀ k : Fin m, ‖g k‖ ≤ η k) :
    ‖decoderJacobianCLM V (greedyOPMCoeffs η Bbar P) g‖ ^ 2 ≤ 1 + P ^ 2 := by
  set BbarP := greedyOPMCoeffs η Bbar P
  have hVBP : Vᵀ * BbarP = 0 := transpose_mul_groupSoftThreshold_eq_zero hVB η _
  have hop := opNorm_decoderJacobianCLM_sq_le hM hV hVBP hg
  have hfeas := greedyOPMCoeffs_feasible hη Bbar hP
  have hsens := (sensitivity_constraint_iff_weightedGroupL21Norm_le hM η BbarP P).mpr hfeas
  have hnonneg :
      0 ≤ Real.sqrt (2 / (M : ℝ)) * ∑ k : Fin m, η k * Real.sqrt (featureImportance M BbarP k) :=
    mul_nonneg (Real.sqrt_nonneg _)
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hη k) (Real.sqrt_nonneg _))
  have hsq :
      (2 / (M : ℝ)) * (∑ k : Fin m, η k * Real.sqrt (featureImportance M BbarP k)) ^ 2 ≤ P ^ 2 := by
    calc (2 / (M : ℝ)) * (∑ k : Fin m, η k * Real.sqrt (featureImportance M BbarP k)) ^ 2
        = (Real.sqrt (2 / (M : ℝ)) *
            ∑ k : Fin m, η k * Real.sqrt (featureImportance M BbarP k)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
      _ ≤ P ^ 2 := by nlinarith
  linarith

/-- Guaranteed global Lipschitz bound `Lip(Γ_P | Ω) ≤ √(1 + P^2)` on any convex domain
`Ω ⊆ ℝ^n` for the Greedy-OPM decoder. -/
theorem lipschitzOnWith_greedyOPMDecoder_of_convex (hM : 0 < M)
    {V : Matrix (Fin N) (Fin n) ℝ} (hV : V.IsOrthonormalCols)
    {Bbar : Matrix (Fin N) (Fin m) ℝ} (hVB : Vᵀ * Bbar = 0)
    (sref : EuclideanSpace ℝ (Fin N))
    (q : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Convex ℝ Ω)
    {η : Fin m → ℝ} (hη : ∀ k, 0 ≤ η k) {P : ℝ} (hP : 0 ≤ P)
    (hq : ∀ k : Fin m, ∀ shat ∈ Ω, HasGradientAt (q k) (g k shat) shat)
    (hg : ∀ k : Fin m, ∀ shat ∈ Ω, ‖g k shat‖ ≤ η k) :
    LipschitzOnWith (Real.toNNReal (Real.sqrt (1 + P ^ 2)))
      (featureDecoder sref V (greedyOPMCoeffs η Bbar P) q) Ω := by
  have hL_nonneg : 0 ≤ Real.sqrt (1 + P ^ 2) := Real.sqrt_nonneg _
  refine hΩ.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
    (f' := fun shat ↦ decoderJacobianCLM V (greedyOPMCoeffs η Bbar P) (fun k ↦ g k shat))
    (fun shat hshat ↦
      (hasFDerivAt_featureDecoder sref V (greedyOPMCoeffs η Bbar P) q g shat
        (fun k ↦ hq k shat hshat)).hasFDerivWithinAt)
    (fun shat hshat ↦ ?_)
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hL_nonneg]
  have hsq := opNorm_decoderJacobianCLM_greedyOPM_sq_le hM hV hVB hη hP
    (fun k ↦ hg k shat hshat)
  have hL_sq : Real.sqrt (1 + P ^ 2) ^ 2 = 1 + P ^ 2 := Real.sq_sqrt (by positivity)
  nlinarith [norm_nonneg (decoderJacobianCLM V (greedyOPMCoeffs η Bbar P) (fun k ↦ g k shat))]

/-- End-to-end Greedy-OPM decoder Lipschitz guarantee on any nonempty compact convex domain
`Ω ⊆ ℝ^n` (such as the dilated bounding box `Ω_δ`), starting directly from an orthonormal
encoder `V`, shifted data `S`, feature matrix `Q`, polynomial features `q_1, …, q_m`, and
sensitivities `η_k = sup_{z ∈ Ω} ‖∇q_k(z)‖_2`. -/
theorem lipschitzOnWith_greedyOPMDecoder_of_optimalCoeffs (hM : 0 < M)
    {V : Matrix (Fin N) (Fin n) ℝ} (hV : V.IsOrthonormalCols)
    (sref : EuclideanSpace ℝ (Fin N)) (S : Matrix (Fin N) (Fin M) ℝ)
    (Q : Matrix (Fin m) (Fin M) ℝ) (q : Fin m → MvPolynomial (Fin n) ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_ne : Ω.Nonempty)
    (hΩ_comp : IsCompact Ω) (hΩ_conv : Convex ℝ Ω)
    {P : ℝ} (hP : 0 ≤ P) :
    let η : Fin m → ℝ := fun k ↦ sSup ((fun z ↦ ‖polyGrad (q k) z‖) '' Ω)
    let Bbar : Matrix (Fin N) (Fin m) ℝ := optimalCoeffs M (projectionResidual V S) Q
    LipschitzOnWith (Real.toNNReal (Real.sqrt (1 + P ^ 2)))
      (featureDecoder sref V (greedyOPMCoeffs η Bbar P)
        (fun k z ↦ MvPolynomial.eval z.ofLp (q k))) Ω := by
  intro η Bbar
  have hVB : Vᵀ * Bbar = 0 := transpose_mul_optimalCoeffs_projectionResidual_eq_zero M hV S Q
  have hbdd : ∀ k : Fin m, BddAbove ((fun z ↦ ‖polyGrad (q k) z‖) '' Ω) := fun k ↦
    (hΩ_comp.image (continuous_polyGrad (q k)).norm).bddAbove
  have hg : ∀ k : Fin m, ∀ z ∈ Ω, ‖polyGrad (q k) z‖ ≤ η k := fun k z hz ↦
    le_csSup (hbdd k) ⟨z, hz, rfl⟩
  have hη : ∀ k : Fin m, 0 ≤ η k := fun k ↦ by
    obtain ⟨z₀, hz₀⟩ := hΩ_ne
    exact (norm_nonneg (polyGrad (q k) z₀)).trans (hg k z₀ hz₀)
  exact lipschitzOnWith_greedyOPMDecoder_of_convex hM hV hVB sref
    (fun k z ↦ MvPolynomial.eval z.ofLp (q k)) (fun k z ↦ polyGrad (q k) z)
    hΩ_conv hη hP (fun k z _ ↦ hasGradientAt_mvPolynomial_eval (q k) z) hg

end ProjectionAndLipschitz

end Papers.arxiv_2610_33784
