module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Poulami Paul, Chanchal Kundu, "Normalized
   Fractional Order Entropy-Based Decision-Making Models under Risk", arXiv:2601.19715 (v1),
   https://arxiv.org/abs/2601.19715. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_19715.RiskModels

/-!
# Fundamental Properties of the NEU-FE and NEU-FEV Risk Measures

Formalization of Theorems 1, 2, and 3 in Section 3.1 ("Properties of the NEU-FE and NEU-FEV
measures of risk") of Poulami Paul and Chanchal Kundu, "Normalized Fractional Order Entropy-Based
Decision-Making Models under Risk" (`arXiv:2601.19715v1`), including boundary counterexamples,
the refutation of the literal NEU-FEV claim in Theorem 2, non-vacuity of the
standing model hypotheses, and sharp conditions restoring each claim.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_19715.pairAction`: two-action decision model helper with normalizer API.
- `Papers.arxiv_2601_19715.thm_1_neufe_iff`, `Papers.arxiv_2601_19715.thm_1_neufe`,
  `Papers.arxiv_2601_19715.thm_1_neufev_iff`, and `λ = 0` counterexamples: equal-utility
  ordering by entropy and entropy-plus-variance for `λ > 0`.
- `Papers.arxiv_2601_19715.thm_4_1_neufe_iff`, `Papers.arxiv_2601_19715.thm_4_1_neufe`,
  `Papers.arxiv_2601_19715.thm_4_1_neufe_counterexample_lam_one`: equal-entropy NEU-FE
  monotonicity in expected utility for `λ < 1` and boundary failure at `λ = 1`.
- `Papers.arxiv_2601_19715.standing_hypotheses_nonvacuous`,
  `Papers.arxiv_2601_19715.thm_4_1_neufev_disproof`,
  `Papers.arxiv_2601_19715.thm_4_1_neufev_not_forall`,
  `Papers.arxiv_2601_19715.thm_4_1_neufev_converse_disproof`: literal refutation of the
  NEU-FEV part of Theorem 2 under all standing model hypotheses.
- `Papers.arxiv_2601_19715.thm_4_1_neufev_iff_of_variance_eq`,
  `Papers.arxiv_2601_19715.thm_4_1_neufev_iff_of_normalizedEntropy_eq_zero`: sharp repairs.
- `Papers.arxiv_2601_19715.thm_3_part1_neufe`, `Papers.arxiv_2601_19715.thm_3_part1_neufev`,
  `Papers.arxiv_2601_19715.thm_3_part1_counterexample_lam_one`: shift monotonicity (`A + c`).
- `Papers.arxiv_2601_19715.thm_3_part2_neufe`,
  `Papers.arxiv_2601_19715.thm_3_part2_neufev_iff`,
  `Papers.arxiv_2601_19715.thm_3_part2_neufev_mem_Ico_iff`,
  `Papers.arxiv_2601_19715.thm_3_part2_neufev_of_nonneg`, and boundary counterexamples:
  positive-scaling behavior (`k • A`).

## Source correspondence

In `document.tex` (`arXiv:2601.19715v1`):
- Theorem 1 (`document.tex:242-246`): `thm_1_neufe`, `thm_1_neufe_iff`, `thm_1_neufev_iff`,
  `thm_1_neufe_counterexample_lam_zero`, `thm_1_neufev_counterexample_lam_zero`.
- Theorem 2 (`\label{thm_4.1}`, `document.tex:249-256`): `thm_4_1_neufe`, `thm_4_1_neufe_iff`,
  `thm_4_1_neufe_counterexample_lam_one`, `thm_4_1_neufev_disproof`, `thm_4_1_neufev_not_forall`,
  `thm_4_1_neufev_converse_disproof`, `thm_4_1_neufev_iff_of_variance_eq`,
  `thm_4_1_neufev_iff_of_normalizedEntropy_eq_zero`.
- Theorem 3 (`document.tex:258-288`): `thm_3_part1_neufe`, `thm_3_part1_neufev`,
  `thm_3_part1_counterexample_lam_one`, `thm_3_part2_neufe`, `thm_3_part2_neufev_iff`,
  `thm_3_part2_neufev_mem_Ico_iff`, `thm_3_part2_neufev_of_nonneg`, and counterexamples.

## Formalization Notes

- Theorem 1 (`document.tex:242-244`) omits `λ > 0`; at `λ = 0` both `neuFERisk` and `neuFEVRisk`
  ignore entropy and variance.
- Theorem 2 (`\label{thm_4.1}`, `document.tex:249-254`) omits `λ < 1` for NEU-FE (falsified at
  `λ = 1`) and falsely claims NEU-FEV equivalence under equal normalized entropies alone. The
  proof relies on `Var(X(A, θ)) = 0` when `NS_q(A, θ) = 0` (`q > 0`), which fails when the
  shared entropy is positive (`thm_4_1_neufev_disproof`, `thm_4_1_neufev_converse_disproof`).
- Theorem 3 (`document.tex:258-288`) omits `λ < 1` in Part 1 and Part 2 (NEU-FE), omits the
  non-identically-zero condition `E[X] > 0` in Part 2 (NEU-FE), and in Part 2 (NEU-FEV) omits
  `Var(X) > 0` and positivity of `E[ϑ(kX)]` with `|E[ϑ(X)]| ≤ E[ϑ(kX)]`.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_19715

open InformationTheory

section PairActionHelpers

/-- Construct a two-action decision space `Fin 2 → RiskyAction` from `A₁` and `A₂`. -/
@[expose] def pairAction (A₁ A₂ : RiskyAction) : Fin 2 → RiskyAction :=
  fun i ↦ if i = 0 then A₁ else A₂

/-- Definitional unfolding of `pairAction`. -/
lemma pairAction_def (A₁ A₂ : RiskyAction) :
    pairAction A₁ A₂ = fun i ↦ if i = 0 then A₁ else A₂ := rfl

/-- Pointwise evaluation of `pairAction`. -/
lemma pairAction_apply (A₁ A₂ : RiskyAction) (i : Fin 2) :
    pairAction A₁ A₂ i = if i = 0 then A₁ else A₂ := rfl

/-- Evaluation of `pairAction` at index `0`. -/
@[simp, grind =]
theorem pairAction_zero (A₁ A₂ : RiskyAction) : pairAction A₁ A₂ 0 = A₁ := rfl

/-- Evaluation of `pairAction` at index `1`. -/
@[simp, grind =]
theorem pairAction_one (A₁ A₂ : RiskyAction) : pairAction A₁ A₂ 1 = A₂ := rfl

/-- Maximum absolute expected utility of `pairAction A₁ A₂`. -/
@[simp, grind =]
theorem maxAbsExpectedUtility_pairAction (A₁ A₂ : RiskyAction) (ϑ : ℝ → ℝ) :
    maxAbsExpectedUtility (pairAction A₁ A₂) ϑ =
      max |A₁.expectedUtility ϑ| |A₂.expectedUtility ϑ| := by
  rw [maxAbsExpectedUtility_fin_two, pairAction_zero, pairAction_one]

/-- Maximum variance of `pairAction A₁ A₂`. -/
@[simp, grind =]
theorem maxVariance_pairAction (A₁ A₂ : RiskyAction) :
    maxVariance (pairAction A₁ A₂) = max A₁.variance A₂.variance := by
  rw [maxVariance_fin_two, pairAction_zero, pairAction_one]

/-- Algebraic comparison criterion for NEU-FE risk on `pairAction A₁ A₂`. -/
theorem neuFERisk_pair_zero_lt_one_iff (A₁ A₂ : RiskyAction) (ϑ : ℝ → ℝ) (q lam : ℝ) :
    neuFERisk (pairAction A₁ A₂) ϑ q lam 0 < neuFERisk (pairAction A₁ A₂) ϑ q lam 1 ↔
      lam * A₁.normalizedEntropy q -
          (1 - lam) *
            (A₁.expectedUtility ϑ / max |A₁.expectedUtility ϑ| |A₂.expectedUtility ϑ|) <
        lam * A₂.normalizedEntropy q -
          (1 - lam) *
            (A₂.expectedUtility ϑ / max |A₁.expectedUtility ϑ| |A₂.expectedUtility ϑ|) := by
  simp only [neuFERisk_eq, pairAction_zero, pairAction_one, maxAbsExpectedUtility_pairAction]

/-- Algebraic comparison criterion for NEU-FEV risk on `pairAction A₁ A₂`. -/
theorem neuFEVRisk_pair_zero_lt_one_iff (A₁ A₂ : RiskyAction) (ϑ : ℝ → ℝ) (q lam : ℝ) :
    neuFEVRisk (pairAction A₁ A₂) ϑ q lam 0 < neuFEVRisk (pairAction A₁ A₂) ϑ q lam 1 ↔
      (lam / 2) * (A₁.normalizedEntropy q + A₁.variance / max A₁.variance A₂.variance) -
          (1 - lam) *
            (A₁.expectedUtility ϑ / max |A₁.expectedUtility ϑ| |A₂.expectedUtility ϑ|) <
        (lam / 2) * (A₂.normalizedEntropy q + A₂.variance / max A₁.variance A₂.variance) -
          (1 - lam) *
            (A₂.expectedUtility ϑ / max |A₁.expectedUtility ϑ| |A₂.expectedUtility ϑ|) := by
  simp only [neuFEVRisk_eq, pairAction_zero, pairAction_one, maxVariance_pairAction,
    maxAbsExpectedUtility_pairAction]

end PairActionHelpers

section ConcreteWitnessHelpers

private def twoStateUniform (x₀ x₁ : ℝ) : RiskyAction where
  numStates := 2
  numStates_pos := by decide
  payoff := ![x₀, x₁]
  dist := PMF.uniformFintype (Fin 2)

private lemma twoStateUniform_payoff_pos {x₀ x₁ : ℝ} (h₀ : 0 < x₀) (h₁ : 0 < x₁) :
    ∀ j, 0 < (twoStateUniform x₀ x₁).payoff j := by
  rintro ⟨j, hj⟩
  rcases j with _ | j
  · exact h₀
  · change j + 1 < 2 at hj
    have : j = 0 := by omega
    subst this
    exact h₁

private lemma twoStateUniform_expectedUtility (x₀ x₁ : ℝ) (ϑ : ℝ → ℝ) :
    (twoStateUniform x₀ x₁).expectedUtility ϑ = (ϑ x₀ + ϑ x₁) / 2 := by
  rw [RiskyAction.expectedUtility_def]
  change ∑ j : Fin 2, ((PMF.uniformFintype (Fin 2) j).toReal) * ϑ (![x₀, x₁] j) = _
  rw [Fin.sum_univ_two]
  simp [PMF.uniformFintype_apply]
  ring

private lemma twoStateUniform_scale_expectedUtility (x₀ x₁ k : ℝ) (ϑ : ℝ → ℝ) :
    ((twoStateUniform x₀ x₁).scale k).expectedUtility ϑ = (ϑ (k * x₀) + ϑ (k * x₁)) / 2 := by
  rw [RiskyAction.expectedUtility_scale]
  change ∑ j : Fin 2, ((PMF.uniformFintype (Fin 2) j).toReal) * ϑ (k * ![x₀, x₁] j) = _
  rw [Fin.sum_univ_two]
  simp [PMF.uniformFintype_apply]
  ring

private lemma twoStateUniform_expectedPayoff (x₀ x₁ : ℝ) :
    (twoStateUniform x₀ x₁).expectedPayoff = (x₀ + x₁) / 2 := by
  rw [RiskyAction.expectedPayoff_def]
  change ∑ j : Fin 2, ((PMF.uniformFintype (Fin 2) j).toReal) * ![x₀, x₁] j = _
  rw [Fin.sum_univ_two]
  simp [PMF.uniformFintype_apply]
  ring

private lemma twoStateUniform_variance (x₀ x₁ : ℝ) :
    (twoStateUniform x₀ x₁).variance = (x₀ - x₁) ^ 2 / 4 := by
  rw [RiskyAction.variance_def, twoStateUniform_expectedPayoff]
  change ∑ j : Fin 2, ((PMF.uniformFintype (Fin 2) j).toReal) *
      (![x₀, x₁] j - (x₀ + x₁) / 2) ^ 2 = _
  rw [Fin.sum_univ_two]
  simp [PMF.uniformFintype_apply]
  ring

private lemma twoStateUniform_normalizedEntropy (x₀ x₁ q : ℝ) :
    (twoStateUniform x₀ x₁).normalizedEntropy q =
      normalizedUbriacoEntropy q (PMF.uniformFintype (Fin 2)) := by
  rw [RiskyAction.normalizedEntropy_def]
  rfl

private lemma twoStateUniform_normalizedEntropy_one_pos (x₀ x₁ : ℝ) :
    0 < (twoStateUniform x₀ x₁).normalizedEntropy 1 := by
  rw [twoStateUniform_normalizedEntropy, normalizedUbriacoEntropy_def,
    pmfUbriacoEntropy_uniform (Fin 2) 1, Fintype.card_fin]
  have hlog : 0 < (Real.log (2 : ℕ)) ^ (1 : ℝ) := by
    simp [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  exact div_pos hlog (by positivity)

private def twoStatePure (x₀ x₁ : ℝ) : RiskyAction where
  numStates := 2
  numStates_pos := by decide
  payoff := ![x₀, x₁]
  dist := PMF.pure (0 : Fin 2)

private lemma twoStatePure_payoff_pos {x₀ x₁ : ℝ} (h₀ : 0 < x₀) (h₁ : 0 < x₁) :
    ∀ j, 0 < (twoStatePure x₀ x₁).payoff j := by
  rintro ⟨j, hj⟩
  rcases j with _ | j
  · exact h₀
  · change j + 1 < 2 at hj
    have : j = 0 := by omega
    subst this
    exact h₁

private lemma twoStatePure_expectedUtility (x₀ x₁ : ℝ) (ϑ : ℝ → ℝ) :
    (twoStatePure x₀ x₁).expectedUtility ϑ = ϑ x₀ := by
  rw [RiskyAction.expectedUtility_def]
  change ∑ j : Fin 2, (PMF.pure (0 : Fin 2) j).toReal * ϑ (![x₀, x₁] j) = _
  rw [Fin.sum_univ_two]
  simp [PMF.pure_apply]

private lemma twoStatePure_variance (x₀ x₁ : ℝ) :
    (twoStatePure x₀ x₁).variance = 0 :=
  (twoStatePure x₀ x₁).variance_eq_zero_of_pure rfl

private lemma twoStatePure_normalizedEntropy_one (x₀ x₁ : ℝ) :
    (twoStatePure x₀ x₁).normalizedEntropy 1 = 0 := by
  rw [RiskyAction.normalizedEntropy_def]
  exact normalizedUbriacoEntropy_pure zero_lt_one (0 : Fin 2)

end ConcreteWitnessHelpers

section TheoremOne

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Under equal expected utilities and positive risk tradeoff `λ > 0`, NEU-FE risk strictly
orders two actions identically to their normalized fractional entropies. -/
theorem thm_1_neufe_iff (𝒜 : ι → RiskyAction) (ϑ : ℝ → ℝ) {q lam : ℝ} (hlam : 0 < lam)
    {i₁ i₂ : ι} (heu : (𝒜 i₁).expectedUtility ϑ = (𝒜 i₂).expectedUtility ϑ) :
    neuFERisk 𝒜 ϑ q lam i₁ < neuFERisk 𝒜 ϑ q lam i₂ ↔
      (𝒜 i₁).normalizedEntropy q < (𝒜 i₂).normalizedEntropy q := by
  rw [neuFERisk_eq, neuFERisk_eq, heu, sub_lt_sub_iff_right, mul_lt_mul_iff_right₀ hlam]

/-- Under equal expected utilities and positive risk tradeoff `λ > 0`, strictly smaller
normalized fractional entropy yields strictly smaller NEU-FE risk. -/
theorem thm_1_neufe (𝒜 : ι → RiskyAction) (ϑ : ℝ → ℝ) {q lam : ℝ} (hlam : 0 < lam)
    {i₁ i₂ : ι} (heu : (𝒜 i₁).expectedUtility ϑ = (𝒜 i₂).expectedUtility ϑ)
    (hent : (𝒜 i₁).normalizedEntropy q < (𝒜 i₂).normalizedEntropy q) :
    neuFERisk 𝒜 ϑ q lam i₁ < neuFERisk 𝒜 ϑ q lam i₂ :=
  (thm_1_neufe_iff 𝒜 ϑ hlam heu).mpr hent

/-- At `λ = 0`, two actions can have equal positive expected utility and strictly ordered
normalized entropies while failing strict NEU-FE risk dominance. -/
theorem thm_1_neufe_counterexample_lam_zero :
    ∃ 𝒜 : Fin 2 → RiskyAction,
      (∀ i j, 0 < (𝒜 i).payoff j) ∧
      0 < maxAbsExpectedUtility 𝒜 id ∧
      (𝒜 0).expectedUtility id = (𝒜 1).expectedUtility id ∧
      (𝒜 0).normalizedEntropy 1 < (𝒜 1).normalizedEntropy 1 ∧
      ¬ (neuFERisk 𝒜 id 1 0 0 < neuFERisk 𝒜 id 1 0 1) := by
  let A₀ := twoStatePure 3 3
  let A₁ := twoStateUniform 1 5
  refine ⟨pairAction A₀ A₁, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact twoStatePure_payoff_pos (by norm_num) (by norm_num)
    · exact twoStateUniform_payoff_pos (by norm_num) (by norm_num)
  · simp [A₀, A₁, twoStatePure_expectedUtility, twoStateUniform_expectedUtility]
  · simp [A₀, A₁, twoStatePure_expectedUtility, twoStateUniform_expectedUtility]
    norm_num
  · simp [A₀, A₁, twoStatePure_normalizedEntropy_one, twoStateUniform_normalizedEntropy_one_pos]
  · simp [neuFERisk_zero, A₀, A₁, twoStatePure_expectedUtility, twoStateUniform_expectedUtility]
    norm_num

/-- Under equal expected utilities and positive risk tradeoff `λ > 0`, NEU-FEV risk strictly
orders two actions identically to the sum of normalized fractional entropy and normalized
variance. -/
theorem thm_1_neufev_iff (𝒜 : ι → RiskyAction) (ϑ : ℝ → ℝ) {q lam : ℝ} (hlam : 0 < lam)
    {i₁ i₂ : ι} (heu : (𝒜 i₁).expectedUtility ϑ = (𝒜 i₂).expectedUtility ϑ) :
    neuFEVRisk 𝒜 ϑ q lam i₁ < neuFEVRisk 𝒜 ϑ q lam i₂ ↔
      (𝒜 i₁).normalizedEntropy q + (𝒜 i₁).variance / maxVariance 𝒜 <
        (𝒜 i₂).normalizedEntropy q + (𝒜 i₂).variance / maxVariance 𝒜 := by
  have hlam2 : 0 < lam / 2 := half_pos hlam
  rw [neuFEVRisk_eq, neuFEVRisk_eq, heu, sub_lt_sub_iff_right, mul_lt_mul_iff_right₀ hlam2]

/-- At `λ = 0`, two actions can have equal positive expected utility and strictly ordered
entropy-plus-variance indices while failing strict NEU-FEV risk dominance. -/
theorem thm_1_neufev_counterexample_lam_zero :
    ∃ 𝒜 : Fin 2 → RiskyAction,
      (∀ i j, 0 < (𝒜 i).payoff j) ∧
      0 < maxAbsExpectedUtility 𝒜 id ∧
      0 < maxVariance 𝒜 ∧
      (𝒜 0).expectedUtility id = (𝒜 1).expectedUtility id ∧
      (𝒜 0).normalizedEntropy 1 + (𝒜 0).variance / maxVariance 𝒜 <
        (𝒜 1).normalizedEntropy 1 + (𝒜 1).variance / maxVariance 𝒜 ∧
      ¬ (neuFEVRisk 𝒜 id 1 0 0 < neuFEVRisk 𝒜 id 1 0 1) := by
  let A₀ := twoStatePure 3 3
  let A₁ := twoStateUniform 1 5
  refine ⟨pairAction A₀ A₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact twoStatePure_payoff_pos (by norm_num) (by norm_num)
    · exact twoStateUniform_payoff_pos (by norm_num) (by norm_num)
  · simp [A₀, A₁, twoStatePure_expectedUtility, twoStateUniform_expectedUtility]
  · simp [A₀, A₁, twoStatePure_variance, twoStateUniform_variance]
    norm_num
  · simp [A₀, A₁, twoStatePure_expectedUtility, twoStateUniform_expectedUtility]
    norm_num
  · have hent := twoStateUniform_normalizedEntropy_one_pos 1 5
    simp only [pairAction_zero, pairAction_one, maxVariance_pairAction, A₀, A₁,
      twoStatePure_normalizedEntropy_one, twoStatePure_variance, twoStateUniform_variance]
    norm_num
    linarith
  · simp [neuFEVRisk_zero, A₀, A₁, twoStatePure_expectedUtility, twoStateUniform_expectedUtility]
    norm_num

end TheoremOne

section TheoremTwo

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Under equal normalized fractional entropies and `λ < 1`, NEU-FE risk strictly prefers the
action with strictly greater expected utility, and conversely. -/
theorem thm_4_1_neufe_iff (𝒜 : ι → RiskyAction) (ϑ : ℝ → ℝ) {q lam : ℝ} (hlam : lam < 1)
    {i₁ i₂ : ι} (hent : (𝒜 i₁).normalizedEntropy q = (𝒜 i₂).normalizedEntropy q) :
    neuFERisk 𝒜 ϑ q lam i₁ < neuFERisk 𝒜 ϑ q lam i₂ ↔
      (𝒜 i₂).expectedUtility ϑ < (𝒜 i₁).expectedUtility ϑ := by
  rw [neuFERisk_eq, neuFERisk_eq, hent, sub_lt_sub_iff_left]
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam
  by_cases hM : maxAbsExpectedUtility 𝒜 ϑ = 0
  · have hzero := (maxAbsExpectedUtility_eq_zero_iff 𝒜 ϑ).mp hM
    simp [hzero i₁, hzero i₂]
  · have hMpos : 0 < maxAbsExpectedUtility 𝒜 ϑ :=
      lt_of_le_of_ne (maxAbsExpectedUtility_nonneg 𝒜 ϑ) (Ne.symm hM)
    rw [mul_lt_mul_iff_right₀ h1lam, div_lt_div_iff_of_pos_right hMpos]

/-- Under equal normalized fractional entropies and `λ < 1`, strictly greater expected utility
yields strictly smaller NEU-FE risk. -/
theorem thm_4_1_neufe (𝒜 : ι → RiskyAction) (ϑ : ℝ → ℝ) {q lam : ℝ} (hlam : lam < 1)
    {i₁ i₂ : ι} (hent : (𝒜 i₁).normalizedEntropy q = (𝒜 i₂).normalizedEntropy q)
    (heu : (𝒜 i₂).expectedUtility ϑ < (𝒜 i₁).expectedUtility ϑ) :
    neuFERisk 𝒜 ϑ q lam i₁ < neuFERisk 𝒜 ϑ q lam i₂ :=
  (thm_4_1_neufe_iff 𝒜 ϑ hlam hent).mpr heu

private lemma disproofPair_facts :
    let A₀ := twoStateUniform 1 11
    let A₁ := twoStateUniform 2 3
    let 𝒜 := pairAction A₀ A₁
    (∀ i j, 0 < (𝒜 i).payoff j) ∧
    0 < maxAbsExpectedUtility 𝒜 id ∧
    0 < maxVariance 𝒜 ∧
    (𝒜 0).normalizedEntropy 1 = (𝒜 1).normalizedEntropy 1 ∧
    (𝒜 1).expectedUtility id < (𝒜 0).expectedUtility id ∧
    neuFEVRisk 𝒜 id 1 (3 / 4) 1 < neuFEVRisk 𝒜 id 1 (3 / 4) 0 := by
  intro A₀ A₁ 𝒜
  have hpay : ∀ i j, 0 < (𝒜 i).payoff j := by
    intro i
    fin_cases i
    · exact twoStateUniform_payoff_pos (by norm_num) (by norm_num)
    · exact twoStateUniform_payoff_pos (by norm_num) (by norm_num)
  have hM : maxAbsExpectedUtility 𝒜 id = 6 := by
    simp [𝒜, A₀, A₁, twoStateUniform_expectedUtility]
    norm_num
  have hV : maxVariance 𝒜 = 25 := by
    simp [𝒜, A₀, A₁, twoStateUniform_variance]
    norm_num
  have hent : (𝒜 0).normalizedEntropy 1 = (𝒜 1).normalizedEntropy 1 := by
    simp only [𝒜, pairAction_zero, pairAction_one, A₀, A₁, twoStateUniform_normalizedEntropy]
  have heu : (𝒜 1).expectedUtility id < (𝒜 0).expectedUtility id := by
    simp [𝒜, A₀, A₁, twoStateUniform_expectedUtility]
    norm_num
  have hlt : neuFEVRisk 𝒜 id 1 (3 / 4) 1 < neuFEVRisk 𝒜 id 1 (3 / 4) 0 := by
    rw [neuFEVRisk_eq, neuFEVRisk_eq, hM, hV]
    simp only [𝒜, pairAction_zero, pairAction_one]
    have hent' : A₀.normalizedEntropy 1 = A₁.normalizedEntropy 1 := by
      simp only [A₀, A₁, twoStateUniform_normalizedEntropy]
    rw [hent']
    simp only [A₀, A₁, twoStateUniform_expectedUtility, twoStateUniform_variance]
    norm_num
    linarith
  exact ⟨hpay, by rw [hM]; norm_num, by rw [hV]; norm_num, hent, heu, hlt⟩

/-- At `λ = 1`, two actions can have equal normalized entropies and strictly ordered positive
expected utilities while failing strict NEU-FE risk dominance. -/
theorem thm_4_1_neufe_counterexample_lam_one :
    ∃ 𝒜 : Fin 2 → RiskyAction,
      (∀ i j, 0 < (𝒜 i).payoff j) ∧
      0 < maxAbsExpectedUtility 𝒜 id ∧
      (𝒜 0).normalizedEntropy 1 = (𝒜 1).normalizedEntropy 1 ∧
      (𝒜 1).expectedUtility id < (𝒜 0).expectedUtility id ∧
      ¬ (neuFERisk 𝒜 id 1 1 0 < neuFERisk 𝒜 id 1 1 1) := by
  obtain ⟨hpay, hM, _, hent, heu, _⟩ := disproofPair_facts
  refine ⟨pairAction (twoStateUniform 1 11) (twoStateUniform 2 3), hpay, hM, hent, heu, ?_⟩
  rw [neuFERisk_one, neuFERisk_one, hent]
  exact lt_irrefl _

/-- Joint non-vacuity of all standing model hypotheses for two-action comparisons under equal
normalized fractional entropy. -/
theorem standing_hypotheses_nonvacuous :
    ∃ (𝒜 : Fin 2 → RiskyAction) (ϑ : ℝ → ℝ) (q lam : ℝ),
      (0 < q ∧ q ≤ 1) ∧
      (0 < lam ∧ lam < 1) ∧
      StrictMono ϑ ∧
      (∀ i j, 0 < (𝒜 i).payoff j) ∧
      0 < maxAbsExpectedUtility 𝒜 ϑ ∧
      0 < maxVariance 𝒜 ∧
      (𝒜 0).normalizedEntropy q = (𝒜 1).normalizedEntropy q := by
  obtain ⟨hpay, hM, hV, hent, _, _⟩ := disproofPair_facts
  exact ⟨pairAction (twoStateUniform 1 11) (twoStateUniform 2 3), id, 1, 3 / 4,
    ⟨zero_lt_one, le_rfl⟩, ⟨by norm_num, by norm_num⟩, strictMono_id, hpay, hM, hV, hent⟩

/-- Disproof of the literal equal-entropy NEU-FEV monotonicity claim: all standing and local
hypotheses hold jointly, `E[ϑ(A₀)] > E[ϑ(A₁)]`, yet `¬ (R(A₀) < R(A₁))`. -/
theorem thm_4_1_neufev_disproof :
    ∃ (𝒜 : Fin 2 → RiskyAction) (ϑ : ℝ → ℝ) (q lam : ℝ),
      (0 < q ∧ q ≤ 1) ∧
      (0 < lam ∧ lam < 1) ∧
      StrictMono ϑ ∧
      (∀ i j, 0 < (𝒜 i).payoff j) ∧
      0 < maxAbsExpectedUtility 𝒜 ϑ ∧
      0 < maxVariance 𝒜 ∧
      (𝒜 0).normalizedEntropy q = (𝒜 1).normalizedEntropy q ∧
      (𝒜 1).expectedUtility ϑ < (𝒜 0).expectedUtility ϑ ∧
      ¬ (neuFEVRisk 𝒜 ϑ q lam 0 < neuFEVRisk 𝒜 ϑ q lam 1) := by
  obtain ⟨hpay, hM, hV, hent, heu, hlt⟩ := disproofPair_facts
  exact ⟨pairAction (twoStateUniform 1 11) (twoStateUniform 2 3), id, 1, 3 / 4,
    ⟨zero_lt_one, le_rfl⟩, ⟨by norm_num, by norm_num⟩, strictMono_id, hpay, hM, hV, hent, heu,
    lt_asymm hlt⟩

/-- Negation of the universally quantified NEU-FEV equivalence under all standing model
hypotheses and equal normalized fractional entropy. -/
theorem thm_4_1_neufev_not_forall :
    ¬ ∀ (𝒜 : Fin 2 → RiskyAction) (ϑ : ℝ → ℝ) (q lam : ℝ),
      (0 < q ∧ q ≤ 1) →
      (0 < lam ∧ lam < 1) →
      StrictMono ϑ →
      (∀ i j, 0 < (𝒜 i).payoff j) →
      0 < maxAbsExpectedUtility 𝒜 ϑ →
      0 < maxVariance 𝒜 →
      (𝒜 0).normalizedEntropy q = (𝒜 1).normalizedEntropy q →
      (neuFEVRisk 𝒜 ϑ q lam 0 < neuFEVRisk 𝒜 ϑ q lam 1 ↔
        (𝒜 1).expectedUtility ϑ < (𝒜 0).expectedUtility ϑ) := by
  intro hall
  obtain ⟨𝒜, ϑ, q, lam, hq, hlam, hϑ, hpay, hM, hV, hent, heu, hnot⟩ :=
    thm_4_1_neufev_disproof
  exact hnot ((hall 𝒜 ϑ q lam hq hlam hϑ hpay hM hV hent).mpr heu)

/-- Converse disproof for the literal NEU-FEV claim: swapping the two actions gives
`R(A₀) < R(A₁)` even though `¬ (E[ϑ(A₁)] < E[ϑ(A₀)])`. -/
theorem thm_4_1_neufev_converse_disproof :
    ∃ (𝒜 : Fin 2 → RiskyAction) (ϑ : ℝ → ℝ) (q lam : ℝ),
      (0 < q ∧ q ≤ 1) ∧
      (0 < lam ∧ lam < 1) ∧
      StrictMono ϑ ∧
      (∀ i j, 0 < (𝒜 i).payoff j) ∧
      0 < maxAbsExpectedUtility 𝒜 ϑ ∧
      0 < maxVariance 𝒜 ∧
      (𝒜 0).normalizedEntropy q = (𝒜 1).normalizedEntropy q ∧
      neuFEVRisk 𝒜 ϑ q lam 0 < neuFEVRisk 𝒜 ϑ q lam 1 ∧
      ¬ ((𝒜 1).expectedUtility ϑ < (𝒜 0).expectedUtility ϑ) := by
  let A₀ := twoStateUniform 2 3
  let A₁ := twoStateUniform 1 11
  let 𝒜 := pairAction A₀ A₁
  have hent : (𝒜 0).normalizedEntropy 1 = (𝒜 1).normalizedEntropy 1 := by
    simp only [𝒜, pairAction_zero, pairAction_one, A₀, A₁, twoStateUniform_normalizedEntropy]
  refine ⟨𝒜, id, 1, 3 / 4, ⟨zero_lt_one, le_rfl⟩, ⟨by norm_num, by norm_num⟩, strictMono_id,
    ?_, ?_, ?_, hent, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact twoStateUniform_payoff_pos (by norm_num) (by norm_num)
    · exact twoStateUniform_payoff_pos (by norm_num) (by norm_num)
  · simp [𝒜, A₀, A₁, twoStateUniform_expectedUtility]
    norm_num
  · simp [𝒜, A₀, A₁, twoStateUniform_variance]
    norm_num
  · have hM : maxAbsExpectedUtility 𝒜 id = 6 := by
      simp [𝒜, A₀, A₁, twoStateUniform_expectedUtility]
      norm_num
    have hV : maxVariance 𝒜 = 25 := by
      simp [𝒜, A₀, A₁, twoStateUniform_variance]
      norm_num
    rw [neuFEVRisk_eq, neuFEVRisk_eq, hM, hV]
    simp only [𝒜, pairAction_zero, pairAction_one]
    have hent' : A₀.normalizedEntropy 1 = A₁.normalizedEntropy 1 := by
      simp only [A₀, A₁, twoStateUniform_normalizedEntropy]
    rw [hent']
    simp only [A₀, A₁, twoStateUniform_expectedUtility, twoStateUniform_variance]
    norm_num
    linarith
  · simp [𝒜, A₀, A₁, twoStateUniform_expectedUtility]
    norm_num

/-- Sharp repair of NEU-FEV utility monotonicity when both actions have equal normalized
entropies and equal variances, for `λ < 1`. -/
theorem thm_4_1_neufev_iff_of_variance_eq (𝒜 : ι → RiskyAction) (ϑ : ℝ → ℝ) {q lam : ℝ}
    (hlam : lam < 1) {i₁ i₂ : ι}
    (hent : (𝒜 i₁).normalizedEntropy q = (𝒜 i₂).normalizedEntropy q)
    (hvar : (𝒜 i₁).variance = (𝒜 i₂).variance) :
    neuFEVRisk 𝒜 ϑ q lam i₁ < neuFEVRisk 𝒜 ϑ q lam i₂ ↔
      (𝒜 i₂).expectedUtility ϑ < (𝒜 i₁).expectedUtility ϑ := by
  rw [neuFEVRisk_eq, neuFEVRisk_eq, hent, hvar, sub_lt_sub_iff_left]
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam
  by_cases hM : maxAbsExpectedUtility 𝒜 ϑ = 0
  · have hzero := (maxAbsExpectedUtility_eq_zero_iff 𝒜 ϑ).mp hM
    simp [hzero i₁, hzero i₂]
  · have hMpos : 0 < maxAbsExpectedUtility 𝒜 ϑ :=
      lt_of_le_of_ne (maxAbsExpectedUtility_nonneg 𝒜 ϑ) (Ne.symm hM)
    rw [mul_lt_mul_iff_right₀ h1lam, div_lt_div_iff_of_pos_right hMpos]

/-- Sharp repair of NEU-FEV utility monotonicity when both actions have zero normalized entropy
for `q > 0` and `λ < 1`, matching the intended zero-variance deduction. -/
theorem thm_4_1_neufev_iff_of_normalizedEntropy_eq_zero (𝒜 : ι → RiskyAction) (ϑ : ℝ → ℝ)
    {q lam : ℝ} (hq : 0 < q) (hlam : lam < 1) {i₁ i₂ : ι}
    (hns₁ : (𝒜 i₁).normalizedEntropy q = 0) (hns₂ : (𝒜 i₂).normalizedEntropy q = 0) :
    neuFEVRisk 𝒜 ϑ q lam i₁ < neuFEVRisk 𝒜 ϑ q lam i₂ ↔
      (𝒜 i₂).expectedUtility ϑ < (𝒜 i₁).expectedUtility ϑ := by
  have hvar₁ : (𝒜 i₁).variance = 0 :=
    (𝒜 i₁).variance_eq_zero_of_normalizedEntropy_eq_zero hq hns₁
  have hvar₂ : (𝒜 i₂).variance = 0 :=
    (𝒜 i₂).variance_eq_zero_of_normalizedEntropy_eq_zero hq hns₂
  exact thm_4_1_neufev_iff_of_variance_eq 𝒜 ϑ hlam (hns₁.trans hns₂.symm)
    (hvar₁.trans hvar₂.symm)

end TheoremTwo

section TheoremThreePartOne

/-- Adding a constant `c > 0` to all payoffs strictly decreases NEU-FE risk for `λ < 1` and
strictly increasing utility `ϑ`. -/
theorem thm_3_part1_neufe (A : RiskyAction) (ϑ : ℝ → ℝ) {q lam c : ℝ}
    (hlam : lam < 1) (hc : 0 < c) (hϑ : StrictMono ϑ) :
    neuFERisk (pairAction A (A.shift c)) ϑ q lam 1 <
      neuFERisk (pairAction A (A.shift c)) ϑ q lam 0 := by
  refine thm_4_1_neufe (pairAction A (A.shift c)) ϑ hlam ?_ ?_
  · simp [A.normalizedEntropy_shift]
  · simp [A.expectedUtility_shift_gt hϑ hc]

/-- Adding a constant `c > 0` to all payoffs strictly decreases NEU-FEV risk for `λ < 1` and
strictly increasing utility `ϑ`. -/
theorem thm_3_part1_neufev (A : RiskyAction) (ϑ : ℝ → ℝ) {q lam c : ℝ}
    (hlam : lam < 1) (hc : 0 < c) (hϑ : StrictMono ϑ) :
    neuFEVRisk (pairAction A (A.shift c)) ϑ q lam 1 <
      neuFEVRisk (pairAction A (A.shift c)) ϑ q lam 0 := by
  refine (thm_4_1_neufev_iff_of_variance_eq (pairAction A (A.shift c)) ϑ hlam ?_ ?_).mpr ?_
  · simp [A.normalizedEntropy_shift]
  · simp [A.variance_shift]
  · simp [A.expectedUtility_shift_gt hϑ hc]

/-- At `λ = 1`, adding a constant `c` leaves both NEU-FE and NEU-FEV risks unchanged. -/
theorem thm_3_part1_counterexample_lam_one (A : RiskyAction) (ϑ : ℝ → ℝ) (q c : ℝ) :
    neuFERisk (pairAction A (A.shift c)) ϑ q 1 1 =
        neuFERisk (pairAction A (A.shift c)) ϑ q 1 0 ∧
      neuFEVRisk (pairAction A (A.shift c)) ϑ q 1 1 =
        neuFEVRisk (pairAction A (A.shift c)) ϑ q 1 0 := by
  constructor
  · simp [neuFERisk_one, A.normalizedEntropy_shift]
  · simp [neuFEVRisk_one, A.normalizedEntropy_shift, A.variance_shift]

end TheoremThreePartOne

section TheoremThreePartTwo

/-- Scaling non-negative payoffs with positive expectation by `k > 1` strictly decreases NEU-FE
risk for `λ < 1` and strictly increasing utility `ϑ`. -/
theorem thm_3_part2_neufe (A : RiskyAction) (ϑ : ℝ → ℝ) {q lam k : ℝ}
    (hlam : lam < 1) (hk : 1 < k) (hϑ : StrictMono ϑ)
    (hnn : ∀ j, 0 ≤ A.payoff j) (hpos : 0 < A.expectedPayoff) :
    neuFERisk (pairAction A (A.scale k)) ϑ q lam 1 <
      neuFERisk (pairAction A (A.scale k)) ϑ q lam 0 := by
  refine thm_4_1_neufe (pairAction A (A.scale k)) ϑ hlam ?_ ?_
  · simp [A.normalizedEntropy_scale]
  · simp [A.expectedUtility_scale_gt hϑ hk hnn hpos]

/-- When every payoff vanishes identically, scaling by `k` leaves NEU-FE risk unchanged. -/
theorem thm_3_part2_neufe_counterexample_zero_payoff (A : RiskyAction)
    (hzero : ∀ j, A.payoff j = 0) (ϑ : ℝ → ℝ) (q lam k : ℝ) :
    neuFERisk (pairAction A (A.scale k)) ϑ q lam 1 =
      neuFERisk (pairAction A (A.scale k)) ϑ q lam 0 := by
  have heu : (A.scale k).expectedUtility ϑ = A.expectedUtility ϑ := by
    rw [A.expectedUtility_scale, A.expectedUtility_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hzero j, mul_zero]
  simp only [neuFERisk_eq, pairAction_zero, pairAction_one, A.normalizedEntropy_scale, heu]

/-- At `λ = 1`, scaling payoffs by `k` leaves NEU-FE risk unchanged. -/
theorem thm_3_part2_neufe_counterexample_lam_one (A : RiskyAction) (ϑ : ℝ → ℝ) (q k : ℝ) :
    neuFERisk (pairAction A (A.scale k)) ϑ q 1 1 =
      neuFERisk (pairAction A (A.scale k)) ϑ q 1 0 := by
  simp [neuFERisk_one, A.normalizedEntropy_scale]

private lemma scale_threshold_aux {k r : ℝ} (hk : 1 < k) (hr : r < 1) :
    0 < 1 - r ∧ 0 < (3 / 2 : ℝ) - 1 / (2 * k ^ 2) - r ∧
      (1 - r) / ((3 / 2 : ℝ) - 1 / (2 * k ^ 2) - r) < 1 := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr
  have hk2 : 1 < k ^ 2 := by nlinarith
  have h2k2_pos : 0 < 2 * k ^ 2 := by positivity
  have hinv_lt : 1 / (2 * k ^ 2) < 1 / 2 := by
    rw [div_lt_div_iff₀ h2k2_pos zero_lt_two]
    linarith
  have hdiff_pos : 0 < (1 / 2 : ℝ) - 1 / (2 * k ^ 2) := sub_pos.mpr hinv_lt
  have hden : 0 < (3 / 2 : ℝ) - 1 / (2 * k ^ 2) - r := by linarith
  have hlt1 : (1 - r) / ((3 / 2 : ℝ) - 1 / (2 * k ^ 2) - r) < 1 := by
    rw [div_lt_one hden]
    linarith
  exact ⟨h1r, hden, hlt1⟩

/-- The scaling trade-off threshold `(1 - r) / (3 / 2 - 1 / (2 * k ^ 2) - r)` lies strictly
inside `(0, 1)` whenever `1 < k` and `r < 1`. -/
theorem thm_3_part2_neufev_threshold_pos_lt_one (A : RiskyAction) (ϑ : ℝ → ℝ) {k : ℝ}
    (hk : 1 < k) (hlt : A.expectedUtility ϑ < (A.scale k).expectedUtility ϑ)
    (hu₂ : 0 < (A.scale k).expectedUtility ϑ) :
    let r := A.expectedUtility ϑ / (A.scale k).expectedUtility ϑ
    0 < (1 - r) / ((3 / 2 : ℝ) - 1 / (2 * k ^ 2) - r) ∧
      (1 - r) / ((3 / 2 : ℝ) - 1 / (2 * k ^ 2) - r) < 1 := by
  intro r
  have hr : r < 1 := (div_lt_one hu₂).mpr hlt
  obtain ⟨h1r, hden, hlt1⟩ := scale_threshold_aux hk hr
  exact ⟨div_pos h1r hden, hlt1⟩

/-- Exact threshold characterization for NEU-FEV risk reduction under payoff scaling `k • A`
with `k > 1`, positive variance, strictly increasing utility dominance, positive scaled utility,
and `|E[ϑ(A)]| ≤ E[ϑ(k • A)]`. -/
theorem thm_3_part2_neufev_iff (A : RiskyAction) (ϑ : ℝ → ℝ) {q lam k : ℝ}
    (hk : 1 < k) (hvar : 0 < A.variance)
    (hlt : A.expectedUtility ϑ < (A.scale k).expectedUtility ϑ)
    (hu₂ : 0 < (A.scale k).expectedUtility ϑ)
    (habs : |A.expectedUtility ϑ| ≤ (A.scale k).expectedUtility ϑ) :
    let r := A.expectedUtility ϑ / (A.scale k).expectedUtility ϑ
    neuFEVRisk (pairAction A (A.scale k)) ϑ q lam 1 <
        neuFEVRisk (pairAction A (A.scale k)) ϑ q lam 0 ↔
      lam < (1 - r) / ((3 / 2 : ℝ) - 1 / (2 * k ^ 2) - r) := by
  intro r
  have hk2 : 1 < k ^ 2 := by nlinarith
  have hk_pos : 0 < k := lt_trans zero_lt_one hk
  have hk2_pos : 0 < k ^ 2 := sq_pos_of_pos hk_pos
  have hVmax : max A.variance (k ^ 2 * A.variance) = k ^ 2 * A.variance := by
    rw [max_eq_right]
    nlinarith
  have hMmax : max |A.expectedUtility ϑ| |(A.scale k).expectedUtility ϑ| =
      (A.scale k).expectedUtility ϑ := by
    rw [abs_of_pos hu₂, max_eq_right habs]
  have hr : r < 1 := (div_lt_one hu₂).mpr hlt
  obtain ⟨_, hden, _⟩ := scale_threshold_aux hk hr
  rw [neuFEVRisk_eq, neuFEVRisk_eq]
  simp only [pairAction_zero, pairAction_one, maxAbsExpectedUtility_pairAction,
    maxVariance_pairAction, A.normalizedEntropy_scale, A.variance_scale, hVmax, hMmax]
  have hvar_ratio0 : A.variance / (k ^ 2 * A.variance) = 1 / k ^ 2 := by
    field_simp [hvar.ne', hk2_pos.ne']
  have hvar_ratio1 : k ^ 2 * A.variance / (k ^ 2 * A.variance) = 1 := by
    field_simp [hvar.ne', hk2_pos.ne']
  have hu_ratio1 : (A.scale k).expectedUtility ϑ / (A.scale k).expectedUtility ϑ = 1 :=
    div_self hu₂.ne'
  rw [hvar_ratio0, hvar_ratio1, hu_ratio1]
  change (lam / 2) * (A.normalizedEntropy q + 1) - (1 - lam) * 1 <
      (lam / 2) * (A.normalizedEntropy q + 1 / k ^ 2) - (1 - lam) * r ↔ _
  have hid : ((lam / 2) * (A.normalizedEntropy q + 1 / k ^ 2) - (1 - lam) * r) -
      ((lam / 2) * (A.normalizedEntropy q + 1) - (1 - lam) * 1) =
      (1 - r) - lam * ((3 / 2 : ℝ) - 1 / (2 * k ^ 2) - r) := by
    ring
  rw [← sub_pos, hid, sub_pos, lt_div_iff₀ hden]

/-- Half-open interval `[0, threshold)` formulation of the NEU-FEV scaling equivalence when
`0 ≤ λ`. -/
theorem thm_3_part2_neufev_mem_Ico_iff (A : RiskyAction) (ϑ : ℝ → ℝ) {q lam k : ℝ}
    (hk : 1 < k) (hlam : 0 ≤ lam) (hvar : 0 < A.variance)
    (hlt : A.expectedUtility ϑ < (A.scale k).expectedUtility ϑ)
    (hu₂ : 0 < (A.scale k).expectedUtility ϑ)
    (habs : |A.expectedUtility ϑ| ≤ (A.scale k).expectedUtility ϑ) :
    let r := A.expectedUtility ϑ / (A.scale k).expectedUtility ϑ
    neuFEVRisk (pairAction A (A.scale k)) ϑ q lam 1 <
        neuFEVRisk (pairAction A (A.scale k)) ϑ q lam 0 ↔
      lam ∈ Set.Ico 0 ((1 - r) / ((3 / 2 : ℝ) - 1 / (2 * k ^ 2) - r)) := by
  have hiff := thm_3_part2_neufev_iff (q := q) (lam := lam) A ϑ hk hvar hlt hu₂ habs
  dsimp only at hiff ⊢
  rw [hiff, Set.mem_Ico, and_iff_right hlam]

/-- Corollary of `thm_3_part2_neufev_mem_Ico_iff` for non-negative utility functions on
non-negative payoffs with positive variance. -/
theorem thm_3_part2_neufev_of_nonneg (A : RiskyAction) (ϑ : ℝ → ℝ) {q lam k : ℝ}
    (hϑ : StrictMono ϑ) (hϑ_nn : ∀ x, 0 ≤ x → 0 ≤ ϑ x)
    (hnn : ∀ j, 0 ≤ A.payoff j) (hvar : 0 < A.variance)
    (hk : 1 < k) (hlam : 0 ≤ lam) :
    let r := A.expectedUtility ϑ / (A.scale k).expectedUtility ϑ
    neuFEVRisk (pairAction A (A.scale k)) ϑ q lam 1 <
        neuFEVRisk (pairAction A (A.scale k)) ϑ q lam 0 ↔
      lam ∈ Set.Ico 0 ((1 - r) / ((3 / 2 : ℝ) - 1 / (2 * k ^ 2) - r)) := by
  have hpos : 0 < A.expectedPayoff := A.expectedPayoff_pos_of_variance_pos hnn hvar
  have hlt : A.expectedUtility ϑ < (A.scale k).expectedUtility ϑ :=
    A.expectedUtility_scale_gt hϑ hk hnn hpos
  have hu₁_nn : 0 ≤ A.expectedUtility ϑ := by
    rw [A.expectedUtility_def]
    exact Finset.sum_nonneg fun j _ ↦
      mul_nonneg ENNReal.toReal_nonneg (hϑ_nn (A.payoff j) (hnn j))
  have hu₂_pos : 0 < (A.scale k).expectedUtility ϑ := lt_of_le_of_lt hu₁_nn hlt
  have habs : |A.expectedUtility ϑ| ≤ (A.scale k).expectedUtility ϑ := by
    rw [abs_of_nonneg hu₁_nn]
    exact hlt.le
  exact thm_3_part2_neufev_mem_Ico_iff A ϑ hk hlam hvar hlt hu₂_pos habs

/-- Counterexample showing `Var(X) > 0` cannot be omitted in the NEU-FEV scaling threshold:
a constant positive payoff has `R(2A) < R(A)` even when `λ ≥ 4 / 7`. -/
theorem thm_3_part2_neufev_counterexample_zero_variance :
    ∃ A : RiskyAction,
      (∀ j, 0 < A.payoff j) ∧
      0 < A.expectedPayoff ∧
      A.variance = 0 ∧
      let r := A.expectedUtility id / (A.scale 2).expectedUtility id
      (1 - r) / ((3 / 2 : ℝ) - 1 / (2 * (2 : ℝ) ^ 2) - r) ≤ (9 / 10 : ℝ) ∧
      neuFEVRisk (pairAction A (A.scale 2)) id 1 (9 / 10) 1 <
        neuFEVRisk (pairAction A (A.scale 2)) id 1 (9 / 10) 0 := by
  let A := twoStateUniform 1 1
  refine ⟨A, ?_, ?_, ?_, ?_, ?_⟩
  · exact twoStateUniform_payoff_pos (by norm_num) (by norm_num)
  · simp [A, twoStateUniform_expectedPayoff]
  · simp [A, twoStateUniform_variance]
  · simp [A, twoStateUniform_expectedUtility, twoStateUniform_scale_expectedUtility]
    norm_num
  · have hV : maxVariance (pairAction A (A.scale 2)) = 0 := by
      simp [A, twoStateUniform_variance]
    have hM : maxAbsExpectedUtility (pairAction A (A.scale 2)) id = 2 := by
      simp [A, twoStateUniform_expectedUtility, twoStateUniform_scale_expectedUtility]
    rw [neuFEVRisk_eq, neuFEVRisk_eq, hV, hM]
    simp [A, twoStateUniform_expectedUtility, twoStateUniform_scale_expectedUtility,
      twoStateUniform_variance]
    norm_num

/-- Counterexample showing positivity of `E[ϑ(kX)]` and `|E[ϑ(X)]| ≤ E[ϑ(kX)]` cannot be
omitted in the NEU-FEV scaling threshold: when utilities are negative, `λ = 1` lies strictly
below the threshold `16 / 13` yet `¬ (R(2A) < R(A))`. -/
theorem thm_3_part2_neufev_counterexample_negative_utility :
    ∃ (A : RiskyAction) (ϑ : ℝ → ℝ),
      StrictMono ϑ ∧
      (∀ j, 0 < A.payoff j) ∧
      0 < A.variance ∧
      A.expectedUtility ϑ < (A.scale 2).expectedUtility ϑ ∧
      (let r := A.expectedUtility ϑ / (A.scale 2).expectedUtility ϑ
       (1 : ℝ) < (1 - r) / ((3 / 2 : ℝ) - 1 / (2 * (2 : ℝ) ^ 2) - r)) ∧
      ¬ (neuFEVRisk (pairAction A (A.scale 2)) ϑ 1 1 1 <
        neuFEVRisk (pairAction A (A.scale 2)) ϑ 1 1 0) := by
  let A := twoStateUniform 1 3
  let ϑ : ℝ → ℝ := fun x ↦ x - 5
  refine ⟨A, ϑ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    dsimp only [ϑ]
    linarith
  · exact twoStateUniform_payoff_pos (by norm_num) (by norm_num)
  · simp [A, twoStateUniform_variance]
    norm_num
  · simp [A, ϑ, twoStateUniform_expectedUtility, twoStateUniform_scale_expectedUtility]
    norm_num
  · simp [A, ϑ, twoStateUniform_expectedUtility, twoStateUniform_scale_expectedUtility]
    norm_num
  · rw [neuFEVRisk_one, neuFEVRisk_one]
    simp only [pairAction_zero, pairAction_one, maxVariance_pairAction, A.normalizedEntropy_scale,
      A.variance_scale]
    have hV : A.variance = 1 := by
      simp [A, twoStateUniform_variance]
      norm_num
    simp [hV]
    norm_num

end TheoremThreePartTwo

end Papers.arxiv_2601_19715
