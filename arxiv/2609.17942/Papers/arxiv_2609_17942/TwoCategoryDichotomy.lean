module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sambit Mishra, Urbashi Mitra, "On the
   Identifiability of Mixed Ordinal and Exponential Family Causal DAGs under Linear Parametric
   Models", arXiv:2609.17942 (v1), https://arxiv.org/abs/2609.17942v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17942.TwoPointConverse

/-!
# Two-Category Affineness Dichotomy and Bidirectional Parameter Reconstruction

This module formalizes the necessary and sufficient condition for bivariate distributional
identifiability when the ordinal variable has two categories ($s = 2$), together with the explicit
bidirectional parameter mappings between forward and reverse models (`arXiv:2609.17942v1`, Section
3.2, Theorem 3, Remark 2, & Appendix A.7), under standard Lean axioms:

1. **Affine reverse conditional log-odds-ratio at $s = 2$**:
   `isOrderedCutpoints_two` and `reverse_condLogOddsRatio_two_categories` showing
   $R(y, 2, 1; \mathcal{M}_{Y \to X}) = v y - \gamma_1$.
2. **Bidirectional parameter reconstructions (Remark 2 & Appendix A.7)**:
   `reverseOfForwardTwoCat` (`jointDist_reverseOfForwardTwoCat`) mapping any forward model under an
   affine sufficient statistic $T(y) = c_1 y + c_0$ ($c_1 \ne 0$) to an exact distribution-matching
   normalized reverse model, and `forwardOfReverseTwoCat` (`jointDist_forwardOfReverseTwoCat`)
   recovering the matching forward model under the canonical link $\eta = \mathrm{id}$.
3. **Two-category identifiability dichotomy (Theorem 3)**:
   `exists_matching_reverseBivarModel_two_categories_of_isAffineOn`,
   `not_isBivarIdentifiable_two_categories_of_isAffineOn`,
   `isBivarIdentifiable_two_categories_of_isNonAffineOn`,
   `isBivarIdentifiable_two_categories_iff_isNonAffineOn`, and its `encard` / `ncard` variants.

## Main declarations

- `Papers.arxiv_2609_17942.isOrderedCutpoints_two`,
  `Papers.arxiv_2609_17942.reverse_condLogOddsRatio_two_categories`
- `Papers.arxiv_2609_17942.reverseOfForwardTwoCat`,
  `Papers.arxiv_2609_17942.jointDist_reverseOfForwardTwoCat`,
  `Papers.arxiv_2609_17942.forwardOddsOfReverseTwoCat`,
  `Papers.arxiv_2609_17942.forwardMarginalXOfReverseTwoCat`,
  `Papers.arxiv_2609_17942.forwardOfReverseTwoCat`,
  `Papers.arxiv_2609_17942.jointDist_forwardOfReverseTwoCat`
- `Papers.arxiv_2609_17942.exists_matching_reverseBivarModel_two_categories_of_isAffineOn`,
  `Papers.arxiv_2609_17942.not_isBivarIdentifiable_two_categories_of_isAffineOn`,
  `Papers.arxiv_2609_17942.isBivarIdentifiable_two_categories_of_isNonAffineOn`,
  `Papers.arxiv_2609_17942.isBivarIdentifiable_two_categories_iff_isNonAffineOn`,
  `Papers.arxiv_2609_17942.isBivarIdentifiable_two_categories_iff_isNonAffineOn_encard`,
  `Papers.arxiv_2609_17942.isBivarIdentifiable_two_categories_iff_isNonAffineOn_ncard`

## Source correspondence

- `bare_jrnl_0.tex` (`arXiv:2609.17942v1`):
  - Section 3.2, Theorem 3, Remark 2, and Appendix A.7
    (`\label{app:proof_converse_two_categories}`,
    `\label{eq:p_eq_rev_l_t4}`–`\label{eq:p_eq_fr_t4}`):
    `reverse_condLogOddsRatio_two_categories`, `reverseOfForwardTwoCat`,
    `jointDist_reverseOfForwardTwoCat`, `forwardOfReverseTwoCat`,
    `jointDist_forwardOfReverseTwoCat`,
    `exists_matching_reverseBivarModel_two_categories_of_isAffineOn`,
    `not_isBivarIdentifiable_two_categories_of_isAffineOn`,
    `isBivarIdentifiable_two_categories_of_isNonAffineOn`,
    `isBivarIdentifiable_two_categories_iff_isNonAffineOn`.

## Formalization Notes

None.
-/

@[expose] public section

open Function MeasureTheory

namespace Papers.arxiv_2609_17942

section TwoCategoryDichotomy

/-- For $s = 2$, any single cutpoint sequence $\gamma : \mathbb{N} \to \mathbb{R}$ vacuously
satisfies `IsOrderedCutpoints 2 γ` because $\mathrm{Set.Icc}\ 1\ (2 - 1) = \{1\}$ is a singleton. -/
theorem isOrderedCutpoints_two (γ : ℕ → ℝ) : IsOrderedCutpoints 2 γ :=
  ⟨le_rfl, fun _ hi _ hj _ ↦ by rcases hi with ⟨_, _⟩; rcases hj with ⟨_, _⟩; omega⟩

/-- In a two-category ($s = 2$) reverse bivariate model `Mrev : ReverseBivarModel 2 Y μ`, the
conditional log-odds-ratio $R(y, 2, 1; \mathcal{M}_{Y \to X})$ is affine in $y$ on all of
$\mathbb{R}$: `condLogOddsRatio Mrev.condX y 2 1 = Mrev.weight * y - Mrev.cutpoints 1`. -/
theorem reverse_condLogOddsRatio_two_categories {Y : Set ℝ} {μ : Measure ℝ}
    (Mrev : ReverseBivarModel 2 Y μ) (y : ℝ) :
    condLogOddsRatio Mrev.condX y 2 1 = Mrev.weight * y - Mrev.cutpoints 1 := by
  rw [condLogOddsRatio_def, Mrev.condX_def, Mrev.condX_def,
    orderedLogitCondProb_apply, orderedLogitCondProb_apply,
    orderedLogitProb_last_eq_exp_div le_rfl, orderedLogitProb_one_eq_exp_div le_rfl]
  have hsum : Real.exp (Mrev.cutpoints 1) + Real.exp (Mrev.weight * y) ≠ 0 := by positivity
  have hquot :
      (Real.exp (Mrev.weight * y) /
          (Real.exp (Mrev.cutpoints (2 - 1)) + Real.exp (Mrev.weight * y))) /
        (Real.exp (Mrev.cutpoints 1) /
          (Real.exp (Mrev.cutpoints 1) + Real.exp (Mrev.weight * y))) =
      Real.exp (Mrev.weight * y - Mrev.cutpoints 1) := by
    change (Real.exp (Mrev.weight * y) /
          (Real.exp (Mrev.cutpoints 1) + Real.exp (Mrev.weight * y))) /
        (Real.exp (Mrev.cutpoints 1) /
          (Real.exp (Mrev.cutpoints 1) + Real.exp (Mrev.weight * y))) = _
    rw [div_div_div_cancel_right₀ hsum, ← Real.exp_sub]
  rw [hquot, Real.log_exp]

/-- Explicit forward-to-reverse parameter construction at $s = 2$ for an affine sufficient
statistic $T(y) = c_1 y + c_0$ ($c_1 \ne 0$): sets $v = \alpha_{2, 1} c_1 \ne 0$,
$\gamma_1 = -(\alpha_{2, 1} c_0 + \beta_{2, 1})$, and normalized $Y$-marginal `Mfwd.marginalY`. -/
noncomputable def reverseOfForwardTwoCat {E : OneParamExpFamily}
    (Mfwd : ForwardBivarModel 2 E) (c₁ c₀ : ℝ) (hc₁ : c₁ ≠ 0) :
    ReverseBivarModel 2 E.support E.domMeasure where
  marginalY := Mfwd.marginalY
  isProbDensity_marginalY := Mfwd.isProbDensityOn_marginalY
  cutpoints _ := -(forwardLogOddsSlope E Mfwd.weight 2 1 * c₀ +
    forwardLogOddsIntercept 2 E Mfwd 2 1)
  isOrdered_cutpoints := isOrderedCutpoints_two _
  weight := forwardLogOddsSlope E Mfwd.weight 2 1 * c₁
  weight_ne_zero := mul_ne_zero
    (forwardLogOddsSlope_ne_zero E Mfwd.weight_ne_zero (by decide)) hc₁

/-- When $\forall y \in E.\mathrm{support}, E.\mathrm{suffStat}\ y = c_1 y + c_0$ with $c_1 \ne 0$,
the constructed reverse model `reverseOfForwardTwoCat Mfwd c₁ c₀ hc₁` has identical posterior
conditionals $p_{X \mid Y}$ and identical joint distribution $p_{X, Y}$ with `Mfwd` on
$\{1, 2\} \times E.\mathrm{support}$. -/
theorem jointDist_reverseOfForwardTwoCat {E : OneParamExpFamily}
    (Mfwd : ForwardBivarModel 2 E) {c₁ c₀ : ℝ} (hc₁ : c₁ ≠ 0)
    (hT : ∀ y ∈ E.support, E.suffStat y = c₁ * y + c₀) :
    (∀ x ∈ Finset.Icc 1 2, ∀ y ∈ E.support,
      Mfwd.condX x y = (reverseOfForwardTwoCat Mfwd c₁ c₀ hc₁).condX x y) ∧
    (∀ x ∈ Finset.Icc 1 2, ∀ y ∈ E.support,
      Mfwd.jointDist x y = (reverseOfForwardTwoCat Mfwd c₁ c₀ hc₁).jointDist x y) := by
  let Mrev := reverseOfForwardTwoCat Mfwd c₁ c₀ hc₁
  have h1mem : 1 ∈ Finset.Icc 1 2 := Finset.mem_Icc.mpr ⟨le_rfl, by decide⟩
  have h2mem : 2 ∈ Finset.Icc 1 2 := Finset.mem_Icc.mpr ⟨by decide, le_rfl⟩
  have hcond : ∀ x ∈ Finset.Icc 1 2, ∀ y ∈ E.support, Mfwd.condX x y = Mrev.condX x y := by
    intro x hx y hy
    refine eq_on_Icc_of_sum_eq_one_of_log_div_one_eq (by decide)
      (fun x' hx' ↦ Mfwd.condX_pos hx' hy) (fun x' hx' ↦ Mrev.condX_pos hx' y)
      (Mfwd.sum_condX hy) (Mrev.sum_condX y) (fun x' hx' ↦ ?_) x hx
    rw [← condLogOddsRatio_def, ← condLogOddsRatio_def]
    rcases Finset.mem_Icc.mp hx' with ⟨hx1, hx2⟩
    have hx_cases : x' = 1 ∨ x' = 2 := by omega
    rcases hx_cases with rfl | rfl
    · rw [condLogOddsRatio_self (Mfwd.condX_pos h1mem hy).ne',
        condLogOddsRatio_self (Mrev.condX_pos h1mem y).ne']
    · rw [forward_condLogOddsRatio_eq_affine Mfwd h2mem h1mem hy,
        reverse_condLogOddsRatio_two_categories Mrev y, hT y hy]
      dsimp only [Mrev, reverseOfForwardTwoCat]; ring
  refine ⟨hcond, fun x hx y hy ↦ ?_⟩
  rw [← Mfwd.condX_mul_marginalY x hy, hcond x hx y hy, Mrev.jointDist_def, mul_comm]; rfl

/-- Converse two-category reverse-to-forward marginal ratio
$r = \pi_2 / \pi_1 = \exp(-\gamma_1 - (v / c_1) c_0 - a(\eta(v / c_1)) + a(\eta(2 v / c_1)))$. -/
noncomputable def forwardOddsOfReverseTwoCat {E : OneParamExpFamily} {μ : Measure ℝ}
    (Mrev : ReverseBivarModel 2 E.support μ) (c₁ c₀ : ℝ) : ℝ :=
  Real.exp (-Mrev.cutpoints 1 - (Mrev.weight / c₁) * c₀ -
    E.logPartition (E.link ((Mrev.weight / c₁) * (1 : ℝ))) +
    E.logPartition (E.link ((Mrev.weight / c₁) * (2 : ℝ))))

/-- Converse two-category reverse-to-forward categorical marginal
$\pi_1 = 1 / (1 + r)$, $\pi_2 = r / (1 + r)$. -/
noncomputable def forwardMarginalXOfReverseTwoCat {E : OneParamExpFamily} {μ : Measure ℝ}
    (Mrev : ReverseBivarModel 2 E.support μ) (c₁ c₀ : ℝ) (x : ℕ) : ℝ :=
  let r := forwardOddsOfReverseTwoCat Mrev c₁ c₀
  if x = 1 then 1 / (1 + r) else if x = 2 then r / (1 + r) else 0

/-- `forwardMarginalXOfReverseTwoCat Mrev c₁ c₀` is a valid two-category distribution satisfying
$\pi_1 + \pi_2 = 1$ and $\pi_2 / \pi_1 = \mathrm{forwardOddsOfReverseTwoCat}\ \mathrm{Mrev}\
c_1\ c_0$. -/
theorem isCategoricalDist_forwardMarginalXOfReverseTwoCat {E : OneParamExpFamily} {μ : Measure ℝ}
    (Mrev : ReverseBivarModel 2 E.support μ) (c₁ c₀ : ℝ) :
    IsCategoricalDist 2 (forwardMarginalXOfReverseTwoCat Mrev c₁ c₀) ∧
      forwardMarginalXOfReverseTwoCat Mrev c₁ c₀ 2 /
        forwardMarginalXOfReverseTwoCat Mrev c₁ c₀ 1 =
      forwardOddsOfReverseTwoCat Mrev c₁ c₀ := by
  let r := forwardOddsOfReverseTwoCat Mrev c₁ c₀
  have hr : 0 < r := Real.exp_pos _; have hden : 0 < 1 + r := by positivity
  have hIcc : Finset.Icc 1 2 = {1, 2} := rfl
  refine ⟨⟨le_rfl, ?_, ?_⟩, ?_⟩
  · intro x hx; rw [hIcc] at hx
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · simp only [forwardMarginalXOfReverseTwoCat, ↓reduceIte]; positivity
    · rw [Finset.mem_singleton.mp hx2]
      simp only [forwardMarginalXOfReverseTwoCat, OfNat.ofNat_ne_one, ↓reduceIte]; positivity
  · rw [hIcc, Finset.sum_pair (by decide)]; dsimp only [forwardMarginalXOfReverseTwoCat]
    change 1 / (1 + r) + r / (1 + r) = 1; rw [← add_div, div_self hden.ne']
  · dsimp only [forwardMarginalXOfReverseTwoCat]
    change (r / (1 + r)) / (1 / (1 + r)) = r; rw [div_div_div_cancel_right₀ hden.ne', div_one]

/-- Converse two-category reverse-to-forward model recovery under the canonical link
$\eta = \mathrm{id}$: constructs the forward model with weight $w = v / c_1 \ne 0$ and categorical
marginal `forwardMarginalXOfReverseTwoCat Mrev c₁ c₀`. -/
noncomputable def forwardOfReverseTwoCat {E : OneParamExpFamily} {μ : Measure ℝ}
    (Mrev : ReverseBivarModel 2 E.support μ) (c₁ c₀ : ℝ) (hc₁ : c₁ ≠ 0) :
    ForwardBivarModel 2 E where
  marginalX := forwardMarginalXOfReverseTwoCat Mrev c₁ c₀
  isCategorical_marginalX := (isCategoricalDist_forwardMarginalXOfReverseTwoCat Mrev c₁ c₀).1
  weight := Mrev.weight / c₁
  weight_ne_zero := div_ne_zero Mrev.weight_ne_zero hc₁

/-- Under canonical link $\eta = \mathrm{id}$ and affine sufficient statistic
$T(y) = c_1 y + c_0$ ($c_1 \ne 0$), `forwardOfReverseTwoCat Mrev c₁ c₀ hc₁` has the same posterior
conditional $p_{X \mid Y}$ as `Mrev` on $\{1, 2\} \times E.\mathrm{support}$, and matching joint
distribution whenever `Mrev.marginalY` agrees with the induced forward $Y$-marginal. -/
theorem jointDist_forwardOfReverseTwoCat {E : OneParamExpFamily} {μ : Measure ℝ}
    (Mrev : ReverseBivarModel 2 E.support μ) {c₁ c₀ : ℝ} (hc₁ : c₁ ≠ 0)
    (hT : ∀ y ∈ E.support, E.suffStat y = c₁ * y + c₀) (hlink : E.link = id) :
    let Mfwd := forwardOfReverseTwoCat Mrev c₁ c₀ hc₁
    (∀ x ∈ Finset.Icc 1 2, ∀ y ∈ E.support, Mfwd.condX x y = Mrev.condX x y) ∧
      ((∀ y ∈ E.support, Mrev.marginalY y = Mfwd.marginalY y) →
        ∀ x ∈ Finset.Icc 1 2, ∀ y ∈ E.support, Mfwd.jointDist x y = Mrev.jointDist x y) := by
  intro Mfwd
  have h1mem : 1 ∈ Finset.Icc 1 2 := Finset.mem_Icc.mpr ⟨le_rfl, by decide⟩
  have h2mem : 2 ∈ Finset.Icc 1 2 := Finset.mem_Icc.mpr ⟨by decide, le_rfl⟩
  have hcond : ∀ x ∈ Finset.Icc 1 2, ∀ y ∈ E.support, Mfwd.condX x y = Mrev.condX x y := by
    intro x hx y hy
    refine eq_on_Icc_of_sum_eq_one_of_log_div_one_eq (by decide)
      (fun x' hx' ↦ Mfwd.condX_pos hx' hy) (fun x' hx' ↦ Mrev.condX_pos hx' y)
      (Mfwd.sum_condX hy) (Mrev.sum_condX y) (fun x' hx' ↦ ?_) x hx
    rw [← condLogOddsRatio_def, ← condLogOddsRatio_def]
    rcases Finset.mem_Icc.mp hx' with ⟨hx1, hx2⟩
    have hx_cases : x' = 1 ∨ x' = 2 := by omega
    rcases hx_cases with rfl | rfl
    · rw [condLogOddsRatio_self (Mfwd.condX_pos h1mem hy).ne',
        condLogOddsRatio_self (Mrev.condX_pos h1mem y).ne']
    · rw [forward_condLogOddsRatio_eq_affine Mfwd h2mem h1mem hy,
        reverse_condLogOddsRatio_two_categories Mrev y, hT y hy,
        forwardLogOddsSlope_def, forwardLogOddsIntercept_def]
      dsimp only [Mfwd, forwardOfReverseTwoCat]
      rw [(isCategoricalDist_forwardMarginalXOfReverseTwoCat Mrev c₁ c₀).2,
        forwardOddsOfReverseTwoCat, Real.log_exp, hlink, id_eq, id_eq]
      push_cast
      have hmul : (Mrev.weight / c₁ * 2 - Mrev.weight / c₁ * 1) * c₁ = Mrev.weight := by
        calc
          (Mrev.weight / c₁ * 2 - Mrev.weight / c₁ * 1) * c₁ =
              (Mrev.weight / c₁) * c₁ := by ring
          _ = Mrev.weight := div_mul_cancel₀ Mrev.weight hc₁
      calc
        (Mrev.weight / c₁ * 2 - Mrev.weight / c₁ * 1) * (c₁ * y + c₀) +
            (E.logPartition (Mrev.weight / c₁ * 1) - E.logPartition (Mrev.weight / c₁ * 2) +
              (-Mrev.cutpoints 1 - Mrev.weight / c₁ * c₀ -
                E.logPartition (Mrev.weight / c₁ * 1) +
                E.logPartition (Mrev.weight / c₁ * 2)))
          = ((Mrev.weight / c₁ * 2 - Mrev.weight / c₁ * 1) * c₁) * y - Mrev.cutpoints 1 := by ring
        _ = Mrev.weight * y - Mrev.cutpoints 1 := by rw [hmul]
  refine ⟨hcond, fun hmar x hx y hy ↦ ?_⟩
  rw [← Mfwd.condX_mul_marginalY x hy, hcond x hx y hy, ← hmar y hy, Mrev.jointDist_def, mul_comm]

/-- When `IsAffineOn E.support E.suffStat` holds at $s = 2$, every forward model
`Mfwd : ForwardBivarModel 2 E` admits a normalized reverse model
`Mrev : ReverseBivarModel 2 E.support E.domMeasure` inducing the exact same joint distribution on
$\{1, 2\} \times E.\mathrm{support}$. -/
theorem exists_matching_reverseBivarModel_two_categories_of_isAffineOn {E : OneParamExpFamily}
    (haff : IsAffineOn E.support E.suffStat) (Mfwd : ForwardBivarModel 2 E) :
    ∃ Mrev : ReverseBivarModel 2 E.support E.domMeasure,
      ∀ x ∈ Finset.Icc 1 2, ∀ y ∈ E.support, Mfwd.jointDist x y = Mrev.jointDist x y := by
  rcases haff with ⟨c₁, c₀, hc₁, hT⟩
  exact ⟨reverseOfForwardTwoCat Mfwd c₁ c₀ hc₁,
    (jointDist_reverseOfForwardTwoCat Mfwd hc₁ hT).2⟩

/-- The uniform categorical distribution $\pi_x = 1 / s$ on $\{1, \dots, s\}$. -/
private noncomputable def uniformCategoricalDist (s : ℕ) : ℕ → ℝ := fun _ ↦ 1 / (s : ℝ)

/-- For $s \ge 2$, `uniformCategoricalDist s` is a valid categorical distribution on
$\{1, \dots, s\}$. -/
private lemma isCategoricalDist_uniformCategoricalDist {s : ℕ} (hs : 2 ≤ s) :
    IsCategoricalDist s (uniformCategoricalDist s) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  refine ⟨hs, fun _ _ ↦ div_pos zero_lt_one hs_pos, ?_⟩
  dsimp only [uniformCategoricalDist]
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul, mul_one_div_cancel hs_pos.ne']

/-- If the sufficient statistic `E.suffStat` is affine on `E.support`, then at $s = 2$ ordinal
categories the forward model class `forwardModelSet 2 E` and reverse model class
`reverseModelSet 2 E.support E.domMeasure` are not distributionally identifiable. -/
theorem not_isBivarIdentifiable_two_categories_of_isAffineOn {E : OneParamExpFamily}
    (haff : IsAffineOn E.support E.suffStat) :
    ¬ IsBivarIdentifiable 2 E.support (forwardModelSet 2 E)
        (reverseModelSet 2 E.support E.domMeasure) := by
  let Mfwd : ForwardBivarModel 2 E :=
    ⟨uniformCategoricalDist 2, isCategoricalDist_uniformCategoricalDist le_rfl, 1, one_ne_zero⟩
  obtain ⟨Mrev, hcoin⟩ := exists_matching_reverseBivarModel_two_categories_of_isAffineOn haff Mfwd
  intro hid
  exact hid Mfwd.jointDist Mfwd.jointDist_mem_forwardModelSet
    Mrev.jointDist Mrev.jointDist_mem_reverseModelSet hcoin

/-- If the sufficient statistic `E.suffStat` is non-affine on `E.support` (`IsNonAffineOn`), then at
$s = 2$ ordinal categories the forward model class `forwardModelSet 2 E` and reverse model class
`reverseModelSet 2 E.support μ` are distributionally identifiable. -/
theorem isBivarIdentifiable_two_categories_of_isNonAffineOn {E : OneParamExpFamily}
    {μ : Measure ℝ} (hna : IsNonAffineOn E.support E.suffStat) :
    IsBivarIdentifiable 2 E.support (forwardModelSet 2 E) (reverseModelSet 2 E.support μ) := by
  rcases hna with ⟨y₁, hy₁, y₂, hy₂, y₃, hy₃, h21, h31, hquot⟩
  rintro P ⟨Mfwd, hM⟩ Q ⟨Mrev, hN⟩ hPQ
  have hJ : ∀ x ∈ Finset.Icc 1 2, ∀ y ∈ E.support, Mfwd.jointDist x y = Mrev.jointDist x y :=
    fun x hx y hy ↦ (hM x hx y hy).symm.trans ((hPQ x hx y hy).trans (hN x hx y hy))
  have h1mem : 1 ∈ Finset.Icc 1 2 := Finset.mem_Icc.mpr ⟨le_rfl, by decide⟩
  have h2mem : 2 ∈ Finset.Icc 1 2 := Finset.mem_Icc.mpr ⟨by decide, le_rfl⟩
  have hα : forwardLogOddsSlope E Mfwd.weight 2 1 ≠ 0 :=
    forwardLogOddsSlope_ne_zero E Mfwd.weight_ne_zero (by decide)
  have hfr : ∀ y ∈ E.support,
      forwardLogOddsSlope E Mfwd.weight 2 1 * E.suffStat y +
        forwardLogOddsIntercept 2 E Mfwd 2 1 = Mrev.weight * y - Mrev.cutpoints 1 := fun y hy ↦ by
    rw [← forward_condLogOddsRatio_eq_affine Mfwd h2mem h1mem hy,
      condLogOddsRatio_eq_of_jointDist_eq Mfwd Mrev hJ h2mem h1mem hy,
      reverse_condLogOddsRatio_two_categories Mrev y]
  have hdiff : ∀ {y : ℝ}, y ∈ E.support → y ≠ y₁ →
      (E.suffStat y - E.suffStat y₁) / (y - y₁) =
        Mrev.weight / forwardLogOddsSlope E Mfwd.weight 2 1 := fun {y} hy hy1 ↦ by
    have h1 := hfr y₁ hy₁; have h2 := hfr y hy
    rw [div_eq_div_iff (sub_ne_zero.mpr hy1) hα]; linarith
  exact hquot ((hdiff hy₂ h21).trans (hdiff hy₃ h31).symm)

/-- Necessary and sufficient condition for bivariate distributional identifiability at two ordinal
categories ($s = 2$) when the exponential-family support contains at least three distinct points:
`forwardModelSet 2 E` and `reverseModelSet 2 E.support E.domMeasure` are distributionally
identifiable if and only if the sufficient statistic `E.suffStat` is non-affine on `E.support`. -/
theorem isBivarIdentifiable_two_categories_iff_isNonAffineOn {E : OneParamExpFamily}
    (hY : ∃ y₁ ∈ E.support, ∃ y₂ ∈ E.support, ∃ y₃ ∈ E.support,
      y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃) :
    IsBivarIdentifiable 2 E.support (forwardModelSet 2 E)
        (reverseModelSet 2 E.support E.domMeasure) ↔
      IsNonAffineOn E.support E.suffStat := by
  refine ⟨fun hid ↦ ?_, isBivarIdentifiable_two_categories_of_isNonAffineOn⟩
  by_contra hna
  rcases hY with ⟨y₁, hy₁, y₂, hy₂, y₃, hy₃, h12, h13, h23⟩
  let c₁ : ℝ := (E.suffStat y₂ - E.suffStat y₁) / (y₂ - y₁)
  let c₀ : ℝ := E.suffStat y₁ - c₁ * y₁
  have hline : ∀ y ∈ E.support, E.suffStat y = c₁ * y + c₀ := by
    intro y hy
    by_cases hy1 : y = y₁
    · subst hy1; dsimp only [c₀]; ring
    · have hquot : (E.suffStat y₂ - E.suffStat y₁) / (y₂ - y₁) =
          (E.suffStat y - E.suffStat y₁) / (y - y₁) :=
        by_contra fun hne ↦ hna ⟨y₁, hy₁, y₂, hy₂, y, hy, h12.symm, hy1, hne⟩
      have hmul : E.suffStat y - E.suffStat y₁ = c₁ * (y - y₁) := by
        dsimp only [c₁]; rw [hquot, div_mul_cancel₀ _ (sub_ne_zero.mpr hy1)]
      dsimp only [c₀]; linarith
  have hc₁ : c₁ ≠ 0 := by
    intro hc0
    rcases E.suffStat_nonconst with ⟨a, ha, b, hb, hab⟩
    apply hab
    have h3 : E.suffStat y₃ = c₀ := by rw [hline y₃ hy₃, hc0, zero_mul, zero_add]
    rw [hline a ha, hline b hb, ← h3, hline y₃ hy₃, hc0]; ring
  exact not_isBivarIdentifiable_two_categories_of_isAffineOn ⟨c₁, c₀, hc₁, hline⟩ hid

/-- Variant of `isBivarIdentifiable_two_categories_iff_isNonAffineOn` assuming
`3 ≤ E.support.encard`. -/
theorem isBivarIdentifiable_two_categories_iff_isNonAffineOn_encard
    {E : OneParamExpFamily} (hY : 3 ≤ E.support.encard) :
    IsBivarIdentifiable 2 E.support (forwardModelSet 2 E)
        (reverseModelSet 2 E.support E.domMeasure) ↔
      IsNonAffineOn E.support E.suffStat := by
  obtain ⟨t, htY, ht3⟩ := Set.exists_subset_encard_eq hY
  obtain ⟨y₁, y₂, y₃, h12, h13, h23, rfl⟩ := Set.encard_eq_three.mp ht3
  exact isBivarIdentifiable_two_categories_iff_isNonAffineOn
    ⟨y₁, htY (by simp), y₂, htY (by simp), y₃, htY (by simp), h12, h13, h23⟩

/-- Variant of `isBivarIdentifiable_two_categories_iff_isNonAffineOn` assuming
`3 ≤ E.support.ncard`. -/
theorem isBivarIdentifiable_two_categories_iff_isNonAffineOn_ncard
    {E : OneParamExpFamily} (hY : 3 ≤ E.support.ncard) :
    IsBivarIdentifiable 2 E.support (forwardModelSet 2 E)
        (reverseModelSet 2 E.support E.domMeasure) ↔
      IsNonAffineOn E.support E.suffStat := by
  have hfin : E.support.Finite := Set.finite_of_ncard_pos (by omega)
  have hencard : (3 : ℕ∞) ≤ E.support.encard := by
    rw [← hfin.cast_ncard_eq]; exact Nat.cast_le.mpr hY
  exact isBivarIdentifiable_two_categories_iff_isNonAffineOn_encard hencard

end TwoCategoryDichotomy

end Papers.arxiv_2609_17942
