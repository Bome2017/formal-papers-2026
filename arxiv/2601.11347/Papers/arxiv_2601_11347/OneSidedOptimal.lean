module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sebastian Arnold and Eugenio Clerico, "Optimal e-values for testing the mean of a bounded random
variable against a composite alternative", arXiv:2601.11347, https://arxiv.org/abs/2601.11347.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2601_11347/README.md. -/

public import Papers.arxiv_2601_11347.ObjectiveReductions

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Optimal GROW and REGROW E-Variables for One-Sided Mean Testing (arXiv:2601.11347)

Formalizes Section 3 (`\label{Sec:Results}`, Theorem 1(b) `\label{thm:master_thm}`,
`\label{eq:GROW_betting_parameter}`, `\label{eq:alphaexplicit}`), Appendix D (proof of Theorem
1(b)),
and Appendix E (Theorem 2(b) `\label{thm:master_thm_reversed}` for the symmetric lower-bounded
case $\mu_1 < \mu_0$) from Sebastian Arnold and Eugenio Clerico, *"Optimal e-values for testing the
mean of a bounded random variable against a composite alternative"* (`arXiv:2601.11347` v2).

## Main declarations

- **One-sided GRO reduction**:
  `gro_leMeanHyp_eq_sSup`, `gro_leMeanHyp_eq_gro_pointMeanHyp`,
  `gro_geMeanHyp_eq_sSup`, `gro_geMeanHyp_eq_gro_pointMeanHyp`.
- **One-sided GROW optimality (`leMeanHyp a b μ₀` vs `gtMeanHyp a b μ₁`)**:
  `alphaStarGWOneSided`, `alphaStarGWOneSided_def`, `alphaStarGWOneSided_mem_Ioo`,
  `alphaStarGWOneSided_mem_Ico`, `alphaStarGWOneSided_mem_posBetInterval`,
  `alphaStarGWOneSided_pos`, `alphaStarGWOneSided_counterexample_eq_mean`,
  `sInf_gtMeanHyp_ePower_coinBetEVar`, `grow_oneSided`, `grow_oneSided_pos`,
  `isGROWEVar_oneSided`, `eq_alphaStarGWOneSided_of_isGROWEVar`.
- **One-sided REGROW optimality (`leMeanHyp a b μ₀` vs `gtMeanHyp a b μ₁`)**:
  `alphaStarRGWOneSided`, `alphaStarRGWOneSided_def`, `alphaStarRGWOneSided_mem_Ioo`,
  `alphaStarRGWOneSided_pos`, `coinBetLogRatio_right_eq_coinBetLinearInterp_iff`,
  `alphaStarRGWOneSided_eq`, `regrow_oneSided`, `isREGROWEVar_oneSided`,
  `eq_alphaStarRGWOneSided_of_isREGROWEVar`.
- **Symmetric lower-bounded case (`geMeanHyp a b μ₀` vs `ltMeanHyp a b μ₁`)**:
  `alphaStarRGWLower`, `alphaStarRGWLower_def`, `alphaStarRGWLower_eq_neg_alphaStarRGWOneSided`,
  `alphaStarRGWLower_mem_Ioo`, `alphaStarRGWLower_neg`, `alphaStarRGWLower_eq`,
  `coinBetLogRatio_left_eq_coinBetLinearInterp_iff`, `grow_lowerOneSided`,
  `isGROWEVar_lowerOneSided`, `eq_alphaStarGWOneSided_of_isGROWEVar_lower`,
  `regrow_lowerOneSided`, `isREGROWEVar_lowerOneSided`, `eq_alphaStarRGWLower_of_isREGROWEVar`.

## Source correspondence

`arXiv.tex` (`arXiv:2601.11347` v2):
- **Section 3, Theorem 1(b) (`\label{thm:master_thm}`, `\label{eq:GROW_betting_parameter}`,
  `\label{eq:alphaexplicit}`) & Appendix D**:
  `alphaStarGWOneSided`, `grow_oneSided`, `isGROWEVar_oneSided`, `alphaStarRGWOneSided`,
  `alphaStarRGWOneSided_eq`, `regrow_oneSided`, `isREGROWEVar_oneSided`.
- **Appendix E, Theorem 2(b) (`\label{thm:master_thm_reversed}`)**:
  `alphaStarRGWLower`, `alphaStarRGWLower_eq`, `grow_lowerOneSided`, `isGROWEVar_lowerOneSided`,
  `regrow_lowerOneSided`, `isREGROWEVar_lowerOneSided`.
-/

@[expose] public section

namespace Papers.arxiv_2601_11347

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### One-sided GRO reductions -/

section OneSidedGROReduction

private lemma eExpectation_coinBetLog_le_zero {a b μ₀ β : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hβ : β ∈ betInterval a b μ₀) (Q : ProbabilityMeasure (Set.Icc a b))
    (hnonpos : β * (probMean Q - μ₀) ≤ 0) :
    eExpectation Q (coinBetLog μ₀ β) ≤ eExpectation Q (coinBetLog μ₀ 0) := by
  have hEV : IsEVariable (coinBetEVar μ₀ β) (Q : Measure (Set.Icc a b)) :=
    ⟨integrable_coinBetEVar Q μ₀ β, Eventually.of_forall (coinBetEVar_nonneg hμ₀ hβ),
      by rw [integral_coinBetEVar_eq]; linarith⟩
  calc
    eExpectation Q (coinBetLog μ₀ β) = ePower Q (coinBetEVar μ₀ β) := rfl
    _ ≤ erealLog (∫ x, coinBetEVar μ₀ β x ∂(Q : Measure (Set.Icc a b))) :=
      ePower_le_log_integral_of_isEVariable Q hEV
    _ ≤ erealLog 1 := erealLog_mono hEV.integral_le_one
    _ = eExpectation Q (coinBetLog μ₀ 0) := by
      rw [show coinBetLog (a := a) (b := b) μ₀ 0 = fun _ ↦ 0 from funext (coinBetLog_zero μ₀),
        eExpectation_const, erealLog_one]

/-- For `μ₀ ∈ (a, b)` and any `Q : ProbabilityMeasure (Set.Icc a b)`, `gro (leMeanHyp a b μ₀) Q`
equals the supremum of `eExpectation Q (coinBetLog μ₀ β)` over `β ∈ posBetInterval a μ₀`. -/
theorem gro_leMeanHyp_eq_sSup {a b μ₀ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (Q : ProbabilityMeasure (Set.Icc a b)) :
    gro (leMeanHyp a b μ₀) Q =
      sSup { r : EReal | ∃ β ∈ posBetInterval a μ₀, r = eExpectation Q (coinBetLog μ₀ β) } := by
  rw [gro_eq_sSup_of_domination (𝒞 := { E | ∃ β ∈ posBetInterval a μ₀, E = coinBetEVar μ₀ β }) Q
    (fun _ ⟨β, hβ, hE⟩ ↦ hE ▸ coinBetEVar_isEVariableFor_leMean hμ₀ hβ)
    (fun E hE ↦ by obtain ⟨β, hβ, hle⟩ := cor_onesided hμ₀ hE
                   exact ⟨coinBetEVar μ₀ β, ⟨β, hβ, rfl⟩, hle⟩)]
  congr 1; ext r; simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, ⟨β, hβ, rfl⟩, hr⟩ ↦ ⟨β, hβ, hr⟩, fun ⟨β, hβ, hr⟩ ↦ ⟨_, ⟨β, hβ, rfl⟩, hr⟩⟩

/-- When `μ₀ ≤ probMean Q`, `gro (leMeanHyp a b μ₀) Q = gro (pointMeanHyp a b μ₀) Q`. -/
theorem gro_leMeanHyp_eq_gro_pointMeanHyp {a b μ₀ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    {Q : ProbabilityMeasure (Set.Icc a b)} (hQ : μ₀ ≤ probMean Q) :
    gro (leMeanHyp a b μ₀) Q = gro (pointMeanHyp a b μ₀) Q := by
  rw [gro_leMeanHyp_eq_sSup hμ₀ Q, gro_pointMeanHyp_eq_sSup hμ₀ Q]
  refine le_antisymm (sSup_le fun _ ⟨β, hβ, hr⟩ ↦ hr ▸
      le_sSup ⟨β, posBetInterval_subset_betInterval hμ₀.2 hβ, rfl⟩)
    (sSup_le fun _ ⟨β, hβ, hr⟩ ↦ hr ▸ ?_)
  rcases le_total 0 β with hβ0 | hβ0
  · exact le_sSup ⟨β, ⟨hβ0, (mem_betInterval_iff.mp hβ).2⟩, rfl⟩
  · exact (eExpectation_coinBetLog_le_zero hμ₀ hβ Q
      (mul_nonpos_of_nonpos_of_nonneg hβ0 (sub_nonneg.mpr hQ))).trans
      (le_sSup ⟨0, zero_mem_posBetInterval hμ₀.1, rfl⟩)

/-- For `μ₀ ∈ (a, b)` and any `Q : ProbabilityMeasure (Set.Icc a b)`, `gro (geMeanHyp a b μ₀) Q`
equals the supremum of `eExpectation Q (coinBetLog μ₀ β)` over `β ∈ negBetInterval b μ₀`. -/
theorem gro_geMeanHyp_eq_sSup {a b μ₀ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (Q : ProbabilityMeasure (Set.Icc a b)) :
    gro (geMeanHyp a b μ₀) Q =
      sSup { r : EReal | ∃ β ∈ negBetInterval b μ₀, r = eExpectation Q (coinBetLog μ₀ β) } := by
  rw [gro_eq_sSup_of_domination (𝒞 := { E | ∃ β ∈ negBetInterval b μ₀, E = coinBetEVar μ₀ β }) Q
    (fun _ ⟨β, hβ, hE⟩ ↦ hE ▸ coinBetEVar_isEVariableFor_geMean hμ₀ hβ)
    (fun E hE ↦ by obtain ⟨β, hβ, hle⟩ := cor_onesided_ge hμ₀ hE
                   exact ⟨coinBetEVar μ₀ β, ⟨β, hβ, rfl⟩, hle⟩)]
  congr 1; ext r; simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, ⟨β, hβ, rfl⟩, hr⟩ ↦ ⟨β, hβ, hr⟩, fun ⟨β, hβ, hr⟩ ↦ ⟨_, ⟨β, hβ, rfl⟩, hr⟩⟩

/-- When `probMean Q ≤ μ₀`, `gro (geMeanHyp a b μ₀) Q = gro (pointMeanHyp a b μ₀) Q`. -/
theorem gro_geMeanHyp_eq_gro_pointMeanHyp {a b μ₀ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    {Q : ProbabilityMeasure (Set.Icc a b)} (hQ : probMean Q ≤ μ₀) :
    gro (geMeanHyp a b μ₀) Q = gro (pointMeanHyp a b μ₀) Q := by
  rw [gro_geMeanHyp_eq_sSup hμ₀ Q, gro_pointMeanHyp_eq_sSup hμ₀ Q]
  refine le_antisymm (sSup_le fun _ ⟨β, hβ, hr⟩ ↦ hr ▸
      le_sSup ⟨β, negBetInterval_subset_betInterval hμ₀.1 hβ, rfl⟩)
    (sSup_le fun _ ⟨β, hβ, hr⟩ ↦ hr ▸ ?_)
  rcases le_total β 0 with hβ0 | hβ0
  · exact le_sSup ⟨β, ⟨(mem_betInterval_iff.mp hβ).1, hβ0⟩, rfl⟩
  · exact (eExpectation_coinBetLog_le_zero hμ₀ hβ Q
      (mul_nonpos_of_nonneg_of_nonpos hβ0 (sub_nonpos.mpr hQ))).trans
      (le_sSup ⟨0, zero_mem_negBetInterval hμ₀.2, rfl⟩)

end OneSidedGROReduction

/-! ### One-sided GROW optimal betting parameter and e-variable (Eq. 10) -/

section OneSidedGROW

/-- Optimal GROW betting parameter `α*_GW = (μ₁ - μ₀) / ((μ₀ - a)(b - μ₀))` (Eq. 10). -/
noncomputable def alphaStarGWOneSided (a b μ₀ μ₁ : ℝ) : ℝ :=
  (μ₁ - μ₀) / ((μ₀ - a) * (b - μ₀))

/-- Definitional expansion of `alphaStarGWOneSided`. -/
lemma alphaStarGWOneSided_def (a b μ₀ μ₁ : ℝ) :
    alphaStarGWOneSided a b μ₀ μ₁ = (μ₁ - μ₀) / ((μ₀ - a) * (b - μ₀)) := rfl

/-- For `μ₀, μ₁ ∈ (a, b)`, `alphaStarGWOneSided a b μ₀ μ₁` lies in `(alphaMin b μ₀, alphaMax a μ₀)`.
-/
theorem alphaStarGWOneSided_mem_Ioo {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) :
    alphaStarGWOneSided a b μ₀ μ₁ ∈ Set.Ioo (alphaMin b μ₀) (alphaMax a μ₀) := by
  have hden : 0 < (μ₀ - a) * (b - μ₀) := mul_pos (sub_pos.mpr hμ₀.1) (sub_pos.mpr hμ₀.2)
  refine ⟨?_, ?_⟩
  · rw [alphaMin_def, alphaStarGWOneSided_def, ← neg_sub b μ₀, inv_neg, ← one_div, ← neg_div,
      div_lt_div_iff₀ (sub_pos.mpr hμ₀.2) hden]; nlinarith [hμ₁.1, sub_pos.mpr hμ₀.2]
  · rw [alphaMax_def, alphaStarGWOneSided_def, ← one_div, div_lt_div_iff₀ hden (sub_pos.mpr hμ₀.1)]
    nlinarith [hμ₁.2, sub_pos.mpr hμ₀.1]

/-- For `μ₀, μ₁ ∈ (a, b)` with `μ₀ ≤ μ₁`, `alphaStarGWOneSided a b μ₀ μ₁ ∈ [0, alphaMax a μ₀)`. -/
theorem alphaStarGWOneSided_mem_Ico {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) (hμ : μ₀ ≤ μ₁) :
    alphaStarGWOneSided a b μ₀ μ₁ ∈ Set.Ico 0 (alphaMax a μ₀) :=
  ⟨div_nonneg (sub_nonneg.mpr hμ) (mul_pos (sub_pos.mpr hμ₀.1) (sub_pos.mpr hμ₀.2)).le,
    (alphaStarGWOneSided_mem_Ioo hμ₀ hμ₁).2⟩

/-- For `μ₀, μ₁ ∈ (a, b)` with `μ₀ ≤ μ₁`, `alphaStarGWOneSided a b μ₀ μ₁ ∈ posBetInterval a μ₀`. -/
theorem alphaStarGWOneSided_mem_posBetInterval {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) (hμ : μ₀ ≤ μ₁) :
    alphaStarGWOneSided a b μ₀ μ₁ ∈ posBetInterval a μ₀ :=
  Set.Ico_subset_Icc_self (alphaStarGWOneSided_mem_Ico hμ₀ hμ₁ hμ)

/-- For `μ₀, μ₁ ∈ (a, b)` with `μ₀ < μ₁`, `alphaStarGWOneSided a b μ₀ μ₁` is strictly positive. -/
theorem alphaStarGWOneSided_pos {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b) (hμ : μ₀ < μ₁) :
    0 < alphaStarGWOneSided a b μ₀ μ₁ :=
  div_pos (sub_pos.mpr hμ) (mul_pos (sub_pos.mpr hμ₀.1) (sub_pos.mpr hμ₀.2))

/-- Boundary evaluation of `alphaStarGWOneSided` at `μ₁ = μ₀`: when `a = 0`, `b = 1`, and
`μ₀ = μ₁ = 1 / 2`, `alphaStarGWOneSided 0 1 (1 / 2) (1 / 2) = 0`, so
`alphaStarGWOneSided 0 1 (1 / 2) (1 / 2) ∉ Set.Ioo 0 (alphaMax 0 (1 / 2))`, illustrating why
Theorem 1(b) (`\label{thm:master_thm}`) assumes strict separation `μ₁ > μ₀`. -/
theorem alphaStarGWOneSided_counterexample_eq_mean :
    (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ∧
      alphaStarGWOneSided 0 1 (1 / 2) (1 / 2) = 0 ∧
      alphaStarGWOneSided 0 1 (1 / 2) (1 / 2) ∉ Set.Ioo 0 (alphaMax 0 (1 / 2)) :=
  ⟨by norm_num, le_rfl, by simp [alphaStarGWOneSided_def], by simp [alphaStarGWOneSided_def]⟩

private noncomputable def envLogReal (a b μ₀ α μ : ℝ) : ℝ :=
  ((b - μ) / (b - a)) * Real.log (1 + α * (a - μ₀)) +
    ((μ - a) / (b - a)) * Real.log (1 + α * (b - μ₀))

private lemma erealCEnvelope_coinBetLog_eq_envLogReal {a b μ₀ α μ : ℝ}
    (hμ₀ : μ₀ ∈ Set.Ioo a b) (hα : α ∈ Set.Ioo (alphaMin b μ₀) (alphaMax a μ₀))
    (hμ : μ ∈ Set.Icc a b) :
    erealCEnvelope (coinBetLog μ₀ α) ⟨μ, hμ⟩ = (envLogReal a b μ₀ α μ : EReal) := by
  have hxa : 0 < 1 + α * (a - μ₀) := by
    simpa [coinBetEVar_left] using coinBetEVar_left_pos hμ₀ hα.2
  have hxb : 0 < 1 + α * (b - μ₀) := by
    simpa [coinBetEVar_right] using coinBetEVar_right_pos hμ₀ hα.1
  rw [erealCEnvelope_coinBetLog hμ₀ ⟨hα.1.le, hα.2.le⟩ ⟨μ, hμ⟩, coinBetLog_def, coinBetLog_def,
    coinBetEVar_left, coinBetEVar_right, erealLog_of_pos hxa, erealLog_of_pos hxb]
  dsimp only [envLogReal]; norm_cast

private lemma hasDerivAt_envLogReal {a b μ₀ α μ : ℝ} (hab : a < b)
    (ha : 0 < 1 + α * (a - μ₀)) (hb : 0 < 1 + α * (b - μ₀)) :
    HasDerivAt (fun t ↦ envLogReal a b μ₀ t μ)
      (((μ - μ₀) - α * (μ₀ - a) * (b - μ₀)) /
        ((1 + α * (a - μ₀)) * (1 + α * (b - μ₀)))) α := by
  have hlog_a : HasDerivAt (fun t ↦ Real.log (1 + t * (a - μ₀)))
      ((a - μ₀) / (1 + α * (a - μ₀))) α := by
    convert (Real.hasDerivAt_log ha.ne').comp α
      (((hasDerivAt_id α).mul_const (a - μ₀)).const_add 1) using 1 <;> [rfl; ring]
  have hlog_b : HasDerivAt (fun t ↦ Real.log (1 + t * (b - μ₀)))
      ((b - μ₀) / (1 + α * (b - μ₀))) α := by
    convert (Real.hasDerivAt_log hb.ne').comp α
      (((hasDerivAt_id α).mul_const (b - μ₀)).const_add 1) using 1 <;> [rfl; ring]
  dsimp only [envLogReal]
  convert (hlog_a.const_mul ((b - μ) / (b - a))).add
    (hlog_b.const_mul ((μ - a) / (b - a))) using 1
  field_simp [(sub_pos.mpr hab).ne', ha.ne', hb.ne']; ring

private lemma envLogReal_lt_alphaStarGW {a b μ₀ μ α : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ : μ ∈ Set.Ioo a b) (hα : α ∈ Set.Ioo (alphaMin b μ₀) (alphaMax a μ₀))
    (hne : α ≠ alphaStarGWOneSided a b μ₀ μ) :
    envLogReal a b μ₀ α μ < envLogReal a b μ₀ (alphaStarGWOneSided a b μ₀ μ) μ := by
  have hab : a < b := hμ₀.1.trans hμ₀.2
  have hden : 0 < (μ₀ - a) * (b - μ₀) := mul_pos (sub_pos.mpr hμ₀.1) (sub_pos.mpr hμ₀.2)
  set αs := alphaStarGWOneSided a b μ₀ μ
  have hαs := alphaStarGWOneSided_mem_Ioo hμ₀ hμ
  have mvt : ∀ {x y : ℝ}, x ∈ Set.Ioo (alphaMin b μ₀) (alphaMax a μ₀) →
      y ∈ Set.Ioo (alphaMin b μ₀) (alphaMax a μ₀) → x < y →
      ∃ c ∈ Set.Ioo x y, envLogReal a b μ₀ y μ - envLogReal a b μ₀ x μ =
        (y - x) * (((μ - μ₀) - c * (μ₀ - a) * (b - μ₀)) /
          ((1 + c * (a - μ₀)) * (1 + c * (b - μ₀)))) := by
    intro x y hx hy hxy
    have hsub := Set.Icc_subset_Ioo hx.1 hy.2
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ envLogReal a b μ₀ s μ) _ hxy
      (fun t ht ↦ (hasDerivAt_envLogReal hab (coinBetEVar_left_pos hμ₀ (hsub ht).2)
        (coinBetEVar_right_pos hμ₀ (hsub ht).1)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hasDerivAt_envLogReal hab
        (coinBetEVar_left_pos hμ₀ (hsub (Set.Ioo_subset_Icc_self ht)).2)
        (coinBetEVar_right_pos hμ₀ (hsub (Set.Ioo_subset_Icc_self ht)).1))
    exact ⟨c, hc, ((div_eq_iff (sub_ne_zero.mpr hxy.ne')).mp hslope.symm).trans (mul_comm _ _)⟩
  rcases hne.lt_or_gt with hlt | hgt
  · obtain ⟨c, hc, heq⟩ := mvt hα hαs hlt
    have hsub := Set.Icc_subset_Ioo hα.1 hαs.2
    have h1 : c * ((μ₀ - a) * (b - μ₀)) < μ - μ₀ := by
      have := mul_lt_mul_of_pos_right hc.2 hden
      rwa [alphaStarGWOneSided_def, div_mul_cancel₀ _ hden.ne'] at this
    have hnum_pos : 0 < (μ - μ₀) - c * (μ₀ - a) * (b - μ₀) := by rw [mul_assoc]; linarith
    have hpos := mul_pos (sub_pos.mpr hlt) (div_pos hnum_pos
      (mul_pos (coinBetEVar_left_pos hμ₀ (hsub (Set.Ioo_subset_Icc_self hc)).2)
        (coinBetEVar_right_pos hμ₀ (hsub (Set.Ioo_subset_Icc_self hc)).1)))
    rw [coinBetEVar_left, coinBetEVar_right] at hpos; linarith
  · obtain ⟨c, hc, heq⟩ := mvt hαs hα hgt
    have hsub := Set.Icc_subset_Ioo hαs.1 hα.2
    have h1 : μ - μ₀ < c * ((μ₀ - a) * (b - μ₀)) := by
      have := mul_lt_mul_of_pos_right hc.1 hden
      rwa [alphaStarGWOneSided_def, div_mul_cancel₀ _ hden.ne'] at this
    have hnum_neg : (μ - μ₀) - c * (μ₀ - a) * (b - μ₀) < 0 := by rw [mul_assoc]; linarith
    have hneg := mul_neg_of_pos_of_neg (sub_pos.mpr hgt)
      (div_neg_of_neg_of_pos hnum_neg
        (mul_pos (coinBetEVar_left_pos hμ₀ (hsub (Set.Ioo_subset_Icc_self hc)).2)
          (coinBetEVar_right_pos hμ₀ (hsub (Set.Ioo_subset_Icc_self hc)).1)))
    rw [coinBetEVar_left, coinBetEVar_right] at hneg; linarith

private lemma erealCEnvelope_coinBetLog_lt_alphaStarGW {a b μ₀ μ α : ℝ}
    (hμ₀ : μ₀ ∈ Set.Ioo a b) (hμ : μ ∈ Set.Ioo a b) (hα : α ∈ betInterval a b μ₀)
    (hne : α ≠ alphaStarGWOneSided a b μ₀ μ) :
    erealCEnvelope (coinBetLog μ₀ α) ⟨μ, Set.Ioo_subset_Icc_self hμ⟩ <
      erealCEnvelope (coinBetLog μ₀ (alphaStarGWOneSided a b μ₀ μ))
        ⟨μ, Set.Ioo_subset_Icc_self hμ⟩ := by
  have hab : a < b := hμ₀.1.trans hμ₀.2
  rw [erealCEnvelope_coinBetLog_eq_envLogReal hμ₀ (alphaStarGWOneSided_mem_Ioo hμ₀ hμ)
    (Set.Ioo_subset_Icc_self hμ)]
  rcases (mem_betInterval_iff.mp hα).1.eq_or_lt with hmin | hgt
  · rw [erealCEnvelope_coinBetLog hμ₀ hα ⟨μ, Set.Ioo_subset_Icc_self hμ⟩, coinBetLog_def,
      coinBetLog_def, ← hmin, coinBetEVar_alphaMin_right hμ₀, erealLog_zero,
      EReal.coe_mul_bot_of_pos (div_pos (sub_pos.mpr hμ.1) (sub_pos.mpr hab)), EReal.add_bot]
    exact EReal.bot_lt_coe _
  rcases (mem_betInterval_iff.mp hα).2.eq_or_lt with hmax | hlt
  · rw [erealCEnvelope_coinBetLog hμ₀ hα ⟨μ, Set.Ioo_subset_Icc_self hμ⟩, coinBetLog_def,
      coinBetLog_def, hmax, coinBetEVar_alphaMax_left hμ₀, erealLog_zero,
      EReal.coe_mul_bot_of_pos (div_pos (sub_pos.mpr hμ.2) (sub_pos.mpr hab)), EReal.bot_add]
    exact EReal.bot_lt_coe _
  rw [erealCEnvelope_coinBetLog_eq_envLogReal hμ₀ ⟨hgt, hlt⟩ (Set.Ioo_subset_Icc_self hμ),
    EReal.coe_lt_coe_iff]
  exact envLogReal_lt_alphaStarGW hμ₀ hμ ⟨hgt, hlt⟩ hne

private lemma le_of_right_seq_le {μ₁ b : ℝ} (hμ₁ : μ₁ < b) {f : ℝ → ℝ} (hf : Continuous f)
    {S : EReal} (hS : ∀ μ ∈ Set.Ioo μ₁ b, S ≤ (f μ : EReal)) : S ≤ (f μ₁ : EReal) := by
  by_cases hbot : S = ⊥
  · rw [hbot]; exact bot_le
  have htop : S ≠ ⊤ :=
    ((hS ((μ₁ + b) / 2) ⟨by linarith, by linarith⟩).trans_lt (EReal.coe_lt_top _)).ne
  lift S to ℝ using ⟨htop, hbot⟩ with s₀ hs₀
  rw [EReal.coe_le_coe_iff]
  have h0 : Tendsto (fun n : ℕ ↦ (b - μ₁) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine ge_of_tendsto (hf.continuousAt.tendsto.comp (by simpa using tendsto_const_nhds.add h0))
    (Eventually.of_forall fun n ↦ ?_)
  exact EReal.coe_le_coe_iff.mp (hS (μ₁ + (b - μ₁) / ((n : ℝ) + 2))
    ⟨by linarith [div_pos (sub_pos.mpr hμ₁) (by positivity : (0 : ℝ) < (n : ℝ) + 2)],
    by have : (b - μ₁) / ((n : ℝ) + 2) < b - μ₁ :=
        div_lt_self (sub_pos.mpr hμ₁) (by linarith [Nat.cast_nonneg (α := ℝ) n]); linarith⟩)

/-- Worst-case e-power over `gtMeanHyp a b μ₁` for `α ∈ posBetInterval a μ₀` equals
`erealCEnvelope (coinBetLog μ₀ α) ⟨μ₁, ...⟩`. -/
theorem sInf_gtMeanHyp_ePower_coinBetEVar {a b μ₀ μ₁ α : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) (hα : α ∈ posBetInterval a μ₀) :
    sInf { s : EReal | ∃ Q ∈ gtMeanHyp a b μ₁, s = ePower Q (coinBetEVar μ₀ α) } =
      erealCEnvelope (coinBetLog μ₀ α) ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ := by
  have hab : a < b := hμ₀.1.trans hμ₀.2
  have hmon : Monotone (erealCEnvelope (coinBetLog (a := a) (b := b) μ₀ α)) :=
    Monotone.erealCEnvelope fun x y hxy ↦ erealLog_mono (by
      rw [coinBetEVar_def, coinBetEVar_def]
      nlinarith [(mem_posBetInterval_iff.mp hα).1, Subtype.coe_le_coe.mpr hxy])
  refine le_antisymm ?_ (le_sInf fun _ ⟨Q, hQ, hr⟩ ↦ hr ▸
    (hmon (Subtype.mk_le_mk.mpr (mem_gtMeanHyp_iff.mp hQ).le)).trans
      (erealCEnvelope_le_eExpectation (coinBetLog μ₀ α) ⟨probMean Q, probMean_mem_Icc Q⟩ rfl))
  have mk_tp : ∀ μ (hμ : μ ∈ Set.Ioo μ₁ b), ∃ Q ∈ gtMeanHyp a b μ₁,
      ePower Q (coinBetEVar μ₀ α) = erealCEnvelope (coinBetLog μ₀ α)
        ⟨μ, ⟨hμ₁.1.le.trans hμ.1.le, hμ.2.le⟩⟩ := by
    intro μ hμ
    have hμ_icc : μ ∈ Set.Icc a b := ⟨hμ₁.1.le.trans hμ.1.le, hμ.2.le⟩
    have hw : (b - μ) / (b - a) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hμ_icc.2) (sub_pos.mpr hab).le,
        (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_left hμ_icc.1 b)⟩
    refine ⟨twoPointIcc ((b - μ) / (b - a)) hw ⟨a, left_mem_Icc.mpr hab.le⟩
      ⟨b, right_mem_Icc.mpr hab.le⟩, ?_, ?_⟩
    · rw [mem_gtMeanHyp_iff, probMean_twoPointIcc]
      change (b - μ) / (b - a) * a + (1 - (b - μ) / (b - a)) * b > μ₁
      have heq : (b - μ) / (b - a) * a + (1 - (b - μ) / (b - a)) * b = μ := by
        field_simp [(sub_pos.mpr hab).ne']; ring
      linarith [hμ.1]
    · rw [ePower_twoPointIcc,
        erealCEnvelope_coinBetLog hμ₀ (posBetInterval_subset_betInterval hμ₀.2 hα) ⟨μ, hμ_icc⟩,
        coinBetLog_def, coinBetLog_def,
        show 1 - (b - μ) / (b - a) = (μ - a) / (b - a) by
          field_simp [(sub_pos.mpr hab).ne']; ring]
  rcases (mem_posBetInterval_iff.mp hα).2.eq_or_lt with hmax | hlt
  · obtain ⟨Q', hQ', hpow⟩ := mk_tp ((μ₁ + b) / 2) ⟨by linarith [hμ₁.2], by linarith [hμ₁.2]⟩
    rw [erealCEnvelope_coinBetLog hμ₀ (posBetInterval_subset_betInterval hμ₀.2 hα) _,
      coinBetLog_def, coinBetLog_def, hmax, coinBetEVar_alphaMax_left hμ₀, erealLog_zero,
      EReal.coe_mul_bot_of_pos (div_pos (by linarith [hμ₁.2]) (sub_pos.mpr hab)),
      EReal.bot_add] at hpow
    exact (sInf_le (s := { s : EReal | ∃ Q ∈ gtMeanHyp a b μ₁,
      s = ePower Q (coinBetEVar μ₀ α) }) ⟨Q', hQ', rfl⟩).trans (by rw [hmax, hpow]; exact bot_le)
  · have hα_ioo : α ∈ Set.Ioo (alphaMin b μ₀) (alphaMax a μ₀) :=
      ⟨(alphaMin_neg hμ₀.2).trans_le (mem_posBetInterval_iff.mp hα).1, hlt⟩
    rw [erealCEnvelope_coinBetLog_eq_envLogReal hμ₀ hα_ioo (Set.Ioo_subset_Icc_self hμ₁)]
    refine le_of_right_seq_le hμ₁.2
      (show Continuous (fun μ ↦ (b - μ) / (b - a) * Real.log (1 + α * (a - μ₀)) +
        (μ - a) / (b - a) * Real.log (1 + α * (b - μ₀))) by fun_prop) fun μ hμ ↦ ?_
    obtain ⟨Q, hQ, hpow⟩ := mk_tp μ hμ
    rw [erealCEnvelope_coinBetLog_eq_envLogReal hμ₀ hα_ioo
      (Set.Ioo_subset_Icc_self (Set.Ioo_subset_Ioo_left hμ₁.1.le hμ))] at hpow
    exact (sInf_le (s := { s : EReal | ∃ Q ∈ gtMeanHyp a b μ₁, s = ePower Q (coinBetEVar μ₀ α) })
      ⟨Q, hQ, rfl⟩).trans_eq hpow

/-- **Theorem 1(b) (GROW value for one-sided mean testing)**: for `μ₀, μ₁ ∈ (a, b)` with
`μ₀ ≤ μ₁`, `grow (leMeanHyp a b μ₀) (gtMeanHyp a b μ₁)` equals
`erealCEnvelope (coinBetLog μ₀ (alphaStarGWOneSided a b μ₀ μ₁)) ⟨μ₁, ...⟩`. -/
theorem grow_oneSided {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b) (hμ₁ : μ₁ ∈ Set.Ioo a b)
    (hμ : μ₀ ≤ μ₁) :
    grow (leMeanHyp a b μ₀) (gtMeanHyp a b μ₁) =
      erealCEnvelope (coinBetLog μ₀ (alphaStarGWOneSided a b μ₀ μ₁))
        ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ := by
  let 𝒞 : Set (Set.Icc a b → ℝ) := { E | ∃ α ∈ posBetInterval a μ₀, E = coinBetEVar μ₀ α }
  rw [grow_eq_sSup_of_domination (𝒞 := 𝒞)
    (fun _ ⟨α, hα, hE⟩ ↦ hE ▸ coinBetEVar_isEVariableFor_leMean hμ₀ hα)
    (fun E hE ↦ by obtain ⟨α, hα, hle⟩ := cor_onesided hμ₀ hE
                   exact ⟨coinBetEVar μ₀ α, ⟨α, hα, rfl⟩, hle⟩)]
  refine le_antisymm (sSup_le ?_) ?_
  · rintro _ ⟨_, ⟨α, hα, rfl⟩, rfl⟩
    rw [sInf_gtMeanHyp_ePower_coinBetEVar hμ₀ hμ₁ hα]
    by_cases heq : α = alphaStarGWOneSided a b μ₀ μ₁
    · rw [heq]
    · exact (erealCEnvelope_coinBetLog_lt_alphaStarGW hμ₀ hμ₁
        (posBetInterval_subset_betInterval hμ₀.2 hα) heq).le
  · rw [← sInf_gtMeanHyp_ePower_coinBetEVar hμ₀ hμ₁
      (alphaStarGWOneSided_mem_posBetInterval hμ₀ hμ₁ hμ)]
    exact le_sSup ⟨coinBetEVar μ₀ (alphaStarGWOneSided a b μ₀ μ₁),
      ⟨alphaStarGWOneSided a b μ₀ μ₁, alphaStarGWOneSided_mem_posBetInterval hμ₀ hμ₁ hμ, rfl⟩, rfl⟩

/-- When `μ₀ < μ₁`, `grow (leMeanHyp a b μ₀) (gtMeanHyp a b μ₁)` is strictly positive. -/
theorem grow_oneSided_pos {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b) (hμ₁ : μ₁ ∈ Set.Ioo a b)
    (hμ : μ₀ < μ₁) :
    0 < grow (leMeanHyp a b μ₀) (gtMeanHyp a b μ₁) := by
  rw [grow_oneSided hμ₀ hμ₁ hμ.le]
  have h0 : (0 : EReal) = erealCEnvelope (coinBetLog μ₀ 0) ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ := by
    rw [show coinBetLog (a := a) (b := b) μ₀ 0 = fun _ ↦ 0 from funext (coinBetLog_zero μ₀),
      erealCEnvelope_eq_self_of_supporting (fun _ _ ↦ ⟨0, fun _ ↦ by simp⟩)]
  rw [h0]
  exact erealCEnvelope_coinBetLog_lt_alphaStarGW hμ₀ hμ₁ (zero_mem_betInterval hμ₀)
    (alphaStarGWOneSided_pos hμ₀ hμ).ne

/-- **Theorem 1(b) (GROW e-variable for one-sided mean testing)**:
`coinBetEVar μ₀ (alphaStarGWOneSided a b μ₀ μ₁)` is a GROW e-variable for `leMeanHyp a b μ₀`
against `gtMeanHyp a b μ₁`. -/
theorem isGROWEVar_oneSided {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b) (hμ₁ : μ₁ ∈ Set.Ioo a b)
    (hμ : μ₀ ≤ μ₁) :
    IsGROWEVar (leMeanHyp a b μ₀) (gtMeanHyp a b μ₁)
      (coinBetEVar μ₀ (alphaStarGWOneSided a b μ₀ μ₁)) :=
  ⟨coinBetEVar_isEVariableFor_leMean hμ₀ (alphaStarGWOneSided_mem_posBetInterval hμ₀ hμ₁ hμ),
    (sInf_gtMeanHyp_ePower_coinBetEVar hμ₀ hμ₁
      (alphaStarGWOneSided_mem_posBetInterval hμ₀ hμ₁ hμ)).trans
      (grow_oneSided hμ₀ hμ₁ hμ).symm⟩

/-- Uniqueness of the GROW betting parameter among `posBetInterval a μ₀`. -/
theorem eq_alphaStarGWOneSided_of_isGROWEVar {a b μ₀ μ₁ α : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) (hμ : μ₀ ≤ μ₁) (hα : α ∈ posBetInterval a μ₀)
    (hGROW : IsGROWEVar (leMeanHyp a b μ₀) (gtMeanHyp a b μ₁) (coinBetEVar μ₀ α)) :
    α = alphaStarGWOneSided a b μ₀ μ₁ := by
  by_contra hne
  have heq := hGROW.2
  rw [sInf_gtMeanHyp_ePower_coinBetEVar hμ₀ hμ₁ hα, grow_oneSided hμ₀ hμ₁ hμ] at heq
  exact (erealCEnvelope_coinBetLog_lt_alphaStarGW hμ₀ hμ₁
    (posBetInterval_subset_betInterval hμ₀.2 hα) hne).ne heq

end OneSidedGROW

/-! ### One-sided REGROW closed-form parameter and optimality (Eqs. 11--12) -/

section OneSidedREGROW

/-- Closed-form REGROW betting parameter `α''_RGW` for one-sided mean testing (Eq. 12). -/
noncomputable def alphaStarRGWOneSided (a b μ₀ μ₁ : ℝ) : ℝ :=
  let r := ((μ₁ - a) / (b - a)) ^ ((μ₁ - a) / (b - μ₁))
  ((b - μ₀) - ((μ₀ - a) * (b - μ₁) / (b - a)) * r) /
    ((μ₀ - a) * (b - μ₀) * (1 + ((b - μ₁) / (b - a)) * r))

/-- Definitional expansion of `alphaStarRGWOneSided`. -/
lemma alphaStarRGWOneSided_def (a b μ₀ μ₁ : ℝ) :
    alphaStarRGWOneSided a b μ₀ μ₁ =
      let r := ((μ₁ - a) / (b - a)) ^ ((μ₁ - a) / (b - μ₁))
      ((b - μ₀) - ((μ₀ - a) * (b - μ₁) / (b - a)) * r) /
        ((μ₀ - a) * (b - μ₀) * (1 + ((b - μ₁) / (b - a)) * r)) := rfl

/-- For `μ₀, μ₁ ∈ (a, b)` with `μ₀ ≤ μ₁`, `alphaStarRGWOneSided a b μ₀ μ₁` lies strictly between
`alphaStarGWOneSided a b μ₀ μ₁` and `alphaMax a μ₀`. -/
theorem alphaStarRGWOneSided_mem_Ioo {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) :
    alphaStarRGWOneSided a b μ₀ μ₁ ∈
      Set.Ioo (alphaStarGWOneSided a b μ₀ μ₁) (alphaMax a μ₀) := by
  have hab : a < b := hμ₀.1.trans hμ₀.2
  have hba : 0 < b - a := sub_pos.mpr hab
  have hμ₀a : 0 < μ₀ - a := sub_pos.mpr hμ₀.1
  have hbμ₀ : 0 < b - μ₀ := sub_pos.mpr hμ₀.2
  have hbμ₁ : 0 < b - μ₁ := sub_pos.mpr hμ₁.2
  set q : ℝ := (μ₁ - a) / (b - a)
  have hq_pos : 0 < q := div_pos (sub_pos.mpr hμ₁.1) hba
  have hq_lt1 : q < 1 := (div_lt_one hba).mpr (sub_lt_sub_right hμ₁.2 a)
  set r : ℝ := q ^ ((μ₁ - a) / (b - μ₁))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hq_pos _
  set k : ℝ := ((b - μ₁) / (b - a)) * r
  have hk_pos : 0 < k := mul_pos (div_pos hbμ₁ hba) hr_pos
  have hden : 0 < (μ₀ - a) * (b - μ₀) * (1 + k) := mul_pos (mul_pos hμ₀a hbμ₀) (by linarith)
  rw [show alphaStarRGWOneSided a b μ₀ μ₁ =
    ((b - μ₀) - (μ₀ - a) * k) / ((μ₀ - a) * (b - μ₀) * (1 + k)) by
      rw [alphaStarRGWOneSided_def]; dsimp only [k, r, q]; ring]
  refine ⟨?_, ?_⟩
  · rw [alphaStarGWOneSided_def, div_lt_div_iff₀ (mul_pos hμ₀a hbμ₀) hden]
    have hqr_lt1 : q * r < 1 := by
      have hexp : 1 + (μ₁ - a) / (b - μ₁) = (b - a) / (b - μ₁) := by field_simp [hbμ₁.ne']; ring
      have hpow : q * r = q ^ ((b - a) / (b - μ₁)) := by
        dsimp only [r]; rw [← Real.rpow_one_add' hq_pos.le (by rw [hexp]; positivity), hexp]
      rw [hpow]; exact Real.rpow_lt_one hq_pos.le hq_lt1 (div_pos hba hbμ₁)
    have hnum_lt : (μ₁ - a) * k < b - μ₁ := by
      rw [show (μ₁ - a) * k = (b - μ₁) * (q * r) by dsimp only [k, q]; ring]; nlinarith
    nlinarith [mul_pos hμ₀a hbμ₀]
  · rw [alphaMax_def, ← one_div, div_lt_div_iff₀ hden hμ₀a]; nlinarith [mul_pos hμ₀a hba]

/-- `alphaStarRGWOneSided a b μ₀ μ₁` is strictly positive whenever `μ₀, μ₁ ∈ (a, b)` and
`μ₀ ≤ μ₁`. -/
theorem alphaStarRGWOneSided_pos {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) (hμ : μ₀ ≤ μ₁) :
    0 < alphaStarRGWOneSided a b μ₀ μ₁ :=
  (alphaStarGWOneSided_mem_Ico hμ₀ hμ₁ hμ).1.trans_lt (alphaStarRGWOneSided_mem_Ioo hμ₀ hμ₁).1

private lemma coinBetLogRatio_right_eq_real {a b μ₀ α : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hα : alphaMin b μ₀ < α) :
    coinBetLogRatio μ₀ α (alphaMax a μ₀) ⟨b, right_mem_Icc.mpr (hμ₀.1.trans hμ₀.2).le⟩ =
      (Real.log (((μ₀ - a) * (1 + α * (b - μ₀))) / (b - a)) : EReal) := by
  have hab : a < b := hμ₀.1.trans hμ₀.2
  rw [coinBetLogRatio_def, erealLogRatio_of_pos (coinBetEVar_right_pos hμ₀ hα)
    (coinBetEVar_right_pos hμ₀ (alphaMin_lt_alphaMax hμ₀)), EReal.coe_eq_coe_iff]
  congr 1; rw [coinBetEVar_right, coinBetEVar_right, alphaMax_def]
  field_simp [(sub_pos.mpr hμ₀.1).ne', (sub_pos.mpr hab).ne']; ring

private lemma coinBetLinearInterp_eq_sub_envLogReal {a b μ₀ α β μ : ℝ}
    (hμ₀ : μ₀ ∈ Set.Ioo a b) (hα : α ∈ Set.Ioo (alphaMin b μ₀) (alphaMax a μ₀))
    (hβ : β ∈ Set.Ioo (alphaMin b μ₀) (alphaMax a μ₀)) (hμ : μ ∈ Set.Icc a b) :
    coinBetLinearInterp μ₀ α β ⟨μ, hμ⟩ =
      ((envLogReal a b μ₀ α μ - envLogReal a b μ₀ β μ : ℝ) : EReal) := by
  have hxa_α : 0 < 1 + α * (a - μ₀) := by
    simpa [coinBetEVar_left] using coinBetEVar_left_pos hμ₀ hα.2
  have hxb_α : 0 < 1 + α * (b - μ₀) := by
    simpa [coinBetEVar_right] using coinBetEVar_right_pos hμ₀ hα.1
  have hxa_β : 0 < 1 + β * (a - μ₀) := by
    simpa [coinBetEVar_left] using coinBetEVar_left_pos hμ₀ hβ.2
  have hxb_β : 0 < 1 + β * (b - μ₀) := by
    simpa [coinBetEVar_right] using coinBetEVar_right_pos hμ₀ hβ.1
  rw [coinBetLinearInterp_def, coinBetLogRatio_def, coinBetLogRatio_def,
    coinBetEVar_left, coinBetEVar_left, coinBetEVar_right, coinBetEVar_right,
    erealLogRatio_of_pos hxa_α hxa_β, erealLogRatio_of_pos hxb_α hxb_β]
  dsimp only [envLogReal]; norm_cast
  rw [Real.log_div hxa_α.ne' hxa_β.ne', Real.log_div hxb_α.ne' hxb_β.ne']; ring

private lemma alphaStarRGWOneSided_real_eq {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) :
    Real.log (((μ₀ - a) * (1 + alphaStarRGWOneSided a b μ₀ μ₁ * (b - μ₀))) / (b - a)) =
      envLogReal a b μ₀ (alphaStarRGWOneSided a b μ₀ μ₁) μ₁ -
        envLogReal a b μ₀ (alphaStarGWOneSided a b μ₀ μ₁) μ₁ := by
  have hab : a < b := hμ₀.1.trans hμ₀.2
  have hba : 0 < b - a := sub_pos.mpr hab
  have hμ₀a : 0 < μ₀ - a := sub_pos.mpr hμ₀.1
  have hbμ₀ : 0 < b - μ₀ := sub_pos.mpr hμ₀.2
  have hμ₁a : 0 < μ₁ - a := sub_pos.mpr hμ₁.1
  have hbμ₁ : 0 < b - μ₁ := sub_pos.mpr hμ₁.2
  set q : ℝ := (μ₁ - a) / (b - a)
  have hq_pos : 0 < q := div_pos hμ₁a hba
  set r : ℝ := q ^ ((μ₁ - a) / (b - μ₁))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hq_pos _
  set k : ℝ := ((b - μ₁) / (b - a)) * r
  have hk_pos : 0 < k := mul_pos (div_pos hbμ₁ hba) hr_pos
  have h1k : 0 < 1 + k := by linarith
  set α' := alphaStarRGWOneSided a b μ₀ μ₁
  have hα'_eq : α' = ((b - μ₀) - (μ₀ - a) * k) / ((μ₀ - a) * (b - μ₀) * (1 + k)) := by
    dsimp only [α']; rw [alphaStarRGWOneSided_def]; dsimp only [k, r, q]; ring
  dsimp only [envLogReal]
  rw [show 1 + α' * (a - μ₀) = ((b - a) * k) / ((b - μ₀) * (1 + k)) by
      rw [hα'_eq]; field_simp [hμ₀a.ne', hbμ₀.ne', h1k.ne']; ring,
    show 1 + α' * (b - μ₀) = (b - a) / ((μ₀ - a) * (1 + k)) by
      rw [hα'_eq]; field_simp [hμ₀a.ne', hbμ₀.ne', h1k.ne']; ring,
    show 1 + alphaStarGWOneSided a b μ₀ μ₁ * (a - μ₀) = (b - μ₁) / (b - μ₀) by
      rw [alphaStarGWOneSided_def]; field_simp [hμ₀a.ne', hbμ₀.ne']; ring,
    show 1 + alphaStarGWOneSided a b μ₀ μ₁ * (b - μ₀) = (μ₁ - a) / (μ₀ - a) by
      rw [alphaStarGWOneSided_def]; field_simp [hμ₀a.ne', hbμ₀.ne']; ring,
    show ((μ₀ - a) * ((b - a) / ((μ₀ - a) * (1 + k)))) / (b - a) = 1 / (1 + k) by
      field_simp [hμ₀a.ne', hba.ne', h1k.ne'],
    Real.log_div zero_lt_one.ne' h1k.ne', Real.log_one,
    Real.log_div (mul_pos hba hk_pos).ne' (mul_pos hbμ₀ h1k).ne',
    Real.log_mul hba.ne' hk_pos.ne', Real.log_mul hbμ₀.ne' h1k.ne',
    Real.log_div hba.ne' (mul_pos hμ₀a h1k).ne', Real.log_mul hμ₀a.ne' h1k.ne',
    Real.log_div hbμ₁.ne' hbμ₀.ne', Real.log_div hμ₁a.ne' hμ₀a.ne',
    show Real.log k = Real.log (b - μ₁) - Real.log (b - a) + Real.log r by
      dsimp only [k]; rw [Real.log_mul (div_pos hbμ₁ hba).ne' hr_pos.ne',
        Real.log_div hbμ₁.ne' hba.ne'],
    show Real.log r = ((μ₁ - a) / (b - μ₁)) * (Real.log (μ₁ - a) - Real.log (b - a)) by
      dsimp only [r, q]; rw [Real.log_rpow hq_pos, Real.log_div hμ₁a.ne' hba.ne']]
  field_simp [hba.ne', hbμ₁.ne']; ring

private lemma strictMonoOn_diff_right_interp {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) :
    StrictMonoOn
      (fun α ↦ Real.log (((μ₀ - a) * (1 + α * (b - μ₀))) / (b - a)) -
        (envLogReal a b μ₀ α μ₁ - envLogReal a b μ₀ (alphaStarGWOneSided a b μ₀ μ₁) μ₁))
      (Set.Ioo (alphaMin b μ₀) (alphaMax a μ₀)) := by
  have hab : a < b := hμ₀.1.trans hμ₀.2
  have hμ₀a : 0 < μ₀ - a := sub_pos.mpr hμ₀.1
  have hba : 0 < b - a := sub_pos.mpr hab
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun α hα ↦ ?_) (fun α hα ↦ ?_)
  · have hb : 0 < 1 + α * (b - μ₀) := by
      simpa [coinBetEVar_right] using coinBetEVar_right_pos hμ₀ hα.1
    exact ((ContinuousAt.log (by fun_prop) (by positivity)).sub
      ((hasDerivAt_envLogReal hab (coinBetEVar_left_pos hμ₀ hα.2) hb).continuousAt.sub
        continuousAt_const)).continuousWithinAt
  · rw [interior_Ioo] at hα
    have ha : 0 < 1 + α * (a - μ₀) := by
      simpa [coinBetEVar_left] using coinBetEVar_left_pos hμ₀ hα.2
    have hb : 0 < 1 + α * (b - μ₀) := by
      simpa [coinBetEVar_right] using coinBetEVar_right_pos hμ₀ hα.1
    have hpos : 0 < ((μ₀ - a) * (1 + α * (b - μ₀))) / (b - a) := by positivity
    have h1 : HasDerivAt (fun t ↦ Real.log (((μ₀ - a) * (1 + t * (b - μ₀))) / (b - a)))
        ((((μ₀ - a) * (b - μ₀)) / (b - a)) / (((μ₀ - a) * (1 + α * (b - μ₀))) / (b - a))) α := by
      convert (Real.hasDerivAt_log hpos.ne').comp α
        ((((hasDerivAt_id α).mul_const (b - μ₀)).const_add 1).const_mul (μ₀ - a) |>.div_const _)
        using 1
      · ext x; rfl
      · field_simp [hμ₀a.ne', hba.ne', hb.ne']
    have hd :
        deriv (fun t ↦ Real.log (((μ₀ - a) * (1 + t * (b - μ₀))) / (b - a)) -
          (envLogReal a b μ₀ t μ₁ - envLogReal a b μ₀ (alphaStarGWOneSided a b μ₀ μ₁) μ₁)) α =
        _ :=
      (h1.sub ((hasDerivAt_envLogReal (μ := μ₁) hab ha hb).sub_const
        (envLogReal a b μ₀ (alphaStarGWOneSided a b μ₀ μ₁) μ₁))).deriv
    rw [hd,
      show (((μ₀ - a) * (b - μ₀)) / (b - a)) /
          (((μ₀ - a) * (1 + α * (b - μ₀))) / (b - a)) -
        (((μ₁ - μ₀) - α * (μ₀ - a) * (b - μ₀)) /
          ((1 + α * (a - μ₀)) * (1 + α * (b - μ₀)))) =
        (b - μ₁) / ((1 + α * (a - μ₀)) * (1 + α * (b - μ₀))) by
          field_simp [hμ₀a.ne', hba.ne', ha.ne', hb.ne']; ring]
    exact div_pos (sub_pos.mpr hμ₁.2) (mul_pos ha hb)

/-- **Characterization and uniqueness of `alphaStarRGWOneSided`**: for
`α ∈ (alphaMin b μ₀, alphaMax a μ₀)`, `F_{α, α_max}(b) = G_{α, α*_GW}(μ₁)` holds iff
`α = alphaStarRGWOneSided a b μ₀ μ₁` (Section 3, Remark 1). -/
theorem coinBetLogRatio_right_eq_coinBetLinearInterp_iff {a b μ₀ μ₁ α : ℝ}
    (hμ₀ : μ₀ ∈ Set.Ioo a b) (hμ₁ : μ₁ ∈ Set.Ioo a b)
    (hα : α ∈ Set.Ioo (alphaMin b μ₀) (alphaMax a μ₀)) :
    coinBetLogRatio μ₀ α (alphaMax a μ₀) ⟨b, right_mem_Icc.mpr (hμ₀.1.trans hμ₀.2).le⟩ =
      coinBetLinearInterp μ₀ α (alphaStarGWOneSided a b μ₀ μ₁)
        ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ ↔
      α = alphaStarRGWOneSided a b μ₀ μ₁ := by
  have hα' : alphaStarRGWOneSided a b μ₀ μ₁ ∈ Set.Ioo (alphaMin b μ₀) (alphaMax a μ₀) :=
    ⟨(alphaStarGWOneSided_mem_Ioo hμ₀ hμ₁).1.trans (alphaStarRGWOneSided_mem_Ioo hμ₀ hμ₁).1,
      (alphaStarRGWOneSided_mem_Ioo hμ₀ hμ₁).2⟩
  rw [coinBetLogRatio_right_eq_real hμ₀ hα.1,
    coinBetLinearInterp_eq_sub_envLogReal hμ₀ hα (alphaStarGWOneSided_mem_Ioo hμ₀ hμ₁)
      (Set.Ioo_subset_Icc_self hμ₁), EReal.coe_eq_coe_iff, ← sub_eq_zero]
  have hzero := sub_eq_zero.mpr (alphaStarRGWOneSided_real_eq hμ₀ hμ₁)
  refine ⟨fun h ↦ (strictMonoOn_diff_right_interp hμ₀ hμ₁).injOn hα hα' (h.trans hzero.symm),
    fun h ↦ h ▸ hzero⟩

/-- `alphaStarRGWOneSided a b μ₀ μ₁` solves `F_{α', α_max}(b) = G_{α', α*_GW}(μ₁)` (Section 3,
Remark 1). -/
theorem alphaStarRGWOneSided_eq {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b) (hμ₁ : μ₁ ∈ Set.Ioo a b) :
    coinBetLogRatio μ₀ (alphaStarRGWOneSided a b μ₀ μ₁) (alphaMax a μ₀)
        ⟨b, right_mem_Icc.mpr (hμ₀.1.trans hμ₀.2).le⟩ =
      coinBetLinearInterp μ₀ (alphaStarRGWOneSided a b μ₀ μ₁)
        (alphaStarGWOneSided a b μ₀ μ₁) ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ :=
  (coinBetLogRatio_right_eq_coinBetLinearInterp_iff hμ₀ hμ₁
    ⟨(alphaStarGWOneSided_mem_Ioo hμ₀ hμ₁).1.trans (alphaStarRGWOneSided_mem_Ioo hμ₀ hμ₁).1,
      (alphaStarRGWOneSided_mem_Ioo hμ₀ hμ₁).2⟩).mpr rfl

private lemma sInf_gtMeanHyp_regrow_obj_eq {a b μ₀ μ₁ α : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) (hμ : μ₀ ≤ μ₁) (hα : α ∈ betInterval a b μ₀) :
    sInf { s : EReal | ∃ Q ∈ gtMeanHyp a b μ₁,
      s = ePower Q (coinBetEVar μ₀ α) - gro (leMeanHyp a b μ₀) Q } =
      sInf { s : EReal | ∃ (μ : ℝ) (hμ_ioc : μ ∈ Set.Ioc μ₁ b), ∃ β ∈ betInterval a b μ₀,
        s = erealCEnvelope (coinBetLogRatio μ₀ α β)
          ⟨μ, ⟨hμ₁.1.le.trans hμ_ioc.1.le, hμ_ioc.2⟩⟩ } := by
  have heq_set :
      { s : EReal | ∃ Q ∈ gtMeanHyp a b μ₁,
        s = ePower Q (coinBetEVar μ₀ α) - gro (leMeanHyp a b μ₀) Q } =
      ⋃ μ ∈ Set.Ioc μ₁ b, { s : EReal | ∃ Q ∈ pointMeanHyp a b μ,
        s = ePower Q (coinBetEVar μ₀ α) - gro (pointMeanHyp a b μ₀) Q } := by
    ext s; simp only [Set.mem_ofPred_eq, mem_gtMeanHyp_iff, Set.mem_iUnion, Set.mem_Ioc,
      mem_pointMeanHyp_iff]
    refine ⟨fun ⟨Q, hQ, hs⟩ ↦ ⟨probMean Q, ⟨hQ, (probMean_mem_Icc Q).2⟩, Q, rfl, ?_⟩,
      fun ⟨μ, hμ_ioc, Q, hQ, hs⟩ ↦ ⟨Q, hQ ▸ hμ_ioc.1, ?_⟩⟩
    · rwa [← gro_leMeanHyp_eq_gro_pointMeanHyp hμ₀ (hμ.trans hQ.le)]
    · rwa [gro_leMeanHyp_eq_gro_pointMeanHyp hμ₀ (hμ.trans (hQ ▸ hμ_ioc.1.le))]
  let S_env : Set EReal := { s : EReal | ∃ (μ : ℝ) (hμ_ioc : μ ∈ Set.Ioc μ₁ b),
    ∃ β ∈ betInterval a b μ₀, s = erealCEnvelope (coinBetLogRatio μ₀ α β)
      ⟨μ, ⟨hμ₁.1.le.trans hμ_ioc.1.le, hμ_ioc.2⟩⟩ }
  change _ = sInf S_env
  rw [heq_set]; simp only [sInf_iUnion]
  refine le_antisymm (le_sInf ?_) (le_iInf fun μ ↦ le_iInf fun hμ_ioc ↦ ?_)
  · rintro _ ⟨μ, hμ_ioc, β, hβ, rfl⟩
    refine (iInf₂_le μ hμ_ioc).trans ?_
    rw [sInf_pointMeanHyp_ePower_sub_gro_coinBetEVar hμ₀ hα]
    · exact sInf_le ⟨β, hβ, rfl⟩
    · exact ⟨hμ₁.1.le.trans hμ_ioc.1.le, hμ_ioc.2⟩
  · rw [sInf_pointMeanHyp_ePower_sub_gro_coinBetEVar hμ₀ hα]
    · refine le_sInf ?_; rintro _ ⟨β, hβ, rfl⟩; exact sInf_le ⟨μ, hμ_ioc, β, hβ, rfl⟩
    · exact ⟨hμ₁.1.le.trans hμ_ioc.1.le, hμ_ioc.2⟩

private lemma envLogReal_lt_of_alphaStarGW_lt {a b μ₀ μ α₁ α₂ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ : μ ∈ Set.Ioo a b) (hα₁ : alphaStarGWOneSided a b μ₀ μ < α₁)
    (hα₂ : α₂ ∈ Set.Ioo (alphaMin b μ₀) (alphaMax a μ₀)) (hlt : α₁ < α₂) :
    envLogReal a b μ₀ α₂ μ < envLogReal a b μ₀ α₁ μ := by
  have hab : a < b := hμ₀.1.trans hμ₀.2
  have hden : 0 < (μ₀ - a) * (b - μ₀) := mul_pos (sub_pos.mpr hμ₀.1) (sub_pos.mpr hμ₀.2)
  have hα₁_ioo : α₁ ∈ Set.Ioo (alphaMin b μ₀) (alphaMax a μ₀) :=
    ⟨(alphaStarGWOneSided_mem_Ioo hμ₀ hμ).1.trans hα₁, hlt.trans hα₂.2⟩
  have hsub := Set.Icc_subset_Ioo hα₁_ioo.1 hα₂.2
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ envLogReal a b μ₀ s μ) _ hlt
    (fun t ht ↦ (hasDerivAt_envLogReal hab (coinBetEVar_left_pos hμ₀ (hsub ht).2)
      (coinBetEVar_right_pos hμ₀ (hsub ht).1)).continuousAt.continuousWithinAt)
    (fun t ht ↦ hasDerivAt_envLogReal hab
      (coinBetEVar_left_pos hμ₀ (hsub (Set.Ioo_subset_Icc_self ht)).2)
      (coinBetEVar_right_pos hμ₀ (hsub (Set.Ioo_subset_Icc_self ht)).1))
  have heq : envLogReal a b μ₀ α₂ μ - envLogReal a b μ₀ α₁ μ =
      (α₂ - α₁) * (((μ - μ₀) - c * (μ₀ - a) * (b - μ₀)) /
        ((1 + c * (a - μ₀)) * (1 + c * (b - μ₀)))) :=
    ((div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hslope.symm).trans (mul_comm _ _)
  have h1 : μ - μ₀ < c * ((μ₀ - a) * (b - μ₀)) := by
    have := mul_lt_mul_of_pos_right (hα₁.trans hc.1) hden
    rwa [alphaStarGWOneSided_def, div_mul_cancel₀ _ hden.ne'] at this
  have hnum_neg : (μ - μ₀) - c * (μ₀ - a) * (b - μ₀) < 0 := by linarith
  have hneg := mul_neg_of_pos_of_neg (sub_pos.mpr hlt) (div_neg_of_neg_of_pos hnum_neg
    (mul_pos (coinBetEVar_left_pos hμ₀ (hsub (Set.Ioo_subset_Icc_self hc)).2)
      (coinBetEVar_right_pos hμ₀ (hsub (Set.Ioo_subset_Icc_self hc)).1)))
  rw [coinBetEVar_left, coinBetEVar_right] at hneg
  linarith

private lemma regrow_obj_oneSided_lt_opt {a b μ₀ μ₁ α : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) (hμ : μ₀ ≤ μ₁) (hα : α ∈ posBetInterval a μ₀)
    (hne : α ≠ alphaStarRGWOneSided a b μ₀ μ₁) :
    sInf { s : EReal | ∃ Q ∈ gtMeanHyp a b μ₁,
      s = ePower Q (coinBetEVar μ₀ α) - gro (leMeanHyp a b μ₀) Q } <
      coinBetLogRatio μ₀ (alphaStarRGWOneSided a b μ₀ μ₁) (alphaMax a μ₀)
        ⟨b, right_mem_Icc.mpr (hμ₀.1.trans hμ₀.2).le⟩ := by
  have hab : a < b := hμ₀.1.trans hμ₀.2
  have hbet : α ∈ betInterval a b μ₀ := posBetInterval_subset_betInterval hμ₀.2 hα
  let α' := alphaStarRGWOneSided a b μ₀ μ₁
  let αgw := alphaStarGWOneSided a b μ₀ μ₁
  have hα'_ioo := alphaStarRGWOneSided_mem_Ioo hμ₀ hμ₁
  have hαgw_ioo := alphaStarGWOneSided_mem_Ioo hμ₀ hμ₁
  have hα'_all : α' ∈ Set.Ioo (alphaMin b μ₀) (alphaMax a μ₀) :=
    ⟨hαgw_ioo.1.trans hα'_ioo.1, hα'_ioo.2⟩
  let S_env : Set EReal := { s : EReal | ∃ (μ : ℝ) (hμ_ioc : μ ∈ Set.Ioc μ₁ b),
    ∃ β ∈ betInterval a b μ₀, s = erealCEnvelope (coinBetLogRatio μ₀ α β)
      ⟨μ, ⟨hμ₁.1.le.trans hμ_ioc.1.le, hμ_ioc.2⟩⟩ }
  rw [sInf_gtMeanHyp_regrow_obj_eq hμ₀ hμ₁ hμ hbet]
  change sInf S_env < _
  rcases hne.lt_or_gt with hlt | hgt
  · have hα_all : α ∈ Set.Ioo (alphaMin b μ₀) (alphaMax a μ₀) :=
      ⟨(alphaMin_neg hμ₀.2).trans_le (mem_posBetInterval_iff.mp hα).1, hlt.trans hα'_ioo.2⟩
    have hle : sInf S_env ≤ erealCEnvelope (coinBetLogRatio μ₀ α (alphaMax a μ₀))
        ⟨b, right_mem_Icc.mpr hab.le⟩ :=
      sInf_le (s := S_env) ⟨b, ⟨hμ₁.2, le_rfl⟩, alphaMax a μ₀, alphaMax_mem_betInterval hμ₀, rfl⟩
    rw [erealCEnvelope_right_endpoint hab.le (coinBetLogRatio μ₀ α (alphaMax a μ₀))] at hle
    rw [coinBetLogRatio_right_eq_real hμ₀ hα_all.1] at hle
    rw [coinBetLogRatio_right_eq_real hμ₀ hα'_all.1]
    have hμ₀a : 0 < μ₀ - a := sub_pos.mpr hμ₀.1
    have hba : 0 < b - a := sub_pos.mpr hab
    have hb : 0 < 1 + α * (b - μ₀) := by
      simpa [coinBetEVar_right] using coinBetEVar_right_pos hμ₀ hα_all.1
    exact hle.trans_lt (EReal.coe_lt_coe_iff.mpr (Real.log_lt_log (by positivity)
      (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (add_lt_add_right
        (mul_lt_mul_of_pos_right hlt (sub_pos.mpr hμ₀.2)) 1) hμ₀a) hba)))
  · rcases (mem_posBetInterval_iff.mp hα).2.eq_or_lt with hmax | hlt_max
    · let x_mid : Set.Icc a b :=
        ⟨(μ₁ + b) / 2, ⟨by linarith [hμ₁.1, hμ₁.2], by linarith [hμ₁.2]⟩⟩
      have hle : sInf S_env ≤ erealCEnvelope (coinBetLogRatio μ₀ α αgw) x_mid :=
        sInf_le (s := S_env) ⟨(μ₁ + b) / 2, ⟨by linarith [hμ₁.2], by linarith [hμ₁.2]⟩, αgw,
          ⟨hαgw_ioo.1.le, hαgw_ioo.2.le⟩, rfl⟩
      rw [erealCEnvelope_coinBetLogRatio_of_concave hμ₀ hbet ⟨hαgw_ioo.1.le, hαgw_ioo.2.le⟩
        (Or.inl ⟨(alphaStarGWOneSided_mem_Ico hμ₀ hμ₁ hμ).1, hαgw_ioo.2.le.trans_eq hmax.symm⟩)
        x_mid, coinBetLinearInterp_def, coinBetLogRatio_def, hmax, coinBetEVar_alphaMax_left hμ₀,
        erealLogRatio_of_zero_pos (coinBetEVar_left_pos hμ₀ hαgw_ioo.2)] at hle
      dsimp only [x_mid] at hle
      rw [EReal.coe_mul_bot_of_pos (div_pos (by linarith [hμ₁.2]) (sub_pos.mpr hab)),
        EReal.bot_add] at hle
      rw [coinBetLogRatio_right_eq_real hμ₀ hα'_all.1]
      exact hle.trans_lt (EReal.bot_lt_coe _)
    · have hα_all : α ∈ Set.Ioo (alphaMin b μ₀) (alphaMax a μ₀) :=
        ⟨(alphaMin_neg hμ₀.2).trans_le (mem_posBetInterval_iff.mp hα).1, hlt_max⟩
      rw [alphaStarRGWOneSided_eq hμ₀ hμ₁,
        coinBetLinearInterp_eq_sub_envLogReal hμ₀ hα'_all hαgw_ioo (Set.Ioo_subset_Icc_self hμ₁)]
      refine lt_of_le_of_lt (le_of_right_seq_le hμ₁.2
        (f := fun μ ↦ envLogReal a b μ₀ α μ - envLogReal a b μ₀ αgw μ)
        (by dsimp only [envLogReal]; fun_prop) fun μ hμ_ioo ↦ ?_)
        (EReal.coe_lt_coe_iff.mpr (sub_lt_sub_right
          (envLogReal_lt_of_alphaStarGW_lt hμ₀ hμ₁ hα'_ioo.1 hα_all hgt)
          (envLogReal a b μ₀ αgw μ₁)))
      have h1 : sInf S_env ≤ erealCEnvelope (coinBetLogRatio μ₀ α αgw)
          ⟨μ, ⟨hμ₁.1.le.trans hμ_ioo.1.le, hμ_ioo.2.le⟩⟩ :=
        sInf_le ⟨μ, ⟨hμ_ioo.1, hμ_ioo.2.le⟩, αgw, ⟨hαgw_ioo.1.le, hαgw_ioo.2.le⟩, rfl⟩
      rwa [erealCEnvelope_coinBetLogRatio_of_concave hμ₀ hbet ⟨hαgw_ioo.1.le, hαgw_ioo.2.le⟩
        (Or.inl ⟨(alphaStarGWOneSided_mem_Ico hμ₀ hμ₁ hμ).1, (hα'_ioo.1.trans hgt).le⟩),
        coinBetLinearInterp_eq_sub_envLogReal hμ₀ hα_all hαgw_ioo
          ⟨hμ₁.1.le.trans hμ_ioo.1.le, hμ_ioo.2.le⟩] at h1

private lemma erealCEnvelope_coinBetLog_le_of_nonpos {a b μ₀ α β μ : ℝ}
    (hμ₀ : μ₀ ∈ Set.Ioo a b) (hα : α ∈ Set.Ioo (alphaMin b μ₀) (alphaMax a μ₀))
    (hβ : β ∈ betInterval a b μ₀) (hβ0 : β ≤ 0) {hμ_icc : μ ∈ Set.Icc a b} (hμ_ge : μ₀ ≤ μ) :
    erealCEnvelope (coinBetLog μ₀ α) ⟨μ, hμ_icc⟩ ≤
      erealCEnvelope (coinBetLogRatio μ₀ α β) ⟨μ, hμ_icc⟩ := by
  have hab : a < b := hμ₀.1.trans hμ₀.2
  refine le_sInf ?_; rintro _ ⟨P, hP_mean, rfl⟩
  refine (erealCEnvelope_le_eExpectation (coinBetLog μ₀ α) ⟨μ, hμ_icc⟩ hP_mean).trans ?_
  have hβ_le0 : eExpectation P (coinBetLog μ₀ β) ≤ 0 := by
    have h0 := eExpectation_coinBetLog_le_zero hμ₀ hβ P
      (mul_nonpos_of_nonpos_of_nonneg hβ0 (sub_nonneg.mpr (hP_mean ▸ hμ_ge)))
    rwa [show coinBetLog (a := a) (b := b) μ₀ 0 = fun _ ↦ 0 from funext (coinBetLog_zero μ₀),
      eExpectation_const] at h0
  have hneg_ne :
      ∫⁻ x, (-coinBetLogRatio μ₀ α β x).toENNReal ∂(P : Measure (Set.Icc a b)) ≠ ⊤ := by
    have hm_pos : 0 < min (1 + α * (a - μ₀)) (1 + α * (b - μ₀)) :=
      lt_min (by simpa [coinBetEVar_left] using coinBetEVar_left_pos hμ₀ hα.2)
        (by simpa [coinBetEVar_right] using coinBetEVar_right_pos hμ₀ hα.1)
    let C := max (1 + alphaMax a μ₀ * (b - μ₀)) (1 + alphaMin b μ₀ * (a - μ₀))
    let B := |Real.log (min (1 + α * (a - μ₀)) (1 + α * (b - μ₀)))| + Real.log C
    have hle : ∫⁻ x, (-coinBetLogRatio μ₀ α β x).toENNReal ∂(P : Measure (Set.Icc a b)) ≤
        ∫⁻ _, ENNReal.ofReal B ∂(P : Measure (Set.Icc a b)) := by
      refine lintegral_mono fun x ↦ ?_
      rcases (coinBetEVar_nonneg hμ₀ hβ x).eq_or_lt with h0 | hpos
      · rw [coinBetLogRatio_def, ← h0,
          erealLogRatio_of_pos_zero (coinBetEVar_pos_of_Ioo_alpha hμ₀ hα x)]
        simp
      · rw [coinBetLogRatio_def,
          erealLogRatio_of_pos (coinBetEVar_pos_of_Ioo_alpha hμ₀ hα x) hpos,
          Real.log_div (coinBetEVar_pos_of_Ioo_alpha hμ₀ hα x).ne' hpos.ne',
          ← EReal.coe_neg, EReal.real_coe_toENNReal]
        have hα_ge : min (1 + α * (a - μ₀)) (1 + α * (b - μ₀)) ≤ coinBetEVar μ₀ α x := by
          rcases le_total 0 α with hα0 | hα0
          · exact (min_le_left _ _).trans (by simp only [coinBetEVar_def]; nlinarith [x.2.1])
          · exact (min_le_right _ _).trans (by simp only [coinBetEVar_def]; nlinarith [x.2.2])
        have hα_lb := (neg_le_of_abs_le le_rfl).trans (Real.log_le_log hm_pos hα_ge)
        have hβ_ub := Real.log_le_log hpos (coinBetEVar_le_of_mem_betInterval hμ₀ hβ x)
        exact ENNReal.ofReal_le_ofReal (by dsimp only [B]; linarith)
    rw [lintegral_const, measure_univ, mul_one] at hle
    exact (hle.trans_lt ENNReal.ofReal_lt_top).ne
  have h_of_ae_pos :
      (∀ᵐ x ∂(P : Measure (Set.Icc a b)), 0 < coinBetEVar μ₀ β x) →
        eExpectation P (coinBetLog μ₀ α) ≤ eExpectation P (coinBetLogRatio μ₀ α β) := by
    intro hae_pos
    have hmin_pos : 0 < min (1 + α * (a - μ₀)) (1 + α * (b - μ₀)) :=
      lt_min (by simpa [coinBetEVar_left] using coinBetEVar_left_pos hμ₀ hα.2)
        (by simpa [coinBetEVar_right] using coinBetEVar_right_pos hμ₀ hα.1)
    let C : ℝ := max (1 + alphaMax a μ₀ * (b - μ₀)) (1 + alphaMin b μ₀ * (a - μ₀))
    have hC_pos : 0 < C :=
      lt_max_of_lt_left (by linarith [mul_pos (alphaMax_pos hμ₀.1) (sub_pos.mpr hμ₀.2)])
    let c₁ := Real.log (min (1 + α * (a - μ₀)) (1 + α * (b - μ₀)))
    let c₂ := Real.log C
    have hc : ∀ x : Set.Icc a b,
        c₁ ≤ Real.log (coinBetEVar μ₀ α x) ∧ Real.log (coinBetEVar μ₀ α x) ≤ c₂ := fun x ↦ by
      refine ⟨Real.log_le_log hmin_pos ?_, Real.log_le_log (coinBetEVar_pos_of_Ioo_alpha hμ₀ hα x)
        (coinBetEVar_le_of_mem_betInterval hμ₀ ⟨hα.1.le, hα.2.le⟩ x)⟩
      rcases le_total 0 α with hα0 | hα0
      · exact (min_le_left _ _).trans (by simp only [coinBetEVar_def]; nlinarith [x.2.1])
      · exact (min_le_right _ _).trans (by simp only [coinBetEVar_def]; nlinarith [x.2.2])
    have hint_α : Integrable (fun x : Set.Icc a b ↦ Real.log (coinBetEVar μ₀ α x))
        (P : Measure (Set.Icc a b)) :=
      integrable_of_bounded_Icc P
        (Real.measurable_log.comp (measurable_coinBetEVar μ₀ α)).aestronglyMeasurable
        (C := max |c₁| |c₂|) fun x ↦ abs_le.mpr
          ⟨(neg_le_of_abs_le (le_max_left |c₁| |c₂|)).trans (hc x).1,
            (hc x).2.trans ((le_abs_self c₂).trans (le_max_right |c₁| |c₂|))⟩
    set tα : ℝ := ∫ x : Set.Icc a b, Real.log (coinBetEVar μ₀ α x) ∂(P : Measure (Set.Icc a b))
    have hpow_α : eExpectation P (coinBetLog μ₀ α) = (tα : EReal) := by
      have hcongr : coinBetLog (a := a) (b := b) μ₀ α =
          fun x ↦ (Real.log (coinBetEVar μ₀ α x) : EReal) := funext fun x ↦ by
        rw [coinBetLog_def, erealLog_of_pos (coinBetEVar_pos_of_Ioo_alpha hμ₀ hα x)]
      rw [hcongr, eExpectation_coe_of_integrable P hint_α]
    rw [hpow_α]
    by_cases hβ_bot : eExpectation P (coinBetLog μ₀ β) = ⊥
    · have hneg_inf : ∫⁻ x, (-coinBetLog μ₀ β x).toENNReal ∂(P : Measure (Set.Icc a b)) = ⊤ := by
        dsimp only [eExpectation_def] at hβ_bot; split_ifs at hβ_bot with h
        · exact h
        · exfalso; rw [← EReal.coe_ennreal_toReal h] at hβ_bot
          cases hpos : ∫⁻ x, (coinBetLog μ₀ β x).toENNReal ∂(P : Measure (Set.Icc a b))
          · rw [hpos, EReal.coe_ennreal_top] at hβ_bot; simp at hβ_bot
          · rw [hpos] at hβ_bot; norm_cast at hβ_bot
      have hpos_top : ∫⁻ x, (coinBetLogRatio μ₀ α β x).toENNReal
          ∂(P : Measure (Set.Icc a b)) = ⊤ := by
        have hle : ∫⁻ x, (-coinBetLog μ₀ β x).toENNReal ∂(P : Measure (Set.Icc a b)) ≤
            ∫⁻ x, (coinBetLogRatio μ₀ α β x).toENNReal ∂(P : Measure (Set.Icc a b)) +
              ENNReal.ofReal |c₁| := by
          rw [← mul_one (ENNReal.ofReal |c₁|), ← measure_univ (μ := (P : Measure (Set.Icc a b))),
            ← lintegral_const (ENNReal.ofReal |c₁|), ← lintegral_add_right _ measurable_const]
          refine lintegral_mono_ae (hae_pos.mono fun x hpos_β ↦ ?_)
          rw [coinBetLog_def, coinBetLogRatio_def, erealLog_of_pos hpos_β,
            erealLogRatio_of_pos (coinBetEVar_pos_of_Ioo_alpha hμ₀ hα x) hpos_β,
            Real.log_div (coinBetEVar_pos_of_Ioo_alpha hμ₀ hα x).ne' hpos_β.ne',
            ← EReal.coe_neg, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal]
          have hc₁_lb : -|c₁| ≤ Real.log (coinBetEVar μ₀ α x) :=
            (neg_le_of_abs_le le_rfl).trans (hc x).1
          exact (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le
        rw [hneg_inf, top_le_iff] at hle
        by_contra hne_top; exact ENNReal.add_ne_top.mpr ⟨hne_top, ENNReal.ofReal_ne_top⟩ hle
      rw [eExpectation_def, ite_eq_right hneg_ne, hpos_top, EReal.coe_ennreal_top,
        EReal.top_sub (EReal.coe_ennreal_eq_top_iff.not.mpr hneg_ne)]
      exact le_top
    · have hβ_top : eExpectation P (coinBetLog μ₀ β) ≠ ⊤ :=
        (hβ_le0.trans_lt (EReal.coe_lt_top 0)).ne
      lift eExpectation P (coinBetLog μ₀ β) to ℝ using ⟨hβ_top, hβ_bot⟩ with tβ htβ
      have htβ_le0 : tβ ≤ 0 := EReal.coe_le_coe_iff.mp hβ_le0
      have hnβ : ∫⁻ x, (-coinBetLog μ₀ β x).toENNReal ∂(P : Measure (Set.Icc a b)) ≠ ⊤ := by
        dsimp only [eExpectation_def] at htβ; split_ifs at htβ with h
        · simp at htβ
        · exact h
      have hpβ : ∫⁻ x, (coinBetLog μ₀ β x).toENNReal ∂(P : Measure (Set.Icc a b)) ≠ ⊤ := by
        have hle : ∫⁻ x, (coinBetLog μ₀ β x).toENNReal ∂(P : Measure (Set.Icc a b)) ≤
            ∫⁻ _, ENNReal.ofReal c₂ ∂(P : Measure (Set.Icc a b)) :=
          lintegral_mono fun x ↦ by
            have h1 : coinBetLog μ₀ β x ≤ (c₂ : EReal) := by
              rw [coinBetLog_def, ← erealLog_of_pos hC_pos]
              exact erealLog_mono (coinBetEVar_le_of_mem_betInterval hμ₀ hβ x)
            exact (EReal.toENNReal_le_toENNReal h1).trans (by simp)
        rw [lintegral_const, measure_univ, mul_one] at hle
        exact (hle.trans_lt ENNReal.ofReal_lt_top).ne
      let fβ : Set.Icc a b → ℝ := fun x ↦ Real.log (coinBetEVar μ₀ β x)
      have hfβ_int : Integrable fβ (P : Measure (Set.Icc a b)) := by
        refine ⟨(Real.measurable_log.comp (measurable_coinBetEVar μ₀ β)).aestronglyMeasurable,
          lt_of_le_of_lt (lintegral_mono_ae
            (g := fun x ↦ (coinBetLog μ₀ β x).toENNReal + (-coinBetLog μ₀ β x).toENNReal)
            (hae_pos.mono fun x hpos_β ↦ ?_)) ?_⟩
        · dsimp only [fβ]
          rw [coinBetLog_def, erealLog_of_pos hpos_β, ← EReal.coe_neg,
            EReal.real_coe_toENNReal, EReal.real_coe_toENNReal, Real.eNorm_eq_ofReal_abs]
          rcases le_total (Real.log (coinBetEVar μ₀ β x)) 0 with hr | hr
          · rw [abs_of_nonpos hr, ENNReal.ofReal_of_nonpos hr, zero_add]
          · rw [abs_of_nonneg hr]; exact le_self_add
        · rw [lintegral_add_left' (f := fun x ↦ (coinBetLog μ₀ β x).toENNReal)
            (measurable_ereal_toENNReal.comp (measurable_coinBetLog μ₀ β)).aemeasurable]
          exact ENNReal.add_lt_top.mpr ⟨Ne.lt_top hpβ, Ne.lt_top hnβ⟩
      have hae_fβ : ∀ᵐ x ∂(P : Measure (Set.Icc a b)), (fβ x : EReal) = coinBetLog μ₀ β x :=
        hae_pos.mono fun x hpos_β ↦ by rw [coinBetLog_def, erealLog_of_pos hpos_β]
      have hint_tβ : ∫ x, fβ x ∂(P : Measure (Set.Icc a b)) = tβ := by
        refine EReal.coe_eq_coe_iff.mp ?_
        rw [← eExpectation_coe_of_integrable P hfβ_int, htβ]
        exact le_antisymm (eExpectation_mono_ae P (hae_fβ.mono fun _ h ↦ h.le))
          (eExpectation_mono_ae P (hae_fβ.mono fun _ h ↦ h.ge))
      have hae_rat : ∀ᵐ x ∂(P : Measure (Set.Icc a b)),
          ((Real.log (coinBetEVar μ₀ α x) - fβ x : ℝ) : EReal) = coinBetLogRatio μ₀ α β x :=
        hae_pos.mono fun x hpos_β ↦ by
          dsimp only [fβ]
          rw [coinBetLogRatio_def,
            erealLogRatio_of_pos (coinBetEVar_pos_of_Ioo_alpha hμ₀ hα x) hpos_β,
            Real.log_div (coinBetEVar_pos_of_Ioo_alpha hμ₀ hα x).ne' hpos_β.ne']
      have hrat_eq : eExpectation P (coinBetLogRatio μ₀ α β) = ((tα - tβ : ℝ) : EReal) := by
        have h1 := le_antisymm (eExpectation_mono_ae P (hae_rat.mono fun _ h ↦ h.ge))
          (eExpectation_mono_ae P (hae_rat.mono fun _ h ↦ h.le))
        have hsub_eq :
            eExpectation P (fun x ↦ ((Real.log (coinBetEVar μ₀ α x) - fβ x : ℝ) : EReal)) =
              ((∫ x, (Real.log (coinBetEVar μ₀ α x) - fβ x) ∂(P : Measure (Set.Icc a b)) : ℝ) :
                EReal) :=
          eExpectation_coe_of_integrable P (hint_α.sub hfβ_int)
        rw [h1, hsub_eq, integral_sub hint_α hfβ_int, hint_tβ]
      rw [hrat_eq, EReal.coe_le_coe_iff]; linarith
  rcases (mem_betInterval_iff.mp hβ).1.eq_or_lt with hmin | hgt_min
  · by_cases hPb : (P : Measure (Set.Icc a b)) {⟨b, right_mem_Icc.mpr hab.le⟩} = 0
    · refine h_of_ae_pos ?_
      rw [ae_iff]; refine measure_mono_null (fun x hx ↦ ?_) hPb
      simp only [Set.mem_ofPred_eq, not_lt] at hx
      simp only [Set.mem_singleton_iff]; ext
      have heq0 : coinBetEVar μ₀ β x = 0 := le_antisymm hx (coinBetEVar_nonneg hμ₀ hβ x)
      rw [← hmin, coinBetEVar_def, alphaMin_def] at heq0
      have hne : μ₀ - b ≠ 0 := (sub_neg.mpr hμ₀.2).ne
      field_simp [hne] at heq0; linarith
    · have htop : eExpectation P (coinBetLogRatio μ₀ α β) = ⊤ := by
        simp only [eExpectation_def]
        have hpos_top :
            ∫⁻ x, (coinBetLogRatio μ₀ α β x).toENNReal ∂(P : Measure (Set.Icc a b)) = ⊤ := by
          have hb_eq : coinBetLogRatio μ₀ α β ⟨b, right_mem_Icc.mpr hab.le⟩ = ⊤ := by
            rw [coinBetLogRatio_def, ← hmin, coinBetEVar_alphaMin_right hμ₀,
              erealLogRatio_of_pos_zero (coinBetEVar_right_pos hμ₀ hα.1)]
          have hle := mul_meas_ge_le_lintegral₀ (μ := (P : Measure (Set.Icc a b)))
            (measurable_ereal_toENNReal.comp
              (measurable_coinBetLogRatio (a := a) (b := b) μ₀ α β)).aemeasurable ⊤
          have hsub : ({⟨b, right_mem_Icc.mpr hab.le⟩} : Set (Set.Icc a b)) ⊆
              {x | ⊤ ≤ (coinBetLogRatio μ₀ α β x).toENNReal} := by
            rintro x rfl; simp [hb_eq]
          have hmeas_pos : (P : Measure (Set.Icc a b))
              {x | ⊤ ≤ (coinBetLogRatio μ₀ α β x).toENNReal} ≠ 0 :=
            fun h0 ↦ hPb (measure_mono_null hsub h0)
          exact top_unique (le_trans (by
            dsimp only [Function.comp_apply]; rw [ENNReal.top_mul hmeas_pos]) hle)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hneg_ne, hpos_top, EReal.coe_ennreal_top,
          EReal.top_sub (EReal.coe_ennreal_eq_top_iff.not.mpr hneg_ne)]
      rw [htop]; exact le_top
  · exact h_of_ae_pos (Eventually.of_forall fun x ↦ coinBetEVar_pos_of_Ioo_alpha hμ₀
      ⟨hgt_min, hβ0.trans_lt (alphaMax_pos hμ₀.1)⟩ x)

private lemma regrow_obj_oneSided_at_opt {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) (hμ : μ₀ ≤ μ₁) :
    sInf { s : EReal | ∃ Q ∈ gtMeanHyp a b μ₁,
      s = ePower Q (coinBetEVar μ₀ (alphaStarRGWOneSided a b μ₀ μ₁)) -
        gro (leMeanHyp a b μ₀) Q } =
      coinBetLogRatio μ₀ (alphaStarRGWOneSided a b μ₀ μ₁) (alphaMax a μ₀)
        ⟨b, right_mem_Icc.mpr (hμ₀.1.trans hμ₀.2).le⟩ := by
  have hab : a < b := hμ₀.1.trans hμ₀.2
  set α' := alphaStarRGWOneSided a b μ₀ μ₁
  set αgw := alphaStarGWOneSided a b μ₀ μ₁
  have hα'_ioo := alphaStarRGWOneSided_mem_Ioo hμ₀ hμ₁
  have hαgw_ioo := alphaStarGWOneSided_mem_Ioo hμ₀ hμ₁
  have hα'_all : α' ∈ Set.Ioo (alphaMin b μ₀) (alphaMax a μ₀) :=
    ⟨hαgw_ioo.1.trans hα'_ioo.1, hα'_ioo.2⟩
  have hα'_bet : α' ∈ betInterval a b μ₀ := ⟨hα'_all.1.le, hα'_all.2.le⟩
  rw [sInf_gtMeanHyp_regrow_obj_eq hμ₀ hμ₁ hμ hα'_bet]
  refine le_antisymm
    ((sInf_le (s := { s : EReal | ∃ (μ : ℝ) (hμ_ioc : μ ∈ Set.Ioc μ₁ b),
        ∃ β ∈ betInterval a b μ₀, s = erealCEnvelope (coinBetLogRatio μ₀ α' β)
          ⟨μ, ⟨hμ₁.1.le.trans hμ_ioc.1.le, hμ_ioc.2⟩⟩ })
      ⟨b, ⟨hμ₁.2, le_rfl⟩, alphaMax a μ₀, alphaMax_mem_betInterval hμ₀, rfl⟩).trans_eq
      (erealCEnvelope_right_endpoint hab.le (coinBetLogRatio μ₀ α' (alphaMax a μ₀))))
    (le_sInf ?_)
  rintro _ ⟨μ, hμ_ioc, β, hβ, rfl⟩
  have hμ_icc : μ ∈ Set.Icc a b := ⟨hμ₁.1.le.trans hμ_ioc.1.le, hμ_ioc.2⟩
  have hnonneg_case : ∀ {γ : ℝ}, γ ∈ betInterval a b μ₀ → 0 ≤ γ →
      coinBetLogRatio μ₀ α' (alphaMax a μ₀) ⟨b, right_mem_Icc.mpr hab.le⟩ ≤
        erealCEnvelope (coinBetLogRatio μ₀ α' γ) ⟨μ, hμ_icc⟩ := by
    intro γ hγ hγ0
    rcases le_total α' γ with hαγ | hγα
    · rw [erealCEnvelope_coinBetLogRatio_of_convex hμ₀ hα'_bet hγ
        (Or.inl ⟨(alphaStarRGWOneSided_pos hμ₀ hμ₁ hμ).le, hαγ⟩)]
      exact (coinBetLogRatio_anti_beta_of_ge hμ₀ hα'_bet hγ (mem_betInterval_iff.mp hγ).2
        hμ₀.2.le).trans (coinBetLogRatio_antitone_x hμ₀ hα'_bet hγ hαγ
          (Subtype.mk_le_mk.mpr hμ_ioc.2))
    · have hγ_all : γ ∈ Set.Ioo (alphaMin b μ₀) (alphaMax a μ₀) :=
        ⟨(alphaMin_neg hμ₀.2).trans_le hγ0, hγα.trans_lt hα'_all.2⟩
      rw [erealCEnvelope_coinBetLogRatio_of_concave hμ₀ hα'_bet hγ (Or.inl ⟨hγ0, hγα⟩),
        coinBetLinearInterp_eq_sub_envLogReal hμ₀ hα'_all hγ_all hμ_icc,
        alphaStarRGWOneSided_eq hμ₀ hμ₁,
        coinBetLinearInterp_eq_sub_envLogReal hμ₀ hα'_all hαgw_ioo
          (Set.Ioo_subset_Icc_self hμ₁), EReal.coe_le_coe_iff]
      have hxa_α' : 0 < 1 + α' * (a - μ₀) := by
        simpa [coinBetEVar_left] using coinBetEVar_left_pos hμ₀ hα'_all.2
      have hxb_α' : 0 < 1 + α' * (b - μ₀) := by
        simpa [coinBetEVar_right] using coinBetEVar_right_pos hμ₀ hα'_all.1
      have hxa_γ : 0 < 1 + γ * (a - μ₀) := by
        simpa [coinBetEVar_left] using coinBetEVar_left_pos hμ₀ hγ_all.2
      have hxb_γ : 0 < 1 + γ * (b - μ₀) := by
        simpa [coinBetEVar_right] using coinBetEVar_right_pos hμ₀ hγ_all.1
      have ha_le : Real.log ((1 + α' * (a - μ₀)) / (1 + γ * (a - μ₀))) ≤
          Real.log ((1 + α' * (b - μ₀)) / (1 + γ * (b - μ₀))) := by
        have h1 : coinBetLogRatio μ₀ α' γ ⟨a, left_mem_Icc.mpr hab.le⟩ ≤
            coinBetLogRatio μ₀ α' γ ⟨b, right_mem_Icc.mpr hab.le⟩ :=
          coinBetLogRatio_monotone_x hμ₀ hα'_bet hγ hγα (Subtype.mk_le_mk.mpr hab.le)
        rwa [coinBetLogRatio_def, coinBetLogRatio_def, coinBetEVar_left, coinBetEVar_left,
          coinBetEVar_right, coinBetEVar_right, erealLogRatio_of_pos hxa_α' hxa_γ,
          erealLogRatio_of_pos hxb_α' hxb_γ, EReal.coe_le_coe_iff] at h1
      rw [Real.log_div hxa_α'.ne' hxa_γ.ne', Real.log_div hxb_α'.ne' hxb_γ.ne'] at ha_le
      have hγ_le_gw : envLogReal a b μ₀ γ μ₁ ≤ envLogReal a b μ₀ αgw μ₁ := by
        by_cases hγ_eq : γ = αgw
        · rw [hγ_eq]
        · exact (envLogReal_lt_alphaStarGW hμ₀ hμ₁ hγ_all hγ_eq).le
      dsimp only [envLogReal] at hγ_le_gw ⊢
      have hdiff : ((b - μ) / (b - a) * Real.log (1 + α' * (a - μ₀)) +
          (μ - a) / (b - a) * Real.log (1 + α' * (b - μ₀)) -
          ((b - μ) / (b - a) * Real.log (1 + γ * (a - μ₀)) +
          (μ - a) / (b - a) * Real.log (1 + γ * (b - μ₀)))) -
          ((b - μ₁) / (b - a) * Real.log (1 + α' * (a - μ₀)) +
          (μ₁ - a) / (b - a) * Real.log (1 + α' * (b - μ₀)) -
          ((b - μ₁) / (b - a) * Real.log (1 + γ * (a - μ₀)) +
          (μ₁ - a) / (b - a) * Real.log (1 + γ * (b - μ₀)))) =
          ((μ - μ₁) / (b - a)) * ((Real.log (1 + α' * (b - μ₀)) - Real.log (1 + γ * (b - μ₀))) -
            (Real.log (1 + α' * (a - μ₀)) - Real.log (1 + γ * (a - μ₀)))) := by
        field_simp [(sub_pos.mpr hab).ne']; ring
      linarith [mul_nonneg (div_nonneg (sub_nonneg.mpr hμ_ioc.1.le) (sub_pos.mpr hab).le)
        (sub_nonneg.mpr ha_le)]
  rcases le_total 0 β with hβ0 | hβ0
  · exact hnonneg_case hβ hβ0
  · refine (hnonneg_case (zero_mem_betInterval hμ₀) le_rfl).trans ?_
    have h0_eq : coinBetLogRatio (a := a) (b := b) μ₀ α' 0 = coinBetLog μ₀ α' :=
      funext fun x ↦ by
        rw [coinBetLogRatio_def, coinBetLog_def, coinBetEVar_zero,
          erealLogRatio_of_pos (coinBetEVar_pos_of_Ioo_alpha hμ₀ hα'_all x) zero_lt_one,
          erealLog_of_pos (coinBetEVar_pos_of_Ioo_alpha hμ₀ hα'_all x), div_one]
    rw [h0_eq]
    exact erealCEnvelope_coinBetLog_le_of_nonpos hμ₀ hα'_all hβ hβ0 (hμ.trans hμ_ioc.1.le)

/-- **Theorem 1(b) (REGROW value for one-sided mean testing)**: for `μ₀, μ₁ ∈ (a, b)` with
`μ₀ ≤ μ₁`, `regrow (leMeanHyp a b μ₀) (gtMeanHyp a b μ₁)` equals
`coinBetLogRatio μ₀ (alphaStarRGWOneSided a b μ₀ μ₁) (alphaMax a μ₀) ⟨b, ...⟩`. -/
theorem regrow_oneSided {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b) (hμ₁ : μ₁ ∈ Set.Ioo a b)
    (hμ : μ₀ ≤ μ₁) :
    regrow (leMeanHyp a b μ₀) (gtMeanHyp a b μ₁) =
      coinBetLogRatio μ₀ (alphaStarRGWOneSided a b μ₀ μ₁) (alphaMax a μ₀)
        ⟨b, right_mem_Icc.mpr (hμ₀.1.trans hμ₀.2).le⟩ := by
  let 𝒞 : Set (Set.Icc a b → ℝ) := { E | ∃ α ∈ posBetInterval a μ₀, E = coinBetEVar μ₀ α }
  rw [regrow_eq_sSup_of_domination (𝒞 := 𝒞)
    (fun _ ⟨α, hα, hE⟩ ↦ hE ▸ coinBetEVar_isEVariableFor_leMean hμ₀ hα)
    (fun E hE ↦ by obtain ⟨α, hα, hle⟩ := cor_onesided hμ₀ hE
                   exact ⟨coinBetEVar μ₀ α, ⟨α, hα, rfl⟩, hle⟩)]
  refine le_antisymm (sSup_le ?_) ?_
  · rintro _ ⟨_, ⟨α, hα, rfl⟩, rfl⟩
    by_cases heq : α = alphaStarRGWOneSided a b μ₀ μ₁
    · rw [heq, regrow_obj_oneSided_at_opt hμ₀ hμ₁ hμ]
    · exact (regrow_obj_oneSided_lt_opt hμ₀ hμ₁ hμ hα heq).le
  · have hα'_pos : alphaStarRGWOneSided a b μ₀ μ₁ ∈ posBetInterval a μ₀ :=
      ⟨(alphaStarRGWOneSided_pos hμ₀ hμ₁ hμ).le, (alphaStarRGWOneSided_mem_Ioo hμ₀ hμ₁).2.le⟩
    rw [← regrow_obj_oneSided_at_opt hμ₀ hμ₁ hμ]
    exact le_sSup ⟨coinBetEVar μ₀ (alphaStarRGWOneSided a b μ₀ μ₁),
      ⟨alphaStarRGWOneSided a b μ₀ μ₁, hα'_pos, rfl⟩, rfl⟩

/-- **Theorem 1(b) (REGROW e-variable for one-sided mean testing)**:
`coinBetEVar μ₀ (alphaStarRGWOneSided a b μ₀ μ₁)` is a REGROW e-variable for `leMeanHyp a b μ₀`
against `gtMeanHyp a b μ₁`. -/
theorem isREGROWEVar_oneSided {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b) (hμ₁ : μ₁ ∈ Set.Ioo a b)
    (hμ : μ₀ ≤ μ₁) :
    IsREGROWEVar (leMeanHyp a b μ₀) (gtMeanHyp a b μ₁)
      (coinBetEVar μ₀ (alphaStarRGWOneSided a b μ₀ μ₁)) :=
  ⟨coinBetEVar_isEVariableFor_leMean hμ₀
      ⟨(alphaStarRGWOneSided_pos hμ₀ hμ₁ hμ).le, (alphaStarRGWOneSided_mem_Ioo hμ₀ hμ₁).2.le⟩,
    (regrow_obj_oneSided_at_opt hμ₀ hμ₁ hμ).trans (regrow_oneSided hμ₀ hμ₁ hμ).symm⟩

/-- Uniqueness of the REGROW betting parameter among `posBetInterval a μ₀`. -/
theorem eq_alphaStarRGWOneSided_of_isREGROWEVar {a b μ₀ μ₁ α : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) (hμ : μ₀ ≤ μ₁) (hα : α ∈ posBetInterval a μ₀)
    (hREGROW : IsREGROWEVar (leMeanHyp a b μ₀) (gtMeanHyp a b μ₁) (coinBetEVar μ₀ α)) :
    α = alphaStarRGWOneSided a b μ₀ μ₁ := by
  by_contra hne
  have heq := hREGROW.2; rw [regrow_oneSided hμ₀ hμ₁ hμ] at heq
  exact (regrow_obj_oneSided_lt_opt hμ₀ hμ₁ hμ hα hne).ne heq

end OneSidedREGROW

/-! ### Symmetric lower-bounded one-sided testing (Appendix E, Theorem 2(b)) -/

section SymmetricLowerOneSided

/-- Closed-form REGROW betting parameter for lower-bounded one-sided mean testing
(Appendix E, Theorem 2(b) `\label{thm:master_thm_reversed}`). -/
noncomputable def alphaStarRGWLower (a b μ₀ μ₁ : ℝ) : ℝ :=
  let r := ((b - μ₁) / (b - a)) ^ ((b - μ₁) / (μ₁ - a))
  ((a - μ₀) + ((b - μ₀) * (μ₁ - a) / (b - a)) * r) /
    ((b - μ₀) * (μ₀ - a) * (1 + ((μ₁ - a) / (b - a)) * r))

/-- Definitional expansion of `alphaStarRGWLower`. -/
lemma alphaStarRGWLower_def (a b μ₀ μ₁ : ℝ) :
    alphaStarRGWLower a b μ₀ μ₁ =
      let r := ((b - μ₁) / (b - a)) ^ ((b - μ₁) / (μ₁ - a))
      ((a - μ₀) + ((b - μ₀) * (μ₁ - a) / (b - a)) * r) /
        ((b - μ₀) * (μ₀ - a) * (1 + ((μ₁ - a) / (b - a)) * r)) := rfl

/-- Reflection symmetry relating `alphaStarRGWLower` on `[a, b]` to `alphaStarRGWOneSided` on
`[-b, -a]`. -/
lemma alphaStarRGWLower_eq_neg_alphaStarRGWOneSided (a b μ₀ μ₁ : ℝ) :
    alphaStarRGWLower a b μ₀ μ₁ = -alphaStarRGWOneSided (-b) (-a) (-μ₀) (-μ₁) := by
  rw [alphaStarRGWLower_def, alphaStarRGWOneSided_def,
    show (-μ₁ - -b) / (-a - -b) = (b - μ₁) / (b - a) by ring,
    show (-μ₁ - -b) / (-a - -μ₁) = (b - μ₁) / (μ₁ - a) by ring]; ring

private lemma alphaStarGWOneSided_reflect (a b μ₀ μ₁ : ℝ) :
    alphaStarGWOneSided (-b) (-a) (-μ₀) (-μ₁) = -alphaStarGWOneSided a b μ₀ μ₁ := by
  rw [alphaStarGWOneSided_def, alphaStarGWOneSided_def]; ring

/-- For `μ₀, μ₁ ∈ (a, b)`, `alphaStarRGWLower a b μ₀ μ₁` lies strictly between `alphaMin b μ₀` and
`alphaStarGWOneSided a b μ₀ μ₁`. -/
theorem alphaStarRGWLower_mem_Ioo {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) :
    alphaStarRGWLower a b μ₀ μ₁ ∈
      Set.Ioo (alphaMin b μ₀) (alphaStarGWOneSided a b μ₀ μ₁) := by
  have hmem := alphaStarRGWOneSided_mem_Ioo
    (show -μ₀ ∈ Set.Ioo (-b) (-a) from ⟨neg_lt_neg hμ₀.2, neg_lt_neg hμ₀.1⟩)
    (show -μ₁ ∈ Set.Ioo (-b) (-a) from ⟨neg_lt_neg hμ₁.2, neg_lt_neg hμ₁.1⟩)
  rw [alphaStarRGWLower_eq_neg_alphaStarRGWOneSided]
  refine ⟨?_, ?_⟩
  · rw [alphaMax_def, show -μ₀ - -b = -(μ₀ - b) by ring, inv_neg] at hmem
    rw [alphaMin_def]; linarith [hmem.2]
  · rw [alphaStarGWOneSided_reflect] at hmem; linarith [hmem.1]

/-- For `μ₀, μ₁ ∈ (a, b)` with `μ₁ ≤ μ₀`, `alphaStarRGWLower a b μ₀ μ₁` is strictly negative. -/
theorem alphaStarRGWLower_neg {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b) (hμ₁ : μ₁ ∈ Set.Ioo a b)
    (hμ : μ₁ ≤ μ₀) :
    alphaStarRGWLower a b μ₀ μ₁ < 0 :=
  (alphaStarRGWLower_mem_Ioo hμ₀ hμ₁).2.trans_le
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hμ)
      (mul_pos (sub_pos.mpr hμ₀.1) (sub_pos.mpr hμ₀.2)).le)

private def reflectIcc (a b : ℝ) (x : Set.Icc a b) : Set.Icc (-b) (-a) :=
  ⟨-(x : ℝ), neg_le_neg x.2.2, neg_le_neg x.2.1⟩

private def unreflectIcc (a b : ℝ) (y : Set.Icc (-b) (-a)) : Set.Icc a b :=
  ⟨-(y : ℝ), by linarith [y.2.2], by linarith [y.2.1]⟩

private lemma measurable_reflectIcc (a b : ℝ) : Measurable (reflectIcc a b) :=
  measurable_subtype_coe.neg.subtype_mk

private lemma measurable_unreflectIcc (a b : ℝ) : Measurable (unreflectIcc a b) :=
  measurable_subtype_coe.neg.subtype_mk

private lemma reflect_unreflect {a b : ℝ} (y : Set.Icc (-b) (-a)) :
    reflectIcc a b (unreflectIcc a b y) = y := Subtype.ext (neg_neg _)

private lemma unreflect_reflect {a b : ℝ} (x : Set.Icc a b) :
    unreflectIcc a b (reflectIcc a b x) = x := Subtype.ext (neg_neg _)

private lemma Ioo_reflect {a b x : ℝ} (hx : x ∈ Set.Ioo a b) : -x ∈ Set.Ioo (-b) (-a) :=
  ⟨neg_lt_neg hx.2, neg_lt_neg hx.1⟩

private noncomputable def reflectProbMeas {a b : ℝ} (P : ProbabilityMeasure (Set.Icc a b)) :
    ProbabilityMeasure (Set.Icc (-b) (-a)) :=
  let _ : IsProbabilityMeasure ((P : Measure (Set.Icc a b)).map (reflectIcc a b)) :=
    ⟨by rw [Measure.map_apply (measurable_reflectIcc a b) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  ((P : Measure (Set.Icc a b)).map (reflectIcc a b)).toProbabilityMeasure

private lemma probMean_reflectProbMeas {a b : ℝ} (P : ProbabilityMeasure (Set.Icc a b)) :
    probMean (reflectProbMeas P) = -probMean P := by
  rw [probMean_def, probMean_def]
  change ∫ y : Set.Icc (-b) (-a), (y : ℝ) ∂((P : Measure (Set.Icc a b)).map (reflectIcc a b)) = _
  rw [integral_map (measurable_reflectIcc a b).aemeasurable
    measurable_subtype_coe.aestronglyMeasurable]; simp [reflectIcc, integral_neg]

private lemma reflectProbMeas_involutive {a b : ℝ} (P : ProbabilityMeasure (Set.Icc (-b) (-a))) :
    ∃ Q : ProbabilityMeasure (Set.Icc a b), reflectProbMeas Q = P := by
  let _ : IsProbabilityMeasure ((P : Measure (Set.Icc (-b) (-a))).map (unreflectIcc a b)) :=
    ⟨by rw [Measure.map_apply (measurable_unreflectIcc a b) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  refine ⟨((P : Measure (Set.Icc (-b) (-a))).map (unreflectIcc a b)).toProbabilityMeasure, ?_⟩
  apply ProbabilityMeasure.toMeasure_injective
  change (((P : Measure (Set.Icc (-b) (-a))).map (unreflectIcc a b)).map (reflectIcc a b)) = _
  rw [Measure.map_map (measurable_reflectIcc a b) (measurable_unreflectIcc a b),
    show reflectIcc a b ∘ unreflectIcc a b = id from funext reflect_unreflect, Measure.map_id]

private lemma eExpectation_reflectProbMeas {a b : ℝ} (P : ProbabilityMeasure (Set.Icc a b))
    {g : Set.Icc (-b) (-a) → EReal} (hg : Measurable g) :
    eExpectation (reflectProbMeas P) g = eExpectation P (g ∘ reflectIcc a b) := by
  simp only [eExpectation_def]
  change (let pos := ∫⁻ y, (g y).toENNReal ∂((P : Measure (Set.Icc a b)).map (reflectIcc a b))
    let neg := ∫⁻ y, (-g y).toENNReal ∂((P : Measure (Set.Icc a b)).map (reflectIcc a b))
    if neg = ⊤ then ⊥ else (pos : EReal) - (neg : EReal)) = _
  have h1 := lintegral_map (μ := (P : Measure (Set.Icc a b)))
    (measurable_ereal_toENNReal.comp hg) (measurable_reflectIcc a b)
  have h2 := lintegral_map (μ := (P : Measure (Set.Icc a b)))
    (measurable_ereal_toENNReal.comp hg.neg) (measurable_reflectIcc a b)
  simp only [Function.comp_apply, Pi.neg_apply] at h1 h2; dsimp only; rw [h1, h2]; rfl

private lemma ePower_coinBetEVar_reflect {a b μ₀ α : ℝ} (P : ProbabilityMeasure (Set.Icc a b)) :
    ePower P (coinBetEVar μ₀ α) = ePower (reflectProbMeas P) (coinBetEVar (-μ₀) (-α)) := by
  change eExpectation P (erealLog ∘ coinBetEVar μ₀ α) =
    eExpectation (reflectProbMeas P) (erealLog ∘ coinBetEVar (-μ₀) (-α))
  rw [eExpectation_reflectProbMeas P (measurable_erealLog.comp (measurable_coinBetEVar _ _))]
  congr 1; ext x; simp [coinBetEVar_def, reflectIcc]; ring

private lemma isEVariableFor_geMeanHyp_iff {a b μ₀ : ℝ} {E : Set.Icc a b → ℝ} :
    IsEVariableFor (geMeanHyp a b μ₀) E ↔
      IsEVariableFor (leMeanHyp (-b) (-a) (-μ₀)) (E ∘ unreflectIcc a b) := by
  rw [isEVariableFor_iff, isEVariableFor_iff]
  refine ⟨fun ⟨hm, hnn, hP⟩ ↦ ⟨hm.comp (measurable_unreflectIcc a b),
      fun y ↦ hnn (unreflectIcc a b y), fun Q hQ ↦ ?_⟩,
    fun ⟨hm, hnn, hQ⟩ ↦ ⟨?_, fun x ↦ ?_, fun P hP ↦ ?_⟩⟩
  · obtain ⟨P, rfl⟩ := reflectProbMeas_involutive Q
    have hEV := hP P (mem_geMeanHyp_iff.mpr (by
      linarith [mem_leMeanHyp_iff.mp hQ, probMean_reflectProbMeas P]))
    change IsEVariable (E ∘ unreflectIcc a b) ((P : Measure (Set.Icc a b)).map (reflectIcc a b))
    have hm' : AEStronglyMeasurable (E ∘ unreflectIcc a b)
        ((P : Measure (Set.Icc a b)).map (reflectIcc a b)) :=
      (hm.comp (measurable_unreflectIcc a b)).aestronglyMeasurable
    refine ⟨(integrable_map_measure (f := reflectIcc a b) (g := E ∘ unreflectIcc a b)
        hm' (measurable_reflectIcc a b).aemeasurable).mpr (hEV.integrable.congr
          (Eventually.of_forall fun x ↦ by simp [unreflect_reflect])),
      Eventually.of_forall fun y ↦ hnn (unreflectIcc a b y), ?_⟩
    rw [integral_map (measurable_reflectIcc a b).aemeasurable hm']
    simpa [unreflect_reflect] using hEV.integral_le_one
  · convert hm.comp (measurable_reflectIcc a b) using 1; ext x; simp [unreflect_reflect]
  · simpa [unreflect_reflect] using hnn (reflectIcc a b x)
  · have hEV := hQ (reflectProbMeas P) (mem_leMeanHyp_iff.mpr (by
      rw [probMean_reflectProbMeas]; linarith [mem_geMeanHyp_iff.mp hP]))
    have h1 : ∫ y, (E ∘ unreflectIcc a b) y
        ∂((P : Measure (Set.Icc a b)).map (reflectIcc a b)) ≤ 1 := hEV.integral_le_one
    rw [integral_map (measurable_reflectIcc a b).aemeasurable hm.aestronglyMeasurable] at h1
    refine ⟨((integrable_map_measure (f := reflectIcc a b) (g := E ∘ unreflectIcc a b)
        hm.aestronglyMeasurable (measurable_reflectIcc a b).aemeasurable).mp
          hEV.integrable).congr (Eventually.of_forall fun x ↦ by simp [unreflect_reflect]),
      Eventually.of_forall fun x ↦ by simpa [unreflect_reflect] using hnn (reflectIcc a b x),
      by simpa [unreflect_reflect] using h1⟩

private lemma gro_geMeanHyp_eq_reflect {a b μ₀ : ℝ} (P : ProbabilityMeasure (Set.Icc a b)) :
    gro (geMeanHyp a b μ₀) P = gro (leMeanHyp (-b) (-a) (-μ₀)) (reflectProbMeas P) := by
  refine le_antisymm (sSup_le ?_) (sSup_le ?_)
  · simp only [Set.mem_ofPred_eq]; rintro _ ⟨E, hE, rfl⟩
    have hE' := isEVariableFor_geMeanHyp_iff.mp hE
    have hpow : ePower P E = ePower (reflectProbMeas P) (E ∘ unreflectIcc a b) := by
      change eExpectation P (erealLog ∘ E) =
        eExpectation (reflectProbMeas P) (erealLog ∘ (E ∘ unreflectIcc a b))
      rw [eExpectation_reflectProbMeas P (measurable_erealLog.comp hE'.measurable)]
      congr 1; ext x; simp [unreflect_reflect]
    exact hpow ▸ le_sSup ⟨E ∘ unreflectIcc a b, hE', rfl⟩
  · simp only [Set.mem_ofPred_eq]; rintro _ ⟨E', hE', rfl⟩
    have hpow : ePower P (E' ∘ reflectIcc a b) = ePower (reflectProbMeas P) E' :=
      (eExpectation_reflectProbMeas P (measurable_erealLog.comp hE'.measurable)).symm
    have hcomp : IsEVariableFor (leMeanHyp (-b) (-a) (-μ₀))
        ((E' ∘ reflectIcc a b) ∘ unreflectIcc a b) := by
      rwa [show (E' ∘ reflectIcc a b) ∘ unreflectIcc a b = E' from
        funext fun y ↦ congrArg E' (reflect_unreflect y)]
    exact hpow ▸ le_sSup ⟨E' ∘ reflectIcc a b, isEVariableFor_geMeanHyp_iff.mpr hcomp, rfl⟩

private lemma sInf_ltMeanHyp_reflect {a b μ₁ : ℝ} {f : ProbabilityMeasure (Set.Icc a b) → EReal}
    {g : ProbabilityMeasure (Set.Icc (-b) (-a)) → EReal}
    (hfg : ∀ P, f P = g (reflectProbMeas P)) :
    sInf { s : EReal | ∃ P ∈ ltMeanHyp a b μ₁, s = f P } =
      sInf { s : EReal | ∃ Q ∈ gtMeanHyp (-b) (-a) (-μ₁), s = g Q } := by
  refine le_antisymm (le_sInf fun _ ⟨Q, hQ, hs⟩ ↦ hs ▸ ?_)
    (le_sInf fun _ ⟨P, hP, hs⟩ ↦ hs ▸ ?_)
  · obtain ⟨P, rfl⟩ := reflectProbMeas_involutive Q; rw [← hfg]
    exact sInf_le ⟨P, mem_ltMeanHyp_iff.mpr
      (by linarith [mem_gtMeanHyp_iff.mp hQ, probMean_reflectProbMeas P]), rfl⟩
  · rw [hfg]; exact sInf_le ⟨reflectProbMeas P, mem_gtMeanHyp_iff.mpr
      (by rw [probMean_reflectProbMeas]; linarith [mem_ltMeanHyp_iff.mp hP]), rfl⟩

private lemma sInf_ltMeanHyp_ePower_reflect {a b μ₀ μ₁ α : ℝ} :
    sInf { s : EReal | ∃ P ∈ ltMeanHyp a b μ₁, s = ePower P (coinBetEVar μ₀ α) } =
      sInf { s : EReal | ∃ Q ∈ gtMeanHyp (-b) (-a) (-μ₁),
        s = ePower Q (coinBetEVar (-μ₀) (-α)) } :=
  sInf_ltMeanHyp_reflect ePower_coinBetEVar_reflect

private lemma sInf_ltMeanHyp_regrow_reflect {a b μ₀ μ₁ α : ℝ} :
    sInf { s : EReal | ∃ P ∈ ltMeanHyp a b μ₁,
      s = ePower P (coinBetEVar μ₀ α) - gro (geMeanHyp a b μ₀) P } =
      sInf { s : EReal | ∃ Q ∈ gtMeanHyp (-b) (-a) (-μ₁),
        s = ePower Q (coinBetEVar (-μ₀) (-α)) - gro (leMeanHyp (-b) (-a) (-μ₀)) Q } :=
  sInf_ltMeanHyp_reflect fun P ↦ by rw [ePower_coinBetEVar_reflect, gro_geMeanHyp_eq_reflect]

private lemma envLogReal_reflect {a b μ₀ α μ : ℝ} :
    envLogReal (-b) (-a) (-μ₀) (-α) (-μ) = envLogReal a b μ₀ α μ := by
  dsimp only [envLogReal]
  rw [add_comm, show (-a - -μ) / (-a - -b) = (μ - a) / (b - a) by congr 1 <;> ring,
    show (-μ - -b) / (-a - -b) = (b - μ) / (b - a) by congr 1 <;> ring,
    show 1 + -α * (-b - -μ₀) = 1 + α * (b - μ₀) by ring,
    show 1 + -α * (-a - -μ₀) = 1 + α * (a - μ₀) by ring]

private lemma coinBetLogRatio_left_reflect {a b μ₀ α : ℝ} (hab : a ≤ b) :
    coinBetLogRatio μ₀ α (alphaMin b μ₀) ⟨a, left_mem_Icc.mpr hab⟩ =
      coinBetLogRatio (-μ₀) (-α) (alphaMax (-b) (-μ₀))
        ⟨-a, right_mem_Icc.mpr (neg_le_neg hab)⟩ := by
  simp only [coinBetLogRatio_def, coinBetEVar_left, coinBetEVar_right, alphaMin_def, alphaMax_def,
    show -μ₀ - -b = -(μ₀ - b) by ring, inv_neg]; congr 2 <;> ring

private lemma negBetInterval_reflect_iff {b μ₀ α : ℝ} :
    α ∈ negBetInterval b μ₀ ↔ -α ∈ posBetInterval (-b) (-μ₀) := by
  rw [negBetInterval_def, posBetInterval_def, alphaMin_def, alphaMax_def,
    show -μ₀ - -b = -(μ₀ - b) by ring, inv_neg]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- **Theorem 2(b) (Appendix E)**: uniqueness of `alphaStarRGWLower` solving
`F_{α', α_min}(a) = G_{α', α*_GW}(μ₁)` on `(alphaMin b μ₀, alphaMax a μ₀)`. -/
theorem coinBetLogRatio_left_eq_coinBetLinearInterp_iff {a b μ₀ μ₁ α : ℝ}
    (hμ₀ : μ₀ ∈ Set.Ioo a b) (hμ₁ : μ₁ ∈ Set.Ioo a b)
    (hα : α ∈ Set.Ioo (alphaMin b μ₀) (alphaMax a μ₀)) :
    coinBetLogRatio μ₀ α (alphaMin b μ₀) ⟨a, left_mem_Icc.mpr (hμ₀.1.trans hμ₀.2).le⟩ =
      coinBetLinearInterp μ₀ α (alphaStarGWOneSided a b μ₀ μ₁)
        ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ ↔
      α = alphaStarRGWLower a b μ₀ μ₁ := by
  have hab : a < b := hμ₀.1.trans hμ₀.2
  have hα' : -α ∈ Set.Ioo (alphaMin (-a) (-μ₀)) (alphaMax (-b) (-μ₀)) := by
    rw [alphaMin_def, alphaMax_def, show -μ₀ - -a = -(μ₀ - a) by ring,
      show -μ₀ - -b = -(μ₀ - b) by ring, inv_neg, inv_neg]; rw [alphaMin_def, alphaMax_def] at hα
    exact ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hrhs : coinBetLinearInterp μ₀ α (alphaStarGWOneSided a b μ₀ μ₁)
        ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ =
      coinBetLinearInterp (-μ₀) (-α) (alphaStarGWOneSided (-b) (-a) (-μ₀) (-μ₁))
        ⟨-μ₁, Set.Ioo_subset_Icc_self (Ioo_reflect hμ₁)⟩ := by
    rw [coinBetLinearInterp_def, coinBetLinearInterp_def, add_comm]
    simp only [coinBetLogRatio_def, coinBetEVar_left, coinBetEVar_right, alphaStarGWOneSided_def]
    congr 2 <;> [congr 1; congr 2; congr 1; congr 2] <;> ring
  rw [coinBetLogRatio_left_reflect hab.le, hrhs,
    coinBetLogRatio_right_eq_coinBetLinearInterp_iff (Ioo_reflect hμ₀) (Ioo_reflect hμ₁) hα',
    alphaStarRGWLower_eq_neg_alphaStarRGWOneSided]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- `alphaStarRGWLower a b μ₀ μ₁` solves `F_{α', α_min}(a) = G_{α', α*_GW}(μ₁)`
(Appendix E, Theorem 2(b)). -/
theorem alphaStarRGWLower_eq {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b) (hμ₁ : μ₁ ∈ Set.Ioo a b) :
    coinBetLogRatio μ₀ (alphaStarRGWLower a b μ₀ μ₁) (alphaMin b μ₀)
        ⟨a, left_mem_Icc.mpr (hμ₀.1.trans hμ₀.2).le⟩ =
      coinBetLinearInterp μ₀ (alphaStarRGWLower a b μ₀ μ₁) (alphaStarGWOneSided a b μ₀ μ₁)
        ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ :=
  (coinBetLogRatio_left_eq_coinBetLinearInterp_iff hμ₀ hμ₁
    ⟨(alphaStarRGWLower_mem_Ioo hμ₀ hμ₁).1,
      (alphaStarRGWLower_mem_Ioo hμ₀ hμ₁).2.trans
        (alphaStarGWOneSided_mem_Ioo hμ₀ hμ₁).2⟩).mpr rfl

private lemma alphaStarRGWOneSided_reflect (a b μ₀ μ₁ : ℝ) :
    alphaStarRGWOneSided (-b) (-a) (-μ₀) (-μ₁) = -alphaStarRGWLower a b μ₀ μ₁ := by
  rw [alphaStarRGWLower_eq_neg_alphaStarRGWOneSided, neg_neg]

private lemma erealCEnvelope_coinBetLog_alphaStarGW_reflect {a b μ₀ μ₁ : ℝ}
    (hμ₀ : μ₀ ∈ Set.Ioo a b) (hμ₁ : μ₁ ∈ Set.Ioo a b) :
    erealCEnvelope (coinBetLog μ₀ (alphaStarGWOneSided a b μ₀ μ₁))
        ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ =
      erealCEnvelope (coinBetLog (-μ₀) (alphaStarGWOneSided (-b) (-a) (-μ₀) (-μ₁)))
        ⟨-μ₁, Set.Ioo_subset_Icc_self (Ioo_reflect hμ₁)⟩ := by
  rw [erealCEnvelope_coinBetLog_eq_envLogReal hμ₀ (alphaStarGWOneSided_mem_Ioo hμ₀ hμ₁)
      (Set.Ioo_subset_Icc_self hμ₁),
    erealCEnvelope_coinBetLog_eq_envLogReal (Ioo_reflect hμ₀)
      (alphaStarGWOneSided_mem_Ioo (Ioo_reflect hμ₀) (Ioo_reflect hμ₁))
      (Set.Ioo_subset_Icc_self (Ioo_reflect hμ₁)),
    EReal.coe_eq_coe_iff, alphaStarGWOneSided_reflect]; exact envLogReal_reflect.symm

private lemma sSup_negBet_reflect_eq {a b μ₀ : ℝ}
    {F : (Set.Icc a b → ℝ) → EReal} {G : (Set.Icc (-b) (-a) → ℝ) → EReal}
    (hFG : ∀ α, F (coinBetEVar μ₀ α) = G (coinBetEVar (-μ₀) (-α))) :
    sSup { r : EReal | ∃ E ∈ { E | ∃ α ∈ negBetInterval b μ₀, E = coinBetEVar μ₀ α }, r = F E } =
      sSup { r : EReal | ∃ E ∈ { E | ∃ α ∈ posBetInterval (-b) (-μ₀),
        E = coinBetEVar (-μ₀) α }, r = G E } := by
  congr 1; ext r; simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨_, ⟨α, hα, rfl⟩, hr⟩ ↦ ⟨coinBetEVar (-μ₀) (-α),
      ⟨-α, negBetInterval_reflect_iff.mp hα, rfl⟩, hr.trans (hFG α)⟩,
    fun ⟨_, ⟨α', hα', rfl⟩, hr⟩ ↦ ⟨coinBetEVar μ₀ (-α'),
      ⟨-α', negBetInterval_reflect_iff.mpr (by simpa using hα'), rfl⟩,
      hr.trans (by rw [hFG, neg_neg])⟩⟩

/-- GROW value for the symmetric lower-bounded testing problem `geMeanHyp a b μ₀` vs
`ltMeanHyp a b μ₁` (`μ₁ ≤ μ₀`). -/
theorem grow_lowerOneSided {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b) (hμ₁ : μ₁ ∈ Set.Ioo a b)
    (hμ : μ₁ ≤ μ₀) :
    grow (geMeanHyp a b μ₀) (ltMeanHyp a b μ₁) =
      erealCEnvelope (coinBetLog μ₀ (alphaStarGWOneSided a b μ₀ μ₁))
        ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ := by
  rw [grow_eq_sSup_of_domination (𝒞 := { E | ∃ α ∈ negBetInterval b μ₀, E = coinBetEVar μ₀ α })
      (fun _ ⟨α, hα, hE⟩ ↦ hE ▸ coinBetEVar_isEVariableFor_geMean hμ₀ hα)
      (fun E hE ↦ by let ⟨α, hα, hle⟩ := cor_onesided_ge hμ₀ hE; exact ⟨_, ⟨α, hα, rfl⟩, hle⟩),
    sSup_negBet_reflect_eq
      (G := fun E ↦ sInf { s : EReal | ∃ Q ∈ gtMeanHyp (-b) (-a) (-μ₁), s = ePower Q E })
      (fun _ ↦ sInf_ltMeanHyp_ePower_reflect),
    ← grow_eq_sSup_of_domination
      (𝒞 := { E | ∃ α ∈ posBetInterval (-b) (-μ₀), E = coinBetEVar (-μ₀) α })
      (fun _ ⟨α, hα, hE⟩ ↦ hE ▸ coinBetEVar_isEVariableFor_leMean (Ioo_reflect hμ₀) hα)
      (fun E hE ↦ by
        let ⟨α, hα, hle⟩ := cor_onesided (Ioo_reflect hμ₀) hE; exact ⟨_, ⟨α, hα, rfl⟩, hle⟩),
    grow_oneSided (Ioo_reflect hμ₀) (Ioo_reflect hμ₁) (neg_le_neg hμ),
    ← erealCEnvelope_coinBetLog_alphaStarGW_reflect hμ₀ hμ₁]

/-- GROW e-variable for `geMeanHyp a b μ₀` against `ltMeanHyp a b μ₁` (`μ₁ ≤ μ₀`). -/
theorem isGROWEVar_lowerOneSided {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b) (hμ₁ : μ₁ ∈ Set.Ioo a b)
    (hμ : μ₁ ≤ μ₀) :
    IsGROWEVar (geMeanHyp a b μ₀) (ltMeanHyp a b μ₁)
      (coinBetEVar μ₀ (alphaStarGWOneSided a b μ₀ μ₁)) := by
  have h1 := (isGROWEVar_oneSided (Ioo_reflect hμ₀) (Ioo_reflect hμ₁) (neg_le_neg hμ)).2
  rw [alphaStarGWOneSided_reflect,
    grow_oneSided (Ioo_reflect hμ₀) (Ioo_reflect hμ₁) (neg_le_neg hμ),
    ← erealCEnvelope_coinBetLog_alphaStarGW_reflect hμ₀ hμ₁, ← grow_lowerOneSided hμ₀ hμ₁ hμ] at h1
  exact ⟨coinBetEVar_isEVariableFor_geMean hμ₀ ⟨(alphaStarGWOneSided_mem_Ioo hμ₀ hμ₁).1.le,
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hμ)
      (mul_pos (sub_pos.mpr hμ₀.1) (sub_pos.mpr hμ₀.2)).le⟩, sInf_ltMeanHyp_ePower_reflect.trans h1⟩

/-- Uniqueness of the GROW betting parameter among `negBetInterval b μ₀`. -/
theorem eq_alphaStarGWOneSided_of_isGROWEVar_lower {a b μ₀ μ₁ α : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) (hμ : μ₁ ≤ μ₀) (hα : α ∈ negBetInterval b μ₀)
    (hGROW : IsGROWEVar (geMeanHyp a b μ₀) (ltMeanHyp a b μ₁) (coinBetEVar μ₀ α)) :
    α = alphaStarGWOneSided a b μ₀ μ₁ := by
  by_contra hne
  have heq := hGROW.2
  rw [sInf_ltMeanHyp_ePower_reflect, sInf_gtMeanHyp_ePower_coinBetEVar
    (Ioo_reflect hμ₀) (Ioo_reflect hμ₁) (negBetInterval_reflect_iff.mp hα),
    grow_lowerOneSided hμ₀ hμ₁ hμ] at heq
  have hlt := erealCEnvelope_coinBetLog_lt_alphaStarGW (Ioo_reflect hμ₀) (Ioo_reflect hμ₁)
    (posBetInterval_subset_betInterval (Ioo_reflect hμ₀).2 (negBetInterval_reflect_iff.mp hα))
    (fun h ↦ hne (by rw [alphaStarGWOneSided_reflect] at h; linarith))
  rw [heq, erealCEnvelope_coinBetLog_alphaStarGW_reflect hμ₀ hμ₁] at hlt
  exact lt_irrefl _ hlt

/-- REGROW value for the symmetric lower-bounded testing problem `geMeanHyp a b μ₀` vs
`ltMeanHyp a b μ₁` (`μ₁ ≤ μ₀`, Appendix E, Theorem 2(b)). -/
theorem regrow_lowerOneSided {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b) (hμ₁ : μ₁ ∈ Set.Ioo a b)
    (hμ : μ₁ ≤ μ₀) :
    regrow (geMeanHyp a b μ₀) (ltMeanHyp a b μ₁) =
      coinBetLogRatio μ₀ (alphaStarRGWLower a b μ₀ μ₁) (alphaMin b μ₀)
        ⟨a, left_mem_Icc.mpr (hμ₀.1.trans hμ₀.2).le⟩ := by
  rw [regrow_eq_sSup_of_domination (𝒞 := { E | ∃ α ∈ negBetInterval b μ₀, E = coinBetEVar μ₀ α })
      (fun _ ⟨α, hα, hE⟩ ↦ hE ▸ coinBetEVar_isEVariableFor_geMean hμ₀ hα)
      (fun E hE ↦ by let ⟨α, hα, hle⟩ := cor_onesided_ge hμ₀ hE; exact ⟨_, ⟨α, hα, rfl⟩, hle⟩),
    sSup_negBet_reflect_eq (G := fun E ↦ sInf { s : EReal | ∃ Q ∈ gtMeanHyp (-b) (-a) (-μ₁),
        s = ePower Q E - gro (leMeanHyp (-b) (-a) (-μ₀)) Q })
      (fun _ ↦ sInf_ltMeanHyp_regrow_reflect),
    ← regrow_eq_sSup_of_domination
      (𝒞 := { E | ∃ α ∈ posBetInterval (-b) (-μ₀), E = coinBetEVar (-μ₀) α })
      (fun _ ⟨α, hα, hE⟩ ↦ hE ▸ coinBetEVar_isEVariableFor_leMean (Ioo_reflect hμ₀) hα)
      (fun E hE ↦ by
        let ⟨α, hα, hle⟩ := cor_onesided (Ioo_reflect hμ₀) hE; exact ⟨_, ⟨α, hα, rfl⟩, hle⟩),
    regrow_oneSided (Ioo_reflect hμ₀) (Ioo_reflect hμ₁) (neg_le_neg hμ),
    alphaStarRGWOneSided_reflect, ← coinBetLogRatio_left_reflect (hμ₀.1.trans hμ₀.2).le]

/-- REGROW e-variable for `geMeanHyp a b μ₀` against `ltMeanHyp a b μ₁` (`μ₁ ≤ μ₀`,
Appendix E, Theorem 2(b)). -/
theorem isREGROWEVar_lowerOneSided {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b) (hμ₁ : μ₁ ∈ Set.Ioo a b)
    (hμ : μ₁ ≤ μ₀) :
    IsREGROWEVar (geMeanHyp a b μ₀) (ltMeanHyp a b μ₁)
      (coinBetEVar μ₀ (alphaStarRGWLower a b μ₀ μ₁)) := by
  have h1 := (isREGROWEVar_oneSided (Ioo_reflect hμ₀) (Ioo_reflect hμ₁) (neg_le_neg hμ)).2
  rw [regrow_oneSided (Ioo_reflect hμ₀) (Ioo_reflect hμ₁) (neg_le_neg hμ),
    alphaStarRGWOneSided_reflect, ← coinBetLogRatio_left_reflect (hμ₀.1.trans hμ₀.2).le,
    ← regrow_lowerOneSided hμ₀ hμ₁ hμ] at h1
  exact ⟨coinBetEVar_isEVariableFor_geMean hμ₀
    ⟨(alphaStarRGWLower_mem_Ioo hμ₀ hμ₁).1.le, (alphaStarRGWLower_neg hμ₀ hμ₁ hμ).le⟩,
    sInf_ltMeanHyp_regrow_reflect.trans h1⟩

/-- Uniqueness of the REGROW betting parameter among `negBetInterval b μ₀`. -/
theorem eq_alphaStarRGWLower_of_isREGROWEVar {a b μ₀ μ₁ α : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) (hμ : μ₁ ≤ μ₀) (hα : α ∈ negBetInterval b μ₀)
    (hREGROW : IsREGROWEVar (geMeanHyp a b μ₀) (ltMeanHyp a b μ₁) (coinBetEVar μ₀ α)) :
    α = alphaStarRGWLower a b μ₀ μ₁ := by
  by_contra hne
  have heq := hREGROW.2
  rw [sInf_ltMeanHyp_regrow_reflect, regrow_lowerOneSided hμ₀ hμ₁ hμ,
    coinBetLogRatio_left_reflect (hμ₀.1.trans hμ₀.2).le, ← alphaStarRGWOneSided_reflect] at heq
  have hlt := regrow_obj_oneSided_lt_opt (Ioo_reflect hμ₀) (Ioo_reflect hμ₁) (neg_le_neg hμ)
    (negBetInterval_reflect_iff.mp hα)
    (fun h ↦ hne (by rw [alphaStarRGWOneSided_reflect] at h; linarith))
  rw [heq] at hlt; exact lt_irrefl _ hlt

end SymmetricLowerOneSided

end Papers.arxiv_2601_11347
