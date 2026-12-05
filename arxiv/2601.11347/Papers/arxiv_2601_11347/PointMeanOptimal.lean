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

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Optimal GROW and REGROW E-Variables for Point-Mean Testing (arXiv:2601.11347)

Formalizes Section 3 (`\label{Sec:Results}`, Theorem 1(a) `\label{thm:master_thm}`,
`\label{eq:GROW_betting_parameter}`), Appendix D (proof of Theorem 1(a)), and Appendix E
(Theorem 2(a) `\label{thm:master_thm_reversed}` for $\mu_1 < \mu_0$) of Sebastian Arnold and
Eugenio Clerico, *"Optimal e-values for testing the mean of a bounded random variable against a
composite alternative"* (`arXiv:2601.11347` v2), characterizing the unique GROW and REGROW
e-variables for testing $\mathcal{P} = \{P \mid \mathbb{E}_P[X] = \mu_0\}$ against
$\mathcal{Q} = \{Q \mid \mathbb{E}_Q[X] = \mu_1\}$ for $\mu_0, \mu_1 \in (a, b)$.

## Main declarations

- **GROW betting parameter and Theorem 1(a) / Theorem 2(a) (GROW)**:
  `alphaStarGW`, `alphaStarGW_def`, `alphaStarGW_self`, `alphaStarGW_zero`, `alphaStarGW_mem_Ioo`,
  `alphaStarGW_mem_betInterval`, `alphaStarGW_pos`, `alphaStarGW_neg`,
  `erealCEnvelope_coinBetLog_Ioo_eq`, `erealCEnvelope_coinBetLog_alphaStarGW`,
  `erealCEnvelope_coinBetLog_lt_alphaStarGW`, `grow_pointMeanHyp`, `isGROWEVar_pointMeanHyp`,
  `isGROWEVar_pointMeanHyp_unique`.
- **REGROW betting parameter and Theorem 1(a) / Theorem 2(a) (REGROW)**:
  `existsUnique_alphaStarRGWPoint_gt`, `existsUnique_alphaStarRGWPoint_lt`, `alphaStarRGWPoint`,
  `alphaStarRGWPoint_spec_gt`, `alphaStarRGWPoint_unique_gt`, `alphaStarRGWPoint_spec_lt`,
  `alphaStarRGWPoint_unique_lt`, `alphaStarRGWPoint_self`, `alphaStarRGWPoint_mem_Ioo`,
  `alphaStarRGWPoint_mem_betInterval`, `regrow_pointMeanHyp_gt`, `regrow_pointMeanHyp_lt`,
  `regrow_pointMeanHyp_self`, `isREGROWEVar_pointMeanHyp`, `isREGROWEVar_pointMeanHyp_unique`.

## Source correspondence

`arXiv.tex` (`arXiv:2601.11347` v2):
- **Section 3, Theorem 1(a) (`\label{thm:master_thm}`, `\label{eq:GROW_betting_parameter}`),
  Appendix D, and Appendix E (`\label{thm:master_thm_reversed}`)**:
  `alphaStarGW`, `alphaStarGW_mem_Ioo`, `grow_pointMeanHyp`, `isGROWEVar_pointMeanHyp`,
  `isGROWEVar_pointMeanHyp_unique`, `existsUnique_alphaStarRGWPoint_gt`,
  `existsUnique_alphaStarRGWPoint_lt`, `alphaStarRGWPoint`, `regrow_pointMeanHyp_gt`,
  `regrow_pointMeanHyp_lt`, `regrow_pointMeanHyp_self`, `isREGROWEVar_pointMeanHyp`,
  `isREGROWEVar_pointMeanHyp_unique`.
-/

@[expose] public section

namespace Papers.arxiv_2601_11347

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### GROW optimal betting parameter `α*_GW` -/

section AlphaStarGW

/-- Optimal GROW coin-betting parameter `α*_GW = (μ₁ - μ₀) / ((μ₀ - a)(b - μ₀))` (Eq. (7)) for
testing `pointMeanHyp a b μ₀` against `pointMeanHyp a b μ₁`. -/
noncomputable def alphaStarGW (a b μ₀ μ₁ : ℝ) : ℝ :=
  (μ₁ - μ₀) / ((μ₀ - a) * (b - μ₀))

/-- Definitional expansion of `alphaStarGW`. -/
lemma alphaStarGW_def (a b μ₀ μ₁ : ℝ) :
    alphaStarGW a b μ₀ μ₁ = (μ₁ - μ₀) / ((μ₀ - a) * (b - μ₀)) := rfl

/-- When `μ₁ = μ₀`, `alphaStarGW a b μ₀ μ₀ = 0`. -/
@[simp, grind =]
lemma alphaStarGW_self (a b μ₀ : ℝ) : alphaStarGW a b μ₀ μ₀ = 0 := by
  simp [alphaStarGW_def]

/-- When `μ₁ = μ₀`, `alphaStarGW a b μ₀ μ₁ = 0`. -/
lemma alphaStarGW_zero {a b μ₀ μ₁ : ℝ} (h : μ₁ = μ₀) : alphaStarGW a b μ₀ μ₁ = 0 := by
  rw [h, alphaStarGW_self]

/-- For `μ₀, μ₁ ∈ (a, b)`, `alphaStarGW a b μ₀ μ₁` lies in `(alphaMin b μ₀, alphaMax a μ₀)`. -/
theorem alphaStarGW_mem_Ioo {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b) (hμ₁ : μ₁ ∈ Set.Ioo a b) :
    alphaStarGW a b μ₀ μ₁ ∈ Set.Ioo (alphaMin b μ₀) (alphaMax a μ₀) := by
  obtain ⟨haμ₀, hμ₀b⟩ := Set.mem_Ioo.mp hμ₀
  obtain ⟨haμ₁, hμ₁b⟩ := Set.mem_Ioo.mp hμ₁
  have h1 : 0 < μ₀ - a := sub_pos.mpr haμ₀
  have h2 : 0 < b - μ₀ := sub_pos.mpr hμ₀b
  have hden : 0 < (μ₀ - a) * (b - μ₀) := mul_pos h1 h2
  refine ⟨?_, ?_⟩
  · rw [alphaMin_def, alphaStarGW_def, ← neg_sub b μ₀, inv_neg, ← one_div, lt_div_iff₀ hden]
    have hmul : -(1 / (b - μ₀)) * ((μ₀ - a) * (b - μ₀)) = -(μ₀ - a) := by
      field_simp [h1.ne', h2.ne']
    linarith
  · rw [alphaMax_def, alphaStarGW_def, ← one_div, div_lt_iff₀ hden]
    have hmul : (1 / (μ₀ - a)) * ((μ₀ - a) * (b - μ₀)) = b - μ₀ := by
      field_simp [h1.ne', h2.ne']
    linarith

/-- For `μ₀, μ₁ ∈ (a, b)`, `alphaStarGW a b μ₀ μ₁` belongs to `betInterval a b μ₀`. -/
theorem alphaStarGW_mem_betInterval {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) : alphaStarGW a b μ₀ μ₁ ∈ betInterval a b μ₀ :=
  Set.Ioo_subset_Icc_self (alphaStarGW_mem_Ioo hμ₀ hμ₁)

/-- For `μ₀ ∈ (a, b)` and `μ₀ < μ₁`, `alphaStarGW a b μ₀ μ₁` is strictly positive. -/
theorem alphaStarGW_pos {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b) (hgt : μ₀ < μ₁) :
    0 < alphaStarGW a b μ₀ μ₁ := by
  obtain ⟨haμ₀, hμ₀b⟩ := Set.mem_Ioo.mp hμ₀
  exact div_pos (sub_pos.mpr hgt) (mul_pos (sub_pos.mpr haμ₀) (sub_pos.mpr hμ₀b))

/-- For `μ₀ ∈ (a, b)` and `μ₁ < μ₀`, `alphaStarGW a b μ₀ μ₁` is strictly negative. -/
theorem alphaStarGW_neg {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b) (hlt : μ₁ < μ₀) :
    alphaStarGW a b μ₀ μ₁ < 0 := by
  obtain ⟨haμ₀, hμ₀b⟩ := Set.mem_Ioo.mp hμ₀
  exact div_neg_of_neg_of_pos (sub_neg.mpr hlt) (mul_pos (sub_pos.mpr haμ₀) (sub_pos.mpr hμ₀b))

/-- Reflection symmetry `alphaStarGW (-b) (-a) (-μ₀) (-μ₁) = -alphaStarGW a b μ₀ μ₁`. -/
lemma alphaStarGW_neg_symm (a b μ₀ μ₁ : ℝ) :
    alphaStarGW (-b) (-a) (-μ₀) (-μ₁) = -alphaStarGW a b μ₀ μ₁ := by
  simp only [alphaStarGW_def]; ring

end AlphaStarGW

/-! ### GROW optimality for point-mean alternatives (Theorem 1, first part) -/

section PointMeanGROW

private noncomputable def growObjReal (a b μ₀ μ₁ α : ℝ) : ℝ :=
  ((b - μ₁) / (b - a)) * Real.log (1 + α * (a - μ₀)) +
    ((μ₁ - a) / (b - a)) * Real.log (1 + α * (b - μ₀))

private lemma hasDerivAt_growObjReal {a b μ₀ μ₁ α : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hα : α ∈ Set.Ioo (alphaMin b μ₀) (alphaMax a μ₀)) :
    HasDerivAt (growObjReal a b μ₀ μ₁)
      (((μ₁ - μ₀) - α * ((μ₀ - a) * (b - μ₀))) /
        ((1 + α * (a - μ₀)) * (1 + α * (b - μ₀)))) α := by
  obtain ⟨haμ₀, hμ₀b⟩ := Set.mem_Ioo.mp hμ₀
  obtain ⟨hα_min, hα_max⟩ := Set.mem_Ioo.mp hα
  have hba : b - a ≠ 0 := (sub_pos.mpr (haμ₀.trans hμ₀b)).ne'
  have hua : 0 < 1 + α * (a - μ₀) := coinBetEVar_left_pos hμ₀ hα_max
  have hub : 0 < 1 + α * (b - μ₀) := coinBetEVar_right_pos hμ₀ hα_min
  have hd_a : HasDerivAt (fun z ↦ 1 + z * (a - μ₀)) (a - μ₀) α := by
    convert ((hasDerivAt_id α).mul_const (a - μ₀)).const_add 1 using 1
    · ext z; simp
    · ring
  have hd_b : HasDerivAt (fun z ↦ 1 + z * (b - μ₀)) (b - μ₀) α := by
    convert ((hasDerivAt_id α).mul_const (b - μ₀)).const_add 1 using 1
    · ext z; simp
    · ring
  have hder : ((b - μ₁) / (b - a)) * ((1 + α * (a - μ₀))⁻¹ * (a - μ₀)) +
      ((μ₁ - a) / (b - a)) * ((1 + α * (b - μ₀))⁻¹ * (b - μ₀)) =
      ((μ₁ - μ₀) - α * ((μ₀ - a) * (b - μ₀))) /
        ((1 + α * (a - μ₀)) * (1 + α * (b - μ₀))) := by
    field_simp [hba, hua.ne', hub.ne']; ring
  convert (((Real.hasDerivAt_log hua.ne').comp α hd_a).const_mul ((b - μ₁) / (b - a))).add
    (((Real.hasDerivAt_log hub.ne').comp α hd_b).const_mul ((μ₁ - a) / (b - a))) using 1
  · ext z; rfl
  · exact hder.symm

private lemma growObjReal_strictMonoOn {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) :
    StrictMonoOn (growObjReal a b μ₀ μ₁) (Set.Ioc (alphaMin b μ₀) (alphaStarGW a b μ₀ μ₁)) := by
  obtain ⟨haμ₀, hμ₀b⟩ := Set.mem_Ioo.mp hμ₀
  obtain ⟨_, hgw_max⟩ := Set.mem_Ioo.mp (alphaStarGW_mem_Ioo hμ₀ hμ₁)
  have hden : 0 < (μ₀ - a) * (b - μ₀) := mul_pos (sub_pos.mpr haμ₀) (sub_pos.mpr hμ₀b)
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioc _ _)
    (fun α hα ↦ (hasDerivAt_growObjReal hμ₀ ⟨hα.1, hα.2.trans_lt hgw_max⟩
      ).continuousAt.continuousWithinAt)
    (fun α hα ↦ by
      rw [interior_Ioc] at hα
      exact (hasDerivAt_growObjReal hμ₀ ⟨hα.1, hα.2.trans hgw_max⟩).hasDerivWithinAt)
    (fun α hα ↦ by
      rw [interior_Ioc] at hα
      refine div_pos ?_ (mul_pos (coinBetEVar_left_pos hμ₀ (hα.2.trans hgw_max))
        (coinBetEVar_right_pos hμ₀ hα.1))
      linarith [(lt_div_iff₀ hden).mp hα.2])

private lemma growObjReal_strictAntiOn {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) :
    StrictAntiOn (growObjReal a b μ₀ μ₁) (Set.Ico (alphaStarGW a b μ₀ μ₁) (alphaMax a μ₀)) := by
  obtain ⟨haμ₀, hμ₀b⟩ := Set.mem_Ioo.mp hμ₀
  obtain ⟨hgw_min, _⟩ := Set.mem_Ioo.mp (alphaStarGW_mem_Ioo hμ₀ hμ₁)
  have hden : 0 < (μ₀ - a) * (b - μ₀) := mul_pos (sub_pos.mpr haμ₀) (sub_pos.mpr hμ₀b)
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ico _ _)
    (fun α hα ↦ (hasDerivAt_growObjReal hμ₀ ⟨hgw_min.trans_le hα.1, hα.2⟩
      ).continuousAt.continuousWithinAt)
    (fun α hα ↦ by
      rw [interior_Ico] at hα
      exact (hasDerivAt_growObjReal hμ₀ ⟨hgw_min.trans hα.1, hα.2⟩).hasDerivWithinAt)
    (fun α hα ↦ by
      rw [interior_Ico] at hα
      refine div_neg_of_neg_of_pos ?_ (mul_pos (coinBetEVar_left_pos hμ₀ hα.2)
        (coinBetEVar_right_pos hμ₀ (hgw_min.trans hα.1)))
      linarith [(div_lt_iff₀ hden).mp hα.1])

private lemma growObjReal_lt_alphaStarGW {a b μ₀ μ₁ α : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) (hα : α ∈ Set.Ioo (alphaMin b μ₀) (alphaMax a μ₀))
    (hne : α ≠ alphaStarGW a b μ₀ μ₁) :
    growObjReal a b μ₀ μ₁ α < growObjReal a b μ₀ μ₁ (alphaStarGW a b μ₀ μ₁) := by
  obtain ⟨hgw_min, hgw_max⟩ := Set.mem_Ioo.mp (alphaStarGW_mem_Ioo hμ₀ hμ₁)
  obtain ⟨hα_min, hα_max⟩ := Set.mem_Ioo.mp hα
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact growObjReal_strictMonoOn hμ₀ hμ₁ ⟨hα_min, hlt.le⟩ ⟨hgw_min, le_rfl⟩ hlt
  · exact growObjReal_strictAntiOn hμ₀ hμ₁ ⟨le_rfl, hgw_max⟩ ⟨hgt.le, hα_max⟩ hgt

private lemma growObjReal_le_alphaStarGW {a b μ₀ μ₁ α : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) (hα : α ∈ Set.Ioo (alphaMin b μ₀) (alphaMax a μ₀)) :
    growObjReal a b μ₀ μ₁ α ≤ growObjReal a b μ₀ μ₁ (alphaStarGW a b μ₀ μ₁) := by
  rcases eq_or_ne α (alphaStarGW a b μ₀ μ₁) with rfl | hne
  · exact le_rfl
  · exact (growObjReal_lt_alphaStarGW hμ₀ hμ₁ hα hne).le

private lemma growObjReal_alphaStarGW_eq {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b) :
    growObjReal a b μ₀ μ₁ (alphaStarGW a b μ₀ μ₁) =
      ((b - μ₁) / (b - a)) * Real.log ((b - μ₁) / (b - μ₀)) +
        ((μ₁ - a) / (b - a)) * Real.log ((μ₁ - a) / (μ₀ - a)) := by
  obtain ⟨haμ₀, hμ₀b⟩ := Set.mem_Ioo.mp hμ₀
  have h1 : μ₀ - a ≠ 0 := (sub_pos.mpr haμ₀).ne'
  have h2 : b - μ₀ ≠ 0 := (sub_pos.mpr hμ₀b).ne'
  have ha_eq : 1 + alphaStarGW a b μ₀ μ₁ * (a - μ₀) = (b - μ₁) / (b - μ₀) := by
    rw [alphaStarGW_def]; field_simp [h1, h2]; ring
  have hb_eq : 1 + alphaStarGW a b μ₀ μ₁ * (b - μ₀) = (μ₁ - a) / (μ₀ - a) := by
    rw [alphaStarGW_def]; field_simp [h1, h2]; ring
  rw [growObjReal, ha_eq, hb_eq]

/-- For `α ∈ (alphaMin b μ₀, alphaMax a μ₀)` and `μ₀, μ₁ ∈ (a, b)`, the extended convex envelope
of `coinBetLog μ₀ α` at `μ₁` equals `((b - μ₁)/(b - a)) log(1 + α(a - μ₀)) +
((μ₁ - a)/(b - a)) log(1 + α(b - μ₀))`. -/
theorem erealCEnvelope_coinBetLog_Ioo_eq {a b μ₀ μ₁ α : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) (hα : α ∈ Set.Ioo (alphaMin b μ₀) (alphaMax a μ₀)) :
    erealCEnvelope (coinBetLog μ₀ α) ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ =
      (((b - μ₁) / (b - a) * Real.log (1 + α * (a - μ₀)) +
        (μ₁ - a) / (b - a) * Real.log (1 + α * (b - μ₀)) : ℝ) : EReal) := by
  obtain ⟨hα_min, hα_max⟩ := Set.mem_Ioo.mp hα
  rw [erealCEnvelope_coinBetLog hμ₀ ⟨hα_min.le, hα_max.le⟩ _,
    coinBetLog_def, coinBetLog_def,
    erealLog_of_pos (coinBetEVar_left_pos hμ₀ hα_max),
    erealLog_of_pos (coinBetEVar_right_pos hμ₀ hα_min)]
  norm_cast

/-- Closed-form evaluation of `erealCEnvelope (coinBetLog μ₀ (alphaStarGW a b μ₀ μ₁))` at `μ₁`. -/
theorem erealCEnvelope_coinBetLog_alphaStarGW {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) :
    erealCEnvelope (coinBetLog μ₀ (alphaStarGW a b μ₀ μ₁)) ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ =
      (((b - μ₁) / (b - a) * Real.log ((b - μ₁) / (b - μ₀)) +
        (μ₁ - a) / (b - a) * Real.log ((μ₁ - a) / (μ₀ - a)) : ℝ) : EReal) := by
  rw [erealCEnvelope_coinBetLog_Ioo_eq hμ₀ hμ₁ (alphaStarGW_mem_Ioo hμ₀ hμ₁)]
  exact congrArg (fun r : ℝ ↦ (r : EReal)) (growObjReal_alphaStarGW_eq hμ₀)

/-- Strict optimality of `alphaStarGW a b μ₀ μ₁` for `α ↦ erealCEnvelope (coinBetLog μ₀ α) μ₁`
across `betInterval a b μ₀`. -/
theorem erealCEnvelope_coinBetLog_lt_alphaStarGW {a b μ₀ μ₁ α : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) (hα : α ∈ betInterval a b μ₀)
    (hne : α ≠ alphaStarGW a b μ₀ μ₁) :
    erealCEnvelope (coinBetLog μ₀ α) ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ <
      erealCEnvelope (coinBetLog μ₀ (alphaStarGW a b μ₀ μ₁))
        ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ := by
  obtain ⟨haμ₀, hμ₀b⟩ := Set.mem_Ioo.mp hμ₀
  obtain ⟨haμ₁, hμ₁b⟩ := Set.mem_Ioo.mp hμ₁
  have hab : a < b := haμ₀.trans hμ₀b
  have hgw := alphaStarGW_mem_Ioo hμ₀ hμ₁
  rcases (mem_betInterval_iff.mp hα).1.eq_or_lt with rfl | hgt_min
  · rw [erealCEnvelope_coinBetLog hμ₀ hα _,
      erealCEnvelope_coinBetLog_Ioo_eq hμ₀ hμ₁ hgw, coinBetLog_def, coinBetLog_def,
      coinBetEVar_alphaMin_right hμ₀, erealLog_zero,
      EReal.coe_mul_bot_of_pos (div_pos (sub_pos.mpr haμ₁) (sub_pos.mpr hab)), EReal.add_bot]
    exact EReal.bot_lt_coe _
  rcases (mem_betInterval_iff.mp hα).2.eq_or_lt with rfl | hlt_max
  · rw [erealCEnvelope_coinBetLog hμ₀ hα _,
      erealCEnvelope_coinBetLog_Ioo_eq hμ₀ hμ₁ hgw, coinBetLog_def, coinBetLog_def,
      coinBetEVar_alphaMax_left hμ₀, erealLog_zero,
      EReal.coe_mul_bot_of_pos (div_pos (sub_pos.mpr hμ₁b) (sub_pos.mpr hab)), EReal.bot_add]
    exact EReal.bot_lt_coe _
  rw [erealCEnvelope_coinBetLog_Ioo_eq hμ₀ hμ₁ ⟨hgt_min, hlt_max⟩,
    erealCEnvelope_coinBetLog_Ioo_eq hμ₀ hμ₁ hgw, EReal.coe_lt_coe_iff]
  exact growObjReal_lt_alphaStarGW hμ₀ hμ₁ ⟨hgt_min, hlt_max⟩ hne

/-- **Theorem 1 (GROW value)**: for `μ₀, μ₁ ∈ (a, b)`, the GROW optimal worst-case growth rate
for testing `pointMeanHyp a b μ₀` against `pointMeanHyp a b μ₁` equals
`((b - μ₁)/(b - a)) log((b - μ₁)/(b - μ₀)) + ((μ₁ - a)/(b - a)) log((μ₁ - a)/(μ₀ - a))`. -/
theorem grow_pointMeanHyp {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b) (hμ₁ : μ₁ ∈ Set.Ioo a b) :
    grow (pointMeanHyp a b μ₀) (pointMeanHyp a b μ₁) =
      (((b - μ₁) / (b - a) * Real.log ((b - μ₁) / (b - μ₀)) +
        (μ₁ - a) / (b - a) * Real.log ((μ₁ - a) / (μ₀ - a)) : ℝ) : EReal) := by
  have hμ₁_icc : μ₁ ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hμ₁
  let 𝒞 : Set (Set.Icc a b → ℝ) := { E | ∃ α ∈ betInterval a b μ₀, E = coinBetEVar μ₀ α }
  rw [grow_eq_sSup_of_domination (𝒞 := 𝒞)
    (fun _ ⟨α, hα, hE⟩ ↦ hE ▸ coinBetEVar_isEVariableFor_pointMean hμ₀ hα)
    (fun E hE ↦ let ⟨α, hα, hle⟩ := prop_coin_betting_optimal_class hμ₀ hE
      ⟨coinBetEVar μ₀ α, ⟨α, hα, rfl⟩, hle⟩)]
  refine le_antisymm (sSup_le ?_) ?_
  · rintro _ ⟨_, ⟨α, hα, rfl⟩, rfl⟩
    rw [sInf_pointMeanHyp_ePower_coinBetEVar hμ₁_icc,
      ← erealCEnvelope_coinBetLog_alphaStarGW hμ₀ hμ₁]
    rcases eq_or_ne α (alphaStarGW a b μ₀ μ₁) with rfl | hne
    · exact le_rfl
    · exact (erealCEnvelope_coinBetLog_lt_alphaStarGW hμ₀ hμ₁ hα hne).le
  · rw [← erealCEnvelope_coinBetLog_alphaStarGW hμ₀ hμ₁,
      ← sInf_pointMeanHyp_ePower_coinBetEVar hμ₁_icc]
    exact le_sSup ⟨coinBetEVar μ₀ (alphaStarGW a b μ₀ μ₁),
      ⟨alphaStarGW a b μ₀ μ₁, alphaStarGW_mem_betInterval hμ₀ hμ₁, rfl⟩, rfl⟩

/-- **Theorem 1 (GROW e-variable)**: `coinBetEVar μ₀ (alphaStarGW a b μ₀ μ₁)` is a GROW
e-variable for testing `pointMeanHyp a b μ₀` against `pointMeanHyp a b μ₁`. -/
theorem isGROWEVar_pointMeanHyp {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) :
    IsGROWEVar (pointMeanHyp a b μ₀) (pointMeanHyp a b μ₁)
      (coinBetEVar μ₀ (alphaStarGW a b μ₀ μ₁)) := by
  refine ⟨coinBetEVar_isEVariableFor_pointMean hμ₀ (alphaStarGW_mem_betInterval hμ₀ hμ₁), ?_⟩
  rw [sInf_pointMeanHyp_ePower_coinBetEVar (Set.Ioo_subset_Icc_self hμ₁),
    erealCEnvelope_coinBetLog_alphaStarGW hμ₀ hμ₁, grow_pointMeanHyp hμ₀ hμ₁]

/-- **Theorem 1 (GROW uniqueness in the coin-betting class)**: `alphaStarGW a b μ₀ μ₁` is the
unique parameter in `betInterval a b μ₀` yielding a GROW e-variable. -/
theorem isGROWEVar_pointMeanHyp_unique {a b μ₀ μ₁ α : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) (hα : α ∈ betInterval a b μ₀)
    (hgrow : IsGROWEVar (pointMeanHyp a b μ₀) (pointMeanHyp a b μ₁) (coinBetEVar μ₀ α)) :
    α = alphaStarGW a b μ₀ μ₁ := by
  by_contra hne
  have hlt := erealCEnvelope_coinBetLog_lt_alphaStarGW hμ₀ hμ₁ hα hne
  rw [← sInf_pointMeanHyp_ePower_coinBetEVar (Set.Ioo_subset_Icc_self hμ₁), hgrow.2,
    grow_pointMeanHyp hμ₀ hμ₁, ← erealCEnvelope_coinBetLog_alphaStarGW hμ₀ hμ₁] at hlt
  exact lt_irrefl _ hlt

end PointMeanGROW

/-! ### Reflection symmetry `(a, b, μ₀, μ₁, α) ↦ (-b, -a, -μ₀, -μ₁, -α)` -/

section ReflectionSymmetry

private def negIcc {a b : ℝ} (x : Set.Icc a b) : Set.Icc (-b) (-a) :=
  ⟨-(x : ℝ), neg_le_neg x.2.2, neg_le_neg x.2.1⟩

private def negIcc' {a b : ℝ} (y : Set.Icc (-b) (-a)) : Set.Icc a b :=
  ⟨-(y : ℝ), le_neg.mp y.2.2, neg_le.mp y.2.1⟩

private lemma measurable_negIcc {a b : ℝ} : Measurable (negIcc (a := a) (b := b)) :=
  (continuous_subtype_val.neg.subtype_mk _).measurable

private lemma measurable_negIcc' {a b : ℝ} : Measurable (negIcc' (a := a) (b := b)) :=
  (continuous_subtype_val.neg.subtype_mk _).measurable

private noncomputable def pushNegProbMeas {a b : ℝ} (Q : ProbabilityMeasure (Set.Icc a b)) :
    ProbabilityMeasure (Set.Icc (-b) (-a)) :=
  have : IsProbabilityMeasure ((Q : Measure (Set.Icc a b)).map negIcc) :=
    ⟨by rw [Measure.map_apply measurable_negIcc MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  ((Q : Measure (Set.Icc a b)).map negIcc).toProbabilityMeasure

private noncomputable def pushNegProbMeas' {a b : ℝ} (Q : ProbabilityMeasure (Set.Icc (-b) (-a))) :
    ProbabilityMeasure (Set.Icc a b) :=
  have : IsProbabilityMeasure ((Q : Measure (Set.Icc (-b) (-a))).map negIcc') :=
    ⟨by rw [Measure.map_apply measurable_negIcc' MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  ((Q : Measure (Set.Icc (-b) (-a))).map negIcc').toProbabilityMeasure

private lemma probMean_pushNegProbMeas {a b : ℝ} (Q : ProbabilityMeasure (Set.Icc a b)) :
    probMean (pushNegProbMeas Q) = -probMean Q := by
  rw [probMean_def, probMean_def]
  change ∫ y, (y : ℝ) ∂((Q : Measure (Set.Icc a b)).map negIcc) =
    -∫ x, (x : ℝ) ∂(Q : Measure (Set.Icc a b))
  rw [integral_map measurable_negIcc.aemeasurable continuous_subtype_val.aestronglyMeasurable]
  simp only [negIcc, integral_neg]

private lemma probMean_pushNegProbMeas' {a b : ℝ} (Q : ProbabilityMeasure (Set.Icc (-b) (-a))) :
    probMean (pushNegProbMeas' Q) = -probMean Q := by
  rw [probMean_def, probMean_def]
  change ∫ y, (y : ℝ) ∂((Q : Measure (Set.Icc (-b) (-a))).map negIcc') =
    -∫ x, (x : ℝ) ∂(Q : Measure (Set.Icc (-b) (-a)))
  rw [integral_map measurable_negIcc'.aemeasurable continuous_subtype_val.aestronglyMeasurable]
  simp only [negIcc', integral_neg]

private lemma eExpectation_pushNegProbMeas {a b : ℝ} (Q : ProbabilityMeasure (Set.Icc a b))
    {g : Set.Icc (-b) (-a) → EReal} (hg : Measurable g) :
    eExpectation (pushNegProbMeas Q) g = eExpectation Q (g ∘ negIcc) := by
  have hneg : Measurable fun y ↦ (-g y).toENNReal := hg.neg.ereal_toENNReal
  dsimp only [eExpectation_def, pushNegProbMeas]
  rw [Measure.coe_toProbabilityMeasure, lintegral_map hg.ereal_toENNReal measurable_negIcc,
    lintegral_map hneg measurable_negIcc]; rfl

private lemma eExpectation_pushNegProbMeas' {a b : ℝ} (Q : ProbabilityMeasure (Set.Icc (-b) (-a)))
    {g : Set.Icc a b → EReal} (hg : Measurable g) :
    eExpectation (pushNegProbMeas' Q) g = eExpectation Q (g ∘ negIcc') := by
  have hneg : Measurable fun y ↦ (-g y).toENNReal := hg.neg.ereal_toENNReal
  dsimp only [eExpectation_def, pushNegProbMeas']
  rw [Measure.coe_toProbabilityMeasure, lintegral_map hg.ereal_toENNReal measurable_negIcc',
    lintegral_map hneg measurable_negIcc']; rfl

private lemma alphaMin_neg_symm (a μ₀ : ℝ) : alphaMin (-a) (-μ₀) = -alphaMax a μ₀ := by
  rw [alphaMin_def, alphaMax_def, show -μ₀ - -a = -(μ₀ - a) by ring, inv_neg]

private lemma alphaMax_neg_symm (b μ₀ : ℝ) : alphaMax (-b) (-μ₀) = -alphaMin b μ₀ := by
  rw [alphaMax_def, alphaMin_def, show -μ₀ - -b = -(μ₀ - b) by ring, inv_neg]

private lemma neg_mem_betInterval_iff {a b μ₀ α : ℝ} :
    -α ∈ betInterval (-b) (-a) (-μ₀) ↔ α ∈ betInterval a b μ₀ := by
  simp only [mem_betInterval_iff, alphaMin_neg_symm, alphaMax_neg_symm, neg_le_neg_iff]
  exact and_comm

private lemma coinBetEVar_neg_symm {a b : ℝ} (μ₀ α : ℝ) (x : Set.Icc a b) :
    coinBetEVar (-μ₀) (-α) (negIcc x) = coinBetEVar μ₀ α x := by
  simp only [coinBetEVar_def, negIcc]; ring

private lemma coinBetLogRatio_neg_symm {a b : ℝ} (μ₀ α β : ℝ) (x : Set.Icc a b) :
    coinBetLogRatio (-μ₀) (-α) (-β) (negIcc x) = coinBetLogRatio μ₀ α β x := by
  simp only [coinBetLogRatio_def, coinBetEVar_neg_symm]

private lemma coinBetLinearInterp_neg_symm {a b : ℝ} (μ₀ α β : ℝ) (x : Set.Icc a b) :
    coinBetLinearInterp (-μ₀) (-α) (-β) (negIcc x) = coinBetLinearInterp μ₀ α β x := by
  have ha : (⟨-b, left_mem_Icc.mpr (neg_le_neg (x.2.1.trans x.2.2))⟩ : Set.Icc (-b) (-a)) =
      negIcc ⟨b, right_mem_Icc.mpr (x.2.1.trans x.2.2)⟩ := rfl
  have hb : (⟨-a, right_mem_Icc.mpr (neg_le_neg (x.2.1.trans x.2.2))⟩ : Set.Icc (-b) (-a)) =
      negIcc ⟨a, left_mem_Icc.mpr (x.2.1.trans x.2.2)⟩ := rfl
  rw [coinBetLinearInterp_def, coinBetLinearInterp_def, ha, hb,
    coinBetLogRatio_neg_symm, coinBetLogRatio_neg_symm]
  dsimp only [negIcc]
  have hw1 : (-a - -(x : ℝ)) / (-a - -b) = ((x : ℝ) - a) / (b - a) := by ring
  have hw2 : (-(x : ℝ) - -b) / (-a - -b) = (b - (x : ℝ)) / (b - a) := by ring
  rw [hw1, hw2, add_comm]

private lemma erealCEnvelope_coinBetLogRatio_neg_symm {a b : ℝ} (μ₀ α β : ℝ)
    (x : Set.Icc a b) :
    erealCEnvelope (coinBetLogRatio (-μ₀) (-α) (-β)) (negIcc x) =
      erealCEnvelope (coinBetLogRatio μ₀ α β) x := by
  refine le_antisymm (le_sInf ?_) (le_sInf ?_)
  · rintro _ ⟨Q, hQ, rfl⟩
    refine (erealCEnvelope_le_eExpectation (coinBetLogRatio (-μ₀) (-α) (-β)) (negIcc x)
      (Q := pushNegProbMeas Q) ?_).trans ?_
    · rw [probMean_pushNegProbMeas, hQ]; rfl
    · rw [eExpectation_pushNegProbMeas _ (measurable_coinBetLogRatio _ _ _)]
      exact le_of_eq (by congr 1; exact funext (coinBetLogRatio_neg_symm μ₀ α β))
  · rintro _ ⟨Q', hQ', rfl⟩
    refine (erealCEnvelope_le_eExpectation (coinBetLogRatio μ₀ α β) x
      (Q := pushNegProbMeas' Q') ?_).trans ?_
    · rw [probMean_pushNegProbMeas', hQ']; simp [negIcc]
    · rw [eExpectation_pushNegProbMeas' _ (measurable_coinBetLogRatio _ _ _)]
      refine le_of_eq (by
        congr 1; ext y; simp [negIcc', coinBetLogRatio_def, coinBetEVar_def]; ring)

private lemma sInf_envelope_neg_symm {a b μ₀ α μ₁ : ℝ} (hμ₁ : μ₁ ∈ Set.Icc a b) :
    sInf { s : EReal | ∃ β ∈ betInterval (-b) (-a) (-μ₀),
        s = erealCEnvelope (coinBetLogRatio (-μ₀) (-α) β)
          ⟨-μ₁, neg_le_neg hμ₁.2, neg_le_neg hμ₁.1⟩ } =
      sInf { s : EReal | ∃ β ∈ betInterval a b μ₀,
        s = erealCEnvelope (coinBetLogRatio μ₀ α β) ⟨μ₁, hμ₁⟩ } := by
  refine le_antisymm (le_sInf ?_) (le_sInf ?_)
  · rintro _ ⟨β, hβ, rfl⟩
    exact (sInf_le (s := { s : EReal | ∃ β ∈ betInterval (-b) (-a) (-μ₀),
      s = erealCEnvelope (coinBetLogRatio (-μ₀) (-α) β)
        ⟨-μ₁, neg_le_neg hμ₁.2, neg_le_neg hμ₁.1⟩ })
      ⟨-β, neg_mem_betInterval_iff.mpr hβ, rfl⟩).trans
      (erealCEnvelope_coinBetLogRatio_neg_symm μ₀ α β ⟨μ₁, hμ₁⟩).le
  · rintro _ ⟨β', hβ', rfl⟩
    refine (sInf_le (s := { s : EReal | ∃ β ∈ betInterval a b μ₀,
      s = erealCEnvelope (coinBetLogRatio μ₀ α β) ⟨μ₁, hμ₁⟩ })
      ⟨-β', neg_mem_betInterval_iff.mp (by rwa [neg_neg]), rfl⟩).trans ?_
    have heq := erealCEnvelope_coinBetLogRatio_neg_symm μ₀ α (-β') ⟨μ₁, hμ₁⟩
    rw [neg_neg] at heq; exact heq.ge

private lemma regrow_pointMeanHyp_eq_sSup {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) :
    regrow (pointMeanHyp a b μ₀) (pointMeanHyp a b μ₁) =
      sSup { r : EReal | ∃ α ∈ betInterval a b μ₀,
        r = sInf { s : EReal | ∃ β ∈ betInterval a b μ₀,
          s = erealCEnvelope (coinBetLogRatio μ₀ α β) ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ } } := by
  have hμ₁_icc : μ₁ ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hμ₁
  let 𝒞 : Set (Set.Icc a b → ℝ) := { E | ∃ α ∈ betInterval a b μ₀, E = coinBetEVar μ₀ α }
  rw [regrow_eq_sSup_of_domination (𝒞 := 𝒞)
    (fun _ ⟨α, hα, hE⟩ ↦ hE ▸ coinBetEVar_isEVariableFor_pointMean hμ₀ hα)
    (fun E hE ↦ let ⟨α, hα, hle⟩ := prop_coin_betting_optimal_class hμ₀ hE
      ⟨coinBetEVar μ₀ α, ⟨α, hα, rfl⟩, hle⟩)]
  congr 1; ext r; simp only [Set.mem_ofPred_eq, 𝒞]
  constructor
  · rintro ⟨_, ⟨α, hα, rfl⟩, rfl⟩
    exact ⟨α, hα, sInf_pointMeanHyp_ePower_sub_gro_coinBetEVar hμ₀ hα hμ₁_icc⟩
  · rintro ⟨α, hα, rfl⟩
    exact ⟨coinBetEVar μ₀ α, ⟨α, hα, rfl⟩,
      (sInf_pointMeanHyp_ePower_sub_gro_coinBetEVar hμ₀ hα hμ₁_icc).symm⟩

private lemma regrow_pointMeanHyp_neg_symm {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) :
    regrow (pointMeanHyp (-b) (-a) (-μ₀)) (pointMeanHyp (-b) (-a) (-μ₁)) =
      regrow (pointMeanHyp a b μ₀) (pointMeanHyp a b μ₁) := by
  obtain ⟨haμ₀, hμ₀b⟩ := Set.mem_Ioo.mp hμ₀
  have hμ₀' : -μ₀ ∈ Set.Ioo (-b) (-a) := ⟨neg_lt_neg hμ₀b, neg_lt_neg haμ₀⟩
  obtain ⟨haμ₁, hμ₁b⟩ := Set.mem_Ioo.mp hμ₁
  have hμ₁' : -μ₁ ∈ Set.Ioo (-b) (-a) := ⟨neg_lt_neg hμ₁b, neg_lt_neg haμ₁⟩
  rw [regrow_pointMeanHyp_eq_sSup hμ₀' hμ₁', regrow_pointMeanHyp_eq_sSup hμ₀ hμ₁]
  refine le_antisymm (sSup_le ?_) (sSup_le ?_)
  · rintro _ ⟨α, hα, rfl⟩
    rw [← neg_neg α, sInf_envelope_neg_symm ⟨haμ₁.le, hμ₁b.le⟩]
    exact le_sSup ⟨-α, neg_mem_betInterval_iff.mp (by rwa [neg_neg]), rfl⟩
  · rintro _ ⟨α, hα, rfl⟩
    rw [← sInf_envelope_neg_symm ⟨haμ₁.le, hμ₁b.le⟩]
    exact le_sSup ⟨-α, neg_mem_betInterval_iff.mpr hα, rfl⟩

end ReflectionSymmetry

/-! ### REGROW optimal betting parameter `α*_RGW` (Eq. (8)) -/

section AlphaStarRGWPoint

private lemma coinBetEVar_pos_at_mean {a b μ₀ μ₁ α : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) (hα : α ∈ betInterval a b μ₀) :
    0 < 1 + α * (μ₁ - μ₀) :=
  coinBetEVar_pos_of_Ioo_x hμ₀ hα (x := ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩) hμ₁

private lemma coinBetLinearInterp_ioo_eq {a b μ₀ μ₁ α β : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) (hα : α ∈ Set.Ioo (alphaMin b μ₀) (alphaMax a μ₀))
    (hβ : β ∈ Set.Ioo (alphaMin b μ₀) (alphaMax a μ₀)) :
    coinBetLinearInterp μ₀ α β ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ =
      ((growObjReal a b μ₀ μ₁ α - growObjReal a b μ₀ μ₁ β : ℝ) : EReal) := by
  obtain ⟨hα_min, hα_max⟩ := Set.mem_Ioo.mp hα
  obtain ⟨hβ_min, hβ_max⟩ := Set.mem_Ioo.mp hβ
  have hua : 0 < 1 + α * (a - μ₀) := coinBetEVar_left_pos hμ₀ hα_max
  have hub : 0 < 1 + α * (b - μ₀) := coinBetEVar_right_pos hμ₀ hα_min
  have hva : 0 < 1 + β * (a - μ₀) := coinBetEVar_left_pos hμ₀ hβ_max
  have hvb : 0 < 1 + β * (b - μ₀) := coinBetEVar_right_pos hμ₀ hβ_min
  rw [coinBetLinearInterp_def, coinBetLogRatio_def, coinBetLogRatio_def,
    coinBetEVar_def, coinBetEVar_def, coinBetEVar_def, coinBetEVar_def,
    erealLogRatio_of_pos hua hva, erealLogRatio_of_pos hub hvb,
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff,
    Real.log_div hua.ne' hva.ne', Real.log_div hub.ne' hvb.ne']
  dsimp only [growObjReal]; ring

private noncomputable def lhsGt (a μ₀ μ₁ α : ℝ) : ℝ :=
  Real.log ((1 + α * (μ₁ - μ₀)) / (1 + alphaMax a μ₀ * (μ₁ - μ₀)))

private noncomputable def diffGt (a b μ₀ μ₁ α : ℝ) : ℝ :=
  lhsGt a μ₀ μ₁ α - (growObjReal a b μ₀ μ₁ α - growObjReal a b μ₀ μ₁ (alphaStarGW a b μ₀ μ₁))

private lemma lhsGt_strictMonoOn {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) (hgt : μ₀ < μ₁) :
    StrictMonoOn (lhsGt a μ₀ μ₁) (Set.Ico (alphaStarGW a b μ₀ μ₁) (alphaMax a μ₀)) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  obtain ⟨hgw_min, _⟩ := Set.mem_Ioo.mp (alphaStarGW_mem_Ioo hμ₀ hμ₁)
  have h1 := coinBetEVar_pos_at_mean hμ₀ hμ₁ ⟨hgw_min.le.trans hα₁.1, hα₁.2.le⟩
  have hden := coinBetEVar_pos_at_mean hμ₀ hμ₁ (alphaMax_mem_betInterval hμ₀)
  refine Real.log_lt_log (div_pos h1 hden) (div_lt_div_of_pos_right ?_ hden)
  nlinarith [sub_pos.mpr hgt]

private lemma diffGt_continuousOn {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) :
    ContinuousOn (diffGt a b μ₀ μ₁) (Set.Ico (alphaStarGW a b μ₀ μ₁) (alphaMax a μ₀)) := by
  intro α hα
  obtain ⟨hgw_min, _⟩ := Set.mem_Ioo.mp (alphaStarGW_mem_Ioo hμ₀ hμ₁)
  have hα_ioo : α ∈ Set.Ioo (alphaMin b μ₀) (alphaMax a μ₀) := ⟨hgw_min.trans_le hα.1, hα.2⟩
  have h1 := coinBetEVar_pos_at_mean hμ₀ hμ₁ (Set.Ioo_subset_Icc_self hα_ioo)
  have hden := coinBetEVar_pos_at_mean hμ₀ hμ₁ (alphaMax_mem_betInterval hμ₀)
  have hc1 : ContinuousAt (fun z ↦ 1 + z * (μ₁ - μ₀)) α := by fun_prop
  exact (((hc1.div_const _).log (div_pos h1 hden).ne').sub
    ((hasDerivAt_growObjReal hμ₀ hα_ioo).continuousAt.sub continuousAt_const)).continuousWithinAt

private lemma diffGt_strictMonoOn {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) (hgt : μ₀ < μ₁) :
    StrictMonoOn (diffGt a b μ₀ μ₁) (Set.Ico (alphaStarGW a b μ₀ μ₁) (alphaMax a μ₀)) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  have h1 := lhsGt_strictMonoOn hμ₀ hμ₁ hgt hα₁ hα₂ hlt
  have h2 := growObjReal_strictAntiOn hμ₀ hμ₁ hα₁ hα₂ hlt
  dsimp only [diffGt]; linarith

private lemma diffGt_alphaStarGW_neg {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) (hgt : μ₀ < μ₁) :
    diffGt a b μ₀ μ₁ (alphaStarGW a b μ₀ μ₁) < 0 := by
  have h1 := coinBetEVar_pos_at_mean hμ₀ hμ₁ (alphaStarGW_mem_betInterval hμ₀ hμ₁)
  have hden := coinBetEVar_pos_at_mean hμ₀ hμ₁ (alphaMax_mem_betInterval hμ₀)
  have hgw_max := (Set.mem_Ioo.mp (alphaStarGW_mem_Ioo hμ₀ hμ₁)).2
  have hquot : (1 + alphaStarGW a b μ₀ μ₁ * (μ₁ - μ₀)) /
      (1 + alphaMax a μ₀ * (μ₁ - μ₀)) < 1 := by
    rw [div_lt_one hden]; nlinarith [sub_pos.mpr hgt, hgw_max]
  have hlhs : lhsGt a μ₀ μ₁ (alphaStarGW a b μ₀ μ₁) < 0 := Real.log_neg (div_pos h1 hden) hquot
  dsimp only [diffGt]; linarith [sub_self (growObjReal a b μ₀ μ₁ (alphaStarGW a b μ₀ μ₁))]

private lemma exists_alpha_hi_diffGt_pos {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) (hgt : μ₀ < μ₁) :
    ∃ α_hi ∈ Set.Ioo (alphaStarGW a b μ₀ μ₁) (alphaMax a μ₀),
      0 < diffGt a b μ₀ μ₁ α_hi := by
  obtain ⟨haμ₀, hμ₀b⟩ := Set.mem_Ioo.mp hμ₀
  obtain ⟨haμ₁, hμ₁b⟩ := Set.mem_Ioo.mp hμ₁
  obtain ⟨hgw_min, hgw_max⟩ := Set.mem_Ioo.mp (alphaStarGW_mem_Ioo hμ₀ hμ₁)
  have hab : a < b := haμ₀.trans hμ₀b
  have hwa : 0 < (b - μ₁) / (b - a) := div_pos (sub_pos.mpr hμ₁b) (sub_pos.mpr hab)
  have hwb : 0 < (μ₁ - a) / (b - a) := div_pos (sub_pos.mpr haμ₁) (sub_pos.mpr hab)
  have hca : 0 < 1 + alphaStarGW a b μ₀ μ₁ * (a - μ₀) := coinBetEVar_left_pos hμ₀ hgw_max
  let c₀ := growObjReal a b μ₀ μ₁ (alphaStarGW a b μ₀ μ₁)
  let L₀ := lhsGt a μ₀ μ₁ (alphaStarGW a b μ₀ μ₁)
  let B := ((μ₁ - a) / (b - a)) * Real.log (1 + alphaMax a μ₀ * (b - μ₀))
  let M := (L₀ + c₀ - B - 1) / ((b - μ₁) / (b - a))
  let δ := min ((1 + alphaStarGW a b μ₀ μ₁ * (a - μ₀)) / 2) (Real.exp M)
  have hδ_pos : 0 < δ := lt_min (half_pos hca) (Real.exp_pos M)
  have hδ_lt_ca : δ < 1 + alphaStarGW a b μ₀ μ₁ * (a - μ₀) :=
    (min_le_left _ _).trans_lt (half_lt_self hca)
  let α_hi := alphaMax a μ₀ - δ / (μ₀ - a)
  have hμ₀a : 0 < μ₀ - a := sub_pos.mpr haμ₀
  have hα_lt_max : α_hi < alphaMax a μ₀ := sub_lt_self _ (div_pos hδ_pos hμ₀a)
  have h1a_eq : 1 + α_hi * (a - μ₀) = δ := by
    dsimp only [α_hi]; rw [alphaMax_def]; field_simp [hμ₀a.ne']; ring
  have hgw_lt_α : alphaStarGW a b μ₀ μ₁ < α_hi :=
    lt_of_mul_lt_mul_of_nonpos_right (by linarith) (sub_neg.mpr haμ₀).le
  refine ⟨α_hi, ⟨hgw_lt_α, hα_lt_max⟩, ?_⟩
  have hlhs_ge : L₀ ≤ lhsGt a μ₀ μ₁ α_hi :=
    (lhsGt_strictMonoOn hμ₀ hμ₁ hgt ⟨le_rfl, hgw_max⟩ ⟨hgw_lt_α.le, hα_lt_max⟩ hgw_lt_α).le
  have h1b_pos : 0 < 1 + α_hi * (b - μ₀) := coinBetEVar_right_pos hμ₀ (hgw_min.trans hgw_lt_α)
  have hlog_b : ((μ₁ - a) / (b - a)) * Real.log (1 + α_hi * (b - μ₀)) ≤ B :=
    mul_le_mul_of_nonneg_left
      (Real.log_le_log h1b_pos (by nlinarith [sub_pos.mpr hμ₀b])) hwb.le
  have hleM : Real.log δ ≤ M := by
    rw [← Real.exp_le_exp, Real.exp_log hδ_pos]; exact min_le_right _ _
  have hlog_a : ((b - μ₁) / (b - a)) * Real.log (1 + α_hi * (a - μ₀)) ≤ L₀ + c₀ - B - 1 := by
    rw [h1a_eq]
    have hmul := mul_le_mul_of_nonneg_left hleM hwa.le
    dsimp only [M] at hmul; rwa [mul_div_cancel₀ _ hwa.ne'] at hmul
  dsimp only [diffGt, growObjReal, c₀] at hlhs_ge hlog_a hlog_b ⊢; linarith

private lemma eq_eight_gt_iff {a b μ₀ μ₁ α : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) (hα : α ∈ Set.Ioo (alphaStarGW a b μ₀ μ₁) (alphaMax a μ₀)) :
    coinBetLogRatio μ₀ α (alphaMax a μ₀) ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ =
        coinBetLinearInterp μ₀ α (alphaStarGW a b μ₀ μ₁) ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ ↔
      diffGt a b μ₀ μ₁ α = 0 := by
  have hgw := alphaStarGW_mem_Ioo hμ₀ hμ₁
  obtain ⟨hgw_min, _⟩ := Set.mem_Ioo.mp hgw
  obtain ⟨hα_gt, hα_lt⟩ := Set.mem_Ioo.mp hα
  have hα_ioo : α ∈ Set.Ioo (alphaMin b μ₀) (alphaMax a μ₀) := ⟨hgw_min.trans hα_gt, hα_lt⟩
  have h1 := coinBetEVar_pos_at_mean hμ₀ hμ₁ (Set.Ioo_subset_Icc_self hα_ioo)
  have hden := coinBetEVar_pos_at_mean hμ₀ hμ₁ (alphaMax_mem_betInterval hμ₀)
  have hlhs_eq : coinBetLogRatio μ₀ α (alphaMax a μ₀) ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ =
      (lhsGt a μ₀ μ₁ α : EReal) := by
    rw [coinBetLogRatio_def, coinBetEVar_def, coinBetEVar_def, erealLogRatio_of_pos h1 hden]; rfl
  rw [hlhs_eq, coinBetLinearInterp_ioo_eq hμ₀ hμ₁ hα_ioo hgw,
    EReal.coe_eq_coe_iff, diffGt, sub_eq_zero]

/-- **Theorem 1 (existence and uniqueness of `α*_RGW` for `μ₁ > μ₀`)**: for `μ₀, μ₁ ∈ (a, b)` with
`μ₀ < μ₁`, there exists a unique `α ∈ (alphaStarGW a b μ₀ μ₁, alphaMax a μ₀)` satisfying
`F_{α, α_max}(μ₁) = G_{α, α*_GW}(μ₁)` (Eq. (8)). -/
theorem existsUnique_alphaStarRGWPoint_gt {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) (hgt : μ₀ < μ₁) :
    ∃! α ∈ Set.Ioo (alphaStarGW a b μ₀ μ₁) (alphaMax a μ₀),
      coinBetLogRatio μ₀ α (alphaMax a μ₀) ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ =
        coinBetLinearInterp μ₀ α (alphaStarGW a b μ₀ μ₁) ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ := by
  obtain ⟨α_hi, hα_hi, hpos⟩ := exists_alpha_hi_diffGt_pos hμ₀ hμ₁ hgt
  obtain ⟨hgw_lt, hhi_lt⟩ := Set.mem_Ioo.mp hα_hi
  have hneg := diffGt_alphaStarGW_neg hμ₀ hμ₁ hgt
  have hsub : Set.Icc (alphaStarGW a b μ₀ μ₁) α_hi ⊆
      Set.Ico (alphaStarGW a b μ₀ μ₁) (alphaMax a μ₀) := fun z hz ↦ ⟨hz.1, hz.2.trans_lt hhi_lt⟩
  obtain ⟨α, hα_icc, hzero⟩ := intermediate_value_Icc hgw_lt.le
    ((diffGt_continuousOn hμ₀ hμ₁).mono hsub) ⟨hneg.le, hpos.le⟩
  have hα_ne : α ≠ alphaStarGW a b μ₀ μ₁ := fun h ↦ by rw [h] at hzero; linarith
  have hα_ioo : α ∈ Set.Ioo (alphaStarGW a b μ₀ μ₁) (alphaMax a μ₀) :=
    ⟨lt_of_le_of_ne hα_icc.1 hα_ne.symm, hα_icc.2.trans_lt hhi_lt⟩
  refine ⟨α, ⟨hα_ioo, (eq_eight_gt_iff hμ₀ hμ₁ hα_ioo).mpr hzero⟩, ?_⟩
  rintro α' ⟨hα'_ioo, hα'_eq⟩
  obtain ⟨hα'_1, hα'_2⟩ := Set.mem_Ioo.mp hα'_ioo
  have hzero' := (eq_eight_gt_iff hμ₀ hμ₁ hα'_ioo).mp hα'_eq
  exact (diffGt_strictMonoOn hμ₀ hμ₁ hgt).injOn
    ⟨hα'_1.le, hα'_2⟩ ⟨hα_ioo.1.le, hα_ioo.2⟩ (hzero'.trans hzero.symm)

/-- **Theorem 1 (existence and uniqueness of `α*_RGW` for `μ₁ < μ₀`)**: for `μ₀, μ₁ ∈ (a, b)` with
`μ₁ < μ₀`, there exists a unique `α ∈ (alphaMin b μ₀, alphaStarGW a b μ₀ μ₁)` satisfying
`F_{α, α_min}(μ₁) = G_{α, α*_GW}(μ₁)`. -/
theorem existsUnique_alphaStarRGWPoint_lt {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) (hlt : μ₁ < μ₀) :
    ∃! α ∈ Set.Ioo (alphaMin b μ₀) (alphaStarGW a b μ₀ μ₁),
      coinBetLogRatio μ₀ α (alphaMin b μ₀) ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ =
        coinBetLinearInterp μ₀ α (alphaStarGW a b μ₀ μ₁) ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ := by
  obtain ⟨haμ₀, hμ₀b⟩ := Set.mem_Ioo.mp hμ₀
  obtain ⟨haμ₁, hμ₁b⟩ := Set.mem_Ioo.mp hμ₁
  have hμ₀' : -μ₀ ∈ Set.Ioo (-b) (-a) := ⟨neg_lt_neg hμ₀b, neg_lt_neg haμ₀⟩
  have hμ₁' : -μ₁ ∈ Set.Ioo (-b) (-a) := ⟨neg_lt_neg hμ₁b, neg_lt_neg haμ₁⟩
  obtain ⟨β, ⟨hβ_ioo, hβ_eq⟩, hβ_uniq⟩ :=
    existsUnique_alphaStarRGWPoint_gt hμ₀' hμ₁' (neg_lt_neg hlt)
  have hiff : ∀ α : ℝ,
      (α ∈ Set.Ioo (alphaMin b μ₀) (alphaStarGW a b μ₀ μ₁) ∧
        coinBetLogRatio μ₀ α (alphaMin b μ₀) ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ =
          coinBetLinearInterp μ₀ α (alphaStarGW a b μ₀ μ₁) ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩) ↔
      (-α ∈ Set.Ioo (alphaStarGW (-b) (-a) (-μ₀) (-μ₁)) (alphaMax (-b) (-μ₀)) ∧
        coinBetLogRatio (-μ₀) (-α) (alphaMax (-b) (-μ₀)) ⟨-μ₁, Set.Ioo_subset_Icc_self hμ₁'⟩ =
          coinBetLinearInterp (-μ₀) (-α) (alphaStarGW (-b) (-a) (-μ₀) (-μ₁))
            ⟨-μ₁, Set.Ioo_subset_Icc_self hμ₁'⟩) := by
    intro α
    rw [alphaMax_neg_symm, alphaStarGW_neg_symm,
      ← coinBetLogRatio_neg_symm μ₀ α (alphaMin b μ₀) ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩,
      ← coinBetLinearInterp_neg_symm μ₀ α (alphaStarGW a b μ₀ μ₁) ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩]
    refine and_congr ?_ Iff.rfl
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨neg_lt_neg h2, neg_lt_neg h1⟩,
      fun ⟨h1, h2⟩ ↦ ⟨neg_lt_neg_iff.mp h2, neg_lt_neg_iff.mp h1⟩⟩
  refine ⟨-β, (hiff (-β)).mpr (by simpa only [neg_neg] using And.intro hβ_ioo hβ_eq), ?_⟩
  intro α hα
  have hneg := hβ_uniq (-α) ((hiff α).mp hα)
  linarith

/-- Optimal REGROW coin-betting parameter `α*_RGW` (Theorem 1, Eq. (8)) for testing
`pointMeanHyp a b μ₀` against `pointMeanHyp a b μ₁`. -/
noncomputable def alphaStarRGWPoint (a b μ₀ μ₁ : ℝ) : ℝ := by
  classical
  exact if hgt : μ₀ ∈ Set.Ioo a b ∧ μ₁ ∈ Set.Ioo a b ∧ μ₀ < μ₁ then
    Classical.choose (existsUnique_alphaStarRGWPoint_gt hgt.1 hgt.2.1 hgt.2.2)
  else if hlt : μ₀ ∈ Set.Ioo a b ∧ μ₁ ∈ Set.Ioo a b ∧ μ₁ < μ₀ then
    Classical.choose (existsUnique_alphaStarRGWPoint_lt hlt.1 hlt.2.1 hlt.2.2)
  else
    0

/-- Defining interval membership and Eq. (8) identity of `alphaStarRGWPoint` for `μ₀ < μ₁`. -/
theorem alphaStarRGWPoint_spec_gt {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) (hgt : μ₀ < μ₁) :
    alphaStarRGWPoint a b μ₀ μ₁ ∈ Set.Ioo (alphaStarGW a b μ₀ μ₁) (alphaMax a μ₀) ∧
      coinBetLogRatio μ₀ (alphaStarRGWPoint a b μ₀ μ₁) (alphaMax a μ₀)
          ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ =
        coinBetLinearInterp μ₀ (alphaStarRGWPoint a b μ₀ μ₁) (alphaStarGW a b μ₀ μ₁)
          ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ := by
  dsimp only [alphaStarRGWPoint]
  rw [dite_eq_left ⟨hμ₀, hμ₁, hgt⟩]
  exact (Classical.choose_spec (existsUnique_alphaStarRGWPoint_gt hμ₀ hμ₁ hgt)).1

/-- Uniqueness of `alphaStarRGWPoint` in `(alphaStarGW a b μ₀ μ₁, alphaMax a μ₀)` for `μ₀ < μ₁`. -/
theorem alphaStarRGWPoint_unique_gt {a b μ₀ μ₁ α : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) (hgt : μ₀ < μ₁)
    (hα : α ∈ Set.Ioo (alphaStarGW a b μ₀ μ₁) (alphaMax a μ₀))
    (heq : coinBetLogRatio μ₀ α (alphaMax a μ₀) ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ =
      coinBetLinearInterp μ₀ α (alphaStarGW a b μ₀ μ₁) ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩) :
    α = alphaStarRGWPoint a b μ₀ μ₁ :=
  (existsUnique_alphaStarRGWPoint_gt hμ₀ hμ₁ hgt).unique ⟨hα, heq⟩
    (alphaStarRGWPoint_spec_gt hμ₀ hμ₁ hgt)

/-- Defining interval membership and Eq. (8) identity of `alphaStarRGWPoint` for `μ₁ < μ₀`. -/
theorem alphaStarRGWPoint_spec_lt {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) (hlt : μ₁ < μ₀) :
    alphaStarRGWPoint a b μ₀ μ₁ ∈ Set.Ioo (alphaMin b μ₀) (alphaStarGW a b μ₀ μ₁) ∧
      coinBetLogRatio μ₀ (alphaStarRGWPoint a b μ₀ μ₁) (alphaMin b μ₀)
          ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ =
        coinBetLinearInterp μ₀ (alphaStarRGWPoint a b μ₀ μ₁) (alphaStarGW a b μ₀ μ₁)
          ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ := by
  dsimp only [alphaStarRGWPoint]
  rw [dite_eq_right (fun h ↦ lt_asymm hlt h.2.2), dite_eq_left ⟨hμ₀, hμ₁, hlt⟩]
  exact (Classical.choose_spec (existsUnique_alphaStarRGWPoint_lt hμ₀ hμ₁ hlt)).1

/-- Uniqueness of `alphaStarRGWPoint` in `(alphaMin b μ₀, alphaStarGW a b μ₀ μ₁)` for `μ₁ < μ₀`. -/
theorem alphaStarRGWPoint_unique_lt {a b μ₀ μ₁ α : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) (hlt : μ₁ < μ₀)
    (hα : α ∈ Set.Ioo (alphaMin b μ₀) (alphaStarGW a b μ₀ μ₁))
    (heq : coinBetLogRatio μ₀ α (alphaMin b μ₀) ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ =
      coinBetLinearInterp μ₀ α (alphaStarGW a b μ₀ μ₁) ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩) :
    α = alphaStarRGWPoint a b μ₀ μ₁ :=
  (existsUnique_alphaStarRGWPoint_lt hμ₀ hμ₁ hlt).unique ⟨hα, heq⟩
    (alphaStarRGWPoint_spec_lt hμ₀ hμ₁ hlt)

/-- For `μ₁ = μ₀`, `alphaStarRGWPoint a b μ₀ μ₀ = 0`. -/
@[simp, grind =]
theorem alphaStarRGWPoint_self (a b μ₀ : ℝ) : alphaStarRGWPoint a b μ₀ μ₀ = 0 := by
  dsimp only [alphaStarRGWPoint]
  rw [dite_eq_right (fun h ↦ lt_irrefl μ₀ h.2.2), dite_eq_right (fun h ↦ lt_irrefl μ₀ h.2.2)]

/-- For `μ₀, μ₁ ∈ (a, b)`, `alphaStarRGWPoint a b μ₀ μ₁` lies in
`(alphaMin b μ₀, alphaMax a μ₀)`. -/
theorem alphaStarRGWPoint_mem_Ioo {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) :
    alphaStarRGWPoint a b μ₀ μ₁ ∈ Set.Ioo (alphaMin b μ₀) (alphaMax a μ₀) := by
  obtain ⟨haμ₀, hμ₀b⟩ := Set.mem_Ioo.mp hμ₀
  obtain ⟨hgw_min, hgw_max⟩ := Set.mem_Ioo.mp (alphaStarGW_mem_Ioo hμ₀ hμ₁)
  rcases lt_trichotomy μ₀ μ₁ with hgt | rfl | hlt
  · obtain ⟨h1, h2⟩ := Set.mem_Ioo.mp (alphaStarRGWPoint_spec_gt hμ₀ hμ₁ hgt).1
    exact ⟨hgw_min.trans h1, h2⟩
  · rw [alphaStarRGWPoint_self]; exact ⟨alphaMin_neg hμ₀b, alphaMax_pos haμ₀⟩
  · obtain ⟨h1, h2⟩ := Set.mem_Ioo.mp (alphaStarRGWPoint_spec_lt hμ₀ hμ₁ hlt).1
    exact ⟨h1, h2.trans hgw_max⟩

/-- For `μ₀, μ₁ ∈ (a, b)`, `alphaStarRGWPoint a b μ₀ μ₁` belongs to `betInterval a b μ₀`. -/
theorem alphaStarRGWPoint_mem_betInterval {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) : alphaStarRGWPoint a b μ₀ μ₁ ∈ betInterval a b μ₀ :=
  Set.Ioo_subset_Icc_self (alphaStarRGWPoint_mem_Ioo hμ₀ hμ₁)

private lemma alphaStarRGWPoint_neg_of_lt {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) (hlt : μ₁ < μ₀) :
    alphaStarRGWPoint a b μ₀ μ₁ = -alphaStarRGWPoint (-b) (-a) (-μ₀) (-μ₁) := by
  obtain ⟨haμ₀, hμ₀b⟩ := Set.mem_Ioo.mp hμ₀
  obtain ⟨haμ₁, hμ₁b⟩ := Set.mem_Ioo.mp hμ₁
  have hμ₀' : -μ₀ ∈ Set.Ioo (-b) (-a) := ⟨neg_lt_neg hμ₀b, neg_lt_neg haμ₀⟩
  have hμ₁' : -μ₁ ∈ Set.Ioo (-b) (-a) := ⟨neg_lt_neg hμ₁b, neg_lt_neg haμ₁⟩
  obtain ⟨hmem', heq'⟩ := alphaStarRGWPoint_spec_gt hμ₀' hμ₁' (neg_lt_neg hlt)
  rw [alphaMax_neg_symm, alphaStarGW_neg_symm] at hmem' heq'
  obtain ⟨hm1, hm2⟩ := Set.mem_Ioo.mp hmem'
  refine (alphaStarRGWPoint_unique_lt hμ₀ hμ₁ hlt ⟨by linarith, by linarith⟩ ?_).symm
  rw [← coinBetLogRatio_neg_symm μ₀ _ (alphaMin b μ₀) ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩,
    ← coinBetLinearInterp_neg_symm μ₀ _ (alphaStarGW a b μ₀ μ₁) ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩,
    neg_neg]
  exact heq'

end AlphaStarRGWPoint

/-! ### REGROW optimality for point-mean alternatives (Theorem 1, second part & Appendix) -/

section PointMeanREGROW

private lemma hasDerivAt_twoPoint_logRatio {α u₁ u₂ w t : ℝ} (hn₁ : 0 < 1 + α * u₁)
    (hn₂ : 0 < 1 + α * u₂) (hd₁ : 0 < 1 + t * u₁) (hd₂ : 0 < 1 + t * u₂) :
    HasDerivAt
      (fun s ↦ w * Real.log ((1 + α * u₁) / (1 + s * u₁)) +
        (1 - w) * Real.log ((1 + α * u₂) / (1 + s * u₂)))
      (-w * u₁ / (1 + t * u₁) - (1 - w) * u₂ / (1 + t * u₂)) t := by
  have h1 : HasDerivAt (fun s ↦ 1 + s * u₁) u₁ t := by
    convert ((hasDerivAt_id t).mul_const u₁).const_add 1 using 1
    · ext s; simp [mul_comm]
    · ring
  have h2 : HasDerivAt (fun s ↦ 1 + s * u₂) u₂ t := by
    convert ((hasDerivAt_id t).mul_const u₂).const_add 1 using 1
    · ext s; simp [mul_comm]
    · ring
  have hq1 : HasDerivAt ((fun _ : ℝ ↦ 1 + α * u₁) / fun s ↦ 1 + s * u₁)
      ((0 * (1 + t * u₁) - (1 + α * u₁) * u₁) / (1 + t * u₁) ^ 2) t :=
    (hasDerivAt_const t (1 + α * u₁)).div h1 hd₁.ne'
  have hq2 : HasDerivAt ((fun _ : ℝ ↦ 1 + α * u₂) / fun s ↦ 1 + s * u₂)
      ((0 * (1 + t * u₂) - (1 + α * u₂) * u₂) / (1 + t * u₂) ^ 2) t :=
    (hasDerivAt_const t (1 + α * u₂)).div h2 hd₂.ne'
  have hder : w * (((1 + α * u₁) / (1 + t * u₁))⁻¹ *
      ((0 * (1 + t * u₁) - (1 + α * u₁) * u₁) / (1 + t * u₁) ^ 2)) +
      (1 - w) * (((1 + α * u₂) / (1 + t * u₂))⁻¹ *
      ((0 * (1 + t * u₂) - (1 + α * u₂) * u₂) / (1 + t * u₂) ^ 2)) =
      -w * u₁ / (1 + t * u₁) - (1 - w) * u₂ / (1 + t * u₂) := by
    field_simp [hn₁.ne', hn₂.ne', hd₁.ne', hd₂.ne']; ring
  convert (((Real.hasDerivAt_log (div_pos hn₁ hd₁).ne').comp t hq1).const_mul w).add
    (((Real.hasDerivAt_log (div_pos hn₂ hd₂).ne').comp t hq2).const_mul (1 - w)) using 1
  · ext s; rfl
  · exact hder.symm

private lemma coinBetLogRatio_bddBelow_nonpos {a b μ₀ α γ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hα : α ∈ Set.Ioo 0 (alphaMax a μ₀)) (hγ : γ ∈ betInterval a b μ₀) (hγ0 : γ ≤ 0) :
    ∃ c : ℝ, ∀ y : Set.Icc a b, (c : EReal) ≤ coinBetLogRatio μ₀ α γ y := by
  obtain ⟨haμ₀, hμ₀b⟩ := Set.mem_Ioo.mp hμ₀
  obtain ⟨hα_pos, hα_max⟩ := Set.mem_Ioo.mp hα
  have hα_bet : α ∈ betInterval a b μ₀ := ⟨(alphaMin_neg hμ₀b).le.trans hα_pos.le, hα_max.le⟩
  have hna : 0 < 1 + α * (a - μ₀) := coinBetEVar_left_pos hμ₀ hα_max
  have hda_min : 0 < 1 + alphaMin b μ₀ * (a - μ₀) := by
    rw [alphaMin_def, ← neg_sub b μ₀, inv_neg, ← neg_sub μ₀ a, neg_mul_neg]
    linarith [mul_pos (inv_pos.mpr (sub_pos.mpr hμ₀b)) (sub_pos.mpr haμ₀)]
  refine ⟨Real.log ((1 + α * (a - μ₀)) / (1 + alphaMin b μ₀ * (a - μ₀))), fun y ↦ ?_⟩
  have hn_le : 1 + α * (a - μ₀) ≤ coinBetEVar μ₀ α y := by
    rw [coinBetEVar_def]; nlinarith [sub_le_sub_right y.2.1 μ₀]
  have hd_le : coinBetEVar μ₀ γ y ≤ 1 + alphaMin b μ₀ * (a - μ₀) := by
    rw [coinBetEVar_def]
    have h1 := mul_le_mul_of_nonpos_left (sub_le_sub_right y.2.1 μ₀) hγ0
    have h2 := mul_le_mul_of_nonpos_right (mem_betInterval_iff.mp hγ).1 (sub_neg.mpr haμ₀).le
    linarith
  rw [← erealLogRatio_of_pos hna hda_min]
  exact (erealLogRatio_mono_left hna.le hn_le hda_min.le).trans
    (erealLogRatio_anti_right (coinBetEVar_nonneg hμ₀ hα_bet y)
      (coinBetEVar_nonneg hμ₀ hγ y) hd_le)

private lemma twoPoint_logRatio_zero_le {a b μ₀ μ₁ α β : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) (hgt : μ₀ < μ₁)
    (hα : α ∈ Set.Ioo 0 (alphaMax a μ₀)) (hβ_min : alphaMin b μ₀ ≤ β) (hβ0 : β ≤ 0) :
    erealCEnvelope (coinBetLogRatio μ₀ α 0) ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ ≤
      erealCEnvelope (coinBetLogRatio μ₀ α β) ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ := by
  rcases hβ0.eq_or_lt with rfl | hβ_neg
  · exact le_rfl
  obtain ⟨haμ₀, hμ₀b⟩ := Set.mem_Ioo.mp hμ₀
  obtain ⟨haμ₁, hμ₁b⟩ := Set.mem_Ioo.mp hμ₁
  obtain ⟨hα_pos, hα_max⟩ := Set.mem_Ioo.mp hα
  have hab : a < b := haμ₀.trans hμ₀b
  have hα_bet : α ∈ betInterval a b μ₀ := ⟨(alphaMin_neg hμ₀b).le.trans hα_pos.le, hα_max.le⟩
  have hβ_bet : β ∈ betInterval a b μ₀ := ⟨hβ_min, hβ0.trans (alphaMax_pos haμ₀).le⟩
  rw [erealCEnvelope_eq_twoPoint_sInf_of_bddBelow (measurable_coinBetLogRatio _ _ _)
      (coinBetLogRatio_bddBelow_nonpos hμ₀ hα (zero_mem_betInterval hμ₀) le_rfl),
    erealCEnvelope_eq_twoPoint_sInf_of_bddBelow (measurable_coinBetLogRatio _ _ _)
      (coinBetLogRatio_bddBelow_nonpos hμ₀ hα hβ_bet hβ0)]
  refine le_sInf ?_; rintro _ ⟨x₁, x₂, hx₁, hx₂, rfl⟩
  refine (sInf_le (s := { r : EReal | ∃ y₁ y₂ : Set.Icc a b,
    y₁ ≤ ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ ∧ ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ ≤ y₂ ∧
    r = (twoPointWeight μ₁ y₁ y₂ : EReal) * coinBetLogRatio μ₀ α 0 y₁ +
      ((1 - twoPointWeight μ₁ y₁ y₂ : ℝ) : EReal) * coinBetLogRatio μ₀ α 0 y₂ })
    ⟨x₁, x₂, hx₁, hx₂, rfl⟩).trans ?_
  have hx₁_le : (x₁ : ℝ) ≤ μ₁ := Subtype.coe_le_coe.mpr hx₁
  have hx₂_ge : μ₁ ≤ (x₂ : ℝ) := Subtype.coe_le_coe.mpr hx₂
  let w := twoPointWeight μ₁ (x₁ : ℝ) (x₂ : ℝ)
  have hw := twoPointWeight_mem_Icc (x := μ₁) (x₁ := (x₁ : ℝ)) (x₂ := (x₂ : ℝ)) hx₁_le hx₂_ge
  rcases (hx₁_le.trans hx₂_ge).eq_or_lt with hxeq | hxlt
  · have hx1_eq : x₁ = ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ :=
      Subtype.ext (le_antisymm hx₁_le (hx₂_ge.trans_eq hxeq.symm))
    have hx2_eq : x₂ = ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ :=
      Subtype.ext (hxeq.symm.trans (le_antisymm hx₁_le (hx₂_ge.trans_eq hxeq.symm)))
    subst hx1_eq; subst hx2_eq
    simp only [twoPointWeight_self, sub_self, EReal.coe_one, one_mul, EReal.coe_zero,
      zero_mul, add_zero]
    exact coinBetLogRatio_anti_beta_of_ge hμ₀ hα_bet hβ_bet hβ0
      (x := ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩) hgt.le
  have hw_of_ne : w = ((x₂ : ℝ) - μ₁) / ((x₂ : ℝ) - (x₁ : ℝ)) := twoPointWeight_of_ne μ₁ hxlt.ne
  have h1w_of_ne : 1 - w = (μ₁ - (x₁ : ℝ)) / ((x₂ : ℝ) - (x₁ : ℝ)) := by
    rw [hw_of_ne, one_sub_div (sub_pos.mpr hxlt).ne']; ring
  have hn1 : 0 < coinBetEVar μ₀ α x₁ := by
    have hleft : 0 < 1 + α * (a - μ₀) := coinBetEVar_left_pos hμ₀ hα_max
    have hmul : α * (a - μ₀) ≤ α * ((x₁ : ℝ) - μ₀) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right x₁.2.1 μ₀) hα_pos.le
    rw [coinBetEVar_def]; linarith
  have hn2 : 0 < coinBetEVar μ₀ α x₂ := by
    have hleft : 0 < 1 + α * (a - μ₀) := coinBetEVar_left_pos hμ₀ hα_max
    have hmul : α * (a - μ₀) ≤ α * ((x₂ : ℝ) - μ₀) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right x₂.2.1 μ₀) hα_pos.le
    rw [coinBetEVar_def]; linarith
  have hd1_pos : 0 < coinBetEVar μ₀ β x₁ := by
    rw [coinBetEVar_def]
    have h1 := mul_lt_mul_of_neg_left (sub_lt_sub_right (hx₁_le.trans_lt hμ₁b) μ₀) hβ_neg
    have h2 := mul_le_mul_of_nonneg_right hβ_min (sub_pos.mpr hμ₀b).le
    rw [alphaMin_def, ← neg_sub b μ₀, inv_neg, neg_mul,
      inv_mul_cancel₀ (sub_pos.mpr hμ₀b).ne'] at h2
    linarith
  by_cases hcase_end : β = alphaMin b μ₀ ∧ (x₂ : ℝ) = b
  · rcases hx₁_le.eq_or_lt with hx₁_eq | hx₁_lt
    · have hx1_sub : x₁ = ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ := Subtype.ext hx₁_eq
      subst hx1_sub
      have hw1 : twoPointWeight μ₁ μ₁ (x₂ : ℝ) = 1 := by
        rw [twoPointWeight_of_ne μ₁ hxlt.ne]; exact div_self (sub_pos.mpr hxlt).ne'
      dsimp only [w]
      simp only [hw1, sub_self, EReal.coe_one, one_mul, EReal.coe_zero, zero_mul, add_zero]
      exact coinBetLogRatio_anti_beta_of_ge hμ₀ hα_bet hβ_bet hβ0
        (x := ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩) hgt.le
    · have h1w_pos : 0 < 1 - w := by
        rw [h1w_of_ne]; exact div_pos (sub_pos.mpr hx₁_lt) (sub_pos.mpr hxlt)
      have hden2_zero : coinBetEVar μ₀ β x₂ = 0 := by
        rw [hcase_end.1, show x₂ = ⟨b, right_mem_Icc.mpr hab.le⟩ from Subtype.ext hcase_end.2]
        exact coinBetEVar_alphaMin_right hμ₀
      dsimp only [w] at h1w_pos ⊢
      conv_rhs => rw [coinBetLogRatio_def, coinBetLogRatio_def]
      rw [erealLogRatio_of_pos hn1 hd1_pos, hden2_zero, erealLogRatio_of_pos_zero hn2,
        EReal.coe_mul_top_of_pos h1w_pos, ← EReal.coe_mul,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  have hd2_pos : 0 < coinBetEVar μ₀ β x₂ := by
    rcases (coinBetEVar_nonneg hμ₀ hβ_bet x₂).eq_or_lt with h0 | hpos
    · exfalso; apply hcase_end
      rw [coinBetEVar_def] at h0
      have hx2b : (x₂ : ℝ) = b := by
        by_contra hne_b
        have h1 := mul_lt_mul_of_neg_left
          (sub_lt_sub_right (lt_of_le_of_ne x₂.2.2 hne_b) μ₀) hβ_neg
        have h2 := mul_le_mul_of_nonneg_right hβ_min (sub_pos.mpr hμ₀b).le
        rw [alphaMin_def, ← neg_sub b μ₀, inv_neg, neg_mul,
          inv_mul_cancel₀ (sub_pos.mpr hμ₀b).ne'] at h2
        linarith
      refine ⟨?_, hx2b⟩
      rw [hx2b] at h0; rw [alphaMin_def]; field_simp [(sub_neg.mpr hμ₀b).ne]; linarith
    · exact hpos
  let u₁ := (x₁ : ℝ) - μ₀
  let u₂ := (x₂ : ℝ) - μ₀
  let L : ℝ → ℝ := fun t ↦ w * Real.log ((1 + α * u₁) / (1 + t * u₁)) +
    (1 - w) * Real.log ((1 + α * u₂) / (1 + t * u₂))
  have hdt : ∀ t ∈ Set.Icc β 0, 0 < 1 + t * u₁ ∧ 0 < 1 + t * u₂ := fun t ht ↦ by
    obtain ⟨ht1, _⟩ := Set.mem_Icc.mp ht
    refine ⟨?_, ?_⟩
    · rcases le_total 0 u₁ with hu1 | hu1
      · have hd1' : 0 < 1 + β * u₁ := hd1_pos
        linarith [mul_le_mul_of_nonneg_right ht1 hu1]
      · nlinarith
    · have hu2 : 0 < u₂ := sub_pos.mpr (lt_of_lt_of_le hgt hx₂_ge)
      have hd2' : 0 < 1 + β * u₂ := hd2_pos
      linarith [mul_le_mul_of_nonneg_right ht1 hu2.le]
  have hL_anti : AntitoneOn L (Set.Icc β 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc β 0)
      (fun t ht ↦ (hasDerivAt_twoPoint_logRatio hn1 hn2 (hdt t ht).1 (hdt t ht).2
        ).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hasDerivAt_twoPoint_logRatio hn1 hn2
        (hdt t (interior_subset ht)).1 (hdt t (interior_subset ht)).2).hasDerivWithinAt)
      (fun t ht ↦ ?_)
    have ht' := interior_subset ht
    obtain ⟨ht1, ht2⟩ := hdt t ht'
    have hx21 : 0 < (x₂ : ℝ) - (x₁ : ℝ) := sub_pos.mpr hxlt
    have hu2_pos : 0 < u₂ := sub_pos.mpr (lt_of_lt_of_le hgt hx₂_ge)
    have hnum_pos : 0 < w * u₁ * (1 + t * u₂) + (1 - w) * u₂ * (1 + t * u₁) := by
      rcases le_total 0 u₁ with hu1 | hu1
      · have hw_mean : w * u₁ + (1 - w) * u₂ = μ₁ - μ₀ := by
          rw [hw_of_ne]; dsimp only [u₁, u₂]; field_simp [hx21.ne']; ring
        have hm := lt_min ht1 ht2
        nlinarith [min_le_left (1 + t * u₁) (1 + t * u₂), min_le_right (1 + t * u₁) (1 + t * u₂),
          mul_nonneg hw.1 hu1, mul_nonneg (sub_nonneg.mpr hw.2) hu2_pos.le, sub_pos.mpr hgt]
      · have hnum_id : w * u₁ * (1 + t * u₂) + (1 - w) * u₂ * (1 + t * u₁) =
            (μ₁ - μ₀) + t * u₁ * u₂ := by
          rw [hw_of_ne]; dsimp only [u₁, u₂]; field_simp [hx21.ne']; ring
        have hnn : 0 ≤ t * u₁ * u₂ :=
          mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (Set.mem_Icc.mp ht').2 hu1) hu2_pos.le
        linarith [sub_pos.mpr hgt]
    have hsum_pos : 0 < w * u₁ / (1 + t * u₁) + (1 - w) * u₂ / (1 + t * u₂) := by
      rw [div_add_div _ _ ht1.ne' ht2.ne']
      convert div_pos hnum_pos (mul_pos ht1 ht2) using 2; ring
    dsimp only [u₁, u₂] at hsum_pos
    have hneg_sum : -w * ((x₁ : ℝ) - μ₀) / (1 + t * ((x₁ : ℝ) - μ₀)) -
        (1 - w) * ((x₂ : ℝ) - μ₀) / (1 + t * ((x₂ : ℝ) - μ₀)) =
        -(w * ((x₁ : ℝ) - μ₀) / (1 + t * ((x₁ : ℝ) - μ₀)) +
          (1 - w) * ((x₂ : ℝ) - μ₀) / (1 + t * ((x₂ : ℝ) - μ₀))) := by ring
    rw [hneg_sum]; exact neg_nonpos.mpr hsum_pos.le
  have hL_le := hL_anti ⟨le_rfl, hβ0⟩ ⟨hβ0, le_rfl⟩ hβ0
  rw [coinBetLogRatio_def, coinBetLogRatio_def, coinBetLogRatio_def, coinBetLogRatio_def,
    coinBetEVar_zero, coinBetEVar_zero,
    erealLogRatio_of_pos hn1 zero_lt_one, erealLogRatio_of_pos hn2 zero_lt_one,
    erealLogRatio_of_pos hn1 hd1_pos, erealLogRatio_of_pos hn2 hd2_pos,
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
  dsimp only [L, w] at hL_le
  have h1_eq : coinBetEVar μ₀ α x₁ / 1 = (1 + α * u₁) / (1 + 0 * u₁) := by
    simp [coinBetEVar_def, u₁]
  have h2_eq : coinBetEVar μ₀ α x₂ / 1 = (1 + α * u₂) / (1 + 0 * u₂) := by
    simp [coinBetEVar_def, u₂]
  rw [h1_eq, h2_eq]; exact hL_le

private lemma sInf_erealCEnvelope_alphaStarRGWPoint_gt {a b μ₀ μ₁ : ℝ}
    (hμ₀ : μ₀ ∈ Set.Ioo a b) (hμ₁ : μ₁ ∈ Set.Ioo a b) (hgt : μ₀ < μ₁) :
    sInf { s : EReal | ∃ β ∈ betInterval a b μ₀,
        s = erealCEnvelope (coinBetLogRatio μ₀ (alphaStarRGWPoint a b μ₀ μ₁) β)
          ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ } =
      coinBetLogRatio μ₀ (alphaStarRGWPoint a b μ₀ μ₁) (alphaMax a μ₀)
        ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ := by
  obtain ⟨haμ₀, hμ₀b⟩ := Set.mem_Ioo.mp hμ₀
  set αs := alphaStarRGWPoint a b μ₀ μ₁
  obtain ⟨hαs_ioo, hαs_eq⟩ := alphaStarRGWPoint_spec_gt hμ₀ hμ₁ hgt
  obtain ⟨hαs_gt_gw, hαs_lt_max⟩ := Set.mem_Ioo.mp hαs_ioo
  have hgw := alphaStarGW_mem_Ioo hμ₀ hμ₁
  obtain ⟨hgw_min, _⟩ := Set.mem_Ioo.mp hgw
  have hαs_pos : 0 < αs := (alphaStarGW_pos hμ₀ hgt).trans hαs_gt_gw
  have hαs_ioo' : αs ∈ Set.Ioo (alphaMin b μ₀) (alphaMax a μ₀) :=
    ⟨hgw_min.trans hαs_gt_gw, hαs_lt_max⟩
  have hαs_bet : αs ∈ betInterval a b μ₀ := Set.Ioo_subset_Icc_self hαs_ioo'
  refine le_antisymm ?_ (le_sInf ?_)
  · refine (sInf_le (s := { s : EReal | ∃ β ∈ betInterval a b μ₀,
      s = erealCEnvelope (coinBetLogRatio μ₀ αs β) ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ })
      ⟨alphaMax a μ₀, alphaMax_mem_betInterval hμ₀, rfl⟩).trans ?_
    rw [erealCEnvelope_coinBetLogRatio_of_convex hμ₀ hαs_bet (alphaMax_mem_betInterval hμ₀)
      (Or.inl ⟨hαs_pos.le, hαs_lt_max.le⟩)]
  · rintro _ ⟨β, hβ, rfl⟩
    rcases le_total αs β with hβα | hβ_le_α
    · rw [erealCEnvelope_coinBetLogRatio_of_convex hμ₀ hαs_bet hβ (Or.inl ⟨hαs_pos.le, hβα⟩)]
      exact coinBetLogRatio_anti_beta_of_ge hμ₀ hαs_bet hβ (mem_betInterval_iff.mp hβ).2 hgt.le
    · have h0_bound : coinBetLogRatio μ₀ αs (alphaMax a μ₀) ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ ≤
          erealCEnvelope (coinBetLogRatio μ₀ αs 0) ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ := by
        rw [erealCEnvelope_coinBetLogRatio_of_concave hμ₀ hαs_bet (zero_mem_betInterval hμ₀)
            (Or.inl ⟨le_rfl, hαs_pos.le⟩), hαs_eq,
          coinBetLinearInterp_ioo_eq hμ₀ hμ₁ hαs_ioo' hgw,
          coinBetLinearInterp_ioo_eq hμ₀ hμ₁ hαs_ioo' ⟨alphaMin_neg hμ₀b, alphaMax_pos haμ₀⟩,
          EReal.coe_le_coe_iff]
        linarith [growObjReal_le_alphaStarGW hμ₀ hμ₁ ⟨alphaMin_neg hμ₀b, alphaMax_pos haμ₀⟩]
      rcases le_total 0 β with hβ0 | hβ_nonpos
      · have hβ_ioo : β ∈ Set.Ioo (alphaMin b μ₀) (alphaMax a μ₀) :=
          ⟨(alphaMin_neg hμ₀b).trans_le hβ0, hβ_le_α.trans_lt hαs_lt_max⟩
        rw [erealCEnvelope_coinBetLogRatio_of_concave hμ₀ hαs_bet hβ (Or.inl ⟨hβ0, hβ_le_α⟩),
          hαs_eq, coinBetLinearInterp_ioo_eq hμ₀ hμ₁ hαs_ioo' hgw,
          coinBetLinearInterp_ioo_eq hμ₀ hμ₁ hαs_ioo' hβ_ioo, EReal.coe_le_coe_iff]
        linarith [growObjReal_le_alphaStarGW hμ₀ hμ₁ hβ_ioo]
      · exact h0_bound.trans (twoPoint_logRatio_zero_le hμ₀ hμ₁ hgt
          ⟨hαs_pos, hαs_lt_max⟩ (mem_betInterval_iff.mp hβ).1 hβ_nonpos)

private lemma sInf_erealCEnvelope_lt_alphaStarRGWPoint_gt {a b μ₀ μ₁ α : ℝ}
    (hμ₀ : μ₀ ∈ Set.Ioo a b) (hμ₁ : μ₁ ∈ Set.Ioo a b) (hgt : μ₀ < μ₁)
    (hα : α ∈ betInterval a b μ₀) (hne : α ≠ alphaStarRGWPoint a b μ₀ μ₁) :
    sInf { s : EReal | ∃ β ∈ betInterval a b μ₀,
        s = erealCEnvelope (coinBetLogRatio μ₀ α β) ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ } <
      coinBetLogRatio μ₀ (alphaStarRGWPoint a b μ₀ μ₁) (alphaMax a μ₀)
        ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ := by
  obtain ⟨haμ₀, hμ₀b⟩ := Set.mem_Ioo.mp hμ₀
  obtain ⟨_, hμ₁b⟩ := Set.mem_Ioo.mp hμ₁
  have hwa : 0 < (b - μ₁) / (b - a) := div_pos (sub_pos.mpr hμ₁b) (sub_pos.mpr (haμ₀.trans hμ₀b))
  set αs := alphaStarRGWPoint a b μ₀ μ₁
  obtain ⟨hαs_ioo, hαs_eq⟩ := alphaStarRGWPoint_spec_gt hμ₀ hμ₁ hgt
  obtain ⟨hαs_gt_gw, hαs_lt_max⟩ := Set.mem_Ioo.mp hαs_ioo
  have hgw := alphaStarGW_mem_Ioo hμ₀ hμ₁
  obtain ⟨hgw_min, hgw_max⟩ := Set.mem_Ioo.mp hgw
  have hαs_ioo' : αs ∈ Set.Ioo (alphaMin b μ₀) (alphaMax a μ₀) :=
    ⟨hgw_min.trans hαs_gt_gw, hαs_lt_max⟩
  rcases lt_or_gt_of_ne hne with hα_lt | hα_gt
  · refine (sInf_le (s := { s : EReal | ∃ β ∈ betInterval a b μ₀,
      s = erealCEnvelope (coinBetLogRatio μ₀ α β) ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ })
      ⟨alphaMax a μ₀, alphaMax_mem_betInterval hμ₀, rfl⟩).trans_lt ?_
    refine (erealCEnvelope_le_self _ _).trans_lt ?_
    have h1 := coinBetEVar_pos_at_mean hμ₀ hμ₁ hα
    have h2 := coinBetEVar_pos_at_mean hμ₀ hμ₁ (Set.Ioo_subset_Icc_self hαs_ioo')
    have hden := coinBetEVar_pos_at_mean hμ₀ hμ₁ (alphaMax_mem_betInterval hμ₀)
    rw [coinBetLogRatio_def, coinBetLogRatio_def]
    dsimp only [coinBetEVar_def]
    rw [erealLogRatio_of_pos h1 hden, erealLogRatio_of_pos h2 hden, EReal.coe_lt_coe_iff]
    refine Real.log_lt_log (div_pos h1 hden) (div_lt_div_of_pos_right ?_ hden)
    nlinarith [sub_pos.mpr hgt]
  · refine (sInf_le (s := { s : EReal | ∃ β ∈ betInterval a b μ₀,
      s = erealCEnvelope (coinBetLogRatio μ₀ α β) ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ })
      ⟨alphaStarGW a b μ₀ μ₁, alphaStarGW_mem_betInterval hμ₀ hμ₁, rfl⟩).trans_lt ?_
    rw [erealCEnvelope_coinBetLogRatio_of_concave hμ₀ hα (alphaStarGW_mem_betInterval hμ₀ hμ₁)
      (Or.inl ⟨(alphaStarGW_pos hμ₀ hgt).le, hαs_gt_gw.le.trans hα_gt.le⟩), hαs_eq]
    rcases (mem_betInterval_iff.mp hα).2.eq_or_lt with rfl | hα_lt_max
    · rw [coinBetLinearInterp_ioo_eq hμ₀ hμ₁ hαs_ioo' hgw,
        coinBetLinearInterp_def, coinBetLogRatio_def, coinBetEVar_alphaMax_left hμ₀,
        erealLogRatio_of_zero_pos (coinBetEVar_left_pos hμ₀ hgw_max),
        EReal.coe_mul_bot_of_pos hwa, EReal.bot_add]
      exact EReal.bot_lt_coe _
    · rw [coinBetLinearInterp_ioo_eq hμ₀ hμ₁ ⟨hgw_min.trans (hαs_gt_gw.trans hα_gt), hα_lt_max⟩ hgw,
        coinBetLinearInterp_ioo_eq hμ₀ hμ₁ hαs_ioo' hgw, EReal.coe_lt_coe_iff]
      linarith [growObjReal_strictAntiOn hμ₀ hμ₁
        ⟨hαs_gt_gw.le, hαs_lt_max⟩ ⟨hαs_gt_gw.le.trans hα_gt.le, hα_lt_max⟩ hα_gt]

private lemma sInf_pointMeanHyp_zero {a b μ₀ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b) :
    sInf { s : EReal | ∃ Q ∈ pointMeanHyp a b μ₀,
      s = ePower Q (coinBetEVar μ₀ 0) - gro (pointMeanHyp a b μ₀) Q } = 0 := by
  have h1 : coinBetEVar (a := a) (b := b) μ₀ 0 = 1 := funext (coinBetEVar_zero μ₀)
  rw [h1]
  exact le_antisymm ((sInf_le (s := { s : EReal | ∃ Q ∈ pointMeanHyp a b μ₀,
    s = ePower Q 1 - gro (pointMeanHyp a b μ₀) Q })
    ⟨diracIcc ⟨μ₀, Set.Ioo_subset_Icc_self hμ₀⟩, by simp [mem_pointMeanHyp_iff], rfl⟩).trans_eq
    (by rw [ePower_one, gro_eq_zero_of_mem (by simp [mem_pointMeanHyp_iff]), sub_zero]))
    (le_sInf fun _ ⟨Q, hQ, hs⟩ ↦ hs ▸ by rw [ePower_one, gro_eq_zero_of_mem hQ, sub_zero])

/-- **Theorem 1 (REGROW value for `μ₁ > μ₀`)**: for `μ₀, μ₁ ∈ (a, b)` with `μ₀ < μ₁`,
`regrow (pointMeanHyp a b μ₀) (pointMeanHyp a b μ₁) =
  coinBetLogRatio μ₀ (alphaStarRGWPoint a b μ₀ μ₁) (alphaMax a μ₀) ⟨μ₁, ...⟩`. -/
theorem regrow_pointMeanHyp_gt {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) (hgt : μ₀ < μ₁) :
    regrow (pointMeanHyp a b μ₀) (pointMeanHyp a b μ₁) =
      coinBetLogRatio μ₀ (alphaStarRGWPoint a b μ₀ μ₁) (alphaMax a μ₀)
        ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ := by
  set αs := alphaStarRGWPoint a b μ₀ μ₁
  rw [regrow_pointMeanHyp_eq_sSup hμ₀ hμ₁]
  refine le_antisymm (sSup_le ?_) ?_
  · rintro _ ⟨α, hα, rfl⟩
    rcases eq_or_ne α αs with rfl | hne
    · exact (sInf_erealCEnvelope_alphaStarRGWPoint_gt hμ₀ hμ₁ hgt).le
    · exact (sInf_erealCEnvelope_lt_alphaStarRGWPoint_gt hμ₀ hμ₁ hgt hα hne).le
  · rw [← sInf_erealCEnvelope_alphaStarRGWPoint_gt hμ₀ hμ₁ hgt]
    exact le_sSup ⟨αs, alphaStarRGWPoint_mem_betInterval hμ₀ hμ₁, rfl⟩

/-- **Theorem 2(a) (REGROW value for `μ₁ < μ₀`)**: for `μ₀, μ₁ ∈ (a, b)` with `μ₁ < μ₀`,
`regrow (pointMeanHyp a b μ₀) (pointMeanHyp a b μ₁) =
  coinBetLogRatio μ₀ (alphaStarRGWPoint a b μ₀ μ₁) (alphaMin b μ₀) ⟨μ₁, ...⟩`. -/
theorem regrow_pointMeanHyp_lt {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) (hlt : μ₁ < μ₀) :
    regrow (pointMeanHyp a b μ₀) (pointMeanHyp a b μ₁) =
      coinBetLogRatio μ₀ (alphaStarRGWPoint a b μ₀ μ₁) (alphaMin b μ₀)
        ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ := by
  obtain ⟨haμ₀, hμ₀b⟩ := Set.mem_Ioo.mp hμ₀
  obtain ⟨haμ₁, hμ₁b⟩ := Set.mem_Ioo.mp hμ₁
  have hμ₀' : -μ₀ ∈ Set.Ioo (-b) (-a) := ⟨neg_lt_neg hμ₀b, neg_lt_neg haμ₀⟩
  have hμ₁' : -μ₁ ∈ Set.Ioo (-b) (-a) := ⟨neg_lt_neg hμ₁b, neg_lt_neg haμ₁⟩
  rw [← regrow_pointMeanHyp_neg_symm hμ₀ hμ₁, regrow_pointMeanHyp_gt hμ₀' hμ₁' (neg_lt_neg hlt),
    ← coinBetLogRatio_neg_symm μ₀ (alphaStarRGWPoint a b μ₀ μ₁) (alphaMin b μ₀)
      ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩,
    alphaStarRGWPoint_neg_of_lt hμ₀ hμ₁ hlt, alphaMax_neg_symm, neg_neg]
  rfl

/-- **Theorem 1 (REGROW value for `μ₁ = μ₀`)**:
`regrow (pointMeanHyp a b μ₀) (pointMeanHyp a b μ₀) = 0`. -/
theorem regrow_pointMeanHyp_self {a b μ₀ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b) :
    regrow (pointMeanHyp a b μ₀) (pointMeanHyp a b μ₀) = 0 := by
  have hne : (pointMeanHyp a b μ₀).Nonempty :=
    ⟨diracIcc ⟨μ₀, Set.Ioo_subset_Icc_self hμ₀⟩, by simp [mem_pointMeanHyp_iff]⟩
  refine le_antisymm (regrow_nonpos hne) ?_
  have h1 : coinBetEVar (a := a) (b := b) μ₀ 0 = 1 := funext (coinBetEVar_zero μ₀)
  exact (sInf_pointMeanHyp_zero hμ₀).symm.trans_le
    (h1 ▸ sInf_ePower_sub_gro_le_regrow (isEVariableFor_one _))

/-- **Theorem 1 (REGROW e-variable)**: for `μ₀, μ₁ ∈ (a, b)`,
`coinBetEVar μ₀ (alphaStarRGWPoint a b μ₀ μ₁)` is a REGROW e-variable for testing
`pointMeanHyp a b μ₀` against `pointMeanHyp a b μ₁`. -/
theorem isREGROWEVar_pointMeanHyp {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) :
    IsREGROWEVar (pointMeanHyp a b μ₀) (pointMeanHyp a b μ₁)
      (coinBetEVar μ₀ (alphaStarRGWPoint a b μ₀ μ₁)) := by
  have hαs_bet := alphaStarRGWPoint_mem_betInterval hμ₀ hμ₁
  refine ⟨coinBetEVar_isEVariableFor_pointMean hμ₀ hαs_bet, ?_⟩
  rcases lt_trichotomy μ₀ μ₁ with hgt | rfl | hlt
  · rw [sInf_pointMeanHyp_ePower_sub_gro_coinBetEVar hμ₀ hαs_bet (Set.Ioo_subset_Icc_self hμ₁),
      sInf_erealCEnvelope_alphaStarRGWPoint_gt hμ₀ hμ₁ hgt, regrow_pointMeanHyp_gt hμ₀ hμ₁ hgt]
  · rw [alphaStarRGWPoint_self, regrow_pointMeanHyp_self hμ₀, sInf_pointMeanHyp_zero hμ₀]
  · obtain ⟨haμ₀, hμ₀b⟩ := Set.mem_Ioo.mp hμ₀
    obtain ⟨haμ₁, hμ₁b⟩ := Set.mem_Ioo.mp hμ₁
    have hμ₀' : -μ₀ ∈ Set.Ioo (-b) (-a) := ⟨neg_lt_neg hμ₀b, neg_lt_neg haμ₀⟩
    have hμ₁' : -μ₁ ∈ Set.Ioo (-b) (-a) := ⟨neg_lt_neg hμ₁b, neg_lt_neg haμ₁⟩
    rw [sInf_pointMeanHyp_ePower_sub_gro_coinBetEVar hμ₀ hαs_bet (Set.Ioo_subset_Icc_self hμ₁),
      ← sInf_envelope_neg_symm (Set.Ioo_subset_Icc_self hμ₁),
      alphaStarRGWPoint_neg_of_lt hμ₀ hμ₁ hlt, neg_neg,
      sInf_erealCEnvelope_alphaStarRGWPoint_gt hμ₀' hμ₁' (neg_lt_neg hlt),
      regrow_pointMeanHyp_lt hμ₀ hμ₁ hlt,
      ← coinBetLogRatio_neg_symm μ₀ (alphaStarRGWPoint a b μ₀ μ₁) (alphaMin b μ₀)
        ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩,
      alphaStarRGWPoint_neg_of_lt hμ₀ hμ₁ hlt, alphaMax_neg_symm, neg_neg]
    rfl

/-- **Theorem 1 (REGROW uniqueness in the coin-betting class)**: for `μ₀, μ₁ ∈ (a, b)`,
`alphaStarRGWPoint a b μ₀ μ₁` is the unique parameter in `betInterval a b μ₀` yielding a REGROW
e-variable. -/
theorem isREGROWEVar_pointMeanHyp_unique {a b μ₀ μ₁ α : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) (hα : α ∈ betInterval a b μ₀)
    (hregrow : IsREGROWEVar (pointMeanHyp a b μ₀) (pointMeanHyp a b μ₁) (coinBetEVar μ₀ α)) :
    α = alphaStarRGWPoint a b μ₀ μ₁ := by
  rcases lt_trichotomy μ₀ μ₁ with hgt | rfl | hlt
  · by_contra hne
    have hlt' := sInf_erealCEnvelope_lt_alphaStarRGWPoint_gt hμ₀ hμ₁ hgt hα hne
    rw [← sInf_pointMeanHyp_ePower_sub_gro_coinBetEVar hμ₀ hα (Set.Ioo_subset_Icc_self hμ₁),
      hregrow.2, regrow_pointMeanHyp_gt hμ₀ hμ₁ hgt] at hlt'
    exact lt_irrefl _ hlt'
  · rw [alphaStarRGWPoint_self]
    by_contra hne
    have hμ₀_icc : μ₀ ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hμ₀
    have hlt_env := erealCEnvelope_coinBetLog_lt_alphaStarGW hμ₀ hμ₀ hα
      (by rwa [alphaStarGW_self])
    rw [alphaStarGW_self, ← sInf_pointMeanHyp_ePower_coinBetEVar hμ₀_icc] at hlt_env
    have h0_eq : sInf { s : EReal | ∃ Q ∈ pointMeanHyp a b μ₀, s = ePower Q (coinBetEVar μ₀ 0) } =
        0 := by
      have h1 : coinBetEVar (a := a) (b := b) μ₀ 0 = 1 := funext (coinBetEVar_zero μ₀)
      rw [h1]
      exact le_antisymm ((sInf_le (s := { s : EReal | ∃ Q ∈ pointMeanHyp a b μ₀, s = ePower Q 1 })
        ⟨diracIcc ⟨μ₀, hμ₀_icc⟩, by simp [mem_pointMeanHyp_iff], rfl⟩).trans_eq (ePower_one _))
        (le_sInf fun _ ⟨Q, _, hs⟩ ↦ hs ▸ (ePower_one Q).ge)
    have hlt_env' : sInf { s : EReal | ∃ Q ∈ pointMeanHyp a b μ₀,
        s = ePower Q (coinBetEVar μ₀ α) } < 0 := h0_eq ▸ hlt_env
    have hle_reg : sInf { s : EReal | ∃ Q ∈ pointMeanHyp a b μ₀,
        s = ePower Q (coinBetEVar μ₀ α) - gro (pointMeanHyp a b μ₀) Q } ≤
        sInf { s : EReal | ∃ Q ∈ pointMeanHyp a b μ₀, s = ePower Q (coinBetEVar μ₀ α) } := by
      refine le_sInf ?_; rintro _ ⟨Q, hQ, rfl⟩
      refine (sInf_le (s := { s : EReal | ∃ Q ∈ pointMeanHyp a b μ₀,
        s = ePower Q (coinBetEVar μ₀ α) - gro (pointMeanHyp a b μ₀) Q }) ⟨Q, hQ, rfl⟩).trans ?_
      rw [gro_eq_zero_of_mem hQ, sub_zero]
    have hlt_reg := hle_reg.trans_lt hlt_env'
    rw [hregrow.2, regrow_pointMeanHyp_self hμ₀] at hlt_reg
    exact lt_irrefl _ hlt_reg
  · obtain ⟨haμ₀, hμ₀b⟩ := Set.mem_Ioo.mp hμ₀
    obtain ⟨haμ₁, hμ₁b⟩ := Set.mem_Ioo.mp hμ₁
    have hμ₀' : -μ₀ ∈ Set.Ioo (-b) (-a) := ⟨neg_lt_neg hμ₀b, neg_lt_neg haμ₀⟩
    have hμ₁' : -μ₁ ∈ Set.Ioo (-b) (-a) := ⟨neg_lt_neg hμ₁b, neg_lt_neg haμ₁⟩
    by_contra hne
    have hne' : -α ≠ alphaStarRGWPoint (-b) (-a) (-μ₀) (-μ₁) := by
      intro heq; apply hne
      rw [alphaStarRGWPoint_neg_of_lt hμ₀ hμ₁ hlt]; linarith
    have hlt' := sInf_erealCEnvelope_lt_alphaStarRGWPoint_gt hμ₀' hμ₁' (neg_lt_neg hlt)
      (neg_mem_betInterval_iff.mpr hα) hne'
    rw [sInf_envelope_neg_symm (Set.Ioo_subset_Icc_self hμ₁),
      ← sInf_pointMeanHyp_ePower_sub_gro_coinBetEVar hμ₀ hα (Set.Ioo_subset_Icc_self hμ₁),
      hregrow.2, regrow_pointMeanHyp_lt hμ₀ hμ₁ hlt,
      ← coinBetLogRatio_neg_symm μ₀ (alphaStarRGWPoint a b μ₀ μ₁) (alphaMin b μ₀)
        ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩,
      alphaStarRGWPoint_neg_of_lt hμ₀ hμ₁ hlt, alphaMax_neg_symm, neg_neg] at hlt'
    exact lt_irrefl _ hlt'

end PointMeanREGROW

end Papers.arxiv_2601_11347
