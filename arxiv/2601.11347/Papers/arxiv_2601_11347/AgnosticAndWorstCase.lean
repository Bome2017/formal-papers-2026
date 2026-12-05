module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sebastian Arnold and Eugenio Clerico, "Optimal e-values for testing the mean of a bounded random
variable against a composite alternative", arXiv:2601.11347, https://arxiv.org/abs/2601.11347.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2601_11347/README.md. -/

public import Papers.arxiv_2601_11347.BernoulliRegrow
public import Papers.arxiv_2601_11347.OneSidedOptimal
public import Papers.arxiv_2601_11347.PointMeanOptimal

/-!
# Agnostic Alternatives and Worst-Case Distributions (arXiv:2601.11347)

Formalizes Section 3 (`\label{Sec:Results}`, Theorem 1(c) `\label{thm:master_thm}`,
`\label{eq:def_rgw_parameter_for_two_sided}`, the minimal-effect-size addendum, and the worst-case
distributions for point, one-sided, and agnostic testing together with specialization to the
Bernoulli model at $a = 0, b = 1$) and Appendix D (proof of Theorem 1(c)) of Sebastian Arnold and
Eugenio Clerico, *"Optimal e-values for testing the mean of a bounded random variable against a
composite alternative"* (`arXiv:2601.11347` v2).

## Main declarations

- **Agnostic betting parameter and Theorem 1(c)**:
  `alphaStarRGWAgnostic`, `alphaStarRGWAgnostic_mem_Ioo`, `alphaStarRGWAgnostic_eq_iff`,
  `coinBetEVar_alphaStarRGWAgnostic_eq_one_iff`, `grow_agnostic`, `isGROWEVar_agnostic_one`,
  `regrow_agnostic`, `regrow_agnostic_eq_log_half`, `isREGROWEVar_agnostic`,
  `isREGROWEVar_agnostic_coinBetEVar_iff`.
- **Set-valued and minimal effect size alternatives**:
  `grow_meanInSetHyp_of_sInf_sSup`, `isGROWEVar_meanInSetHyp_one`,
  `regrow_meanInSetHyp_of_sInf_sSup`, `isREGROWEVar_meanInSetHyp`, `minimalEffectHyp`,
  `grow_minimalEffect`, `isGROWEVar_minimalEffect_one`, `regrow_minimalEffect`,
  `isREGROWEVar_minimalEffect`.
- **Worst-case distributions and Bernoulli specialization**:
  `alphaStarGW`, `worstCaseTwoPoint`, `ePower_worstCaseTwoPoint_coinBetEVar`,
  `isGROEVar_worstCaseTwoPoint`, `gro_le_gro_diracIcc`, `isGROEVar_diracIcc_of_ge`,
  `isGROEVar_diracIcc_of_le`, `pointMean_worstCase_regrow_eq`, `oneSided_worstCase_grow_and_regrow`,
  `agnostic_worstCase_regrow`, `alphaStarRGWOneSided`, `restrictToBool`,
  `restrictToBool_coinBetEVar_oneSided`, `restrictToBool_coinBetEVar_agnostic`,
  `regrow_agnostic_zero_one_eq_bern`.

## Source correspondence

`arXiv.tex` (`arXiv:2601.11347` v2):
- **Section 3 (`\label{Sec:Results}`, Theorem 1(c) `\label{thm:master_thm}`,
  `\label{eq:def_rgw_parameter_for_two_sided}`) and Appendix D**:
  `alphaStarRGWAgnostic`, `alphaStarRGWAgnostic_mem_Ioo`, `alphaStarRGWAgnostic_eq_iff`,
  `grow_agnostic`, `isGROWEVar_agnostic_one`, `regrow_agnostic`, `isREGROWEVar_agnostic`.
- **Section 3, Theorem 1(c) minimal-effect-size addendum and Appendix D**:
  `grow_meanInSetHyp_of_sInf_sSup`, `regrow_meanInSetHyp_of_sInf_sSup`, `minimalEffectHyp`,
  `grow_minimalEffect`, `regrow_minimalEffect`, `isREGROWEVar_minimalEffect`.
- **Section 3 (worst-case distributions and Bernoulli reduction)**:
  `alphaStarGW`, `worstCaseTwoPoint`, `ePower_worstCaseTwoPoint_coinBetEVar`,
  `isGROEVar_worstCaseTwoPoint`, `gro_le_gro_diracIcc`, `pointMean_worstCase_regrow_eq`,
  `oneSided_worstCase_grow_and_regrow`, `agnostic_worstCase_regrow`, `alphaStarRGWOneSided`,
  `restrictToBool_coinBetEVar_oneSided`, `restrictToBool_coinBetEVar_agnostic`.
-/

@[expose] public section

namespace Papers.arxiv_2601_11347

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

/-! ### Agnostic REGROW parameter and endpoint log-ratio identities -/

section AgnosticParameter

/-- Optimal REGROW betting parameter `α̂* = ((a + b) / 2 - μ₀) / ((μ₀ - a) * (b - μ₀))` for the
agnostic alternative `neMeanHyp a b μ₀` (Eq. (13)). -/
noncomputable def alphaStarRGWAgnostic (a b μ₀ : ℝ) : ℝ :=
  ((a + b) / 2 - μ₀) / ((μ₀ - a) * (b - μ₀))

/-- Definitional expansion of `alphaStarRGWAgnostic`. -/
lemma alphaStarRGWAgnostic_def (a b μ₀ : ℝ) :
    alphaStarRGWAgnostic a b μ₀ = ((a + b) / 2 - μ₀) / ((μ₀ - a) * (b - μ₀)) := rfl

/-- Value of `1 + alphaStarRGWAgnostic a b μ₀ * (b - μ₀)` for `μ₀ ∈ (a, b)`. -/
lemma one_add_alphaStarRGWAgnostic_mul_right {a b μ₀ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b) :
    1 + alphaStarRGWAgnostic a b μ₀ * (b - μ₀) = (b - a) / (2 * (μ₀ - a)) := by
  rw [alphaStarRGWAgnostic_def]; field_simp [(sub_pos.mpr hμ₀.1).ne', (sub_pos.mpr hμ₀.2).ne']; ring

/-- Value of `1 + alphaStarRGWAgnostic a b μ₀ * (a - μ₀)` for `μ₀ ∈ (a, b)`. -/
lemma one_add_alphaStarRGWAgnostic_mul_left {a b μ₀ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b) :
    1 + alphaStarRGWAgnostic a b μ₀ * (a - μ₀) = (b - a) / (2 * (b - μ₀)) := by
  rw [alphaStarRGWAgnostic_def]; field_simp [(sub_pos.mpr hμ₀.1).ne', (sub_pos.mpr hμ₀.2).ne']; ring

private lemma mem_Ioo_betInterval_of_endpoints_pos {a b μ₀ α : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hr : 0 < 1 + α * (b - μ₀)) (hl : 0 < 1 + α * (a - μ₀)) :
    α ∈ Set.Ioo (alphaMin b μ₀) (alphaMax a μ₀) := by
  have h1 : 0 < μ₀ - a := sub_pos.mpr hμ₀.1
  have h2 : 0 < b - μ₀ := sub_pos.mpr hμ₀.2
  refine ⟨?_, ?_⟩
  · have hsc := mul_lt_mul_of_pos_right (by linarith : -1 < α * (b - μ₀)) (inv_pos.mpr h2)
    rw [mul_assoc, mul_inv_cancel₀ h2.ne', mul_one, neg_one_mul] at hsc
    rwa [alphaMin_def, ← neg_sub b μ₀, inv_neg]
  · have hmul : α * (μ₀ - a) < 1 := by linarith [show a - μ₀ = -(μ₀ - a) by ring]
    have hsc := mul_lt_mul_of_pos_right hmul (inv_pos.mpr h1)
    rw [mul_assoc, mul_inv_cancel₀ h1.ne', mul_one, one_mul] at hsc
    rwa [alphaMax_def]

/-- For `μ₀ ∈ (a, b)`, `alphaStarRGWAgnostic a b μ₀` lies strictly in
`(alphaMin b μ₀, alphaMax a μ₀)`. -/
theorem alphaStarRGWAgnostic_mem_Ioo {a b μ₀ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b) :
    alphaStarRGWAgnostic a b μ₀ ∈ Set.Ioo (alphaMin b μ₀) (alphaMax a μ₀) := by
  have hab : a < b := hμ₀.1.trans hμ₀.2
  refine mem_Ioo_betInterval_of_endpoints_pos hμ₀ ?_ ?_
  · rw [one_add_alphaStarRGWAgnostic_mul_right hμ₀]
    exact div_pos (sub_pos.mpr hab) (by linarith [hμ₀.1])
  · rw [one_add_alphaStarRGWAgnostic_mul_left hμ₀]
    exact div_pos (sub_pos.mpr hab) (by linarith [hμ₀.2])

/-- For `μ₀ ∈ (a, b)`, `alphaStarRGWAgnostic a b μ₀` belongs to `betInterval a b μ₀`. -/
lemma alphaStarRGWAgnostic_mem_betInterval {a b μ₀ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b) :
    alphaStarRGWAgnostic a b μ₀ ∈ betInterval a b μ₀ :=
  let h := alphaStarRGWAgnostic_mem_Ioo hμ₀; ⟨h.1.le, h.2.le⟩

/-- For `μ₀ ∈ (a, b)`, the agnostic REGROW e-variable equals `1` iff `μ₀ = (a + b) / 2`. -/
lemma coinBetEVar_alphaStarRGWAgnostic_eq_one_iff {a b μ₀ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b) :
    coinBetEVar (a := a) (b := b) μ₀ (alphaStarRGWAgnostic a b μ₀) = 1 ↔ μ₀ = (a + b) / 2 := by
  refine ⟨fun h ↦ ?_, fun hμ ↦ ?_⟩
  · have hb := congrFun h ⟨b, right_mem_Icc.mpr (hμ₀.1.trans hμ₀.2).le⟩
    simp only [coinBetEVar_right, Pi.one_apply] at hb
    rw [one_add_alphaStarRGWAgnostic_mul_right hμ₀, div_eq_one_iff_eq (by linarith [hμ₀.1])] at hb
    linarith
  · ext x; have h0 : alphaStarRGWAgnostic a b μ₀ = 0 := by simp [alphaStarRGWAgnostic_def, hμ]
    simp [h0]

/-- Explicit logarithm formula for `coinBetLogRatio μ₀ α (alphaMax a μ₀)` at `b` when
`α ∈ (alphaMin b μ₀, alphaMax a μ₀)`. -/
lemma coinBetLogRatio_alphaMax_right_eq {a b μ₀ α : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hα : α ∈ Set.Ioo (alphaMin b μ₀) (alphaMax a μ₀)) :
    coinBetLogRatio μ₀ α (alphaMax a μ₀) ⟨b, right_mem_Icc.mpr (hμ₀.1.trans hμ₀.2).le⟩ =
      (Real.log (((μ₀ - a) / (b - a)) * (1 + α * (b - μ₀))) : EReal) := by
  have hab : a < b := hμ₀.1.trans hμ₀.2
  have h1 : 0 < μ₀ - a := sub_pos.mpr hμ₀.1
  have hden : coinBetEVar μ₀ (alphaMax a μ₀) ⟨b, right_mem_Icc.mpr hab.le⟩ =
      (b - a) / (μ₀ - a) := by
    rw [coinBetEVar_right, alphaMax_def]; field_simp [h1.ne']; ring
  have hden_pos : 0 < coinBetEVar μ₀ (alphaMax a μ₀) ⟨b, right_mem_Icc.mpr hab.le⟩ := by
    rw [hden]; exact div_pos (sub_pos.mpr hab) h1
  rw [coinBetLogRatio_def, erealLogRatio_of_pos (coinBetEVar_right_pos hμ₀ hα.1) hden_pos,
    EReal.coe_eq_coe_iff]
  congr 1; rw [hden, coinBetEVar_right]; field_simp [h1.ne', (sub_pos.mpr hab).ne']

/-- Explicit logarithm formula for `coinBetLogRatio μ₀ α (alphaMin b μ₀)` at `a` when
`α ∈ (alphaMin b μ₀, alphaMax a μ₀)`. -/
lemma coinBetLogRatio_alphaMin_left_eq {a b μ₀ α : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hα : α ∈ Set.Ioo (alphaMin b μ₀) (alphaMax a μ₀)) :
    coinBetLogRatio μ₀ α (alphaMin b μ₀) ⟨a, left_mem_Icc.mpr (hμ₀.1.trans hμ₀.2).le⟩ =
      (Real.log (((b - μ₀) / (b - a)) * (1 + α * (a - μ₀))) : EReal) := by
  have hab : a < b := hμ₀.1.trans hμ₀.2
  have h2 : 0 < b - μ₀ := sub_pos.mpr hμ₀.2
  have hden : coinBetEVar μ₀ (alphaMin b μ₀) ⟨a, left_mem_Icc.mpr hab.le⟩ =
      (b - a) / (b - μ₀) := by
    rw [coinBetEVar_left, alphaMin_def, ← neg_sub b μ₀, inv_neg]; field_simp [h2.ne']; ring
  have hden_pos : 0 < coinBetEVar μ₀ (alphaMin b μ₀) ⟨a, left_mem_Icc.mpr hab.le⟩ := by
    rw [hden]; exact div_pos (sub_pos.mpr hab) h2
  rw [coinBetLogRatio_def, erealLogRatio_of_pos (coinBetEVar_left_pos hμ₀ hα.2) hden_pos,
    EReal.coe_eq_coe_iff]
  congr 1; rw [hden, coinBetEVar_left]; field_simp [h2.ne', (sub_pos.mpr hab).ne']

/-- Value of `coinBetLogRatio μ₀ (alphaStarRGWAgnostic a b μ₀) (alphaMax a μ₀)` at `b`. -/
lemma coinBetLogRatio_alphaStarRGWAgnostic_right {a b μ₀ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b) :
    coinBetLogRatio μ₀ (alphaStarRGWAgnostic a b μ₀) (alphaMax a μ₀)
        ⟨b, right_mem_Icc.mpr (hμ₀.1.trans hμ₀.2).le⟩ = (Real.log (1 / 2) : EReal) := by
  rw [coinBetLogRatio_alphaMax_right_eq hμ₀ (alphaStarRGWAgnostic_mem_Ioo hμ₀),
    one_add_alphaStarRGWAgnostic_mul_right hμ₀, EReal.coe_eq_coe_iff]
  congr 1; field_simp [(sub_pos.mpr hμ₀.1).ne', (sub_pos.mpr (hμ₀.1.trans hμ₀.2)).ne']

/-- Value of `coinBetLogRatio μ₀ (alphaStarRGWAgnostic a b μ₀) (alphaMin b μ₀)` at `a`. -/
lemma coinBetLogRatio_alphaStarRGWAgnostic_left {a b μ₀ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b) :
    coinBetLogRatio μ₀ (alphaStarRGWAgnostic a b μ₀) (alphaMin b μ₀)
        ⟨a, left_mem_Icc.mpr (hμ₀.1.trans hμ₀.2).le⟩ = (Real.log (1 / 2) : EReal) := by
  rw [coinBetLogRatio_alphaMin_left_eq hμ₀ (alphaStarRGWAgnostic_mem_Ioo hμ₀),
    one_add_alphaStarRGWAgnostic_mul_left hμ₀, EReal.coe_eq_coe_iff]
  congr 1; field_simp [(sub_pos.mpr hμ₀.2).ne', (sub_pos.mpr (hμ₀.1.trans hμ₀.2)).ne']

/-- Endpoint equalization `F_{α, α_max}(b) = F_{α, α_min}(a)` characterizes
`alphaStarRGWAgnostic a b μ₀` on `betInterval a b μ₀`. -/
theorem alphaStarRGWAgnostic_eq_iff {a b μ₀ α : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hα : α ∈ betInterval a b μ₀) :
    coinBetLogRatio μ₀ α (alphaMax a μ₀) ⟨b, right_mem_Icc.mpr (hμ₀.1.trans hμ₀.2).le⟩ =
      coinBetLogRatio μ₀ α (alphaMin b μ₀) ⟨a, left_mem_Icc.mpr (hμ₀.1.trans hμ₀.2).le⟩ ↔
      α = alphaStarRGWAgnostic a b μ₀ := by
  have hab : a < b := hμ₀.1.trans hμ₀.2
  refine ⟨fun heq ↦ ?_, fun hEq ↦ hEq ▸ (coinBetLogRatio_alphaStarRGWAgnostic_right hμ₀).trans
    (coinBetLogRatio_alphaStarRGWAgnostic_left hμ₀).symm⟩
  rcases (mem_betInterval_iff.mp hα).1.eq_or_lt with hmin | hgt_min
  · rw [← hmin, coinBetLogRatio_self hμ₀ (alphaMin_mem_betInterval hμ₀), coinBetLogRatio_def,
      coinBetEVar_alphaMin_right hμ₀,
      erealLogRatio_of_zero_pos (coinBetEVar_right_pos hμ₀ (alphaMin_lt_alphaMax hμ₀))] at heq
    simp at heq
  rcases (mem_betInterval_iff.mp hα).2.eq_or_lt with hmax | hlt_max
  · rw [hmax, coinBetLogRatio_self hμ₀ (alphaMax_mem_betInterval hμ₀), coinBetLogRatio_def,
      coinBetEVar_alphaMax_left hμ₀,
      erealLogRatio_of_zero_pos (coinBetEVar_left_pos hμ₀ (alphaMin_lt_alphaMax hμ₀))] at heq
    simp at heq
  rw [coinBetLogRatio_alphaMax_right_eq hμ₀ ⟨hgt_min, hlt_max⟩,
    coinBetLogRatio_alphaMin_left_eq hμ₀ ⟨hgt_min, hlt_max⟩, EReal.coe_eq_coe_iff] at heq
  have hp1 : 0 < ((μ₀ - a) / (b - a)) * (1 + α * (b - μ₀)) :=
    mul_pos (div_pos (sub_pos.mpr hμ₀.1) (sub_pos.mpr hab))
      (by simpa [coinBetEVar_right] using coinBetEVar_right_pos hμ₀ hgt_min)
  have hp2 : 0 < ((b - μ₀) / (b - a)) * (1 + α * (a - μ₀)) :=
    mul_pos (div_pos (sub_pos.mpr hμ₀.2) (sub_pos.mpr hab))
      (by simpa [coinBetEVar_left] using coinBetEVar_left_pos hμ₀ hlt_max)
  have harg := Real.log_injOn_pos hp1 hp2 heq
  rw [alphaStarRGWAgnostic_def]
  field_simp [(sub_pos.mpr hab).ne', (sub_pos.mpr hμ₀.1).ne', (sub_pos.mpr hμ₀.2).ne'] at harg ⊢
  linarith

end AgnosticParameter

/-! ### Theorem 3 (agnostic alternative) and set-valued / minimal effect size alternatives -/

section AgnosticAndSetValued

private lemma min_le_convexComb_ereal {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (x y : EReal) :
    min x y ≤ (w : EReal) * x + ((1 - w : ℝ) : EReal) * y := by
  rcases hw0.eq_or_lt with rfl | hw_pos; · simp
  rcases hw1.eq_or_lt with rfl | hw_lt1; · simp
  cases hm : min x y using EReal.rec with
  | bot => exact bot_le
  | top =>
    obtain ⟨hx, hy⟩ := min_eq_top.mp hm
    rw [hx, hy, EReal.coe_mul_top_of_pos hw_pos, EReal.coe_mul_top_of_pos (sub_pos.mpr hw_lt1),
      EReal.top_add_top]
  | coe c =>
    have hcomb : (w : EReal) * (c : EReal) + ((1 - w : ℝ) : EReal) * (c : EReal) = (c : EReal) := by
      rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff]; ring
    exact hcomb ▸ add_le_add
      (mul_le_mul_of_nonneg_left (hm ▸ min_le_left x y) (EReal.coe_nonneg.mpr hw_pos.le))
      (mul_le_mul_of_nonneg_left (hm ▸ min_le_right x y)
        (EReal.coe_nonneg.mpr (sub_nonneg.mpr hw1)))

private lemma continuousAt_log_ratio {μ₀ α β x : ℝ} (hu : 0 < 1 + α * (x - μ₀))
    (hv : 0 < 1 + β * (x - μ₀)) :
    ContinuousAt (fun t : ℝ ↦ Real.log ((1 + α * (t - μ₀)) / (1 + β * (t - μ₀)))) x :=
  (((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).continuousAt
    ).div ((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
    ).continuousAt) hv.ne').log (div_pos hu hv).ne'

private lemma sInf_dirac_le_of_limit {a b : ℝ} (hab : a ≤ b) {J : Set ℝ} (hJ : J ⊆ Set.Icc a b)
    (hJ_ne : J.Nonempty) (hInf : sInf J = a) (hSup : sSup J = b)
    (f : Set.Icc a b → EReal) {S : EReal} (hS : ∀ μ (hμ : μ ∈ J), S ≤ f ⟨μ, hJ hμ⟩)
    (hlim_l : ∀ r : ℝ, f ⟨a, left_mem_Icc.mpr hab⟩ < (r : EReal) →
      ∃ δ > 0, ∀ μ (hμ : μ ∈ J), μ < a + δ → f ⟨μ, hJ hμ⟩ ≤ (r : EReal))
    (hlim_r : ∀ r : ℝ, f ⟨b, right_mem_Icc.mpr hab⟩ < (r : EReal) →
      ∃ δ > 0, ∀ μ (hμ : μ ∈ J), b - δ < μ → f ⟨μ, hJ hμ⟩ ≤ (r : EReal)) :
    S ≤ min (f ⟨a, left_mem_Icc.mpr hab⟩) (f ⟨b, right_mem_Icc.mpr hab⟩) := by
  refine le_min (le_of_forall_gt_imp_ge_of_dense fun z hz ↦ ?_)
    (le_of_forall_gt_imp_ge_of_dense fun z hz ↦ ?_)
  · cases z using EReal.rec with
    | bot => exact (not_lt_of_ge bot_le hz).elim
    | top => obtain ⟨μ, hμ⟩ := hJ_ne; exact (hS μ hμ).trans le_top
    | coe r =>
      obtain ⟨δ, hδ, hcl⟩ := hlim_l r hz
      obtain ⟨μ, hμ, hlt⟩ := exists_lt_of_csInf_lt hJ_ne (hInf ▸ lt_add_of_pos_right a hδ)
      exact (hS μ hμ).trans (hcl μ hμ (hInf ▸ hlt))
  · cases z using EReal.rec with
    | bot => exact (not_lt_of_ge bot_le hz).elim
    | top => obtain ⟨μ, hμ⟩ := hJ_ne; exact (hS μ hμ).trans le_top
    | coe r =>
      obtain ⟨δ, hδ, hcl⟩ := hlim_r r hz
      obtain ⟨μ, hμ, hgt⟩ := exists_lt_of_lt_csSup hJ_ne (hSup ▸ sub_lt_self b hδ)
      exact (hS μ hμ).trans (hcl μ hμ (hSup ▸ hgt))

private lemma worstCaseGrow_meanInSetHyp_eq {a b μ₀ α : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hα : α ∈ betInterval a b μ₀) {J : Set ℝ} (hJ : J ⊆ Set.Icc a b) (hJ_ne : J.Nonempty)
    (hInf : sInf J = a) (hSup : sSup J = b) :
    sInf { s : EReal | ∃ Q ∈ meanInSetHyp a b J, s = ePower Q (coinBetEVar μ₀ α) } =
      min (coinBetLog μ₀ α ⟨a, left_mem_Icc.mpr (hμ₀.1.trans hμ₀.2).le⟩)
        (coinBetLog μ₀ α ⟨b, right_mem_Icc.mpr (hμ₀.1.trans hμ₀.2).le⟩) := by
  have hab : a < b := hμ₀.1.trans hμ₀.2
  refine le_antisymm ?_ ?_
  · refine sInf_dirac_le_of_limit hab.le hJ hJ_ne hInf hSup (coinBetLog μ₀ α)
      (fun μ hμ ↦ (sInf_le (s := { s : EReal | ∃ Q ∈ meanInSetHyp a b J,
        s = ePower Q (coinBetEVar μ₀ α) }) ⟨diracIcc ⟨μ, hJ hμ⟩,
        by rw [mem_meanInSetHyp_iff, probMean_diracIcc]; exact hμ, rfl⟩).trans_eq
        (ePower_diracIcc _ _)) (fun r hz ↦ ?_) (fun r hz ↦ ?_)
    · rcases (mem_betInterval_iff.mp hα).2.eq_or_lt with hmax | hlt_max
      · refine ⟨(μ₀ - a) * Real.exp r, mul_pos (sub_pos.mpr hμ₀.1) (Real.exp_pos r),
          fun μ hμ hlt ↦ ?_⟩
        have heq : 1 + α * (μ - μ₀) = (μ - a) / (μ₀ - a) := by
          rw [hmax, alphaMax_def]; field_simp [(sub_pos.mpr hμ₀.1).ne']; ring
        rw [coinBetLog_def, coinBetEVar_def, heq]
        rcases (sub_nonneg.mpr (hJ hμ).1).eq_or_lt with h0 | hpos
        · simp [← h0]
        · have hp : 0 < (μ - a) / (μ₀ - a) := div_pos hpos (sub_pos.mpr hμ₀.1)
          rw [erealLog_of_pos hp, EReal.coe_le_coe_iff, Real.log_le_iff_le_exp hp,
            div_le_iff₀ (sub_pos.mpr hμ₀.1)]
          linarith [mul_comm (Real.exp r) (μ₀ - a)]
      · have ha_pos := coinBetEVar_left_pos hμ₀ hlt_max
        rw [coinBetLog_def, erealLog_of_pos ha_pos, EReal.coe_lt_coe_iff] at hz
        obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
          (((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
            ).continuousAt).log ha_pos.ne')
          (r - Real.log (coinBetEVar μ₀ α ⟨a, left_mem_Icc.mpr hab.le⟩)) (sub_pos.mpr hz)
        refine ⟨min ((μ₀ - a) / 2) δ, lt_min (half_pos (sub_pos.mpr hμ₀.1)) hδ, fun μ hμ hlt ↦ ?_⟩
        rcases (hJ hμ).1.eq_or_lt with h_eq_a | ha_lt
        · subst h_eq_a
          rw [coinBetLog_def, erealLog_of_pos ha_pos, EReal.coe_le_coe_iff]
          exact hz.le
        · have hμ_oo : μ ∈ Set.Ioo a b :=
            ⟨ha_lt, by linarith [min_le_left ((μ₀ - a) / 2) δ, hμ₀.2]⟩
          rw [coinBetLog_def, erealLog_of_pos (coinBetEVar_pos_of_Ioo_x hμ₀ hα hμ_oo),
            EReal.coe_le_coe_iff]
          have hb := hball (by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hJ hμ).1)]
            linarith [min_le_right ((μ₀ - a) / 2) δ])
          rw [Real.dist_eq] at hb
          dsimp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, id_eq, coinBetEVar_def,
            coinBetEVar_left] at hb ⊢
          linarith [(le_abs_self _).trans hb.le]
    · rcases (mem_betInterval_iff.mp hα).1.eq_or_lt with hmin | hgt_min
      · refine ⟨(b - μ₀) * Real.exp r, mul_pos (sub_pos.mpr hμ₀.2) (Real.exp_pos r),
          fun μ hμ hgt ↦ ?_⟩
        have heq : 1 + α * (μ - μ₀) = (b - μ) / (b - μ₀) := by
          rw [← hmin, alphaMin_def, ← neg_sub b μ₀, inv_neg]
          field_simp [(sub_pos.mpr hμ₀.2).ne']; ring
        rw [coinBetLog_def, coinBetEVar_def, heq]
        rcases (sub_nonneg.mpr (hJ hμ).2).eq_or_lt with h0 | hpos
        · simp [← h0]
        · have hp : 0 < (b - μ) / (b - μ₀) := div_pos hpos (sub_pos.mpr hμ₀.2)
          rw [erealLog_of_pos hp, EReal.coe_le_coe_iff, Real.log_le_iff_le_exp hp,
            div_le_iff₀ (sub_pos.mpr hμ₀.2)]
          linarith [mul_comm (Real.exp r) (b - μ₀)]
      · have hb_pos := coinBetEVar_right_pos hμ₀ hgt_min
        rw [coinBetLog_def, erealLog_of_pos hb_pos, EReal.coe_lt_coe_iff] at hz
        obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
          (((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
            ).continuousAt).log hb_pos.ne')
          (r - Real.log (coinBetEVar μ₀ α ⟨b, right_mem_Icc.mpr hab.le⟩)) (sub_pos.mpr hz)
        refine ⟨min ((b - μ₀) / 2) δ, lt_min (half_pos (sub_pos.mpr hμ₀.2)) hδ, fun μ hμ hgt ↦ ?_⟩
        rcases (hJ hμ).2.eq_or_lt with h_eq_b | hb_lt
        · subst h_eq_b
          rw [coinBetLog_def, erealLog_of_pos hb_pos, EReal.coe_le_coe_iff]
          exact hz.le
        · have hμ_oo : μ ∈ Set.Ioo a b :=
            ⟨by linarith [min_le_left ((b - μ₀) / 2) δ, hμ₀.1], hb_lt⟩
          rw [coinBetLog_def, erealLog_of_pos (coinBetEVar_pos_of_Ioo_x hμ₀ hα hμ_oo),
            EReal.coe_le_coe_iff]
          have hb := hball (by
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hJ hμ).2)]
            linarith [min_le_right ((b - μ₀) / 2) δ])
          rw [Real.dist_eq] at hb
          dsimp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, id_eq, coinBetEVar_def,
            coinBetEVar_right] at hb ⊢
          linarith [(le_abs_self _).trans hb.le]
  · refine le_sInf ?_; rintro _ ⟨Q, _, rfl⟩
    have hmean := probMean_mem_Icc Q
    have h1 : 1 - (b - probMean Q) / (b - a) = (probMean Q - a) / (b - a) := by
      field_simp [(sub_pos.mpr hab).ne']; ring
    refine (min_le_convexComb_ereal
      (div_nonneg (sub_nonneg.mpr hmean.2) (sub_pos.mpr hab).le)
      ((div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_left hmean.1 b)) _ _).trans ?_
    rw [h1, ← erealCEnvelope_coinBetLog hμ₀ hα ⟨probMean Q, hmean⟩]
    exact erealCEnvelope_le_eExpectation (coinBetLog μ₀ α) ⟨probMean Q, hmean⟩ rfl

private lemma worstCaseRegrow_meanInSetHyp_ge {a b μ₀ α : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hα : α ∈ betInterval a b μ₀) (J : Set ℝ) :
    min (coinBetLogRatio μ₀ α (alphaMin b μ₀) ⟨a, left_mem_Icc.mpr (hμ₀.1.trans hμ₀.2).le⟩)
        (coinBetLogRatio μ₀ α (alphaMax a μ₀) ⟨b, right_mem_Icc.mpr (hμ₀.1.trans hμ₀.2).le⟩) ≤
      sInf { s : EReal | ∃ Q ∈ meanInSetHyp a b J,
        s = ePower Q (coinBetEVar μ₀ α) - gro (pointMeanHyp a b μ₀) Q } := by
  have hab : a < b := hμ₀.1.trans hμ₀.2
  refine le_sInf ?_; rintro _ ⟨Q, _, rfl⟩
  rw [ePower_coinBetEVar_sub_gro_pointMeanHyp hμ₀ hα Q]
  refine le_sInf ?_; rintro _ ⟨β, hβ, rfl⟩
  have hmean := probMean_mem_Icc Q
  refine le_trans ?_ (erealCEnvelope_le_eExpectation (coinBetLogRatio μ₀ α β)
    ⟨probMean Q, hmean⟩ rfl)
  rcases le_total β α with hβα | hαβ
  · refine (min_le_left _ _).trans ?_
    have h1 := coinBetLogRatio_mono_beta_of_le hμ₀ hα hβ (mem_betInterval_iff.mp hβ).1
      (x := ⟨a, left_mem_Icc.mpr hab.le⟩) hμ₀.1.le
    rw [← erealCEnvelope_left_endpoint hab.le (coinBetLogRatio μ₀ α β)] at h1
    exact h1.trans (Monotone.erealCEnvelope (coinBetLogRatio_monotone_x hμ₀ hα hβ hβα) hmean.1)
  · refine (min_le_right _ _).trans ?_
    have h1 := coinBetLogRatio_anti_beta_of_ge hμ₀ hα hβ (mem_betInterval_iff.mp hβ).2
      (x := ⟨b, right_mem_Icc.mpr hab.le⟩) hμ₀.2.le
    rw [← erealCEnvelope_right_endpoint hab.le (coinBetLogRatio μ₀ α β)] at h1
    exact h1.trans (Antitone.erealCEnvelope (coinBetLogRatio_antitone_x hμ₀ hα hβ hαβ) hmean.2)

private lemma worstCaseRegrow_meanInSetHyp_le_left {a b μ₀ α : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hα : α ∈ betInterval a b μ₀) {J : Set ℝ}
    (hJ : J ⊆ Set.Icc a b) (hJ_ne : J.Nonempty) (hInf : sInf J = a) :
    sInf { s : EReal | ∃ Q ∈ meanInSetHyp a b J,
        s = ePower Q (coinBetEVar μ₀ α) - gro (pointMeanHyp a b μ₀) Q } ≤
      coinBetLogRatio μ₀ α (alphaMin b μ₀) ⟨a, left_mem_Icc.mpr (hμ₀.1.trans hμ₀.2).le⟩ := by
  have hab : a < b := hμ₀.1.trans hμ₀.2
  refine le_of_forall_gt_imp_ge_of_dense fun z hz ↦ ?_
  cases z using EReal.rec with
  | bot => exact (not_lt_of_ge bot_le hz).elim
  | top =>
    obtain ⟨μ, hμ⟩ := hJ_ne
    exact (sInf_le (s := { s : EReal | ∃ Q ∈ meanInSetHyp a b J,
      s = ePower Q (coinBetEVar μ₀ α) - gro (pointMeanHyp a b μ₀) Q })
      ⟨diracIcc ⟨μ, hJ hμ⟩, by rw [mem_meanInSetHyp_iff, probMean_diracIcc]; exact hμ, rfl⟩).trans
      le_top
  | coe r =>
    have hden_a := coinBetEVar_left_pos hμ₀ (alphaMin_lt_alphaMax hμ₀)
    rcases (mem_betInterval_iff.mp hα).2.eq_or_lt with hmax | hlt_max
    · set δ := min ((μ₀ - a) / 2) ((μ₀ - a) * Real.exp r)
      have hδ : 0 < δ :=
        lt_min (half_pos (sub_pos.mpr hμ₀.1)) (mul_pos (sub_pos.mpr hμ₀.1) (Real.exp_pos r))
      obtain ⟨μ, hμ, hlt⟩ := exists_lt_of_csInf_lt hJ_ne (hInf ▸ lt_add_of_pos_right a hδ)
      rw [hInf] at hlt
      refine (sInf_le (s := { s : EReal | ∃ Q ∈ meanInSetHyp a b J,
        s = ePower Q (coinBetEVar μ₀ α) - gro (pointMeanHyp a b μ₀) Q })
        ⟨diracIcc ⟨μ, hJ hμ⟩,
          by rw [mem_meanInSetHyp_iff, probMean_diracIcc]; exact hμ, rfl⟩).trans ?_
      rw [ePower_coinBetEVar_sub_gro_pointMeanHyp hμ₀ hα]
      refine (sInf_le (s := { s : EReal | ∃ β ∈ betInterval a b μ₀,
        s = eExpectation (diracIcc ⟨μ, hJ hμ⟩) (coinBetLogRatio μ₀ α β) })
        ⟨alphaMin b μ₀, alphaMin_mem_betInterval hμ₀, rfl⟩).trans ?_
      rw [eExpectation_diracIcc]
      rcases (hJ hμ).1.eq_or_lt with h_eq_a | ha_lt
      · subst h_eq_a
        rw [coinBetLogRatio_def, hmax, coinBetEVar_alphaMax_left hμ₀,
          erealLogRatio_of_zero_pos hden_a]
        exact bot_le
      · have hμ_lt_μ₀ : μ < μ₀ := by
          linarith [min_le_left ((μ₀ - a) / 2) ((μ₀ - a) * Real.exp r), hμ₀.1]
        have hnum_eq : coinBetEVar μ₀ α ⟨μ, hJ hμ⟩ = (μ - a) / (μ₀ - a) := by
          rw [coinBetEVar_def, hmax, alphaMax_def]; field_simp [(sub_pos.mpr hμ₀.1).ne']; ring
        have hden_eq : coinBetEVar μ₀ (alphaMin b μ₀) ⟨μ, hJ hμ⟩ = (b - μ) / (b - μ₀) := by
          rw [coinBetEVar_def, alphaMin_def, ← neg_sub b μ₀, inv_neg]
          field_simp [(sub_pos.mpr hμ₀.2).ne']; ring
        have hnum_pos : 0 < coinBetEVar μ₀ α ⟨μ, hJ hμ⟩ := by
          rw [hnum_eq]; exact div_pos (sub_pos.mpr ha_lt) (sub_pos.mpr hμ₀.1)
        have hden_gt1 : 1 < coinBetEVar μ₀ (alphaMin b μ₀) ⟨μ, hJ hμ⟩ := by
          rw [hden_eq, one_lt_div (sub_pos.mpr hμ₀.2)]; linarith
        rw [coinBetLogRatio_def, erealLogRatio_of_pos hnum_pos (zero_lt_one.trans hden_gt1),
          EReal.coe_le_coe_iff,
          Real.log_le_iff_le_exp (div_pos hnum_pos (zero_lt_one.trans hden_gt1))]
        refine (div_le_self hnum_pos.le hden_gt1.le).trans ?_
        rw [hnum_eq, div_le_iff₀ (sub_pos.mpr hμ₀.1)]
        linarith [min_le_right ((μ₀ - a) / 2) ((μ₀ - a) * Real.exp r),
          mul_comm (Real.exp r) (μ₀ - a)]
    · have hnum_a := coinBetEVar_left_pos hμ₀ hlt_max
      rw [coinBetLogRatio_def, erealLogRatio_of_pos hnum_a hden_a, EReal.coe_lt_coe_iff] at hz
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (continuousAt_log_ratio hnum_a hden_a)
        (r - Real.log ((1 + α * (a - μ₀)) / (1 + alphaMin b μ₀ * (a - μ₀)))) (sub_pos.mpr hz)
      obtain ⟨μ, hμ, hlt⟩ := exists_lt_of_csInf_lt hJ_ne
        (hInf ▸ lt_add_of_pos_right a (lt_min (div_pos (sub_pos.mpr hab) zero_lt_two) hδ))
      rw [hInf] at hlt
      refine (sInf_le (s := { s : EReal | ∃ Q ∈ meanInSetHyp a b J,
        s = ePower Q (coinBetEVar μ₀ α) - gro (pointMeanHyp a b μ₀) Q })
        ⟨diracIcc ⟨μ, hJ hμ⟩,
          by rw [mem_meanInSetHyp_iff, probMean_diracIcc]; exact hμ, rfl⟩).trans ?_
      rw [ePower_coinBetEVar_sub_gro_pointMeanHyp hμ₀ hα]
      refine (sInf_le (s := { s : EReal | ∃ β ∈ betInterval a b μ₀,
        s = eExpectation (diracIcc ⟨μ, hJ hμ⟩) (coinBetLogRatio μ₀ α β) })
        ⟨alphaMin b μ₀, alphaMin_mem_betInterval hμ₀, rfl⟩).trans ?_
      rw [eExpectation_diracIcc]
      rcases (hJ hμ).1.eq_or_lt with h_eq_a | ha_lt
      · subst h_eq_a
        rw [coinBetLogRatio_def, erealLogRatio_of_pos hnum_a hden_a, EReal.coe_le_coe_iff]
        dsimp only [coinBetEVar_left]
        exact hz.le
      · have hμ_oo : μ ∈ Set.Ioo a b := ⟨ha_lt, by linarith [min_le_left ((b - a) / 2) δ]⟩
        rw [coinBetLogRatio_def, erealLogRatio_of_pos (coinBetEVar_pos_of_Ioo_x hμ₀ hα hμ_oo)
          (coinBetEVar_pos_of_Ioo_x hμ₀ (alphaMin_mem_betInterval hμ₀) hμ_oo),
          EReal.coe_le_coe_iff]
        have hb := hball (by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hJ hμ).1)]
          linarith [min_le_right ((b - a) / 2) δ])
        rw [Real.dist_eq] at hb
        dsimp only [coinBetEVar_def, coinBetEVar_left] at hb ⊢
        linarith [(le_abs_self _).trans hb.le]

private lemma worstCaseRegrow_meanInSetHyp_le_right {a b μ₀ α : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hα : α ∈ betInterval a b μ₀) {J : Set ℝ}
    (hJ : J ⊆ Set.Icc a b) (hJ_ne : J.Nonempty) (hSup : sSup J = b) :
    sInf { s : EReal | ∃ Q ∈ meanInSetHyp a b J,
        s = ePower Q (coinBetEVar μ₀ α) - gro (pointMeanHyp a b μ₀) Q } ≤
      coinBetLogRatio μ₀ α (alphaMax a μ₀) ⟨b, right_mem_Icc.mpr (hμ₀.1.trans hμ₀.2).le⟩ := by
  have hab : a < b := hμ₀.1.trans hμ₀.2
  refine le_of_forall_gt_imp_ge_of_dense fun z hz ↦ ?_
  cases z using EReal.rec with
  | bot => exact (not_lt_of_ge bot_le hz).elim
  | top =>
    obtain ⟨μ, hμ⟩ := hJ_ne
    exact (sInf_le (s := { s : EReal | ∃ Q ∈ meanInSetHyp a b J,
      s = ePower Q (coinBetEVar μ₀ α) - gro (pointMeanHyp a b μ₀) Q })
      ⟨diracIcc ⟨μ, hJ hμ⟩, by rw [mem_meanInSetHyp_iff, probMean_diracIcc]; exact hμ, rfl⟩).trans
      le_top
  | coe r =>
    have hden_b := coinBetEVar_right_pos hμ₀ (alphaMin_lt_alphaMax hμ₀)
    rcases (mem_betInterval_iff.mp hα).1.eq_or_lt with hmin | hgt_min
    · set δ := min ((b - μ₀) / 2) ((b - μ₀) * Real.exp r)
      have hδ : 0 < δ :=
        lt_min (half_pos (sub_pos.mpr hμ₀.2)) (mul_pos (sub_pos.mpr hμ₀.2) (Real.exp_pos r))
      obtain ⟨μ, hμ, hgt⟩ := exists_lt_of_lt_csSup hJ_ne (hSup ▸ sub_lt_self b hδ)
      rw [hSup] at hgt
      refine (sInf_le (s := { s : EReal | ∃ Q ∈ meanInSetHyp a b J,
        s = ePower Q (coinBetEVar μ₀ α) - gro (pointMeanHyp a b μ₀) Q })
        ⟨diracIcc ⟨μ, hJ hμ⟩,
          by rw [mem_meanInSetHyp_iff, probMean_diracIcc]; exact hμ, rfl⟩).trans ?_
      rw [ePower_coinBetEVar_sub_gro_pointMeanHyp hμ₀ hα]
      refine (sInf_le (s := { s : EReal | ∃ β ∈ betInterval a b μ₀,
        s = eExpectation (diracIcc ⟨μ, hJ hμ⟩) (coinBetLogRatio μ₀ α β) })
        ⟨alphaMax a μ₀, alphaMax_mem_betInterval hμ₀, rfl⟩).trans ?_
      rw [eExpectation_diracIcc]
      rcases (hJ hμ).2.eq_or_lt with h_eq_b | hb_lt
      · subst h_eq_b
        rw [coinBetLogRatio_def, ← hmin, coinBetEVar_alphaMin_right hμ₀,
          erealLogRatio_of_zero_pos hden_b]
        exact bot_le
      · have hμ₀_lt_μ : μ₀ < μ := by
          linarith [min_le_left ((b - μ₀) / 2) ((b - μ₀) * Real.exp r), hμ₀.2]
        have hnum_eq : coinBetEVar μ₀ α ⟨μ, hJ hμ⟩ = (b - μ) / (b - μ₀) := by
          rw [coinBetEVar_def, ← hmin, alphaMin_def, ← neg_sub b μ₀, inv_neg]
          field_simp [(sub_pos.mpr hμ₀.2).ne']; ring
        have hden_eq : coinBetEVar μ₀ (alphaMax a μ₀) ⟨μ, hJ hμ⟩ = (μ - a) / (μ₀ - a) := by
          rw [coinBetEVar_def, alphaMax_def]; field_simp [(sub_pos.mpr hμ₀.1).ne']; ring
        have hnum_pos : 0 < coinBetEVar μ₀ α ⟨μ, hJ hμ⟩ := by
          rw [hnum_eq]; exact div_pos (sub_pos.mpr hb_lt) (sub_pos.mpr hμ₀.2)
        have hden_gt1 : 1 < coinBetEVar μ₀ (alphaMax a μ₀) ⟨μ, hJ hμ⟩ := by
          rw [hden_eq, one_lt_div (sub_pos.mpr hμ₀.1)]; linarith
        rw [coinBetLogRatio_def, erealLogRatio_of_pos hnum_pos (zero_lt_one.trans hden_gt1),
          EReal.coe_le_coe_iff,
          Real.log_le_iff_le_exp (div_pos hnum_pos (zero_lt_one.trans hden_gt1))]
        refine (div_le_self hnum_pos.le hden_gt1.le).trans ?_
        rw [hnum_eq, div_le_iff₀ (sub_pos.mpr hμ₀.2)]
        linarith [min_le_right ((b - μ₀) / 2) ((b - μ₀) * Real.exp r),
          mul_comm (Real.exp r) (b - μ₀)]
    · have hnum_b := coinBetEVar_right_pos hμ₀ hgt_min
      rw [coinBetLogRatio_def, erealLogRatio_of_pos hnum_b hden_b, EReal.coe_lt_coe_iff] at hz
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (continuousAt_log_ratio hnum_b hden_b)
        (r - Real.log ((1 + α * (b - μ₀)) / (1 + alphaMax a μ₀ * (b - μ₀)))) (sub_pos.mpr hz)
      obtain ⟨μ, hμ, hgt⟩ := exists_lt_of_lt_csSup hJ_ne
        (hSup ▸ sub_lt_self b (lt_min (div_pos (sub_pos.mpr hab) zero_lt_two) hδ))
      rw [hSup] at hgt
      refine (sInf_le (s := { s : EReal | ∃ Q ∈ meanInSetHyp a b J,
        s = ePower Q (coinBetEVar μ₀ α) - gro (pointMeanHyp a b μ₀) Q })
        ⟨diracIcc ⟨μ, hJ hμ⟩,
          by rw [mem_meanInSetHyp_iff, probMean_diracIcc]; exact hμ, rfl⟩).trans ?_
      rw [ePower_coinBetEVar_sub_gro_pointMeanHyp hμ₀ hα]
      refine (sInf_le (s := { s : EReal | ∃ β ∈ betInterval a b μ₀,
        s = eExpectation (diracIcc ⟨μ, hJ hμ⟩) (coinBetLogRatio μ₀ α β) })
        ⟨alphaMax a μ₀, alphaMax_mem_betInterval hμ₀, rfl⟩).trans ?_
      rw [eExpectation_diracIcc]
      rcases (hJ hμ).2.eq_or_lt with h_eq_b | hb_lt
      · subst h_eq_b
        rw [coinBetLogRatio_def, erealLogRatio_of_pos hnum_b hden_b, EReal.coe_le_coe_iff]
        dsimp only [coinBetEVar_right]
        exact hz.le
      · have hμ_oo : μ ∈ Set.Ioo a b := ⟨by linarith [min_le_left ((b - a) / 2) δ], hb_lt⟩
        rw [coinBetLogRatio_def, erealLogRatio_of_pos (coinBetEVar_pos_of_Ioo_x hμ₀ hα hμ_oo)
          (coinBetEVar_pos_of_Ioo_x hμ₀ (alphaMax_mem_betInterval hμ₀) hμ_oo),
          EReal.coe_le_coe_iff]
        have hb := hball (by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hJ hμ).2)]
          linarith [min_le_right ((b - a) / 2) δ])
        rw [Real.dist_eq] at hb
        dsimp only [coinBetEVar_def, coinBetEVar_right] at hb ⊢
        linarith [(le_abs_self _).trans hb.le]

/-- For any nonempty `J ⊆ [a, b]` with `sInf J = a` and `sSup J = b`, `grow` against
`meanInSetHyp a b J` vanishes (Section 3, Theorem 1(c) and Appendix D). -/
theorem grow_meanInSetHyp_of_sInf_sSup {a b μ₀ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b) {J : Set ℝ}
    (hJ : J ⊆ Set.Icc a b) (hJ_ne : J.Nonempty) (hInf : sInf J = a) (hSup : sSup J = b) :
    grow (pointMeanHyp a b μ₀) (meanInSetHyp a b J) = 0 := by
  obtain ⟨μ, hμ⟩ := hJ_ne
  refine le_antisymm ?_ (grow_nonneg ⟨diracIcc ⟨μ, hJ hμ⟩,
    by rw [mem_meanInSetHyp_iff, probMean_diracIcc]; exact hμ⟩)
  let 𝒞 : Set (Set.Icc a b → ℝ) := { E | ∃ α ∈ betInterval a b μ₀, E = coinBetEVar μ₀ α }
  rw [grow_eq_sSup_of_domination (𝒞 := 𝒞)
    (fun _ ⟨α, hα, hE⟩ ↦ hE ▸ coinBetEVar_isEVariableFor_pointMean hμ₀ hα)
    (fun E hE ↦ let ⟨α, hα, hle⟩ := prop_coin_betting_optimal_class hμ₀ hE
      ⟨coinBetEVar μ₀ α, ⟨α, hα, rfl⟩, hle⟩)]
  refine sSup_le ?_; rintro _ ⟨_, ⟨α, hα, rfl⟩, rfl⟩
  rw [worstCaseGrow_meanInSetHyp_eq hμ₀ hα hJ ⟨μ, hμ⟩ hInf hSup]
  rcases le_total 0 α with hα0 | hα0
  · refine (min_le_left _ _).trans ?_; rw [coinBetLog_def, ← erealLog_one]
    exact erealLog_mono (by rw [coinBetEVar_left]; nlinarith [hμ₀.1])
  · refine (min_le_right _ _).trans ?_; rw [coinBetLog_def, ← erealLog_one]
    exact erealLog_mono (by rw [coinBetEVar_right]; nlinarith [hμ₀.2])

/-- The constant e-variable `1` is GROW-optimal for `pointMeanHyp a b μ₀` against
`meanInSetHyp a b J` whenever `J ⊆ [a, b]` is nonempty with `sInf J = a` and `sSup J = b`. -/
theorem isGROWEVar_meanInSetHyp_one {a b μ₀ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b) {J : Set ℝ}
    (hJ : J ⊆ Set.Icc a b) (hJ_ne : J.Nonempty) (hInf : sInf J = a) (hSup : sSup J = b) :
    IsGROWEVar (pointMeanHyp a b μ₀) (meanInSetHyp a b J) 1 := by
  refine ⟨isEVariableFor_one _, ?_⟩
  rw [grow_meanInSetHyp_of_sInf_sSup hμ₀ hJ hJ_ne hInf hSup]
  obtain ⟨μ, hμ⟩ := hJ_ne
  exact le_antisymm
    ((sInf_le (s := { s : EReal | ∃ Q ∈ meanInSetHyp a b J, s = ePower Q 1 })
      ⟨diracIcc ⟨μ, hJ hμ⟩, by rw [mem_meanInSetHyp_iff, probMean_diracIcc]; exact hμ,
        rfl⟩).trans_eq (ePower_one _))
    (le_sInf fun _ ⟨Q, _, hs⟩ ↦ hs ▸ (ePower_one Q).ge)

/-- For any nonempty `J ⊆ [a, b]` with `sInf J = a` and `sSup J = b`, `regrow` against
`meanInSetHyp a b J` equals `Real.log (1 / 2)` (Section 3, Theorem 1(c) and Appendix D). -/
theorem regrow_meanInSetHyp_of_sInf_sSup {a b μ₀ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b) {J : Set ℝ}
    (hJ : J ⊆ Set.Icc a b) (hJ_ne : J.Nonempty) (hInf : sInf J = a) (hSup : sSup J = b) :
    regrow (pointMeanHyp a b μ₀) (meanInSetHyp a b J) = (Real.log (1 / 2) : EReal) := by
  let 𝒞 : Set (Set.Icc a b → ℝ) := { E | ∃ α ∈ betInterval a b μ₀, E = coinBetEVar μ₀ α }
  rw [regrow_eq_sSup_of_domination (𝒞 := 𝒞)
    (fun _ ⟨α, hα, hE⟩ ↦ hE ▸ coinBetEVar_isEVariableFor_pointMean hμ₀ hα)
    (fun E hE ↦ let ⟨α, hα, hle⟩ := prop_coin_betting_optimal_class hμ₀ hE
      ⟨coinBetEVar μ₀ α, ⟨α, hα, rfl⟩, hle⟩)]
  set αhat := alphaStarRGWAgnostic a b μ₀
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_; rintro _ ⟨_, ⟨α, hα, rfl⟩, rfl⟩
    rcases le_total α αhat with hle | hge
    · exact (worstCaseRegrow_meanInSetHyp_le_right hμ₀ hα hJ hJ_ne hSup).trans
        ((coinBetLogRatio_mono_alpha_of_ge hμ₀ hα (alphaMax_mem_betInterval hμ₀)
          (hle : α ≤ alphaStarRGWAgnostic a b μ₀)
          (x := ⟨b, right_mem_Icc.mpr (hμ₀.1.trans hμ₀.2).le⟩) hμ₀.2.le).trans_eq
          (coinBetLogRatio_alphaStarRGWAgnostic_right hμ₀))
    · exact (worstCaseRegrow_meanInSetHyp_le_left hμ₀ hα hJ hJ_ne hInf).trans
        ((coinBetLogRatio_anti_alpha_of_le hμ₀ hα (alphaMin_mem_betInterval hμ₀)
          (hge : alphaStarRGWAgnostic a b μ₀ ≤ α)
          (x := ⟨a, left_mem_Icc.mpr (hμ₀.1.trans hμ₀.2).le⟩) hμ₀.1.le).trans_eq
          (coinBetLogRatio_alphaStarRGWAgnostic_left hμ₀))
  · refine le_trans ?_ (le_sSup (s := { r : EReal | ∃ E ∈ 𝒞,
      r = sInf { s : EReal | ∃ Q ∈ meanInSetHyp a b J,
        s = ePower Q E - gro (pointMeanHyp a b μ₀) Q } })
      ⟨coinBetEVar μ₀ αhat, ⟨αhat, alphaStarRGWAgnostic_mem_betInterval hμ₀, rfl⟩, rfl⟩)
    rw [le_antisymm (le_min
        (worstCaseRegrow_meanInSetHyp_le_left hμ₀ (alphaStarRGWAgnostic_mem_betInterval hμ₀)
          hJ hJ_ne hInf)
        (worstCaseRegrow_meanInSetHyp_le_right hμ₀ (alphaStarRGWAgnostic_mem_betInterval hμ₀)
          hJ hJ_ne hSup))
      (worstCaseRegrow_meanInSetHyp_ge hμ₀ (alphaStarRGWAgnostic_mem_betInterval hμ₀) J),
      coinBetLogRatio_alphaStarRGWAgnostic_left hμ₀,
      coinBetLogRatio_alphaStarRGWAgnostic_right hμ₀, min_self]

/-- `coinBetEVar μ₀ (alphaStarRGWAgnostic a b μ₀)` is REGROW-optimal for `pointMeanHyp a b μ₀`
against `meanInSetHyp a b J` when `J ⊆ [a, b]` is nonempty with `sInf J = a` and `sSup J = b`. -/
theorem isREGROWEVar_meanInSetHyp {a b μ₀ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b) {J : Set ℝ}
    (hJ : J ⊆ Set.Icc a b) (hJ_ne : J.Nonempty) (hInf : sInf J = a) (hSup : sSup J = b) :
    IsREGROWEVar (pointMeanHyp a b μ₀) (meanInSetHyp a b J)
      (coinBetEVar μ₀ (alphaStarRGWAgnostic a b μ₀)) := by
  have hbet := alphaStarRGWAgnostic_mem_betInterval hμ₀
  refine ⟨coinBetEVar_isEVariableFor_pointMean hμ₀ hbet, ?_⟩
  rw [le_antisymm (le_min (worstCaseRegrow_meanInSetHyp_le_left hμ₀ hbet hJ hJ_ne hInf)
      (worstCaseRegrow_meanInSetHyp_le_right hμ₀ hbet hJ hJ_ne hSup))
    (worstCaseRegrow_meanInSetHyp_ge hμ₀ hbet J), coinBetLogRatio_alphaStarRGWAgnostic_left hμ₀,
    coinBetLogRatio_alphaStarRGWAgnostic_right hμ₀, min_self,
    regrow_meanInSetHyp_of_sInf_sSup hμ₀ hJ hJ_ne hInf hSup]

private lemma neMeanHyp_eq_meanInSetHyp (a b μ₀ : ℝ) :
    neMeanHyp a b μ₀ = meanInSetHyp a b (Set.Icc a b \ {μ₀}) := by
  ext Q; simp only [mem_neMeanHyp_iff, mem_meanInSetHyp_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ ⟨probMean_mem_Icc Q, h⟩, fun h ↦ h.2⟩

private lemma endpoints_in_Icc_diff_singleton {a b μ₀ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b) :
    let J := Set.Icc a b \ {μ₀}
    J ⊆ Set.Icc a b ∧ J.Nonempty ∧ sInf J = a ∧ sSup J = b := by
  intro J
  have hab : a < b := hμ₀.1.trans hμ₀.2
  have haJ : a ∈ J := ⟨left_mem_Icc.mpr hab.le, by simp [hμ₀.1.ne]⟩
  have hbJ : b ∈ J := ⟨right_mem_Icc.mpr hab.le, by simp [hμ₀.2.ne']⟩
  exact ⟨Set.sdiff_subset, ⟨a, haJ⟩,
    le_antisymm (csInf_le ⟨a, fun _ h ↦ h.1.1⟩ haJ) (le_csInf ⟨a, haJ⟩ fun _ h ↦ h.1.1),
    le_antisymm (csSup_le ⟨b, hbJ⟩ fun _ h ↦ h.1.2) (le_csSup ⟨b, fun _ h ↦ h.1.2⟩ hbJ)⟩

/-- **Theorem 1(c) (GROW for agnostic alternative)**: for `μ₀ ∈ (a, b)`,
`grow (pointMeanHyp a b μ₀) (neMeanHyp a b μ₀) = 0`. -/
theorem grow_agnostic {a b μ₀ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b) :
    grow (pointMeanHyp a b μ₀) (neMeanHyp a b μ₀) = 0 := by
  obtain ⟨hJ, hne, hinf, hsup⟩ := endpoints_in_Icc_diff_singleton hμ₀
  rw [neMeanHyp_eq_meanInSetHyp]; exact grow_meanInSetHyp_of_sInf_sSup hμ₀ hJ hne hinf hsup

/-- **Theorem 1(c) (GROW e-variable for agnostic alternative)**: the trivial constant e-variable `1`
is GROW-optimal for `pointMeanHyp a b μ₀` against `neMeanHyp a b μ₀`. -/
theorem isGROWEVar_agnostic_one {a b μ₀ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b) :
    IsGROWEVar (pointMeanHyp a b μ₀) (neMeanHyp a b μ₀) 1 := by
  obtain ⟨hJ, hne, hinf, hsup⟩ := endpoints_in_Icc_diff_singleton hμ₀
  rw [neMeanHyp_eq_meanInSetHyp]; exact isGROWEVar_meanInSetHyp_one hμ₀ hJ hne hinf hsup

/-- **Theorem 1(c) (REGROW value for agnostic alternative)**: for `μ₀ ∈ (a, b)`,
`regrow (pointMeanHyp a b μ₀) (neMeanHyp a b μ₀)` equals
`coinBetLogRatio μ₀ (alphaStarRGWAgnostic a b μ₀) (alphaMax a μ₀) ⟨b, _⟩`. -/
theorem regrow_agnostic {a b μ₀ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b) :
    regrow (pointMeanHyp a b μ₀) (neMeanHyp a b μ₀) =
      coinBetLogRatio μ₀ (alphaStarRGWAgnostic a b μ₀) (alphaMax a μ₀)
        ⟨b, right_mem_Icc.mpr (hμ₀.1.trans hμ₀.2).le⟩ := by
  obtain ⟨hJ, hne, hinf, hsup⟩ := endpoints_in_Icc_diff_singleton hμ₀
  rw [neMeanHyp_eq_meanInSetHyp, regrow_meanInSetHyp_of_sInf_sSup hμ₀ hJ hne hinf hsup,
    coinBetLogRatio_alphaStarRGWAgnostic_right hμ₀]

/-- Explicit value `regrow (pointMeanHyp a b μ₀) (neMeanHyp a b μ₀) = Real.log (1 / 2)`. -/
theorem regrow_agnostic_eq_log_half {a b μ₀ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b) :
    regrow (pointMeanHyp a b μ₀) (neMeanHyp a b μ₀) = (Real.log (1 / 2) : EReal) := by
  rw [regrow_agnostic hμ₀, coinBetLogRatio_alphaStarRGWAgnostic_right hμ₀]

/-- **Theorem 1(c) (REGROW e-variable for agnostic alternative)**:
`coinBetEVar μ₀ (alphaStarRGWAgnostic a b μ₀)` is REGROW-optimal for `pointMeanHyp a b μ₀`
against `neMeanHyp a b μ₀`. -/
theorem isREGROWEVar_agnostic {a b μ₀ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b) :
    IsREGROWEVar (pointMeanHyp a b μ₀) (neMeanHyp a b μ₀)
      (coinBetEVar μ₀ (alphaStarRGWAgnostic a b μ₀)) := by
  obtain ⟨hJ, hne, hinf, hsup⟩ := endpoints_in_Icc_diff_singleton hμ₀
  rw [neMeanHyp_eq_meanInSetHyp]; exact isREGROWEVar_meanInSetHyp hμ₀ hJ hne hinf hsup

/-- Uniqueness of `alphaStarRGWAgnostic a b μ₀` among all coin-betting e-variables for the
agnostic REGROW problem. -/
theorem isREGROWEVar_agnostic_coinBetEVar_iff {a b μ₀ α : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hα : α ∈ betInterval a b μ₀) :
    IsREGROWEVar (pointMeanHyp a b μ₀) (neMeanHyp a b μ₀) (coinBetEVar μ₀ α) ↔
      α = alphaStarRGWAgnostic a b μ₀ := by
  have hab : a < b := hμ₀.1.trans hμ₀.2
  refine ⟨fun hreg ↦ ?_, fun hEq ↦ hEq ▸ isREGROWEVar_agnostic hμ₀⟩
  have hval := hreg.2; rw [regrow_agnostic_eq_log_half hμ₀] at hval
  set αhat := alphaStarRGWAgnostic a b μ₀
  rcases lt_trichotomy α αhat with hlt | rfl | hgt
  · exfalso
    have hle_b : (Real.log (1 / 2) : EReal) ≤
        coinBetLogRatio μ₀ α (alphaMax a μ₀) ⟨b, right_mem_Icc.mpr hab.le⟩ := by
      rw [← hval]
      refine (sInf_le (s := { s : EReal | ∃ Q ∈ neMeanHyp a b μ₀,
        s = ePower Q (coinBetEVar μ₀ α) - gro (pointMeanHyp a b μ₀) Q })
        ⟨diracIcc ⟨b, right_mem_Icc.mpr hab.le⟩,
          by rw [mem_neMeanHyp_iff, probMean_diracIcc]; exact hμ₀.2.ne', rfl⟩).trans ?_
      rw [ePower_coinBetEVar_sub_gro_pointMeanHyp hμ₀ hα]
      exact (sInf_le (s := { s : EReal | ∃ β ∈ betInterval a b μ₀,
        s = eExpectation (diracIcc ⟨b, right_mem_Icc.mpr hab.le⟩) (coinBetLogRatio μ₀ α β) })
        ⟨alphaMax a μ₀, alphaMax_mem_betInterval hμ₀, rfl⟩).trans_eq (eExpectation_diracIcc _ _)
    rcases (mem_betInterval_iff.mp hα).1.eq_or_lt with hmin | hgt_min
    · rw [← hmin, coinBetLogRatio_def, coinBetEVar_alphaMin_right hμ₀,
        erealLogRatio_of_zero_pos (coinBetEVar_right_pos hμ₀ (alphaMin_lt_alphaMax hμ₀))] at hle_b
      simp at hle_b
    · rw [coinBetLogRatio_alphaMax_right_eq hμ₀
        ⟨hgt_min, hlt.trans (alphaStarRGWAgnostic_mem_Ioo hμ₀).2⟩, EReal.coe_le_coe_iff] at hle_b
      have hp1 : 0 < ((μ₀ - a) / (b - a)) * (1 + α * (b - μ₀)) :=
        mul_pos (div_pos (sub_pos.mpr hμ₀.1) (sub_pos.mpr hab))
          (by simpa [coinBetEVar_right] using coinBetEVar_right_pos hμ₀ hgt_min)
      have harg := (Real.log_le_log_iff (by norm_num) hp1).mp hle_b
      have hhalf : ((μ₀ - a) / (b - a)) * (1 + αhat * (b - μ₀)) = 1 / 2 := by
        dsimp [αhat]; rw [one_add_alphaStarRGWAgnostic_mul_right hμ₀]
        field_simp [(sub_pos.mpr hμ₀.1).ne', (sub_pos.mpr hab).ne']
      have hlt_prod : ((μ₀ - a) / (b - a)) * (1 + α * (b - μ₀)) <
          ((μ₀ - a) / (b - a)) * (1 + αhat * (b - μ₀)) :=
        mul_lt_mul_of_pos_left (by linarith [mul_lt_mul_of_pos_right hlt (sub_pos.mpr hμ₀.2)])
          (div_pos (sub_pos.mpr hμ₀.1) (sub_pos.mpr hab))
      linarith
  · rfl
  · exfalso
    have hle_a : (Real.log (1 / 2) : EReal) ≤
        coinBetLogRatio μ₀ α (alphaMin b μ₀) ⟨a, left_mem_Icc.mpr hab.le⟩ := by
      rw [← hval]
      refine (sInf_le (s := { s : EReal | ∃ Q ∈ neMeanHyp a b μ₀,
        s = ePower Q (coinBetEVar μ₀ α) - gro (pointMeanHyp a b μ₀) Q })
        ⟨diracIcc ⟨a, left_mem_Icc.mpr hab.le⟩,
          by rw [mem_neMeanHyp_iff, probMean_diracIcc]; exact hμ₀.1.ne, rfl⟩).trans ?_
      rw [ePower_coinBetEVar_sub_gro_pointMeanHyp hμ₀ hα]
      exact (sInf_le (s := { s : EReal | ∃ β ∈ betInterval a b μ₀,
        s = eExpectation (diracIcc ⟨a, left_mem_Icc.mpr hab.le⟩) (coinBetLogRatio μ₀ α β) })
        ⟨alphaMin b μ₀, alphaMin_mem_betInterval hμ₀, rfl⟩).trans_eq (eExpectation_diracIcc _ _)
    rcases (mem_betInterval_iff.mp hα).2.eq_or_lt with hmax | hlt_max
    · rw [hmax, coinBetLogRatio_def, coinBetEVar_alphaMax_left hμ₀,
        erealLogRatio_of_zero_pos (coinBetEVar_left_pos hμ₀ (alphaMin_lt_alphaMax hμ₀))] at hle_a
      simp at hle_a
    · rw [coinBetLogRatio_alphaMin_left_eq hμ₀
        ⟨(alphaStarRGWAgnostic_mem_Ioo hμ₀).1.trans hgt, hlt_max⟩, EReal.coe_le_coe_iff] at hle_a
      have hp1 : 0 < ((b - μ₀) / (b - a)) * (1 + α * (a - μ₀)) :=
        mul_pos (div_pos (sub_pos.mpr hμ₀.2) (sub_pos.mpr hab))
          (by simpa [coinBetEVar_left] using coinBetEVar_left_pos hμ₀ hlt_max)
      have harg := (Real.log_le_log_iff (by norm_num) hp1).mp hle_a
      have hhalf : ((b - μ₀) / (b - a)) * (1 + αhat * (a - μ₀)) = 1 / 2 := by
        dsimp [αhat]; rw [one_add_alphaStarRGWAgnostic_mul_left hμ₀]
        field_simp [(sub_pos.mpr hμ₀.2).ne', (sub_pos.mpr hab).ne']
      have hlt_prod : ((b - μ₀) / (b - a)) * (1 + α * (a - μ₀)) <
          ((b - μ₀) / (b - a)) * (1 + αhat * (a - μ₀)) :=
        mul_lt_mul_of_pos_left (by linarith [mul_lt_mul_of_neg_right hgt (sub_neg.mpr hμ₀.1)])
          (div_pos (sub_pos.mpr hμ₀.2) (sub_pos.mpr hab))
      linarith

/-- Minimal effect size alternative `{Q ∈ 𝒫([a, b]) | δ < |probMean Q - μ₀|}` (Section 3,
Theorem 1(c)). -/
def minimalEffectHyp (a b μ₀ δ : ℝ) : Set (ProbabilityMeasure (Set.Icc a b)) :=
  { Q | δ < |probMean Q - μ₀| }

/-- Definitional expansion of `minimalEffectHyp`. -/
lemma minimalEffectHyp_def (a b μ₀ δ : ℝ) :
    minimalEffectHyp a b μ₀ δ = { Q | δ < |probMean Q - μ₀| } := rfl

/-- Membership characterization for `minimalEffectHyp`. -/
@[simp, grind =]
lemma mem_minimalEffectHyp_iff {a b μ₀ δ : ℝ} {Q : ProbabilityMeasure (Set.Icc a b)} :
    Q ∈ minimalEffectHyp a b μ₀ δ ↔ δ < |probMean Q - μ₀| := Iff.rfl

private lemma minimalEffectHyp_eq_meanInSetHyp {a b μ₀ δ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hδ_lt : δ < min (b - μ₀) (μ₀ - a)) :
    let J := { μ ∈ Set.Icc a b | δ < |μ - μ₀| }
    minimalEffectHyp a b μ₀ δ = meanInSetHyp a b J ∧
      J ⊆ Set.Icc a b ∧ J.Nonempty ∧ sInf J = a ∧ sSup J = b := by
  intro J
  have hab : a < b := hμ₀.1.trans hμ₀.2
  have haJ : a ∈ J := ⟨left_mem_Icc.mpr hab.le, by
    rw [abs_of_neg (sub_neg.mpr hμ₀.1), neg_sub]; exact lt_of_lt_of_le hδ_lt (min_le_right _ _)⟩
  have hbJ : b ∈ J := ⟨right_mem_Icc.mpr hab.le, by
    rw [abs_of_pos (sub_pos.mpr hμ₀.2)]; exact lt_of_lt_of_le hδ_lt (min_le_left _ _)⟩
  refine ⟨?_, fun _ h ↦ h.1, ⟨a, haJ⟩,
    le_antisymm (csInf_le ⟨a, fun _ h ↦ h.1.1⟩ haJ) (le_csInf ⟨a, haJ⟩ fun _ h ↦ h.1.1),
    le_antisymm (csSup_le ⟨b, hbJ⟩ fun _ h ↦ h.1.2) (le_csSup ⟨b, fun _ h ↦ h.1.2⟩ hbJ)⟩
  ext Q; simp only [mem_minimalEffectHyp_iff, mem_meanInSetHyp_iff, J, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ ⟨probMean_mem_Icc Q, h⟩, fun h ↦ h.2⟩

/-- For `δ < min (b - μ₀) (μ₀ - a)`, `grow` against `minimalEffectHyp a b μ₀ δ` vanishes. -/
theorem grow_minimalEffect {a b μ₀ δ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hδ_lt : δ < min (b - μ₀) (μ₀ - a)) :
    grow (pointMeanHyp a b μ₀) (minimalEffectHyp a b μ₀ δ) = 0 := by
  obtain ⟨heq, hJ, hne, hinf, hsup⟩ := minimalEffectHyp_eq_meanInSetHyp hμ₀ hδ_lt
  rw [heq]; exact grow_meanInSetHyp_of_sInf_sSup hμ₀ hJ hne hinf hsup

/-- The trivial constant e-variable `1` is GROW-optimal for `pointMeanHyp a b μ₀` against
`minimalEffectHyp a b μ₀ δ` whenever `δ < min (b - μ₀) (μ₀ - a)`. -/
theorem isGROWEVar_minimalEffect_one {a b μ₀ δ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hδ_lt : δ < min (b - μ₀) (μ₀ - a)) :
    IsGROWEVar (pointMeanHyp a b μ₀) (minimalEffectHyp a b μ₀ δ) 1 := by
  obtain ⟨heq, hJ, hne, hinf, hsup⟩ := minimalEffectHyp_eq_meanInSetHyp hμ₀ hδ_lt
  rw [heq]; exact isGROWEVar_meanInSetHyp_one hμ₀ hJ hne hinf hsup

/-- For `δ < min (b - μ₀) (μ₀ - a)`, `regrow` against `minimalEffectHyp a b μ₀ δ` equals
`Real.log (1 / 2)`. -/
theorem regrow_minimalEffect {a b μ₀ δ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hδ_lt : δ < min (b - μ₀) (μ₀ - a)) :
    regrow (pointMeanHyp a b μ₀) (minimalEffectHyp a b μ₀ δ) = (Real.log (1 / 2) : EReal) := by
  obtain ⟨heq, hJ, hne, hinf, hsup⟩ := minimalEffectHyp_eq_meanInSetHyp hμ₀ hδ_lt
  rw [heq]; exact regrow_meanInSetHyp_of_sInf_sSup hμ₀ hJ hne hinf hsup

/-- `coinBetEVar μ₀ (alphaStarRGWAgnostic a b μ₀)` is REGROW-optimal for `pointMeanHyp a b μ₀`
against `minimalEffectHyp a b μ₀ δ` whenever `δ < min (b - μ₀) (μ₀ - a)`. -/
theorem isREGROWEVar_minimalEffect {a b μ₀ δ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hδ_lt : δ < min (b - μ₀) (μ₀ - a)) :
    IsREGROWEVar (pointMeanHyp a b μ₀) (minimalEffectHyp a b μ₀ δ)
      (coinBetEVar μ₀ (alphaStarRGWAgnostic a b μ₀)) := by
  obtain ⟨heq, hJ, hne, hinf, hsup⟩ := minimalEffectHyp_eq_meanInSetHyp hμ₀ hδ_lt
  rw [heq]; exact isREGROWEVar_meanInSetHyp hμ₀ hJ hne hinf hsup

end AgnosticAndSetValued

/-! ### Section 3: Worst-case distributions and Bernoulli specialization -/

section WorstCaseAndBernoulli

/-- Endpoint weight `(b - μ₁) / (b - a)` belongs to `[0, 1]` for `μ₁ ∈ [a, b]` and `a < b`. -/
lemma endpointWeight_mem_Icc {a b μ₁ : ℝ} (hab : a < b) (hμ₁ : μ₁ ∈ Set.Icc a b) :
    (b - μ₁) / (b - a) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (sub_nonneg.mpr hμ₁.2) (sub_pos.mpr hab).le,
    (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_left hμ₁.1 b)⟩

/-- Two-point endpoint probability measure `Q₁ = q δ_a + (1 - q) δ_b` with `q = (b - μ₁) / (b - a)`
and mean `μ₁` (Section 3). -/
noncomputable def worstCaseTwoPoint {a b : ℝ} (hab : a < b) {μ₁ : ℝ} (hμ₁ : μ₁ ∈ Set.Icc a b) :
    ProbabilityMeasure (Set.Icc a b) :=
  twoPointIcc ((b - μ₁) / (b - a)) (endpointWeight_mem_Icc hab hμ₁)
    ⟨a, left_mem_Icc.mpr hab.le⟩ ⟨b, right_mem_Icc.mpr hab.le⟩

/-- Definitional expansion of `worstCaseTwoPoint`. -/
lemma worstCaseTwoPoint_def {a b : ℝ} (hab : a < b) {μ₁ : ℝ} (hμ₁ : μ₁ ∈ Set.Icc a b) :
    worstCaseTwoPoint hab hμ₁ =
      twoPointIcc ((b - μ₁) / (b - a)) (endpointWeight_mem_Icc hab hμ₁)
        ⟨a, left_mem_Icc.mpr hab.le⟩ ⟨b, right_mem_Icc.mpr hab.le⟩ := rfl

/-- `worstCaseTwoPoint hab hμ₁` belongs to `pointMeanHyp a b μ₁`. -/
theorem worstCaseTwoPoint_mem_pointMeanHyp {a b : ℝ} (hab : a < b) {μ₁ : ℝ}
    (hμ₁ : μ₁ ∈ Set.Icc a b) :
    worstCaseTwoPoint hab hμ₁ ∈ pointMeanHyp a b μ₁ := by
  rw [mem_pointMeanHyp_iff, worstCaseTwoPoint_def, probMean_twoPointIcc]
  field_simp [(sub_pos.mpr hab).ne']; ring

/-- `worstCaseTwoPoint` attains the infimum of `ePower Q (coinBetEVar μ₀ α)` over
`pointMeanHyp a b μ₁` (Section 3). -/
theorem ePower_worstCaseTwoPoint_coinBetEVar {a b μ₀ α μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hα : α ∈ betInterval a b μ₀) (hμ₁ : μ₁ ∈ Set.Icc a b) :
    ePower (worstCaseTwoPoint (hμ₀.1.trans hμ₀.2) hμ₁) (coinBetEVar μ₀ α) =
      sInf { s : EReal | ∃ Q ∈ pointMeanHyp a b μ₁, s = ePower Q (coinBetEVar μ₀ α) } := by
  rw [sInf_pointMeanHyp_ePower_coinBetEVar hμ₁, erealCEnvelope_coinBetLog hμ₀ hα,
    worstCaseTwoPoint_def, ePower_twoPointIcc]
  have h1m : 1 - (b - μ₁) / (b - a) = (μ₁ - a) / (b - a) := by
    field_simp [(sub_pos.mpr (hμ₀.1.trans hμ₀.2)).ne']; ring
  rw [h1m]; rfl

/-- `coinBetEVar μ₀ (alphaStarGW a b μ₀ μ₁)` is the GRO e-variable for `pointMeanHyp a b μ₀`
against `{worstCaseTwoPoint hab hμ₁}` (Section 3). -/
theorem isGROEVar_worstCaseTwoPoint {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) :
    IsGROEVar (pointMeanHyp a b μ₀)
      (worstCaseTwoPoint (hμ₀.1.trans hμ₀.2) (Set.Ioo_subset_Icc_self hμ₁))
      (coinBetEVar μ₀ (alphaStarGW a b μ₀ μ₁)) := by
  have hab : a < b := hμ₀.1.trans hμ₀.2
  have h1 : 0 < μ₀ - a := sub_pos.mpr hμ₀.1
  have h2 : 0 < b - μ₀ := sub_pos.mpr hμ₀.2
  have hba : 0 < b - a := sub_pos.mpr hab
  let Q₁ := worstCaseTwoPoint hab (Set.Ioo_subset_Icc_self hμ₁)
  let αgw := alphaStarGW a b μ₀ μ₁
  have hαgw_ioo := alphaStarGW_mem_Ioo hμ₀ hμ₁
  have hαgw : αgw ∈ betInterval a b μ₀ := ⟨hαgw_ioo.1.le, hαgw_ioo.2.le⟩
  refine ⟨coinBetEVar_isEVariableFor_pointMean hμ₀ hαgw,
    le_antisymm (ePower_le_gro (coinBetEVar_isEVariableFor_pointMean hμ₀ hαgw)) ?_⟩
  rw [gro_pointMeanHyp_eq_sSup hμ₀ Q₁]
  refine sSup_le ?_; rintro _ ⟨β, hβ, rfl⟩
  change ePower Q₁ (coinBetEVar μ₀ β) ≤ ePower Q₁ (coinBetEVar μ₀ αgw)
  dsimp only [Q₁]; rw [worstCaseTwoPoint_def, ePower_twoPointIcc, ePower_twoPointIcc]
  set q : ℝ := (b - μ₁) / (b - a)
  have hq_pos : 0 < q := div_pos (sub_pos.mpr hμ₁.2) hba
  have h1q_pos : 0 < 1 - q := by
    have : 1 - q = (μ₁ - a) / (b - a) := by dsimp [q]; field_simp [hba.ne']; ring
    rw [this]; exact div_pos (sub_pos.mpr hμ₁.1) hba
  rcases (mem_betInterval_iff.mp hβ).1.eq_or_lt with hmin | hgt_min
  · rw [← hmin, coinBetEVar_alphaMin_right hμ₀, erealLog_zero,
      EReal.coe_mul_bot_of_pos h1q_pos, EReal.add_bot]; exact bot_le
  rcases (mem_betInterval_iff.mp hβ).2.eq_or_lt with hmax | hlt_max
  · rw [hmax, coinBetEVar_alphaMax_left hμ₀, erealLog_zero,
      EReal.coe_mul_bot_of_pos hq_pos, EReal.bot_add]; exact bot_le
  have hβ_ioo : β ∈ Set.Ioo (alphaMin b μ₀) (alphaMax a μ₀) := ⟨hgt_min, hlt_max⟩
  have ha_β := coinBetEVar_pos_of_Ioo_alpha hμ₀ hβ_ioo ⟨a, left_mem_Icc.mpr hab.le⟩
  have hb_β := coinBetEVar_pos_of_Ioo_alpha hμ₀ hβ_ioo ⟨b, right_mem_Icc.mpr hab.le⟩
  have ha_gw := coinBetEVar_pos_of_Ioo_alpha hμ₀ hαgw_ioo ⟨a, left_mem_Icc.mpr hab.le⟩
  have hb_gw := coinBetEVar_pos_of_Ioo_alpha hμ₀ hαgw_ioo ⟨b, right_mem_Icc.mpr hab.le⟩
  rw [erealLog_of_pos ha_β, erealLog_of_pos hb_β, erealLog_of_pos ha_gw, erealLog_of_pos hb_gw,
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hlog_a := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos ha_β ha_gw)) hq_pos.le
  have hlog_b := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hb_β hb_gw)) h1q_pos.le
  rw [Real.log_div ha_β.ne' ha_gw.ne'] at hlog_a
  rw [Real.log_div hb_β.ne' hb_gw.ne'] at hlog_b
  have ha_gw_eq : coinBetEVar μ₀ αgw ⟨a, left_mem_Icc.mpr hab.le⟩ = (b - μ₁) / (b - μ₀) := by
    rw [coinBetEVar_left]; dsimp [αgw]; rw [alphaStarGW_def]; field_simp [h1.ne', h2.ne']; ring
  have hb_gw_eq : coinBetEVar μ₀ αgw ⟨b, right_mem_Icc.mpr hab.le⟩ = (μ₁ - a) / (μ₀ - a) := by
    rw [coinBetEVar_right]; dsimp [αgw]; rw [alphaStarGW_def]; field_simp [h1.ne', h2.ne']; ring
  have hlin : q * (coinBetEVar μ₀ β ⟨a, left_mem_Icc.mpr hab.le⟩ /
      coinBetEVar μ₀ αgw ⟨a, left_mem_Icc.mpr hab.le⟩ - 1) +
      (1 - q) * (coinBetEVar μ₀ β ⟨b, right_mem_Icc.mpr hab.le⟩ /
      coinBetEVar μ₀ αgw ⟨b, right_mem_Icc.mpr hab.le⟩ - 1) = 0 := by
    rw [ha_gw_eq, hb_gw_eq, coinBetEVar_left, coinBetEVar_right]; dsimp [q]
    field_simp [hba.ne', h1.ne', h2.ne', (sub_pos.mpr hμ₁.2).ne', (sub_pos.mpr hμ₁.1).ne']; ring
  linarith

/-- Among all distributions `Q ∈ pointMeanHyp a b μ₁`, `diracIcc ⟨μ₁, hμ₁⟩` maximizes
`gro (pointMeanHyp a b μ₀) Q` (Section 3). -/
theorem gro_le_gro_diracIcc {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b) (hμ₁ : μ₁ ∈ Set.Icc a b)
    {Q : ProbabilityMeasure (Set.Icc a b)} (hQ : Q ∈ pointMeanHyp a b μ₁) :
    gro (pointMeanHyp a b μ₀) Q ≤ gro (pointMeanHyp a b μ₀) (diracIcc ⟨μ₁, hμ₁⟩) := by
  rw [gro_pointMeanHyp_eq_sSup hμ₀ Q]
  refine sSup_le ?_; rintro _ ⟨β, hβ, rfl⟩
  set m : ℝ := 1 + β * (μ₁ - μ₀)
  have hm_eq : ∫ x : Set.Icc a b, coinBetEVar μ₀ β x ∂(Q : Measure (Set.Icc a b)) = m := by
    rw [integral_coinBetEVar_eq, mem_pointMeanHyp_iff.mp hQ]
  have hm_nn : 0 ≤ m := hm_eq ▸ integral_nonneg (coinBetEVar_nonneg hμ₀ hβ)
  have hj : ePower Q (coinBetEVar μ₀ β) ≤ erealLog m := by
    rcases hm_nn.eq_or_lt with hm0 | hm_pos
    · have hae0 : coinBetEVar (a := a) (b := b) μ₀ β =ᵐ[(Q : Measure (Set.Icc a b))]
          fun _ ↦ 0 :=
        (integral_eq_zero_iff_of_nonneg (coinBetEVar_nonneg hμ₀ hβ)
          (integrable_coinBetEVar Q μ₀ β)).mp (hm_eq.trans hm0.symm)
      have hae_top :
          (fun x ↦ (-erealLog (coinBetEVar μ₀ β x)).toENNReal) =ᵐ[(Q : Measure (Set.Icc a b))]
          fun _ ↦ ⊤ := hae0.mono fun _ hx ↦ by simp [hx]
      have hneg_top : ∫⁻ x, (-erealLog (coinBetEVar μ₀ β x)).toENNReal
          ∂(Q : Measure (Set.Icc a b)) = ⊤ := by
        rw [lintegral_congr_ae hae_top, lintegral_const, measure_univ, mul_one]
      rw [ePower_def, eExpectation_def, ite_eq_left_iff.mpr (fun h ↦ absurd hneg_top h),
        ← hm0, erealLog_zero]
    · have hpt : ∀ x, erealLog (coinBetEVar μ₀ β x) ≤
          ((Real.log m + coinBetEVar μ₀ β x / m - 1 : ℝ) : EReal) := fun x ↦ by
        rcases (coinBetEVar_nonneg hμ₀ hβ x).eq_or_lt with hx0 | hxpos
        · rw [← hx0, erealLog_zero]; exact bot_le
        · rw [erealLog_of_pos hxpos, EReal.coe_le_coe_iff]
          have hlog := Real.log_le_sub_one_of_pos (div_pos hxpos hm_pos)
          rw [Real.log_div hxpos.ne' hm_pos.ne'] at hlog; linarith
      have hint1 : Integrable (fun x : Set.Icc a b ↦ Real.log m + coinBetEVar μ₀ β x / m)
          (Q : Measure (Set.Icc a b)) :=
        (integrable_const _).add ((integrable_coinBetEVar Q μ₀ β).div_const m)
      have hint : Integrable (fun x : Set.Icc a b ↦ Real.log m + coinBetEVar μ₀ β x / m - 1)
          (Q : Measure (Set.Icc a b)) :=
        hint1.sub (integrable_const 1)
      have hint_eq : ∫ x : Set.Icc a b, (Real.log m + coinBetEVar μ₀ β x / m - 1)
          ∂(Q : Measure (Set.Icc a b)) = Real.log m := by
        rw [integral_sub hint1 (integrable_const 1),
          integral_add (integrable_const _) ((integrable_coinBetEVar Q μ₀ β).div_const m),
          integral_div, integral_const, integral_const, probReal_univ, smul_eq_mul, smul_eq_mul,
          one_mul, one_mul, hm_eq, div_self hm_pos.ne']
        ring
      refine (eExpectation_mono Q hpt).trans ((eExpectation_coe_of_integrable Q hint).trans_le ?_)
      rw [erealLog_of_pos hm_pos, EReal.coe_le_coe_iff, hint_eq]
  have hdir : ePower (diracIcc ⟨μ₁, hμ₁⟩) (coinBetEVar μ₀ β) = erealLog m := by
    rw [ePower_diracIcc, coinBetEVar_def]
  exact hj.trans (hdir ▸ ePower_le_gro (coinBetEVar_isEVariableFor_pointMean hμ₀ hβ))

/-- For `μ₀ ≤ μ₁` in `[a, b]`, `coinBetEVar μ₀ (alphaMax a μ₀)` is GRO-optimal for
`pointMeanHyp a b μ₀` against `diracIcc ⟨μ₁, hμ₁⟩`. -/
theorem isGROEVar_diracIcc_of_ge {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Icc a b) (hge : μ₀ ≤ μ₁) :
    IsGROEVar (pointMeanHyp a b μ₀) (diracIcc ⟨μ₁, hμ₁⟩) (coinBetEVar μ₀ (alphaMax a μ₀)) := by
  refine ⟨coinBetEVar_isEVariableFor_pointMean hμ₀ (alphaMax_mem_betInterval hμ₀), le_antisymm
    (ePower_le_gro (coinBetEVar_isEVariableFor_pointMean hμ₀ (alphaMax_mem_betInterval hμ₀))) ?_⟩
  rw [gro_pointMeanHyp_eq_sSup hμ₀ (diracIcc ⟨μ₁, hμ₁⟩)]
  refine sSup_le ?_; rintro _ ⟨β, hβ, rfl⟩
  change ePower (diracIcc ⟨μ₁, hμ₁⟩) (coinBetEVar μ₀ β) ≤
    ePower (diracIcc ⟨μ₁, hμ₁⟩) (coinBetEVar μ₀ (alphaMax a μ₀))
  rw [ePower_diracIcc, ePower_diracIcc]
  exact erealLog_mono (by rw [coinBetEVar_def, coinBetEVar_def]; nlinarith [sub_nonneg.mpr hge,
    (mem_betInterval_iff.mp hβ).2])

/-- For `μ₁ ≤ μ₀` in `[a, b]`, `coinBetEVar μ₀ (alphaMin b μ₀)` is GRO-optimal for
`pointMeanHyp a b μ₀` against `diracIcc ⟨μ₁, hμ₁⟩`. -/
theorem isGROEVar_diracIcc_of_le {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Icc a b) (hle : μ₁ ≤ μ₀) :
    IsGROEVar (pointMeanHyp a b μ₀) (diracIcc ⟨μ₁, hμ₁⟩) (coinBetEVar μ₀ (alphaMin b μ₀)) := by
  refine ⟨coinBetEVar_isEVariableFor_pointMean hμ₀ (alphaMin_mem_betInterval hμ₀), le_antisymm
    (ePower_le_gro (coinBetEVar_isEVariableFor_pointMean hμ₀ (alphaMin_mem_betInterval hμ₀))) ?_⟩
  rw [gro_pointMeanHyp_eq_sSup hμ₀ (diracIcc ⟨μ₁, hμ₁⟩)]
  refine sSup_le ?_; rintro _ ⟨β, hβ, rfl⟩
  change ePower (diracIcc ⟨μ₁, hμ₁⟩) (coinBetEVar μ₀ β) ≤
    ePower (diracIcc ⟨μ₁, hμ₁⟩) (coinBetEVar μ₀ (alphaMin b μ₀))
  rw [ePower_diracIcc, ePower_diracIcc]
  exact erealLog_mono (by rw [coinBetEVar_def, coinBetEVar_def]; nlinarith [sub_nonpos.mpr hle,
    (mem_betInterval_iff.mp hβ).1])

private lemma ePower_worstCaseTwoPoint_sub_gro_eq {a b μ₀ μ₁ α : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) (hα : α ∈ betInterval a b μ₀) :
    let hab : a < b := hμ₀.1.trans hμ₀.2
    let Q₁ := worstCaseTwoPoint hab (Set.Ioo_subset_Icc_self hμ₁)
    ePower Q₁ (coinBetEVar μ₀ α) - gro (pointMeanHyp a b μ₀) Q₁ =
      coinBetLinearInterp μ₀ α (alphaStarGW a b μ₀ μ₁) ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ := by
  intro hab Q₁
  have hba : 0 < b - a := sub_pos.mpr hab
  let αgw := alphaStarGW a b μ₀ μ₁
  have hαgw_ioo := alphaStarGW_mem_Ioo hμ₀ hμ₁
  have ha_gw := coinBetEVar_pos_of_Ioo_alpha hμ₀ hαgw_ioo ⟨a, left_mem_Icc.mpr hab.le⟩
  have hb_gw := coinBetEVar_pos_of_Ioo_alpha hμ₀ hαgw_ioo ⟨b, right_mem_Icc.mpr hab.le⟩
  rw [← (isGROEVar_worstCaseTwoPoint hμ₀ hμ₁).2]
  dsimp only [Q₁]; rw [worstCaseTwoPoint_def, ePower_twoPointIcc, ePower_twoPointIcc,
    coinBetLinearInterp_def]
  have h1m : 1 - (b - μ₁) / (b - a) = (μ₁ - a) / (b - a) := by field_simp [hba.ne']; ring
  rw [h1m]
  dsimp only
  simp only [coinBetLogRatio_def,
    erealLogRatio_eq_sub (coinBetEVar_nonneg hμ₀ hα ⟨a, left_mem_Icc.mpr hab.le⟩) ha_gw,
    erealLogRatio_eq_sub (coinBetEVar_nonneg hμ₀ hα ⟨b, right_mem_Icc.mpr hab.le⟩) hb_gw,
    erealLog_of_pos ha_gw, erealLog_of_pos hb_gw]
  have hwa : 0 < (b - μ₁) / (b - a) := div_pos (sub_pos.mpr hμ₁.2) hba
  have hwb : 0 < (μ₁ - a) / (b - a) := div_pos (sub_pos.mpr hμ₁.1) hba
  cases hca : erealLog (coinBetEVar μ₀ α ⟨a, left_mem_Icc.mpr hab.le⟩) using EReal.rec with
  | bot =>
    rw [EReal.coe_mul_bot_of_pos hwa, EReal.bot_add, EReal.bot_sub, EReal.bot_sub,
      EReal.coe_mul_bot_of_pos hwa, EReal.bot_add]
  | top => exact absurd hca (erealLog_ne_top _)
  | coe ua =>
    cases hcb : erealLog (coinBetEVar μ₀ α ⟨b, right_mem_Icc.mpr hab.le⟩) using EReal.rec with
    | bot =>
      rw [EReal.coe_mul_bot_of_pos hwb, EReal.add_bot, EReal.bot_sub, EReal.bot_sub,
        EReal.coe_mul_bot_of_pos hwb, EReal.add_bot]
    | top => exact absurd hcb (erealLog_ne_top _)
    | coe ub => norm_cast; ring

/-- Simultaneous REGROW worst-case characterization for `Q₁ = worstCaseTwoPoint` and
`Q₂ = diracIcc ⟨μ₁, _⟩` when `μ₀ < μ₁` (Section 3, Theorem 1(a)). -/
theorem pointMean_worstCase_regrow_eq {a b μ₀ μ₁ α : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) (hgt : μ₀ < μ₁) (hα : α ∈ betInterval a b μ₀) :
    let hab : a < b := hμ₀.1.trans hμ₀.2
    let Q₁ := worstCaseTwoPoint hab (Set.Ioo_subset_Icc_self hμ₁)
    let Q₂ := diracIcc ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩
    ePower Q₁ (coinBetEVar μ₀ α) - gro (pointMeanHyp a b μ₀) Q₁ =
      coinBetLinearInterp μ₀ α (alphaStarGW a b μ₀ μ₁) ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ ∧
    ePower Q₂ (coinBetEVar μ₀ α) - gro (pointMeanHyp a b μ₀) Q₂ =
      coinBetLogRatio μ₀ α (alphaMax a μ₀) ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ := by
  refine ⟨ePower_worstCaseTwoPoint_sub_gro_eq hμ₀ hμ₁ hα, ?_⟩
  rw [← (isGROEVar_diracIcc_of_ge hμ₀ (Set.Ioo_subset_Icc_self hμ₁) hgt.le).2,
    ePower_diracIcc, ePower_diracIcc]
  exact (erealLogRatio_eq_sub (coinBetEVar_nonneg hμ₀ hα _)
    (coinBetEVar_pos_of_Ioo_x hμ₀ (alphaMax_mem_betInterval hμ₀) hμ₁)).symm

/-- Worst-case distributions for the one-sided alternative `gtMeanHyp a b μ₁` (`μ₀ ≤ μ₁`):
`Q₁` is the limiting GROW worst-case distribution, `diracIcc b` maximizes GRO with parameter
`alphaMax a μ₀`, and `Q₁` and `diracIcc b` attain equal relative e-power when
`F_{α, α_max}(b) = G_{α, α*_GW}(μ₁)` (Section 3, Theorem 1(b)). -/
theorem oneSided_worstCase_grow_and_regrow {a b μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hμ₁ : μ₁ ∈ Set.Ioo a b) (_hle : μ₀ ≤ μ₁) :
    let hab : a < b := hμ₀.1.trans hμ₀.2
    let Q₁ := worstCaseTwoPoint hab (Set.Ioo_subset_Icc_self hμ₁)
    let Qb := diracIcc ⟨b, right_mem_Icc.mpr hab.le⟩
    (∀ α ∈ posBetInterval a μ₀,
      ePower Q₁ (coinBetEVar μ₀ α) =
        sInf { s : EReal | ∃ Q ∈ gtMeanHyp a b μ₁, s = ePower Q (coinBetEVar μ₀ α) }) ∧
    Qb ∈ gtMeanHyp a b μ₁ ∧
    IsGROEVar (pointMeanHyp a b μ₀) Qb (coinBetEVar μ₀ (alphaMax a μ₀)) ∧
    (∀ α ∈ betInterval a b μ₀,
      coinBetLogRatio μ₀ α (alphaMax a μ₀) ⟨b, right_mem_Icc.mpr hab.le⟩ =
        coinBetLinearInterp μ₀ α (alphaStarGW a b μ₀ μ₁) ⟨μ₁, Set.Ioo_subset_Icc_self hμ₁⟩ →
      ePower Q₁ (coinBetEVar μ₀ α) - gro (pointMeanHyp a b μ₀) Q₁ =
        ePower Qb (coinBetEVar μ₀ α) - gro (pointMeanHyp a b μ₀) Qb) := by
  intro hab Q₁ Qb
  have hba : 0 < b - a := sub_pos.mpr hab
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α hα
    have hα_bet : α ∈ betInterval a b μ₀ := posBetInterval_subset_betInterval hμ₀.2 hα
    rw [ePower_worstCaseTwoPoint_coinBetEVar hμ₀ hα_bet (Set.Ioo_subset_Icc_self hμ₁),
      sInf_pointMeanHyp_ePower_coinBetEVar (Set.Ioo_subset_Icc_self hμ₁)]
    have hmono_log : Monotone (coinBetLog (a := a) (b := b) μ₀ α) := fun x₁ x₂ hx ↦
      erealLog_mono (by rw [coinBetEVar_def, coinBetEVar_def]
                        nlinarith [(mem_posBetInterval_iff.mp hα).1, Subtype.coe_le_coe.mpr hx])
    refine le_antisymm ?_ ?_
    · refine le_sInf ?_; rintro _ ⟨Q, hQ, rfl⟩
      exact (Monotone.erealCEnvelope hmono_log (mem_gtMeanHyp_iff.mp hQ).le).trans
        (erealCEnvelope_le_eExpectation (coinBetLog μ₀ α) ⟨probMean Q, probMean_mem_Icc Q⟩ rfl)
    · refine le_of_forall_gt_imp_ge_of_dense fun z hz ↦ ?_
      rw [erealCEnvelope_coinBetLog hμ₀ hα_bet] at hz
      have hb_pos : 0 < coinBetEVar μ₀ α ⟨b, right_mem_Icc.mpr hab.le⟩ := by
        rw [coinBetEVar_right]; nlinarith [(mem_posBetInterval_iff.mp hα).1, hμ₀.2]
      have hμ_mid : (μ₁ + b) / 2 ∈ Set.Icc a b := ⟨by linarith [hμ₁.1], by linarith [hμ₁.2]⟩
      have hmid_mem : worstCaseTwoPoint hab hμ_mid ∈ gtMeanHyp a b μ₁ := by
        rw [mem_gtMeanHyp_iff,
          mem_pointMeanHyp_iff.mp (worstCaseTwoPoint_mem_pointMeanHyp hab hμ_mid)]
        linarith [hμ₁.2]
      rcases (mem_betInterval_iff.mp hα_bet).2.eq_or_lt with hmax | hlt_max
      · have hQm_bot : ePower (worstCaseTwoPoint hab hμ_mid) (coinBetEVar μ₀ α) = ⊥ := by
          rw [worstCaseTwoPoint_def, ePower_twoPointIcc, hmax, coinBetEVar_alphaMax_left hμ₀,
            erealLog_zero, EReal.coe_mul_bot_of_pos (div_pos (by linarith [hμ₁.2]) hba),
            EReal.bot_add]
        exact (sInf_le (s := { s : EReal | ∃ Q ∈ gtMeanHyp a b μ₁,
          s = ePower Q (coinBetEVar μ₀ α) }) ⟨worstCaseTwoPoint hab hμ_mid, hmid_mem, rfl⟩).trans
          (hQm_bot ▸ bot_le)
      · have ha_pos := coinBetEVar_left_pos hμ₀ hlt_max
        rw [coinBetLog_def, coinBetLog_def, erealLog_of_pos ha_pos, erealLog_of_pos hb_pos,
          ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at hz
        cases z using EReal.rec with
        | bot => exact (not_lt_of_ge bot_le hz).elim
        | top =>
          exact (sInf_le (s := { s : EReal | ∃ Q ∈ gtMeanHyp a b μ₁,
            s = ePower Q (coinBetEVar μ₀ α) })
            ⟨worstCaseTwoPoint hab hμ_mid, hmid_mem, rfl⟩).trans le_top
        | coe r =>
          rw [EReal.coe_lt_coe_iff] at hz
          let g : ℝ → ℝ := fun t ↦
            (b - t) / (b - a) * Real.log (coinBetEVar μ₀ α ⟨a, left_mem_Icc.mpr hab.le⟩) +
              (t - a) / (b - a) * Real.log (coinBetEVar μ₀ α ⟨b, right_mem_Icc.mpr hab.le⟩)
          have hg_cont : Continuous g := by unfold g; fun_prop
          obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt
            (r - g μ₁) (sub_pos.mpr hz)
          let μ' := μ₁ + min ((b - μ₁) / 2) (δ / 2)
          have hμ'_gt : μ₁ < μ' := by
            dsimp [μ']; linarith [lt_min (half_pos (sub_pos.mpr hμ₁.2)) (half_pos hδ)]
          have hμ'_mem : μ' ∈ Set.Icc a b := ⟨by linarith [hμ₁.1],
            by dsimp [μ']; linarith [min_le_left ((b - μ₁) / 2) (δ / 2), hμ₁.2]⟩
          refine (sInf_le (s := { s : EReal | ∃ Q ∈ gtMeanHyp a b μ₁,
            s = ePower Q (coinBetEVar μ₀ α) })
            ⟨worstCaseTwoPoint hab hμ'_mem,
              by rw [mem_gtMeanHyp_iff, mem_pointMeanHyp_iff.mp
                (worstCaseTwoPoint_mem_pointMeanHyp hab hμ'_mem)]; exact hμ'_gt, rfl⟩).trans ?_
          rw [worstCaseTwoPoint_def, ePower_twoPointIcc, erealLog_of_pos ha_pos,
            erealLog_of_pos hb_pos, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
            EReal.coe_le_coe_iff]
          have h1m : 1 - (b - μ') / (b - a) = (μ' - a) / (b - a) := by
            field_simp [hba.ne']; ring
          rw [h1m]
          have hb := hball (by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hμ'_gt)]
            dsimp [μ']; linarith [min_le_right ((b - μ₁) / 2) (δ / 2)])
          rw [Real.dist_eq] at hb; change g μ' ≤ r; linarith [(le_abs_self _).trans hb.le]
  · rw [mem_gtMeanHyp_iff, probMean_diracIcc]; exact hμ₁.2
  · exact isGROEVar_diracIcc_of_ge hμ₀ (right_mem_Icc.mpr hab.le) hμ₀.2.le
  · intro α hα heq
    rw [ePower_worstCaseTwoPoint_sub_gro_eq hμ₀ hμ₁ hα, ← heq,
      ← (isGROEVar_diracIcc_of_ge hμ₀ (right_mem_Icc.mpr hab.le) hμ₀.2.le).2,
      coinBetLogRatio_def]
    dsimp only [Qb]; rw [ePower_diracIcc, ePower_diracIcc]
    exact erealLogRatio_eq_sub (coinBetEVar_nonneg hμ₀ hα ⟨b, right_mem_Icc.mpr hab.le⟩)
      (coinBetEVar_right_pos hμ₀ (alphaMin_lt_alphaMax hμ₀))

/-- Worst-case distributions for the agnostic problem (Section 3, Theorem 1(c)):
`diracIcc a` and `diracIcc b` belong to `neMeanHyp a b μ₀`, have GRO parameters
`alphaMin b μ₀ < alphaStarRGWAgnostic a b μ₀ < alphaMax a μ₀`, and simultaneously attain
`regrow (pointMeanHyp a b μ₀) (neMeanHyp a b μ₀)`. -/
theorem agnostic_worstCase_regrow {a b μ₀ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b) :
    let hab : a < b := hμ₀.1.trans hμ₀.2
    let Qa := diracIcc ⟨a, left_mem_Icc.mpr hab.le⟩
    let Qb := diracIcc ⟨b, right_mem_Icc.mpr hab.le⟩
    let αhat := alphaStarRGWAgnostic a b μ₀
    Qa ∈ neMeanHyp a b μ₀ ∧
    Qb ∈ neMeanHyp a b μ₀ ∧
    IsGROEVar (pointMeanHyp a b μ₀) Qa (coinBetEVar μ₀ (alphaMin b μ₀)) ∧
    IsGROEVar (pointMeanHyp a b μ₀) Qb (coinBetEVar μ₀ (alphaMax a μ₀)) ∧
    alphaMin b μ₀ < αhat ∧ αhat < alphaMax a μ₀ ∧
    ePower Qa (coinBetEVar μ₀ αhat) - gro (pointMeanHyp a b μ₀) Qa =
      regrow (pointMeanHyp a b μ₀) (neMeanHyp a b μ₀) ∧
    ePower Qb (coinBetEVar μ₀ αhat) - gro (pointMeanHyp a b μ₀) Qb =
      regrow (pointMeanHyp a b μ₀) (neMeanHyp a b μ₀) := by
  intro hab Qa Qb αhat
  have hgro_a := isGROEVar_diracIcc_of_le hμ₀ (left_mem_Icc.mpr hab.le) hμ₀.1.le
  have hgro_b := isGROEVar_diracIcc_of_ge hμ₀ (right_mem_Icc.mpr hab.le) hμ₀.2.le
  have hioo := alphaStarRGWAgnostic_mem_Ioo hμ₀
  have hαhat := alphaStarRGWAgnostic_mem_betInterval hμ₀
  refine ⟨?_, ?_, hgro_a, hgro_b, hioo.1, hioo.2, ?_, ?_⟩
  · rw [mem_neMeanHyp_iff, probMean_diracIcc]; exact hμ₀.1.ne
  · rw [mem_neMeanHyp_iff, probMean_diracIcc]; exact hμ₀.2.ne'
  · rw [← hgro_a.2]; dsimp only [Qa]; rw [ePower_diracIcc, ePower_diracIcc]
    rw [← erealLogRatio_eq_sub (coinBetEVar_nonneg hμ₀ hαhat ⟨a, left_mem_Icc.mpr hab.le⟩)
      (coinBetEVar_left_pos hμ₀ (alphaMin_lt_alphaMax hμ₀)), ← coinBetLogRatio_def,
      coinBetLogRatio_alphaStarRGWAgnostic_left hμ₀, regrow_agnostic_eq_log_half hμ₀]
  · rw [← hgro_b.2]; dsimp only [Qb]; rw [ePower_diracIcc, ePower_diracIcc]
    rw [← erealLogRatio_eq_sub (coinBetEVar_nonneg hμ₀ hαhat ⟨b, right_mem_Icc.mpr hab.le⟩)
      (coinBetEVar_right_pos hμ₀ (alphaMin_lt_alphaMax hμ₀)), ← coinBetLogRatio_def,
      coinBetLogRatio_alphaStarRGWAgnostic_right hμ₀, regrow_agnostic_eq_log_half hμ₀]

/-- Restriction of a bounded-interval e-variable on `[0, 1]` to `{0, 1}` (`Bool`, mapping `true`
to `1` and `false` to `0`). -/
def restrictToBool (E : Set.Icc (0 : ℝ) 1 → ℝ) (b : Bool) : ℝ :=
  E ⟨if b then 1 else 0, by split_ifs <;> simp⟩

/-- Definitional expansion of `restrictToBool`. -/
lemma restrictToBool_def (E : Set.Icc (0 : ℝ) 1 → ℝ) (b : Bool) :
    restrictToBool E b = E ⟨if b then 1 else 0, by split_ifs <;> simp⟩ := rfl

/-- Evaluation of `restrictToBool` at `true`. -/
@[simp]
lemma restrictToBool_true (E : Set.Icc (0 : ℝ) 1 → ℝ) :
    restrictToBool E true = E ⟨1, right_mem_Icc.mpr zero_le_one⟩ := rfl

/-- Evaluation of `restrictToBool` at `false`. -/
@[simp]
lemma restrictToBool_false (E : Set.Icc (0 : ℝ) 1 → ℝ) :
    restrictToBool E false = E ⟨0, left_mem_Icc.mpr zero_le_one⟩ := rfl

/-- **Bernoulli specialization for the one-sided REGROW e-variable (`a = 0, b = 1, μ₁ = μ₀`)**:
restricting `coinBetEVar 0 1 μ₀ (alphaStarRGWOneSided 0 1 μ₀ μ₀)` to `{0, 1}` recovers
`bernEVar μ₀ ⟨bernEpsOne μ₀, _⟩` (Section 3). -/
theorem restrictToBool_coinBetEVar_oneSided {μ₀ : unitInterval} (hμ₀0 : 0 < (μ₀ : ℝ))
    (hμ₀1 : (μ₀ : ℝ) < 1) :
    restrictToBool
        (coinBetEVar (a := 0) (b := 1) (μ₀ : ℝ) (alphaStarRGWOneSided 0 1 μ₀ μ₀)) =
      bernEVar μ₀ ⟨bernEpsOne μ₀, bernEpsOne_mem_Icc ⟨hμ₀0, hμ₀1⟩⟩ := by
  have h1m : 0 < 1 - (μ₀ : ℝ) := sub_pos.mpr hμ₀1
  let r : ℝ := (μ₀ : ℝ) ^ ((μ₀ : ℝ) / (1 - (μ₀ : ℝ)))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hμ₀0 _
  have hden_pos : 0 < 1 + (1 - (μ₀ : ℝ)) * r := by positivity
  have hα_eq : alphaStarRGWOneSided 0 1 μ₀ μ₀ =
      (1 - (μ₀ : ℝ) * r) / ((μ₀ : ℝ) * (1 + (1 - (μ₀ : ℝ)) * r)) := by
    rw [alphaStarRGWOneSided_def]; simp only [sub_zero, div_one]
    change ((1 - (μ₀ : ℝ)) - (μ₀ : ℝ) * (1 - (μ₀ : ℝ)) * r) /
      ((μ₀ : ℝ) * (1 - (μ₀ : ℝ)) * (1 + (1 - (μ₀ : ℝ)) * r)) =
      (1 - (μ₀ : ℝ) * r) / ((μ₀ : ℝ) * (1 + (1 - (μ₀ : ℝ)) * r))
    field_simp [hμ₀0.ne', h1m.ne', hden_pos.ne']
  ext b; cases b
  · simp only [restrictToBool_false, coinBetEVar_left, bernEVar_false, bernEpsOne_def, hα_eq]
    field_simp [hμ₀0.ne', h1m.ne', hden_pos.ne']; ring
  · simp only [restrictToBool_true, coinBetEVar_right, bernEVar_true, bernEpsOne_def, hα_eq]
    field_simp [hμ₀0.ne', h1m.ne', hden_pos.ne']; ring

/-- **Bernoulli specialization for the agnostic REGROW e-variable (`a = 0, b = 1`)**:
restricting `coinBetEVar 0 1 μ₀ (alphaStarRGWAgnostic 0 1 μ₀)` to `{0, 1}` recovers
`bernEVar μ₀ ⟨bernEpsTwo, _⟩` (Section 3). -/
theorem restrictToBool_coinBetEVar_agnostic {μ₀ : unitInterval} (hμ₀0 : 0 < (μ₀ : ℝ))
    (hμ₀1 : (μ₀ : ℝ) < 1) :
    restrictToBool
        (coinBetEVar (a := 0) (b := 1) (μ₀ : ℝ) (alphaStarRGWAgnostic 0 1 μ₀)) =
      bernEVar μ₀ ⟨bernEpsTwo, bernEpsTwo_mem_Icc⟩ := by
  have h1m : 0 < 1 - (μ₀ : ℝ) := sub_pos.mpr hμ₀1
  ext b; cases b
  · simp only [restrictToBool_false, coinBetEVar_left, bernEVar_false, bernEpsTwo_def,
      alphaStarRGWAgnostic_def]
    field_simp [hμ₀0.ne', h1m.ne']; ring
  · simp only [restrictToBool_true, coinBetEVar_right, bernEVar_true, bernEpsTwo_def,
      alphaStarRGWAgnostic_def]
    field_simp [hμ₀0.ne', h1m.ne']; ring

/-- At `a = 0, b = 1`, the agnostic REGROW value on `[0, 1]` coincides with the agnostic
Bernoulli REGROW value. -/
theorem regrow_agnostic_zero_one_eq_bern {μ₀ : unitInterval} (hμ₀0 : 0 < (μ₀ : ℝ))
    (hμ₀1 : (μ₀ : ℝ) < 1) :
    regrow (pointMeanHyp 0 1 (μ₀ : ℝ)) (neMeanHyp 0 1 (μ₀ : ℝ)) =
      regrow (bernNull μ₀) (bernAgnosticAlt μ₀) := by
  rw [regrow_agnostic_eq_log_half ⟨hμ₀0, hμ₀1⟩, (bern_regrow_agnostic hμ₀0 hμ₀1).1]
  have hlt1 : (⟨bernEpsTwo, bernEpsTwo_mem_Icc⟩ : unitInterval) < 1 := by
    change bernEpsTwo < 1; rw [bernEpsTwo_def]; norm_num
  simp only [InformationTheory.binaryKL_zero_left hlt1, EReal.coe_ennreal_ofReal,
    ← EReal.coe_neg]
  congr 1; rw [max_eq_left (neg_nonneg.mpr (Real.log_nonpos (by rw [bernEpsTwo_def]; norm_num)
    (by rw [bernEpsTwo_def]; norm_num))), bernEpsTwo_def]
  norm_num [Real.log_inv]

end WorstCaseAndBernoulli

end Papers.arxiv_2601_11347
