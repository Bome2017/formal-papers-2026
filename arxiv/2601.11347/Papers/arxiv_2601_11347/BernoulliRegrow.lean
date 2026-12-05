module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sebastian Arnold and Eugenio Clerico, "Optimal e-values for testing the mean of a bounded random
variable against a composite alternative", arXiv:2601.11347, https://arxiv.org/abs/2601.11347.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2601_11347/README.md. -/

public import Papers.arxiv_2601_11347.BernoulliExample

/-!
# Bernoulli Testing Example: REGROW Solutions and Tangent Geometry (arXiv:2601.11347)

Formalizes the explicit REGROW e-variables (`\label{eq:REGROW_Bernoulli_example}`,
`\label{eq:REGROW_Bernoulli_example_2}`) and tangent geometry (Appendix A, Figure 2
`\label{fig:example}`) from Section 2 (`\label{sec:(RE)GRO(W)}`, Example 1 `\label{ex:bern}`) of
Sebastian Arnold and Eugenio Clerico, *"Optimal e-values for testing the mean of a bounded random
variable against a composite alternative"* (`arXiv:2601.11347` v2).

## Main declarations

- `bern_regrow_oneSided`, `bern_regrow_agnostic`, `bern_fig1_affine_tangent`,
  `bern_gro_hasDerivAt`.

## Source correspondence

`arXiv.tex` (`arXiv:2601.11347` v2):
- **Section 2 (`\label{sec:(RE)GRO(W)}`, Example 1 `\label{ex:bern}`) and Appendix A
  (`\label{fig:example}`)**:
  `bern_regrow_oneSided`, `bern_regrow_agnostic`, `bern_fig1_affine_tangent`,
  `bern_gro_hasDerivAt`.
-/

@[expose] public section

namespace Papers.arxiv_2601_11347

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory unitInterval

private lemma binaryKL_coe_ereal_eq (p q : unitInterval) (hq0 : 0 < (q : ℝ))
    (hq1 : (q : ℝ) < 1) :
    (InformationTheory.binaryKL p q : EReal) =
      ((p : ℝ) : EReal) * erealLog ((p : ℝ) / q) +
        ((1 - (p : ℝ) : ℝ) : EReal) * erealLog ((1 - (p : ℝ)) / (1 - q)) := by
  have h1m_q : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1
  rcases (unitInterval.nonneg p).eq_or_lt with hp0 | hp0
  · obtain rfl : p = 0 := Subtype.ext hp0.symm
    rw [InformationTheory.binaryKL_zero_left hq1, EReal.coe_ennreal_ofReal,
      max_eq_left (neg_nonneg.mpr (Real.log_nonpos h1m_q.le (by linarith))),
      Set.Icc.coe_zero, zero_div, erealLog_zero, EReal.coe_zero, zero_mul, zero_add, sub_zero,
      EReal.coe_one, one_mul, erealLog_of_pos (one_div_pos.mpr h1m_q), one_div, Real.log_inv]
  · rcases (unitInterval.le_one p).eq_or_lt with hp1 | hp1
    · obtain rfl : p = 1 := Subtype.ext hp1
      rw [InformationTheory.binaryKL_one_left hq0, EReal.coe_ennreal_ofReal,
        max_eq_left (neg_nonneg.mpr (Real.log_nonpos hq0.le (unitInterval.le_one q))),
        Set.Icc.coe_one, sub_self, zero_div, erealLog_zero, EReal.coe_zero, zero_mul, add_zero,
        EReal.coe_one, one_mul, erealLog_of_pos (one_div_pos.mpr hq0), one_div, Real.log_inv]
    · have h1m_p : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
      have hnn : 0 ≤ (p : ℝ) * Real.log ((p : ℝ) / q) +
          (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - q)) := by
        have h1 : (p : ℝ) * (-Real.log ((p : ℝ) / q)) ≤ (p : ℝ) * ((q : ℝ) / p - 1) := by
          rw [← Real.log_inv, inv_div]
          exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq0 hp0)) hp0.le
        have h2 : (1 - (p : ℝ)) * (-Real.log ((1 - (p : ℝ)) / (1 - q))) ≤
            (1 - (p : ℝ)) * ((1 - (q : ℝ)) / (1 - p) - 1) := by
          rw [← Real.log_inv, inv_div]
          exact mul_le_mul_of_nonneg_left
            (Real.log_le_sub_one_of_pos (div_pos h1m_q h1m_p)) h1m_p.le
        have ha : (p : ℝ) * ((q : ℝ) / p - 1) = (q : ℝ) - p := by field_simp [hp0.ne']
        have hb : (1 - (p : ℝ)) * ((1 - (q : ℝ)) / (1 - p) - 1) =
            (1 - (q : ℝ)) - (1 - p) := by field_simp [h1m_p.ne']
        linarith
      rw [InformationTheory.binaryKL_of_pos_of_lt_one p hq0 hq1, EReal.coe_ennreal_ofReal,
        max_eq_left hnn, erealLog_of_pos (div_pos hp0 hq0), erealLog_of_pos (div_pos h1m_p h1m_q)]
      norm_cast

private lemma bern_ePower_sub_binaryKL {μ₀ : unitInterval} (hμ₀0 : 0 < (μ₀ : ℝ))
    (hμ₀1 : (μ₀ : ℝ) < 1) (ε μ : unitInterval) :
    ePower (bernProbMeas μ) (bernEVar μ₀ ε) - (InformationTheory.binaryKL μ μ₀ : EReal) =
      -(InformationTheory.binaryKL μ ε : EReal) := by
  have h1m₀ : 0 < 1 - (μ₀ : ℝ) := sub_pos.mpr hμ₀1
  have hgro_fin : InformationTheory.binaryKL μ μ₀ ≠ ⊤ :=
    InformationTheory.binaryKL_ne_top_of_pos_of_lt_one μ hμ₀0 hμ₀1
  rcases (unitInterval.nonneg ε).eq_or_lt with hε0 | hε0
  · obtain rfl : ε = 0 := Subtype.ext hε0.symm
    rcases (unitInterval.nonneg μ).eq_or_lt with hμ0 | hμ0
    · obtain rfl : μ = 0 := Subtype.ext hμ0.symm
      rw [bern_ePower_self_eq hμ₀0 hμ₀1 0, InformationTheory.binaryKL_self,
        EReal.coe_ennreal_zero, neg_zero, EReal.sub_self
          (EReal.coe_ennreal_eq_top_iff.not.mpr hgro_fin) (EReal.coe_ennreal_ne_bot _)]
    · have hμ_ne : μ ≠ 0 := fun h ↦ by simp [h] at hμ0
      rw [bern_ePower_eq, Set.Icc.coe_zero, zero_div, erealLog_zero,
        EReal.coe_mul_bot_of_pos hμ0, EReal.bot_add, EReal.bot_sub,
        InformationTheory.binaryKL_zero_right μ, ite_eq_right_iff.mpr fun h ↦ (hμ_ne h).elim,
        EReal.coe_ennreal_top, EReal.neg_top]
  · rcases (unitInterval.le_one ε).eq_or_lt with hε1 | hε1
    · obtain rfl : ε = 1 := Subtype.ext hε1
      rcases (unitInterval.le_one μ).eq_or_lt with hμ1 | hμ1
      · obtain rfl : μ = 1 := Subtype.ext hμ1
        rw [bern_ePower_self_eq hμ₀0 hμ₀1 1, InformationTheory.binaryKL_self,
          EReal.coe_ennreal_zero, neg_zero, EReal.sub_self
            (EReal.coe_ennreal_eq_top_iff.not.mpr hgro_fin) (EReal.coe_ennreal_ne_bot _)]
      · have hμ_ne : μ ≠ 1 := fun h ↦ by simp [h] at hμ1
        rw [bern_ePower_eq, Set.Icc.coe_one, sub_self, zero_div, erealLog_zero,
          EReal.coe_mul_bot_of_pos (sub_pos.mpr hμ1), EReal.add_bot, EReal.bot_sub,
          InformationTheory.binaryKL_one_right μ, ite_eq_right_iff.mpr fun h ↦ (hμ_ne h).elim,
          EReal.coe_ennreal_top, EReal.neg_top]
    · have h1m_ε : 0 < 1 - (ε : ℝ) := sub_pos.mpr hε1
      rw [bern_ePower_eq, erealLog_of_pos (div_pos hε0 hμ₀0), erealLog_of_pos (div_pos h1m_ε h1m₀),
        binaryKL_coe_ereal_eq μ ε hε0 hε1, binaryKL_coe_ereal_eq μ μ₀ hμ₀0 hμ₀1]
      rcases (unitInterval.nonneg μ).eq_or_lt with hμ0 | hμ0
      · obtain rfl : μ = 0 := Subtype.ext hμ0.symm
        simp only [Set.Icc.coe_zero, EReal.coe_zero, zero_mul, zero_add, sub_zero, EReal.coe_one,
          one_mul, erealLog_of_pos (one_div_pos.mpr h1m₀), erealLog_of_pos (one_div_pos.mpr h1m_ε)]
        norm_cast
        rw [Real.log_div h1m_ε.ne' h1m₀.ne', Real.log_div one_ne_zero h1m₀.ne',
          Real.log_div one_ne_zero h1m_ε.ne', Real.log_one]; ring
      · rcases (unitInterval.le_one μ).eq_or_lt with hμ1 | hμ1
        · obtain rfl : μ = 1 := Subtype.ext hμ1
          simp only [Set.Icc.coe_one, sub_self, EReal.coe_zero, zero_mul, add_zero, EReal.coe_one,
            one_mul, erealLog_of_pos (one_div_pos.mpr hμ₀0), erealLog_of_pos (one_div_pos.mpr hε0)]
          norm_cast
          rw [Real.log_div hε0.ne' hμ₀0.ne', Real.log_div one_ne_zero hμ₀0.ne',
            Real.log_div one_ne_zero hε0.ne', Real.log_one]; ring
        · have h1m_μ : 0 < 1 - (μ : ℝ) := sub_pos.mpr hμ1
          rw [erealLog_of_pos (div_pos hμ0 hε0), erealLog_of_pos (div_pos h1m_μ h1m_ε),
            erealLog_of_pos (div_pos hμ0 hμ₀0), erealLog_of_pos (div_pos h1m_μ h1m₀)]
          norm_cast
          rw [Real.log_div hε0.ne' hμ₀0.ne', Real.log_div h1m_ε.ne' h1m₀.ne',
            Real.log_div hμ0.ne' hε0.ne', Real.log_div h1m_μ.ne' h1m_ε.ne',
            Real.log_div hμ0.ne' hμ₀0.ne', Real.log_div h1m_μ.ne' h1m₀.ne']
          ring


private lemma bern_eVariableFor_dichotomy {μ₀ : unitInterval} (hμ₀0 : 0 < (μ₀ : ℝ))
    (hμ₀1 : (μ₀ : ℝ) < 1) {E : Bool → ℝ} (hE : IsEVariableFor (bernNull μ₀) E) :
    E = 0 ∨ ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∃ ε : unitInterval,
      (∀ b, E b = s * bernEVar μ₀ ε b) ∧
      ∀ μ : unitInterval, ePower (bernProbMeas μ) E =
        (Real.log s : EReal) + ePower (bernProbMeas μ) (bernEVar μ₀ ε) := by
  have hint := (hE.isEVariable (mem_bernNull_iff.mpr rfl)).integral_le_one
  rw [toMeasure_bernProbMeas, integral_bernoulliMeasure] at hint
  simp only [smul_eq_mul] at hint
  let s : ℝ := (μ₀ : ℝ) * E true + (1 - (μ₀ : ℝ)) * E false
  have h1t : 0 ≤ (μ₀ : ℝ) * E true := mul_nonneg hμ₀0.le (hE.nonneg true)
  have h1f : 0 ≤ (1 - (μ₀ : ℝ)) * E false := mul_nonneg (sub_pos.mpr hμ₀1).le (hE.nonneg false)
  have hs0 : 0 ≤ s := add_nonneg h1t h1f
  rcases hs0.eq_or_lt with hs_zero | hs_pos
  · left
    have hEt : E true = 0 :=
      (mul_eq_zero.mp (by dsimp [s] at hs_zero; linarith)).resolve_left hμ₀0.ne'
    have hEf : E false = 0 :=
      (mul_eq_zero.mp (by dsimp [s] at hs_zero; linarith)).resolve_left (sub_pos.mpr hμ₀1).ne'
    exact funext fun b ↦ by cases b <;> assumption
  · right
    have hε_mem : (μ₀ : ℝ) * E true / s ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg h1t hs_pos.le, (div_le_one hs_pos).mpr (by dsimp [s]; linarith)⟩
    let ε : unitInterval := ⟨(μ₀ : ℝ) * E true / s, hε_mem⟩
    have hscale : ∀ b, E b = s * bernEVar μ₀ ε b := fun b ↦ by
      cases b
      · simp only [bernEVar_false, ε]
        have h1m : 1 - (μ₀ : ℝ) ≠ 0 := (sub_pos.mpr hμ₀1).ne'
        have hnum : 1 - (μ₀ : ℝ) * E true / s = (1 - (μ₀ : ℝ)) * E false / s := by
          field_simp [hs_pos.ne']; dsimp [s]; ring
        rw [hnum]; field_simp [hs_pos.ne', h1m]
      · simp only [bernEVar_true, ε]; field_simp [hs_pos.ne', hμ₀0.ne']
    refine ⟨s, hs_pos, hint, ε, hscale, fun μ ↦ ?_⟩
    rw [ePower_bernProbMeas, ePower_bernProbMeas]
    have ht : erealLog (E true) = (Real.log s : EReal) + erealLog (bernEVar μ₀ ε true) := by
      rw [hscale true, erealLog_mul hs_pos.le (bernEVar_nonneg μ₀ ε true), erealLog_of_pos hs_pos]
    have hf : erealLog (E false) = (Real.log s : EReal) + erealLog (bernEVar μ₀ ε false) := by
      rw [hscale false, erealLog_mul hs_pos.le (bernEVar_nonneg μ₀ ε false), erealLog_of_pos hs_pos]
    rw [ht, hf, bernEVar_true, bernEVar_false,
      EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr (unitInterval.nonneg μ))
        (EReal.coe_ne_top _),
      EReal.left_distrib_of_nonneg_of_ne_top
        (EReal.coe_nonneg.mpr (sub_nonneg.mpr (unitInterval.le_one μ))) (EReal.coe_ne_top _)]
    have hlog_sum : ((μ : ℝ) : EReal) * (Real.log s : EReal) +
        ((1 - (μ : ℝ) : ℝ) : EReal) * (Real.log s : EReal) = (Real.log s : EReal) := by
      norm_cast; ring
    calc
      (((μ : ℝ) : EReal) * (Real.log s : EReal) +
          ((μ : ℝ) : EReal) * erealLog ((ε : ℝ) / μ₀)) +
          (((1 - (μ : ℝ) : ℝ) : EReal) * (Real.log s : EReal) +
            ((1 - (μ : ℝ) : ℝ) : EReal) * erealLog ((1 - (ε : ℝ)) / (1 - μ₀)))
          = (((μ : ℝ) : EReal) * (Real.log s : EReal) +
              ((1 - (μ : ℝ) : ℝ) : EReal) * (Real.log s : EReal)) +
              (((μ : ℝ) : EReal) * erealLog ((ε : ℝ) / μ₀) +
                ((1 - (μ : ℝ) : ℝ) : EReal) * erealLog ((1 - (ε : ℝ)) / (1 - μ₀))) := by abel
      _ = (Real.log s : EReal) + (((μ : ℝ) : EReal) * erealLog ((ε : ℝ) / μ₀) +
            ((1 - (μ : ℝ) : ℝ) : EReal) * erealLog ((1 - (ε : ℝ)) / (1 - μ₀))) := by rw [hlog_sum]

private lemma ePower_bernProbMeas_zero_eq_bot (μ : unitInterval) :
    ePower (bernProbMeas μ) 0 = ⊥ := by
  rw [ePower_bernProbMeas]
  simp only [Pi.zero_apply, erealLog_zero]
  rcases (unitInterval.nonneg μ).eq_or_lt with hμ0 | hμ0
  · obtain rfl : μ = 0 := Subtype.ext hμ0.symm; simp
  · rw [EReal.coe_mul_bot_of_pos hμ0, EReal.bot_add]

private lemma coe_add_lt_of_neg {r : ℝ} (hr : r < 0) {a b : EReal} (hab : a ≤ b)
    (hb_top : b ≠ ⊤) (hb_bot : b ≠ ⊥) : (r : EReal) + a < b := by
  lift b to ℝ using ⟨hb_top, hb_bot⟩
  refine (add_le_add_right hab (r : EReal)).trans_lt ?_
  rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith


private noncomputable def klLeftReal (q p : ℝ) : ℝ :=
  (p * Real.log p + (1 - p) * Real.log (1 - p)) - p * Real.log q - (1 - p) * Real.log (1 - q)

private lemma continuous_klLeftReal (q : ℝ) : Continuous (klLeftReal q) :=
  ((Real.continuous_mul_log.add
    (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))).sub
    (continuous_id.mul continuous_const)).sub
    ((continuous_const.sub continuous_id).mul continuous_const)

private lemma binaryKL_coe_eq_klLeftReal (p : unitInterval) {q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    (InformationTheory.binaryKL p q : EReal) = (klLeftReal q p : EReal) := by
  have h1m_q : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1
  rcases (unitInterval.nonneg p).eq_or_lt with hp0 | hp0
  · obtain rfl : p = 0 := Subtype.ext hp0.symm
    rw [InformationTheory.binaryKL_zero_left hq1, EReal.coe_ennreal_ofReal,
      max_eq_left (neg_nonneg.mpr (Real.log_nonpos h1m_q.le (by linarith)))]
    simp [klLeftReal]
  · rcases (unitInterval.le_one p).eq_or_lt with hp1 | hp1
    · obtain rfl : p = 1 := Subtype.ext hp1
      rw [InformationTheory.binaryKL_one_left hq0, EReal.coe_ennreal_ofReal,
        max_eq_left (neg_nonneg.mpr (Real.log_nonpos hq0.le (unitInterval.le_one q)))]
      simp [klLeftReal]
    · have h1m_p : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
      rw [binaryKL_coe_ereal_eq p q hq0 hq1, erealLog_of_pos (div_pos hp0 hq0),
        erealLog_of_pos (div_pos h1m_p h1m_q)]
      norm_cast; dsimp [klLeftReal]
      rw [Real.log_div hp0.ne' hq0.ne', Real.log_div h1m_p.ne' h1m_q.ne']; ring

private lemma worstRelOneSided_eq {μ₀ : unitInterval} (hμ₀0 : 0 < (μ₀ : ℝ))
    (hμ₀1 : (μ₀ : ℝ) < 1) (ε : unitInterval) :
    sInf { s : EReal | ∃ Q ∈ bernOneSidedAlt μ₀,
        s = ePower Q (bernEVar μ₀ ε) - gro (bernNull μ₀) Q }
      = min (-(InformationTheory.binaryKL μ₀ ε : EReal))
          (-(InformationTheory.binaryKL 1 ε : EReal)) := by
  have hset_eq : { s : EReal | ∃ Q ∈ bernOneSidedAlt μ₀,
      s = ePower Q (bernEVar μ₀ ε) - gro (bernNull μ₀) Q } =
      { s : EReal | ∃ μ : unitInterval, (μ₀ : ℝ) < μ ∧
        s = -(InformationTheory.binaryKL μ ε : EReal) } := by
    ext s; simp only [Set.mem_ofPred_eq, mem_bernOneSidedAlt_iff]
    exact ⟨fun ⟨_, ⟨μ, hμ, rfl⟩, hs⟩ ↦ ⟨μ, hμ, by rw [hs, bern_ePower_sub_gro hμ₀0 hμ₀1 ε μ]⟩,
      fun ⟨μ, hμ, hs⟩ ↦
        ⟨bernProbMeas μ, ⟨μ, hμ, rfl⟩, by rw [hs, bern_ePower_sub_gro hμ₀0 hμ₀1 ε μ]⟩⟩
  rw [hset_eq]
  refine le_antisymm ?_ ?_
  · refine le_min ?_ (sInf_le ⟨1, hμ₀1, rfl⟩)
    rcases (unitInterval.nonneg ε).eq_or_lt with hε0 | hε0
    · obtain rfl : ε = 0 := Subtype.ext hε0.symm
      have hμ₀_ne : μ₀ ≠ 0 := fun h ↦ hμ₀0.ne' (congrArg Subtype.val h)
      rw [InformationTheory.binaryKL_zero_right μ₀, ite_eq_right_iff.mpr fun h ↦ (hμ₀_ne h).elim,
        EReal.coe_ennreal_top, EReal.neg_top]
      refine sInf_le ⟨1, hμ₀1, ?_⟩
      rw [InformationTheory.binaryKL_zero_right 1, ite_eq_right_iff.mpr (by simp),
        EReal.coe_ennreal_top, EReal.neg_top]
    · rcases (unitInterval.le_one ε).eq_or_lt with hε1 | hε1
      · obtain rfl : ε = 1 := Subtype.ext hε1
        have hμ₀_ne : μ₀ ≠ 1 := fun h ↦ hμ₀1.ne (congrArg Subtype.val h)
        rw [InformationTheory.binaryKL_one_right μ₀, ite_eq_right_iff.mpr fun h ↦ (hμ₀_ne h).elim,
          EReal.coe_ennreal_top, EReal.neg_top]
        have hmid_mem : ((μ₀ : ℝ) + 1) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        have hmid_ne : (⟨((μ₀ : ℝ) + 1) / 2, hmid_mem⟩ : unitInterval) ≠ 1 := by
          intro h; have := congrArg Subtype.val h; dsimp at this; linarith
        refine sInf_le ⟨⟨_, hmid_mem⟩, by dsimp; linarith, ?_⟩
        rw [InformationTheory.binaryKL_one_right _, ite_eq_right_iff.mpr fun h ↦ (hmid_ne h).elim,
          EReal.coe_ennreal_top, EReal.neg_top]
      · rw [binaryKL_coe_eq_klLeftReal μ₀ hε0 hε1, ← EReal.coe_neg]
        by_contra hlt; push Not at hlt
        have h1_fin : InformationTheory.binaryKL 1 ε ≠ ⊤ :=
          InformationTheory.binaryKL_ne_top_of_pos_of_lt_one 1 hε0 hε1
        set S := sInf { s : EReal | ∃ μ : unitInterval, (μ₀ : ℝ) < μ ∧
            s = -(InformationTheory.binaryKL μ ε : EReal) }
        have htop_le : S ≤ -(InformationTheory.binaryKL 1 ε : EReal) := sInf_le ⟨1, hμ₀1, rfl⟩
        have hfin_inf : S ≠ ⊤ := by
          refine (htop_le.trans_lt ?_).ne
          rw [← EReal.coe_ennreal_toReal h1_fin, ← EReal.coe_neg]; exact EReal.coe_lt_top _
        have hbot_inf : S ≠ ⊥ := ((EReal.bot_lt_coe _).trans hlt).ne'
        lift S to ℝ using ⟨hfin_inf, hbot_inf⟩ with s₀ hs_eq
        rw [EReal.coe_lt_coe_iff] at hlt
        rcases Metric.continuousAt_iff.mp (continuous_klLeftReal (ε : ℝ)).continuousAt
            (s₀ + klLeftReal ε μ₀) (by linarith) with ⟨η, hη, hball⟩
        let d : ℝ := min ((1 - (μ₀ : ℝ)) / 2) (η / 2)
        have hd_pos : 0 < d := lt_min (by linarith) (by linarith)
        have hμ_mem : (μ₀ : ℝ) + d ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by linarith, by linarith [min_le_left ((1 - (μ₀ : ℝ)) / 2) (η / 2)]⟩
        have hdist : dist ((μ₀ : ℝ) + d) μ₀ < η := by
          rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hd_pos]
          linarith [min_le_right ((1 - (μ₀ : ℝ)) / 2) (η / 2)]
        have hkl_lt : dist (klLeftReal ε ((μ₀ : ℝ) + d)) (klLeftReal ε μ₀) <
            s₀ + klLeftReal ε μ₀ := hball hdist
        rw [Real.dist_eq, abs_lt] at hkl_lt
        have hmem_le : S ≤ -(InformationTheory.binaryKL ⟨(μ₀ : ℝ) + d, hμ_mem⟩ ε : EReal) :=
          sInf_le ⟨⟨(μ₀ : ℝ) + d, hμ_mem⟩, by dsimp; linarith, rfl⟩
        rw [← hs_eq, binaryKL_coe_eq_klLeftReal ⟨(μ₀ : ℝ) + d, hμ_mem⟩ hε0 hε1,
          ← EReal.coe_neg] at hmem_le
        have hmem_r : s₀ ≤ -klLeftReal ε ((μ₀ : ℝ) + d) := EReal.coe_le_coe_iff.mp hmem_le
        linarith
  · refine le_sInf fun _ ⟨μ, hμ, hs⟩ ↦ hs ▸ ?_
    have hle_max : InformationTheory.binaryKL μ ε ≤
        max (InformationTheory.binaryKL μ₀ ε) (InformationTheory.binaryKL 1 ε) := by
      rcases le_total ε μ₀ with hεμ₀ | hμ₀ε
      · exact (InformationTheory.binaryKL_mono_left_of_le (hεμ₀.trans hμ.le)
          (unitInterval.le_one μ)).trans (le_max_right _ _)
      · rcases le_total μ ε with hμε | hεμ
        · exact (InformationTheory.binaryKL_anti_left_of_le hμ.le hμε).trans (le_max_left _ _)
        · exact (InformationTheory.binaryKL_mono_left_of_le hεμ
            (unitInterval.le_one μ)).trans (le_max_right _ _)
    rcases le_max_iff.mp hle_max with h | h
    · exact (min_le_left _ _).trans
        (EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr h))
    · exact (min_le_right _ _).trans
        (EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr h))

private lemma bern_regrow_of_unique_eps {μ₀ : unitInterval} (hμ₀0 : 0 < (μ₀ : ℝ))
    (hμ₀1 : (μ₀ : ℝ) < 1) {QSet : Set (ProbabilityMeasure Bool)}
    (hQ1 : bernProbMeas 1 ∈ QSet)
    (hQ_bern : ∀ Q ∈ QSet, ∃ μ : unitInterval, Q = bernProbMeas μ)
    (εstar : unitInterval) (K : ℝ≥0∞) (hK_fin : K ≠ ⊤)
    (hval : sInf { s : EReal | ∃ Q ∈ QSet,
      s = ePower Q (bernEVar μ₀ εstar) - gro (bernNull μ₀) Q } = -(K : EReal))
    (hstrict : ∀ ε : unitInterval, ε ≠ εstar →
      sInf { s : EReal | ∃ Q ∈ QSet, s = ePower Q (bernEVar μ₀ ε) - gro (bernNull μ₀) Q } <
        -(K : EReal)) :
    regrow (bernNull μ₀) QSet = -(K : EReal) ∧
      IsREGROWEVar (bernNull μ₀) QSet (bernEVar μ₀ εstar) ∧
      ∀ E : Bool → ℝ, IsREGROWEVar (bernNull μ₀) QSet E ↔ E = bernEVar μ₀ εstar := by
  have hmax : ∀ E : Bool → ℝ, IsEVariableFor (bernNull μ₀) E →
      sInf { s : EReal | ∃ Q ∈ QSet, s = ePower Q E - gro (bernNull μ₀) Q } ≤ -(K : EReal) := by
    intro E hE
    obtain ⟨ε, hle⟩ := bern_eVariableFor_domination hμ₀0 hμ₀1 hE
    have hinf_le : sInf { s : EReal | ∃ Q ∈ QSet, s = ePower Q E - gro (bernNull μ₀) Q } ≤
        sInf { s : EReal | ∃ Q ∈ QSet, s = ePower Q (bernEVar μ₀ ε) - gro (bernNull μ₀) Q } :=
      le_sInf fun _ ⟨Q, hQ, hs⟩ ↦ hs ▸
        (sInf_le (s := { s : EReal | ∃ Q ∈ QSet, s = ePower Q E - gro (bernNull μ₀) Q })
          ⟨Q, hQ, rfl⟩).trans (EReal.sub_le_sub (ePower_mono Q hle) le_rfl)
    by_cases hε : ε = εstar
    · subst hε; exact hinf_le.trans_eq hval
    · exact hinf_le.trans (hstrict ε hε).le
  have hopt : IsREGROWEVar (bernNull μ₀) QSet (bernEVar μ₀ εstar) :=
    isREGROWEVar_of_forall_le (bernEVar_isEVariableFor hμ₀0 hμ₀1 εstar) fun E' hE' ↦
      (hmax E' hE').trans_eq hval.symm
  have hreg : regrow (bernNull μ₀) QSet = -(K : EReal) := hopt.2.symm.trans hval
  have huniq : ∀ E : Bool → ℝ, IsREGROWEVar (bernNull μ₀) QSet E ↔ E = bernEVar μ₀ εstar := by
    refine fun E ↦ ⟨fun hE ↦ ?_, fun hEq ↦ hEq ▸ hopt⟩
    have hinf_eq : sInf { s : EReal | ∃ Q ∈ QSet, s = ePower Q E - gro (bernNull μ₀) Q } =
        -(K : EReal) := hE.2.trans hreg
    rcases bern_eVariableFor_dichotomy hμ₀0 hμ₀1 hE.1 with rfl | ⟨s, hs0, hs1, ε, hscale, heq⟩
    · exfalso
      have hmem := sInf_le (s := { s : EReal | ∃ Q ∈ QSet, s = ePower Q 0 - gro (bernNull μ₀) Q })
        ⟨bernProbMeas 1, hQ1, rfl⟩
      rw [ePower_bernProbMeas_zero_eq_bot, EReal.bot_sub, hinf_eq] at hmem
      exact hK_fin (by simpa using hmem)
    · rcases hs1.eq_or_lt with rfl | hs_lt
      · have hEeq : E = bernEVar μ₀ ε := funext fun b ↦ by rw [hscale b, one_mul]
        by_cases hε : ε = εstar
        · subst hε; exact hEeq
        · exfalso; have hlt := hstrict ε hε; rw [← hEeq, hinf_eq] at hlt; exact lt_irrefl _ hlt
      · exfalso
        have heq_set : { s : EReal | ∃ Q ∈ QSet, s = ePower Q E - gro (bernNull μ₀) Q } =
            (fun x ↦ (Real.log s : EReal) + x) ''
              { x : EReal | ∃ Q ∈ QSet, x = ePower Q (bernEVar μ₀ ε) - gro (bernNull μ₀) Q } := by
          ext y; simp only [Set.mem_ofPred_eq, Set.mem_image]
          refine ⟨fun ⟨Q, hQ, hy⟩ ↦ ?_, fun ⟨x, ⟨Q, hQ, hx⟩, hy⟩ ↦ ?_⟩
          · obtain ⟨μ, rfl⟩ := hQ_bern Q hQ
            have hg_fin : InformationTheory.binaryKL μ μ₀ ≠ ⊤ :=
              InformationTheory.binaryKL_ne_top_of_pos_of_lt_one μ hμ₀0 hμ₀1
            refine ⟨ePower (bernProbMeas μ) (bernEVar μ₀ ε) - gro (bernNull μ₀) (bernProbMeas μ),
              ⟨bernProbMeas μ, hQ, rfl⟩, ?_⟩
            rw [hy, heq μ, (bern_gro_eq hμ₀0 hμ₀1 μ).2, ← EReal.coe_ennreal_toReal hg_fin,
              sub_eq_add_neg, sub_eq_add_neg, add_assoc]
          · obtain ⟨μ, rfl⟩ := hQ_bern Q hQ
            have hg_fin : InformationTheory.binaryKL μ μ₀ ≠ ⊤ :=
              InformationTheory.binaryKL_ne_top_of_pos_of_lt_one μ hμ₀0 hμ₀1
            refine ⟨bernProbMeas μ, hQ, ?_⟩
            rw [← hy, hx, heq μ, (bern_gro_eq hμ₀0 hμ₀1 μ).2, ← EReal.coe_ennreal_toReal hg_fin,
              sub_eq_add_neg, sub_eq_add_neg, add_assoc]
        rw [heq_set, sInf_coe_add_eq] at hinf_eq
        have hK_top : -(K : EReal) ≠ ⊤ := by
          rw [← EReal.coe_ennreal_toReal hK_fin, ← EReal.coe_neg]; exact EReal.coe_ne_top _
        have hK_bot : -(K : EReal) ≠ ⊥ := by
          rw [← EReal.coe_ennreal_toReal hK_fin, ← EReal.coe_neg]; exact EReal.coe_ne_bot _
        have hlt := coe_add_lt_of_neg (Real.log_neg hs0 hs_lt)
          (hmax (bernEVar μ₀ ε) (bernEVar_isEVariableFor hμ₀0 hμ₀1 ε)) hK_top hK_bot
        rw [hinf_eq] at hlt
        exact lt_irrefl _ hlt
  exact ⟨hreg, hopt, huniq⟩

private lemma bern_binaryKL_oneSided_eq {μ₀ : unitInterval} (hμ₀0 : 0 < (μ₀ : ℝ))
    (hμ₀1 : (μ₀ : ℝ) < 1) :
    let ε₁ : unitInterval := ⟨bernEpsOne μ₀, bernEpsOne_mem_Icc ⟨hμ₀0, hμ₀1⟩⟩
    InformationTheory.binaryKL μ₀ ε₁ = InformationTheory.binaryKL 1 ε₁ := by
  intro ε₁
  have hmem := bernEpsOne_mem_Ioo ⟨hμ₀0, hμ₀1⟩
  have hε₁0 : 0 < (ε₁ : ℝ) := hμ₀0.trans hmem.1
  have hε₁1 : (ε₁ : ℝ) < 1 := hmem.2
  have h1m₀ : 0 < 1 - (μ₀ : ℝ) := sub_pos.mpr hμ₀1
  have h1m₁ : 0 < 1 - (ε₁ : ℝ) := sub_pos.mpr hε₁1
  rw [InformationTheory.binaryKL_of_pos_of_lt_one μ₀ hε₁0 hε₁1,
    InformationTheory.binaryKL_one_left hε₁0]
  congr 1
  set c : ℝ := (1 - (μ₀ : ℝ)) * (μ₀ : ℝ) ^ ((μ₀ : ℝ) / (1 - μ₀))
  have hc_pos : 0 < c := mul_pos h1m₀ (Real.rpow_pos_of_pos hμ₀0 _)
  have hden_pos : 0 < 1 + c := by linarith
  have hε_eq : (ε₁ : ℝ) = 1 / (1 + c) := rfl
  have h1m_eq : 1 - (ε₁ : ℝ) = c / (1 + c) := by rw [hε_eq]; field_simp [hden_pos.ne']; ring
  have hlog_c : Real.log c = Real.log (1 - (μ₀ : ℝ)) + ((μ₀ : ℝ) / (1 - μ₀)) * Real.log μ₀ := by
    dsimp [c]; rw [Real.log_mul h1m₀.ne' (Real.rpow_pos_of_pos hμ₀0 _).ne', Real.log_rpow hμ₀0]
  have hlog_ε : Real.log (ε₁ : ℝ) = -Real.log (1 + c) := by rw [hε_eq, one_div, Real.log_inv]
  have hlog_1m : Real.log (1 - (ε₁ : ℝ)) = Real.log c - Real.log (1 + c) := by
    rw [h1m_eq, Real.log_div hc_pos.ne' hden_pos.ne']
  rw [Real.log_div hμ₀0.ne' hε₁0.ne', Real.log_div h1m₀.ne' h1m₁.ne', hlog_1m, hlog_c, hlog_ε]
  field_simp [h1m₀.ne']; ring

/-- REGROW solution for the one-sided Bernoulli testing problem (`0 < μ₀ < 1`):
`regrow (bernNull μ₀) (bernOneSidedAlt μ₀) = -(binaryKL μ₀ ε₁* : EReal)`, matching
`-(binaryKL 1 ε₁* : EReal)` and uniquely achieved by `bernEVar μ₀ ε₁* ≠ 1`. -/
theorem bern_regrow_oneSided {μ₀ : unitInterval} (hμ₀0 : 0 < (μ₀ : ℝ)) (hμ₀1 : (μ₀ : ℝ) < 1) :
    let ε₁ : unitInterval := ⟨bernEpsOne μ₀, bernEpsOne_mem_Icc ⟨hμ₀0, hμ₀1⟩⟩
    regrow (bernNull μ₀) (bernOneSidedAlt μ₀) = -(InformationTheory.binaryKL μ₀ ε₁ : EReal) ∧
      InformationTheory.binaryKL μ₀ ε₁ = InformationTheory.binaryKL 1 ε₁ ∧
      IsREGROWEVar (bernNull μ₀) (bernOneSidedAlt μ₀) (bernEVar μ₀ ε₁) ∧
      (∀ E : Bool → ℝ,
        IsREGROWEVar (bernNull μ₀) (bernOneSidedAlt μ₀) E ↔ E = bernEVar μ₀ ε₁) ∧
      bernEVar μ₀ ε₁ ≠ 1 := by
  intro ε₁
  have hmem := bernEpsOne_mem_Ioo ⟨hμ₀0, hμ₀1⟩
  have hkl_eq : InformationTheory.binaryKL μ₀ ε₁ = InformationTheory.binaryKL 1 ε₁ :=
    bern_binaryKL_oneSided_eq hμ₀0 hμ₀1
  have hfin1 : InformationTheory.binaryKL μ₀ ε₁ ≠ ⊤ :=
    InformationTheory.binaryKL_ne_top_of_pos_of_lt_one μ₀ (hμ₀0.trans hmem.1) hmem.2
  have hval : sInf { s : EReal | ∃ Q ∈ bernOneSidedAlt μ₀,
      s = ePower Q (bernEVar μ₀ ε₁) - gro (bernNull μ₀) Q } =
      -(InformationTheory.binaryKL μ₀ ε₁ : EReal) := by
    rw [worstRelOneSided_eq hμ₀0 hμ₀1 ε₁, hkl_eq, min_self]
  have hstrict : ∀ ε : unitInterval, ε ≠ ε₁ →
      sInf { s : EReal | ∃ Q ∈ bernOneSidedAlt μ₀,
        s = ePower Q (bernEVar μ₀ ε) - gro (bernNull μ₀) Q } <
        -(InformationTheory.binaryKL μ₀ ε₁ : EReal) := by
    intro ε hne
    rw [worstRelOneSided_eq hμ₀0 hμ₀1 ε]
    rcases lt_trichotomy ε ε₁ with hlt | rfl | hgt
    · refine (min_le_right _ _).trans_lt ?_
      rw [hkl_eq, EReal.neg_lt_neg_iff, EReal.coe_ennreal_lt_coe_ennreal_iff]
      exact InformationTheory.binaryKL_strictAnti_right hlt (unitInterval.le_one ε₁)
    · exact (hne rfl).elim
    · refine (min_le_left _ _).trans_lt ?_
      rw [EReal.neg_lt_neg_iff, EReal.coe_ennreal_lt_coe_ennreal_iff]
      exact InformationTheory.binaryKL_strictMono_right hmem.1.le hgt
  obtain ⟨hreg, hopt, huniq⟩ := bern_regrow_of_unique_eps hμ₀0 hμ₀1
    (mem_bernOneSidedAlt_iff.mpr ⟨1, hμ₀1, rfl⟩)
    (fun _ hQ ↦ let ⟨μ, _, h⟩ := mem_bernOneSidedAlt_iff.mp hQ; ⟨μ, h⟩)
    ε₁ (InformationTheory.binaryKL μ₀ ε₁) hfin1 hval hstrict
  have hne1 : bernEVar μ₀ ε₁ ≠ 1 := by
    intro h
    have ht := congrFun h true
    simp only [bernEVar_true, Pi.one_apply] at ht
    linarith [(one_lt_div hμ₀0).mpr hmem.1]
  exact ⟨hreg, hkl_eq, hopt, huniq, hne1⟩

private lemma worstRelAgnostic_eq {μ₀ : unitInterval} (hμ₀0 : 0 < (μ₀ : ℝ))
    (hμ₀1 : (μ₀ : ℝ) < 1) (ε : unitInterval) :
    sInf { s : EReal | ∃ Q ∈ bernAgnosticAlt μ₀,
        s = ePower Q (bernEVar μ₀ ε) - gro (bernNull μ₀) Q }
      = min (-(InformationTheory.binaryKL 0 ε : EReal))
          (-(InformationTheory.binaryKL 1 ε : EReal)) := by
  have h0_ne : (0 : unitInterval) ≠ μ₀ := fun h ↦ hμ₀0.ne' (congrArg Subtype.val h).symm
  have h1_ne : (1 : unitInterval) ≠ μ₀ := fun h ↦ hμ₀1.ne (congrArg Subtype.val h).symm
  have hset_eq : { s : EReal | ∃ Q ∈ bernAgnosticAlt μ₀,
      s = ePower Q (bernEVar μ₀ ε) - gro (bernNull μ₀) Q } =
      { s : EReal | ∃ μ : unitInterval, μ ≠ μ₀ ∧
        s = -(InformationTheory.binaryKL μ ε : EReal) } := by
    ext s; simp only [Set.mem_ofPred_eq, mem_bernAgnosticAlt_iff]
    exact ⟨fun ⟨_, ⟨μ, hμ, rfl⟩, hs⟩ ↦ ⟨μ, hμ, by rw [hs, bern_ePower_sub_gro hμ₀0 hμ₀1 ε μ]⟩,
      fun ⟨μ, hμ, hs⟩ ↦
        ⟨bernProbMeas μ, ⟨μ, hμ, rfl⟩, by rw [hs, bern_ePower_sub_gro hμ₀0 hμ₀1 ε μ]⟩⟩
  rw [hset_eq]
  refine le_antisymm (le_min (sInf_le ⟨0, h0_ne, rfl⟩) (sInf_le ⟨1, h1_ne, rfl⟩)) ?_
  refine le_sInf fun _ ⟨μ, _, hs⟩ ↦ hs ▸ ?_
  have hle_max : InformationTheory.binaryKL μ ε ≤
      max (InformationTheory.binaryKL 0 ε) (InformationTheory.binaryKL 1 ε) := by
    rcases le_total μ ε with hμε | hεμ
    · exact (InformationTheory.binaryKL_anti_left_of_le (unitInterval.nonneg μ) hμε).trans
        (le_max_left _ _)
    · exact (InformationTheory.binaryKL_mono_left_of_le hεμ (unitInterval.le_one μ)).trans
        (le_max_right _ _)
  rcases le_max_iff.mp hle_max with h | h
  · exact (min_le_left _ _).trans
      (EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr h))
  · exact (min_le_right _ _).trans
      (EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr h))

/-- REGROW solution for the agnostic Bernoulli testing problem (`0 < μ₀ < 1`):
`regrow (bernNull μ₀) (bernAgnosticAlt μ₀) = -(binaryKL 0 ε₂* : EReal) = -(binaryKL 1 ε₂* : EReal)`,
uniquely achieved by `bernEVar μ₀ ε₂*`, which is nontrivial iff `μ₀ ≠ 1 / 2`. -/
theorem bern_regrow_agnostic {μ₀ : unitInterval} (hμ₀0 : 0 < (μ₀ : ℝ)) (hμ₀1 : (μ₀ : ℝ) < 1) :
    let ε₂ : unitInterval := ⟨bernEpsTwo, bernEpsTwo_mem_Icc⟩
    regrow (bernNull μ₀) (bernAgnosticAlt μ₀) = -(InformationTheory.binaryKL 0 ε₂ : EReal) ∧
      InformationTheory.binaryKL 0 ε₂ = InformationTheory.binaryKL 1 ε₂ ∧
      IsREGROWEVar (bernNull μ₀) (bernAgnosticAlt μ₀) (bernEVar μ₀ ε₂) ∧
      (∀ E : Bool → ℝ,
        IsREGROWEVar (bernNull μ₀) (bernAgnosticAlt μ₀) E ↔ E = bernEVar μ₀ ε₂) ∧
      (bernEVar μ₀ ε₂ ≠ 1 ↔ (μ₀ : ℝ) ≠ 1 / 2) := by
  intro ε₂
  have h1_ne : (1 : unitInterval) ≠ μ₀ := fun h ↦ hμ₀1.ne (congrArg Subtype.val h).symm
  have hε₂_0 : 0 < (ε₂ : ℝ) := by change (0 : ℝ) < 1 / 2; norm_num
  have hε₂_1 : (ε₂ : ℝ) < 1 := by change (1 / 2 : ℝ) < 1; norm_num
  have hkl_eq : InformationTheory.binaryKL 0 ε₂ = InformationTheory.binaryKL 1 ε₂ := by
    rw [InformationTheory.binaryKL_zero_left hε₂_1, InformationTheory.binaryKL_one_left hε₂_0]
    congr 1; change -Real.log (1 - (1 / 2 : ℝ)) = -Real.log (1 / 2); norm_num
  have hfin0 : InformationTheory.binaryKL 0 ε₂ ≠ ⊤ :=
    InformationTheory.binaryKL_ne_top_of_pos_of_lt_one 0 hε₂_0 hε₂_1
  have hval : sInf { s : EReal | ∃ Q ∈ bernAgnosticAlt μ₀,
      s = ePower Q (bernEVar μ₀ ε₂) - gro (bernNull μ₀) Q } =
      -(InformationTheory.binaryKL 0 ε₂ : EReal) := by
    rw [worstRelAgnostic_eq hμ₀0 hμ₀1 ε₂, hkl_eq, min_self]
  have hstrict : ∀ ε : unitInterval, ε ≠ ε₂ →
      sInf { s : EReal | ∃ Q ∈ bernAgnosticAlt μ₀,
        s = ePower Q (bernEVar μ₀ ε) - gro (bernNull μ₀) Q } <
        -(InformationTheory.binaryKL 0 ε₂ : EReal) := by
    intro ε hne
    rw [worstRelAgnostic_eq hμ₀0 hμ₀1 ε]
    rcases lt_trichotomy ε ε₂ with hlt | rfl | hgt
    · refine (min_le_right _ _).trans_lt ?_
      rw [hkl_eq, EReal.neg_lt_neg_iff, EReal.coe_ennreal_lt_coe_ennreal_iff]
      exact InformationTheory.binaryKL_strictAnti_right hlt (unitInterval.le_one ε₂)
    · exact (hne rfl).elim
    · refine (min_le_left _ _).trans_lt ?_
      rw [EReal.neg_lt_neg_iff, EReal.coe_ennreal_lt_coe_ennreal_iff]
      exact InformationTheory.binaryKL_strictMono_right (unitInterval.nonneg ε₂) hgt
  obtain ⟨hreg, hopt, huniq⟩ := bern_regrow_of_unique_eps hμ₀0 hμ₀1
    (mem_bernAgnosticAlt_iff.mpr ⟨1, h1_ne, rfl⟩)
    (fun _ hQ ↦ let ⟨μ, _, h⟩ := mem_bernAgnosticAlt_iff.mp hQ; ⟨μ, h⟩)
    ε₂ (InformationTheory.binaryKL 0 ε₂) hfin0 hval hstrict
  have htriv : bernEVar μ₀ ε₂ ≠ 1 ↔ (μ₀ : ℝ) ≠ 1 / 2 := by
    constructor
    · intro hne heq
      have hsub : μ₀ = ε₂ := Subtype.ext (heq.trans bernEpsTwo_def.symm)
      exact hne (hsub ▸ bernEVar_self hμ₀0 hμ₀1)
    · intro hne heq
      have ht := congrFun heq true
      simp only [bernEVar_true, Pi.one_apply, ε₂, bernEpsTwo_def] at ht
      exact hne ((div_eq_one_iff_eq hμ₀0.ne').mp ht).symm
  exact ⟨hreg, hkl_eq, hopt, huniq, htriv⟩

/-- Affine supporting-tangent properties of `μ ↦ ePower (bernProbMeas μ) (bernEVar μ₀ ε)`
for `0 < μ₀ < 1` and `0 < ε < 1`. -/
theorem bern_fig1_affine_tangent {μ₀ ε : unitInterval} (hμ₀0 : 0 < (μ₀ : ℝ))
    (hμ₀1 : (μ₀ : ℝ) < 1) (hε0 : 0 < (ε : ℝ)) (hε1 : (ε : ℝ) < 1) :
    (∀ μ w μ₁ μ₂ : unitInterval, (μ : ℝ) = (w : ℝ) * μ₁ + (1 - w) * μ₂ →
      ePower (bernProbMeas μ) (bernEVar μ₀ ε) =
        ((w : ℝ) : EReal) * ePower (bernProbMeas μ₁) (bernEVar μ₀ ε) +
          ((1 - (w : ℝ) : ℝ) : EReal) * ePower (bernProbMeas μ₂) (bernEVar μ₀ ε)) ∧
      (∀ μ : unitInterval,
        ePower (bernProbMeas μ) (bernEVar μ₀ ε) ≤ gro (bernNull μ₀) (bernProbMeas μ)) ∧
      ePower (bernProbMeas ε) (bernEVar μ₀ ε) = gro (bernNull μ₀) (bernProbMeas ε) ∧
      bernEVar μ₀ μ₀ = 1 ∧
      ∀ ε' : unitInterval,
        (∀ μ : unitInterval, 0 ≤ ePower (bernProbMeas μ) (bernEVar μ₀ ε')) ↔ ε' = μ₀ := by
  have h1m₀ : 0 < 1 - (μ₀ : ℝ) := sub_pos.mpr hμ₀1
  have h1m_ε : 0 < 1 - (ε : ℝ) := sub_pos.mpr hε1
  have haff : ∀ μ w μ₁ μ₂ : unitInterval, (μ : ℝ) = (w : ℝ) * μ₁ + (1 - w) * μ₂ →
      ePower (bernProbMeas μ) (bernEVar μ₀ ε) =
        ((w : ℝ) : EReal) * ePower (bernProbMeas μ₁) (bernEVar μ₀ ε) +
          ((1 - (w : ℝ) : ℝ) : EReal) * ePower (bernProbMeas μ₂) (bernEVar μ₀ ε) := by
    intro μ w μ₁ μ₂ hμ
    simp only [bern_ePower_eq, erealLog_of_pos (div_pos hε0 hμ₀0),
      erealLog_of_pos (div_pos h1m_ε h1m₀)]
    norm_cast; rw [hμ]; ring
  have huniq : ∀ ε' : unitInterval,
      (∀ μ : unitInterval, 0 ≤ ePower (bernProbMeas μ) (bernEVar μ₀ ε')) ↔ ε' = μ₀ := by
    refine fun ε' ↦ ⟨fun hnn ↦ ?_, fun hEq μ ↦ ?_⟩
    · have h0 := hnn μ₀
      have hsub := bern_ePower_sub_gro hμ₀0 hμ₀1 ε' μ₀
      rw [(bern_gro_eq hμ₀0 hμ₀1 μ₀).2, InformationTheory.binaryKL_self,
        EReal.coe_ennreal_zero, sub_zero] at hsub
      rw [hsub, EReal.neg_nonneg, ← EReal.coe_ennreal_zero, EReal.coe_ennreal_le_coe_ennreal_iff,
        nonpos_iff_eq_zero, InformationTheory.binaryKL_eq_zero_iff] at h0
      exact h0.symm
    · rw [hEq, bernEVar_self hμ₀0 hμ₀1, ePower_one]
  exact ⟨haff, fun μ ↦ ePower_le_gro (bernEVar_isEVariableFor hμ₀0 hμ₀1 ε),
    (bern_gro_eq hμ₀0 hμ₀1 ε).1.2, bernEVar_self hμ₀0 hμ₀1, huniq⟩

/-- Tangent derivative of `p ↦ (gro (bernNull μ₀) (bernProbMeas ⟨p, hp⟩)).toReal` at `ε ∈ (0, 1)`
equals the slope of `μ ↦ ePower (bernProbMeas μ) (bernEVar μ₀ ε)`. -/
theorem bern_gro_hasDerivAt {μ₀ ε : unitInterval} (hμ₀0 : 0 < (μ₀ : ℝ)) (hμ₀1 : (μ₀ : ℝ) < 1)
    (hε0 : 0 < (ε : ℝ)) (hε1 : (ε : ℝ) < 1) :
    HasDerivAt
      (fun p : ℝ ↦
        if hp : p ∈ Set.Icc (0 : ℝ) 1 then
          (gro (bernNull μ₀) (bernProbMeas ⟨p, hp⟩)).toReal
        else 0)
      (ePower (bernProbMeas 1) (bernEVar μ₀ ε) -
        ePower (bernProbMeas 0) (bernEVar μ₀ ε)).toReal
      (ε : ℝ) := by
  have h1m₀ : 0 < 1 - (μ₀ : ℝ) := sub_pos.mpr hμ₀1
  have h1m_ε : 0 < 1 - (ε : ℝ) := sub_pos.mpr hε1
  have hslope : (ePower (bernProbMeas 1) (bernEVar μ₀ ε) -
      ePower (bernProbMeas 0) (bernEVar μ₀ ε)).toReal =
      Real.log ((ε : ℝ) / μ₀) - Real.log ((1 - (ε : ℝ)) / (1 - μ₀)) := by
    rw [bern_ePower_eq, bern_ePower_eq, Set.Icc.coe_one, Set.Icc.coe_zero, sub_self,
      EReal.coe_one, EReal.coe_zero, one_mul, zero_mul, add_zero, sub_zero, EReal.coe_one,
      zero_mul, one_mul, zero_add, erealLog_of_pos (div_pos hε0 hμ₀0),
      erealLog_of_pos (div_pos h1m_ε h1m₀), ← EReal.coe_sub, EReal.toReal_coe]
  rw [hslope]
  have hd1 : HasDerivAt (fun p : ℝ ↦ p * Real.log p) (Real.log (ε : ℝ) + 1) (ε : ℝ) := by
    simpa [mul_inv_cancel₀ hε0.ne', add_comm] using
      (hasDerivAt_id (ε : ℝ)).fun_mul (Real.hasDerivAt_log hε0.ne')
  have hsub : HasDerivAt (fun p : ℝ ↦ 1 - p) (-1) (ε : ℝ) := (hasDerivAt_id (ε : ℝ)).const_sub 1
  have hd2 : HasDerivAt (fun p : ℝ ↦ (1 - p) * Real.log (1 - p))
      (-(Real.log (1 - (ε : ℝ)) + 1)) (ε : ℝ) := by
    have hlog := (Real.hasDerivAt_log h1m_ε.ne').comp (ε : ℝ) hsub
    have hmul := hsub.fun_mul hlog
    have hfun : (fun p : ℝ ↦ (1 - p) * Real.log (1 - p)) =
        fun i ↦ (1 - i) * (Real.log ∘ fun x ↦ 1 - x) i := rfl
    have hd_val : -1 * (Real.log ∘ fun x ↦ 1 - x) (ε : ℝ) +
        (1 - (ε : ℝ)) * ((1 - (ε : ℝ))⁻¹ * -1) = -(Real.log (1 - (ε : ℝ)) + 1) := by
      simp only [Function.comp_apply]
      field_simp [h1m_ε.ne']; ring
    exact hd_val ▸ (hfun ▸ hmul)
  have hd3 : HasDerivAt (fun p : ℝ ↦ p * Real.log (μ₀ : ℝ)) (Real.log (μ₀ : ℝ)) (ε : ℝ) := by
    simpa using (hasDerivAt_id (ε : ℝ)).mul_const (Real.log (μ₀ : ℝ))
  have hd4 : HasDerivAt (fun p : ℝ ↦ (1 - p) * Real.log (1 - (μ₀ : ℝ)))
      (-Real.log (1 - (μ₀ : ℝ))) (ε : ℝ) := by
    simpa using hsub.mul_const (Real.log (1 - (μ₀ : ℝ)))
  have hd_eq : (Real.log (ε : ℝ) + 1) + -(Real.log (1 - (ε : ℝ)) + 1) - Real.log (μ₀ : ℝ) -
      -Real.log (1 - (μ₀ : ℝ)) =
      Real.log ((ε : ℝ) / μ₀) - Real.log ((1 - (ε : ℝ)) / (1 - μ₀)) := by
    rw [Real.log_div hε0.ne' hμ₀0.ne', Real.log_div h1m_ε.ne' h1m₀.ne']; ring
  refine (hd_eq ▸ (((hd1.add hd2).sub hd3).sub hd4)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ⟨hε0, hε1⟩] with p hp
  have hp_mem : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2.le⟩
  rw [dite_eq_left hp_mem, (bern_gro_eq hμ₀0 hμ₀1 ⟨p, hp_mem⟩).2,
    binaryKL_coe_eq_klLeftReal ⟨p, hp_mem⟩ hμ₀0 hμ₀1, EReal.toReal_coe]
  simp [klLeftReal]

end Papers.arxiv_2601_11347
