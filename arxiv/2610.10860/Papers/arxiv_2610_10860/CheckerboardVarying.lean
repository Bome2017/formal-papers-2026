module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan A. Judd, Amedeo Roberto Esposito,
   "On the Impossibility of Estimating the Average Mixing Time", arXiv:2610.10860,
   https://arxiv.org/abs/2610.10860. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_10860.CheckerboardConfidence
public import Papers.arxiv_2610_10860.CheckerboardVaryingExperiment

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Varying-Coefficient Rare-Refresh Checkerboard Bounds and Combined Converse

Formalization of the unified rare-refresh checkerboard hard class `rrHardClass`
(`eq:rr-hard-class`), scale bounds (`eq:rr-theorem-target-scale`, `eq:rr-theorem-J-scale`),
effective-support lower bound `thm_rr_support_component` (`thm:rr-support-component`),
combined converse `cor_rr_matched_maximum` (`cor:rr-matched-maximum`), confidence log
refinement `rem_rr_combined_confidence_log_refinement` (`rem:confidence-log-refinement`),
and joint non-vacuity witness `checkerboard_nonvacuous` from Sections 3.2 and 4.2.5 of
`arXiv:2610.10860`.
-/

public section

open scoped BigOperators Matrix
open Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2610_10860

/-! ### 1. Hard class $\mathcal{C}_{R, D, \varepsilon}$, nonemptiness, and scale properties -/

section HardClassAndScales

/-- Unified rare-refresh checkerboard hard class
$\mathcal{C}_{R, D, \varepsilon} := \{P_0, P_1\} \cup \mathcal{P}_0 \cup \mathcal{P}_1$
(`eq:rr-hard-class`). -/
noncomputable def rrHardClass {R D : ℕ} (h : Assumption1 R D) (ε : ℝ) :
    Set (Matrix (CheckerboardState D) (CheckerboardState D) ℝ) :=
  {commonRareRefreshMatrix R D (rrConfC0 R D ε),
   commonRareRefreshMatrix R D (rrConfC1 R D ε)} ∪
    rrLocP0 h ε ∪ rrLocP1 h ε

lemma rrHardClass_def {R D : ℕ} (h : Assumption1 R D) (ε : ℝ) :
    rrHardClass h ε =
      {commonRareRefreshMatrix R D (rrConfC0 R D ε),
       commonRareRefreshMatrix R D (rrConfC1 R D ε)} ∪
        rrLocP0 h ε ∪ rrLocP1 h ε := by
  rw [rrHardClass]

lemma mem_rrHardClass_iff {R D : ℕ} (h : Assumption1 R D) (ε : ℝ)
    (P : Matrix (CheckerboardState D) (CheckerboardState D) ℝ) :
    P ∈ rrHardClass h ε ↔
      P = commonRareRefreshMatrix R D (rrConfC0 R D ε) ∨
      P = commonRareRefreshMatrix R D (rrConfC1 R D ε) ∨
      P ∈ rrLocP0 h ε ∨ P ∈ rrLocP1 h ε := by
  rw [rrHardClass_def, Set.mem_union, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  tauto

lemma rrLocU0_nonempty {R D : ℕ} {ε : ℝ} (h : Assumption2 R D ε) :
    (rrLocU0 R D ε).Nonempty := by
  have hconc := (lem_loc_profile_concentration h).1.1
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  rw [hne, measureReal_empty] at hconc
  linarith

lemma rrLocU1_nonempty {R D : ℕ} {ε : ℝ} (h : Assumption2 R D ε) :
    (rrLocU1 R D ε).Nonempty := by
  have hconc := (lem_loc_profile_concentration h).1.2
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  rw [hne, measureReal_empty] at hconc
  linarith

lemma rrLocP0_nonempty {R D : ℕ} {ε : ℝ} (h : Assumption2 R D ε) :
    (rrLocP0 h.assumption1 ε).Nonempty := by
  rw [rrLocP0_def]
  exact (rrLocU0_nonempty h).image _

lemma rrLocP1_nonempty {R D : ℕ} {ε : ℝ} (h : Assumption2 R D ε) :
    (rrLocP1 h.assumption1 ε).Nonempty := by
  rw [rrLocP1_def]
  exact (rrLocU1_nonempty h).image _

lemma rrLocP0_union_rrLocP1_nonempty {R D : ℕ} {ε : ℝ} (h : Assumption2 R D ε) :
    (rrLocP0 h.assumption1 ε ∪ rrLocP1 h.assumption1 ε).Nonempty :=
  (rrLocP0_nonempty h).mono Set.subset_union_left

lemma rrHardClass_nonempty {R D : ℕ} (h : Assumption1 R D) (ε : ℝ) :
    (rrHardClass h ε).Nonempty :=
  ⟨commonRareRefreshMatrix R D (rrConfC0 R D ε),
    (mem_rrHardClass_iff h ε _).mpr (Or.inl rfl)⟩

private lemma exists_rareRefreshMatrix_of_mem_rrHardClass {R D : ℕ} {ε : ℝ}
    (h : Assumption2 R D ε) {P : Matrix (CheckerboardState D) (CheckerboardState D) ℝ}
    (hP : P ∈ rrHardClass h.assumption1 ε) :
    ∃ θ : BlockIdx D → ℝ, (∀ b, |θ b| < 1) ∧ P = rareRefreshMatrix R D θ := by
  have hsupp := lem_loc_hidden_coefficient_support h
  rw [mem_rrHardClass_iff] at hP
  rcases hP with rfl | rfl | hP0 | hP1
  · refine ⟨commonTheta D (rrConfC0 R D ε), fun _ ↦ ?_, ?_⟩
    · rw [commonTheta_apply]
      exact abs_rrConfC0_lt_one h.assumption1 h.eps_pos h.eps_le_quarter
    · rw [commonRareRefreshMatrix_def]
  · refine ⟨commonTheta D (rrConfC1 R D ε), fun _ ↦ ?_, ?_⟩
    · rw [commonTheta_apply]
      exact abs_rrConfC1_lt_one h.assumption1 h.eps_pos h.eps_le_quarter
    · rw [commonRareRefreshMatrix_def]
  · rw [mem_rrLocP0_iff] at hP0
    rcases hP0 with ⟨u, hu, rfl⟩
    rw [mem_rrLocU0_iff] at hu
    refine ⟨splitTheta D h.assumption1.eight_dvd_D (rrLocC R D ε) u, ?_, ?_⟩
    · exact abs_splitTheta_loc_lt_one h fun e ↦ hsupp.1.2 (hu.1 e)
    · rw [rrLocMatrix_def]
  · rw [mem_rrLocP1_iff] at hP1
    rcases hP1 with ⟨u, hu, rfl⟩
    rw [mem_rrLocU1_iff] at hu
    refine ⟨splitTheta D h.assumption1.eight_dvd_D (rrLocC R D ε) u, ?_, ?_⟩
    · exact abs_splitTheta_loc_lt_one h fun e ↦ hsupp.2.1.2 (hu.1 e)
    · rw [rrLocMatrix_def]

/-- Every kernel $P \in \mathcal{C}_{R, D, \varepsilon}$ (`eq:rr-hard-class`) is a primitive,
uniformly ergodic stochastic matrix with stationary distribution `uniformCheckerboard D`
and satisfies the worst-case mixing, average mixing (`eq:rr-theorem-target-scale`), and
effective-support envelope (`eq:rr-theorem-J-scale`) bounds. -/
theorem rrHardClass_properties {R D : ℕ} {ε : ℝ} (h : Assumption2 R D ε)
    {P : Matrix (CheckerboardState D) (CheckerboardState D) ℝ}
    (hP : P ∈ rrHardClass h.assumption1 ε) :
    IsStochasticMatrix P ∧
    IsStationaryMeasure P (uniformCheckerboard D) ∧
    P.IsPrimitive ∧
    isUniformlyErgodicMatrix P ∧
    ((R : ℝ) / 2 < (P.mixingTime (uniformCheckerboard D) (1 / 4) : ℝ) ∧
      P.mixingTime (uniformCheckerboard D) (1 / 4) ≤ 4 * R) ∧
    (2 * R < averageMixingTime P (uniformCheckerboard D) xiZero ∧
      averageMixingTime P (uniformCheckerboard D) xiZero ≤ 10 * R) ∧
    ((D : ℝ) ^ 2 * (1 - xiZero * (1 - ε)) ^ 2 ≤
        effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε ∧
      effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε ≤ (D : ℝ) ^ 2) := by
  obtain ⟨θ, hθ, rfl⟩ := exists_rareRefreshMatrix_of_mem_rrHardClass h hP
  have h1 := h.assumption1
  have hscales := lem_checkerboard_mixing_scales h1 hθ
  have htarget := eq_rr_theorem_target_scale h1 hθ
  have hJ := eq_rr_theorem_J_scale h1 hθ h.eps_pos.le (by linarith [h.eps_le_quarter])
  exact ⟨isStochasticMatrix_rareRefreshMatrix h1 hθ,
    isStationaryMeasure_rareRefreshMatrix h1 θ,
    isPrimitive_rareRefreshMatrix h1 hθ,
    isUniformlyErgodicMatrix_rareRefreshMatrix h1 hθ,
    ⟨hscales.1, hscales.2.1⟩,
    htarget,
    hJ⟩

private lemma exp_one_lt_effectiveSupportEnvelope_of_mem_rrHardClass {R D : ℕ} {ε : ℝ}
    (h : Assumption2 R D ε) {P : Matrix (CheckerboardState D) (CheckerboardState D) ℝ}
    (hP : P ∈ rrHardClass h.assumption1 ε) :
    Real.exp 1 < effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε ∧
    (rrEll D : ℝ) < 5 * Real.log (effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε) ∧
    1 < Real.log (effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε) := by
  have hJ := (rrHardClass_properties h hP).2.2.2.2.2.2
  have hD : (64 : ℝ) ≤ D := h.assumption1.D_ge_sixtyFour_real
  have hxi : (19 / 20 : ℝ) ≤ 1 - xiZero * (1 - ε) := by
    rw [xiZero_def]
    nlinarith [h.eps_pos, h.eps_le_quarter]
  have hbase : Real.exp 1 < (D : ℝ) ^ 2 * (1 - xiZero * (1 - ε)) ^ 2 := by
    have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_three
    have hsq : (19 / 20 : ℝ) ^ 2 ≤ (1 - xiZero * (1 - ε)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hxi 2
    have hDsq : (4096 : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hexp_lt : Real.exp 1 < effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε :=
    hbase.trans_le hJ.1
  have hlog_J : 1 < Real.log (effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε) := by
    have hl := Real.log_lt_log (Real.exp_pos 1) hexp_lt
    rwa [Real.log_exp] at hl
  have hlog_mono : 5 * Real.log ((D : ℝ) ^ 2 * (1 - xiZero * (1 - ε)) ^ 2) ≤
      5 * Real.log (effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε) := by
    refine mul_le_mul_of_nonneg_left (Real.log_le_log ?_ hJ.1) (by norm_num)
    exact (Real.exp_pos 1).trans hbase
  have hℓ := rrEll_lt_five_log_mul_D_sq h.assumption1 h.eps_pos.le
    (by linarith [h.eps_le_quarter])
  exact ⟨hexp_lt, hℓ.trans_le hlog_mono, hlog_J⟩

private lemma support_term_le_rrSupport_R {R D : ℕ} {ε : ℝ} (h : Assumption2 R D ε)
    {P : Matrix (CheckerboardState D) (CheckerboardState D) ℝ}
    (hP : P ∈ rrHardClass h.assumption1 ε) :
    (5 * cInf / 8) *
        ((P.mixingTime (uniformCheckerboard D) (1 / 4) : ℝ) *
          effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε /
          (ε ^ 2 * Real.log (effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε))) ≤
      cInf * (rrM D : ℝ) / ((1 / (R : ℝ)) * (rrLocEta ε) ^ 2 * (rrEll D : ℝ)) := by
  have hprops := rrHardClass_properties h hP
  have hJ_logs := exp_one_lt_effectiveSupportEnvelope_of_mem_rrHardClass h hP
  set tmix : ℝ := (P.mixingTime (uniformCheckerboard D) (1 / 4) : ℝ)
  set J : ℝ := effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε
  have htmix_le : tmix ≤ 4 * (R : ℝ) := by
    dsimp only [tmix]
    exact_mod_cast hprops.2.2.2.2.1.2
  have hJ_le_M : J ≤ 32 * (rrM D : ℝ) := by
    calc J ≤ (D : ℝ) ^ 2 := hprops.2.2.2.2.2.2.2
      _ = 32 * (rrM D : ℝ) := by rw [rrM_cast h.assumption1.eight_dvd_D]; ring
  have hJ_pos : 0 < J := (Real.exp_pos 1).trans hJ_logs.1
  have hlog_pos : 0 < Real.log J := by linarith [hJ_logs.2.2]
  have hℓ_pos : (0 : ℝ) < (rrEll D : ℝ) := by exact_mod_cast one_le_rrEll h.assumption1
  have hM_pos : (0 : ℝ) < (rrM D : ℝ) := by exact_mod_cast one_le_rrM h.assumption1
  have hR_pos : (0 : ℝ) < R := h.assumption1.R_pos_real
  have hcInf_pos : 0 < cInf := cInf_pos
  have hε_pos : 0 < ε := h.eps_pos
  have htmix_nn : 0 ≤ tmix := Nat.cast_nonneg _
  have hJ_div_le : J / Real.log J ≤ 32 * (rrM D : ℝ) / ((rrEll D : ℝ) / 5) := by
    calc J / Real.log J
        ≤ (32 * (rrM D : ℝ)) / Real.log J := div_le_div_of_nonneg_right hJ_le_M hlog_pos.le
      _ ≤ (32 * (rrM D : ℝ)) / ((rrEll D : ℝ) / 5) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [hJ_logs.2.1])
  have hnum_le : tmix * (J / Real.log J) ≤
      (4 * (R : ℝ)) * (32 * (rrM D : ℝ) / ((rrEll D : ℝ) / 5)) :=
    mul_le_mul htmix_le hJ_div_le (div_nonneg hJ_pos.le hlog_pos.le) (by positivity)
  have hscaled : (5 * cInf / 8) * (tmix * J / (ε ^ 2 * Real.log J)) ≤
      (5 * cInf / 8) * ((4 * (R : ℝ)) * (32 * (rrM D : ℝ) / ((rrEll D : ℝ) / 5)) / ε ^ 2) := by
    have h1 : tmix * J / (ε ^ 2 * Real.log J) = tmix * (J / Real.log J) / ε ^ 2 := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum_le (sq_nonneg ε))
      (by positivity)
  refine hscaled.trans_eq ?_
  rw [rrLocEta_def, xiZero_def]
  have hRne := hR_pos.ne'
  have hεne := hε_pos.ne'
  have hℓne := hℓ_pos.ne'
  field_simp
  ring

private lemma rrSupport_set_bddAbove {R D : ℕ} {ε : ℝ} (h : Assumption2 R D ε) :
    BddAbove {r : ℝ | ∃ P ∈ rrLocP0 h.assumption1 ε ∪ rrLocP1 h.assumption1 ε,
      r = (P.mixingTime (uniformCheckerboard D) (1 / 4) : ℝ) *
            effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε /
          (ε ^ 2 * Real.log (effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε))} := by
  refine ⟨4 * (R : ℝ) * (D : ℝ) ^ 2 / ε ^ 2, ?_⟩
  rintro r ⟨P, hP, rfl⟩
  have hP_hard : P ∈ rrHardClass h.assumption1 ε :=
    (mem_rrHardClass_iff h.assumption1 ε P).mpr (by
      rcases hP with h0 | h1
      · exact Or.inr (Or.inr (Or.inl h0))
      · exact Or.inr (Or.inr (Or.inr h1)))
  have hprops := rrHardClass_properties h hP_hard
  have hlog := (exp_one_lt_effectiveSupportEnvelope_of_mem_rrHardClass h hP_hard).2.2
  have htmix_le : (P.mixingTime (uniformCheckerboard D) (1 / 4) : ℝ) ≤ 4 * (R : ℝ) := by
    exact_mod_cast hprops.2.2.2.2.1.2
  have hJ_le := hprops.2.2.2.2.2.2.2
  have hJ_nn := effectiveSupportEnvelope_nonneg P (uniformCheckerboard D) xiZero ε
  have hε_pos : 0 < ε := h.eps_pos
  have hnum : (P.mixingTime (uniformCheckerboard D) (1 / 4) : ℝ) *
      effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε ≤
      4 * (R : ℝ) * (D : ℝ) ^ 2 :=
    mul_le_mul htmix_le hJ_le hJ_nn (by positivity)
  have hden : ε ^ 2 ≤
      ε ^ 2 * Real.log (effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε) :=
    le_mul_of_one_le_right (sq_nonneg ε) hlog.le
  exact div_le_div₀ (by positivity) hnum (sq_pos_of_pos hε_pos) hden

private lemma rrMatchedMax_set_bddAbove {R D : ℕ} {ε δ : ℝ} (h : Assumption2 R D ε) :
    BddAbove {r : ℝ | ∃ P ∈ rrHardClass h.assumption1 ε,
      r = ((P.mixingTime (uniformCheckerboard D) (1 / 4) : ℝ) / ε ^ 2) *
            max ((5 * cInf / 8) *
                  (effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε /
                    Real.log (effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε)))
                (Real.log (1 / (4 * δ)) / 1320)} := by
  refine ⟨(4 * (R : ℝ) / ε ^ 2) *
      max ((5 * cInf / 8) * (D : ℝ) ^ 2) (Real.log (1 / (4 * δ)) / 1320), ?_⟩
  rintro r ⟨P, hP, rfl⟩
  have hprops := rrHardClass_properties h hP
  have hlog := (exp_one_lt_effectiveSupportEnvelope_of_mem_rrHardClass h hP).2.2
  have htmix_le : (P.mixingTime (uniformCheckerboard D) (1 / 4) : ℝ) ≤ 4 * (R : ℝ) := by
    exact_mod_cast hprops.2.2.2.2.1.2
  have hJ_le := hprops.2.2.2.2.2.2.2
  have hJ_nn := effectiveSupportEnvelope_nonneg P (uniformCheckerboard D) xiZero ε
  have hε_pos : 0 < ε := h.eps_pos
  have hcInf_pos : 0 < cInf := cInf_pos
  have hdiv_tmix : (P.mixingTime (uniformCheckerboard D) (1 / 4) : ℝ) / ε ^ 2 ≤
      4 * (R : ℝ) / ε ^ 2 :=
    div_le_div_of_nonneg_right htmix_le (sq_nonneg ε)
  have hJ_div : effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε /
      Real.log (effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε) ≤
      (D : ℝ) ^ 2 :=
    (div_le_self hJ_nn hlog.le).trans hJ_le
  have hmax_le : max ((5 * cInf / 8) *
        (effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε /
          Real.log (effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε)))
        (Real.log (1 / (4 * δ)) / 1320) ≤
      max ((5 * cInf / 8) * (D : ℝ) ^ 2) (Real.log (1 / (4 * δ)) / 1320) :=
    max_le_max_right _ (mul_le_mul_of_nonneg_left hJ_div (by positivity))
  have hmax_nn : 0 ≤ max ((5 * cInf / 8) *
        (effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε /
          Real.log (effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε)))
        (Real.log (1 / (4 * δ)) / 1320) :=
    le_max_of_le_left (mul_nonneg (by positivity) (div_nonneg hJ_nn (by linarith)))
  exact mul_le_mul hdiv_tmix hmax_le hmax_nn (by positivity)

end HardClassAndScales

/-! ### 2. Main varying-coefficient theorem, combined converse, and non-vacuity witness -/

section MainTheorems

/-- Pointwise effective-support sample-complexity lower bound across
`rrLocP0 h.assumption1 ε ∪ rrLocP1 h.assumption1 ε`. -/
theorem thm_rr_support_component_pointwise {R D m : ℕ} {ε δ : ℝ} (h : Assumption2 R D ε)
    (hm : 1 ≤ m) (hδ0 : 0 < δ) (hδ1 : δ ≤ 19 / 40)
    (est : Kernel (Fin m → CheckerboardState D) ℕ) [IsMarkovKernel est]
    (herr : ∀ P ∈ rrLocP0 h.assumption1 ε ∪ rrLocP1 h.assumption1 ε, ∀ hP : IsStochasticMatrix P,
      estimatorFailureProb P hP (uniformCheckerboard D)
        (isProbDist_uniformCheckerboard_of_assumption1 h.assumption1) m xiZero ε est ≤ δ) :
    ∀ P ∈ rrLocP0 h.assumption1 ε ∪ rrLocP1 h.assumption1 ε,
      (5 * cInf / 8) *
          ((P.mixingTime (uniformCheckerboard D) (1 / 4) : ℝ) *
            effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε /
            (ε ^ 2 * Real.log (effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε))) ≤
        ((m - 1 : ℕ) : ℝ) := by
  have hR := rrSupport_R_lower_bound h hm hδ0 hδ1 est herr
  intro P hP
  have hP_hard : P ∈ rrHardClass h.assumption1 ε :=
    (mem_rrHardClass_iff h.assumption1 ε P).mpr (by
      rcases hP with h0 | h1
      · exact Or.inr (Or.inr (Or.inl h0))
      · exact Or.inr (Or.inr (Or.inr h1)))
  exact (support_term_le_rrSupport_R h hP_hard).trans hR.le

/-- Varying-coefficient rare-refresh checkerboard effective-support lower bound
(`thm:rr-support-component`, `eq:rr-support-component-rate`): under `Assumption2 R D ε`,
for every $m \ge 1$, $0 < \delta \le 19/40$, and every randomized estimator `est` with uniform
risk at most $\delta$ on $\mathcal{P}_0 \cup \mathcal{P}_1$,
$m - 1 \ge \frac{5 c_{\mathrm{inf}}}{8} \sup_{P \in \mathcal{P}_0 \cup \mathcal{P}_1}
\frac{t_{\mathrm{mix}, P} \mathcal{J}_{\infty, \mathrm{env}}(P)}
{\varepsilon^2 \log \mathcal{J}_{\infty, \mathrm{env}}(P)}$. -/
theorem thm_rr_support_component {R D m : ℕ} {ε δ : ℝ} (h : Assumption2 R D ε)
    (hm : 1 ≤ m) (hδ0 : 0 < δ) (hδ1 : δ ≤ 19 / 40)
    (est : Kernel (Fin m → CheckerboardState D) ℕ) [IsMarkovKernel est]
    (herr : ∀ P ∈ rrLocP0 h.assumption1 ε ∪ rrLocP1 h.assumption1 ε, ∀ hP : IsStochasticMatrix P,
      estimatorFailureProb P hP (uniformCheckerboard D)
        (isProbDist_uniformCheckerboard_of_assumption1 h.assumption1) m xiZero ε est ≤ δ) :
    (5 * cInf / 8) *
        sSup {r : ℝ | ∃ P ∈ rrLocP0 h.assumption1 ε ∪ rrLocP1 h.assumption1 ε,
          r = (P.mixingTime (uniformCheckerboard D) (1 / 4) : ℝ) *
                effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε /
              (ε ^ 2 * Real.log (effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε))} ≤
      ((m - 1 : ℕ) : ℝ) := by
  have hpt := thm_rr_support_component_pointwise h hm hδ0 hδ1 est herr
  obtain ⟨P₀, hP₀⟩ := rrLocP0_union_rrLocP1_nonempty h
  have hcInf_pos : 0 < cInf := cInf_pos
  have hc_pos : 0 < 5 * cInf / 8 := by positivity
  have hsup_le : sSup {r : ℝ | ∃ P ∈ rrLocP0 h.assumption1 ε ∪ rrLocP1 h.assumption1 ε,
        r = (P.mixingTime (uniformCheckerboard D) (1 / 4) : ℝ) *
              effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε /
            (ε ^ 2 * Real.log (effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε))} ≤
      ((m - 1 : ℕ) : ℝ) / (5 * cInf / 8) := by
    refine csSup_le ⟨_, P₀, hP₀, rfl⟩ ?_
    rintro r ⟨P, hP, rfl⟩
    exact (le_div_iff₀' hc_pos).mpr (hpt P hP)
  exact (le_div_iff₀' hc_pos).mp hsup_le

/-- Pointwise combined converse across `rrHardClass h.assumption1 ε`. -/
theorem cor_rr_matched_maximum_pointwise {R D m : ℕ} {ε δ : ℝ} (h : Assumption2 R D ε)
    (hm : 1 ≤ m) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    (est : Kernel (Fin m → CheckerboardState D) ℕ) [IsMarkovKernel est]
    (herr : ∀ P ∈ rrHardClass h.assumption1 ε, ∀ hP : IsStochasticMatrix P,
      estimatorFailureProb P hP (uniformCheckerboard D)
        (isProbDist_uniformCheckerboard_of_assumption1 h.assumption1) m xiZero ε est ≤ δ) :
    ∀ P ∈ rrHardClass h.assumption1 ε,
      ((P.mixingTime (uniformCheckerboard D) (1 / 4) : ℝ) / ε ^ 2) *
          max ((5 * cInf / 8) *
                (effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε /
                  Real.log (effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε)))
              (Real.log (1 / (4 * δ)) / 1320) ≤
        ((m - 1 : ℕ) : ℝ) := by
  have herr0 : estimatorFailureProb
      (commonRareRefreshMatrix R D (rrConfC0 R D ε))
      (isStochasticMatrix_rrConfC0 h.assumption1 h.eps_pos h.eps_le_quarter)
      (uniformCheckerboard D)
      (isProbDist_uniformCheckerboard_of_assumption1 h.assumption1) m xiZero ε est ≤ δ :=
    herr _ ((mem_rrHardClass_iff h.assumption1 ε _).mpr (Or.inl rfl)) _
  have herr1 : estimatorFailureProb
      (commonRareRefreshMatrix R D (rrConfC1 R D ε))
      (isStochasticMatrix_rrConfC1 h.assumption1 h.eps_pos h.eps_le_quarter)
      (uniformCheckerboard D)
      (isProbDist_uniformCheckerboard_of_assumption1 h.assumption1) m xiZero ε est ≤ δ :=
    herr _ ((mem_rrHardClass_iff h.assumption1 ε _).mpr (Or.inr (Or.inl rfl))) _
  have herr_loc : ∀ P ∈ rrLocP0 h.assumption1 ε ∪ rrLocP1 h.assumption1 ε,
      ∀ hP : IsStochasticMatrix P,
        estimatorFailureProb P hP (uniformCheckerboard D)
          (isProbDist_uniformCheckerboard_of_assumption1 h.assumption1) m xiZero ε est ≤ δ := by
    intro P hP hP_sto
    refine herr P ((mem_rrHardClass_iff h.assumption1 ε P).mpr ?_) hP_sto
    rcases hP with h0 | h1
    · exact Or.inr (Or.inr (Or.inl h0))
    · exact Or.inr (Or.inr (Or.inr h1))
  have hconf_R := rrConfidence_R_lower_bound h.assumption1 h.eps_pos h.eps_le_quarter hm est
    herr0 herr1
  have hsupp_R := rrSupport_R_lower_bound h hm hδ0 (by linarith) est herr_loc
  have hlog_nn : 0 ≤ Real.log (1 / (4 * δ)) := by
    apply Real.log_nonneg
    rw [one_le_div (by positivity)]
    linarith
  have hε_pos : 0 < ε := h.eps_pos
  intro P hP
  have hprops := rrHardClass_properties h hP
  have htmix_le : (P.mixingTime (uniformCheckerboard D) (1 / 4) : ℝ) ≤ 4 * (R : ℝ) := by
    exact_mod_cast hprops.2.2.2.2.1.2
  have hsupp_pt :
      ((P.mixingTime (uniformCheckerboard D) (1 / 4) : ℝ) / ε ^ 2) *
          ((5 * cInf / 8) *
            (effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε /
              Real.log (effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε))) ≤
        ((m - 1 : ℕ) : ℝ) := by
    have heq :
        ((P.mixingTime (uniformCheckerboard D) (1 / 4) : ℝ) / ε ^ 2) *
            ((5 * cInf / 8) *
              (effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε /
                Real.log (effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε))) =
          (5 * cInf / 8) *
            ((P.mixingTime (uniformCheckerboard D) (1 / 4) : ℝ) *
              effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε /
              (ε ^ 2 *
                Real.log (effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε))) := by
      ring
    rw [heq]
    exact (support_term_le_rrSupport_R h hP).trans hsupp_R.le
  have hconf_pt :
      ((P.mixingTime (uniformCheckerboard D) (1 / 4) : ℝ) / ε ^ 2) *
          (Real.log (1 / (4 * δ)) / 1320) ≤
        ((m - 1 : ℕ) : ℝ) := by
    have hstep1 :
        ((P.mixingTime (uniformCheckerboard D) (1 / 4) : ℝ) / ε ^ 2) *
            (Real.log (1 / (4 * δ)) / 1320) ≤
          (4 * (R : ℝ) / ε ^ 2) * (Real.log (1 / (4 * δ)) / 1320) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right htmix_le (sq_nonneg ε))
        (div_nonneg hlog_nn (by norm_num))
    have hid : (4 * (R : ℝ) / ε ^ 2) * (Real.log (1 / (4 * δ)) / 1320) =
        (R : ℝ) / (132000 * (xiZero * ε) ^ 2) * Real.log (1 / (4 * δ)) := by
      rw [xiZero_def]
      have hεne : ε ≠ 0 := hε_pos.ne'
      field_simp
      ring
    rw [hid] at hstep1
    exact hstep1.trans hconf_R
  rcases max_cases
      ((5 * cInf / 8) *
        (effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε /
          Real.log (effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε)))
      (Real.log (1 / (4 * δ)) / 1320) with ⟨hmax, _⟩ | ⟨hmax, _⟩ <;> rw [hmax]
  · exact hsupp_pt
  · exact hconf_pt

/-- Combined converse (`cor:rr-matched-maximum`, `eq:rr-theorem-intrinsic-rate`):
under `Assumption2 R D ε`, for every $m \ge 1$, $0 < \delta < 1/4$, and every randomized
estimator `est` with uniform risk at most $\delta$ across `rrHardClass h.assumption1 ε`,
$m - 1 \ge \sup_{P \in \mathcal{C}_{R, D, \varepsilon}} \frac{t_{\mathrm{mix}, P}}{\varepsilon^2}
\max\left\{\frac{5 c_{\mathrm{inf}}}{8}
\frac{\mathcal{J}_{\infty, \mathrm{env}}(P)}{\log \mathcal{J}_{\infty, \mathrm{env}}(P)},
\frac{\log(1 / (4\delta))}{1320}\right\}$. -/
theorem cor_rr_matched_maximum {R D m : ℕ} {ε δ : ℝ} (h : Assumption2 R D ε)
    (hm : 1 ≤ m) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    (est : Kernel (Fin m → CheckerboardState D) ℕ) [IsMarkovKernel est]
    (herr : ∀ P ∈ rrHardClass h.assumption1 ε, ∀ hP : IsStochasticMatrix P,
      estimatorFailureProb P hP (uniformCheckerboard D)
        (isProbDist_uniformCheckerboard_of_assumption1 h.assumption1) m xiZero ε est ≤ δ) :
    sSup {r : ℝ | ∃ P ∈ rrHardClass h.assumption1 ε,
      r = ((P.mixingTime (uniformCheckerboard D) (1 / 4) : ℝ) / ε ^ 2) *
            max ((5 * cInf / 8) *
                  (effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε /
                    Real.log (effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε)))
                (Real.log (1 / (4 * δ)) / 1320)} ≤
      ((m - 1 : ℕ) : ℝ) := by
  have hpt := cor_rr_matched_maximum_pointwise h hm hδ0 hδ1 est herr
  obtain ⟨P₀, hP₀⟩ := rrHardClass_nonempty h.assumption1 ε
  refine csSup_le ⟨_, P₀, hP₀, rfl⟩ ?_
  rintro r ⟨P, hP, rfl⟩
  exact hpt P hP

/-- Confidence log refinement (`rem:confidence-log-refinement`) for the combined converse
`cor:rr-matched-maximum`: for $0 < \delta \le 1/16$, $\log(1/(4\delta))$ can be replaced by
$\frac{1}{3} \log(4/\delta)$. -/
theorem rem_rr_combined_confidence_log_refinement {R D m : ℕ} {ε δ : ℝ} (h : Assumption2 R D ε)
    (hm : 1 ≤ m) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 16)
    (est : Kernel (Fin m → CheckerboardState D) ℕ) [IsMarkovKernel est]
    (herr : ∀ P ∈ rrHardClass h.assumption1 ε, ∀ hP : IsStochasticMatrix P,
      estimatorFailureProb P hP (uniformCheckerboard D)
        (isProbDist_uniformCheckerboard_of_assumption1 h.assumption1) m xiZero ε est ≤ δ) :
    sSup {r : ℝ | ∃ P ∈ rrHardClass h.assumption1 ε,
      r = ((P.mixingTime (uniformCheckerboard D) (1 / 4) : ℝ) / ε ^ 2) *
            max ((5 * cInf / 8) *
                  (effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε /
                    Real.log (effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε)))
                ((1 / 3 : ℝ) * Real.log (4 / δ) / 1320)} ≤
      ((m - 1 : ℕ) : ℝ) := by
  have hpt := cor_rr_matched_maximum_pointwise h hm hδ0 (by linarith) est herr
  have hlog := lem_confidence_log_refinement hδ0 hδ1
  obtain ⟨P₀, hP₀⟩ := rrHardClass_nonempty h.assumption1 ε
  refine csSup_le ⟨_, P₀, hP₀, rfl⟩ ?_
  rintro r ⟨P, hP, rfl⟩
  have hdiv_nn : 0 ≤ (P.mixingTime (uniformCheckerboard D) (1 / 4) : ℝ) / ε ^ 2 := by positivity
  have hmax : max ((5 * cInf / 8) *
        (effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε /
          Real.log (effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε)))
        ((1 / 3 : ℝ) * Real.log (4 / δ) / 1320) ≤
      max ((5 * cInf / 8) *
        (effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε /
          Real.log (effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε)))
        (Real.log (1 / (4 * δ)) / 1320) :=
    max_le_max_left _ (div_le_div_of_nonneg_right hlog (by norm_num))
  exact (mul_le_mul_of_nonneg_left hmax hdiv_nn).trans (hpt P hP)

/-- Joint non-vacuity witness for the rare-refresh checkerboard theorems at `R = 100`,
`D = 65536`, `ε = cAcc / 100`, and `δ = 1 / 16`: `Assumption2` holds, the two common-coefficient
chains are distinct with disjoint tolerance bands, both varying-coefficient subclasses `rrLocP0`
and `rrLocP1` are nonempty and disjoint, every chain in `rrHardClass` is uniformly ergodic with
positive mixing time and `exp 1 < J_env`, and both the effective-support and combined converse
lower bounds are strictly positive. -/
theorem checkerboard_nonvacuous :
    let R : ℕ := 100
    let D : ℕ := 65536
    let ε : ℝ := cAcc / 100
    let δ : ℝ := 1 / 16
    let h1 : Assumption1 R D := assumption2_witness.assumption1
    let P₀ := commonRareRefreshMatrix R D (rrConfC0 R D ε)
    let P₁ := commonRareRefreshMatrix R D (rrConfC1 R D ε)
    Assumption2 R D ε ∧
    P₀ ∈ rrHardClass h1 ε ∧
    P₁ ∈ rrHardClass h1 ε ∧
    P₀ ≠ P₁ ∧
    Disjoint (toleranceBand P₀ (uniformCheckerboard D) xiZero ε)
      (toleranceBand P₁ (uniformCheckerboard D) xiZero ε) ∧
    (rrLocP0 h1 ε).Nonempty ∧
    (rrLocP1 h1 ε).Nonempty ∧
    Disjoint (rrLocP0 h1 ε) (rrLocP1 h1 ε) ∧
    (∀ P ∈ rrHardClass h1 ε, isUniformlyErgodicMatrix P ∧
      0 < (P.mixingTime (uniformCheckerboard D) (1 / 4) : ℝ) ∧
      Real.exp 1 < effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε) ∧
    0 < (5 * cInf / 8) *
      sSup {r : ℝ | ∃ P ∈ rrLocP0 h1 ε ∪ rrLocP1 h1 ε,
        r = (P.mixingTime (uniformCheckerboard D) (1 / 4) : ℝ) *
              effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε /
            (ε ^ 2 * Real.log (effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε))} ∧
    0 < sSup {r : ℝ | ∃ P ∈ rrHardClass h1 ε,
      r = ((P.mixingTime (uniformCheckerboard D) (1 / 4) : ℝ) / ε ^ 2) *
            max ((5 * cInf / 8) *
                  (effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε /
                    Real.log (effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε)))
                (Real.log (1 / (4 * δ)) / 1320)} := by
  intro R D ε δ h1 P₀ P₁
  have h := assumption2_witness
  change Assumption2 R D ε at h
  have hP₀_mem : P₀ ∈ rrHardClass h1 ε := (mem_rrHardClass_iff h1 ε _).mpr (Or.inl rfl)
  have hP₁_mem : P₁ ∈ rrHardClass h1 ε :=
    (mem_rrHardClass_iff h1 ε _).mpr (Or.inr (Or.inl rfl))
  have hcal := lem_rr_confidence_calibration h1 h.eps_pos h.eps_le_quarter
  have hP_ne : P₀ ≠ P₁ := by
    intro heq
    have hbeta_eq := congrArg (fun Q ↦ betaMixingCoeff Q (uniformCheckerboard D) (33 * R / 10)) heq
    have hxi_eps : 0 < xiZero * ε := mul_pos xiZero_pos h.eps_pos
    linarith [hcal.2.2.1, hcal.2.2.2.1]
  have hconc := lem_loc_profile_concentration h
  have hloc_disj : Disjoint (rrLocP0 h1 ε) (rrLocP1 h1 ε) := by
    rw [Set.disjoint_left]
    intro P hP0 hP1
    have h0 := hconc.2.1 P hP0
    have h1' := hconc.2.2 P hP1
    linarith [h.eps_pos]
  have hR_pos : (0 : ℝ) < R := h1.R_pos_real
  have hfor_all : ∀ P ∈ rrHardClass h1 ε, isUniformlyErgodicMatrix P ∧
      0 < (P.mixingTime (uniformCheckerboard D) (1 / 4) : ℝ) ∧
      Real.exp 1 < effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε := by
    intro P hP
    have hprops := rrHardClass_properties h hP
    have hJ := exp_one_lt_effectiveSupportEnvelope_of_mem_rrHardClass h hP
    exact ⟨hprops.2.2.2.1, by linarith [hprops.2.2.2.2.1.1], hJ.1⟩
  have hsupp_pos : 0 < (5 * cInf / 8) *
      sSup {r : ℝ | ∃ P ∈ rrLocP0 h1 ε ∪ rrLocP1 h1 ε,
        r = (P.mixingTime (uniformCheckerboard D) (1 / 4) : ℝ) *
              effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε /
            (ε ^ 2 * Real.log (effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε))} := by
    obtain ⟨Ploc, hPloc0⟩ := rrLocP0_nonempty h
    have hPloc : Ploc ∈ rrLocP0 h1 ε ∪ rrLocP1 h1 ε := Or.inl hPloc0
    have hPloc_hard : Ploc ∈ rrHardClass h1 ε :=
      (mem_rrHardClass_iff h1 ε Ploc).mpr (Or.inr (Or.inr (Or.inl hPloc0)))
    have htmix_pos := (hfor_all Ploc hPloc_hard).2.1
    have hJ_logs := exp_one_lt_effectiveSupportEnvelope_of_mem_rrHardClass h hPloc_hard
    have hJ_pos : 0 < effectiveSupportEnvelope Ploc (uniformCheckerboard D) xiZero ε :=
      (Real.exp_pos 1).trans hJ_logs.1
    have hlog_pos : 0 < Real.log (effectiveSupportEnvelope Ploc (uniformCheckerboard D) xiZero ε) :=
      by linarith [hJ_logs.2.2]
    have hε_pos : 0 < ε := h.eps_pos
    have hcInf_pos : 0 < cInf := cInf_pos
    have hr_pos : 0 < (Ploc.mixingTime (uniformCheckerboard D) (1 / 4) : ℝ) *
        effectiveSupportEnvelope Ploc (uniformCheckerboard D) xiZero ε /
        (ε ^ 2 * Real.log (effectiveSupportEnvelope Ploc (uniformCheckerboard D) xiZero ε)) := by
      positivity
    have hsup := lt_csSup_of_lt (rrSupport_set_bddAbove h) ⟨Ploc, hPloc, rfl⟩ hr_pos
    positivity
  have hcomb_pos : 0 < sSup {r : ℝ | ∃ P ∈ rrHardClass h1 ε,
      r = ((P.mixingTime (uniformCheckerboard D) (1 / 4) : ℝ) / ε ^ 2) *
            max ((5 * cInf / 8) *
                  (effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε /
                    Real.log (effectiveSupportEnvelope P (uniformCheckerboard D) xiZero ε)))
                (Real.log (1 / (4 * δ)) / 1320)} := by
    have htmix_pos := (hfor_all P₀ hP₀_mem).2.1
    have hJ_logs := exp_one_lt_effectiveSupportEnvelope_of_mem_rrHardClass h hP₀_mem
    have hJ_pos : 0 < effectiveSupportEnvelope P₀ (uniformCheckerboard D) xiZero ε :=
      (Real.exp_pos 1).trans hJ_logs.1
    have hlog_pos : 0 < Real.log (effectiveSupportEnvelope P₀ (uniformCheckerboard D) xiZero ε) :=
      by linarith [hJ_logs.2.2]
    have hε_pos : 0 < ε := h.eps_pos
    have hcInf_pos : 0 < cInf := cInf_pos
    have hlogδ_pos : 0 < Real.log (1 / (4 * δ)) := by
      rw [show (1 : ℝ) / (4 * δ) = 4 by dsimp only [δ]; norm_num]
      exact Real.log_pos (by norm_num)
    have hmax_pos : 0 < max ((5 * cInf / 8) *
          (effectiveSupportEnvelope P₀ (uniformCheckerboard D) xiZero ε /
            Real.log (effectiveSupportEnvelope P₀ (uniformCheckerboard D) xiZero ε)))
          (Real.log (1 / (4 * δ)) / 1320) :=
      lt_max_of_lt_right (by positivity)
    have hr_pos : 0 < ((P₀.mixingTime (uniformCheckerboard D) (1 / 4) : ℝ) / ε ^ 2) *
        max ((5 * cInf / 8) *
              (effectiveSupportEnvelope P₀ (uniformCheckerboard D) xiZero ε /
                Real.log (effectiveSupportEnvelope P₀ (uniformCheckerboard D) xiZero ε)))
            (Real.log (1 / (4 * δ)) / 1320) := by positivity
    exact lt_csSup_of_lt (rrMatchedMax_set_bddAbove h) ⟨P₀, hP₀_mem, rfl⟩ hr_pos
  exact ⟨h, hP₀_mem, hP₁_mem, hP_ne, hcal.2.2.2.2.2.2, rrLocP0_nonempty h, rrLocP1_nonempty h,
    hloc_disj, hfor_all, hsupp_pos, hcomb_pos⟩

end MainTheorems

end Papers.arxiv_2610_10860
