module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishi Dadlani, John S. McAlister, Tahra L.
   Eissa, Nina H. Fefferman, "Classification of dynamics for a two person model of planned
   behavior", arXiv:2601.11804, https://arxiv.org/abs/2601.11804, DOI:
   https://doi.org/10.1103/l3vx-x5yf. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Papers.arxiv_2601_11804.Model
public import Papers.arxiv_2601_11804.Preliminary
public import Papers.arxiv_2601_11804.TwoPersonExplicit

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Source Discrepancies, Counterexamples, and Repaired Statements (`arXiv:2601.11804v1`)

This module formalizes the mathematical counterexamples and repaired statements corresponding to
the source discrepancies documented in `Papers/arxiv_2601_11804/README.md` (`## Formalization
Notes` and `## Refuted Key Results`) for Dadlani, McAlister, Eissa, and Fefferman,
*"Classification of dynamics for a two person model of planned behavior"* (`arXiv:2601.11804v1`):

1. **Section 3.3, Corollaries 5 and 6 (`Cor: partialAction1` and `Cor:PartialActionFull`)**:
   Under $(h_1)$–$(h_4)$ and $M \le 0$, individual 2 can still cross the action threshold $\tau$
   during $(T, T + t_{\mathrm{crit}}]$ whenever $x_2(0) < \tau$ starts sufficiently close to
   $\tau$ and $A_2 T + \Phi_2(t_{\mathrm{crit}}) > 0$. We prove the general threshold-excess
   counterexample (`exists_counterexample_corollaries5_6_of_phase_excess`), exhibit explicit
   genuine parameter and initial-state witnesses for both $M < 0$
   (`exists_counterexample_corollaries5_6_strict_neg_invariant`) and $M = 0$
   (`exists_counterexample_corollaries5_6_zero_invariant`) refuting both `NeverActs s₀ 1` and
   `IsPartialAction s₀`, and falsify the proof step $\dot{x}_2(T + t) > \dot{x}_2(t)$
   (`derivative_comparison_counterexample`).
2. **Section 4, Proposition 9 (`TPBModelExtension.tex:667`) and Appendix D (`app:lambert`,
   `TPBModelExtension.tex:809`)**:
   When $B = 0$ ($\alpha_2 = \sigma_S(\mu_S - \mu_C)/\sigma_A$), the true threshold equation
   $M = 0$ is $A_2 T + C e^{-2rT} = C$ (with $A_2 = -\sigma_S \sigma_C \mu_C^2$), whereas
   Section 4 (`TPBModelExtension.tex:654`) and Appendix D (`TPBModelExtension.tex:813`)
   substitute $2T$ for $T$ with $A = A_2 = (\sigma_A \alpha_2 - \sigma_S \mu_S)\sigma_C \mu_C$
   to write $2 A T + C e^{-4rT} = C$, and `:669–682, :866–880` omit $\sigma_C \mu_C$ when solving
   $T = \mathrm{artanh}(\tau)/A_1$ for $\alpha_1$ (`lambert_appendix_discrepancy`,
   `lambert_printed_formula_discrepancy`). We prove the $1 \le \mu_C$ no-threshold theorem
   (`no_lambert_threshold_of_one_le_μC`), the exact Lambert-$W$ equation for $T$
   (`repaired_lambert_period_iff`, `repaired_lambert_unique_pos_period`), and the repaired
   critical propensity $\alpha_1^*$ (`repaired_lambert_critical_alpha1`,
   `repaired_lambert_critical_alpha1_closedForm`).
3. **Section 3.3, Proposition 8 (`startsHigher`, `TPBModelExtension.tex:450–452`)**:
   Without a common initial nudge assumption $y_1(0) = y_2(0)$, $\alpha_1 = \alpha_2$ and
   $x_2(0) \le x_1(0)$ do not preserve $x_2(t) \le x_1(t)$: starting with $y_1(0) = 1 > 0 =
   y_2(0)$ and $x_1(0) = 1/100 > 0 = x_2(0)$ reverses the ordering to $x_1(1) < x_2(1)$ with
   neither individual acting on $[0, 1]$ (`startsHigher_without_nudge_eq_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2601_11804

open Set Filter Topology

namespace TPBParams

/-- General counterexample construction for Section 3.3 Corollaries 5 and 6
(`Cor: partialAction1` and `Cor:PartialActionFull`): whenever $r > 0, \sigma_C > 0, \mu_C > 0$,
$(h_1)$–$(h_3)$ hold, $\sigma_A \alpha_2 - \sigma_S \mu_S < 0$,
$\sigma_A \alpha_2 + \sigma_S(1 - \mu_S) > 0$, $M \le 0$, and $A_2 T + \Phi_2(t_{\mathrm{crit}}) >
0$,
choosing $x_2(0) < \tau$ sufficiently close to $\tau$ causes individual 2 to cross $\tau$ at
$T + t_{\mathrm{crit}} < 2T$, refuting both Corollary 5 (`NeverActs s₀ 1`) and Corollary 6
(`IsPartialAction s₀`). -/
theorem exists_counterexample_corollaries5_6_of_phase_excess (p : TPBParams 2)
    (hr : 0 < p.r) (hσC : 0 < p.σC) (hμC : 0 < p.μC)
    (h₁ : 0 < p.σA * p.α 0 - p.σS * p.μS)
    (h₂_neg : p.σA * p.α 1 - p.σS * p.μS < 0)
    (h₂_pos_nudge : 0 < p.σA * p.α 1 + p.σS * (1 - p.μS))
    (hM : p.twoPersonInvariant ≤ 0)
    (hexcess : 0 < p.autonomousRate 1 * p.twoPersonPeriod +
      p.twoPersonPhase p.twoPersonCriticalTime 0) :
    ∃ s₀ : TPBState 2,
      (s₀.x 0 = 0 ∧ s₀.y 0 = 0 ∧ s₀.y 1 = 0) ∧
      s₀.x 1 < p.τ ∧
      p.ActsAtStep s₀ 1 1 ∧
      ¬p.NeverActs s₀ 1 ∧
      ¬p.IsPartialAction s₀ := by
  set E := p.autonomousRate 1 * p.twoPersonPeriod + p.twoPersonPhase p.twoPersonCriticalTime 0
  set x₂₀ := Real.tanh (Real.artanh p.τ - E / 2)
  let s₀ : TPBState 2 :=
    { x := ![0, x₂₀]
      hx_gt := fun i ↦ by
        fin_cases i
        · simp
        · exact Real.neg_one_lt_tanh _
      hx_lt := fun i ↦ by
        fin_cases i
        · simp
        · exact Real.tanh_lt_one _
      y := ![0, 0]
      hy_nonneg := fun i ↦ by fin_cases i <;> simp
      hy_le_one := fun i ↦ by fin_cases i <;> simp }
  have h₃ : s₀.x 0 = 0 ∧ s₀.y 0 = 0 ∧ s₀.y 1 = 0 := by simp [s₀]
  have hτ_mem : p.τ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [p.hτ_pos], p.hτ_lt_one⟩
  have h₄ : s₀.x 1 < p.τ := by
    simp only [s₀, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hlt := Real.tanh_strictMono (by linarith : Real.artanh p.τ - E / 2 < Real.artanh p.τ)
    rwa [Real.tanh_artanh hτ_mem] at hlt
  obtain ⟨_, _, _, ht1, hx0_1, hy0_1, hy1_1, hx1_1, _⟩ :=
    p.twoPerson_first_period_step s₀ hσC hμC h₁ (le_of_lt h₂_neg) h₃ h₄
  have hT_pos : 0 < p.twoPersonPeriod := p.twoPersonPeriod_pos hσC hμC h₁
  obtain ⟨htc_pos, _, _⟩ := p.twoPersonCriticalTime_spec hr h₂_neg h₂_pos_nudge
  have htc_lt_T : p.twoPersonCriticalTime < p.twoPersonPeriod :=
    p.twoPersonCriticalTime_lt_period_of_invariant_nonpos hr hσC hμC h₁ h₂_neg h₂_pos_nudge hM
  set s₁ := (p.eventStep s₀ 1).2
  have hx1_tc_gt : p.τ < p.freeFlowX s₁ p.twoPersonCriticalTime 1 := by
    rw [p.twoPerson_explicitSolution hr s₁ hy0_1 p.twoPersonCriticalTime, hx1_1]
    simp only [s₀, Matrix.cons_val_one, Matrix.cons_val_fin_one, twoPersonStepFun_def,
      twoPersonPhase_def, twoPersonD_def, Real.artanh_tanh]
    have harg_eq : p.autonomousRate 1 * p.twoPersonCriticalTime +
        p.twoPersonB * Real.exp (-p.r * p.twoPersonCriticalTime) +
        p.twoPersonC * Real.exp (-2 * p.r * p.twoPersonCriticalTime) +
        (p.autonomousRate 1 * p.twoPersonPeriod + Real.artanh x₂₀ -
          p.twoPersonB - p.twoPersonC) = Real.artanh p.τ + E / 2 := by
      dsimp only [x₂₀, E]
      simp only [twoPersonPhase_def, twoPersonD_def]
      rw [Real.artanh_tanh, Real.artanh_zero]; ring
    rw [harg_eq]
    have hlt := Real.tanh_strictMono (by linarith : Real.artanh p.τ < Real.artanh p.τ + E / 2)
    rwa [Real.tanh_artanh hτ_mem] at hlt
  have hspec := p.nextStepDelta_spec (p.eventStep_state_lt_τ s₀ 1)
  have hδ_lt_T : p.nextStepDelta s₁ < p.twoPersonPeriod := by
    by_contra hge; push Not at hge
    have hlt := hspec.1 p.twoPersonCriticalTime (le_of_lt htc_pos)
      (lt_of_lt_of_le htc_lt_T hge) 1
    linarith
  have hact1 : p.ActsAtStep s₀ 1 1 := by
    rcases hspec.2 with ⟨j, hj⟩ | ⟨_, hnever⟩
    · fin_cases j
      · have hγ0 : p.perceivedControl s₁.y 0 = 0 := by rw [perceivedControl_two_zero, hy1_1]
        have hx0_δ : p.freeFlowX s₁ (p.nextStepDelta s₁) 0 < p.τ := by
          rw [p.freeFlowX_of_perceivedControl_zero s₁ 0 hγ0, hx0_1, Real.artanh_zero, add_zero]
          have hA0 : 0 < p.autonomousRate 0 := (p.autonomousRate_pos_iff_of_pos 0 hσC hμC).mpr h₁
          have harg : p.autonomousRate 0 * p.nextStepDelta s₁ < Real.artanh p.τ := by
            have hT_def : p.twoPersonPeriod = Real.artanh p.τ / p.autonomousRate 0 := by
              simp [twoPersonPeriod_def, autonomousPeriod_def, Real.artanh_zero]
            rw [hT_def, lt_div_iff₀ hA0] at hδ_lt_T
            linarith
          have hlt := Real.tanh_strictMono harg
          rwa [Real.tanh_artanh hτ_mem] at hlt
        exact absurd hj (not_le.mpr hx0_δ)
      · exact hj
    · exact absurd hx1_tc_gt (not_lt.mpr (le_of_lt (hnever 1 p.twoPersonCriticalTime
        (le_of_lt htc_pos))))
  exact ⟨s₀, h₃, h₄, hact1, fun hnever ↦ hnever 1 hact1,
    p.not_isPartialAction_of_actsAtStep hσC hμC h₁ hact1⟩

end TPBParams

private lemma exp_one_bounds : 9 / 4 ≤ Real.exp 1 ∧ Real.exp 1 ≤ 256 / 81 := by
  constructor
  · have h := Real.add_one_le_exp (1 / 2 : ℝ)
    have h2 : Real.exp (1 : ℝ) = (Real.exp (1 / 2)) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    nlinarith [Real.exp_pos (1 / 2)]
  · have h := Real.add_one_le_exp (-(1 / 4 : ℝ))
    have h4 : Real.exp 1 = (Real.exp (1 / 4)) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hinv : Real.exp (-(1 / 4 : ℝ)) = (Real.exp (1 / 4))⁻¹ := Real.exp_neg _
    rw [hinv] at h
    have hpos : 0 < Real.exp (1 / 4) := Real.exp_pos _
    have hle : Real.exp (1 / 4) ≤ 4 / 3 := by
      rw [le_inv_comm₀ (by norm_num) hpos] at h
      linarith
    rw [h4]
    calc (Real.exp (1 / 4)) ^ 4 ≤ (4 / 3 : ℝ) ^ 4 := by gcongr
      _ = 256 / 81 := by norm_num

private lemma log_two_bounds : 2 / 3 < Real.log 2 ∧ Real.log 2 < 1 := by
  obtain ⟨hexp1_ge, _⟩ := exp_one_bounds
  have h2_pos : (0 : ℝ) < 2 := by norm_num
  constructor
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 3), mul_comm]
    have hpow : 3 * Real.log 2 = Real.log ((2 : ℝ) ^ (3 : ℕ)) := by
      rw [Real.log_pow]; norm_num
    rw [hpow, Real.lt_log_iff_exp_lt (by positivity)]
    have h := Real.add_one_le_exp (-(1 / 20 : ℝ))
    have h40 : Real.exp (2 : ℝ) = (Real.exp (1 / 20)) ^ 40 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hinv : Real.exp (-(1 / 20 : ℝ)) = (Real.exp (1 / 20))⁻¹ := Real.exp_neg _
    rw [hinv] at h
    have hpos : 0 < Real.exp (1 / 20) := Real.exp_pos _
    have hle : Real.exp (1 / 20) ≤ 20 / 19 := by
      rw [le_inv_comm₀ (by norm_num) hpos] at h
      linarith
    have hpow40 : (Real.exp (1 / 20)) ^ 40 ≤ (20 / 19 : ℝ) ^ 40 := by gcongr
    rw [h40]
    linarith [show (20 / 19 : ℝ) ^ 40 < 2 ^ 3 by norm_num]
  · rw [Real.log_lt_iff_lt_exp h2_pos]
    linarith

private lemma log_four_thirds_lt_half : Real.log (4 / 3) < 1 / 2 := by
  have h := Real.add_one_le_exp (1 / 2 : ℝ)
  have h2 : Real.exp (1 : ℝ) = (Real.exp (1 / 2)) ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hlt : 2 * Real.log (4 / 3) < 1 := by
    have hpow : 2 * Real.log (4 / 3) = Real.log ((4 / 3 : ℝ) ^ (2 : ℕ)) := by
      rw [Real.log_pow]; norm_num
    rw [hpow, Real.log_lt_iff_lt_exp (by positivity), h2]
    nlinarith [Real.exp_pos (1 / 2)]
  linarith

private lemma artanh_half_bounds : 0 < Real.artanh (1 / 2) ∧ Real.artanh (1 / 2) < 1 := by
  obtain ⟨hexp1_ge, _⟩ := exp_one_bounds
  have hhalf_mem : (1 / 2 : ℝ) ∈ Icc (-1) 1 := ⟨by norm_num, by norm_num⟩
  constructor
  · rw [Real.artanh_eq_half_log hhalf_mem]
    have hlog_pos : 0 < Real.log ((1 + 1 / 2 : ℝ) / (1 - 1 / 2)) := Real.log_pos (by norm_num)
    positivity
  · rw [Real.artanh_eq_half_log hhalf_mem]
    have hnum : (1 + (1 / 2 : ℝ)) / (1 - 1 / 2) = 3 := by norm_num
    rw [hnum]
    have hlog3_lt : Real.log 3 < 2 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have hexp2 : Real.exp (2 : ℝ) = (Real.exp 1) ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hexp2]
      nlinarith
    linarith

private noncomputable def errataAlpha1 (μS : ℝ) : ℝ :=
  (μS + Real.artanh (1 / 2) / ((1 / 100) * ((1 / 2) * Real.log 2))) / 1000

private lemma errataAlpha1_mem_Ioo {μS : ℝ} (hμS₀ : 0 ≤ μS) (hμS₁ : μS ≤ 1) :
    -1 < errataAlpha1 μS ∧ errataAlpha1 μS < 1 := by
  obtain ⟨hlog2_gt, _⟩ := log_two_bounds
  obtain ⟨hart_pos, hart_lt_one⟩ := artanh_half_bounds
  unfold errataAlpha1
  have hpos : 0 < (μS + Real.artanh (1 / 2) / ((1 / 100) * ((1 / 2) * Real.log 2))) / 1000 := by
    positivity
  refine ⟨by linarith, ?_⟩
  have hden_gt : (1 / 300 : ℝ) < (1 / 100) * ((1 / 2) * Real.log 2) := by linarith
  have hdiv_lt : Real.artanh (1 / 2) / ((1 / 100) * ((1 / 2) * Real.log 2)) < 300 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  linarith

private noncomputable def mkErrataParams (μS α₁ : ℝ)
    (hμS₀ : 0 ≤ μS) (hμS₁ : μS ≤ 1) (hα₁_gt : -1 < α₁) (hα₁_lt : α₁ < 1) : TPBParams 2 where
  σA := 1000
  hσA := by norm_num
  σS := 1
  hσS := by norm_num
  σC := 1
  hσC := by norm_num
  r := 2
  hr := by norm_num
  μS := μS
  hμS_nonneg := hμS₀
  hμS_le_one := hμS₁
  μC := 1 / 100
  hμC := by norm_num
  τ := 1 / 2
  hτ_pos := by norm_num
  hτ_lt_one := by norm_num
  α := ![α₁, 0]
  hα_gt := fun i ↦ by fin_cases i <;> simp [hα₁_gt]
  hα_lt := fun i ↦ by fin_cases i <;> simp [hα₁_lt]

private lemma mkErrataParams_period {μS : ℝ} (hμS₀ : 0 ≤ μS) (hμS₁ : μS ≤ 1) :
    (mkErrataParams μS (errataAlpha1 μS) hμS₀ hμS₁
      (errataAlpha1_mem_Ioo hμS₀ hμS₁).1 (errataAlpha1_mem_Ioo hμS₀ hμS₁).2).twoPersonPeriod =
      (1 / 2) * Real.log 2 := by
  obtain ⟨hlog2_gt, _⟩ := log_two_bounds
  obtain ⟨hart_pos, _⟩ := artanh_half_bounds
  simp only [TPBParams.twoPersonPeriod_def, TPBParams.autonomousPeriod_def,
    TPBParams.autonomousRate_def, mkErrataParams, errataAlpha1, Matrix.cons_val_zero,
    Real.artanh_zero, sub_zero]
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (by linarith)
  have hart_ne : Real.artanh (1 / 2) ≠ 0 := ne_of_gt hart_pos
  field_simp [hlog2_ne, hart_ne]
  have hden : μS * Real.log 2 + 2 * Real.artanh (1 / 2) * 100 - μS * Real.log 2 =
      2 * Real.artanh (1 / 2) * 100 := by ring
  rw [hden, div_self (by positivity)]

private lemma mkErrataParams_invariant {μS : ℝ} (hμS₀ : 0 ≤ μS) (hμS₁ : μS ≤ 1) :
    (mkErrataParams μS (errataAlpha1 μS) hμS₀ hμS₁
      (errataAlpha1_mem_Ioo hμS₀ hμS₁).1 (errataAlpha1_mem_Ioo hμS₀ hμS₁).2).twoPersonInvariant =
      (-μS / 100) * ((1 / 2) * Real.log 2) + (μS - 1 / 100) * (-(1 / 4)) +
        (-(1 / 4)) * (-(3 / 4)) := by
  rw [TPBParams.twoPersonInvariant_def, mkErrataParams_period hμS₀ hμS₁]
  simp only [TPBParams.autonomousRate_def, TPBParams.twoPersonB_def, TPBParams.twoPersonC_def,
    mkErrataParams, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hexp1 : Real.exp (-2 * ((1 / 2) * Real.log 2)) = 1 / 2 := by
    have : -2 * ((1 / 2) * Real.log 2) = -Real.log 2 := by ring
    rw [this, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hexp2 : Real.exp (-2 * 2 * ((1 / 2) * Real.log 2)) = 1 / 4 := by
    have : -2 * 2 * ((1 / 2) * Real.log 2) = -((2 : ℕ) * Real.log 2) := by push_cast; ring
    rw [this, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    norm_num
  rw [hexp1, hexp2]
  ring

private lemma strictNegCounterexampleWitness :
    ∃ (p : TPBParams 2) (s₀ : TPBState 2),
      0 < p.r ∧ 0 < p.σA ∧ 0 < p.σS ∧ 0 < p.σC ∧ 0 < p.μS ∧ p.μS < 1 ∧ 0 < p.μC ∧
      0 < p.σA * p.α 0 - p.σS * p.μS ∧
      p.σA * p.α 1 - p.σS * p.μS < 0 ∧
      (s₀.x 0 = 0 ∧ s₀.y 0 = 0 ∧ s₀.y 1 = 0) ∧
      s₀.x 1 < p.τ ∧
      p.twoPersonInvariant < 0 ∧
      p.ActsAtStep s₀ 1 1 ∧
      ¬p.NeverActs s₀ 1 ∧
      ¬p.IsPartialAction s₀ := by
  have hμ0 : (0 : ℝ) ≤ 3 / 4 := by norm_num
  have hμ1 : (3 / 4 : ℝ) ≤ 1 := by norm_num
  let p := mkErrataParams (3 / 4) (errataAlpha1 (3 / 4)) hμ0 hμ1
    (errataAlpha1_mem_Ioo hμ0 hμ1).1 (errataAlpha1_mem_Ioo hμ0 hμ1).2
  have hr : 0 < p.r := by simp only [p, mkErrataParams]; norm_num
  have hσA : 0 < p.σA := by simp only [p, mkErrataParams]; norm_num
  have hσS : 0 < p.σS := by simp only [p, mkErrataParams]; norm_num
  have hσC : 0 < p.σC := by simp only [p, mkErrataParams]; norm_num
  have hμS_pos : 0 < p.μS := by simp only [p, mkErrataParams]; norm_num
  have hμS_lt : p.μS < 1 := by simp only [p, mkErrataParams]; norm_num
  have hμC : 0 < p.μC := by simp only [p, mkErrataParams]; norm_num
  obtain ⟨hlog2_gt, _⟩ := log_two_bounds
  obtain ⟨hart_pos, _⟩ := artanh_half_bounds
  have h₁ : 0 < p.σA * p.α 0 - p.σS * p.μS := by
    simp only [p, mkErrataParams, errataAlpha1, Matrix.cons_val_zero]
    have hdiv_pos : 0 < Real.artanh (1 / 2) / ((1 / 100) * ((1 / 2) * Real.log 2)) :=
      div_pos hart_pos (by linarith)
    linarith
  have h₂_neg : p.σA * p.α 1 - p.σS * p.μS < 0 := by
    simp only [p, mkErrataParams, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have h₂_pos_nudge : 0 < p.σA * p.α 1 + p.σS * (1 - p.μS) := by
    simp only [p, mkErrataParams, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hM_lt : p.twoPersonInvariant < 0 := by
    rw [mkErrataParams_invariant hμ0 hμ1]
    linarith
  have hexcess : 0 < p.autonomousRate 1 * p.twoPersonPeriod +
      p.twoPersonPhase p.twoPersonCriticalTime 0 := by
    rw [mkErrataParams_period hμ0 hμ1]
    have htc_eq : p.twoPersonCriticalTime = (1 / 2) * Real.log (4 / 3) := by
      simp only [TPBParams.twoPersonCriticalTime_def, p, mkErrataParams, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have harg : (3 / 4 : ℝ) - 1000 * 0 / 1 = (4 / 3 : ℝ)⁻¹ := by norm_num
      rw [harg, Real.log_inv]
      ring
    rw [htc_eq]
    have hexp1 : Real.exp (-2 * ((1 / 2) * Real.log (4 / 3))) = 3 / 4 := by
      have : -2 * ((1 / 2) * Real.log (4 / 3)) = -Real.log (4 / 3) := by ring
      rw [this, Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
    have hexp2 : Real.exp (-2 * 2 * ((1 / 2) * Real.log (4 / 3))) = 9 / 16 := by
      have : -2 * 2 * ((1 / 2) * Real.log (4 / 3)) = -((2 : ℕ) * Real.log (4 / 3)) := by
        push_cast; ring
      rw [this, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
      norm_num
    simp only [TPBParams.autonomousRate_def, TPBParams.twoPersonPhase_def,
      TPBParams.twoPersonB_def, TPBParams.twoPersonC_def, TPBParams.twoPersonD_def, p,
      mkErrataParams, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.artanh_zero]
    rw [hexp1, hexp2]
    have hlog43_lt := log_four_thirds_lt_half
    linarith
  obtain ⟨s₀, h₃, h₄, hact1, hnot, hnot_part⟩ :=
    p.exists_counterexample_corollaries5_6_of_phase_excess hr hσC hμC h₁ h₂_neg h₂_pos_nudge
      (le_of_lt hM_lt) hexcess
  exact ⟨p, s₀, hr, hσA, hσS, hσC, hμS_pos, hμS_lt, hμC,
    h₁, h₂_neg, h₃, h₄, hM_lt, hact1, hnot, hnot_part⟩

private lemma zeroInvariantCounterexampleWitness :
    ∃ (p : TPBParams 2) (s₀ : TPBState 2),
      0 < p.r ∧ 0 < p.σA ∧ 0 < p.σS ∧ 0 < p.σC ∧ 0 < p.μS ∧ p.μS < 1 ∧ 0 < p.μC ∧
      0 < p.σA * p.α 0 - p.σS * p.μS ∧
      p.σA * p.α 1 - p.σS * p.μS < 0 ∧
      (s₀.x 0 = 0 ∧ s₀.y 0 = 0 ∧ s₀.y 1 = 0) ∧
      s₀.x 1 < p.τ ∧
      p.twoPersonInvariant = 0 ∧
      p.ActsAtStep s₀ 1 1 ∧
      ¬p.NeverActs s₀ 1 ∧
      ¬p.IsPartialAction s₀ := by
  let g : ℝ → ℝ := fun μS ↦
    (-μS / 100) * ((1 / 2) * Real.log 2) + (μS - 1 / 100) * (-(1 / 4)) + 3 / 16
  obtain ⟨hlog2_gt, hlog2_lt⟩ := log_two_bounds
  have hg_cont : Continuous g := by unfold g; fun_prop
  have hg_neg : g (3 / 4) ≤ 0 := by dsimp only [g]; linarith
  have hg_pos : 0 ≤ g (1 / 2) := by dsimp only [g]; linarith
  obtain ⟨μS, hμS_mem, hμS_root⟩ :=
    intermediate_value_Icc' (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4) hg_cont.continuousOn
      ⟨hg_neg, hg_pos⟩
  have hμS₀ : 0 ≤ μS := by linarith [hμS_mem.1]
  have hμS₁ : μS ≤ 1 := by linarith [hμS_mem.2]
  let p := mkErrataParams μS (errataAlpha1 μS) hμS₀ hμS₁
    (errataAlpha1_mem_Ioo hμS₀ hμS₁).1 (errataAlpha1_mem_Ioo hμS₀ hμS₁).2
  have hr : 0 < p.r := by simp only [p, mkErrataParams]; norm_num
  have hσA : 0 < p.σA := by simp only [p, mkErrataParams]; norm_num
  have hσS : 0 < p.σS := by simp only [p, mkErrataParams]; norm_num
  have hσC : 0 < p.σC := by simp only [p, mkErrataParams]; norm_num
  have hμS_pos : 0 < p.μS := by
    simp only [p, mkErrataParams]
    linarith [hμS_mem.1]
  have hμS_lt : p.μS < 1 := by
    simp only [p, mkErrataParams]
    linarith [hμS_mem.2]
  have hμC : 0 < p.μC := by simp only [p, mkErrataParams]; norm_num
  obtain ⟨hart_pos, _⟩ := artanh_half_bounds
  have h₁ : 0 < p.σA * p.α 0 - p.σS * p.μS := by
    simp only [p, mkErrataParams, errataAlpha1, Matrix.cons_val_zero]
    have hdiv_pos : 0 < Real.artanh (1 / 2) / ((1 / 100) * ((1 / 2) * Real.log 2)) :=
      div_pos hart_pos (by linarith)
    linarith
  have h₂_neg : p.σA * p.α 1 - p.σS * p.μS < 0 := by
    simp only [p, mkErrataParams, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith [hμS_mem.1]
  have h₂_pos_nudge : 0 < p.σA * p.α 1 + p.σS * (1 - p.μS) := by
    simp only [p, mkErrataParams, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith [hμS_mem.2]
  have hM_eq : p.twoPersonInvariant = 0 := by
    rw [mkErrataParams_invariant hμS₀ hμS₁]
    dsimp only [g] at hμS_root
    linarith
  have hexcess : 0 < p.autonomousRate 1 * p.twoPersonPeriod +
      p.twoPersonPhase p.twoPersonCriticalTime 0 := by
    rw [mkErrataParams_period hμS₀ hμS₁]
    obtain ⟨_, _, hmax⟩ := p.twoPersonCriticalTime_spec hr h₂_neg h₂_pos_nudge
    have hopt := hmax 0 ((1 / 2) * Real.log (4 / 3))
      (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
    simp only [TPBParams.twoPersonStepFun_def, TPBParams.twoPersonPhase_def,
      TPBParams.twoPersonD_def, Real.artanh_zero] at hopt
    have hphase_ge : p.twoPersonPhase ((1 / 2) * Real.log (4 / 3)) 0 ≤
        p.twoPersonPhase p.twoPersonCriticalTime 0 := by
      by_contra hlt; push Not at hlt
      have h1 := Real.tanh_strictMono hlt
      simp only [TPBParams.twoPersonPhase_def, TPBParams.twoPersonD_def, Real.artanh_zero] at h1
      linarith
    have hexp1 : Real.exp (-2 * ((1 / 2) * Real.log (4 / 3))) = 3 / 4 := by
      have : -2 * ((1 / 2) * Real.log (4 / 3)) = -Real.log (4 / 3) := by ring
      rw [this, Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
    have hexp2 : Real.exp (-2 * 2 * ((1 / 2) * Real.log (4 / 3))) = 9 / 16 := by
      have : -2 * 2 * ((1 / 2) * Real.log (4 / 3)) = -((2 : ℕ) * Real.log (4 / 3)) := by
        push_cast; ring
      rw [this, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
      norm_num
    have hlog43_lt := log_four_thirds_lt_half
    have heval : p.autonomousRate 1 * ((1 / 2) * Real.log 2) +
        p.twoPersonPhase ((1 / 2) * Real.log (4 / 3)) 0 =
        (-μS / 100) * ((1 / 2) * Real.log 2) + (-μS / 100) * ((1 / 2) * Real.log (4 / 3)) +
          (μS - 1 / 100) * (-(1 / 8)) + 7 / 64 := by
      simp only [TPBParams.autonomousRate_def, TPBParams.twoPersonPhase_def,
        TPBParams.twoPersonB_def, TPBParams.twoPersonC_def, TPBParams.twoPersonD_def, p,
        mkErrataParams, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.artanh_zero]
      rw [hexp1, hexp2]
      ring
    nlinarith [hμS_mem.1, hμS_mem.2]
  obtain ⟨s₀, h₃, h₄, hact1, hnot, hnot_part⟩ :=
    p.exists_counterexample_corollaries5_6_of_phase_excess hr hσC hμC h₁ h₂_neg h₂_pos_nudge
      (le_of_eq hM_eq) hexcess
  exact ⟨p, s₀, hr, hσA, hσS, hσC, hμS_pos, hμS_lt, hμC,
    h₁, h₂_neg, h₃, h₄, hM_eq, hact1, hnot, hnot_part⟩

/-- **Section 3.3 Counterexample (strict inequality case $M < 0$)**: explicit valid parameters and
initial state satisfying $(h_1)$–$(h_4)$ and $M < 0$ for which individual 2 acts at step 1,
refuting Section 3.3 Corollaries 5 and 6 (`Cor: partialAction1` and `Cor:PartialActionFull`). -/
theorem exists_counterexample_corollaries5_6_strict_neg_invariant :
    ∃ (p : TPBParams 2) (s₀ : TPBState 2),
      0 < p.σA * p.α 0 - p.σS * p.μS ∧
      p.σA * p.α 1 - p.σS * p.μS < 0 ∧
      (s₀.x 0 = 0 ∧ s₀.y 0 = 0 ∧ s₀.y 1 = 0) ∧
      s₀.x 1 < p.τ ∧
      p.twoPersonInvariant < 0 ∧
      p.ActsAtStep s₀ 1 1 ∧
      ¬p.NeverActs s₀ 1 ∧
      ¬p.IsPartialAction s₀ := by
  obtain ⟨p, s₀, _, _, _, _, _, _, _, h₁, h₂_neg, h₃, h₄, hM_lt, hact1, hnot, hnot_part⟩ :=
    strictNegCounterexampleWitness
  exact ⟨p, s₀, h₁, h₂_neg, h₃, h₄, hM_lt, hact1, hnot, hnot_part⟩

/-- **Section 3.3 Counterexample (equality case $M = 0$)**: explicit valid parameters and initial
state satisfying $(h_1)$–$(h_4)$ and $M = 0$ for which individual 2 acts at step 1, refuting
Section 3.3 Corollaries 5 and 6 (`Cor: partialAction1` and `Cor:PartialActionFull`). -/
theorem exists_counterexample_corollaries5_6_zero_invariant :
    ∃ (p : TPBParams 2) (s₀ : TPBState 2),
      0 < p.σA * p.α 0 - p.σS * p.μS ∧
      p.σA * p.α 1 - p.σS * p.μS < 0 ∧
      (s₀.x 0 = 0 ∧ s₀.y 0 = 0 ∧ s₀.y 1 = 0) ∧
      s₀.x 1 < p.τ ∧
      p.twoPersonInvariant = 0 ∧
      p.ActsAtStep s₀ 1 1 ∧
      ¬p.NeverActs s₀ 1 ∧
      ¬p.IsPartialAction s₀ := by
  obtain ⟨p, s₀, _, _, _, _, _, _, _, h₁, h₂_neg, h₃, h₄, hM_eq, hact1, hnot, hnot_part⟩ :=
    zeroInvariantCounterexampleWitness
  exact ⟨p, s₀, h₁, h₂_neg, h₃, h₄, hM_eq, hact1, hnot, hnot_part⟩

/-- **Section 3.3 Counterexample (disproof of Corollary 5, `Cor: partialAction1`)**: the
universal implication from $(h_1)$–$(h_4)$, strict parameter positivity, and $M = 0$ to
`p.NeverActs s₀ 1` is false under standard Lean axioms. -/
theorem corollary5_disproof :
    (∀ (p : TPBParams 2) (s₀ : TPBState 2),
      0 < p.r → 0 < p.σA → 0 < p.σS → 0 < p.σC → 0 < p.μS → p.μS < 1 → 0 < p.μC →
      0 < p.σA * p.α 0 - p.σS * p.μS → p.σA * p.α 1 - p.σS * p.μS < 0 →
      (s₀.x 0 = 0 ∧ s₀.y 0 = 0 ∧ s₀.y 1 = 0) → s₀.x 1 < p.τ →
      p.twoPersonInvariant = 0 → p.NeverActs s₀ 1) → False := by
  intro hclaim
  obtain ⟨p, s₀, hr, hσA, hσS, hσC, hμS_pos, hμS_lt, hμC, h₁, h₂_neg, h₃, h₄, hM_eq, _, hnot, _⟩ :=
    zeroInvariantCounterexampleWitness
  exact hnot (hclaim p s₀ hr hσA hσS hσC hμS_pos hμS_lt hμC h₁ h₂_neg h₃ h₄ hM_eq)

/-- **Section 3.3 Counterexample (disproof of Corollary 6, `Cor:PartialActionFull`)**: the
universal equivalence `p.IsPartialAction s₀ ↔ p.twoPersonInvariant ≤ 0` under $(h_1)$–$(h_4)$
and strict parameter positivity is false under standard Lean axioms. -/
theorem corollary6_disproof :
    (∀ (p : TPBParams 2) (s₀ : TPBState 2),
      0 < p.r → 0 < p.σA → 0 < p.σS → 0 < p.σC → 0 < p.μS → p.μS < 1 → 0 < p.μC →
      0 < p.σA * p.α 0 - p.σS * p.μS → p.σA * p.α 1 - p.σS * p.μS < 0 →
      (s₀.x 0 = 0 ∧ s₀.y 0 = 0 ∧ s₀.y 1 = 0) → s₀.x 1 < p.τ →
      (p.IsPartialAction s₀ ↔ p.twoPersonInvariant ≤ 0)) → False := by
  intro hclaim
  obtain ⟨p, s₀, hr, hσA, hσS, hσC, hμS_pos, hμS_lt, hμC, h₁, h₂_neg, h₃, h₄, hM_lt, _, _,
    hnot_part⟩ := strictNegCounterexampleWitness
  exact hnot_part
    ((hclaim p s₀ hr hσA hσS hσC hμS_pos hμS_lt hμC h₁ h₂_neg h₃ h₄).mpr (le_of_lt hM_lt))

/-- **Section 3.3 Counterexample (derivative comparison counterexample)**: in the proofs of
Corollaries 5 and 6 (`TPBModelExtension.tex`, lines 428 and 467), $\dot{x}_2(T + t) > \dot{x}_2(t)$
can fail on $t \in (0, T)$ because $1 - x_2^2$ shrinks near $1$: at $t = \frac{1}{2}\ln 2$,
$x_2(t) = 0$, and $x_2(T + t) = 9/10$, we have $\dot{x}_2(T + t) < \dot{x}_2(t)$. -/
theorem derivative_comparison_counterexample :
    ∃ p : TPBParams 2,
      p.intentionDrift ![0, 9 / 10] ![Real.exp (-2 * ((1 / 2) * Real.log 2)), 0] 1 <
        p.intentionDrift ![0, 0] ![0, 0] 1 := by
  have hμ0 : (0 : ℝ) ≤ 3 / 4 := by norm_num
  have hμ1 : (3 / 4 : ℝ) ≤ 1 := by norm_num
  refine ⟨mkErrataParams (3 / 4) (errataAlpha1 (3 / 4)) hμ0 hμ1
    (errataAlpha1_mem_Ioo hμ0 hμ1).1 (errataAlpha1_mem_Ioo hμ0 hμ1).2, ?_⟩
  simp only [TPBParams.intentionDrift_def, TPBParams.perceivedControl_two_one, mkErrataParams,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hexp : Real.exp (-2 * ((1 / 2) * Real.log 2)) = 1 / 2 := by
    have : -2 * ((1 / 2) * Real.log 2) = -Real.log 2 := by ring
    rw [this, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  rw [hexp]
  norm_num

private lemma strictAntiOn_mul_exp :
    StrictAntiOn (fun w : ℝ ↦ w * Real.exp w) (Iic (-1)) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic (-1))
    (continuous_id.mul Real.continuous_exp).continuousOn fun w hw ↦ ?_
  rw [interior_Iic] at hw
  have hd : HasDerivAt (fun t : ℝ ↦ t * Real.exp t) (1 * Real.exp w + w * Real.exp w) w :=
    (hasDerivAt_id w).mul (Real.hasDerivAt_exp w)
  have hfac : 1 * Real.exp w + w * Real.exp w = (w + 1) * Real.exp w := by ring
  rw [hd.deriv, hfac]
  exact mul_neg_of_neg_of_pos (by linarith [mem_Iio.mp hw]) (Real.exp_pos w)

private lemma strictMonoOn_mul_exp :
    StrictMonoOn (fun w : ℝ ↦ w * Real.exp w) (Ici (-1)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici (-1))
    (continuous_id.mul Real.continuous_exp).continuousOn fun w hw ↦ ?_
  rw [interior_Ici] at hw
  have hd : HasDerivAt (fun t : ℝ ↦ t * Real.exp t) (1 * Real.exp w + w * Real.exp w) w :=
    (hasDerivAt_id w).mul (Real.hasDerivAt_exp w)
  have hfac : 1 * Real.exp w + w * Real.exp w = (w + 1) * Real.exp w := by ring
  rw [hd.deriv, hfac]
  exact mul_pos (by linarith [mem_Ioi.mp hw]) (Real.exp_pos w)

private lemma neg_exp_neg_one_lt_mul_exp {κ : ℝ} (hκ : κ < -1) :
    -Real.exp (-1) < κ * Real.exp κ := by
  have hy : 0 < -1 - κ := by linarith
  have hlt := Real.add_one_lt_exp hy.ne'
  have h1 : -κ < Real.exp (-1) * Real.exp (-κ) := by
    have hsplit : (-1 : ℝ) - κ = -1 + -κ := by ring
    rw [hsplit, Real.exp_add] at hlt
    linarith
  have hmul := mul_lt_mul_of_pos_right h1 (Real.exp_pos κ)
  have hcancel : Real.exp (-κ) * Real.exp κ = 1 := by
    rw [← Real.exp_add]; simp
  rw [mul_assoc, hcancel, mul_one] at hmul
  linarith

private lemma lambertW_mul_exp_bounds {κ : ℝ} (hκ : κ < -1) :
    -1 < Real.lambertW (κ * Real.exp κ) ∧ Real.lambertW (κ * Real.exp κ) < 0 := by
  have hlow := neg_exp_neg_one_lt_mul_exp hκ
  have hneg : κ * Real.exp κ < 0 := mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos κ)
  have hzero_mem : (0 : ℝ) ∈ Ici (-Real.exp (-1)) :=
    show -Real.exp (-1) ≤ 0 by linarith [Real.exp_pos (-1)]
  refine ⟨Real.lambertW_neg_one_lt hlow, ?_⟩
  rw [← Real.lambertW_zero]
  exact Real.lambertW_strictMonoOn hlow.le hzero_mem hneg

namespace TPBParams

/-- Characterization of $B = 0$ in Proposition 9 (`TPBModelExtension.tex:667`) and Appendix D
(`app:lambert`, `TPBModelExtension.tex:809`). -/
lemma twoPersonB_eq_zero_iff (p : TPBParams 2) (hr : 0 < p.r)
    (hσA : 0 < p.σA) (hσC : 0 < p.σC) :
    p.twoPersonB = 0 ↔ p.α 1 = p.σS * (p.μS - p.μC) / p.σA := by
  rw [twoPersonB_def]
  have hr_ne : p.r ≠ 0 := ne_of_gt hr
  have hσC_ne : p.σC ≠ 0 := ne_of_gt hσC
  have hσA_ne : p.σA ≠ 0 := ne_of_gt hσA
  constructor
  · intro hB
    have h1 : (p.σA * p.α 1 - p.σS * p.μS) * p.σC + p.σS * p.σC * p.μC = 0 := by
      field_simp [hr_ne] at hB; linarith
    have h2 : p.σA * p.α 1 = p.σS * (p.μS - p.μC) := by
      have : ((p.σA * p.α 1 - p.σS * p.μS) + p.σS * p.μC) * p.σC = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact absurd h hσC_ne
    rw [← h2, mul_div_cancel_left₀ _ hσA_ne]
  · intro hα
    rw [hα]
    field_simp [hr_ne, hσA_ne]
    ring

/-- **Section 4 / Appendix D Discrepancy (true $M = 0$ threshold equation when $B = 0$)**: when
$B = 0$, the exact threshold condition $M = 0$ is $A_2 T + C e^{-2rT} = C$ (with
$A_2 = -\sigma_S \sigma_C \mu_C^2$), rather than $2 A T + C e^{-4rT} = C$ as written in
Proposition 9 (`TPBModelExtension.tex:667`) and Appendix D (`app:lambert`,
`TPBModelExtension.tex:809`). -/
theorem twoPersonInvariant_eq_zero_of_twoPersonB_eq_zero (p : TPBParams 2)
    (hB : p.twoPersonB = 0) :
    p.twoPersonInvariant = 0 ↔
      p.autonomousRate 1 * p.twoPersonPeriod +
        p.twoPersonC * Real.exp (-2 * p.r * p.twoPersonPeriod) = p.twoPersonC := by
  rw [twoPersonInvariant_def, hB]
  constructor <;> intro h <;> linarith

/-- **Section 4 / Appendix D Discrepancy ($1 \le \mu_C$ no-threshold theorem for $B = 0$)**: when
$B = 0$ and $\mu_C \ge 1$ (with $r, \sigma_A, \sigma_S, \sigma_C > 0$), (a) $A_2 T + C e^{-2rT} < C$
for every $T > 0$, so no positive threshold period exists for $M = 0$; (b) whenever $(h_1)$ holds,
we have $M < 0$ and $\sigma_A \alpha_2 + \sigma_S(1 - \mu_S) = \sigma_S(1 - \mu_C) \le 0$, so
`p.IsPartialAction s₀` holds for every initial state satisfying $(h_3)$–$(h_4)$. -/
theorem no_lambert_threshold_of_one_le_μC (p : TPBParams 2)
    (hr : 0 < p.r) (hσA : 0 < p.σA) (hσS : 0 < p.σS) (hσC : 0 < p.σC)
    (hμC : 1 ≤ p.μC) (hB : p.twoPersonB = 0) :
    (∀ T : ℝ, 0 < T →
      p.autonomousRate 1 * T + p.twoPersonC * Real.exp (-2 * p.r * T) < p.twoPersonC) ∧
    (0 < p.σA * p.α 0 - p.σS * p.μS →
      p.twoPersonInvariant < 0 ∧
      ∀ s₀ : TPBState 2,
        (s₀.x 0 = 0 ∧ s₀.y 0 = 0 ∧ s₀.y 1 = 0) →
        s₀.x 1 < p.τ →
        p.IsPartialAction s₀) := by
  have hα₂ : p.α 1 = p.σS * (p.μS - p.μC) / p.σA :=
    (p.twoPersonB_eq_zero_iff hr hσA hσC).mp hB
  have hdiff : p.σA * p.α 1 - p.σS * p.μS = -(p.σS * p.μC) := by
    rw [hα₂, mul_div_cancel₀ _ (ne_of_gt hσA)]
    ring
  have hA2 : p.autonomousRate 1 = -(p.σS * p.σC * p.μC ^ 2) := by
    rw [autonomousRate_def, hdiff]
    ring
  have hpart_a : ∀ T : ℝ, 0 < T →
      p.autonomousRate 1 * T + p.twoPersonC * Real.exp (-2 * p.r * T) < p.twoPersonC := by
    intro T hT
    have hu_pos : 0 < 2 * p.r * T := by positivity
    have hexp_lt : 1 - Real.exp (-2 * p.r * T) < 2 * p.r * T := by
      have h := Real.add_one_lt_exp (neg_ne_zero.mpr hu_pos.ne')
      rw [show -(2 * p.r * T) = -2 * p.r * T by ring] at h
      linarith
    have hμ_sq : 1 ≤ p.μC ^ 2 := by nlinarith
    have hu_le : 2 * p.r * T ≤ 2 * p.r * T * p.μC ^ 2 :=
      le_mul_of_one_le_right hu_pos.le hμ_sq
    have hfac_neg : 1 - Real.exp (-2 * p.r * T) - 2 * p.r * T * p.μC ^ 2 < 0 := by linarith
    have hcoeff_pos : 0 < p.σS * p.σC / (2 * p.r) := by positivity
    have hmul_neg := mul_neg_of_pos_of_neg hcoeff_pos hfac_neg
    have hid : p.autonomousRate 1 * T + p.twoPersonC * Real.exp (-2 * p.r * T) - p.twoPersonC =
        (p.σS * p.σC / (2 * p.r)) *
          (1 - Real.exp (-2 * p.r * T) - 2 * p.r * T * p.μC ^ 2) := by
      rw [hA2, twoPersonC_def]
      field_simp [hr.ne']
      ring
    linarith
  refine ⟨hpart_a, fun h₁ ↦ ?_⟩
  have hμC_pos : 0 < p.μC := by linarith
  have hT_pos : 0 < p.twoPersonPeriod := p.twoPersonPeriod_pos hσC hμC_pos h₁
  have hM_lt : p.twoPersonInvariant < 0 := by
    rw [twoPersonInvariant_def, hB]
    have hlt := hpart_a p.twoPersonPeriod hT_pos
    linarith
  refine ⟨hM_lt, fun s₀ h₃ h₄ ↦ ?_⟩
  have h₂ : p.σA * p.α 1 - p.σS * p.μS ≤ 0 := by
    rw [hdiff]
    nlinarith
  have h₂_nudge : p.σA * p.α 1 + p.σS * (1 - p.μS) ≤ 0 := by
    have hsum : p.σA * p.α 1 + p.σS * (1 - p.μS) = p.σS * (1 - p.μC) := by
      linarith [hdiff]
    rw [hsum]
    nlinarith
  exact (p.twoPerson_partialAction_of_nonpos_nudge_rate s₀ hr hσC hμC_pos h₁ h₂ h₂_nudge h₃ h₄
    (le_of_lt hM_lt)).2

/-- **Section 4 / Appendix D Discrepancy (Lambert-$W$ period equation for $B = 0$)**: whenever
$r > 0$, $A_2 \ne 0$, and $T > 0$, $A_2 T + C e^{-2rT} = C$ holds iff
$Z = 2r(T - C/A_2) \ne -2rC/A_2$ satisfies $Z e^Z = -\frac{2rC}{A_2} e^{-2rC/A_2}$ and
$T = \frac{C}{A_2} + \frac{1}{2r} Z$. -/
theorem repaired_lambert_period_iff (p : TPBParams 2) (hr : 0 < p.r) (hσS : 0 < p.σS)
    (hA2_ne : p.autonomousRate 1 ≠ 0) (T : ℝ) (hT : 0 < T) :
    p.autonomousRate 1 * T + p.twoPersonC * Real.exp (-2 * p.r * T) = p.twoPersonC ↔
      ∃ Z : ℝ,
        Z ≠ -(2 * p.r * p.twoPersonC / p.autonomousRate 1) ∧
        Z * Real.exp Z =
          -(2 * p.r * p.twoPersonC / p.autonomousRate 1) *
            Real.exp (-(2 * p.r * p.twoPersonC / p.autonomousRate 1)) ∧
        T = p.twoPersonC / p.autonomousRate 1 + Z / (2 * p.r) := by
  have hσC_ne : p.σC ≠ 0 := by
    intro h0
    apply hA2_ne
    simp [autonomousRate_def, h0]
  have hC_ne : p.twoPersonC ≠ 0 := by
    rw [twoPersonC_def]
    have h1 : -(p.σS * p.σC) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (ne_of_gt hσS) hσC_ne)
    have h2 : 2 * p.r ≠ 0 := mul_ne_zero (by norm_num) (ne_of_gt hr)
    exact div_ne_zero h1 h2
  have hr_ne : p.r ≠ 0 := ne_of_gt hr
  constructor
  · intro heq
    refine ⟨2 * p.r * (T - p.twoPersonC / p.autonomousRate 1), ?_, ?_, ?_⟩
    · intro hZ
      have h1 : T - p.twoPersonC / p.autonomousRate 1 = -(p.twoPersonC / p.autonomousRate 1) := by
        field_simp [hr_ne, hA2_ne] at hZ ⊢; linarith
      linarith
    · have hexp_eq : Real.exp (-2 * p.r * T) = 1 - p.autonomousRate 1 * T / p.twoPersonC := by
        field_simp [hC_ne] at heq ⊢
        linarith
      have harg_split : 2 * p.r * (T - p.twoPersonC / p.autonomousRate 1) =
          -(2 * p.r * p.twoPersonC / p.autonomousRate 1) + 2 * p.r * T := by
        field_simp [hA2_ne]; ring
      rw [harg_split, Real.exp_add]
      have hfac : -(2 * p.r * p.twoPersonC / p.autonomousRate 1) + 2 * p.r * T =
          -(2 * p.r * p.twoPersonC / p.autonomousRate 1) *
            (1 - p.autonomousRate 1 * T / p.twoPersonC) := by
        field_simp [hA2_ne, hC_ne]; ring
      rw [hfac, ← hexp_eq]
      have hexp_cancel : Real.exp (-2 * p.r * T) * Real.exp (2 * p.r * T) = 1 := by
        rw [← Real.exp_add]; simp
      calc -(2 * p.r * p.twoPersonC / p.autonomousRate 1) * Real.exp (-2 * p.r * T) *
            (Real.exp (-(2 * p.r * p.twoPersonC / p.autonomousRate 1)) * Real.exp (2 * p.r * T))
          = -(2 * p.r * p.twoPersonC / p.autonomousRate 1) *
              (Real.exp (-2 * p.r * T) * Real.exp (2 * p.r * T)) *
              Real.exp (-(2 * p.r * p.twoPersonC / p.autonomousRate 1)) := by ring
        _ = -(2 * p.r * p.twoPersonC / p.autonomousRate 1) *
              Real.exp (-(2 * p.r * p.twoPersonC / p.autonomousRate 1)) := by
            rw [hexp_cancel, mul_one]
    · field_simp [hr_ne]; ring
  · rintro ⟨Z, _, hZ_eq, hT_eq⟩
    have hZ_val : Z = 2 * p.r * (T - p.twoPersonC / p.autonomousRate 1) := by
      rw [hT_eq]; field_simp [hr_ne]; ring
    rw [hZ_val] at hZ_eq
    have harg_split : 2 * p.r * (T - p.twoPersonC / p.autonomousRate 1) =
        -(2 * p.r * p.twoPersonC / p.autonomousRate 1) + 2 * p.r * T := by
      field_simp [hA2_ne]; ring
    rw [harg_split, Real.exp_add] at hZ_eq
    have hexp_pos : 0 < Real.exp (-(2 * p.r * p.twoPersonC / p.autonomousRate 1)) := Real.exp_pos _
    have hcancel : (-(2 * p.r * p.twoPersonC / p.autonomousRate 1) + 2 * p.r * T) *
        Real.exp (2 * p.r * T) = -(2 * p.r * p.twoPersonC / p.autonomousRate 1) := by
      have hmul : (-(2 * p.r * p.twoPersonC / p.autonomousRate 1) + 2 * p.r * T) *
          Real.exp (2 * p.r * T) * Real.exp (-(2 * p.r * p.twoPersonC / p.autonomousRate 1)) =
          -(2 * p.r * p.twoPersonC / p.autonomousRate 1) *
            Real.exp (-(2 * p.r * p.twoPersonC / p.autonomousRate 1)) := by
        linarith
      exact mul_right_cancel₀ (ne_of_gt hexp_pos) hmul
    have hexp_neg_mul : Real.exp (-2 * p.r * T) * Real.exp (2 * p.r * T) = 1 := by
      rw [← Real.exp_add]; simp
    have hlin : (-(2 * p.r * p.twoPersonC / p.autonomousRate 1) + 2 * p.r * T) =
        -(2 * p.r * p.twoPersonC / p.autonomousRate 1) * Real.exp (-2 * p.r * T) := by
      calc -(2 * p.r * p.twoPersonC / p.autonomousRate 1) + 2 * p.r * T
          = (-(2 * p.r * p.twoPersonC / p.autonomousRate 1) + 2 * p.r * T) *
              (Real.exp (-2 * p.r * T) * Real.exp (2 * p.r * T)) := by rw [hexp_neg_mul, mul_one]
        _ = ((-(2 * p.r * p.twoPersonC / p.autonomousRate 1) + 2 * p.r * T) *
              Real.exp (2 * p.r * T)) * Real.exp (-2 * p.r * T) := by ring
        _ = -(2 * p.r * p.twoPersonC / p.autonomousRate 1) * Real.exp (-2 * p.r * T) := by
              rw [hcancel]
    have hlin' : -p.twoPersonC + p.autonomousRate 1 * T =
        -(p.twoPersonC * Real.exp (-2 * p.r * T)) := by
      field_simp [hr_ne, hA2_ne] at hlin ⊢
      linarith
    linarith

/-- Closed-form Lambert-$W$ threshold period for $B = 0$ and $\mu_C \in (0, 1)$:
$T^* = \frac{C}{A_2} + \frac{1}{2r} W_0\!\left(-\frac{2rC}{A_2} e^{-2rC/A_2}\right)$. -/
noncomputable def repairedLambertPeriod (p : TPBParams 2) : ℝ :=
  p.twoPersonC / p.autonomousRate 1 +
    Real.lambertW (-(2 * p.r * p.twoPersonC / p.autonomousRate 1) *
      Real.exp (-(2 * p.r * p.twoPersonC / p.autonomousRate 1))) / (2 * p.r)

theorem repairedLambertPeriod_def (p : TPBParams 2) :
    p.repairedLambertPeriod =
      p.twoPersonC / p.autonomousRate 1 +
        Real.lambertW (-(2 * p.r * p.twoPersonC / p.autonomousRate 1) *
          Real.exp (-(2 * p.r * p.twoPersonC / p.autonomousRate 1))) / (2 * p.r) := rfl

/-- Repaired closed-form critical propensity $\alpha_1^*$ for $B = 0$ and $\mu_C \in (0, 1)$ in
Section 4 Proposition 9 (`TPBModelExtension.tex:667`) and Appendix D (`app:lambert`,
`TPBModelExtension.tex:809`). -/
noncomputable def repairedCriticalAlpha1 (p : TPBParams 2) : ℝ :=
  (Real.artanh p.τ + p.σS * p.μS * p.σC * p.μC * p.repairedLambertPeriod) /
    (p.σA * p.σC * p.μC * p.repairedLambertPeriod)

theorem repairedCriticalAlpha1_def (p : TPBParams 2) :
    p.repairedCriticalAlpha1 =
      (Real.artanh p.τ + p.σS * p.μS * p.σC * p.μC * p.repairedLambertPeriod) /
        (p.σA * p.σC * p.μC * p.repairedLambertPeriod) := rfl

/-- **Section 4 / Appendix D Discrepancy (uniqueness and monotonicity of the $B = 0$ Lambert-$W$
threshold period)**: when $r, \sigma_S, \sigma_C > 0$, $0 < \mu_C < 1$, and $B = 0$, the
closed-form period `p.repairedLambertPeriod` is strictly positive and is the unique positive root of
$A_2 T + C e^{-2rT} = C$, with $A_2 T + C e^{-2rT} > C$ iff $T < T^*$ and
$A_2 T + C e^{-2rT} < C$ iff $T^* < T$. -/
theorem repaired_lambert_unique_pos_period (p : TPBParams 2)
    (hr : 0 < p.r) (hσS : 0 < p.σS) (hσC : 0 < p.σC)
    (hμC_pos : 0 < p.μC) (hμC_lt : p.μC < 1) (hB : p.twoPersonB = 0) :
    0 < p.repairedLambertPeriod ∧
    ∀ T : ℝ, 0 < T →
      (p.autonomousRate 1 * T + p.twoPersonC * Real.exp (-2 * p.r * T) = p.twoPersonC ↔
        T = p.repairedLambertPeriod) ∧
      (p.twoPersonC < p.autonomousRate 1 * T + p.twoPersonC * Real.exp (-2 * p.r * T) ↔
        T < p.repairedLambertPeriod) ∧
      (p.autonomousRate 1 * T + p.twoPersonC * Real.exp (-2 * p.r * T) < p.twoPersonC ↔
        p.repairedLambertPeriod < T) := by
  have hr_ne : p.r ≠ 0 := hr.ne'
  have hσC_ne : p.σC ≠ 0 := hσC.ne'
  have hdiff : p.σA * p.α 1 - p.σS * p.μS = -(p.σS * p.μC) := by
    rw [twoPersonB_def] at hB
    have h1 : (p.σA * p.α 1 - p.σS * p.μS) * p.σC + p.σS * p.σC * p.μC = 0 := by
      field_simp [hr_ne] at hB
      linarith
    have h2 : ((p.σA * p.α 1 - p.σS * p.μS) + p.σS * p.μC) * p.σC = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h | h
    · linarith
    · exact absurd h hσC_ne
  have hA2 : p.autonomousRate 1 = -(p.σS * p.σC * p.μC ^ 2) := by
    rw [autonomousRate_def, hdiff]
    ring
  have hA2_neg : p.autonomousRate 1 < 0 := by
    rw [hA2]
    exact neg_neg_of_pos (by positivity)
  have hA2_ne : p.autonomousRate 1 ≠ 0 := hA2_neg.ne
  set κ : ℝ := -(2 * p.r * p.twoPersonC / p.autonomousRate 1)
  have hκ_eq : κ = -(1 / p.μC ^ 2) := by
    dsimp only [κ]
    rw [hA2, twoPersonC_def]
    field_simp [hr_ne, hσS.ne', hσC_ne, hμC_pos.ne']
  have hκ_lt : κ < -1 := by
    rw [hκ_eq]
    have hsq_pos : 0 < p.μC ^ 2 := sq_pos_of_pos hμC_pos
    have hsq_lt : p.μC ^ 2 < 1 := by nlinarith
    have h1_lt : 1 < 1 / p.μC ^ 2 := (one_lt_div hsq_pos).mpr hsq_lt
    linarith
  have hlow : -Real.exp (-1) < κ * Real.exp κ := neg_exp_neg_one_lt_mul_exp hκ_lt
  set W : ℝ := Real.lambertW (κ * Real.exp κ)
  have hW_gt : -1 < W := (lambertW_mul_exp_bounds hκ_lt).1
  have hW_eq : W * Real.exp W = κ * Real.exp κ := Real.lambertW_mul_exp hlow.le
  have hTstar_eq : p.repairedLambertPeriod = (W - κ) / (2 * p.r) := by
    rw [repairedLambertPeriod_def]
    have hCA2 : p.twoPersonC / p.autonomousRate 1 = -κ / (2 * p.r) := by
      dsimp only [κ]
      field_simp [hr_ne, hA2_ne]
    rw [hCA2]
    ring
  have hTstar_pos : 0 < p.repairedLambertPeriod := by
    rw [hTstar_eq]
    exact div_pos (by linarith) (by positivity)
  refine ⟨hTstar_pos, fun T hT ↦ ?_⟩
  set Z : ℝ := 2 * p.r * T + κ
  have hC_eq : p.twoPersonC = -(p.autonomousRate 1 * κ) / (2 * p.r) := by
    dsimp only [κ]
    field_simp [hr_ne, hA2_ne]
  have hden_pos : 0 < 2 * p.r * Real.exp Z := by positivity
  have hdiff_id : p.autonomousRate 1 * T + p.twoPersonC * Real.exp (-2 * p.r * T) -
      p.twoPersonC = (p.autonomousRate 1 / (2 * p.r * Real.exp Z)) *
        (Z * Real.exp Z - κ * Real.exp κ) := by
    rw [div_mul_eq_mul_div, eq_div_iff hden_pos.ne']
    have hexp_eq : Real.exp (-2 * p.r * T) * Real.exp Z = Real.exp κ := by
      dsimp only [Z]
      rw [← Real.exp_add]
      ring_nf
    calc (p.autonomousRate 1 * T + p.twoPersonC * Real.exp (-2 * p.r * T) - p.twoPersonC) *
          (2 * p.r * Real.exp Z)
        = p.autonomousRate 1 * T * (2 * p.r * Real.exp Z) -
            p.twoPersonC * (2 * p.r * Real.exp Z) +
            (p.twoPersonC * (2 * p.r)) * (Real.exp (-2 * p.r * T) * Real.exp Z) := by ring
      _ = p.autonomousRate 1 * T * (2 * p.r * Real.exp Z) -
            (-(p.autonomousRate 1 * κ) / (2 * p.r)) * (2 * p.r * Real.exp Z) +
            ((-(p.autonomousRate 1 * κ) / (2 * p.r)) * (2 * p.r)) * Real.exp κ := by
            rw [hexp_eq, hC_eq]
      _ = p.autonomousRate 1 * (Z * Real.exp Z - κ * Real.exp κ) := by
            dsimp only [Z]; field_simp [hr_ne]; ring
  have hcoeff_neg : p.autonomousRate 1 / (2 * p.r * Real.exp Z) < 0 :=
    div_neg_of_neg_of_pos hA2_neg hden_pos
  have hTW_mul : 2 * p.r * (T - p.repairedLambertPeriod) = Z - W := by
    rw [hTstar_eq]
    dsimp only [Z]
    field_simp [hr_ne]
    ring
  have h_fwd_lt : T < p.repairedLambertPeriod →
      p.twoPersonC < p.autonomousRate 1 * T + p.twoPersonC * Real.exp (-2 * p.r * T) := by
    intro hlt
    have hZ_lt_W : Z < W := by nlinarith [hTW_mul, hr]
    have hZ_gt_κ : κ < Z := by
      dsimp only [Z]
      linarith [mul_pos (by positivity : 0 < 2 * p.r) hT]
    have hW_lt_prod : Z * Real.exp Z < κ * Real.exp κ := by
      by_cases hZ_le : Z ≤ -1
      · exact strictAntiOn_mul_exp (le_of_lt hκ_lt) hZ_le hZ_gt_κ
      · push Not at hZ_le
        calc Z * Real.exp Z < W * Real.exp W :=
              strictMonoOn_mul_exp (le_of_lt hZ_le) (le_of_lt hW_gt) hZ_lt_W
          _ = κ * Real.exp κ := hW_eq
    have hpos := mul_pos_of_neg_of_neg hcoeff_neg (sub_neg.mpr hW_lt_prod)
    linarith
  have h_fwd_eq : T = p.repairedLambertPeriod →
      p.autonomousRate 1 * T + p.twoPersonC * Real.exp (-2 * p.r * T) = p.twoPersonC := by
    intro heq
    have hZ_eq_W : Z = W := by nlinarith [hTW_mul, hr]
    rw [hZ_eq_W, hW_eq, sub_self, mul_zero] at hdiff_id
    linarith
  have h_fwd_gt : p.repairedLambertPeriod < T →
      p.autonomousRate 1 * T + p.twoPersonC * Real.exp (-2 * p.r * T) < p.twoPersonC := by
    intro hgt
    have hW_lt_Z : W < Z := by nlinarith [hTW_mul, hr]
    have hZ_mem : Z ∈ Ici (-1 : ℝ) := by change (-1 : ℝ) ≤ Z; linarith
    have hW_lt_prod : κ * Real.exp κ < Z * Real.exp Z := by
      calc κ * Real.exp κ = W * Real.exp W := hW_eq.symm
        _ < Z * Real.exp Z := strictMonoOn_mul_exp (le_of_lt hW_gt) hZ_mem hW_lt_Z
    have hneg := mul_neg_of_neg_of_pos hcoeff_neg (sub_pos.mpr hW_lt_prod)
    linarith
  refine ⟨⟨fun h ↦ ?_, h_fwd_eq⟩, ⟨fun h ↦ ?_, h_fwd_lt⟩, ⟨fun h ↦ ?_, h_fwd_gt⟩⟩
  · rcases lt_trichotomy T p.repairedLambertPeriod with h1 | h1 | h1
    · exact absurd (h_fwd_lt h1) (by linarith)
    · exact h1
    · exact absurd (h_fwd_gt h1) (by linarith)
  · rcases lt_trichotomy T p.repairedLambertPeriod with h1 | h1 | h1
    · exact h1
    · exact absurd (h_fwd_eq h1) (by linarith)
    · exact absurd (h_fwd_gt h1) (by linarith)
  · rcases lt_trichotomy T p.repairedLambertPeriod with h1 | h1 | h1
    · exact absurd (h_fwd_lt h1) (by linarith)
    · exact absurd (h_fwd_eq h1) (by linarith)
    · exact h1

/-- **Section 4 / Appendix D Discrepancy (repaired critical propensity $\alpha_1^*$ in
Proposition 9)**: solving $T = \mathrm{artanh}(\tau)/A_1$ with
$A_1 = (\sigma_A\alpha_1 - \sigma_S\mu_S)\sigma_C\mu_C$ yields
$\alpha_1 = (\mathrm{artanh}(\tau) + \sigma_S\mu_S\sigma_C\mu_C T) /
(\sigma_A\sigma_C\mu_C T)$. -/
theorem repaired_lambert_critical_alpha1 (p : TPBParams 2)
    (hσA : 0 < p.σA) (hσC : 0 < p.σC) (hμC : 0 < p.μC)
    (h₁ : 0 < p.σA * p.α 0 - p.σS * p.μS) :
    p.α 0 = (Real.artanh p.τ + p.σS * p.μS * p.σC * p.μC * p.twoPersonPeriod) /
      (p.σA * p.σC * p.μC * p.twoPersonPeriod) := by
  have hT_pos : 0 < p.twoPersonPeriod := p.twoPersonPeriod_pos hσC hμC h₁
  have hA0_pos : 0 < p.autonomousRate 0 := (p.autonomousRate_pos_iff_of_pos 0 hσC hμC).mpr h₁
  have hT_def : p.twoPersonPeriod = Real.artanh p.τ / p.autonomousRate 0 := by
    simp [twoPersonPeriod_def, autonomousPeriod_def, Real.artanh_zero]
  have hmul : p.autonomousRate 0 * p.twoPersonPeriod = Real.artanh p.τ := by
    rw [hT_def, mul_div_cancel₀ _ (ne_of_gt hA0_pos)]
  rw [autonomousRate_def] at hmul
  have hden_ne : p.σA * p.σC * p.μC * p.twoPersonPeriod ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_of_gt hσA) (ne_of_gt hσC)) (ne_of_gt hμC))
      (ne_of_gt hT_pos)
  rw [eq_div_iff hden_ne]
  linarith

/-- **Section 4 / Appendix D Discrepancy (closed-form $\alpha_1^*$ threshold trichotomy for
Proposition 9)**: when $r, \sigma_A, \sigma_S, \sigma_C > 0$, $0 < \mu_C < 1$, $B = 0$, and
$(h_1)$ holds, the sign of the scalar invariant $M$ is completely characterized by comparing
$\alpha_1$ to the closed-form Lambert-$W$ threshold `p.repairedCriticalAlpha1`. -/
theorem repaired_lambert_critical_alpha1_closedForm (p : TPBParams 2)
    (hr : 0 < p.r) (hσA : 0 < p.σA) (hσS : 0 < p.σS) (hσC : 0 < p.σC)
    (hμC_pos : 0 < p.μC) (hμC_lt : p.μC < 1) (hB : p.twoPersonB = 0)
    (h₁ : 0 < p.σA * p.α 0 - p.σS * p.μS) :
    (0 < p.twoPersonInvariant ↔ p.repairedCriticalAlpha1 < p.α 0) ∧
    (p.twoPersonInvariant = 0 ↔ p.α 0 = p.repairedCriticalAlpha1) ∧
    (p.twoPersonInvariant < 0 ↔ p.α 0 < p.repairedCriticalAlpha1) := by
  obtain ⟨hTstar_pos, hper⟩ :=
    p.repaired_lambert_unique_pos_period hr hσS hσC hμC_pos hμC_lt hB
  have hT_pos : 0 < p.twoPersonPeriod := p.twoPersonPeriod_pos hσC hμC_pos h₁
  obtain ⟨hper_eq, hper_gt, hper_lt⟩ := hper p.twoPersonPeriod hT_pos
  have hM_eq : p.twoPersonInvariant =
      p.autonomousRate 1 * p.twoPersonPeriod +
        p.twoPersonC * Real.exp (-2 * p.r * p.twoPersonPeriod) - p.twoPersonC := by
    rw [twoPersonInvariant_def, hB]
    ring
  have hA0_pos : 0 < p.autonomousRate 0 := (p.autonomousRate_pos_iff_of_pos 0 hσC hμC_pos).mpr h₁
  have hT_def : p.twoPersonPeriod = Real.artanh p.τ / p.autonomousRate 0 := by
    simp [twoPersonPeriod_def, autonomousPeriod_def, Real.artanh_zero]
  have hden_pos : 0 < p.σA * p.σC * p.μC * p.repairedLambertPeriod := by positivity
  have hα_rel : p.autonomousRate 0 * p.repairedLambertPeriod - Real.artanh p.τ =
      (p.α 0 - p.repairedCriticalAlpha1) *
        (p.σA * p.σC * p.μC * p.repairedLambertPeriod) := by
    rw [repairedCriticalAlpha1_def, autonomousRate_def]
    field_simp [hden_pos.ne']
    ring
  refine ⟨?_, ?_, ?_⟩
  · calc 0 < p.twoPersonInvariant
        ↔ p.twoPersonC < p.autonomousRate 1 * p.twoPersonPeriod +
            p.twoPersonC * Real.exp (-2 * p.r * p.twoPersonPeriod) := by
              rw [hM_eq]; constructor <;> intro h <;> linarith
      _ ↔ p.twoPersonPeriod < p.repairedLambertPeriod := hper_gt
      _ ↔ Real.artanh p.τ < p.autonomousRate 0 * p.repairedLambertPeriod := by
            rw [hT_def, div_lt_iff₀ hA0_pos, mul_comm]
      _ ↔ 0 < (p.α 0 - p.repairedCriticalAlpha1) *
            (p.σA * p.σC * p.μC * p.repairedLambertPeriod) := by
            rw [← hα_rel]; constructor <;> intro h <;> linarith
      _ ↔ p.repairedCriticalAlpha1 < p.α 0 := by
            rw [mul_pos_iff_of_pos_right hden_pos, sub_pos]
  · calc p.twoPersonInvariant = 0
        ↔ p.autonomousRate 1 * p.twoPersonPeriod +
            p.twoPersonC * Real.exp (-2 * p.r * p.twoPersonPeriod) = p.twoPersonC := by
            rw [hM_eq]; constructor <;> intro h <;> linarith
      _ ↔ p.twoPersonPeriod = p.repairedLambertPeriod := hper_eq
      _ ↔ Real.artanh p.τ = p.autonomousRate 0 * p.repairedLambertPeriod := by
            rw [hT_def, div_eq_iff hA0_pos.ne', mul_comm]
      _ ↔ (p.α 0 - p.repairedCriticalAlpha1) *
            (p.σA * p.σC * p.μC * p.repairedLambertPeriod) = 0 := by
            rw [← hα_rel]; constructor <;> intro h <;> linarith
      _ ↔ p.α 0 = p.repairedCriticalAlpha1 := by
            rw [mul_eq_zero]
            exact ⟨fun h ↦ h.elim (fun h ↦ by linarith) (fun h ↦ absurd h hden_pos.ne'),
              fun h ↦ Or.inl (sub_eq_zero.mpr h)⟩
  · calc p.twoPersonInvariant < 0
        ↔ p.autonomousRate 1 * p.twoPersonPeriod +
            p.twoPersonC * Real.exp (-2 * p.r * p.twoPersonPeriod) < p.twoPersonC := by
            rw [hM_eq]; constructor <;> intro h <;> linarith
      _ ↔ p.repairedLambertPeriod < p.twoPersonPeriod := hper_lt
      _ ↔ p.autonomousRate 0 * p.repairedLambertPeriod < Real.artanh p.τ := by
            rw [hT_def, lt_div_iff₀ hA0_pos, mul_comm]
      _ ↔ (p.α 0 - p.repairedCriticalAlpha1) *
            (p.σA * p.σC * p.μC * p.repairedLambertPeriod) < 0 := by
            rw [← hα_rel]; constructor <;> intro h <;> linarith
      _ ↔ p.α 0 < p.repairedCriticalAlpha1 := by
            exact ⟨fun h ↦ sub_neg.mp ((mul_neg_iff.mp h).elim
              (fun h1 ↦ absurd hden_pos (not_lt.mpr h1.2.le)) (fun h2 ↦ h2.1)),
              fun h ↦ mul_neg_of_neg_of_pos (sub_neg.mpr h) hden_pos⟩

/-- Printed critical propensity formula in Section 4 Proposition 9
(`TPBModelExtension.tex:669–682`) and Appendix D (`app:lambert`, `TPBModelExtension.tex:866–880`),
using $A = A_2 = (\sigma_A \alpha_2 - \sigma_S \mu_S)\sigma_C \mu_C$,
$T_{\text{printed}} = \frac{C}{2A} + \frac{1}{4r} W_0\!\left(-\frac{2rC}{A} e^{-2rC/A}\right)$,
and omitting $\sigma_C \mu_C$ when solving $T = \mathrm{artanh}(\tau)/A_1$ for $\alpha_1$. -/
noncomputable def printedCriticalAlpha1 (p : TPBParams 2) : ℝ :=
  let A := p.autonomousRate 1
  let T_printed := p.twoPersonC / (2 * A) +
    Real.lambertW (-(2 * p.r * p.twoPersonC / A) *
      Real.exp (-(2 * p.r * p.twoPersonC / A))) / (4 * p.r)
  (Real.artanh p.τ + p.μS * p.σS * T_printed) / (p.σA * T_printed)

theorem printedCriticalAlpha1_def (p : TPBParams 2) :
    p.printedCriticalAlpha1 =
      let A := p.autonomousRate 1
      let T_printed := p.twoPersonC / (2 * A) +
        Real.lambertW (-(2 * p.r * p.twoPersonC / A) *
          Real.exp (-(2 * p.r * p.twoPersonC / A))) / (4 * p.r)
      (Real.artanh p.τ + p.μS * p.σS * T_printed) / (p.σA * T_printed) := rfl

end TPBParams

private noncomputable def mkTPB2 (σA σS σC r μS μC τ α₀ α₁ : ℝ)
    (hσA : 0 ≤ σA) (hσS : 0 ≤ σS) (hσC : 0 ≤ σC) (hr : 0 ≤ r)
    (hμS₀ : 0 ≤ μS) (hμS₁ : μS ≤ 1) (hμC : 0 ≤ μC) (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (hα₀ : -1 < α₀ ∧ α₀ < 1) (hα₁ : -1 < α₁ ∧ α₁ < 1) : TPBParams 2 where
  σA := σA
  hσA := hσA
  σS := σS
  hσS := hσS
  σC := σC
  hσC := hσC
  r := r
  hr := hr
  μS := μS
  hμS_nonneg := hμS₀
  hμS_le_one := hμS₁
  μC := μC
  hμC := hμC
  τ := τ
  hτ_pos := hτ₀
  hτ_lt_one := hτ₁
  α := ![α₀, α₁]
  hα_gt := fun i ↦ by fin_cases i <;> [exact hα₀.1; exact hα₁.1]
  hα_lt := fun i ↦ by fin_cases i <;> [exact hα₀.2; exact hα₁.2]

/-- **Section 4 / Appendix D Discrepancy (explicit discrepancy witness)**: on a valid parameter set
with $B = 0$ ($\alpha_2 = \sigma_S(\mu_S - \mu_C)/\sigma_A$), the true threshold equation
$A_2 T + C e^{-2rT} = C$ holds while Section 4 and Appendix D's equation
$2 A_2 T + C e^{-4rT} = C$ fails. -/
theorem lambert_appendix_discrepancy :
    ∃ p : TPBParams 2,
      p.twoPersonB = 0 ∧
      p.autonomousRate 1 * p.twoPersonPeriod +
        p.twoPersonC * Real.exp (-2 * p.r * p.twoPersonPeriod) = p.twoPersonC ∧
      2 * p.autonomousRate 1 * p.twoPersonPeriod +
        p.twoPersonC * Real.exp (-4 * p.r * p.twoPersonPeriod) ≠ p.twoPersonC := by
  let f : ℝ → ℝ := fun T ↦ -(1 / 4) * T + -(1 / 2) * Real.exp (-2 * T) + 1 / 2
  have hf_cont : Continuous f := by unfold f; fun_prop
  have hf_two : f 2 ≤ 0 := by
    dsimp only [f]
    have hsimp : -(1 / 4 : ℝ) * 2 + -(1 / 2) * Real.exp (-2 * 2) + 1 / 2 =
        -(1 / 2) * Real.exp (-2 * 2) := by ring
    rw [hsimp]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.exp_nonneg _)
  have hf_one : 0 ≤ f 1 := by
    dsimp only [f]
    obtain ⟨hexp1_ge, _⟩ := exp_one_bounds
    have hexp_lt : Real.exp (-2 * 1) < 1 / 2 := by
      have h2 : (-2 * (1 : ℝ)) = -2 := by ring
      rw [h2, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]
      have hexp2 : Real.exp (2 : ℝ) = (Real.exp 1) ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hexp2]
      nlinarith
    linarith
  obtain ⟨T, hT_mem, hT_root⟩ :=
    intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 2) hf_cont.continuousOn ⟨hf_two, hf_one⟩
  have hT_pos : 0 < T := by linarith [hT_mem.1]
  obtain ⟨hart_pos, hart_lt_one⟩ := artanh_half_bounds
  let α₀ := (1 / 2 + Real.artanh (1 / 2) / ((1 / 2) * T)) / 10
  have hα₀_gt : -1 < α₀ := by
    have : 0 < α₀ := by dsimp only [α₀]; positivity
    linarith
  have hα₀_lt : α₀ < 1 := by
    dsimp only [α₀]
    have hden : (1 / 2 : ℝ) ≤ (1 / 2) * T := by linarith [hT_mem.1]
    have hdiv : Real.artanh (1 / 2) / ((1 / 2) * T) < 2 := by
      rw [div_lt_iff₀ (by linarith)]
      linarith
    linarith
  let p : TPBParams 2 :=
    mkTPB2 10 1 1 1 (1 / 2) (1 / 2) (1 / 2) α₀ 0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ⟨hα₀_gt, hα₀_lt⟩ (by norm_num)
  have hp_T : p.twoPersonPeriod = T := by
    have hA0 : p.autonomousRate 0 = Real.artanh (1 / 2) / T := by
      simp only [TPBParams.autonomousRate_def, p, mkTPB2, α₀, Matrix.cons_val_zero]
      field_simp [ne_of_gt hT_pos]
      ring
    rw [TPBParams.twoPersonPeriod_def, TPBParams.autonomousPeriod_def, hA0, Real.artanh_zero,
      sub_zero]
    have hτ : p.τ = 1 / 2 := rfl
    rw [hτ]
    field_simp [ne_of_gt hT_pos, ne_of_gt hart_pos]
  refine ⟨p, ?_, ?_, ?_⟩
  · simp [TPBParams.twoPersonB_def, p, mkTPB2]
  · rw [hp_T]
    simp only [TPBParams.autonomousRate_def, TPBParams.twoPersonC_def, p, mkTPB2,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    dsimp only [f] at hT_root
    linarith
  · rw [hp_T]
    simp only [TPBParams.autonomousRate_def, TPBParams.twoPersonC_def, p, mkTPB2,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    intro heq
    dsimp only [f] at hT_root
    have hexp_sq : Real.exp (-4 * 1 * T) = (Real.exp (-2 * T)) ^ 2 := by
      rw [← Real.exp_nat_mul]; ring_nf
    have hexp_lt : Real.exp (-2 * T) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    rw [hexp_sq] at heq
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hexp_lt.ne')]

/-- **Section 4 / Appendix D Discrepancy (printed Proposition 9 formula discrepancy)**: on an
explicit valid parameter tuple satisfying all positivity and $(h_1)$ hypotheses together with
$B = 0$ and $M = 0$ (with $\sigma_C \mu_C = 1/4 \ne 1/2$), the exact critical propensity
$\alpha_1^*$
equals `p.repairedCriticalAlpha1` and differs strictly from the printed formula
`p.printedCriticalAlpha1` (which uses $A = A_2$, $T_{\text{printed}} = T^*/2$, and omits
$\sigma_C \mu_C$ when solving for $\alpha_1$) in `TPBModelExtension.tex:669–682, 866–880`. -/
theorem lambert_printed_formula_discrepancy :
    ∃ p : TPBParams 2,
      0 < p.r ∧ 0 < p.σA ∧ 0 < p.σS ∧ 0 < p.σC ∧
      0 < p.μS ∧ p.μS < 1 ∧ 0 < p.μC ∧ p.μC < 1 ∧
      p.twoPersonB = 0 ∧
      0 < p.σA * p.α 0 - p.σS * p.μS ∧
      p.twoPersonInvariant = 0 ∧
      p.α 0 = p.repairedCriticalAlpha1 ∧
      p.α 0 ≠ p.printedCriticalAlpha1 := by
  let p₀ : TPBParams 2 :=
    mkTPB2 10 1 1 1 (1 / 2) (1 / 4) (1 / 2) 0 (1 / 40) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  set W_rep : ℝ := Real.lambertW ((-16 : ℝ) * Real.exp (-16))
  have hW_rep_bds := lambertW_mul_exp_bounds (by norm_num : (-16 : ℝ) < -1)
  have hTstar_eq : p₀.repairedLambertPeriod = 8 + W_rep / 2 := by
    rw [TPBParams.repairedLambertPeriod_def]
    have hA2 : p₀.autonomousRate 1 = -(1 / 16) := by
      simp [TPBParams.autonomousRate_def, p₀, mkTPB2]; norm_num
    have hC : p₀.twoPersonC = -(1 / 2) := by
      simp [TPBParams.twoPersonC_def, p₀, mkTPB2]; norm_num
    have hr1 : p₀.r = 1 := rfl
    rw [hA2, hC, hr1]
    have harg : -(2 * (1 : ℝ) * -(1 / 2) / -(1 / 16)) = -16 := by norm_num
    have hdiv : -(1 / 2 : ℝ) / -(1 / 16) = 8 := by norm_num
    rw [harg, hdiv]
    dsimp only [W_rep]
    ring
  have hTstar_gt : 15 / 2 < p₀.repairedLambertPeriod := by linarith [hW_rep_bds.1]
  have hTstar_lt : p₀.repairedLambertPeriod < 8 := by linarith [hW_rep_bds.2]
  have hTstar_pos : 0 < p₀.repairedLambertPeriod := by linarith
  obtain ⟨hart_pos, hart_lt_one⟩ := artanh_half_bounds
  let α₀ := p₀.repairedCriticalAlpha1
  have hα₀_eq : α₀ = Real.artanh (1 / 2) / ((5 / 2) * p₀.repairedLambertPeriod) + 1 / 20 := by
    dsimp only [α₀]
    rw [TPBParams.repairedCriticalAlpha1_def]
    change (Real.artanh (1 / 2) + 1 * (1 / 2) * 1 * (1 / 4) * p₀.repairedLambertPeriod) /
        (10 * 1 * (1 / 4) * p₀.repairedLambertPeriod) =
      Real.artanh (1 / 2) / ((5 / 2) * p₀.repairedLambertPeriod) + 1 / 20
    field_simp [hTstar_pos.ne']
    ring
  have hα₀_gt : -1 < α₀ := by
    have : 0 < α₀ := by rw [hα₀_eq]; positivity
    linarith
  have hα₀_lt : α₀ < 1 := by
    rw [hα₀_eq]
    have hdiv_lt : Real.artanh (1 / 2) / ((5 / 2) * p₀.repairedLambertPeriod) < 1 / 5 := by
      rw [div_lt_iff₀ (by linarith)]
      linarith
    linarith
  let p : TPBParams 2 :=
    mkTPB2 10 1 1 1 (1 / 2) (1 / 4) (1 / 2) α₀ (1 / 40) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ⟨hα₀_gt, hα₀_lt⟩ (by norm_num)
  have hr : 0 < p.r := by simp only [p, mkTPB2]; norm_num
  have hσA : 0 < p.σA := by simp only [p, mkTPB2]; norm_num
  have hσS : 0 < p.σS := by simp only [p, mkTPB2]; norm_num
  have hσC : 0 < p.σC := by simp only [p, mkTPB2]; norm_num
  have hμS_pos : 0 < p.μS := by simp only [p, mkTPB2]; norm_num
  have hμS_lt : p.μS < 1 := by simp only [p, mkTPB2]; norm_num
  have hμC_pos : 0 < p.μC := by simp only [p, mkTPB2]; norm_num
  have hμC_lt : p.μC < 1 := by simp only [p, mkTPB2]; norm_num
  have hB : p.twoPersonB = 0 := by simp [TPBParams.twoPersonB_def, p, mkTPB2]; norm_num
  have hp_Tstar : p.repairedLambertPeriod = p₀.repairedLambertPeriod := by
    simp only [TPBParams.repairedLambertPeriod_def, TPBParams.autonomousRate_def,
      TPBParams.twoPersonC_def, p, p₀, mkTPB2, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hpα : p.α 0 = p.repairedCriticalAlpha1 := by
    have hrep : p.repairedCriticalAlpha1 = α₀ := by
      dsimp only [α₀]
      simp only [TPBParams.repairedCriticalAlpha1_def, hp_Tstar]
      rfl
    simpa [p, mkTPB2] using hrep.symm
  have h₁ : 0 < p.σA * p.α 0 - p.σS * p.μS := by
    have hval : p.σA * p.α 0 - p.σS * p.μS =
        4 * Real.artanh (1 / 2) / p₀.repairedLambertPeriod := by
      have hp0 : p.α 0 = α₀ := by simp [p, mkTPB2]
      rw [hp0, hα₀_eq]
      change 10 * (Real.artanh (1 / 2) / ((5 / 2) * p₀.repairedLambertPeriod) + 1 / 20) -
          1 * (1 / 2) = 4 * Real.artanh (1 / 2) / p₀.repairedLambertPeriod
      field_simp [hTstar_pos.ne']
      ring
    rw [hval]
    exact div_pos (by linarith) hTstar_pos
  have hM : p.twoPersonInvariant = 0 :=
    (p.repaired_lambert_critical_alpha1_closedForm hr hσA hσS hσC hμC_pos hμC_lt hB h₁).2.1.mpr hpα
  have hprinted_eq :
      p.printedCriticalAlpha1 = Real.artanh (1 / 2) / (5 * p₀.repairedLambertPeriod) + 1 / 20 := by
    rw [TPBParams.printedCriticalAlpha1_def]
    have hA : p.autonomousRate 1 = -(1 / 16) := by
      simp [TPBParams.autonomousRate_def, p, mkTPB2]; norm_num
    have hC : p.twoPersonC = -(1 / 2) := by
      simp [TPBParams.twoPersonC_def, p, mkTPB2]; norm_num
    have hT_eq : p.twoPersonC / (2 * p.autonomousRate 1) +
        Real.lambertW (-(2 * p.r * p.twoPersonC / p.autonomousRate 1) *
          Real.exp (-(2 * p.r * p.twoPersonC / p.autonomousRate 1))) /
          (4 * p.r) = p₀.repairedLambertPeriod / 2 := by
      rw [hA, hC]
      have hr1 : p.r = 1 := rfl
      rw [hr1]
      have harg : -(2 * (1 : ℝ) * -(1 / 2) / -(1 / 16)) = -16 := by norm_num
      rw [harg, hTstar_eq]
      dsimp only [W_rep]
      ring
    dsimp only
    rw [hT_eq]
    change (Real.artanh (1 / 2) + (1 / 2) * 1 * (p₀.repairedLambertPeriod / 2)) /
        (10 * (p₀.repairedLambertPeriod / 2)) =
      Real.artanh (1 / 2) / (5 * p₀.repairedLambertPeriod) + 1 / 20
    field_simp [hTstar_pos.ne']
    ring
  have hne : p.α 0 ≠ p.printedCriticalAlpha1 := by
    have hlt_den : (5 / 2) * p₀.repairedLambertPeriod < 5 * p₀.repairedLambertPeriod := by linarith
    have hdiv_lt : Real.artanh (1 / 2) / (5 * p₀.repairedLambertPeriod) <
        Real.artanh (1 / 2) / ((5 / 2) * p₀.repairedLambertPeriod) :=
      div_lt_div_of_pos_left hart_pos (by linarith) hlt_den
    have hp0 : p.α 0 = α₀ := by simp [p, mkTPB2]
    linarith [hp0, hα₀_eq, hprinted_eq]
  exact ⟨p, hr, hσA, hσS, hσC, hμS_pos, hμS_lt, hμC_pos, hμC_lt, hB, h₁, hM, hpα, hne⟩

/-- **Section 4 / Appendix D Discrepancy (disproof of printed Proposition 9 formula)**: the
universal equality `p.α 0 = p.printedCriticalAlpha1` under strict parameter positivity,
`p.twoPersonB = 0`, $(h_1)$, and $M = 0$ is false under standard Lean axioms. -/
theorem prop9_printed_formula_disproof :
    ¬ (∀ p : TPBParams 2,
      0 < p.r → 0 < p.σA → 0 < p.σS → 0 < p.σC →
      0 < p.μS → p.μS < 1 → 0 < p.μC → p.μC < 1 →
      p.twoPersonB = 0 →
      0 < p.σA * p.α 0 - p.σS * p.μS →
      p.twoPersonInvariant = 0 →
      p.α 0 = p.printedCriticalAlpha1) := by
  intro hclaim
  obtain ⟨p, hr, hσA, hσS, hσC, hμS_pos, hμS_lt, hμC_pos, hμC_lt, hB, h₁, hM, _, hne⟩ :=
    lambert_printed_formula_discrepancy
  exact hne (hclaim p hr hσA hσS hσC hμS_pos hμS_lt hμC_pos hμC_lt hB h₁ hM)

/-- **Section 3.3 Counterexample (literal Proposition 8, `startsHigher`,
`TPBModelExtension.tex:450–452`)**: without assuming $y_1(0) = y_2(0)$, the hypotheses
$\alpha_1 = \alpha_2$ and $x_2(0) \le x_1(0)$ do not preserve $x_2(t) \le x_1(t)$: taking
$y_1(0) = 1 > 0 = y_2(0)$ and $x_1(0) = 1/100 > 0 = x_2(0)$ reverses the inequality to
$x_1(1) < x_2(1)$ with neither individual acting on $[0, 1]$. -/
theorem startsHigher_without_nudge_eq_counterexample :
    ∃ (p : TPBParams 2) (s₀ : TPBState 2),
      p.α 0 = p.α 1 ∧
      (p.hybridTrajectory s₀ 0).x 1 ≤ (p.hybridTrajectory s₀ 0).x 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ¬ p.ActsAtTime s₀ 0 t ∧ ¬ p.ActsAtTime s₀ 1 t) ∧
      (p.hybridTrajectory s₀ 1).x 0 < (p.hybridTrajectory s₀ 1).x 1 := by
  let p : TPBParams 2 :=
    mkTPB2 1 1 1 1 0 1 (19 / 20) 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  let s₀ : TPBState 2 :=
    { x := ![1 / 100, 0]
      hx_gt := fun i ↦ by fin_cases i <;> norm_num
      hx_lt := fun i ↦ by fin_cases i <;> norm_num
      y := ![1, 0]
      hy_nonneg := fun i ↦ by fin_cases i <;> norm_num
      hy_le_one := fun i ↦ by fin_cases i <;> norm_num }
  have hα_eq : p.α 0 = p.α 1 := by simp [p, mkTPB2]
  have hs₀_lt : ∀ i, s₀.x i < p.τ := fun i ↦ by
    fin_cases i <;> (dsimp only [p, mkTPB2, s₀]; norm_num)
  have hflow0 : ∀ t : ℝ, p.freeFlowX s₀ t 0 = 1 / 100 := by
    intro t
    have hγ0 : p.perceivedControl s₀.y 0 = 0 := by simp [s₀]
    rw [p.freeFlowX_of_perceivedControl_zero s₀ 0 hγ0]
    have hA0 : p.autonomousRate 0 = 0 := by simp [TPBParams.autonomousRate_def, p, mkTPB2]
    have hx0 : s₀.x 0 = 1 / 100 := by simp [s₀]
    rw [hA0, zero_mul, zero_add, hx0]
    exact Real.tanh_artanh ⟨by norm_num, by norm_num⟩
  have hphase1 : ∀ t : ℝ,
      p.freePhase s₀.y 1 t = (1 - Real.exp (-t)) + (1 - Real.exp (-2 * t)) / 2 := by
    intro t
    simp only [TPBParams.freePhase_def, TPBParams.autonomousRate_def,
      TPBParams.linearNudgeCoeff_def, TPBParams.quadNudgeCoeff_def,
      TPBParams.perceivedControl_two_one, p, mkTPB2, s₀, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
    ring
  obtain ⟨hexp1_ge, hexp1_le⟩ := exp_one_bounds
  have htanh_bound : Real.tanh (3 / 2) < 19 / 20 := by
    have hexp3 : Real.exp (3 : ℝ) < 39 := by
      have h3 : Real.exp (3 : ℝ) = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h3]
      exact lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_nonneg 1) hexp1_le 3) (by norm_num)
    rw [Real.tanh_eq_sinh_div_cosh, div_lt_iff₀ (Real.cosh_pos _), Real.sinh_eq, Real.cosh_eq]
    have hmul : Real.exp (3 / 2) < 39 * Real.exp (-(3 / 2)) := by
      have hsplit : Real.exp (3 / 2 : ℝ) = Real.exp 3 * Real.exp (-(3 / 2)) := by
        rw [← Real.exp_add]; ring_nf
      rw [hsplit]
      exact mul_lt_mul_of_pos_right hexp3 (Real.exp_pos _)
    linarith
  have hnever_flow : ∀ i : Fin 2, ∀ t ≥ 0, p.freeFlowX s₀ t i < p.τ := by
    intro i t _ht
    fin_cases i
    · change p.freeFlowX s₀ t 0 < p.τ
      rw [hflow0 t]; simp [p, mkTPB2]; norm_num
    · change p.freeFlowX s₀ t 1 < p.τ
      rw [TPBParams.freeFlowX_def, hphase1 t]
      simp only [s₀, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.artanh_zero, add_zero]
      have hlt : (1 - Real.exp (-t)) + (1 - Real.exp (-2 * t)) / 2 < 3 / 2 := by
        linarith [Real.exp_pos (-t), Real.exp_pos (-2 * t)]
      exact lt_trans (Real.tanh_strictMono hlt) htanh_bound
  have hδ1 : p.nextStepDelta s₀ = 1 := by
    rcases (p.nextStepDelta_spec hs₀_lt).2 with ⟨i, hi⟩ | ⟨h1, _⟩
    · exact absurd (hnever_flow i _ (le_of_lt (p.nextStepDelta_pos hs₀_lt))) (not_lt.mpr hi)
    · exact h1
  have hT0 : (p.eventStep s₀ 0).1 = 0 := rfl
  have hS0 : (p.eventStep s₀ 0).2 = s₀ := by
    simp [TPBParams.eventStep_zero, p.resetState_eq_self hs₀_lt]
  have hT1 : (p.eventStep s₀ 1).1 = 1 := by
    simp only [p.eventStep_succ s₀ 0, hT0, hS0, hδ1, zero_add]
  have hS1x : ∀ i, (p.eventStep s₀ 1).2.x i = p.freeFlowX s₀ 1 i := fun i ↦ by
    simp only [p.eventStep_succ s₀ 0, hS0, TPBParams.resetState_x, TPBParams.freeFlowState_x, hδ1]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (hnever_flow i 1 zero_le_one))
  have hx0_le : (p.hybridTrajectory s₀ 0).x 1 ≤ (p.hybridTrajectory s₀ 0).x 0 := by
    have htraj0 : (p.hybridTrajectory s₀ 0).x = s₀.x := by
      have h := p.hybridTrajectory_on_interval s₀ le_rfl (k := 0) (by rw [hT0])
        (by rw [hT1]; norm_num)
      ext i
      rw [h, TPBParams.freeFlowState_x, hT0, sub_zero, TPBParams.freeFlowX_zero, hS0]
    rw [htraj0]
    simp [s₀]
  have hno_act : ∀ t ∈ Icc (0 : ℝ) 1, ¬ p.ActsAtTime s₀ 0 t ∧ ¬ p.ActsAtTime s₀ 1 t := by
    have hnot_step : ∀ i, ¬ p.ActsAtStep s₀ i 0 := fun i hact ↦ by
      rw [TPBParams.ActsAtStep_iff, hS0, hδ1] at hact
      exact not_lt_of_ge hact (hnever_flow i 1 zero_le_one)
    intro t ht
    refine ⟨fun ⟨k, hkt, hk⟩ ↦ ?_, fun ⟨k, hkt, hk⟩ ↦ ?_⟩ <;> cases k with
    | zero => exact hnot_step _ hk
    | succ k =>
      have hlt := p.eventStep_time_strictMono s₀ (Nat.succ_lt_succ (Nat.zero_lt_succ k))
      linarith [ht.2]
  have hx1_lt : (p.hybridTrajectory s₀ 1).x 0 < (p.hybridTrajectory s₀ 1).x 1 := by
    have htraj1 : (p.hybridTrajectory s₀ 1).x = p.freeFlowX s₀ 1 := by
      have hlt : (p.eventStep s₀ 1).1 < (p.eventStep s₀ 2).1 :=
        p.eventStep_time_strictMono s₀ (by decide)
      have h := p.hybridTrajectory_on_interval s₀ zero_le_one (k := 1) (le_of_eq hT1)
        (by rw [hT1] at hlt; exact hlt)
      ext i
      rw [h, TPBParams.freeFlowState_x, hT1, sub_self, TPBParams.freeFlowX_zero, hS1x i]
    rw [htraj1, hflow0, TPBParams.freeFlowX_def, hphase1 1]
    simp only [s₀, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.artanh_zero, add_zero]
    have hexp_neg1 : Real.exp (-1 : ℝ) ≤ 4 / 9 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith
    have hexp_neg2 : Real.exp (-2 * (1 : ℝ)) ≤ 16 / 81 := by
      have h2 : Real.exp (-2 * (1 : ℝ)) = (Real.exp (-1 : ℝ)) ^ 2 := by
        rw [← Real.exp_nat_mul]; ring_nf
      rw [h2]
      nlinarith [Real.exp_pos (-1 : ℝ)]
    have hphase_gt : (1 / 2 : ℝ) < (1 - Real.exp (-1)) + (1 - Real.exp (-2 * 1)) / 2 := by
      linarith
    have hart_lt : Real.artanh (1 / 100 : ℝ) < 1 / 2 := by
      rw [Real.artanh_eq_half_log (by constructor <;> norm_num)]
      have hnum : (1 + (1 / 100 : ℝ)) / (1 - 1 / 100) = 101 / 99 := by norm_num
      rw [hnum]
      have hlog_lt : Real.log (101 / 99 : ℝ) < 1 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        linarith
      linarith
    have hmono := Real.tanh_strictMono (lt_trans hart_lt hphase_gt)
    rwa [Real.tanh_artanh ⟨by norm_num, by norm_num⟩] at hmono
  exact ⟨p, s₀, hα_eq, hx0_le, hno_act, hx1_lt⟩

end Papers.arxiv_2601_11804
