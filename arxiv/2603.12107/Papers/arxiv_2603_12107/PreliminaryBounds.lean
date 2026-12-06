module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Connor D Olson, Timothy C Reluga, "Social
   Distancing Equilibria in Games under Conventional SI Dynamics", arXiv:2603.12107 (v3),
   https://arxiv.org/abs/2603.12107. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12107.GameModel

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
import PaperLib.Optimization.Control.MaximumPrinciple.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Preliminary Bounds, Zero-Distancing Optimality, and Delay-Strategy Setup

Formalization of Section 3 and the Section 4 setup of Connor D. Olson and Timothy C. Reluga,
*"Social Distancing Equilibria in Games under Conventional SI Dynamics"* (`arXiv:2603.12107v3`),
under standard Lean axioms.

## Main declarations

- `sisdgPrevalence_mem_Icc`, `sisdgPrevalence_lt_one`, `sisdgPrevalence_monotoneOn`,
  `sisdgSurvival_pos`, `sisdgSurvival_ge_exp_neg_integral`, `sisdgSurvival_ge_exp_neg`:
  monotonicity and exponential lower/upper bounds on prevalence and survival.
- `unavoidable_disutility_bound`, `unavoidable_disutility_pos`, `no_distancing_disutility_eq`,
  `no_distancing_disutility_bound`, `no_distancing_disutility_lt_one`,
  `no_distancing_optimal_of_le_one`, `no_distancing_strict_of_le_one`,
  `zero_distancing_ess_of_le_one`, `zero_prevalence_disutility_eq`, `zero_prevalence_ess`:
  unavoidable epidemic cost, zero-distancing upper bound, global optimality / ESS property of
  zero distancing for `0 < m ≤ 1`, and the disease-free limit `I₀ = 0`.
- `logisticPrevalence`, `heaviside`, `delayStrategy`, `isPiecewiseContinuousOn_delayStrategy`,
  `restrictedSurvival`, `restrictedDisutility`,
  `sisdgDisutility_delayStrategy_eq_restrictedDisutility`, `restrictedDisutility_pos`,
  `IsDSISDGNashEquilibrium`, `IsDSISDGStrictNash`, `IsDSISDGInvasionStable`, `IsDSISDGESS`:
  two-phase delay strategies, closed-form DSISDG disutility integration, and DSISDG equilibrium
  predicates.

## Source correspondence

`arXiv:2603.12107v3`: Section 3 (`main.tex:451-504`) and Section 4 setup
(Eqs. (SI·DDG-a)–(SI·DDG-e) at `main.tex:540-568`).
-/

public section

open MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2603_12107

/-! ### 1. Preliminary Disutility and Strategy Bounds -/

section PreliminaryBounds

private lemma logistic_den_pos {I₀ : ℝ} (hI₀ : I₀ ∈ Icc 0 1) (u : ℝ) :
    0 < I₀ + (1 - I₀) * Real.exp (-u) := by
  have hexp : 0 < Real.exp (-u) := Real.exp_pos (-u)
  rcases hI₀.1.eq_or_lt with rfl | hpos
  · simpa using hexp
  · nlinarith [hI₀.2]

@[fun_prop] private lemma continuous_thresholdRisk (m : ℝ) : Continuous (thresholdRisk m) := by
  rw [thresholdRisk_def]; fun_prop

/-- For `I₀ ∈ [0, 1]` and `0 ≤ t`, `sisdgPrevalence m I₀ cbar t` lies in `[I₀, 1]`. -/
theorem sisdgPrevalence_mem_Icc {m I₀ t : ℝ} (hI₀ : I₀ ∈ Icc 0 1) (ht : 0 ≤ t) (cbar : ℝ → ℝ) :
    sisdgPrevalence m I₀ cbar t ∈ Icc I₀ 1 := by
  rw [sisdgPrevalence_apply]
  have hU_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t, thresholdRisk m (cbar s) :=
    intervalIntegral.integral_nonneg ht fun s _ ↦ thresholdRisk_nonneg m (cbar s)
  have hexp_pos : 0 < Real.exp (-∫ s in (0 : ℝ)..t, thresholdRisk m (cbar s)) := Real.exp_pos _
  have hexp_le : Real.exp (-∫ s in (0 : ℝ)..t, thresholdRisk m (cbar s)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have hden_pos := logistic_den_pos hI₀ (∫ s in (0 : ℝ)..t, thresholdRisk m (cbar s))
  exact ⟨(div_one I₀).symm.trans_le (div_le_div_of_nonneg_left hI₀.1 hden_pos
      (by nlinarith [hI₀.2])), (div_le_one hden_pos).mpr (by nlinarith [hI₀.2])⟩

/-- For `I₀ ∈ [0, 1)`, `sisdgPrevalence m I₀ cbar t` remains strictly below `1`. -/
theorem sisdgPrevalence_lt_one {m I₀ t : ℝ} (hI₀ : I₀ ∈ Ico 0 1) (cbar : ℝ → ℝ) :
    sisdgPrevalence m I₀ cbar t < 1 := by
  rw [sisdgPrevalence_apply]
  refine (div_lt_one (logistic_den_pos ⟨hI₀.1, hI₀.2.le⟩ _)).mpr ?_
  linarith [mul_pos (sub_pos.mpr hI₀.2)
    (Real.exp_pos (-∫ s in (0 : ℝ)..t, thresholdRisk m (cbar s)))]

/-- For `I₀ ∈ [0, 1]` and piecewise continuous `cbar`, `sisdgPrevalence` is monotone on
`[0, t_f]`. -/
theorem sisdgPrevalence_monotoneOn {m t_f I₀ : ℝ} {cbar : ℝ → ℝ} (htf : 0 ≤ t_f)
    (hI₀ : I₀ ∈ Icc 0 1) (hcbar : IsPiecewiseContinuousOn cbar 0 t_f) :
    MonotoneOn (sisdgPrevalence m I₀ cbar) (Icc 0 t_f) := by
  have hint := (hcbar.comp (continuous_thresholdRisk m)).intervalIntegrable htf
  have hU_mono := TauCeti.intervalIntegral.monotoneOn_primitive_of_nonneg
    (Filter.Eventually.of_forall fun s ↦ thresholdRisk_nonneg m (cbar s)) hint
  intro t₁ ht₁ t₂ ht₂ hle; rw [sisdgPrevalence_apply, sisdgPrevalence_apply]
  have hexp_le := Real.exp_le_exp.mpr (neg_le_neg (hU_mono ht₁ ht₂ hle))
  exact div_le_div_of_nonneg_left hI₀.1 (logistic_den_pos hI₀ _) (by nlinarith [hI₀.2])

/-- The SISDG survival probability `sisdgSurvival m c I t` is strictly positive everywhere. -/
theorem sisdgSurvival_pos (m : ℝ) (c I : ℝ → ℝ) (t : ℝ) : 0 < sisdgSurvival m c I t := by
  rw [sisdgSurvival_apply]; exact Real.exp_pos _

/-- Lower bound `exp (-∫₀ᵗ I(s) ds) ≤ sisdgSurvival m c I t` for nonnegative `c` and `I`. -/
theorem sisdgSurvival_ge_exp_neg_integral {m t_f t : ℝ} {c I : ℝ → ℝ} (hm : 0 ≤ m)
    (ht : t ∈ Icc 0 t_f) (hc : IsPiecewiseContinuousOn c 0 t_f) (hI : ContinuousOn I (Icc 0 t_f))
    (hc_nonneg : ∀ s ∈ Icc 0 t_f, 0 ≤ c s) (hI_nonneg : ∀ s ∈ Icc 0 t_f, 0 ≤ I s) :
    Real.exp (-∫ s in (0 : ℝ)..t, I s) ≤ sisdgSurvival m c I t := by
  have htf : 0 ≤ t_f := ht.1.trans ht.2
  rw [sisdgSurvival_apply]
  exact Real.exp_le_exp.mpr (neg_le_neg (intervalIntegral.integral_mono_on ht.1
    (intervalIntegrable_mono_Icc htf ht.1 (Icc_subset_Icc_right ht.2)
      ((hc.comp₂ (by fun_prop : Continuous fun p : ℝ × ℝ ↦ thresholdRisk m p.1 * p.2)
        hI).intervalIntegrable htf))
    (intervalIntegrable_mono_Icc htf ht.1 (Icc_subset_Icc_right ht.2)
      (hI.intervalIntegrable_of_Icc htf))
    fun s hs ↦ mul_le_of_le_one_left (hI_nonneg s ⟨hs.1, hs.2.trans ht.2⟩)
      (thresholdRisk_le_one hm (hc_nonneg s ⟨hs.1, hs.2.trans ht.2⟩))))

/-- Lower bound `exp (-t) ≤ sisdgSurvival m c (sisdgPrevalence m I₀ cbar) t` on `[0, t_f]`. -/
theorem sisdgSurvival_ge_exp_neg {m t_f I₀ t : ℝ} {c cbar : ℝ → ℝ} (hm : 0 ≤ m)
    (hI₀ : I₀ ∈ Icc 0 1) (ht : t ∈ Icc 0 t_f) (hc : IsPiecewiseContinuousOn c 0 t_f)
    (hcbar : IsPiecewiseContinuousOn cbar 0 t_f) (hc_nonneg : ∀ s ∈ Icc 0 t_f, 0 ≤ c s) :
    Real.exp (-t) ≤ sisdgSurvival m c (sisdgPrevalence m I₀ cbar) t := by
  have htf : 0 ≤ t_f := ht.1.trans ht.2
  have hI_cont := continuousOn_sisdgPrevalence (m := m) htf hI₀ hcbar
  refine le_trans ?_ (sisdgSurvival_ge_exp_neg_integral hm ht hc hI_cont hc_nonneg
    fun s hs ↦ hI₀.1.trans (sisdgPrevalence_mem_Icc hI₀ hs.1 cbar).1)
  refine Real.exp_le_exp.mpr (neg_le_neg ?_)
  have hint_I := intervalIntegrable_mono_Icc htf ht.1 (Icc_subset_Icc_right ht.2)
    (hI_cont.intervalIntegrable_of_Icc htf)
  calc (∫ s in (0 : ℝ)..t, sisdgPrevalence m I₀ cbar s) ≤ ∫ _ in (0 : ℝ)..t, (1 : ℝ) :=
        intervalIntegral.integral_mono_on ht.1 hint_I (intervalIntegrable_const (μ := volume))
          fun s hs ↦ (sisdgPrevalence_mem_Icc hI₀ hs.1 cbar).2
    _ = t := by simp

/-- **Unavoidable epidemic disutility bound**: `D(c, cbar) ≥ min (1 / m) I₀ * (1 - exp (-t_f))`. -/
theorem unavoidable_disutility_bound {m t_f I₀ : ℝ} {c cbar : ℝ → ℝ} (hm : 0 < m) (htf : 0 < t_f)
    (hI₀ : I₀ ∈ Ioc 0 1) (hc : IsPiecewiseContinuousOn c 0 t_f)
    (hcbar : IsPiecewiseContinuousOn cbar 0 t_f) (hc_nonneg : ∀ t ∈ Icc 0 t_f, 0 ≤ c t) :
    min (1 / m) I₀ * (1 - Real.exp (-t_f)) ≤ sisdgDisutility m t_f I₀ c cbar := by
  have hI₀_cc : I₀ ∈ Icc 0 1 := ⟨hI₀.1.le, hI₀.2⟩
  have hI_cont := continuousOn_sisdgPrevalence (m := m) htf.le hI₀_cc hcbar
  have hp_cont := continuousOn_sisdgSurvival (m := m) htf.le hc hI_cont
  have hint_exp : ∫ t in (0 : ℝ)..t_f, min (1 / m) I₀ * Real.exp (-t) =
      min (1 / m) I₀ * (1 - Real.exp (-t_f)) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ -Real.exp (-t)) (f' := fun t : ℝ ↦ Real.exp (-t))
      (fun t _ ↦ ((hasDerivAt_id t).neg.exp.neg).congr_deriv (by simp))
      ((Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 t_f)]
    simp only [neg_zero, Real.exp_zero]; ring
  rw [← hint_exp, sisdgDisutility_apply]
  refine intervalIntegral.integral_mono_on htf.le
    ((by fun_prop : Continuous fun t : ℝ ↦ min (1 / m) I₀ * Real.exp (-t)).intervalIntegrable 0 t_f)
    (hc.intervalIntegrable_comp₃ (fun p ↦ (p.1 + thresholdRisk m p.1 * p.2.1) * p.2.2)
      htf.le hI_cont hp_cont) fun t ht ↦ ?_
  have hrate : min (1 / m) I₀ ≤ c t + thresholdRisk m (c t) * sisdgPrevalence m I₀ cbar t := by
    rcases le_total 1 (m * c t) with hge | hle
    · rw [thresholdRisk_eq_zero_of_ge hge, zero_mul, add_zero]
      exact le_trans (min_le_left _ _) ((div_le_iff₀ hm).mpr (by linarith))
    · rw [thresholdRisk_eq_of_le hle]
      have hmin₁ := min_le_left (1 / m) I₀; have hmin₂ := min_le_right (1 / m) I₀
      have hident : c t + (1 - m * c t) * I₀ = (m * c t) * (1 / m) + (1 - m * c t) * I₀ := by
        field_simp [hm.ne']
      have hconv : min (1 / m) I₀ ≤ c t + (1 - m * c t) * I₀ := by
        rw [hident]; nlinarith [mul_nonneg hm.le (hc_nonneg t ht), sub_nonneg.mpr hle]
      exact hconv.trans (by nlinarith [(sisdgPrevalence_mem_Icc (m := m) hI₀_cc ht.1 cbar).1])
  exact mul_le_mul hrate (sisdgSurvival_ge_exp_neg hm.le hI₀_cc ht hc hcbar hc_nonneg)
    (Real.exp_pos (-t)).le ((le_min (div_nonneg zero_le_one hm.le) hI₀.1.le).trans hrate)

/-- Strict positivity of `sisdgDisutility` for `m > 0`, `t_f > 0`, and `I₀ ∈ (0, 1]`. -/
theorem unavoidable_disutility_pos {m t_f I₀ : ℝ} {c cbar : ℝ → ℝ} (hm : 0 < m) (htf : 0 < t_f)
    (hI₀ : I₀ ∈ Ioc 0 1) (hc : IsPiecewiseContinuousOn c 0 t_f)
    (hcbar : IsPiecewiseContinuousOn cbar 0 t_f) (hc_nonneg : ∀ t ∈ Icc 0 t_f, 0 ≤ c t) :
    0 < sisdgDisutility m t_f I₀ c cbar :=
  lt_of_lt_of_le (mul_pos (lt_min (div_pos zero_lt_one hm) hI₀.1)
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr htf))))
    (unavoidable_disutility_bound hm htf hI₀ hc hcbar hc_nonneg)

private lemma integral_sub_deriv_survival_eq {m t_f : ℝ} {c I : ℝ → ℝ} (htf : 0 ≤ t_f)
    (hc : IsPiecewiseContinuousOn c 0 t_f) (hI : ContinuousOn I (Icc 0 t_f)) :
    (∫ t in (0 : ℝ)..t_f, (c t + thresholdRisk m (c t) * I t) * sisdgSurvival m c I t) =
      1 - sisdgSurvival m c I t_f + ∫ t in (0 : ℝ)..t_f, c t * sisdgSurvival m c I t := by
  let p : ℝ → ℝ := sisdgSurvival m c I
  obtain ⟨hp₀, hp_cont, -, F, hp_deriv⟩ :=
    isSISDGSurvival_iff.mp (isSISDGSurvival_sisdgSurvival (m := m) htf hc hI)
  have hint_cp : IntervalIntegrable (fun t ↦ c t * p t) volume 0 t_f :=
    (hc.mul_continuousOn hp_cont).intervalIntegrable htf
  have hint_rp : IntervalIntegrable (fun t ↦ thresholdRisk m (c t) * I t * p t) volume 0 t_f := by
    simpa only [mul_assoc] using (hc.comp₂
      (by fun_prop : Continuous fun q : ℝ × ℝ ↦ thresholdRisk m q.1 * q.2)
      (by fun_prop : ContinuousOn (fun t ↦ I t * p t) (Icc 0 t_f))).intervalIntegrable htf
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := F)
    (γ := sisdgSurvival m c I) (g := fun t ↦ -(thresholdRisk m (c t) * I t * p t))
    ((uIcc_of_le htf).symm ▸ hp_cont)
    (fun t ht ↦ by rw [min_eq_left htf, max_eq_right htf] at ht
                   exact (hp_deriv t ht).congr_deriv (by simp only [p]; ring)) hint_rp.neg
  have hneg : (∫ t in (0 : ℝ)..t_f, thresholdRisk m (c t) * I t * p t) = 1 - p t_f := by
    have h₁ : (∫ t in (0 : ℝ)..t_f, -(thresholdRisk m (c t) * I t * p t)) =
        -(∫ t in (0 : ℝ)..t_f, thresholdRisk m (c t) * I t * p t) := by
      rw [← intervalIntegral.integral_neg]
    linarith [hp₀]
  have hadd : (∫ t in (0 : ℝ)..t_f, (c t + thresholdRisk m (c t) * I t) * p t) =
      (∫ t in (0 : ℝ)..t_f, c t * p t) +
        ∫ t in (0 : ℝ)..t_f, thresholdRisk m (c t) * I t * p t := by
    rw [← intervalIntegral.integral_add hint_cp hint_rp]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  dsimp only [p] at hneg hadd; linarith

/-- Exact disutility formula under zero distancing `c ≡ 0`: `D(0, cbar) = 1 - exp (-∫ I)`. -/
theorem no_distancing_disutility_eq {m t_f I₀ : ℝ} {cbar : ℝ → ℝ} (htf : 0 ≤ t_f)
    (hI₀ : I₀ ∈ Icc 0 1) (hcbar : IsPiecewiseContinuousOn cbar 0 t_f) :
    sisdgDisutility m t_f I₀ (fun _ ↦ 0) cbar =
      1 - Real.exp (-∫ t in (0 : ℝ)..t_f, sisdgPrevalence m I₀ cbar t) := by
  have hI_cont := continuousOn_sisdgPrevalence (m := m) htf hI₀ hcbar
  rw [sisdgDisutility_apply, integral_sub_deriv_survival_eq htf (.const 0 0 t_f) hI_cont]
  simp [sisdgSurvival_apply]

/-- Upper bound `D(0, cbar) ≤ 1 - exp (-t_f)` on the zero-distancing disutility. -/
theorem no_distancing_disutility_bound {m t_f I₀ : ℝ} {cbar : ℝ → ℝ} (htf : 0 ≤ t_f)
    (hI₀ : I₀ ∈ Icc 0 1) (hcbar : IsPiecewiseContinuousOn cbar 0 t_f) :
    sisdgDisutility m t_f I₀ (fun _ ↦ 0) cbar ≤ 1 - Real.exp (-t_f) := by
  rw [no_distancing_disutility_eq htf hI₀ hcbar]
  have hint_I : IntervalIntegrable (sisdgPrevalence m I₀ cbar) volume 0 t_f :=
    (continuousOn_sisdgPrevalence (m := m) htf hI₀ hcbar).intervalIntegrable_of_Icc htf
  have hle : (∫ t in (0 : ℝ)..t_f, sisdgPrevalence m I₀ cbar t) ≤ t_f := by
    calc (∫ t in (0 : ℝ)..t_f, sisdgPrevalence m I₀ cbar t) ≤ ∫ _ in (0 : ℝ)..t_f, (1 : ℝ) :=
          intervalIntegral.integral_mono_on htf hint_I (intervalIntegrable_const (μ := volume))
            fun t ht ↦ (sisdgPrevalence_mem_Icc hI₀ ht.1 cbar).2
      _ = t_f := by simp
  linarith [Real.exp_le_exp.mpr (neg_le_neg hle)]

/-- Strict upper bound `D(0, cbar) < 1` on the zero-distancing disutility. -/
theorem no_distancing_disutility_lt_one {m t_f I₀ : ℝ} {cbar : ℝ → ℝ} (htf : 0 ≤ t_f)
    (hI₀ : I₀ ∈ Icc 0 1) (hcbar : IsPiecewiseContinuousOn cbar 0 t_f) :
    sisdgDisutility m t_f I₀ (fun _ ↦ 0) cbar < 1 :=
  lt_of_le_of_lt (no_distancing_disutility_bound htf hI₀ hcbar) (by linarith [Real.exp_pos (-t_f)])

private lemma sisdgSurvival_antitone_right {m t_f t : ℝ} {c I : ℝ → ℝ} (htf : 0 ≤ t_f)
    (ht : t ∈ Icc 0 t_f) (hc : IsPiecewiseContinuousOn c 0 t_f) (hI : ContinuousOn I (Icc 0 t_f))
    (hI_nonneg : ∀ s ∈ Icc 0 t_f, 0 ≤ I s) :
    sisdgSurvival m c I t_f ≤ sisdgSurvival m c I t := by
  have hint := (hc.comp₂ (by fun_prop : Continuous fun p : ℝ × ℝ ↦ thresholdRisk m p.1 * p.2)
    hI).intervalIntegrable htf
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_mono_Icc htf ht.1 (Icc_subset_Icc_right ht.2) hint)
    (intervalIntegrable_mono_Icc htf ht.2 (Icc_subset_Icc_left ht.1) hint)).symm
  have hrest_nonneg : 0 ≤ ∫ s in t..t_f, thresholdRisk m (c s) * I s :=
    intervalIntegral.integral_nonneg ht.2 fun s hs ↦
      mul_nonneg (thresholdRisk_nonneg m (c s)) (hI_nonneg s ⟨ht.1.trans hs.1, hs.2⟩)
  rw [sisdgSurvival_apply, sisdgSurvival_apply]; exact Real.exp_le_exp.mpr (by linarith)

private lemma sisdgDisutility_sub_zero_eq {m t_f I₀ : ℝ} {c cbar : ℝ → ℝ} (htf : 0 ≤ t_f)
    (hI₀ : I₀ ∈ Icc 0 1) (hc : IsPiecewiseContinuousOn c 0 t_f)
    (hcbar : IsPiecewiseContinuousOn cbar 0 t_f) :
    let I := sisdgPrevalence m I₀ cbar
    let p_c := sisdgSurvival m c I
    let p_0 := sisdgSurvival m (fun _ ↦ 0) I
    let A := ∫ t in (0 : ℝ)..t_f, thresholdRisk m (c t) * I t
    let B := ∫ t in (0 : ℝ)..t_f, I t
    sisdgDisutility m t_f I₀ c cbar - sisdgDisutility m t_f I₀ (fun _ ↦ 0) cbar =
      (p_0 t_f - p_c t_f - (A - B) * p_c t_f) +
        (∫ t in (0 : ℝ)..t_f, (thresholdRisk m (c t) - (1 - m * c t)) * I t * p_c t_f) +
        (∫ t in (0 : ℝ)..t_f, m * c t * I t * (p_c t - p_c t_f)) +
        (∫ t in (0 : ℝ)..t_f, c t * (1 - m * I t) * p_c t) ∧
      p_0 t_f = Real.exp (A - B) * p_c t_f := by
  intro I p_c p_0 A B
  have hI_cont := continuousOn_sisdgPrevalence (m := m) htf hI₀ hcbar
  have hp_cont := continuousOn_sisdgSurvival (m := m) htf hc hI_cont
  have hint_A := (hc.comp₂ (by fun_prop : Continuous fun p : ℝ × ℝ ↦ thresholdRisk m p.1 * p.2)
    hI_cont).intervalIntegrable htf
  have hint_B : IntervalIntegrable I volume 0 t_f := hI_cont.intervalIntegrable_of_Icc htf
  have hAB : (A - B) * p_c t_f =
      ∫ t in (0 : ℝ)..t_f, (thresholdRisk m (c t) - 1) * I t * p_c t_f := by
    rw [show A - B = ∫ t in (0 : ℝ)..t_f, (thresholdRisk m (c t) - 1) * I t by
      rw [← intervalIntegral.integral_sub hint_A hint_B]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring]
    rw [← intervalIntegral.integral_mul_const]
  have hint_f (f : ℝ × ℝ → ℝ) (hf : Continuous f := by fun_prop) :=
    hc.intervalIntegrable_comp₂ f htf hI_cont
  have hint_T₂ := hint_f (fun p ↦ (thresholdRisk m p.1 - (1 - m * p.1)) * p.2 * p_c t_f)
  have hint_T₃ : IntervalIntegrable (fun t ↦ m * c t * I t * (p_c t - p_c t_f)) volume 0 t_f := by
    simpa only [mul_assoc] using hc.intervalIntegrable_comp₂ (fun p ↦ m * p.1 * p.2) htf
      (by fun_prop : ContinuousOn (fun t ↦ I t * (p_c t - p_c t_f)) (Icc 0 t_f))
  have hint_T₄ : IntervalIntegrable (fun t ↦ c t * (1 - m * I t) * p_c t) volume 0 t_f := by
    simpa only [mul_assoc] using (hc.mul_continuousOn
      (by fun_prop : ContinuousOn (fun t ↦ (1 - m * I t) * p_c t)
        (Icc 0 t_f))).intervalIntegrable htf
  have hint_cp := (hc.mul_continuousOn hp_cont).intervalIntegrable htf
  have hint_AB := hint_f (fun p ↦ (thresholdRisk m p.1 - 1) * p.2 * p_c t_f)
  have hDc : sisdgDisutility m t_f I₀ c cbar = 1 - p_c t_f + ∫ t in (0 : ℝ)..t_f, c t * p_c t := by
    rw [sisdgDisutility_apply]; exact integral_sub_deriv_survival_eq htf hc hI_cont
  have hD₀ : sisdgDisutility m t_f I₀ (fun _ ↦ 0) cbar = 1 - p_0 t_f := by
    rw [no_distancing_disutility_eq htf hI₀ hcbar]; simp [p_0, I, sisdgSurvival_apply]
  have hint_sum : (∫ t in (0 : ℝ)..t_f, (thresholdRisk m (c t) - (1 - m * c t)) * I t * p_c t_f) +
      (∫ t in (0 : ℝ)..t_f, m * c t * I t * (p_c t - p_c t_f)) +
      (∫ t in (0 : ℝ)..t_f, c t * (1 - m * I t) * p_c t) =
      (∫ t in (0 : ℝ)..t_f, (thresholdRisk m (c t) - 1) * I t * p_c t_f) +
        (∫ t in (0 : ℝ)..t_f, c t * p_c t) := by
    rw [← intervalIntegral.integral_add hint_T₂ hint_T₃,
      ← intervalIntegral.integral_add (hint_T₂.add hint_T₃) hint_T₄,
      ← intervalIntegral.integral_add hint_AB hint_cp]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  refine ⟨by rw [hDc, hD₀, hAB]; linarith, ?_⟩
  simp only [p_0, p_c, A, B, sisdgSurvival_apply, thresholdRisk_zero, one_mul, ← Real.exp_add]
  congr 1; ring

private lemma sisdgDisutility_T₂_T₃_nonneg {m t_f I₀ : ℝ} {c cbar : ℝ → ℝ} (hm_pos : 0 < m)
    (htf : 0 ≤ t_f) (hI₀ : I₀ ∈ Icc 0 1) (hc : IsPiecewiseContinuousOn c 0 t_f)
    (hcbar : IsPiecewiseContinuousOn cbar 0 t_f) (hc_nonneg : ∀ t ∈ Icc 0 t_f, 0 ≤ c t) :
    let I := sisdgPrevalence m I₀ cbar
    let p_c := sisdgSurvival m c I
    0 ≤ (∫ t in (0 : ℝ)..t_f, (thresholdRisk m (c t) - (1 - m * c t)) * I t * p_c t_f) ∧
      0 ≤ (∫ t in (0 : ℝ)..t_f, m * c t * I t * (p_c t - p_c t_f)) := by
  intro I p_c
  have hI_cont := continuousOn_sisdgPrevalence (m := m) htf hI₀ hcbar
  have hI_nn : ∀ t ∈ Icc 0 t_f, 0 ≤ I t :=
    fun t ht ↦ hI₀.1.trans (sisdgPrevalence_mem_Icc hI₀ ht.1 cbar).1
  exact ⟨intervalIntegral.integral_nonneg htf fun t ht ↦
      mul_nonneg (mul_nonneg (sub_nonneg.mpr (by rw [thresholdRisk_apply]; exact le_max_right 0 _))
        (hI_nn t ht)) (sisdgSurvival_pos m c I t_f).le,
    intervalIntegral.integral_nonneg htf fun t ht ↦
      mul_nonneg (mul_nonneg (mul_nonneg hm_pos.le (hc_nonneg t ht)) (hI_nn t ht))
        (sub_nonneg.mpr (sisdgSurvival_antitone_right htf ht hc hI_cont hI_nn))⟩

private lemma sisdgDisutility_T₄_nonneg {m t_f I₀ : ℝ} {c cbar : ℝ → ℝ} (hm_le : m ≤ 1)
    (htf : 0 ≤ t_f) (hI₀ : I₀ ∈ Icc 0 1) (hc_nonneg : ∀ t ∈ Icc 0 t_f, 0 ≤ c t) :
    let I := sisdgPrevalence m I₀ cbar
    0 ≤ ∫ t in (0 : ℝ)..t_f, c t * (1 - m * I t) * sisdgSurvival m c I t := by
  intro I; refine intervalIntegral.integral_nonneg htf fun t ht ↦ ?_
  have hI_mem := sisdgPrevalence_mem_Icc (m := m) hI₀ ht.1 cbar
  exact mul_nonneg (mul_nonneg (hc_nonneg t ht)
    (sub_nonneg.mpr (by nlinarith [hI₀.1.trans hI_mem.1, hI_mem.2]))) (sisdgSurvival_pos m c I t).le

/-- For `0 < m ≤ 1`, zero distancing `c ≡ 0` minimizes `D(c, cbar)` among nonnegative strategies. -/
theorem no_distancing_optimal_of_le_one {m t_f I₀ : ℝ} {c cbar : ℝ → ℝ} (hm_pos : 0 < m)
    (hm_le : m ≤ 1) (htf : 0 ≤ t_f) (hI₀ : I₀ ∈ Icc 0 1)
    (hc : IsPiecewiseContinuousOn c 0 t_f) (hcbar : IsPiecewiseContinuousOn cbar 0 t_f)
    (hc_nonneg : ∀ t ∈ Icc 0 t_f, 0 ≤ c t) :
    sisdgDisutility m t_f I₀ (fun _ ↦ 0) cbar ≤ sisdgDisutility m t_f I₀ c cbar := by
  obtain ⟨hdecomp, hp₀_eq⟩ := sisdgDisutility_sub_zero_eq htf hI₀ hc hcbar
  obtain ⟨hT₂, hT₃⟩ := sisdgDisutility_T₂_T₃_nonneg hm_pos htf hI₀ hc hcbar hc_nonneg
  have hT₄ := sisdgDisutility_T₄_nonneg (c := c) (cbar := cbar) hm_le htf hI₀ hc_nonneg
  have hexp := Real.add_one_le_exp
    ((∫ t in (0 : ℝ)..t_f, thresholdRisk m (c t) * sisdgPrevalence m I₀ cbar t) -
      ∫ t in (0 : ℝ)..t_f, sisdgPrevalence m I₀ cbar t)
  have hT₁ : 0 ≤ sisdgSurvival m (fun _ ↦ 0) (sisdgPrevalence m I₀ cbar) t_f -
      sisdgSurvival m c (sisdgPrevalence m I₀ cbar) t_f -
      ((∫ t in (0 : ℝ)..t_f, thresholdRisk m (c t) * sisdgPrevalence m I₀ cbar t) -
        ∫ t in (0 : ℝ)..t_f, sisdgPrevalence m I₀ cbar t) *
        sisdgSurvival m c (sisdgPrevalence m I₀ cbar) t_f := by
    rw [hp₀_eq]
    linarith [mul_le_mul_of_nonneg_right hexp
      (sisdgSurvival_pos m c (sisdgPrevalence m I₀ cbar) t_f).le]
  linarith

private lemma integral_pos_of_nonneg_of_Icc_pos {f : ℝ → ℝ} {a b a' b' δ : ℝ}
    (hf : IntervalIntegrable f volume a b) (ha : a ≤ a') (hab' : a' < b') (hb : b' ≤ b)
    (hδ : 0 < δ) (hnonneg : ∀ t ∈ Icc a b, 0 ≤ f t) (hpos : ∀ t ∈ Icc a' b', δ ≤ f t) :
    0 < ∫ t in a..b, f t := by
  have hab : a ≤ b := ha.trans (hab'.le.trans hb)
  have h0a := intervalIntegrable_mono_Icc hab ha (Icc_subset_Icc_right (hab'.le.trans hb)) hf
  have hab'_int := intervalIntegrable_mono_Icc hab hab'.le (Icc_subset_Icc ha hb) hf
  have hbt := intervalIntegrable_mono_Icc hab hb (Icc_subset_Icc_left (ha.trans hab'.le)) hf
  have hsplit : (∫ t in a..b, f t) =
      (∫ t in a..a', f t) + (∫ t in a'..b', f t) + (∫ t in b'..b, f t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals h0a hab'_int,
      intervalIntegral.integral_add_adjacent_intervals (h0a.trans hab'_int) hbt]
  have h1 : 0 ≤ ∫ t in a..a', f t :=
    intervalIntegral.integral_nonneg ha fun t ht ↦ hnonneg t ⟨ht.1, ht.2.trans (hab'.le.trans hb)⟩
  have h3 : 0 ≤ ∫ t in b'..b, f t :=
    intervalIntegral.integral_nonneg hb fun t ht ↦ hnonneg t ⟨(ha.trans hab'.le).trans ht.1, ht.2⟩
  have h2 : 0 < ∫ t in a'..b', f t := by
    have hle := intervalIntegral.integral_mono_on hab'.le
      (intervalIntegrable_const (μ := volume)) hab'_int hpos
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hle
    exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hab') hδ) hle
  linarith

private lemma exists_Icc_ge_half_of_pos_integral {t_f : ℝ} {c : ℝ → ℝ} (htf : 0 ≤ t_f)
    (hc : IsPiecewiseContinuousOn c 0 t_f) (hc_nonneg : ∀ t ∈ Icc 0 t_f, 0 ≤ c t)
    (hc_pos : 0 < ∫ t in (0 : ℝ)..t_f, c t) :
    ∃ t₀ a' b' : ℝ, 0 < a' ∧ a' < b' ∧ b' < t_f ∧ 0 < c t₀ ∧
      ∀ t ∈ Icc a' b', c t₀ / 2 ≤ c t := by
  obtain ⟨F, hF⟩ := hc.exists_finset_continuousAt
  have hex_pt : ∃ t₀ ∈ Ioo 0 t_f \ (F : Set ℝ), 0 < c t₀ := by
    by_contra hnone; push Not at hnone
    have hae : c =ᵐ[volume.restrict (Ioc 0 t_f)] 0 := by
      refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
      filter_upwards [ae_not_mem_finset (insert t_f F)] with s hs hs_ioc
      exact le_antisymm (hnone s ⟨⟨hs_ioc.1, hs_ioc.2.lt_of_ne fun h ↦ hs (by simp [h])⟩,
        fun h ↦ hs (by simp [Finset.mem_coe.mp h])⟩) (hc_nonneg s (Ioc_subset_Icc_self hs_ioc))
    have hzero : (∫ t in (0 : ℝ)..t_f, c t) = 0 := by
      rw [intervalIntegral.integral_of_le htf, integral_congr_ae hae]; simp
    linarith
  obtain ⟨t₀, ht₀, hct₀⟩ := hex_pt
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp (hF t₀ ht₀) (c t₀ / 2) (half_pos hct₀)
  let r : ℝ := min (η / 2) (min t₀ (t_f - t₀) / 2)
  have hr_pos : 0 < r := lt_min (half_pos hη_pos) (half_pos (lt_min ht₀.1.1 (sub_pos.mpr ht₀.1.2)))
  have hr₁ : r ≤ t₀ / 2 := (min_le_right _ _).trans (by linarith [min_le_left t₀ (t_f - t₀)])
  have hr₂ : r ≤ (t_f - t₀) / 2 :=
    (min_le_right _ _).trans (by linarith [min_le_right t₀ (t_f - t₀)])
  refine ⟨t₀, t₀ - r, t₀ + r, by linarith, by linarith, by linarith, hct₀, fun t ht ↦ ?_⟩
  have hdiff := hη (x := t) (by
    rw [Real.dist_eq, abs_lt]
    have hr_le : r ≤ η / 2 := min_le_left _ _
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  rw [Real.dist_eq, abs_lt] at hdiff; linarith

/-- For `0 < m ≤ 1`, any nonnegative strategy `c` with `0 < ∫₀^{t_f} c(t) dt` incurs strictly
higher disutility than zero distancing `c ≡ 0`. -/
theorem no_distancing_strict_of_le_one {m t_f I₀ : ℝ} {c cbar : ℝ → ℝ} (hm_pos : 0 < m)
    (hm_le : m ≤ 1) (htf : 0 ≤ t_f) (hI₀ : I₀ ∈ Icc 0 1)
    (hc : IsPiecewiseContinuousOn c 0 t_f) (hcbar : IsPiecewiseContinuousOn cbar 0 t_f)
    (hc_nonneg : ∀ t ∈ Icc 0 t_f, 0 ≤ c t) (hc_pos : 0 < ∫ t in (0 : ℝ)..t_f, c t) :
    sisdgDisutility m t_f I₀ (fun _ ↦ 0) cbar < sisdgDisutility m t_f I₀ c cbar := by
  obtain ⟨t₀, a', b', ha'_pos, hab', hb'_lt, hct₀, hc_sub⟩ :=
    exists_Icc_ge_half_of_pos_integral htf hc hc_nonneg hc_pos
  let I := sisdgPrevalence m I₀ cbar
  let p_c := sisdgSurvival m c I
  let p_0 := sisdgSurvival m (fun _ ↦ 0) I
  let A := ∫ t in (0 : ℝ)..t_f, thresholdRisk m (c t) * I t
  let B := ∫ t in (0 : ℝ)..t_f, I t
  have hI_cont := continuousOn_sisdgPrevalence (m := m) htf hI₀ hcbar
  have hp_cont := continuousOn_sisdgSurvival (m := m) htf hc hI_cont
  obtain ⟨hdecomp, hp₀_eq⟩ := sisdgDisutility_sub_zero_eq htf hI₀ hc hcbar
  obtain ⟨hT₂_nn, hT₃_nn⟩ := sisdgDisutility_T₂_T₃_nonneg hm_pos htf hI₀ hc hcbar hc_nonneg
  rcases hI₀.1.eq_or_lt with hI₀_zero | hI₀_pos
  · have hT₁_nn : 0 ≤ p_0 t_f - p_c t_f - (A - B) * p_c t_f := by
      dsimp only [p_0, p_c, A, B, I]; rw [hp₀_eq]
      linarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp
        ((∫ t in (0 : ℝ)..t_f, thresholdRisk m (c t) * sisdgPrevalence m I₀ cbar t) -
          ∫ t in (0 : ℝ)..t_f, sisdgPrevalence m I₀ cbar t))
        (sisdgSurvival_pos m c (sisdgPrevalence m I₀ cbar) t_f).le]
    have hint_T₄ : IntervalIntegrable (fun t ↦ c t * (1 - m * I t) * p_c t) volume 0 t_f := by
      simpa only [mul_assoc] using (hc.mul_continuousOn
        (by fun_prop : ContinuousOn (fun t ↦ (1 - m * I t) * p_c t)
          (Icc 0 t_f))).intervalIntegrable htf
    have hT₄_pos := integral_pos_of_nonneg_of_Icc_pos hint_T₄ ha'_pos.le hab' hb'_lt.le
      (half_pos hct₀)
      (fun t ht ↦ by
        have hI_mem := sisdgPrevalence_mem_Icc (m := m) hI₀ ht.1 cbar
        exact mul_nonneg (mul_nonneg (hc_nonneg t ht)
          (sub_nonneg.mpr (by nlinarith [hI₀.1.trans hI_mem.1, hI_mem.2])))
          (sisdgSurvival_pos m c I t).le)
      (fun t ht ↦ by
        have hIt : I t = 0 := by simp [I, ← hI₀_zero]
        have hpct : p_c t = 1 := by
          have hz : (∫ s in (0 : ℝ)..t, thresholdRisk m (c s) * I s) = 0 := by
            rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s _ ↦ by
              simp [I, ← hI₀_zero]]
            exact intervalIntegral.integral_zero
          simp only [p_c, sisdgSurvival_apply, hz, neg_zero, Real.exp_zero]
        rw [hIt, hpct]; linarith [hc_sub t ht])
    linarith
  · have hT₄_nn := sisdgDisutility_T₄_nonneg (c := c) (cbar := cbar) hm_le htf hI₀ hc_nonneg
    have hint_A := (hc.comp₂ (by fun_prop : Continuous fun p : ℝ × ℝ ↦ thresholdRisk m p.1 * p.2)
      hI_cont).intervalIntegrable htf
    have hint_BA : IntervalIntegrable (fun t ↦ (1 - thresholdRisk m (c t)) * I t) volume 0 t_f := by
      convert (hI_cont.intervalIntegrable_of_Icc htf).sub hint_A using 2 with t; ring
    have hBA_eq : B - A = ∫ t in (0 : ℝ)..t_f, (1 - thresholdRisk m (c t)) * I t := by
      rw [← intervalIntegral.integral_sub (hI_cont.intervalIntegrable_of_Icc htf) hint_A]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    let θ : ℝ := max 0 (1 - m * (c t₀ / 2))
    have hθ_lt : θ < 1 := max_lt zero_lt_one (by nlinarith [half_pos hct₀])
    have hBA_pos := integral_pos_of_nonneg_of_Icc_pos hint_BA ha'_pos.le hab' hb'_lt.le
      (mul_pos (sub_pos.mpr hθ_lt) hI₀_pos)
      (fun t ht ↦ mul_nonneg (sub_nonneg.mpr (thresholdRisk_le_one hm_pos.le (hc_nonneg t ht)))
        (hI₀.1.trans (sisdgPrevalence_mem_Icc hI₀ ht.1 cbar).1))
      (fun t ht ↦ by
        have hr_le : thresholdRisk m (c t) ≤ θ := by
          rw [thresholdRisk_apply]; exact max_le_max_left 0 (by nlinarith [hc_sub t ht])
        exact mul_le_mul (sub_le_sub_left hr_le 1)
          (sisdgPrevalence_mem_Icc hI₀ (ha'_pos.le.trans ht.1) cbar).1 hI₀_pos.le
          (sub_nonneg.mpr (hr_le.trans hθ_lt.le)))
    have hT₁_pos : 0 < p_0 t_f - p_c t_f - (A - B) * p_c t_f := by
      dsimp only [p_0, p_c, A, B, I]; rw [hp₀_eq]
      linarith [mul_lt_mul_of_pos_right (Real.add_one_lt_exp (by linarith :
        (∫ t in (0 : ℝ)..t_f, thresholdRisk m (c t) * sisdgPrevalence m I₀ cbar t) -
          ∫ t in (0 : ℝ)..t_f, sisdgPrevalence m I₀ cbar t ≠ 0))
        (sisdgSurvival_pos m c (sisdgPrevalence m I₀ cbar) t_f)]
    linarith

/-- For `0 < m ≤ 1`, zero distancing `c ≡ 0` is a global ESS of the full normalized SISDG. -/
theorem zero_distancing_ess_of_le_one {m t_f I₀ : ℝ} (hm_pos : 0 < m) (hm_le : m ≤ 1)
    (htf : 0 ≤ t_f) (hI₀ : I₀ ∈ Icc 0 1) : IsSISDGESS m t_f I₀ (fun _ ↦ 0) := by
  have h0_adm : IsAdmissibleSISDGStrategy t_f (fun _ ↦ 0) :=
    isAdmissibleSISDGStrategy_iff.mpr ⟨.const 0 0 t_f, fun _ _ ↦ le_rfl⟩
  have h0_pw : IsPiecewiseContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) 0 t_f :=
    (isAdmissibleSISDGStrategy_iff.mp h0_adm).1
  rw [isSISDGESS_iff, isSISDGNashEquilibrium_iff, isSISDGInvasionStable_iff]
  refine ⟨⟨h0_adm, fun c hc ↦ ?_⟩, ⟨h0_adm, fun cbar hcbar ↦ ?_⟩⟩
  · have hc' := isAdmissibleSISDGStrategy_iff.mp hc
    exact no_distancing_optimal_of_le_one hm_pos hm_le htf hI₀ hc'.1 h0_pw hc'.2
  · have hcbar' := isAdmissibleSISDGStrategy_iff.mp hcbar
    exact no_distancing_optimal_of_le_one hm_pos hm_le htf hI₀ hcbar'.1 hcbar'.1 hcbar'.2

/-- In the disease-free case `I₀ = 0`, normalized disutility reduces to `∫₀^{t_f} c(t) dt`. -/
theorem zero_prevalence_disutility_eq (m t_f : ℝ) (c cbar : ℝ → ℝ) :
    sisdgDisutility m t_f 0 c cbar = ∫ t in (0 : ℝ)..t_f, c t := by
  simp [sisdgDisutility_apply, sisdgPrevalence_apply, sisdgSurvival_apply]

/-- For any `m : ℝ` and `t_f ≥ 0`, zero distancing `c ≡ 0` is a global ESS in the disease-free case
`I₀ = 0`, and every full-game Nash equilibrium at `I₀ = 0` vanishes off a finite set. -/
theorem zero_prevalence_ess {t_f : ℝ} (m : ℝ) (htf : 0 ≤ t_f) :
    IsSISDGESS m t_f 0 (fun _ ↦ 0) ∧
      ∀ c, IsSISDGNashEquilibrium m t_f 0 c →
        ∃ F : Finset ℝ, ∀ t ∈ Icc 0 t_f \ (F : Set ℝ), c t = 0 := by
  classical
  have h0_adm : IsAdmissibleSISDGStrategy t_f (fun _ ↦ 0) :=
    isAdmissibleSISDGStrategy_iff.mpr ⟨.const 0 0 t_f, fun _ _ ↦ le_rfl⟩
  have hopt : ∀ c cbar, IsAdmissibleSISDGStrategy t_f c →
      sisdgDisutility m t_f 0 (fun _ ↦ 0) cbar ≤ sisdgDisutility m t_f 0 c cbar :=
    fun c cbar hc ↦ by
      rw [zero_prevalence_disutility_eq, zero_prevalence_disutility_eq,
        intervalIntegral.integral_zero]
      exact intervalIntegral.integral_nonneg htf fun t ht ↦
        (isAdmissibleSISDGStrategy_iff.mp hc).2 t ht
  refine ⟨?_, fun c hnash ↦ ?_⟩
  · rw [isSISDGESS_iff, isSISDGNashEquilibrium_iff, isSISDGInvasionStable_iff]
    exact ⟨⟨h0_adm, fun c hc ↦ hopt c (fun _ ↦ 0) hc⟩,
      ⟨h0_adm, fun cbar hcbar ↦ hopt cbar cbar hcbar⟩⟩
  obtain ⟨hc_adm, hnash_min⟩ := isSISDGNashEquilibrium_iff.mp hnash
  obtain ⟨hc_pw, hc_nn⟩ := isAdmissibleSISDGStrategy_iff.mp hc_adm
  have hle : (∫ t in (0 : ℝ)..t_f, c t) ≤ 0 := by
    have h := hnash_min (fun _ ↦ 0) h0_adm
    rwa [zero_prevalence_disutility_eq, zero_prevalence_disutility_eq,
      intervalIntegral.integral_zero] at h
  obtain ⟨F, hF⟩ := hc_pw.exists_finset_continuousAt
  refine ⟨F ∪ {0, t_f}, fun t₀ ht₀ ↦ ?_⟩
  have ht₀_ioo : t₀ ∈ Ioo 0 t_f \ (F : Set ℝ) :=
    ⟨⟨lt_of_le_of_ne ht₀.1.1 fun h ↦ ht₀.2 (by simp [h]),
      lt_of_le_of_ne ht₀.1.2 fun h ↦ ht₀.2 (by simp [h])⟩,
      fun h ↦ ht₀.2 (by simp [Finset.mem_coe.mp h])⟩
  by_contra hne
  have hct₀ : 0 < c t₀ := lt_of_le_of_ne (hc_nn t₀ ht₀.1) (Ne.symm hne)
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp (hF t₀ ht₀_ioo) (c t₀ / 2) (half_pos hct₀)
  let r : ℝ := min (η / 2) (min t₀ (t_f - t₀) / 2)
  have hr_pos : 0 < r := lt_min (half_pos hη_pos)
    (half_pos (lt_min ht₀_ioo.1.1 (sub_pos.mpr ht₀_ioo.1.2)))
  have hr₁ : r ≤ t₀ / 2 := (min_le_right _ _).trans (by linarith [min_le_left t₀ (t_f - t₀)])
  have hr₂ : r ≤ (t_f - t₀) / 2 :=
    (min_le_right _ _).trans (by linarith [min_le_right t₀ (t_f - t₀)])
  have hpos := integral_pos_of_nonneg_of_Icc_pos (hc_pw.intervalIntegrable htf)
    (by linarith : (0 : ℝ) ≤ t₀ - r) (by linarith : t₀ - r < t₀ + r) (by linarith : t₀ + r ≤ t_f)
    (half_pos hct₀) hc_nn fun t ht ↦ by
      have hdiff := hη (x := t) (by
        rw [Real.dist_eq, abs_lt]
        have hr_le : r ≤ η / 2 := min_le_left _ _
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      rw [Real.dist_eq, abs_lt] at hdiff; linarith
  linarith

end PreliminaryBounds

/-! ### 2. Logistic Prevalence, Delay Strategies, and Restricted Disutility -/

section DelayStrategies

/-- Logistic SI prevalence trajectory `I(u) = I₀ / (I₀ + (1 - I₀) exp (-u))`. -/
noncomputable def logisticPrevalence (I₀ u : ℝ) : ℝ := I₀ / (I₀ + (1 - I₀) * Real.exp (-u))
/-- Definitional equality for `logisticPrevalence`. -/
theorem logisticPrevalence_def (I₀ : ℝ) :
    logisticPrevalence I₀ = fun u ↦ I₀ / (I₀ + (1 - I₀) * Real.exp (-u)) := by rfl
/-- Pointwise evaluation of `logisticPrevalence`. -/
@[simp, grind =] theorem logisticPrevalence_apply (I₀ u : ℝ) :
    logisticPrevalence I₀ u = I₀ / (I₀ + (1 - I₀) * Real.exp (-u)) := by rfl
/-- At `u = 0`, `logisticPrevalence I₀ 0 = I₀`. -/
theorem logisticPrevalence_zero (I₀ : ℝ) :
    logisticPrevalence I₀ 0 = I₀ := by simp [logisticPrevalence_apply]
/-- When `I₀ = 0`, `logisticPrevalence 0 u = 0`. -/
theorem logisticPrevalence_zero_left (u : ℝ) :
    logisticPrevalence 0 u = 0 := by simp [logisticPrevalence_apply]
/-- When `I₀ = 1`, `logisticPrevalence 1 u = 1`. -/
theorem logisticPrevalence_one_left (u : ℝ) :
    logisticPrevalence 1 u = 1 := by simp [logisticPrevalence_apply]
/-- For `I₀ ∈ (0, 1]`, `logisticPrevalence I₀ u > 0` for all `u`. -/
theorem logisticPrevalence_pos {I₀ : ℝ} (hI₀ : I₀ ∈ Ioc 0 1) (u : ℝ) :
    0 < logisticPrevalence I₀ u := div_pos hI₀.1 (logistic_den_pos ⟨hI₀.1.le, hI₀.2⟩ u)
/-- For `I₀ ∈ [0, 1)`, `logisticPrevalence I₀ u < 1` for all `u`. -/
theorem logisticPrevalence_lt_one {I₀ : ℝ} (hI₀ : I₀ ∈ Ico 0 1) (u : ℝ) :
    logisticPrevalence I₀ u < 1 := by
  rw [logisticPrevalence_apply]; refine (div_lt_one (logistic_den_pos ⟨hI₀.1, hI₀.2.le⟩ u)).mpr ?_
  linarith [mul_pos (sub_pos.mpr hI₀.2) (Real.exp_pos (-u))]

/-- Complement identity `1 - I(u) = (1 - I₀) exp (-u) / (I₀ + (1 - I₀) exp (-u))`. -/
theorem one_sub_logisticPrevalence {I₀ : ℝ} (hI₀ : I₀ ∈ Icc 0 1) (u : ℝ) :
    1 - logisticPrevalence I₀ u = (1 - I₀) * Real.exp (-u) / (I₀ + (1 - I₀) * Real.exp (-u)) := by
  have hne : I₀ + (1 - I₀) * Real.exp (-u) ≠ 0 := (logistic_den_pos hI₀ u).ne'
  rw [logisticPrevalence_apply]; field_simp [hne]; ring

/-- Logistic differential equation `d/du I(u) = I(u) (1 - I(u))` for `I₀ ∈ [0, 1]`. -/
theorem hasDerivAt_logisticPrevalence {I₀ : ℝ} (hI₀ : I₀ ∈ Icc 0 1) (u : ℝ) :
    HasDerivAt (logisticPrevalence I₀)
      (logisticPrevalence I₀ u * (1 - logisticPrevalence I₀ u)) u := by
  have hne : I₀ + (1 - I₀) * Real.exp (-u) ≠ 0 := (logistic_den_pos hI₀ u).ne'
  have hden_deriv : HasDerivAt (fun s ↦ I₀ + (1 - I₀) * Real.exp (-s))
      (-((1 - I₀) * Real.exp (-u))) u :=
    (((hasDerivAt_id u).neg.exp.const_mul (1 - I₀)).const_add I₀).congr_deriv (by simp)
  refine ((hasDerivAt_const u I₀).div hden_deriv hne).congr_deriv ?_
  rw [one_sub_logisticPrevalence hI₀ u, logisticPrevalence_apply]; field_simp [hne]; ring

/-- For `I₀ ∈ (0, 1)`, `u ↦ logisticPrevalence I₀ u` is strictly increasing on `ℝ`. -/
theorem logisticPrevalence_strictMono {I₀ : ℝ} (hI₀ : I₀ ∈ Ioo 0 1) :
    StrictMono (logisticPrevalence I₀) := fun _ _ hu ↦
  div_lt_div_of_pos_left hI₀.1 (logistic_den_pos ⟨hI₀.1.le, hI₀.2.le⟩ _)
    (by have := Real.exp_strictMono (neg_lt_neg hu); nlinarith [hI₀.2])

/-- Semigroup flow property `I(u + v; I₀) = I(v; I(u; I₀))` for `I₀ ∈ [0, 1]`. -/
theorem logisticPrevalence_add {I₀ : ℝ} (hI₀ : I₀ ∈ Icc 0 1) (u v : ℝ) :
    logisticPrevalence I₀ (u + v) = logisticPrevalence (logisticPrevalence I₀ u) v := by
  have hne : I₀ + (1 - I₀) * Real.exp (-u) ≠ 0 := (logistic_den_pos hI₀ u).ne'
  have hI_u : logisticPrevalence I₀ u ∈ Icc 0 1 := ⟨div_nonneg hI₀.1 (logistic_den_pos hI₀ u).le,
    (div_le_one (logistic_den_pos hI₀ u)).mpr (by nlinarith [hI₀.2, Real.exp_pos (-u)])⟩
  have hne₂ : logisticPrevalence I₀ u + (1 - logisticPrevalence I₀ u) * Real.exp (-v) ≠ 0 :=
    (logistic_den_pos hI_u v).ne'
  rw [logisticPrevalence_apply, logisticPrevalence_apply (logisticPrevalence I₀ u) v,
    one_sub_logisticPrevalence hI₀ u, logisticPrevalence_apply I₀ u,
    show Real.exp (-(u + v)) = Real.exp (-u) * Real.exp (-v) by rw [neg_add, Real.exp_add]]
  field_simp [hne, hne₂]

/-- Under zero population distancing `cbar ≡ 0`, `sisdgPrevalence` equals `logisticPrevalence`. -/
theorem sisdgPrevalence_zero_strategy (m I₀ t : ℝ) :
    sisdgPrevalence m I₀ (fun _ ↦ 0) t = logisticPrevalence I₀ t := by
  simp [sisdgPrevalence_apply, logisticPrevalence_apply]

/-- Heaviside step function `H(u) = 1` for `u > 0` and `0` for `u ≤ 0`. -/
noncomputable def heaviside (u : ℝ) : ℝ := @ite ℝ (0 < u) (Classical.propDecidable _) 1 0
/-- Definitional equality for `heaviside`. -/
theorem heaviside_def : heaviside = fun u ↦ @ite ℝ (0 < u) (Classical.propDecidable _) 1 0 := by rfl
/-- Pointwise evaluation of `heaviside`. -/
@[simp, grind =] theorem heaviside_apply (u : ℝ) :
    heaviside u = @ite ℝ (0 < u) (Classical.propDecidable _) 1 0 := by rfl
/-- For `u ≤ 0`, `heaviside u = 0`. -/
theorem heaviside_of_nonpos {u : ℝ} (hu : u ≤ 0) : heaviside u = 0 := ite_eq_right (not_lt.mpr hu)
/-- For `u < 0`, `heaviside u = 0`. -/
theorem heaviside_of_neg {u : ℝ} (hu : u < 0) : heaviside u = 0 := heaviside_of_nonpos hu.le
/-- For `0 < u`, `heaviside u = 1`. -/
theorem heaviside_of_pos {u : ℝ} (hu : 0 < u) : heaviside u = 1 := ite_eq_left hu

/-- Two-phase delay strategy `ξ(t; x) = H(t - t_f + x) / m`. -/
noncomputable def delayStrategy (m t_f x t : ℝ) : ℝ := heaviside (t - t_f + x) / m
/-- Definitional equality for `delayStrategy`. -/
theorem delayStrategy_def (m t_f x : ℝ) :
    delayStrategy m t_f x = fun t ↦ heaviside (t - t_f + x) / m := by rfl
/-- Pointwise evaluation of `delayStrategy`. -/
@[simp, grind =] theorem delayStrategy_apply (m t_f x t : ℝ) :
    delayStrategy m t_f x t = heaviside (t - t_f + x) / m := by rfl
/-- Before the switching time (`t ≤ t_f - x`), `delayStrategy m t_f x t = 0`. -/
theorem delayStrategy_of_le {m t_f x t : ℝ} (ht : t ≤ t_f - x) : delayStrategy m t_f x t = 0 := by
  rw [delayStrategy_apply, heaviside_of_nonpos (by linarith), zero_div]
/-- Strictly before the switching time (`t < t_f - x`), `delayStrategy m t_f x t = 0`. -/
theorem delayStrategy_of_lt {m t_f x t : ℝ} (ht : t < t_f - x) : delayStrategy m t_f x t = 0 :=
  delayStrategy_of_le ht.le
/-- After the switching time (`t_f - x < t`), `delayStrategy m t_f x t = 1 / m`. -/
theorem delayStrategy_of_gt {m t_f x t : ℝ} (ht : t_f - x < t) :
    delayStrategy m t_f x t = 1 / m := by rw [delayStrategy_apply, heaviside_of_pos (by linarith)]
/-- At zero distancing duration `x = 0`, `delayStrategy m t_f 0 t = 0` for all `t ≤ t_f`. -/
theorem delayStrategy_zero (m t_f t : ℝ) (ht : t ≤ t_f) : delayStrategy m t_f 0 t = 0 :=
  delayStrategy_of_le (by linarith)
/-- For `0 ≤ m`, `delayStrategy m t_f x t` is nonnegative everywhere. -/
theorem delayStrategy_nonneg {m : ℝ} (hm : 0 ≤ m) (t_f x t : ℝ) : 0 ≤ delayStrategy m t_f x t := by
  rw [delayStrategy_apply, heaviside_apply]; split_ifs
  · exact div_nonneg zero_le_one hm
  · simp
/-- For `0 ≤ m`, `delayStrategy m t_f x t` is bounded above by `1 / m`. -/
theorem delayStrategy_le_inv {m : ℝ} (hm : 0 ≤ m) (t_f x t : ℝ) :
    delayStrategy m t_f x t ≤ 1 / m := by
  rw [delayStrategy_apply, heaviside_apply]; split_ifs
  · exact le_rfl
  · rw [zero_div]; exact div_nonneg zero_le_one hm
/-- Every delay strategy `delayStrategy m t_f x` is piecewise continuous on `[0, t_f]`. -/
theorem isPiecewiseContinuousOn_delayStrategy (m t_f x : ℝ) :
    IsPiecewiseContinuousOn (delayStrategy m t_f x) 0 t_f := by
  rw [isPiecewiseContinuousOn_iff]
  refine ⟨{t_f - x}, |1 / m|, fun t ht ↦ ?_, fun t _ ↦ ?_⟩
  · rcases lt_or_gt_of_ne (fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_singleton.mpr h)))
      with hlt | hgt
    · exact continuousWithinAt_const.congr_of_eventuallyEq (by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt)] with s hs
        exact delayStrategy_of_lt hs) (delayStrategy_of_lt hlt)
    · exact continuousWithinAt_const.congr_of_eventuallyEq (by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hgt)] with s hs
        exact delayStrategy_of_gt hs) (delayStrategy_of_gt hgt)
  · rw [delayStrategy_apply, heaviside_apply]; split_ifs <;> simp

/-- For `0 ≤ m`, every delay strategy `delayStrategy m t_f x` is admissible on `[0, t_f]`. -/
theorem isAdmissibleSISDGStrategy_delayStrategy {m : ℝ} (hm : 0 ≤ m) (t_f x : ℝ) :
    IsAdmissibleSISDGStrategy t_f (delayStrategy m t_f x) :=
  isAdmissibleSISDGStrategy_iff.mpr
    ⟨isPiecewiseContinuousOn_delayStrategy m t_f x, fun t _ ↦ delayStrategy_nonneg hm t_f x t⟩

/-- Closed-form survival probability `p(x, xbar)` at the switching time `t_f - x`. -/
noncomputable def restrictedSurvival (t_f I₀ x xbar : ℝ) : ℝ :=
  (1 - logisticPrevalence I₀ (t_f - max x xbar)) / (1 - I₀) *
    Real.exp (-logisticPrevalence I₀ (t_f - max x xbar) * max 0 (xbar - x))
/-- Definitional equality for `restrictedSurvival`. -/
theorem restrictedSurvival_def (t_f I₀ : ℝ) : restrictedSurvival t_f I₀ = fun x xbar ↦
    (1 - logisticPrevalence I₀ (t_f - max x xbar)) / (1 - I₀) *
      Real.exp (-logisticPrevalence I₀ (t_f - max x xbar) * max 0 (xbar - x)) := by rfl
/-- Pointwise evaluation of `restrictedSurvival`. -/
@[simp, grind =] theorem restrictedSurvival_apply (t_f I₀ x xbar : ℝ) :
    restrictedSurvival t_f I₀ x xbar =
      (1 - logisticPrevalence I₀ (t_f - max x xbar)) / (1 - I₀) *
        Real.exp (-logisticPrevalence I₀ (t_f - max x xbar) * max 0 (xbar - x)) := by rfl
/-- For `I₀ ∈ [0, 1)`, `restrictedSurvival t_f I₀ x xbar > 0`. -/
theorem restrictedSurvival_pos {I₀ : ℝ} (hI₀ : I₀ ∈ Ico 0 1) (t_f x xbar : ℝ) :
    0 < restrictedSurvival t_f I₀ x xbar :=
  mul_pos (div_pos (sub_pos.mpr (logisticPrevalence_lt_one hI₀ _)) (sub_pos.mpr hI₀.2))
    (Real.exp_pos _)
/-- Along the diagonal `xbar = x`, `restrictedSurvival t_f I₀ x x = (1 - I(t_f - x)) / (1 - I₀)`. -/
theorem restrictedSurvival_diag (t_f I₀ x : ℝ) :
    restrictedSurvival t_f I₀ x x = (1 - logisticPrevalence I₀ (t_f - x)) / (1 - I₀) := by
  simp [restrictedSurvival_apply]
/-- Closed-form restricted disutility `D(ξ(·; x), ξ(·; xbar))` for delay strategies. -/
noncomputable def restrictedDisutility (m t_f I₀ x xbar : ℝ) : ℝ :=
  @ite ℝ (I₀ = 1) (Classical.propDecidable _)
    (1 - Real.exp (x - t_f) * (1 - x / m)) (1 - restrictedSurvival t_f I₀ x xbar * (1 - x / m))
/-- Definitional equality for `restrictedDisutility`. -/
theorem restrictedDisutility_def (m t_f I₀ : ℝ) : restrictedDisutility m t_f I₀ = fun x xbar ↦
    @ite ℝ (I₀ = 1) (Classical.propDecidable _)
      (1 - Real.exp (x - t_f) * (1 - x / m))
      (1 - restrictedSurvival t_f I₀ x xbar * (1 - x / m)) := by rfl
/-- Pointwise evaluation of `restrictedDisutility`. -/
@[simp, grind =] theorem restrictedDisutility_apply (m t_f I₀ x xbar : ℝ) :
    restrictedDisutility m t_f I₀ x xbar =
      @ite ℝ (I₀ = 1) (Classical.propDecidable _)
        (1 - Real.exp (x - t_f) * (1 - x / m))
        (1 - restrictedSurvival t_f I₀ x xbar * (1 - x / m)) := by rfl
/-- Evaluation of `restrictedDisutility` at `I₀ = 1`. -/
theorem restrictedDisutility_of_one (m t_f x xbar : ℝ) :
    restrictedDisutility m t_f 1 x xbar = 1 - Real.exp (x - t_f) * (1 - x / m) := ite_eq_left rfl
/-- Evaluation of `restrictedDisutility` for `I₀ < 1`. -/
theorem restrictedDisutility_of_lt_one {I₀ : ℝ} (hI₀ : I₀ < 1) (m t_f x xbar : ℝ) :
    restrictedDisutility m t_f I₀ x xbar = 1 - restrictedSurvival t_f I₀ x xbar * (1 - x / m) :=
  ite_eq_right hI₀.ne

private lemma integral_thresholdRisk_delayStrategy {m t_f y t : ℝ} (hm : 0 < m)
    (hy : y ∈ Icc 0 t_f) (ht : t ∈ Icc 0 t_f) :
    (∫ s in (0 : ℝ)..t, thresholdRisk m (delayStrategy m t_f y s)) = min t (t_f - y) := by
  have htf : 0 ≤ t_f := ht.1.trans ht.2
  have hr_pw := (isPiecewiseContinuousOn_delayStrategy m t_f y).comp (continuous_thresholdRisk m)
  rcases le_total t (t_f - y) with hle | hge
  · rw [min_eq_left hle, intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs; rw [delayStrategy_of_le (hs.2.trans hle), thresholdRisk_zero]]
    simp
  · rw [min_eq_right hge]; have h0_le : 0 ≤ t_f - y := sub_nonneg.mpr hy.2
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_mono_Icc htf h0_le (Icc_subset_Icc_right (hge.trans ht.2))
        (hr_pw.intervalIntegrable htf))
      (intervalIntegrable_mono_Icc htf hge (Icc_subset_Icc h0_le ht.2)
        (hr_pw.intervalIntegrable htf)),
      intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) fun s hs ↦ by
        rw [uIcc_of_le h0_le] at hs; rw [delayStrategy_of_le hs.2, thresholdRisk_zero],
      intervalIntegral.integral_of_le hge,
      setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
        rw [delayStrategy_of_gt hs.1, thresholdRisk_apply, mul_one_div_cancel hm.ne', sub_self,
          max_self]]; simp

private lemma exp_logistic_den_pos {I₀ : ℝ} (hI₀ : I₀ ∈ Icc 0 1) (u : ℝ) :
    0 < I₀ * Real.exp u + (1 - I₀) := by
  rcases hI₀.1.eq_or_lt with rfl | hgt
  · norm_num
  · linarith [mul_pos hgt (Real.exp_pos u), hI₀.2]

private lemma integral_logisticPrevalence_eq_log {I₀ : ℝ} (hI₀ : I₀ ∈ Icc 0 1) (u : ℝ) :
    (∫ s in (0 : ℝ)..u, logisticPrevalence I₀ s) = Real.log (I₀ * Real.exp u + (1 - I₀)) := by
  have hcont : Continuous (logisticPrevalence I₀) := by
    rw [logisticPrevalence_def]; exact continuous_const.div
      (continuous_const.add (continuous_const.mul (Real.continuous_exp.comp continuous_neg)))
      fun s ↦ (logistic_den_pos hI₀ s).ne'
  have hderiv : ∀ s ∈ uIcc 0 u,
      HasDerivAt (fun τ ↦ Real.log (I₀ * Real.exp τ + (1 - I₀))) (logisticPrevalence I₀ s) s := by
    intro s _
    refine ((((Real.hasDerivAt_exp s).const_mul I₀).add_const (1 - I₀)).log
      (exp_logistic_den_pos hI₀ s).ne').congr_deriv ?_
    rw [logisticPrevalence_apply]
    have hden_ne : I₀ + (1 - I₀) * Real.exp (-s) ≠ 0 := (logistic_den_pos hI₀ s).ne'
    have hpos_ne : I₀ * Real.exp s + (1 - I₀) ≠ 0 := (exp_logistic_den_pos hI₀ s).ne'
    field_simp [hden_ne, hpos_ne]
    calc I₀ * Real.exp s * (I₀ + (1 - I₀) * Real.exp (-s)) =
          I₀ * (I₀ * Real.exp s + (1 - I₀) * (Real.exp s * Real.exp (-s))) := by ring
      _ = I₀ * (I₀ * Real.exp s + (1 - I₀)) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 u)

private lemma sisdgSurvival_delayStrategy_switch {m t_f I₀ x xbar : ℝ} (hm : 0 < m)
    (htf : 0 < t_f) (hI₀ : I₀ ∈ Icc 0 1) (hx : x ∈ Icc 0 t_f) (hxbar : xbar ∈ Icc 0 t_f) :
    (∀ t ∈ Icc 0 t_f,
      sisdgSurvival m (delayStrategy m t_f x) (sisdgPrevalence m I₀ (delayStrategy m t_f xbar)) t =
        Real.exp (-∫ τ in (0 : ℝ)..(min t (t_f - x)),
          sisdgPrevalence m I₀ (delayStrategy m t_f xbar) τ)) ∧
      sisdgSurvival m (delayStrategy m t_f x)
          (sisdgPrevalence m I₀ (delayStrategy m t_f xbar)) (t_f - x) =
        (I₀ * Real.exp (t_f - max x xbar) + (1 - I₀))⁻¹ *
          Real.exp (-logisticPrevalence I₀ (t_f - max x xbar) * max 0 (xbar - x)) := by
  let t₁ : ℝ := t_f - x; let t₂ : ℝ := t_f - xbar; let s : ℝ := t_f - max x xbar
  let I : ℝ → ℝ := sisdgPrevalence m I₀ (delayStrategy m t_f xbar)
  have ht₁ : t₁ ∈ Icc 0 t_f := ⟨sub_nonneg.mpr hx.2, sub_le_self t_f hx.1⟩
  have ht₂ : t₂ ∈ Icc 0 t_f := ⟨sub_nonneg.mpr hxbar.2, sub_le_self t_f hxbar.1⟩
  have hs_nn : 0 ≤ s := sub_nonneg.mpr (max_le hx.2 hxbar.2)
  have hs_t₁ : s ≤ t₁ := sub_le_sub_left (le_max_left x xbar) t_f
  have hs_t₂ : s ≤ t₂ := sub_le_sub_left (le_max_right x xbar) t_f
  have hc_pw := isPiecewiseContinuousOn_delayStrategy m t_f x
  have hI_cont := continuousOn_sisdgPrevalence (m := m) htf.le hI₀
    (isPiecewiseContinuousOn_delayStrategy m t_f xbar)
  have hp_eq : ∀ t ∈ Icc 0 t_f,
      sisdgSurvival m (delayStrategy m t_f x) I t =
        Real.exp (-∫ τ in (0 : ℝ)..(min t t₁), I τ) := by
    intro t ht; simp only [sisdgSurvival_apply]; congr 2
    rcases le_total t t₁ with hle | hge
    · rw [min_eq_left hle]; exact intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [uIcc_of_le ht.1] at hτ
        rw [delayStrategy_of_le (hτ.2.trans hle), thresholdRisk_zero, one_mul]
    · rw [min_eq_right hge]
      have hint_full := (hc_pw.comp₂
        (by fun_prop : Continuous fun p : ℝ × ℝ ↦ thresholdRisk m p.1 * p.2)
        hI_cont).intervalIntegrable htf.le
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_mono_Icc htf.le ht₁.1 (Icc_subset_Icc_right (hge.trans ht.2)) hint_full)
        (intervalIntegrable_mono_Icc htf.le hge (Icc_subset_Icc ht₁.1 ht.2) hint_full),
        intervalIntegral.integral_congr (g := I) fun τ hτ ↦ by
          rw [uIcc_of_le ht₁.1] at hτ
          rw [delayStrategy_of_le hτ.2, thresholdRisk_zero, one_mul],
        intervalIntegral.integral_of_le hge,
        setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ by
          rw [delayStrategy_of_gt hτ.1, thresholdRisk_apply, mul_one_div_cancel hm.ne', sub_self,
            max_self, zero_mul], add_zero]
  refine ⟨hp_eq, ?_⟩
  have hI_int_t₁ := intervalIntegrable_mono_Icc htf.le ht₁.1 (Icc_subset_Icc_right ht₁.2)
    (hI_cont.intervalIntegrable_of_Icc htf.le)
  have hint₁ : (∫ τ in (0 : ℝ)..s, I τ) = Real.log (I₀ * Real.exp s + (1 - I₀)) := by
    rw [intervalIntegral.integral_congr (g := logisticPrevalence I₀) fun τ hτ ↦ by
      rw [uIcc_of_le hs_nn] at hτ; dsimp only [I]
      rw [sisdgPrevalence_apply, logisticPrevalence_apply,
        integral_thresholdRisk_delayStrategy hm hxbar ⟨hτ.1, hτ.2.trans (hs_t₂.trans ht₂.2)⟩,
        min_eq_left (hτ.2.trans hs_t₂)], integral_logisticPrevalence_eq_log hI₀ s]
  have hint₂ : (∫ τ in s..t₁, I τ) = logisticPrevalence I₀ s * max 0 (xbar - x) := by
    rcases le_total xbar x with hle | hge
    · have hs_eq : s = t₁ := by simp [s, t₁, max_eq_left hle]
      rw [hs_eq, intervalIntegral.integral_same, max_eq_left (sub_nonpos.mpr hle), mul_zero]
    · have hs_eq : s = t₂ := by simp [s, t₂, max_eq_right hge]
      rw [intervalIntegral.integral_congr (g := fun _ ↦ logisticPrevalence I₀ s) fun τ hτ ↦ by
        rw [uIcc_of_le hs_t₁] at hτ
        have ht₂_le : t₂ ≤ τ := by rw [← hs_eq]; exact hτ.1
        dsimp only [I]; rw [sisdgPrevalence_apply, logisticPrevalence_apply,
          integral_thresholdRisk_delayStrategy hm hxbar ⟨hs_nn.trans hτ.1, hτ.2.trans ht₁.2⟩,
          min_eq_right ht₂_le, ← hs_eq],
        intervalIntegral.integral_const, smul_eq_mul, max_eq_right (sub_nonneg.mpr hge),
        show t₁ - s = xbar - x by simp [s, t₁, max_eq_right hge], mul_comm]
  rw [hp_eq t₁ ht₁, min_eq_left le_rfl, ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_mono_Icc ht₁.1 hs_nn (Icc_subset_Icc_right hs_t₁) hI_int_t₁)
    (intervalIntegrable_mono_Icc ht₁.1 hs_t₁ (Icc_subset_Icc hs_nn le_rfl) hI_int_t₁),
    hint₁, hint₂, neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (exp_logistic_den_pos hI₀ s)]
  dsimp only [s]; ring_nf

/-- **Exact DSISDG integration formula**: `D(ξ(·; x), ξ(·; xbar)) = restrictedDisutility`. -/
theorem sisdgDisutility_delayStrategy_eq_restrictedDisutility {m t_f I₀ x xbar : ℝ}
    (hm : 0 < m) (htf : 0 < t_f) (hI₀ : I₀ ∈ Icc 0 1) (hx : x ∈ Icc 0 t_f)
    (hxbar : xbar ∈ Icc 0 t_f) :
    sisdgDisutility m t_f I₀ (delayStrategy m t_f x) (delayStrategy m t_f xbar) =
      restrictedDisutility m t_f I₀ x xbar := by
  let c : ℝ → ℝ := delayStrategy m t_f x; let cbar : ℝ → ℝ := delayStrategy m t_f xbar
  let I : ℝ → ℝ := sisdgPrevalence m I₀ cbar; let p : ℝ → ℝ := sisdgSurvival m c I
  let t₁ : ℝ := t_f - x; let s : ℝ := t_f - max x xbar
  have ht₁ : t₁ ∈ Icc 0 t_f := ⟨sub_nonneg.mpr hx.2, sub_le_self t_f hx.1⟩
  have hc_pw := isPiecewiseContinuousOn_delayStrategy m t_f x
  have hI_cont := continuousOn_sisdgPrevalence (m := m) htf.le hI₀
    (isPiecewiseContinuousOn_delayStrategy m t_f xbar)
  have hp_cont := continuousOn_sisdgSurvival (m := m) htf.le hc_pw hI_cont
  have hp_eq : ∀ t ∈ Icc 0 t_f, p t = Real.exp (-∫ τ in (0 : ℝ)..(min t t₁), I τ) :=
    (sisdgSurvival_delayStrategy_switch hm htf hI₀ hx hxbar).1
  have hp_t₁ : p t₁ = (I₀ * Real.exp s + (1 - I₀))⁻¹ *
      Real.exp (-logisticPrevalence I₀ s * max 0 (xbar - x)) :=
    (sisdgSurvival_delayStrategy_switch hm htf hI₀ hx hxbar).2
  have hint_total := hc_pw.intervalIntegrable_comp₃
    (fun q ↦ (q.1 + thresholdRisk m q.1 * q.2.1) * q.2.2) htf.le hI_cont hp_cont
  have hpiece₁ : (∫ t in (0 : ℝ)..t₁, (c t + thresholdRisk m (c t) * I t) * p t) = 1 - p t₁ := by
    have hcongr : (∫ t in (0 : ℝ)..t₁, (c t + thresholdRisk m (c t) * I t) * p t) =
        ∫ t in (0 : ℝ)..t₁, ((0 : ℝ) + thresholdRisk m 0 * I t) *
          sisdgSurvival m (fun _ ↦ 0) I t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_; rw [uIcc_of_le ht₁.1] at ht
      dsimp only [c]
      rw [delayStrategy_of_le ht.2, thresholdRisk_zero, hp_eq t ⟨ht.1, ht.2.trans ht₁.2⟩,
        min_eq_left ht.2]; simp only [sisdgSurvival_apply, thresholdRisk_zero, one_mul, zero_add]
    rw [hcongr, integral_sub_deriv_survival_eq ht₁.1 (.const 0 0 t₁)
      (hI_cont.mono (Icc_subset_Icc_right ht₁.2)), hp_eq t₁ ht₁, min_eq_left le_rfl]
    simp only [sisdgSurvival_apply, thresholdRisk_zero, one_mul, zero_mul,
      intervalIntegral.integral_zero, add_zero]; rfl
  have hpiece₂ : (∫ t in t₁..t_f, (c t + thresholdRisk m (c t) * I t) * p t) = p t₁ * (x / m) := by
    rw [intervalIntegral.integral_of_le ht₁.2, setIntegral_congr_fun measurableSet_Ioc
      (g := fun _ ↦ (1 / m) * p t₁) fun t ht ↦ by
        dsimp only [c]
        rw [delayStrategy_of_gt ht.1, thresholdRisk_apply, mul_one_div_cancel hm.ne', sub_self,
          max_self, zero_mul, add_zero, hp_eq t ⟨ht₁.1.trans ht.1.le, ht.2⟩,
          min_eq_right ht.1.le, hp_eq t₁ ht₁, min_eq_left le_rfl],
      setIntegral_const, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr ht₁.2), smul_eq_mul,
      show t_f - t₁ = x by simp [t₁]]; ring
  have hsum : sisdgDisutility m t_f I₀ c cbar = 1 - p t₁ * (1 - x / m) := by
    rw [sisdgDisutility_apply, ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_mono_Icc htf.le ht₁.1 (Icc_subset_Icc_right ht₁.2) hint_total)
      (intervalIntegrable_mono_Icc htf.le ht₁.2 (Icc_subset_Icc_left ht₁.1) hint_total),
      hpiece₁, hpiece₂]; ring
  rw [hsum, hp_t₁]
  by_cases hI₀_one : I₀ = 1
  · subst hI₀_one
    rw [restrictedDisutility_of_one, logisticPrevalence_one_left,
      show (1 * Real.exp s + (1 - 1 : ℝ))⁻¹ = Real.exp (-s) by simp [Real.exp_neg], ← Real.exp_add]
    rw [show Real.exp (-s + -1 * max 0 (xbar - x)) = Real.exp (x - t_f) by
      congr 1; simp only [s]; by_cases h : x ≤ xbar
      · simp [h]
      · rw [max_eq_left (le_of_not_ge h), max_eq_left (sub_nonpos.mpr (le_of_not_ge h))]; ring]
  · rw [restrictedDisutility_of_lt_one (lt_of_le_of_ne hI₀.2 hI₀_one), restrictedSurvival_apply,
      show (I₀ * Real.exp s + (1 - I₀))⁻¹ = (1 - logisticPrevalence I₀ s) / (1 - I₀) by
        rw [one_sub_logisticPrevalence hI₀ s]
        have h1_sub : 1 - I₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hI₀_one)
        have hden_ne : I₀ + (1 - I₀) * Real.exp (-s) ≠ 0 := (logistic_den_pos hI₀ s).ne'
        have hpos_ne : I₀ * Real.exp s + (1 - I₀) ≠ 0 := (exp_logistic_den_pos hI₀ s).ne'
        field_simp [h1_sub, hden_ne, hpos_ne]
        calc I₀ + (1 - I₀) * Real.exp (-s) =
              I₀ * (Real.exp (-s) * Real.exp s) + (1 - I₀) * Real.exp (-s) := by
              rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
          _ = (I₀ * Real.exp s + (1 - I₀)) * Real.exp (-s) := by ring]

/-- For `m > 0`, `t_f > 0`, `I₀ ∈ (0, 1]`, and `x, xbar ∈ [0, t_f]`, `restrictedDisutility` is
strictly positive. -/
theorem restrictedDisutility_pos {m t_f I₀ x xbar : ℝ} (hm : 0 < m) (htf : 0 < t_f)
    (hI₀ : I₀ ∈ Ioc 0 1) (hx : x ∈ Icc 0 t_f) (hxbar : xbar ∈ Icc 0 t_f) :
    0 < restrictedDisutility m t_f I₀ x xbar := by
  rw [← sisdgDisutility_delayStrategy_eq_restrictedDisutility hm htf ⟨hI₀.1.le, hI₀.2⟩ hx hxbar]
  exact unavoidable_disutility_pos hm htf hI₀ (isPiecewiseContinuousOn_delayStrategy m t_f x)
    (isPiecewiseContinuousOn_delayStrategy m t_f xbar) fun t _ ↦ delayStrategy_nonneg hm.le t_f x t

/-- Nash equilibrium predicate in the restricted delay-strategy game (DSISDG). -/
def IsDSISDGNashEquilibrium (m t_f I₀ x_star : ℝ) : Prop :=
  x_star ∈ Icc 0 t_f ∧ ∀ y ∈ Icc 0 t_f,
    restrictedDisutility m t_f I₀ x_star x_star ≤ restrictedDisutility m t_f I₀ y x_star
/-- Definitional equality for `IsDSISDGNashEquilibrium`. -/
theorem isDSISDGNashEquilibrium_def (m t_f I₀ x_star : ℝ) :
    IsDSISDGNashEquilibrium m t_f I₀ x_star = (x_star ∈ Icc 0 t_f ∧ ∀ y ∈ Icc 0 t_f,
      restrictedDisutility m t_f I₀ x_star x_star ≤ restrictedDisutility m t_f I₀ y x_star) := by
  rfl
/-- Logical characterization of `IsDSISDGNashEquilibrium`. -/
theorem isDSISDGNashEquilibrium_iff {m t_f I₀ x_star : ℝ} :
    IsDSISDGNashEquilibrium m t_f I₀ x_star ↔ x_star ∈ Icc 0 t_f ∧ ∀ y ∈ Icc 0 t_f,
      restrictedDisutility m t_f I₀ x_star x_star ≤ restrictedDisutility m t_f I₀ y x_star := by
  exact Iff.rfl

/-- Strict Nash equilibrium predicate in the restricted delay-strategy game (DSISDG). -/
def IsDSISDGStrictNash (m t_f I₀ x_star : ℝ) : Prop :=
  x_star ∈ Icc 0 t_f ∧ ∀ y ∈ Icc 0 t_f, y ≠ x_star →
    restrictedDisutility m t_f I₀ x_star x_star < restrictedDisutility m t_f I₀ y x_star
/-- Definitional equality for `IsDSISDGStrictNash`. -/
theorem isDSISDGStrictNash_def (m t_f I₀ x_star : ℝ) :
    IsDSISDGStrictNash m t_f I₀ x_star = (x_star ∈ Icc 0 t_f ∧ ∀ y ∈ Icc 0 t_f, y ≠ x_star →
      restrictedDisutility m t_f I₀ x_star x_star < restrictedDisutility m t_f I₀ y x_star) := by
  rfl
/-- Logical characterization of `IsDSISDGStrictNash`. -/
theorem isDSISDGStrictNash_iff {m t_f I₀ x_star : ℝ} :
    IsDSISDGStrictNash m t_f I₀ x_star ↔ x_star ∈ Icc 0 t_f ∧ ∀ y ∈ Icc 0 t_f, y ≠ x_star →
      restrictedDisutility m t_f I₀ x_star x_star < restrictedDisutility m t_f I₀ y x_star := by
  exact Iff.rfl

/-- Invasion stability predicate in the restricted delay-strategy game (DSISDG). -/
def IsDSISDGInvasionStable (m t_f I₀ x_star : ℝ) : Prop :=
  x_star ∈ Icc 0 t_f ∧ ∀ y ∈ Icc 0 t_f, y ≠ x_star →
    restrictedDisutility m t_f I₀ x_star y < restrictedDisutility m t_f I₀ y y
/-- Definitional equality for `IsDSISDGInvasionStable`. -/
theorem isDSISDGInvasionStable_def (m t_f I₀ x_star : ℝ) :
    IsDSISDGInvasionStable m t_f I₀ x_star = (x_star ∈ Icc 0 t_f ∧ ∀ y ∈ Icc 0 t_f, y ≠ x_star →
      restrictedDisutility m t_f I₀ x_star y < restrictedDisutility m t_f I₀ y y) := by rfl
/-- Logical characterization of `IsDSISDGInvasionStable`. -/
theorem isDSISDGInvasionStable_iff {m t_f I₀ x_star : ℝ} :
    IsDSISDGInvasionStable m t_f I₀ x_star ↔ x_star ∈ Icc 0 t_f ∧ ∀ y ∈ Icc 0 t_f, y ≠ x_star →
      restrictedDisutility m t_f I₀ x_star y < restrictedDisutility m t_f I₀ y y := by
  exact Iff.rfl

/-- Evolutionarily stable strategy (ESS) predicate in the restricted delay-strategy game. -/
def IsDSISDGESS (m t_f I₀ x_star : ℝ) : Prop :=
  IsDSISDGStrictNash m t_f I₀ x_star ∧ IsDSISDGInvasionStable m t_f I₀ x_star
/-- Definitional equality for `IsDSISDGESS`. -/
theorem isDSISDGESS_def (m t_f I₀ x_star : ℝ) :
    IsDSISDGESS m t_f I₀ x_star =
      (IsDSISDGStrictNash m t_f I₀ x_star ∧ IsDSISDGInvasionStable m t_f I₀ x_star) := by rfl
/-- Logical characterization of `IsDSISDGESS`. -/
theorem isDSISDGESS_iff {m t_f I₀ x_star : ℝ} :
    IsDSISDGESS m t_f I₀ x_star ↔
      IsDSISDGStrictNash m t_f I₀ x_star ∧ IsDSISDGInvasionStable m t_f I₀ x_star := by
  exact Iff.rfl

end DelayStrategies

end Papers.arxiv_2603_12107
