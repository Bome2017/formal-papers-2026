module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Zamolodtchikov, "A Minimax Theory of
   Nonparametric Regression Under Covariate Shift", arXiv:2603.05897v1,
   https://arxiv.org/abs/2603.05897. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_05897.ErrataCounterexamples
public import Papers.arxiv_2603_05897.TwoSampleMain

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.3 Examples, Synergistic Limiting Comparison, and Joint Non-Vacuity

Formalization in Lean with standard axioms of the concrete source-target examples and limiting
heuristic comparisons from Section 3.3 and Appendix B of Petr Zamolodtchikov's preprint
*A Minimax Theory of Nonparametric Regression Under Covariate Shift* (`arXiv:2603.05897v1`),
together with a joint non-vacuity witness satisfying all standing assumptions of the main upper
and lower bound theorems (`cor_upper_bound_one_sample_P`, `th_upper_bound_two_sample`,
`th_upper_bound_two_sample_accel`, and `lower_bound_minimax`) on a nonconstant Hölder target.

## Main declarations

* `Papers.«arxiv-2603.05897».pareto_integrabilityIndex_lt_rBeta_iff`,
  `Papers.«arxiv-2603.05897».pareto_self_index_lt_rBeta_iff`,
  `Papers.«arxiv-2603.05897».pareto_supercritical_iff`,
  `Papers.«arxiv-2603.05897».pareto_accel_sample_interval_iff`,
  `Papers.«arxiv-2603.05897».pareto_wedgeRate_eq`,
  `Papers.«arxiv-2603.05897».pareto_accelRate_eq`: repaired Pareto example (`\label{ex.pareto}`).
* `Papers.«arxiv-2603.05897».exp_supercritical_iff`,
  `Papers.«arxiv-2603.05897».exp_accel_sample_interval_iff`,
  `Papers.«arxiv-2603.05897».exp_wedgeRate_eq`,
  `Papers.«arxiv-2603.05897».exp_accelRate_eq`: exponential example (`\label{ex.exponential}`).
* `Papers.«arxiv-2603.05897».powerLawUnitMeasure_one_eq_uniform`,
  `Papers.«arxiv-2603.05897».tendsto_accelRate_exponents_atTop`,
  `Papers.«arxiv-2603.05897».tendsto_accel_upper_exponent_atTop`: limiting `s → ∞` comparison
  for power-law covariates (`\label{rem.synergistic}`).
* `Papers.«arxiv-2603.05897».joint_main_theorems_nonvacuous`: simultaneous verification of all
  hypotheses of the main one-sample, two-sample, accelerated, and minimax lower-bound theorems
  on `d = 1`, 1D symmetric product Pareto measures, Gaussian noise, and the nonconstant Hölder
  function from `holderBall_one_two_half_nonempty_nontrivial`.
* `Papers.«arxiv-2603.05897».counterexample_figure_accel_swapped_exponents`: counterexample
  refuting the swapped-exponent accelerated rate formula printed in the red acceleration region
  of `glob_regimes_nm.pdf`, `regimes_log_accel.pdf`, and `regimes_accel_log_path.pdf`.
* `Papers.«arxiv-2603.05897».integrabilityIndex_self_le_one_of_volume_pos_eq_top`,
  `Papers.«arxiv-2603.05897».integrabilityIndex_self_le_one_of_ae_pos`,
  `Papers.«arxiv-2603.05897».integrabilityIndex_self_le_one`,
  `Papers.«arxiv-2603.05897».counterexample_unbounded_self_index_eq_one`: sharp `γ*(P, P) ≤ 1`
  repair under unbounded support in `InLocalMassClass` (or infinite-volume positive density) and
  counterexample `expMeasure 1` refuting the strict claim `γ*(P, P) < 1`.
* `Papers.«arxiv-2603.05897».accelRate_lt_wedgeRate_fixedBudgetPath`,
  `Papers.«arxiv-2603.05897».accelRate_lt_wedgeRate_fixedBudgetPath_Apm`,
  `Papers.«arxiv-2603.05897».exists_accelRate_lt_wedgeRate_fixedBudgetPath`: strict interior
  acceleration dominance `accelRate < wedgeRate` along `fixedBudgetPath` and non-vacuity witness.

## Source correspondence

From `main.tex`:

* Section 3.2 (`\label{sec.3.2}`, lines 501–567, Figures `\label{fig.rates.regimes.nm}`,
  `\label{fig.rates.transition.regimes_accel_log}`, and `\label{fig.rates.transition.nm}`).
* Section 3.3 (`\label{rem.synergistic}`, lines 598–611; `\label{ex.pareto}`, lines 614–649;
  `\label{ex.exponential}`, lines 652–666).
* Section 4.1 (`\label{sec.4.1}`, line 689).
* Appendix B (`\label{lem.example.exponential}`, lines 2063–2092; `\label{lem.pareto}`,
  lines 2102–2140).

## Source notes

* `\label{ex.pareto}` (`main.tex:622, 630, 639, 647`): joint regularity uses
  `α_P ∨ α_Q`, `γ* < r_β` is equivalent to `α_P > α_Q / r_β - 1` (repaired in
  `pareto_integrabilityIndex_lt_rBeta_iff` and `pareto_supercritical_iff`), and the accelerated
  rate's `m`-exponent denominator is `α_Q - α_P` (`pareto_accelRate_eq`).
* `\label{ex.exponential}` (`main.tex:662`): acceleration requires strict inequality
  `λ_Q < r_β * λ_P` (`exp_supercritical_iff`, `exp_accel_sample_interval_iff`).
* `\label{rem.synergistic}` (`main.tex:600-605`): for `a ≤ 1`, the power-law transfer index is
  `⊤` (`integrabilityIndex_powerLaw_unit`), the first branch condition requires `γ* ≥ r_β` rather
  than free `γ`, and for `a > 1` the interval is `[n ^ ((2β + 1)/(2β + a)), n]`.
* Figure `\label{fig.rates.regimes.nm}` / Figure `\label{fig.rates.transition.regimes_accel_log}` /
  Figure `\label{fig.rates.transition.nm}` (`glob_regimes_nm.pdf`, `regimes_log_accel.pdf`,
  `regimes_accel_log_path.pdf`): the red acceleration region prints the swapped-exponent rate
  `n ^ (-s * (γ - r_β) / (γ - s)) * m ^ (-γ * (r_β - s) / (γ - s))`, refuted in
  `counterexample_figure_accel_swapped_exponents`.
* Section 4.1 (`main.tex:689`): claims `γ*(P, P) < 1` whenever `P` has unbounded support, refuted
  at `expMeasure 1` (`counterexample_unbounded_self_index_eq_one`) and repaired to `≤ 1`
  (`integrabilityIndex_self_le_one`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2603_05897

/-! ### 1. Repaired Pareto source-target example (`\label{ex.pareto}`) -/

section ParetoExample

/-- Exact Pareto source-target index comparison (repaired `\label{ex.pareto}`, `main.tex:630`):
`α_Q / (α_P + 1) < rBeta ↔ α_P > α_Q / rBeta - 1` for `0 < αP, αQ` and `0 < rBeta`. -/
theorem pareto_integrabilityIndex_lt_rBeta_iff {αP αQ rBeta : ℝ}
    (hαP : 0 < αP) (hr : 0 < rBeta) :
    αQ / (αP + 1) < rBeta ↔ αQ / rBeta - 1 < αP := by
  have hp1 : 0 < αP + 1 := by linarith
  rw [div_lt_iff₀ hp1, sub_lt_iff_lt_add, div_lt_iff₀ hr]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- Exact Pareto self-index comparison (`\label{ex.pareto}`, `main.tex:630`):
`α_Q / (α_Q + 1) < smoothnessRate d β ↔ α_Q < 2 * β / d` when `0 < d`, `0 < β`, and `0 < α_Q`. -/
theorem pareto_self_index_lt_rBeta_iff {d : ℕ} (hd : 0 < d) {αQ β : ℝ}
    (hαQ : 0 < αQ) (hβ : 0 < β) :
    αQ / (αQ + 1) < smoothnessRate d β ↔ αQ < 2 * β / (d : ℝ) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hden : 0 < 2 * β + (d : ℝ) := by positivity
  have hq1 : 0 < αQ + 1 := by linarith
  rw [smoothnessRate_def, div_lt_div_iff₀ hq1 hden, lt_div_iff₀ hd']
  constructor <;> intro h <;> nlinarith

/-- Full Pareto example joint local-mass inclusion, index formulas, and repaired supercriticality
characterization (`\label{ex.pareto}`, `main.tex:620-640`):
for `P = paretoMeasure αP σP`, `Q = paretoMeasure αQ σQ`, and `rBeta = smoothnessRate d β`,
`IsSupercritical rBeta γ* s*` splits into `(αQ < 2β/d ∧ αP < αQ / rBeta - 1)` (`regionApm`) and
`(αQ > 2β/d ∧ αP > αQ / rBeta - 1)` (`regionAmp`). -/
theorem pareto_supercritical_iff {d : ℕ} (hd : 0 < d) {αP αQ σP σQ β : ℝ}
    (hαP : 0 < αP) (hαQ : 0 < αQ) (hσP : 0 < σP) (hσQ : 0 < σQ) (hβ : 0 < β) :
    let P := paretoMeasure αP σP
    let Q := paretoMeasure αQ σQ
    let D := max (αP / σP) (αQ / σQ)
    let θ := 2 * (1 + (min σP σQ)⁻¹) ^ (max αP αQ + 1)
    let rBeta := smoothnessRate d β
    let γStar := αQ / (αP + 1)
    let sStar := αQ / (αQ + 1)
    InLocalMassClass D θ P ∧
      InLocalMassClass D θ Q ∧
      integrabilityIndex P Q = ENNReal.ofReal γStar ∧
      integrabilityIndex Q Q = ENNReal.ofReal sStar ∧
      (IsSupercritical rBeta γStar sStar ↔
        (αQ < 2 * β / (d : ℝ) ∧ αP < αQ / rBeta - 1) ∨
          (2 * β / (d : ℝ) < αQ ∧ αQ / rBeta - 1 < αP)) := by
  dsimp only
  obtain ⟨hP, hQ⟩ := inLocalMassClass_paretoMeasure_pair hαP hαQ hσP hσQ
  refine ⟨hP, hQ, integrabilityIndex_paretoMeasure hαP hαQ hσP hσQ,
    integrabilityIndex_paretoMeasure_self hαQ hσQ, ?_⟩
  have hr : 0 < smoothnessRate d β := smoothnessRate_pos hβ
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hden : 0 < 2 * β + (d : ℝ) := by positivity
  have hp1 : 0 < αP + 1 := by linarith
  have hq1 : 0 < αQ + 1 := by linarith
  have hγ_gt : smoothnessRate d β < αQ / (αP + 1) ↔ αP < αQ / smoothnessRate d β - 1 := by
    rw [lt_div_iff₀ hp1, lt_sub_iff_add_lt, lt_div_iff₀ hr]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  have hs_gt : smoothnessRate d β < αQ / (αQ + 1) ↔ 2 * β / (d : ℝ) < αQ := by
    rw [smoothnessRate_def, div_lt_div_iff₀ hden hq1, div_lt_iff₀ hd']
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  rw [isSupercritical_iff_regionApm_or_regionAmp, regionApm_iff, regionAmp_iff,
    pareto_self_index_lt_rBeta_iff hd hαQ hβ, hγ_gt,
    pareto_integrabilityIndex_lt_rBeta_iff hαP hr, hs_gt]
  tauto

/-- Pareto sample-size interval for acceleration (`\label{ex.pareto}`, `main.tex:642-644`):
`γ* / s* = (αQ + 1) / (αP + 1)`, so `isAccelRegimeReal rBeta γ* s* n m` holds iff one of the two
supercritical branches with `m` between `n` and `n ^ ((αQ + 1) / (αP + 1))` holds. -/
theorem pareto_accel_sample_interval_iff {d : ℕ} (hd : 0 < d) {αP αQ β n m : ℝ}
    (hαP : 0 < αP) (hαQ : 0 < αQ) (hβ : 0 < β) :
    let rBeta := smoothnessRate d β
    let γStar := αQ / (αP + 1)
    let sStar := αQ / (αQ + 1)
    isAccelRegimeReal rBeta γStar sStar n m ↔
      ((αQ < 2 * β / (d : ℝ) ∧ αP < αQ / rBeta - 1) ∨
          (2 * β / (d : ℝ) < αQ ∧ αQ / rBeta - 1 < αP)) ∧
        ((n ≤ m ∧ m ≤ n ^ ((αQ + 1) / (αP + 1))) ∨
          (n ^ ((αQ + 1) / (αP + 1)) ≤ m ∧ m ≤ n)) := by
  dsimp only
  have hsup : IsSupercritical (smoothnessRate d β) (αQ / (αP + 1)) (αQ / (αQ + 1)) ↔
      (αQ < 2 * β / (d : ℝ) ∧ αP < αQ / smoothnessRate d β - 1) ∨
        (2 * β / (d : ℝ) < αQ ∧ αQ / smoothnessRate d β - 1 < αP) :=
    (pareto_supercritical_iff hd hαP hαQ zero_lt_one zero_lt_one hβ).2.2.2.2
  have hratio : (αQ / (αP + 1)) / (αQ / (αQ + 1)) = (αQ + 1) / (αP + 1) := by
    field_simp [hαQ.ne']
  have hγ_pos : 0 < αQ / (αP + 1) := by positivity
  have hs_pos : 0 < αQ / (αQ + 1) := by positivity
  rw [isAccelRegimeReal_iff, hsup, hratio]
  simp [hγ_pos, hs_pos]

/-- Pareto wedge rate formula (`\label{ex.pareto}`, `main.tex:634`):
when `α_Q < 2β/d` and `α_P > α_Q / r_β - 1`, `wedgeRate` equals
`min (n ^ (-(α_Q / (α_P + 1)))) (m ^ (-(α_Q / (α_Q + 1))))`. -/
theorem pareto_wedgeRate_eq {d : ℕ} (hd : 0 < d) {αP αQ β n m : ℝ}
    (hαP : 0 < αP) (hαQ : 0 < αQ) (hβ : 0 < β)
    (hQ_lt : αQ < 2 * β / (d : ℝ)) (hP_gt : αQ / smoothnessRate d β - 1 < αP) :
    wedgeRate (smoothnessRate d β) (αQ / (αP + 1)) (αQ / (αQ + 1)) n m =
      min (n ^ (-(αQ / (αP + 1)))) (m ^ (-(αQ / (αQ + 1)))) := by
  have hr : 0 < smoothnessRate d β := smoothnessRate_pos (d := d) hβ
  have h1 : αQ / (αP + 1) < smoothnessRate d β :=
    (pareto_integrabilityIndex_lt_rBeta_iff hαP hr).mpr hP_gt
  have h2 : αQ / (αQ + 1) < smoothnessRate d β :=
    (pareto_self_index_lt_rBeta_iff hd hαQ hβ).mpr hQ_lt
  simpa only [← neg_div] using wedgeRate_of_regionAmm (rBeta := smoothnessRate d β) ⟨h1, h2⟩

/-- Repaired Pareto accelerated rate formula (`\label{ex.pareto}`, `main.tex:647`, replacing
`α_Q - α_Q` with `α_Q - α_P`): when `α_P ≠ α_Q`, `accelRate r_β (α_Q/(α_P+1)) (α_Q/(α_Q+1)) n m`
equals `n ^ (-(((α_Q + 1) * r_β - α_Q) / (α_Q - α_P))) *
m ^ (-((α_Q - (α_P + 1) * r_β) / (α_Q - α_P)))`. -/
theorem pareto_accelRate_eq {rBeta αP αQ n m : ℝ}
    (hαP : 0 < αP) (hαQ : 0 < αQ) (hne : αP ≠ αQ) :
    accelRate rBeta (αQ / (αP + 1)) (αQ / (αQ + 1)) n m =
      n ^ (-(((αQ + 1) * rBeta - αQ) / (αQ - αP))) *
        m ^ (-((αQ - (αP + 1) * rBeta) / (αQ - αP))) := by
  have hp1 : αP + 1 ≠ 0 := by linarith
  have hq1 : αQ + 1 ≠ 0 := by linarith
  have hqp : αQ - αP ≠ 0 := sub_ne_zero.mpr hne.symm
  have hdiff : αQ / (αP + 1) - αQ / (αQ + 1) ≠ 0 := by
    rw [div_sub_div _ _ hp1 hq1]
    have hnum : αQ * (αQ + 1) - (αP + 1) * αQ = αQ * (αQ - αP) := by ring
    rw [hnum]
    exact div_ne_zero (mul_ne_zero hαQ.ne' hqp) (mul_ne_zero hp1 hq1)
  rw [accelRate_def]
  congr 2
  · field_simp [hp1, hq1, hqp, hdiff]; ring
  · field_simp [hp1, hq1, hqp, hdiff]; ring

end ParetoExample

/-! ### 2. Repaired exponential source-target example (`\label{ex.exponential}`) -/

section ExponentialExample

/-- Exact supercriticality characterization for exponential pairs (`\label{ex.exponential}`,
`main.tex:652-662`, repairing `λ_Q ≤ r_β * λ_P` to `λ_Q < r_β * λ_P`). -/
theorem exp_supercritical_iff {d : ℕ} (hd : 0 < d) {lamP lamQ β : ℝ}
    (hP : 0 < lamP) (hQ : 0 < lamQ) (hβ : 0 < β) :
    let P := expMeasure lamP
    let Q := expMeasure lamQ
    let D := max lamP lamQ
    let θ := 2 * Real.exp D
    let rBeta := smoothnessRate d β
    InLocalMassClass D θ P ∧
      InLocalMassClass D θ Q ∧
      integrabilityIndex P Q = ENNReal.ofReal (lamQ / lamP) ∧
      integrabilityIndex Q Q = ENNReal.ofReal 1 ∧
      (IsSupercritical rBeta (lamQ / lamP) 1 ↔ lamQ < rBeta * lamP) := by
  dsimp only
  obtain ⟨hPm, hQm⟩ := inLocalMassClass_expMeasure_pair_two_mul hP hQ
  refine ⟨hPm, hQm, integrabilityIndex_expMeasure hP hQ, ?_, ?_⟩
  · rw [integrabilityIndex_expMeasure_self hQ, ENNReal.ofReal_one]
  · have hr_lt : smoothnessRate d β < 1 := smoothnessRate_lt_one hβ hd
    rw [isSupercritical_iff]
    constructor
    · intro h
      have h1_pos : 0 < 1 - smoothnessRate d β := by linarith
      have hneg : lamQ / lamP - smoothnessRate d β < 0 := by nlinarith
      exact (div_lt_iff₀ hP).mp (by linarith)
    · intro hlt
      have hdiv : lamQ / lamP < smoothnessRate d β := (div_lt_iff₀ hP).mpr hlt
      exact mul_neg_of_neg_of_pos (by linarith) (by linarith)

/-- Exponential acceleration sample-size interval (`\label{ex.exponential}`, `main.tex:662`):
`isAccelRegimeReal r_β (λ_Q / λ_P) 1 n m ↔ λ_Q < r_β * λ_P ∧ n ^ (λ_Q / λ_P) ≤ m ∧ m ≤ n`
for `1 ≤ n` and `0 < λ_P, λ_Q`. -/
theorem exp_accel_sample_interval_iff {d : ℕ} (hd : 0 < d) {lamP lamQ β n m : ℝ}
    (hP : 0 < lamP) (hQ : 0 < lamQ) (hβ : 0 < β) (hn : 1 ≤ n) :
    isAccelRegimeReal (smoothnessRate d β) (lamQ / lamP) 1 n m ↔
      lamQ < smoothnessRate d β * lamP ∧ n ^ (lamQ / lamP) ≤ m ∧ m ≤ n := by
  have hr_lt : smoothnessRate d β < 1 := smoothnessRate_lt_one hβ hd
  have hsup := (exp_supercritical_iff hd hP hQ hβ).2.2.2.2
  have hγ_pos : 0 < lamQ / lamP := div_pos hQ hP
  rw [isAccelRegimeReal_iff, hsup]
  simp only [div_one, hγ_pos, zero_lt_one, true_and]
  refine ⟨fun ⟨hlt, hm⟩ ↦ ?_, fun ⟨hlt, h1, h2⟩ ↦ ⟨hlt, Or.inr ⟨h1, h2⟩⟩⟩
  refine ⟨hlt, hm.elim (fun ⟨h1, h2⟩ ↦ ?_) id⟩
  have hpow_lt : n ^ (lamQ / lamP) ≤ n := by
    have hrat_le : lamQ / lamP ≤ 1 := (div_le_one hP).mpr (by nlinarith [hlt, hr_lt])
    exact (Real.rpow_le_rpow_of_exponent_le hn hrat_le).trans_eq (Real.rpow_one n)
  have hmn : m = n := le_antisymm (h2.trans hpow_lt) h1
  subst hmn
  exact ⟨hpow_lt, le_rfl⟩

/-- Exponential wedge rate formula (`\label{ex.exponential}`, `main.tex:660`):
for `0 < d`, `0 < β`, and `0 < λ_Q`, `wedgeRate r_β (λ_Q / λ_P) 1 n m =
min (n ^ (-min (λ_Q / λ_P) r_β)) (m ^ (-r_β))`. -/
theorem exp_wedgeRate_eq {d : ℕ} (hd : 0 < d) {lamP lamQ β n m : ℝ} (hβ : 0 < β) :
    wedgeRate (smoothnessRate d β) (lamQ / lamP) 1 n m =
      min (n ^ (-min (lamQ / lamP) (smoothnessRate d β))) (m ^ (-smoothnessRate d β)) := by
  rw [wedgeRate_def, min_eq_right (smoothnessRate_lt_one hβ hd).le]

/-- Exponential accelerated rate formula (`\label{ex.exponential}`, `main.tex:664`):
whenever `λ_P ≠ λ_Q`, `accelRate r_β (λ_Q / λ_P) 1 n m =
n ^ (-lamQ * (1 - r_β) / (lamP - lamQ)) * m ^ (-((r_β * lamP - lamQ) / (lamP - lamQ)))`. -/
theorem exp_accelRate_eq {rBeta lamP lamQ n m : ℝ} (hP : 0 < lamP) (hne : lamP ≠ lamQ) :
    accelRate rBeta (lamQ / lamP) 1 n m =
      n ^ (-(lamQ * (1 - rBeta) / (lamP - lamQ))) *
        m ^ (-((rBeta * lamP - lamQ) / (lamP - lamQ))) := by
  have hsub : lamP - lamQ ≠ 0 := sub_ne_zero.mpr hne
  have hsub' : lamQ / lamP - 1 ≠ 0 := by
    rw [div_sub_one hP.ne']
    exact div_ne_zero (sub_ne_zero.mpr hne.symm) hP.ne'
  rw [accelRate_def]
  congr 2
  · field_simp [hP.ne', hsub, hsub']; ring
  · field_simp [hP.ne', hsub, hsub']; ring

end ExponentialExample

/-! ### 3. Limiting `s → ∞` heuristic comparisons for power laws (`\label{rem.synergistic}`) -/

section SynergisticComparison

/-- `powerLawUnitMeasure 1` is the uniform probability measure on `[0, 1]` along coordinate `0`. -/
theorem powerLawUnitMeasure_one_eq_uniform :
    powerLawUnitMeasure 1 =
      volume.restrict {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0 ∧ x 0 ≤ 1} := by
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1}
  have hS_meas : MeasurableSet S :=
    (measurableSet_le measurable_const coord0Equiv.measurable).inter
      (measurableSet_le coord0Equiv.measurable measurable_const)
  rw [powerLawUnitMeasure_def, ← withDensity_indicator_one hS_meas]
  congr 1
  ext x
  rw [powerLawUnitDensity_def]
  by_cases hx : x ∈ S
  · simp only [S, Set.mem_ofPred_eq] at hx
    rw [Set.indicator_of_mem hx]
    simp [hx]
  · simp only [S, Set.mem_ofPred_eq] at hx
    rw [Set.indicator_of_notMem hx]
    simp [hx]

/-- As `s → +∞`, the accelerated-rate sample-size exponents in `accelRate rBeta γ s` converge to
`(-γ, -(rBeta - γ))`, matching the multiplicative rate `m ^ (-(rBeta - γ)) * n ^ (-γ)` in
`\label{rem.synergistic}` (`main.tex:605, 608`). -/
theorem tendsto_accelRate_exponents_atTop (rBeta γ : ℝ) :
    Tendsto (fun s : ℝ ↦ -γ * (rBeta - s) / (γ - s)) atTop (𝓝 (-γ)) ∧
      Tendsto (fun s : ℝ ↦ -s * (γ - rBeta) / (γ - s)) atTop (𝓝 (-(rBeta - γ))) := by
  have hsub : Tendsto (fun s : ℝ ↦ γ / s - 1) atTop (𝓝 (0 - 1)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).sub tendsto_const_nhds
  have hsub_ne : (0 - 1 : ℝ) ≠ 0 := by norm_num
  have h1 : Tendsto (fun s : ℝ ↦ (-γ * (rBeta / s - 1)) / (γ / s - 1)) atTop
      (𝓝 ((-γ * (0 - 1)) / (0 - 1))) :=
    ((tendsto_const_nhds.mul
      ((tendsto_const_nhds.div_atTop tendsto_id).sub tendsto_const_nhds))).div hsub hsub_ne
  have h2 : Tendsto (fun s : ℝ ↦ -(γ - rBeta) / (γ / s - 1)) atTop (𝓝 (-(γ - rBeta) / (0 - 1))) :=
    tendsto_const_nhds.div hsub hsub_ne
  have hlim1 : (-γ * (0 - 1)) / (0 - 1) = -γ := by ring
  have hlim2 : -(γ - rBeta) / (0 - 1) = -(rBeta - γ) := by ring
  rw [hlim1] at h1
  rw [hlim2] at h2
  refine ⟨h1.congr' ?_, h2.congr' ?_⟩
  · filter_upwards [eventually_gt_atTop (max |γ| 0)] with s hs
    have hs_pos : 0 < s := (le_max_right _ _).trans_lt hs
    have hgs : γ - s ≠ 0 := by
      have : γ < s := (le_abs_self γ).trans_lt ((le_max_left _ _).trans_lt hs)
      linarith
    have hgs' : γ / s - 1 ≠ 0 := by
      rw [div_sub_one hs_pos.ne']
      exact div_ne_zero hgs hs_pos.ne'
    field_simp [hs_pos.ne', hgs, hgs']
  · filter_upwards [eventually_gt_atTop (max |γ| 0)] with s hs
    have hs_pos : 0 < s := (le_max_right _ _).trans_lt hs
    have hgs : γ - s ≠ 0 := by
      have : γ < s := (le_abs_self γ).trans_lt ((le_max_left _ _).trans_lt hs)
      linarith
    have hgs' : γ / s - 1 ≠ 0 := by
      rw [div_sub_one hs_pos.ne']
      exact div_ne_zero hgs hs_pos.ne'
    field_simp [hs_pos.ne', hgs, hgs']

/-- As `s → +∞`, the upper threshold exponent `γ / s` tends to `0`, so for `0 < γ < r_β` the
acceleration window `[n ^ (γ / s), n]` approaches `[1, n]` (`main.tex:610`). -/
theorem tendsto_accel_upper_exponent_atTop (γ : ℝ) :
    Tendsto (fun s : ℝ ↦ γ / s) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_id

end SynergisticComparison

/-! ### 4. Joint non-vacuity of all main minimax upper and lower bound theorems -/

section JointNonVacuity

/-- Simultaneous non-vacuous instantiation of `cor_upper_bound_one_sample_P`,
`th_upper_bound_two_sample`, `th_upper_bound_two_sample_accel`, and `lower_bound_minimax` on a
single shared 1D domain model (`d = 1`, `β = 1/2`, `L = 2`, `α = 1`, `ν = 1`, `τ = 2`,
`P_ε = gaussianReal 0 1`, nonconstant Hölder function `f* ∈ holderBall 1 2 (1/2)`, and
1D symmetric product Pareto measures `P = symProdParetoMeasure 1 (1/4) 2` and
`Q = symProdParetoMeasure 1 1 2`), yielding `γ*(P, Q) = 4/5`, `s*(Q, Q) = 1/2`, `r_β = 1/2`,
supercritical admissible `(γ, s) = (3/4, 1/3)`, joint `boundedIndicesClass` membership, and an
explicit finite `isAccelRegime` pair `(n, m)` with strictly positive `minimaxRate` and
`lowerRate`. -/
theorem joint_main_theorems_nonvacuous :
    ∃ (D θ : ℝ) (P Q : Measure (EuclideanSpace ℝ (Fin 1))) (P_ε : Measure ℝ)
      (f_star : EuclideanSpace ℝ (Fin 1) → ℝ)
      (N₁ : ℕ) (C₁ : ℝ)
      (N₂ : ℕ) (K₂ C₂ : ℝ)
      (N₃ : ℕ) (C₃ : ℝ)
      (C₀ : ℝ),
      0 < D ∧ 1 ≤ θ ∧
      max (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1))
        (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1))⁻¹ < θ ∧
      IsSubExpNoise 1 1 P_ε ∧
      f_star ∈ holderBall 1 2 (1 / 2 : ℝ) ∧
      (∃ x y, f_star x ≠ f_star y) ∧
      InLocalMassClass D θ P ∧
      InLocalMassClass D θ Q ∧
      (P, Q) ∈ boundedIndicesClass 1 D θ (3 / 4) (1 / 3) ∧
      integrabilityIndex P Q = ENNReal.ofReal (4 / 5) ∧
      integrabilityIndex Q Q = ENNReal.ofReal (1 / 2) ∧
      ENNReal.ofReal (3 / 4 : ℝ) < integrabilityIndex P Q ∧
      ENNReal.ofReal (1 / 3 : ℝ) < integrabilityIndex Q Q ∧
      IsSupercritical (smoothnessRate 1 (1 / 2)) (3 / 4) (1 / 3) ∧
      max 3 (2 * 1) ≤ N₁ ∧ 0 < C₁ ∧
      max 3 (2 * 1) ≤ N₂ ∧ 1 ≤ K₂ ∧ 0 < C₂ ∧
      max 3 (2 * 1) ≤ N₃ ∧ 0 < C₃ ∧
      0 < C₀ ∧
      (∃ n m : ℕ, N₃ ≤ n ∧ N₃ ≤ m ∧
        isAccelRegime (smoothnessRate 1 (1 / 2)) (3 / 4) (1 / 3) n m ∧
        0 < minimaxRate P Q (1 / 2) (3 / 4) (1 / 3) n m ∧
        0 < lowerRate 1 (1 / 2) (3 / 4) (1 / 3) n m) ∧
      (∀ {n : ℕ}, N₁ ≤ n →
        ∀ {Ω : Type} [MeasurableSpace Ω]
          {X : Fin n → Ω → EuclideanSpace ℝ (Fin 1)} {ε Y : Fin n → Ω → ℝ} {μ : Measure Ω},
          IsRegressionSample 1 n P P_ε f_star X ε Y μ →
          let r := min (3 / 4 : ℝ) (smoothnessRate 1 (1 / 2))
          let ℓ := Nat.ceil (constV 1 2 * Real.log (n : ℝ))
          μ.real {ω |
            C₁ * (transferFn P Q r).toReal * (Real.log (n : ℝ) / (n : ℝ)) ^ r ≤
              ∫ x, (oneSampleLocalKNN n ℓ (1 / 2) 1
                (fun i ↦ X i ω) (fun i ↦ Y i ω) x - f_star x) ^ 2 ∂Q} ≤
            3 * (n : ℝ) ^ (1 - (2 : ℝ))) ∧
      (∀ {n m : ℕ}, N₂ ≤ n → N₂ ≤ m →
        ∀ {Ω : Type} [MeasurableSpace Ω]
          {X₁ : Fin n → Ω → EuclideanSpace ℝ (Fin 1)} {ε₁ Y₁ : Fin n → Ω → ℝ}
          {X₂ : Fin m → Ω → EuclideanSpace ℝ (Fin 1)} {ε₂ Y₂ : Fin m → Ω → ℝ} {μ : Measure Ω},
          IsRegressionSample 1 n P P_ε f_star X₁ ε₁ Y₁ μ →
          IsRegressionSample 1 m Q P_ε f_star X₂ ε₂ Y₂ μ →
          μ.real {ω |
            C₂ * minimaxRate P Q (1 / 2) (3 / 4) (1 / 3) n m ≤
              ∫ x, (twoSampleFallbackKNN n m (1 / 2) 2 K₂
                (fun i ↦ X₁ i ω) (fun i ↦ Y₁ i ω) (fun j ↦ X₂ j ω) (fun j ↦ Y₂ j ω) x -
                f_star x) ^ 2 ∂Q} ≤
            3 * (n : ℝ) ^ (1 - (2 : ℝ)) + 3 * (m : ℝ) ^ (1 - (2 : ℝ))) ∧
      (∀ {n m : ℕ}, N₃ ≤ n → N₃ ≤ m →
        isAccelRegime (smoothnessRate 1 (1 / 2)) (3 / 4) (1 / 3) n m →
        ∀ {Ω : Type} [MeasurableSpace Ω]
          {X₁ : Fin n → Ω → EuclideanSpace ℝ (Fin 1)} {ε₁ Y₁ : Fin n → Ω → ℝ}
          {X₂ : Fin m → Ω → EuclideanSpace ℝ (Fin 1)} {ε₂ Y₂ : Fin m → Ω → ℝ} {μ : Measure Ω},
          IsRegressionSample 1 n P P_ε f_star X₁ ε₁ Y₁ μ →
          IsRegressionSample 1 m Q P_ε f_star X₂ ε₂ Y₂ μ →
          let ℓ := Nat.ceil (constV 1 2 * Real.log ((n : ℝ) * m))
          μ.real {ω |
            C₃ * minimaxRate P Q (1 / 2) (3 / 4) (1 / 3) n m ≤
              ∫ x, (twoSampleLocalKNN n m ℓ ℓ (1 / 2) 1 1
                (fun i ↦ X₁ i ω) (fun i ↦ Y₁ i ω) (fun j ↦ X₂ j ω) (fun j ↦ Y₂ j ω) x -
                f_star x) ^ 2 ∂Q} ≤
            3 * (n : ℝ) ^ (1 - (2 : ℝ)) + 3 * (m : ℝ) ^ (1 - (2 : ℝ))) ∧
      (∀ n m : ℕ, 1 < max n m →
        ENNReal.ofReal (C₀ * lowerRate 1 (1 / 2) (3 / 4) (1 / 3) n m) ≤
          ⨅ (est : ((Fin n → EuclideanSpace ℝ (Fin 1) × ℝ) ×
              (Fin m → EuclideanSpace ℝ (Fin 1) × ℝ)) →
              EuclideanSpace ℝ (Fin 1) → ℝ)
            (_ : Measurable (Function.uncurry est)),
            ⨆ (PQ : Measure (EuclideanSpace ℝ (Fin 1)) × Measure (EuclideanSpace ℝ (Fin 1)))
              (_ : PQ ∈ boundedIndicesClass 1 D θ (3 / 4) (1 / 3))
              (f : EuclideanSpace ℝ (Fin 1) → ℝ) (_ : f ∈ holderBall 1 2 (1 / 2 : ℝ)),
              ∫⁻ ω, (∫⁻ x, ENNReal.ofReal ((est ω x - f x) ^ 2) ∂PQ.2)
                ∂(twoSampleRegressionLaw 1 n m PQ.1 PQ.2 P_ε f)) := by
  let D : ℝ := 1
  let θ : ℝ := 5
  let P : Measure (EuclideanSpace ℝ (Fin 1)) := symProdParetoMeasure 1 (1 / 4) 2
  let Q : Measure (EuclideanSpace ℝ (Fin 1)) := symProdParetoMeasure 1 1 2
  let P_ε : Measure ℝ := gaussianReal 0 (Real.toNNReal ((1 : ℝ) ^ 2))
  have hD : 0 < D := by norm_num
  have hθ_ge : 1 ≤ θ := by norm_num
  have hvol : volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) = 2 := by
    have _hne : Nonempty (Fin 1) := ⟨0⟩
    rw [MeasureTheory.measureReal_def, EuclideanSpace.volume_closedBall]
    simp only [Fintype.card_fin, Nat.cast_one, one_div, pow_one, ENNReal.ofReal_one, one_mul]
    have hgamma : Real.Gamma ((2 : ℝ)⁻¹ + 1) = √Real.pi / 2 := by
      rw [Real.Gamma_add_one (by norm_num : (2 : ℝ)⁻¹ ≠ 0),
        show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, Real.Gamma_one_half_eq]
      ring
    rw [hgamma]
    have hval : √Real.pi / (√Real.pi / 2) = 2 := by
      have hpi_ne : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp [hpi_ne]
    rw [hval, ENNReal.toReal_ofReal (by norm_num)]
  have hθ_lt : max (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1))
      (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1))⁻¹ < θ := by
    rw [hvol]
    norm_num [θ]
  have hε : IsSubExpNoise 1 1 P_ε := isSubExpNoise_gaussianReal zero_lt_one zero_lt_one
  obtain ⟨_, f_star, hf_mem, _, x₀, y₀, hf_ne⟩ := holderBall_one_two_half_nonempty_nontrivial
  have hD_P : ((1 / 4 : ℝ) / (2 * 2)) ^ 1 ≤ D := by norm_num [D]
  have hD_Q : ((1 : ℝ) / (2 * 2)) ^ 1 ≤ D := by norm_num [D]
  have hθ_Q : max (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1))
      (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1))⁻¹ *
      (1 + (2 : ℝ)⁻¹) ^ (((1 : ℕ) : ℝ) * ((1 : ℝ) + 1)) ≤ θ := by
    rw [hvol]
    norm_num [θ]
  have hθ_P : max (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1))
      (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1))⁻¹ *
      (1 + (2 : ℝ)⁻¹) ^ (((1 : ℕ) : ℝ) * ((1 / 4 : ℝ) + 1)) ≤ θ := by
    have h15 : (1 + (2 : ℝ)⁻¹) ^ (((1 : ℕ) : ℝ) * ((1 / 4 : ℝ) + 1)) ≤
        (1 + (2 : ℝ)⁻¹) ^ (((1 : ℕ) : ℝ) * ((1 : ℝ) + 1)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    exact (mul_le_mul_of_nonneg_left h15 (by positivity)).trans hθ_Q
  have hP : InLocalMassClass D θ P :=
    inLocalMassClass_symProdParetoMeasure zero_lt_one (by norm_num) (by norm_num) hD_P hθ_P
  have hQ : InLocalMassClass D θ Q :=
    inLocalMassClass_symProdParetoMeasure zero_lt_one zero_lt_one (by norm_num) hD_Q hθ_Q
  have hidx_PQ : integrabilityIndex P Q = ENNReal.ofReal (4 / 5) := by
    rw [integrabilityIndex_symProdParetoMeasure zero_lt_one (by norm_num) zero_lt_one
      (by norm_num) (by norm_num)]
    norm_num
  have hidx_QQ : integrabilityIndex Q Q = ENNReal.ofReal (1 / 2) := by
    rw [integrabilityIndex_symProdParetoMeasure zero_lt_one zero_lt_one zero_lt_one
      (by norm_num) (by norm_num)]
    norm_num
  have hPQ_mem : (P, Q) ∈ boundedIndicesClass 1 D θ (3 / 4) (1 / 3) := by
    refine ⟨hP, hQ, ?_, ?_⟩
    · rw [hidx_PQ]; exact ENNReal.ofReal_le_ofReal (by norm_num)
    · rw [hidx_QQ]; exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hγ_lt : ENNReal.ofReal (3 / 4 : ℝ) < integrabilityIndex P Q := by
    rw [hidx_PQ]; exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
  have hs_lt : ENNReal.ofReal (1 / 3 : ℝ) < integrabilityIndex Q Q := by
    rw [hidx_QQ]; exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
  have hrBeta : smoothnessRate 1 (1 / 2) = 1 / 2 := by norm_num [smoothnessRate_def]
  have hsup : IsSupercritical (smoothnessRate 1 (1 / 2)) (3 / 4) (1 / 3) := by
    rw [hrBeta, isSupercritical_iff]
    norm_num
  obtain ⟨N₁, C₁, hN₁, hC₁, hmain₁⟩ := cor_upper_bound_one_sample_P (d := 1) le_rfl
    hD (zero_lt_one.trans_le hθ_ge) hε (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨N₂, K₂, C₂, hN₂, hK₂, hC₂, hmain₂⟩ := th_upper_bound_two_sample (d := 1) le_rfl
    hD (zero_lt_one.trans_le hθ_ge) hε (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨N₃, C₃, hN₃, hC₃, hmain₃⟩ := th_upper_bound_two_sample_accel (d := 1) le_rfl
    hD (zero_lt_one.trans_le hθ_ge) hε (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (0 : ℝ) < 1 / 3)
  obtain ⟨C₀, hC₀, hlower⟩ := lower_bound_minimax (d := 1) le_rfl (L := 2) (D := D) (θ := θ)
    (β := 1 / 2) (γ := 3 / 4) (s := 1 / 3) (by norm_num) hD hθ_lt (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (v := Real.toNNReal ((1 : ℝ) ^ 2)) (by norm_num)
  have _hP_prob := hP.isProbabilityMeasure
  have _hQ_prob := hQ.isProbabilityMeasure
  refine ⟨D, θ, P, Q, P_ε, f_star, N₁, C₁, N₂, K₂, C₂, N₃, C₃, C₀,
    hD, hθ_ge, hθ_lt, hε, hf_mem, ⟨x₀, y₀, hf_ne⟩, hP, hQ, hPQ_mem, hidx_PQ, hidx_QQ,
    hγ_lt, hs_lt, hsup, hN₁, hC₁, hN₂, hK₂, hC₂, hN₃, hC₃, hC₀, ?_, ?_, ?_, ?_, hlower⟩
  · refine ⟨N₃, N₃, le_rfl, le_rfl, ?_, ?_, ?_⟩
    · have hN3_ge1 : (1 : ℝ) ≤ N₃ := by
        exact_mod_cast (by omega : 1 ≤ N₃)
      have hpow : (N₃ : ℝ) ≤ (N₃ : ℝ) ^ ((3 / 4 : ℝ) / (1 / 3)) :=
        (Real.rpow_one _).symm.trans_le
          (Real.rpow_le_rpow_of_exponent_le hN3_ge1 (by norm_num))
      refine ⟨by norm_num, by norm_num, isSupercritical_iff.mp hsup, Or.inl ⟨le_rfl, hpow⟩⟩
    · have hnm2 : 2 ≤ N₃ * N₃ := by
        have : 3 ≤ N₃ := (le_max_left 3 (2 * 1)).trans hN₃
        nlinarith
      exact minimaxRate_pos_of_lt_top hP hQ hnm2 (by norm_num) (by norm_num) (by norm_num)
        (transferFn_lt_top_of_lt_integrabilityIndex (by norm_num) hγ_lt)
        (transferFn_lt_top_of_lt_integrabilityIndex (by norm_num) hs_lt)
    · have hN3_3 : 3 ≤ N₃ := (le_max_left 3 (2 * 1)).trans hN₃
      exact lowerRate_pos (d := 1) (β := 1 / 2) (γ := 3 / 4) (s := 1 / 3) (n := N₃) (m := N₃)
        (by norm_num) (by norm_num) (by omega)
  · intro n hn Ω _ X ε Y μ hreg
    exact hmain₁ hP hQ hn (by norm_num) hγ_lt hf_mem hreg
  · intro n m hn hm Ω _ X₁ ε₁ Y₁ X₂ ε₂ Y₂ μ hreg₁ hreg₂
    exact hmain₂ hP hQ hn hm (by norm_num) hγ_lt (by norm_num) hs_lt hf_mem hreg₁ hreg₂
  · intro n m hn hm hacc Ω _ X₁ ε₁ Y₁ X₂ ε₂ Y₂ μ hreg₁ hreg₂
    exact hmain₃ hP hQ hn hm hacc hγ_lt hs_lt hf_mem hreg₁ hreg₂

end JointNonVacuity

/-! ### 5. Swapped-exponent typo in figure acceleration regions -/

section FigureSwappedExponents

/-- Counterexample refuting the swapped-exponent accelerated rate formula
`n ^ (-s * (γ - r_β) / (γ - s)) * m ^ (-γ * (r_β - s) / (γ - s))` printed in the red
acceleration region of `glob_regimes_nm.pdf`, `regimes_log_accel.pdf`, and
`regimes_accel_log_path.pdf` (compare Theorem 1, Theorem 3, and Section 3.2): at
`(γ, s, β, d, n, m) = (1, 2 / 5, 1 / 2, 1, 64, 4096)`, `isAccelRegime` holds, while the true
accelerated rate `accelRate (smoothnessRate 1 (1 / 2)) 1 (2 / 5) 64 4096 = 1 / 32` is strictly
smaller than the printed swapped-exponent expression `1 / 16`. -/
theorem counterexample_figure_accel_swapped_exponents :
    ∃ (γ s β : ℝ) (d n m : ℕ),
      0 < s ∧ s < smoothnessRate d β ∧ smoothnessRate d β < γ ∧
      0 < β ∧ 0 < d ∧ 1 < n ∧ 1 < m ∧
      isAccelRegime (smoothnessRate d β) γ s n m ∧
      accelRate (smoothnessRate d β) γ s n m <
        (n : ℝ) ^ (-s * (γ - smoothnessRate d β) / (γ - s)) *
          (m : ℝ) ^ (-γ * (smoothnessRate d β - s) / (γ - s)) ∧
      accelRate (smoothnessRate d β) γ s n m ≠
        (n : ℝ) ^ (-s * (γ - smoothnessRate d β) / (γ - s)) *
          (m : ℝ) ^ (-γ * (smoothnessRate d β - s) / (γ - s)) := by
  refine ⟨1, 2 / 5, 1 / 2, 1, 64, 4096, ?_⟩
  have hr : smoothnessRate 1 (1 / 2) = 1 / 2 := by norm_num [smoothnessRate_def]
  have hpow64 : (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
  have hpow4096 : (4096 : ℝ) = (2 : ℝ) ^ (12 : ℕ) := by norm_num
  have h64_upper : (4096 : ℝ) ≤ (64 : ℝ) ^ ((1 : ℝ) / (2 / 5)) := by
    rw [hpow64, ← Real.rpow_natCast (2 : ℝ) 6, ← Real.rpow_mul (by norm_num)]
    norm_num [show (6 : ℝ) * (1 / (2 / 5 : ℝ)) = ((15 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hacc : isAccelRegime (1 / 2) 1 (2 / 5) 64 4096 := by
    rw [isAccelRegime_def]
    refine ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, h64_upper⟩⟩
  have htrue : accelRate (1 / 2) 1 (2 / 5) 64 4096 = 1 / 32 := by
    rw [accelRate_def, hpow64, hpow4096,
      ← Real.rpow_natCast (2 : ℝ) 6, ← Real.rpow_natCast (2 : ℝ) 12,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_add (by norm_num)]
    norm_num [show (6 : ℝ) * (-1 * (1 / 2 - 2 / 5) / (1 - 2 / 5)) +
        12 * (-(2 / 5) * (1 - 1 / 2) / (1 - 2 / 5)) = -((5 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  have hswap :
      (64 : ℝ) ^ (-(2 / 5) * (1 - (1 / 2 : ℝ)) / (1 - 2 / 5)) *
        (4096 : ℝ) ^ (-1 * ((1 / 2 : ℝ) - 2 / 5) / (1 - 2 / 5)) = 1 / 16 := by
    rw [hpow64, hpow4096,
      ← Real.rpow_natCast (2 : ℝ) 6, ← Real.rpow_natCast (2 : ℝ) 12,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_add (by norm_num)]
    norm_num [show (6 : ℝ) * (-(2 / 5) * (1 - (1 / 2 : ℝ)) / (1 - 2 / 5)) +
        12 * (-1 * ((1 / 2 : ℝ) - 2 / 5) / (1 - 2 / 5)) = -((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  rw [hr]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hacc, by norm_num [htrue, hswap], by norm_num [htrue, hswap]⟩

end FigureSwappedExponents

/-! ### 6. Self-integrability index under unbounded support (`main.tex:689`) -/

section SelfIntegrabilityIndex

private lemma transferFn_self_eq_top_of_density_pos_eq_top {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {p : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hp_meas : Measurable p)
    (hp_le : volume.withDensity p ≤ P)
    (hlower : ∀ γ : ℝ, ∫⁻ x, (p x)⁻¹ ^ γ ∂(volume.withDensity p) ≤ transferFn P P γ)
    (hvol : volume {x : EuclideanSpace ℝ (Fin d) | 0 < p x ∧ p x < ⊤} = ⊤)
    {γ : ℝ} (hγ : 1 < γ) : transferFn P P γ = ⊤ := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := {x | 0 < p x ∧ p x < ⊤}
  have hpoint : ∀ x ∈ S, (1 : ℝ≥0∞) ≤ p x + p x * (p x)⁻¹ ^ γ := by
    intro x ⟨hx0, hxtop⟩
    let r : ℝ := (p x).toReal
    have hr_pos : 0 < r := ENNReal.toReal_pos hx0.ne' hxtop.ne
    have hpx : p x = ENNReal.ofReal r := (ENNReal.ofReal_toReal hxtop.ne).symm
    rcases le_or_gt 1 r with hr1 | hr1
    · exact le_trans (by simpa [hpx] using ENNReal.ofReal_le_ofReal hr1) le_self_add
    · have hinv : 1 < r⁻¹ := (one_lt_inv₀ hr_pos).mpr hr1
      have hrpow_gt : 1 < r⁻¹ ^ (γ - 1) := Real.one_lt_rpow hinv (sub_pos.mpr hγ)
      have hterm : r * (r⁻¹) ^ γ = r⁻¹ ^ (γ - 1) := by
        nth_rw 1 [show γ = 1 + (γ - 1) by ring]
        rw [Real.rpow_add (inv_pos.mpr hr_pos), Real.rpow_one,
          ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]
      have hprod : (1 : ℝ≥0∞) ≤ p x * (p x)⁻¹ ^ γ := by
        rw [hpx, ← ENNReal.ofReal_inv_of_pos hr_pos,
          ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hr_pos),
          ← ENNReal.ofReal_mul hr_pos.le, hterm]
        simpa using ENNReal.ofReal_le_ofReal hrpow_gt.le
      exact hprod.trans le_add_self
  have hwd : ∫⁻ x, (p x)⁻¹ ^ γ ∂(volume.withDensity p) =
      ∫⁻ x, p x * (p x)⁻¹ ^ γ ∂volume :=
    lintegral_withDensity_eq_lintegral_mul₀ hp_meas.aemeasurable
      ((hp_meas.inv).pow_const γ).aemeasurable
  have hsum_top : ⊤ ≤ P Set.univ + transferFn P P γ := by
    calc ⊤ = volume S := hvol.symm
      _ = ∫⁻ _ in S, (1 : ℝ≥0∞) ∂volume := by simp
      _ ≤ ∫⁻ x in S, (p x + p x * (p x)⁻¹ ^ γ) ∂volume :=
        setLIntegral_mono (hp_meas.add (hp_meas.mul ((hp_meas.inv).pow_const γ))) hpoint
      _ = (∫⁻ x in S, p x ∂volume) + ∫⁻ x in S, p x * (p x)⁻¹ ^ γ ∂volume :=
        lintegral_add_left hp_meas _
      _ ≤ (∫⁻ x, p x ∂volume) + ∫⁻ x, p x * (p x)⁻¹ ^ γ ∂volume :=
        add_le_add (setLIntegral_le_lintegral _ _) (setLIntegral_le_lintegral _ _)
      _ = (volume.withDensity p) Set.univ +
          ∫⁻ x, (p x)⁻¹ ^ γ ∂(volume.withDensity p) := by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hwd]
      _ ≤ P Set.univ + transferFn P P γ :=
        add_le_add (hp_le Set.univ) (hlower γ)
  rw [measure_univ] at hsum_top
  refine eq_top_iff.mpr (by_contra fun hlt ↦ ?_)
  have hne : transferFn P P γ ≠ ⊤ := fun heq ↦ hlt (by simp [heq])
  have hfin : (1 : ℝ≥0∞) + transferFn P P γ < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, lt_top_iff_ne_top.mpr hne⟩
  exact hfin.not_ge hsum_top

private lemma le_one_of_forall_gt_one_le {a : ℝ≥0∞}
    (h : ∀ γ : ℝ, 1 < γ → a ≤ ENNReal.ofReal γ) : a ≤ 1 := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hle : a ≤ ENNReal.ofReal (1 + (ε : ℝ)) :=
    h (1 + ε) (by exact_mod_cast lt_add_of_pos_right 1 hε)
  rwa [ENNReal.ofReal_add zero_le_one ε.coe_nonneg, ENNReal.ofReal_one, ENNReal.ofReal_coe_nnreal]
    at hle

/-- Sharp repair of Section 4.1 (`main.tex:689`) in general measure-theoretic form: if `P` is a
probability measure on `EuclideanSpace ℝ (Fin d)` whose Radon–Nikodym derivative `P.rnDeriv volume`
is positive on a set of infinite Lebesgue measure, then `integrabilityIndex P P ≤ 1`. -/
theorem integrabilityIndex_self_le_one_of_volume_pos_eq_top {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    (hvol : volume {x : EuclideanSpace ℝ (Fin d) | 0 < P.rnDeriv volume x} = ⊤) :
    integrabilityIndex P P ≤ 1 := by
  refine le_one_of_forall_gt_one_le fun γ hγ ↦ ?_
  refine integrabilityIndex_le_of_transferFn_eq_top (by positivity) ?_
  let p := P.rnDeriv volume
  have hp_meas : Measurable p := Measure.measurable_rnDeriv P volume
  have hp_le : volume.withDensity p ≤ P := Measure.withDensity_rnDeriv_le P volume
  have hp_int_lt : ∫⁻ x, p x ∂volume ≠ ⊤ := by
    have hle : ∫⁻ x, p x ∂volume ≤ P Set.univ := by
      simpa [withDensity_apply _ MeasurableSet.univ] using hp_le Set.univ
    exact (hle.trans_lt (by simp)).ne
  have hae_lt : volume {x | ¬ p x < ⊤} = 0 := ae_iff.mp (ae_lt_top hp_meas hp_int_lt)
  have hS_vol : volume {x : EuclideanSpace ℝ (Fin d) | 0 < p x ∧ p x < ⊤} = ⊤ := by
    have hsub : {x : EuclideanSpace ℝ (Fin d) | 0 < p x} ⊆
        {x | 0 < p x ∧ p x < ⊤} ∪ {x | ¬ p x < ⊤} := fun x hx ↦
      by_cases (fun hlt : p x < ⊤ ↦ Or.inl ⟨hx, hlt⟩) (fun hn ↦ Or.inr hn)
    have hle : volume {x : EuclideanSpace ℝ (Fin d) | 0 < p x} ≤
        volume {x | 0 < p x ∧ p x < ⊤} + volume {x | ¬ p x < ⊤} :=
      (measure_mono hsub).trans (measure_union_le _ _)
    rw [hvol, hae_lt, add_zero] at hle
    exact eq_top_iff.mpr hle
  refine transferFn_self_eq_top_of_density_pos_eq_top P hp_meas hp_le (fun γ' ↦ ?_) hS_vol hγ
  rw [transferFn_def]
  exact lintegral_mono' hp_le le_rfl

/-- If `0 < d` and a probability measure `P` on `EuclideanSpace ℝ (Fin d)` has a
`volume`-almost-everywhere positive Radon–Nikodym derivative, then `integrabilityIndex P P ≤ 1`. -/
theorem integrabilityIndex_self_le_one_of_ae_pos {d : ℕ} (hd : 0 < d)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    (hae : ∀ᵐ x ∂volume, 0 < P.rnDeriv volume x) :
    integrabilityIndex P P ≤ 1 := by
  refine integrabilityIndex_self_le_one_of_volume_pos_eq_top P ?_
  let i₀ : Fin d := ⟨0, hd⟩
  let pts : ℕ → EuclideanSpace ℝ (Fin d) :=
    fun k ↦ (WithLp.equiv 2 (Fin d → ℝ)).symm (fun _ ↦ 3 * (k : ℝ))
  have hpair : Pairwise (Function.onFun Disjoint fun k ↦ Metric.closedBall (pts k) 1) := by
    intro j k hjk
    rw [Function.onFun, Set.disjoint_left]
    intro y hyj hyk
    have hj0 : |y i₀ - 3 * (j : ℝ)| ≤ 1 := by
      have hcoord : ‖(y - pts j).ofLp i₀‖ ≤ ‖y - pts j‖ :=
        PiLp.norm_apply_le (y - pts j) i₀
      simpa [pts, Real.norm_eq_abs, dist_eq_norm] using hcoord.trans hyj
    have hk0 : |y i₀ - 3 * (k : ℝ)| ≤ 1 := by
      have hcoord : ‖(y - pts k).ofLp i₀‖ ≤ ‖y - pts k‖ :=
        PiLp.norm_apply_le (y - pts k) i₀
      simpa [pts, Real.norm_eq_abs, dist_eq_norm] using hcoord.trans hyk
    have hdiff : |(3 : ℝ) * (j : ℝ) - 3 * (k : ℝ)| ≤ 2 := by
      calc |(3 : ℝ) * (j : ℝ) - 3 * (k : ℝ)|
          = |(y i₀ - 3 * (k : ℝ)) - (y i₀ - 3 * (j : ℝ))| := by ring_nf
        _ ≤ |y i₀ - 3 * (k : ℝ)| + |y i₀ - 3 * (j : ℝ)| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add hk0 hj0
        _ = 2 := by norm_num
    have h1 : (1 : ℝ) ≤ |(j : ℝ) - (k : ℝ)| := by
      rcases lt_or_gt_of_ne hjk with h | h
      · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
        rw [abs_of_neg (by linarith)]
        linarith
      · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
        rw [abs_of_pos (by linarith)]
        linarith
    have h3 : (3 : ℝ) ≤ |(3 : ℝ) * (j : ℝ) - 3 * (k : ℝ)| := by
      rw [show (3 : ℝ) * (j : ℝ) - 3 * (k : ℝ) = 3 * ((j : ℝ) - (k : ℝ)) by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      linarith
    linarith
  have hpos_ball : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ 0 :=
    (Metric.measure_closedBall_pos volume 0 zero_lt_one).ne'
  have hball_eq : ∀ k : ℕ,
      volume (Metric.closedBall (pts k) 1) =
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    intro k
    rw [Measure.addHaar_closedBall volume (pts k) zero_le_one,
      Measure.addHaar_closedBall volume 0 zero_le_one]
  have huniv_top : (volume (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) = ⊤ := by
    refine eq_top_iff.mpr ?_
    calc ⊤ = ∑' _ : ℕ, volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
          (ENNReal.tsum_const_eq_top_of_ne_zero hpos_ball).symm
      _ = ∑' k : ℕ, volume (Metric.closedBall (pts k) 1) := by simp_rw [hball_eq]
      _ = volume (⋃ k : ℕ, Metric.closedBall (pts k) 1) :=
          (measure_iUnion hpair fun _ ↦ measurableSet_closedBall).symm
      _ ≤ volume Set.univ := measure_mono (Set.subset_univ _)
  have hcompl : volume {x : EuclideanSpace ℝ (Fin d) | 0 < P.rnDeriv volume x}ᶜ = 0 :=
    ae_iff.mp hae
  have hle : volume (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ≤
      volume {x : EuclideanSpace ℝ (Fin d) | 0 < P.rnDeriv volume x} +
        volume {x : EuclideanSpace ℝ (Fin d) | 0 < P.rnDeriv volume x}ᶜ := by
    refine (measure_mono (fun x _ ↦ ?_)).trans (measure_union_le _ _)
    exact em _
  rw [huniv_top, hcompl, add_zero] at hle
  exact eq_top_iff.mpr hle

/-- Sharp repair of Section 4.1 (`main.tex:689`) on the paper's local-mass regularity class:
whenever `P ∈ InLocalMassClass D θ P` has unbounded support (`¬ Bornology.IsBounded P.support`),
we have the sharp upper bound `integrabilityIndex P P ≤ 1` (which is attained at `expMeasure 1`). -/
theorem integrabilityIndex_self_le_one {d : ℕ} {D θ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))}
    (hP : InLocalMassClass D θ P) (hunb : ¬ Bornology.IsBounded P.support) :
    integrabilityIndex P P ≤ 1 := by
  have _hprob := hP.isProbabilityMeasure
  have hθ : 0 < θ := hP.theta_pos
  let p := localDensity hP
  have hvol_ball : ∀ x ∈ P.support,
      ENNReal.ofReal ((4 ^ d * θ ^ 3)⁻¹) ≤
        volume (Metric.closedBall x 1 ∩ P.support) := by
    intro x hx
    have hpx_pos : 0 < p x := localDensity_pos_of_mem_support hP hx
    have hlow_x : θ⁻¹ * p x * (1 / 2 : ℝ) ^ d ≤
        P.real (Metric.closedBall x (1 / 2)) :=
      localMass_lower hP hx ⟨by norm_num, by norm_num⟩
    have hup_x : P.real (Metric.closedBall x 1) ≤ θ * p x * (1 : ℝ) ^ d :=
      localMass_upper hP hx ⟨by norm_num, by norm_num⟩
    have hdens_le : ∀ z ∈ Metric.closedBall x (1 / 2) ∩ P.support,
        p z ≤ 2 ^ d * θ ^ 2 * p x := by
      intro z ⟨hz_ball, hz_supp⟩
      have hsub : Metric.closedBall z (1 / 2) ⊆ Metric.closedBall x 1 := by
        intro w hw
        have h1 : dist w z ≤ 1 / 2 := hw
        have h2 : dist z x ≤ 1 / 2 := hz_ball
        exact (dist_triangle w z x).trans (by linarith)
      have hlow_z : θ⁻¹ * p z * (1 / 2 : ℝ) ^ d ≤ P.real (Metric.closedBall z (1 / 2)) :=
        localMass_lower hP hz_supp ⟨by norm_num, by norm_num⟩
      have hmass_le : P.real (Metric.closedBall z (1 / 2)) ≤ P.real (Metric.closedBall x 1) :=
        measureReal_mono hsub
      have hchain : θ⁻¹ * p z * (1 / 2 : ℝ) ^ d ≤ θ * p x :=
        hlow_z.trans (hmass_le.trans (by simpa using hup_x))
      have hmul := mul_le_mul_of_nonneg_left hchain (by positivity : 0 ≤ (2 : ℝ) ^ d * θ)
      have hL : (2 : ℝ) ^ d * θ * (θ⁻¹ * p z * (1 / 2 : ℝ) ^ d) = p z := by
        rw [show (1 / 2 : ℝ) ^ d = ((2 : ℝ) ^ d)⁻¹ by rw [one_div, inv_pow]]
        field_simp [hθ.ne']
      have hR : (2 : ℝ) ^ d * θ * (θ * p x) = 2 ^ d * θ ^ 2 * p x := by ring
      linarith
    have hP_half_eq : P (Metric.closedBall x (1 / 2)) =
        P (Metric.closedBall x (1 / 2) ∩ P.support) := by
      have hsub : Metric.closedBall x (1 / 2) ⊆
          (Metric.closedBall x (1 / 2) ∩ P.support) ∪ P.supportᶜ := fun w hw ↦
        by_cases (fun hs : w ∈ P.support ↦ Or.inl ⟨hw, hs⟩) Or.inr
      refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
      calc P (Metric.closedBall x (1 / 2))
          ≤ P (Metric.closedBall x (1 / 2) ∩ P.support) + P P.supportᶜ :=
            (measure_mono hsub).trans (measure_union_le _ _)
        _ = P (Metric.closedBall x (1 / 2) ∩ P.support) := by
            rw [Measure.measure_compl_support, add_zero]
    have hE_meas : MeasurableSet (Metric.closedBall x (1 / 2) ∩ P.support) :=
      measurableSet_closedBall.inter Measure.isClosed_support.measurableSet
    have hP_half_le : P (Metric.closedBall x (1 / 2)) ≤
        ENNReal.ofReal (2 ^ d * θ ^ 2 * p x) *
          volume (Metric.closedBall x (1 / 2) ∩ P.support) := by
      rw [hP_half_eq]
      have hP_wd : P (Metric.closedBall x (1 / 2) ∩ P.support) =
          (volume.withDensity fun z ↦ ENNReal.ofReal (p z))
            (Metric.closedBall x (1 / 2) ∩ P.support) :=
        congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦
          μ (Metric.closedBall x (1 / 2) ∩ P.support)) (withDensity_localDensity hP)
      rw [hP_wd, withDensity_apply _ hE_meas]
      calc ∫⁻ z in Metric.closedBall x (1 / 2) ∩ P.support, ENNReal.ofReal (p z) ∂volume
          ≤ ∫⁻ _ in Metric.closedBall x (1 / 2) ∩ P.support,
              ENNReal.ofReal (2 ^ d * θ ^ 2 * p x) ∂volume :=
            setLIntegral_mono measurable_const fun z hz ↦ ENNReal.ofReal_le_ofReal (hdens_le z hz)
        _ = ENNReal.ofReal (2 ^ d * θ ^ 2 * p x) *
              volume (Metric.closedBall x (1 / 2) ∩ P.support) := by
            simp
    have hENN_low : ENNReal.ofReal (θ⁻¹ * p x * (1 / 2 : ℝ) ^ d) ≤
        P (Metric.closedBall x (1 / 2)) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
      exact ENNReal.ofReal_le_ofReal hlow_x
    have hdiv := ENNReal.div_le_of_le_mul ((hENN_low.trans hP_half_le).trans_eq (mul_comm _ _))
    have hden_pos : 0 < 2 ^ d * θ ^ 2 * p x := by positivity
    have hquot : ENNReal.ofReal (θ⁻¹ * p x * (1 / 2 : ℝ) ^ d) /
        ENNReal.ofReal (2 ^ d * θ ^ 2 * p x) = ENNReal.ofReal ((4 ^ d * θ ^ 3)⁻¹) := by
      rw [← ENNReal.ofReal_div_of_pos hden_pos]
      congr 1
      rw [show (1 / 2 : ℝ) ^ d = ((2 : ℝ) ^ d)⁻¹ by rw [one_div, inv_pow],
        show (4 : ℝ) ^ d = (2 : ℝ) ^ d * (2 : ℝ) ^ d by
          rw [← mul_pow]; norm_num]
      field_simp [hθ.ne', hpx_pos.ne']
    have hhalf_sub : Metric.closedBall x (1 / 2) ∩ P.support ⊆
        Metric.closedBall x 1 ∩ P.support :=
      Set.inter_subset_inter_left _ (Metric.closedBall_subset_closedBall (by norm_num))
    exact hquot.symm.trans_le (hdiv.trans (measure_mono hhalf_sub))
  have hex_seq : ∃ pts : ℕ → EuclideanSpace ℝ (Fin d),
      (∀ k, pts k ∈ P.support) ∧ ∀ j k, j < k → 2 < dist (pts k) (pts j) := by
    have hstep : ∀ (l : List (EuclideanSpace ℝ (Fin d))),
        ∃ y ∈ P.support, ∀ x ∈ l, 2 < dist y x := by
      intro l
      let R : ℝ := l.toFinset.sum (fun x ↦ ‖x‖ + 2)
      have hnot : ¬ (P.support ⊆ Metric.closedBall 0 R) := fun hsub ↦
        hunb (Metric.isBounded_closedBall.subset hsub)
      rw [Set.not_subset] at hnot
      obtain ⟨y, hy_supp, hy_ball⟩ := hnot
      refine ⟨y, hy_supp, fun x hx ↦ ?_⟩
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hy_ball
      have hle_R : ‖x‖ + 2 ≤ R :=
        Finset.single_le_sum (f := fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ + 2)
          (fun z _ ↦ by positivity) (List.mem_toFinset.mpr hx)
      have htri : ‖y‖ ≤ dist y x + ‖x‖ := by
        simpa [dist_zero_right] using dist_triangle y x 0
      linarith
    choose next hnext_supp hnext_dist using hstep
    let chain : ℕ → List (EuclideanSpace ℝ (Fin d)) :=
      Nat.rec [] (fun _ acc ↦ next acc :: acc)
    have hmem_chain : ∀ j k, j < k → next (chain j) ∈ chain k := by
      intro j k hjk
      induction k with
      | zero => omega
      | succ k ih =>
        change next (chain j) ∈ next (chain k) :: chain k
        rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hlt | rfl
        · exact List.mem_cons_of_mem _ (ih hlt)
        · exact List.mem_cons_self
    exact ⟨fun k ↦ next (chain k), fun k ↦ hnext_supp (chain k),
      fun j k hjk ↦ hnext_dist (chain k) (next (chain j)) (hmem_chain j k hjk)⟩
  obtain ⟨pts, hpts_supp, hpts_dist⟩ := hex_seq
  let E : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun k ↦ Metric.closedBall (pts k) 1 ∩ P.support
  have hE_meas : ∀ k, MeasurableSet (E k) := fun _ ↦
    measurableSet_closedBall.inter Measure.isClosed_support.measurableSet
  have hE_disj : Pairwise (Function.onFun Disjoint E) := by
    intro j k hjk
    rw [Function.onFun, Set.disjoint_left]
    intro y hyj hyk
    have hd_jk : 2 < dist (pts j) (pts k) := by
      rcases lt_or_gt_of_ne hjk with h | h
      · rw [dist_comm]; exact hpts_dist j k h
      · exact hpts_dist k j h
    have htri : dist (pts j) (pts k) ≤ dist (pts j) y + dist y (pts k) :=
      dist_triangle _ _ _
    have h1 : dist (pts j) y ≤ 1 := by rw [dist_comm]; exact hyj.1
    have h2 : dist y (pts k) ≤ 1 := hyk.1
    linarith
  have hc_ne : ENNReal.ofReal ((4 ^ d * θ ^ 3)⁻¹) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hU_top : volume (⋃ k : ℕ, E k) = ⊤ := by
    refine eq_top_iff.mpr ?_
    calc ⊤ = ∑' _ : ℕ, ENNReal.ofReal ((4 ^ d * θ ^ 3)⁻¹) :=
          (ENNReal.tsum_const_eq_top_of_ne_zero hc_ne).symm
      _ ≤ ∑' k : ℕ, volume (E k) :=
          tsum_le_tsum fun k ↦ hvol_ball (pts k) (hpts_supp k)
      _ = volume (⋃ k : ℕ, E k) := (measure_iUnion hE_disj hE_meas).symm
  let q : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (p y)
  have hq_meas : Measurable q := ENNReal.measurable_ofReal.comp (measurable_localDensity hP)
  have hq_eq : volume.withDensity q = P := (withDensity_localDensity hP).symm
  have hS_top : volume {y : EuclideanSpace ℝ (Fin d) | 0 < q y ∧ q y < ⊤} = ⊤ := by
    have hsub : (⋃ k : ℕ, E k) ⊆ {y | 0 < q y ∧ q y < ⊤} := by
      intro y hy
      rw [Set.mem_iUnion] at hy
      obtain ⟨k, _, hy_supp⟩ := hy
      exact ⟨ENNReal.ofReal_pos.mpr (localDensity_pos_of_mem_support hP hy_supp),
        ENNReal.ofReal_lt_top⟩
    exact eq_top_iff.mpr (hU_top.symm.trans_le (measure_mono hsub))
  refine le_one_of_forall_gt_one_le fun γ hγ ↦ ?_
  refine integrabilityIndex_le_of_transferFn_eq_top (by positivity) ?_
  refine transferFn_self_eq_top_of_density_pos_eq_top P hq_meas hq_eq.le (fun γ' ↦ ?_) hS_top hγ
  rw [hq_eq, transferFn_eq_lintegral_localDensity hP hP.absolutelyContinuous]

/-- Counterexample refuting the claim in Section 4.1 (`main.tex:689`) that any self-transfer pair
`(P, P)` with unbounded support satisfies `γ*(P, P) < 1`: for `P = expMeasure 1` (and its
pushforward `Pℝ = P.map coord0Equiv` on `ℝ`), `P` is a probability measure in `InLocalMassClass`
with unbounded support and positive upper-tail mass on every half-line `(R, ∞)`, yet
`integrabilityIndex P P = 1`. -/
theorem counterexample_unbounded_self_index_eq_one :
    let P : Measure (EuclideanSpace ℝ (Fin 1)) := expMeasure 1
    let Pℝ : Measure ℝ := P.map coord0Equiv
    IsProbabilityMeasure P ∧
      IsProbabilityMeasure Pℝ ∧
      HasLebesgueDensity 1 P ∧
      InLocalMassClass 1 (2 * Real.exp 1) P ∧
      ¬ Bornology.IsBounded P.support ∧
      ¬ Bornology.IsBounded Pℝ.support ∧
      (∀ R : ℝ, P {x : EuclideanSpace ℝ (Fin 1) | R < x 0} ≠ 0) ∧
      (∀ R : ℝ, Pℝ (Set.Ioi R) ≠ 0) ∧
      integrabilityIndex P P = 1 ∧
      ¬ (integrabilityIndex P P < 1) := by
  dsimp only
  have hprob : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hprobR : IsProbabilityMeasure ((expMeasure 1).map coord0Equiv) :=
    (Measure.isProbabilityMeasure_map_iff coord0Equiv.measurable.aemeasurable).mpr hprob
  have hdens : HasLebesgueDensity 1 (expMeasure 1) := hasLebesgueDensity_expMeasure zero_lt_one
  have hloc : InLocalMassClass 1 (2 * Real.exp 1) (expMeasure 1) := by
    simpa using inLocalMassClass_expMeasure_two_mul (lam := 1) zero_lt_one
  have hsupp : (expMeasure 1).support = {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0} := by
    rw [expMeasure_def]; simp only [expDensity_def]
    refine support_coord0_Ici (c := 0)
      (fun t ↦ if 0 ≤ t then 1 * Real.exp (-1 * t) else 0)
      (fun t ht ↦ ite_eq_right_iff.mpr fun h ↦ absurd h ht.not_ge) (fun a b ha _ ↦ ?_)
    refine ⟨Real.exp (-b), Real.exp_pos _, fun t ht ↦ ?_⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (ha.trans ht.1) h]
    simpa using Real.exp_le_exp.mpr (by linarith [ht.2])
  have htail : ∀ R : ℝ, (expMeasure 1) {x : EuclideanSpace ℝ (Fin 1) | R < x 0} ≠ 0 := by
    intro R
    let x₀ : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ max R 0 + 1)
    have hx₀_supp : x₀ ∈ (expMeasure 1).support := by
      rw [hsupp]
      change 0 ≤ max R 0 + 1
      linarith [le_max_right R 0]
    have hx₀_mem : x₀ ∈ {x : EuclideanSpace ℝ (Fin 1) | R < x 0} := by
      change R < max R 0 + 1
      linarith [le_max_left R 0]
    have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 1) | R < x 0} :=
      isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0)
    have hfreq : ∃ᶠ u in (𝓝 x₀).smallSets, 0 < (expMeasure 1) u :=
      Measure.mem_support_iff.mp hx₀_supp
    have hev : ∀ᶠ u in (𝓝 x₀).smallSets, u ⊆ {x : EuclideanSpace ℝ (Fin 1) | R < x 0} :=
      Filter.eventually_smallSets_subset.mpr (hopen.mem_nhds hx₀_mem)
    obtain ⟨u, hu_pos, hu_sub⟩ := (hfreq.and_eventually hev).exists
    exact (hu_pos.trans_le (measure_mono hu_sub)).ne'
  have htailR : ∀ R : ℝ, ((expMeasure 1).map coord0Equiv) (Set.Ioi R) ≠ 0 := by
    intro R
    rw [Measure.map_apply coord0Equiv.measurable measurableSet_Ioi]
    have hpre : coord0Equiv ⁻¹' Set.Ioi R = {x : EuclideanSpace ℝ (Fin 1) | R < x 0} := rfl
    rw [hpre]
    exact htail R
  have hunb : ¬ Bornology.IsBounded (expMeasure 1).support := by
    intro hbd
    obtain ⟨C, hC⟩ := hbd.subset_closedBall (0 : EuclideanSpace ℝ (Fin 1))
    let R := max C 0
    have hsub : {x : EuclideanSpace ℝ (Fin 1) | R < x 0} ⊆ (expMeasure 1).supportᶜ := by
      intro x hx hx_supp
      have hdist : dist x 0 ≤ C := hC hx_supp
      have hcoord : |x 0| ≤ dist x 0 := by
        simpa [Real.norm_eq_abs, dist_zero_right] using PiLp.norm_apply_le x 0
      have hx_gt : R < x 0 := hx
      linarith [le_max_left C 0, le_abs_self (x 0)]
    have hzero : (expMeasure 1) {x : EuclideanSpace ℝ (Fin 1) | R < x 0} = 0 :=
      measure_mono_null hsub (Measure.measure_compl_support)
    exact htail R hzero
  have hunbR : ¬ Bornology.IsBounded ((expMeasure 1).map coord0Equiv).support := by
    intro hbd
    obtain ⟨C, hC⟩ := hbd.subset_closedBall (0 : ℝ)
    let R := max C 0
    have hsub : Set.Ioi R ⊆ ((expMeasure 1).map coord0Equiv).supportᶜ := by
      intro t ht ht_supp
      have hdist : |t| ≤ C := by simpa [Real.dist_eq] using hC ht_supp
      have ht_gt : R < t := ht
      linarith [le_max_left C 0, le_abs_self t]
    have hzero : ((expMeasure 1).map coord0Equiv) (Set.Ioi R) = 0 :=
      measure_mono_null hsub (Measure.measure_compl_support)
    exact htailR R hzero
  have hidx : integrabilityIndex (expMeasure 1) (expMeasure 1) = 1 :=
    integrabilityIndex_expMeasure_self zero_lt_one
  refine ⟨hprob, hprobR, hdens, hloc, hunb, hunbR, htail, htailR, hidx, ?_⟩
  rw [hidx]
  exact lt_irrefl 1

end SelfIntegrabilityIndex

/-! ### 7. Strict interior acceleration along `fixedBudgetPath` -/

section FixedBudgetAcceleration

/-- Strict interior acceleration dominance `accelRate < wedgeRate` along `fixedBudgetPath`:
formalizes the interior acceleration bump shown in `bump_accel_linear_log.pdf` and
`regimes_accel_linear.pdf` (Figure `\label{fig.rates.transition.nm}` and Section 3.2) across
both supercritical branches `regionApm` and `regionAmp`. -/
theorem accelRate_lt_wedgeRate_fixedBudgetPath {rBeta γ s B lam : ℝ}
    (hγ : 0 < γ) (hs : 0 < s)
    (hn : 1 < (fixedBudgetPath B lam).1) (hm : 1 < (fixedBudgetPath B lam).2)
    (hacc : isAccelRegimeReal rBeta γ s (fixedBudgetPath B lam).1 (fixedBudgetPath B lam).2)
    (hne₁ : (fixedBudgetPath B lam).1 ≠ (fixedBudgetPath B lam).2)
    (hne₂ : (fixedBudgetPath B lam).2 ≠ (fixedBudgetPath B lam).1 ^ (γ / s)) :
    accelRate rBeta γ s (fixedBudgetPath B lam).1 (fixedBudgetPath B lam).2 <
      wedgeRate rBeta γ s (fixedBudgetPath B lam).1 (fixedBudgetPath B lam).2 := by
  refine accelRate_lt_wedgeRate_of_strict_interior hγ hs hn hm ?_
  rcases isAccelRegimeReal_branch_exclusive hγ hs hn hne₁ hacc with
    ⟨hpm, hnm, hmu, _⟩ | ⟨hmp, hlu, hmn, _⟩
  · exact Or.inl ⟨hpm, hnm, lt_of_le_of_ne hmu hne₂⟩
  · exact Or.inr ⟨hmp, lt_of_le_of_ne hlu hne₂.symm, hmn⟩

/-- Parameterized `regionApm` form of strict interior acceleration dominance along
`fixedBudgetPath`: when `s < rBeta < γ`, `1 < (1 - lam) * B`, `1 < lam * B`, `1 / 2 < lam`, and
`lam * B < ((1 - lam) * B) ^ (γ / s)`, the accelerated rate is strictly below the wedge rate. -/
theorem accelRate_lt_wedgeRate_fixedBudgetPath_Apm {rBeta γ s B lam : ℝ}
    (hs : 0 < s) (hpm : regionApm rBeta γ s)
    (hn : 1 < (fixedBudgetPath B lam).1) (hm : 1 < (fixedBudgetPath B lam).2)
    (hlam : 1 / 2 < lam) (hupper : lam * B < ((1 - lam) * B) ^ (γ / s)) :
    accelRate rBeta γ s (fixedBudgetPath B lam).1 (fixedBudgetPath B lam).2 <
      wedgeRate rBeta γ s (fixedBudgetPath B lam).1 (fixedBudgetPath B lam).2 := by
  have hγ : 0 < γ := hs.trans (hpm.1.trans hpm.2)
  have hB : 0 < B := by
    have hsum : 2 < (fixedBudgetPath B lam).1 + (fixedBudgetPath B lam).2 := by linarith
    simpa [fixedBudgetPath_add] using (by linarith : 0 < (fixedBudgetPath B lam).1 +
      (fixedBudgetPath B lam).2)
  have hlt : (fixedBudgetPath B lam).1 < (fixedBudgetPath B lam).2 := by
    rw [fixedBudgetPath_def]
    exact mul_lt_mul_of_pos_right (by linarith) hB
  have hupper' : (fixedBudgetPath B lam).2 < (fixedBudgetPath B lam).1 ^ (γ / s) := by
    simpa [fixedBudgetPath_def] using hupper
  exact accelRate_lt_wedgeRate_of_strict_interior hγ hs hn hm (Or.inl ⟨hpm, hlt, hupper'⟩)

/-- Non-vacuity witness for `accelRate_lt_wedgeRate_fixedBudgetPath` at
`rBeta = 2 / 3`, `γ = 1`, `s = 1 / 3`, `B = 40`, `lam = 4 / 5` (giving `(n, m) = (8, 32)` and
`accelRate < wedgeRate` as well as `Real.log (accelRate ...) < Real.log (wedgeRate ...)`). -/
theorem exists_accelRate_lt_wedgeRate_fixedBudgetPath :
    ∃ rBeta γ s B lam : ℝ,
      0 < γ ∧ 0 < s ∧
      1 < (fixedBudgetPath B lam).1 ∧ 1 < (fixedBudgetPath B lam).2 ∧
      isAccelRegimeReal rBeta γ s (fixedBudgetPath B lam).1 (fixedBudgetPath B lam).2 ∧
      (fixedBudgetPath B lam).1 ≠ (fixedBudgetPath B lam).2 ∧
      (fixedBudgetPath B lam).2 ≠ (fixedBudgetPath B lam).1 ^ (γ / s) ∧
      accelRate rBeta γ s (fixedBudgetPath B lam).1 (fixedBudgetPath B lam).2 <
        wedgeRate rBeta γ s (fixedBudgetPath B lam).1 (fixedBudgetPath B lam).2 ∧
      Real.log (accelRate rBeta γ s (fixedBudgetPath B lam).1 (fixedBudgetPath B lam).2) <
        Real.log (wedgeRate rBeta γ s (fixedBudgetPath B lam).1 (fixedBudgetPath B lam).2) := by
  refine ⟨2 / 3, 1, 1 / 3, 40, 4 / 5, by norm_num, by norm_num, ?_⟩
  have hn : (fixedBudgetPath 40 (4 / 5)).1 = 8 := by norm_num [fixedBudgetPath_def]
  have hm : (fixedBudgetPath 40 (4 / 5)).2 = 32 := by norm_num [fixedBudgetPath_def]
  have hpow : (8 : ℝ) ^ ((1 : ℝ) / (1 / 3)) = 512 := by
    norm_num [show (1 : ℝ) / (1 / 3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hacc : isAccelRegimeReal (2 / 3) 1 (1 / 3)
      (fixedBudgetPath 40 (4 / 5)).1 (fixedBudgetPath 40 (4 / 5)).2 := by
    rw [isAccelRegimeReal_iff, isSupercritical_iff, hn, hm, hpow]
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  have hdom : accelRate (2 / 3) 1 (1 / 3)
      (fixedBudgetPath 40 (4 / 5)).1 (fixedBudgetPath 40 (4 / 5)).2 <
      wedgeRate (2 / 3) 1 (1 / 3)
      (fixedBudgetPath 40 (4 / 5)).1 (fixedBudgetPath 40 (4 / 5)).2 :=
    accelRate_lt_wedgeRate_fixedBudgetPath (by norm_num) (by norm_num)
      (by linarith) (by linarith) hacc (by linarith) (by rw [hn, hm, hpow]; norm_num)
  have hpos : 0 < accelRate (2 / 3) 1 (1 / 3)
      (fixedBudgetPath 40 (4 / 5)).1 (fixedBudgetPath 40 (4 / 5)).2 :=
    accelRate_pos (by linarith) (by linarith)
  exact ⟨by linarith, by linarith, hacc, by linarith, by rw [hn, hm, hpow]; norm_num,
    hdom, Real.log_lt_log hpos hdom⟩

end FixedBudgetAcceleration

end Papers.arxiv_2603_05897
