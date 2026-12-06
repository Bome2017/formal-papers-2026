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

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Papers.arxiv_2603_12107.DelayStrategies

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp

/-!
# Closed-Form Delay Equilibrium, Asymptotics, and Epidemic Burden

Formalization of Sections 4.1 and 4.2 of Connor D. Olson and Timothy C. Reluga,
*"Social Distancing Equilibria in Games under Conventional SI Dynamics"* (`arXiv:2603.12107v3`),
under standard Lean axioms.

## Main declarations

- `delayEquilibriumDuration`, `delayEquilibriumDuration_zero_infected`,
  `delayEquilibriumDuration_one_infected`, `delayEquilibriumDuration_mem_Icc`,
  `delayEquilibriumDuration_le_self`, `delayEquilibriumDuration_eq_max_min`,
  `delayEquilibriumDuration_exp_eq`, `delayEquilibriumDuration_prevalence_eq`,
  `delayEquilibriumDuration_mem_Ioo`: closed-form Lambert $W_0$ equilibrium delay duration
  `x*(m, I₀, t_f)`, boundary values, projection identity, and interior characterization.
- `delayEquilibriumDuration_ess`, `delayEquilibriumDuration_strictNash`,
  `delayEquilibriumDuration_nash`, `delayEquilibriumDuration_unique_nash`: universal global ESS
  optimality and uniqueness of the DSISDG Nash equilibrium on `[0, t_f]`.
- `delayEquilibriumDuration_large_horizon_bound`,
  `delayEquilibriumDuration_eventually_asymptotic_bound`,
  `delayEquilibriumDuration_isLittleO_exp_neg`,
  `delayEquilibriumDuration_threshold_approx_bound`,
  `delayEquilibriumDuration_threshold_approx_sq_bound`,
  `delayEquilibriumDuration_isBigO_threshold_nhds`,
  `delayEquilibriumDuration_isBigO_threshold_nhdsWithin`,
  `delayEquilibriumDuration_isBigO_sq`: large-horizon $o(e^{-t_f})$ asymptotic expansion and
  piecewise-linear threshold expansion with explicit quadratic error bounds.
- `emblematicDisutility`, `relativeRestrictedDisutility`, `emblematicDisutility_strictMin`,
  `emblematicDisutility_min`, `emblematicDisutility_at_zero`, `emblematicDisutility_at_full`,
  `emblematicDisutility_interior`, `epidemicBurden`, `epidemicBurden_eq`, `epidemicBurden_min`,
  `epidemicBurden_strictMin`, `epidemicBurden_equilibrium_monotone_horizon`,
  `epidemicBurden_equilibrium_antitone_efficiency`, `equilibriumImprovement`,
  `equilibriumImprovement_nonneg`, `equilibriumImprovement_le_one_sub_inv`,
  `tendsto_equilibriumImprovement_zero_right`, `tendsto_equilibriumImprovement_atTop`,
  `section42_emblematic_formula_erratum_witness`,
  `section42_emblematic_zero_branch_erratum_witness`:
  emblematic and relative disutility, absence of free-riding, epidemic burden minimization and
  monotonicity in horizon and efficiency, uniform efficiency bound, vanishing-prevalence /
  large-horizon limits of equilibrium improvement, and compiling Section 4.2 discrepancy witnesses.

## Source correspondence

`arXiv:2603.12107v3`:
- Section 4.1 (Eq. (12), Eq. (16) at `main.tex:631-652`): `delayEquilibriumDuration`,
  `delayEquilibriumDuration_ess`, `delayEquilibriumDuration_unique_nash`,
  `delayEquilibriumDuration_isLittleO_exp_neg`, `delayEquilibriumDuration_threshold_approx_bound`.
- Section 4.2 (Eq. (17), Eq. (23), Eq. (25) at `main.tex:705-793`, Figs. 4–5):
  `emblematicDisutility`, `relativeRestrictedDisutility`, `emblematicDisutility_strictMin`,
  `epidemicBurden`, `epidemicBurden_equilibrium_monotone_horizon`,
  `epidemicBurden_equilibrium_antitone_efficiency`, `equilibriumImprovement`,
  `equilibriumImprovement_le_one_sub_inv`, `tendsto_equilibriumImprovement_zero_right`,
  `tendsto_equilibriumImprovement_atTop`.
-/

public section

open Asymptotics Filter Set
open scoped Asymptotics Topology

namespace Papers.arxiv_2603_12107

/-! ### 1. Closed-Form DSISDG Equilibrium Duration and Uniqueness -/

section EquilibriumDuration

/-- Closed-form Nash/ESS delay duration `x*(m, I₀, t_f)` for the restricted SI
social-distancing game (DSISDG). -/
noncomputable def delayEquilibriumDuration (m I₀ t_f : ℝ) : ℝ :=
  if I₀ * (1 + (m - 1) * Real.exp t_f) < 1 then 0
  else if I₀ * (m - t_f) > 1 then t_f
  else m - 1 - Real.lambertW ((1 / I₀ - 1) * Real.exp (m - 1 - t_f))

/-- Definitional equality for `delayEquilibriumDuration`. -/
theorem delayEquilibriumDuration_def (m I₀ : ℝ) :
    delayEquilibriumDuration m I₀ = fun t_f ↦
      if I₀ * (1 + (m - 1) * Real.exp t_f) < 1 then 0
      else if I₀ * (m - t_f) > 1 then t_f
      else m - 1 - Real.lambertW ((1 / I₀ - 1) * Real.exp (m - 1 - t_f)) := by rfl

/-- Pointwise evaluation of `delayEquilibriumDuration`. -/
@[simp, grind =] theorem delayEquilibriumDuration_apply (m I₀ t_f : ℝ) :
    delayEquilibriumDuration m I₀ t_f =
      if I₀ * (1 + (m - 1) * Real.exp t_f) < 1 then 0
      else if I₀ * (m - t_f) > 1 then t_f
      else m - 1 - Real.lambertW ((1 / I₀ - 1) * Real.exp (m - 1 - t_f)) := by rfl

/-- In the low-risk regime `I₀ * (1 + (m - 1) * exp t_f) < 1`,
`delayEquilibriumDuration m I₀ t_f = 0`. -/
theorem delayEquilibriumDuration_of_low {m I₀ t_f : ℝ}
    (h : I₀ * (1 + (m - 1) * Real.exp t_f) < 1) :
    delayEquilibriumDuration m I₀ t_f = 0 := by
  rw [delayEquilibriumDuration_apply, ite_eq_left h]

/-- In the high-risk regime `1 ≤ I₀ * (1 + (m - 1) * exp t_f)` and `1 < I₀ * (m - t_f)`,
`delayEquilibriumDuration m I₀ t_f = t_f`. -/
theorem delayEquilibriumDuration_of_not_low_of_high {m I₀ t_f : ℝ}
    (h₁ : 1 ≤ I₀ * (1 + (m - 1) * Real.exp t_f)) (h₂ : 1 < I₀ * (m - t_f)) :
    delayEquilibriumDuration m I₀ t_f = t_f := by
  rw [delayEquilibriumDuration_apply, ite_eq_right (not_lt.mpr h₁), ite_eq_left h₂]

private lemma not_low_of_high {t_f I₀ : ℝ} (htf : 0 < t_f) (hI₀ : I₀ ∈ Icc 0 1) (m : ℝ)
    (h₂ : 1 < I₀ * (m - t_f)) : 1 < I₀ * (1 + (m - 1) * Real.exp t_f) := by
  have hI₀_pos : 0 < I₀ := by
    rcases hI₀.1.eq_or_lt with rfl | hpos
    · norm_num at h₂
    · exact hpos
  have hmtf_gt : 1 < m - t_f := by
    by_contra hle; push Not at hle
    have : I₀ * (m - t_f) ≤ 1 := by nlinarith [hI₀.2]
    linarith
  have hm1_pos : 0 < m - 1 := by linarith
  have hexp_gt : 1 < Real.exp t_f := Real.one_lt_exp_iff.mpr htf
  have hlt : m - t_f < 1 + (m - 1) * Real.exp t_f := by nlinarith
  exact h₂.trans (mul_lt_mul_of_pos_left hlt hI₀_pos)

/-- For `t_f > 0` and `I₀ ∈ [0, 1]`, `1 < I₀ * (m - t_f)` implies
`delayEquilibriumDuration m I₀ t_f = t_f`. -/
theorem delayEquilibriumDuration_of_high {t_f I₀ : ℝ} (htf : 0 < t_f) (hI₀ : I₀ ∈ Icc 0 1)
    (m : ℝ) (h₂ : 1 < I₀ * (m - t_f)) :
    delayEquilibriumDuration m I₀ t_f = t_f :=
  delayEquilibriumDuration_of_not_low_of_high (not_low_of_high htf hI₀ m h₂).le h₂

/-- In the intermediate regime `1 ≤ I₀ * (1 + (m - 1) * exp t_f)` and `I₀ * (m - t_f) ≤ 1`,
`delayEquilibriumDuration m I₀ t_f = m - 1 - W₀((1 / I₀ - 1) * exp (m - 1 - t_f))`. -/
theorem delayEquilibriumDuration_of_interior {m I₀ t_f : ℝ}
    (h₁ : 1 ≤ I₀ * (1 + (m - 1) * Real.exp t_f)) (h₂ : I₀ * (m - t_f) ≤ 1) :
    delayEquilibriumDuration m I₀ t_f =
      m - 1 - Real.lambertW ((1 / I₀ - 1) * Real.exp (m - 1 - t_f)) := by
  rw [delayEquilibriumDuration_apply, ite_eq_right (not_lt.mpr h₁), ite_eq_right (not_lt.mpr h₂)]

/-- When `I₀ = 0`, the equilibrium delay duration is `0`. -/
theorem delayEquilibriumDuration_zero_infected (m t_f : ℝ) :
    delayEquilibriumDuration m 0 t_f = 0 :=
  delayEquilibriumDuration_of_low (by norm_num)

/-- For constant full risk `I₀ = 1` and `t_f > 0`,
`delayEquilibriumDuration m 1 t_f = min t_f (max (m - 1) 0)`. -/
theorem delayEquilibriumDuration_one_infected {t_f : ℝ} (htf : 0 < t_f) (m : ℝ) :
    delayEquilibriumDuration m 1 t_f = min t_f (max (m - 1) 0) := by
  rw [delayEquilibriumDuration_apply]
  split_ifs with h₁ h₂
  · have hm1 : m - 1 < 0 := by
      have : (m - 1) * Real.exp t_f < 0 := by linarith
      exact neg_of_mul_neg_left this (Real.exp_pos t_f).le
    rw [max_eq_right hm1.le, min_eq_right htf.le]
  · have hlt : t_f < m - 1 := by linarith
    rw [max_eq_left (htf.trans hlt).le, min_eq_left hlt.le]
  · push Not at h₁ h₂
    have hm1 : 0 ≤ m - 1 := by
      have : 0 ≤ (m - 1) * Real.exp t_f := by linarith
      exact nonneg_of_mul_nonneg_left this (Real.exp_pos t_f)
    have hle : m - 1 ≤ t_f := by linarith
    simp [max_eq_left hm1, min_eq_right hle]

private lemma interior_arg_pos {I₀ : ℝ} (hI₀ : I₀ ∈ Ioo 0 1) (z : ℝ) :
    0 < (1 / I₀ - 1) * Real.exp z :=
  mul_pos (sub_pos.mpr (one_lt_one_div hI₀.1 hI₀.2)) (Real.exp_pos z)

private lemma sub_lambertW_lt_zero_iff {I₀ t_f : ℝ} (hI₀ : I₀ ∈ Ioo 0 1) (m : ℝ) :
    m - 1 - Real.lambertW ((1 / I₀ - 1) * Real.exp (m - 1 - t_f)) < 0 ↔
      I₀ * (1 + (m - 1) * Real.exp t_f) < 1 := by
  have hu_pos : 0 < (1 / I₀ - 1) * Real.exp (m - 1 - t_f) := interior_arg_pos hI₀ _
  have hu_ge : -Real.exp (-1) ≤ (1 / I₀ - 1) * Real.exp (m - 1 - t_f) := by
    linarith [Real.exp_pos (-1)]
  rcases le_or_gt m 1 with hm | hm
  · have hW_pos : 0 < Real.lambertW ((1 / I₀ - 1) * Real.exp (m - 1 - t_f)) :=
      Real.lambertW_pos hu_pos
    have h1 : m - 1 - Real.lambertW ((1 / I₀ - 1) * Real.exp (m - 1 - t_f)) < 0 := by linarith
    have hm_exp : (m - 1) * Real.exp t_f ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hm) (Real.exp_pos t_f).le
    have h2 : I₀ * (1 + (m - 1) * Real.exp t_f) < 1 := by nlinarith [hI₀.1, hI₀.2]
    exact iff_of_true h1 h2
  · have hm1_pos : 0 < m - 1 := sub_pos.mpr hm
    rw [sub_lt_zero, ← not_le, Real.lambertW_le_iff hu_ge (by linarith), not_le]
    have hexp_pos : 0 < Real.exp (m - 1) := Real.exp_pos (m - 1)
    have hexpt_pos : 0 < Real.exp t_f := Real.exp_pos t_f
    have hsplit : Real.exp (m - 1 - t_f) = Real.exp (m - 1) * (Real.exp t_f)⁻¹ := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg]
    constructor
    · intro h
      rw [hsplit] at h
      have h' : m - 1 < (1 / I₀ - 1) * (Real.exp t_f)⁻¹ := by
        have hrew : (1 / I₀ - 1) * (Real.exp (m - 1) * (Real.exp t_f)⁻¹) =
            ((1 / I₀ - 1) * (Real.exp t_f)⁻¹) * Real.exp (m - 1) := by ring
        rw [hrew] at h
        exact lt_of_mul_lt_mul_right h hexp_pos.le
      have h'' : (m - 1) * Real.exp t_f < 1 / I₀ - 1 := by
        have := mul_lt_mul_of_pos_right h' hexpt_pos
        rwa [mul_assoc, inv_mul_cancel₀ hexpt_pos.ne', mul_one] at this
      have hlt : 1 + (m - 1) * Real.exp t_f < 1 / I₀ := by linarith
      have := mul_lt_mul_of_pos_left hlt hI₀.1
      rwa [mul_one_div_cancel hI₀.1.ne'] at this
    · intro h
      have hlt : 1 + (m - 1) * Real.exp t_f < 1 / I₀ := by
        have := mul_lt_mul_of_pos_left h (inv_pos.mpr hI₀.1)
        rwa [← mul_assoc, inv_mul_cancel₀ hI₀.1.ne', one_mul, mul_one, ← one_div] at this
      have h' : (m - 1) * Real.exp t_f < 1 / I₀ - 1 := by linarith
      have h'' : m - 1 < (1 / I₀ - 1) * (Real.exp t_f)⁻¹ := by
        have := mul_lt_mul_of_pos_right h' (inv_pos.mpr hexpt_pos)
        rwa [mul_assoc, mul_inv_cancel₀ hexpt_pos.ne', mul_one] at this
      rw [hsplit]
      have hrew : (1 / I₀ - 1) * (Real.exp (m - 1) * (Real.exp t_f)⁻¹) =
          ((1 / I₀ - 1) * (Real.exp t_f)⁻¹) * Real.exp (m - 1) := by ring
      rw [hrew]
      exact mul_lt_mul_of_pos_right h'' hexp_pos

private lemma lt_sub_lambertW_iff {I₀ t_f : ℝ} (hI₀ : I₀ ∈ Ioo 0 1) (m : ℝ) :
    t_f < m - 1 - Real.lambertW ((1 / I₀ - 1) * Real.exp (m - 1 - t_f)) ↔
      1 < I₀ * (m - t_f) := by
  have hu_pos : 0 < (1 / I₀ - 1) * Real.exp (m - 1 - t_f) := interior_arg_pos hI₀ _
  have hu_ge : -Real.exp (-1) ≤ (1 / I₀ - 1) * Real.exp (m - 1 - t_f) := by
    linarith [Real.exp_pos (-1)]
  have hW_pos : 0 < Real.lambertW ((1 / I₀ - 1) * Real.exp (m - 1 - t_f)) :=
    Real.lambertW_pos hu_pos
  rcases lt_or_ge (m - 1 - t_f) (-1) with hlt1 | hge1
  · have h1 : ¬ (t_f < m - 1 - Real.lambertW ((1 / I₀ - 1) * Real.exp (m - 1 - t_f))) := by
      linarith
    have h2 : ¬ (1 < I₀ * (m - t_f)) := by nlinarith [hI₀.1]
    exact iff_of_false h1 h2
  · have heq : (t_f < m - 1 - Real.lambertW ((1 / I₀ - 1) * Real.exp (m - 1 - t_f))) ↔
        ¬ (m - 1 - t_f ≤ Real.lambertW ((1 / I₀ - 1) * Real.exp (m - 1 - t_f))) := by
      constructor <;> intro h <;> linarith
    rw [heq, Real.le_lambertW_iff hu_ge hge1, not_le]
    have hexp_pos : 0 < Real.exp (m - 1 - t_f) := Real.exp_pos (m - 1 - t_f)
    constructor
    · intro h
      have h' : 1 / I₀ - 1 < m - 1 - t_f := lt_of_mul_lt_mul_right h hexp_pos.le
      have h'' : 1 / I₀ < m - t_f := by linarith
      have := mul_lt_mul_of_pos_left h'' hI₀.1
      rwa [mul_one_div_cancel hI₀.1.ne'] at this
    · intro h
      have h' : 1 / I₀ < m - t_f := by
        have := mul_lt_mul_of_pos_left h (inv_pos.mpr hI₀.1)
        rwa [← mul_assoc, inv_mul_cancel₀ hI₀.1.ne', one_mul, mul_one, ← one_div] at this
      exact mul_lt_mul_of_pos_right (by linarith) hexp_pos

/-- For `t_f > 0` and `I₀ ∈ (0, 1)`, `delayEquilibriumDuration m I₀ t_f` equals the projection
of `m - 1 - W₀((1 / I₀ - 1) * exp (m - 1 - t_f))` onto `[0, t_f]`. -/
theorem delayEquilibriumDuration_eq_max_min {t_f I₀ : ℝ} (htf : 0 < t_f) (hI₀ : I₀ ∈ Ioo 0 1)
    (m : ℝ) :
    delayEquilibriumDuration m I₀ t_f =
      max 0 (min t_f (m - 1 - Real.lambertW ((1 / I₀ - 1) * Real.exp (m - 1 - t_f)))) := by
  set w := m - 1 - Real.lambertW ((1 / I₀ - 1) * Real.exp (m - 1 - t_f))
  rw [delayEquilibriumDuration_apply]
  split_ifs with h₁ h₂
  · have hw_neg : w < 0 := (sub_lambertW_lt_zero_iff hI₀ m).mpr h₁
    rw [min_eq_right (hw_neg.trans htf).le, max_eq_left hw_neg.le]
  · have hw_gt : t_f < w := (lt_sub_lambertW_iff hI₀ m).mpr h₂
    rw [min_eq_left hw_gt.le, max_eq_right htf.le]
  · have hw_ge : 0 ≤ w := not_lt.mp fun hw ↦ h₁ ((sub_lambertW_lt_zero_iff hI₀ m).mp hw)
    have hw_le : w ≤ t_f := not_lt.mp fun hw ↦ h₂ ((lt_sub_lambertW_iff hI₀ m).mp hw)
    rw [min_eq_right hw_le, max_eq_right hw_ge]

/-- For `t_f > 0` and `I₀ ∈ [0, 1]`, `delayEquilibriumDuration m I₀ t_f ∈ [0, t_f]`. -/
theorem delayEquilibriumDuration_mem_Icc {t_f I₀ : ℝ} (htf : 0 < t_f) (hI₀ : I₀ ∈ Icc 0 1)
    (m : ℝ) :
    delayEquilibriumDuration m I₀ t_f ∈ Icc 0 t_f := by
  rcases hI₀.1.eq_or_lt with rfl | hpos
  · rw [delayEquilibriumDuration_zero_infected]; exact ⟨le_rfl, htf.le⟩
  · rcases hI₀.2.eq_or_lt with rfl | hlt
    · rw [delayEquilibriumDuration_one_infected htf]
      exact ⟨le_min htf.le (le_max_right _ _), min_le_left _ _⟩
    · rw [delayEquilibriumDuration_eq_max_min htf ⟨hpos, hlt⟩ m]
      exact ⟨le_max_left _ _, max_le htf.le (min_le_left _ _)⟩

/-- For `m > 0`, `t_f > 0`, and `I₀ ∈ [0, 1]`, `delayEquilibriumDuration m I₀ t_f ≤ m`. -/
theorem delayEquilibriumDuration_le_self {m t_f I₀ : ℝ} (hm : 0 < m) (htf : 0 < t_f)
    (hI₀ : I₀ ∈ Icc 0 1) :
    delayEquilibriumDuration m I₀ t_f ≤ m := by
  rcases hI₀.1.eq_or_lt with rfl | hpos
  · rw [delayEquilibriumDuration_zero_infected]; exact hm.le
  · rcases hI₀.2.eq_or_lt with rfl | hlt
    · rw [delayEquilibriumDuration_one_infected htf]
      exact (min_le_right _ _).trans (max_le (by linarith) hm.le)
    · rw [delayEquilibriumDuration_eq_max_min htf ⟨hpos, hlt⟩ m]
      have hW_nonneg : 0 ≤ Real.lambertW ((1 / I₀ - 1) * Real.exp (m - 1 - t_f)) :=
        Real.lambertW_nonneg (interior_arg_pos ⟨hpos, hlt⟩ _).le
      exact max_le hm.le ((min_le_right _ _).trans (by linarith))

/-- Exponential fixed-point equation satisfied by `x* = delayEquilibriumDuration m I₀ t_f` in the
intermediate regime for `I₀ ∈ (0, 1)`. -/
theorem delayEquilibriumDuration_exp_eq {m t_f I₀ : ℝ} (hI₀ : I₀ ∈ Ioo 0 1)
    (h₁ : 1 ≤ I₀ * (1 + (m - 1) * Real.exp t_f)) (h₂ : I₀ * (m - t_f) ≤ 1) :
    Real.exp (delayEquilibriumDuration m I₀ t_f) =
      Real.exp t_f * (I₀ / (1 - I₀)) * (m - 1 - delayEquilibriumDuration m I₀ t_f) := by
  rw [delayEquilibriumDuration_of_interior h₁ h₂]
  set u := (1 / I₀ - 1) * Real.exp (m - 1 - t_f)
  set w := Real.lambertW u
  have hu_ge : -Real.exp (-1) ≤ u := by
    linarith [(interior_arg_pos hI₀ (m - 1 - t_f)).le, Real.exp_pos (-1)]
  have hw_mul : w * Real.exp w = u := Real.lambertW_mul_exp hu_ge
  have h1I₀ : 1 - I₀ ≠ 0 := sub_ne_zero.mpr hI₀.2.ne'
  have hexp_w : Real.exp w = Real.exp (m - 1) * (Real.exp (m - 1 - w))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  have hexp_t : Real.exp (m - 1 - t_f) = Real.exp (m - 1) * (Real.exp t_f)⁻¹ := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg]
  have hcancel : w * (Real.exp (m - 1 - w))⁻¹ = (1 / I₀ - 1) * (Real.exp t_f)⁻¹ := by
    have hmul : (w * (Real.exp (m - 1 - w))⁻¹) * Real.exp (m - 1) =
        ((1 / I₀ - 1) * (Real.exp t_f)⁻¹) * Real.exp (m - 1) := by
      calc (w * (Real.exp (m - 1 - w))⁻¹) * Real.exp (m - 1)
          = w * Real.exp w := by rw [hexp_w]; ring
        _ = (1 / I₀ - 1) * Real.exp (m - 1 - t_f) := hw_mul
        _ = ((1 / I₀ - 1) * (Real.exp t_f)⁻¹) * Real.exp (m - 1) := by rw [hexp_t]; ring
    exact mul_right_cancel₀ (Real.exp_ne_zero _) hmul
  have hm1_sub : m - 1 - (m - 1 - w) = w := by ring
  rw [hm1_sub]
  have hI₀_ne : I₀ ≠ 0 := hI₀.1.ne'
  have hexp1_ne : Real.exp (m - 1 - w) ≠ 0 := Real.exp_ne_zero _
  have hexpt_ne : Real.exp t_f ≠ 0 := Real.exp_ne_zero _
  field_simp [h1I₀, hI₀_ne, hexp1_ne, hexpt_ne] at hcancel ⊢
  linarith

/-- Criticality equation `I(t_f - x*) = 1 / (m - x*)` satisfied by
`x* = delayEquilibriumDuration m I₀ t_f` in the intermediate regime for `I₀ ∈ (0, 1]`. -/
theorem delayEquilibriumDuration_prevalence_eq {m t_f I₀ : ℝ} (hI₀ : I₀ ∈ Ioc 0 1)
    (h₁ : 1 ≤ I₀ * (1 + (m - 1) * Real.exp t_f)) (h₂ : I₀ * (m - t_f) ≤ 1) :
    logisticPrevalence I₀ (t_f - delayEquilibriumDuration m I₀ t_f) =
      1 / (m - delayEquilibriumDuration m I₀ t_f) := by
  rcases hI₀.2.eq_or_lt with rfl | hlt
  · rw [delayEquilibriumDuration_of_interior h₁ h₂, logisticPrevalence_one_left]
    simp
  · have hoo : I₀ ∈ Ioo 0 1 := ⟨hI₀.1, hlt⟩
    set x := delayEquilibriumDuration m I₀ t_f
    have hexp_eq := delayEquilibriumDuration_exp_eq hoo h₁ h₂
    have hu_pos : 0 < (1 / I₀ - 1) * Real.exp (m - 1 - t_f) := interior_arg_pos hoo _
    have hw_pos : 0 < Real.lambertW ((1 / I₀ - 1) * Real.exp (m - 1 - t_f)) :=
      Real.lambertW_pos hu_pos
    have hmx_pos : 0 < m - x := by
      dsimp only [x]; rw [delayEquilibriumDuration_of_interior h₁ h₂]; linarith
    have hexp_neg : Real.exp (-(t_f - x)) = Real.exp x * (Real.exp t_f)⁻¹ := by
      rw [neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_neg]
    have h1I₀ : 1 - I₀ ≠ 0 := sub_ne_zero.mpr hoo.2.ne'
    have hexpt_ne : Real.exp t_f ≠ 0 := Real.exp_ne_zero _
    have hden_eq : I₀ + (1 - I₀) * Real.exp (-(t_f - x)) = I₀ * (m - x) := by
      rw [hexp_neg, hexp_eq]
      field_simp [h1I₀, hexpt_ne]
      ring
    rw [logisticPrevalence_apply, hden_eq, div_mul_eq_div_div, div_self hoo.1.ne']

/-- Strict interior membership `delayEquilibriumDuration m I₀ t_f ∈ (0, t_f)` when `t_f > 0`,
`I₀ ∈ (0, 1)`, `1 < I₀ * (1 + (m - 1) * exp t_f)`, and `I₀ * (m - t_f) < 1`. -/
theorem delayEquilibriumDuration_mem_Ioo {m t_f I₀ : ℝ} (htf : 0 < t_f) (hI₀ : I₀ ∈ Ioo 0 1)
    (h₁ : 1 < I₀ * (1 + (m - 1) * Real.exp t_f)) (h₂ : I₀ * (m - t_f) < 1) :
    delayEquilibriumDuration m I₀ t_f ∈ Ioo 0 t_f := by
  rw [delayEquilibriumDuration_eq_max_min htf hI₀ m]
  set u := (1 / I₀ - 1) * Real.exp (m - 1 - t_f)
  have hu_ge : -Real.exp (-1) ≤ u := by
    linarith [(interior_arg_pos hI₀ (m - 1 - t_f)).le, Real.exp_pos (-1)]
  have hw_pos : 0 < m - 1 - Real.lambertW u := by
    by_contra hle; push Not at hle
    rcases hle.eq_or_lt with h0 | hlt
    · have hW : Real.lambertW u = m - 1 := by linarith
      have hm1_nn : 0 ≤ m - 1 := hW ▸ Real.lambertW_nonneg (interior_arg_pos hI₀ _).le
      have hu_eq : u = (m - 1) * Real.exp (m - 1) := by
        rw [← hW, Real.lambertW_mul_exp hu_ge]
      have h_not : ¬ (m - 1 - Real.lambertW u < 0) := by linarith
      have h_le : I₀ * (1 + (m - 1) * Real.exp t_f) ≥ 1 :=
        not_lt.mp fun hlt' ↦ h_not ((sub_lambertW_lt_zero_iff hI₀ m).mpr hlt')
      have h_eq1 : I₀ * (1 + (m - 1) * Real.exp t_f) = 1 := by
        have hsplit : Real.exp (m - 1 - t_f) = Real.exp (m - 1) * (Real.exp t_f)⁻¹ := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg]
        have hu_def : (1 / I₀ - 1) * (Real.exp (m - 1) * (Real.exp t_f)⁻¹) =
            (m - 1) * Real.exp (m - 1) := by
          simpa only [u, hsplit] using hu_eq
        have hexp_ne : Real.exp (m - 1) ≠ 0 := Real.exp_ne_zero _
        have hexpt_ne : Real.exp t_f ≠ 0 := Real.exp_ne_zero _
        have hI₀_ne : I₀ ≠ 0 := hI₀.1.ne'
        field_simp [hexp_ne, hexpt_ne, hI₀_ne] at hu_def ⊢
        linarith
      linarith
    · exact absurd ((sub_lambertW_lt_zero_iff hI₀ m).mp hlt) (not_lt.mpr h₁.le)
  have hw_lt : m - 1 - Real.lambertW u < t_f := by
    by_contra hle; push Not at hle
    rcases hle.eq_or_lt with h0 | hgt
    · have hW : Real.lambertW u = m - 1 - t_f := by linarith
      have hm1t_nn : 0 ≤ m - 1 - t_f := hW ▸ Real.lambertW_nonneg (interior_arg_pos hI₀ _).le
      have hu_eq : u = (m - 1 - t_f) * Real.exp (m - 1 - t_f) := by
        rw [← hW, Real.lambertW_mul_exp hu_ge]
      have h_eq1 : I₀ * (m - t_f) = 1 := by
        have hu_def : (1 / I₀ - 1) * Real.exp (m - 1 - t_f) =
            (m - 1 - t_f) * Real.exp (m - 1 - t_f) := hu_eq
        have hcancel := mul_right_cancel₀ (Real.exp_ne_zero (m - 1 - t_f)) hu_def
        have hI₀_ne : I₀ ≠ 0 := hI₀.1.ne'
        field_simp [hI₀_ne] at hcancel ⊢
        linarith
      linarith
    · exact absurd ((lt_sub_lambertW_iff hI₀ m).mp hgt) (not_lt.mpr h₂.le)
  rw [min_eq_right hw_lt.le, max_eq_right hw_pos.le]
  exact ⟨hw_pos, hw_lt⟩

/-- Universal global ESS theorem: for all `m > 0`, `t_f > 0`, and `I₀ ∈ [0, 1]`,
`delayEquilibriumDuration m I₀ t_f` is an evolutionarily stable strategy of the DSISDG. -/
theorem delayEquilibriumDuration_ess {m t_f I₀ : ℝ} (hm : 0 < m) (htf : 0 < t_f)
    (hI₀ : I₀ ∈ Icc 0 1) :
    IsDSISDGESS m t_f I₀ (delayEquilibriumDuration m I₀ t_f) := by
  rw [delayEquilibriumDuration_apply]
  split_ifs with h₁ h₂
  · exact delay_zero_ess hm htf hI₀ h₁.le
  · exact delay_full_ess hm htf hI₀ h₂.le
  · push Not at h₁ h₂
    have hI₀_pos : 0 < I₀ := by
      rcases hI₀.1.eq_or_lt with rfl | hpos
      · norm_num at h₁
      · exact hpos
    have hI₀_oc : I₀ ∈ Ioc 0 1 := ⟨hI₀_pos, hI₀.2⟩
    have hx_eq_def : m - 1 - Real.lambertW ((1 / I₀ - 1) * Real.exp (m - 1 - t_f)) =
        delayEquilibriumDuration m I₀ t_f :=
      (delayEquilibriumDuration_of_interior h₁ h₂).symm
    have hx_cc : m - 1 - Real.lambertW ((1 / I₀ - 1) * Real.exp (m - 1 - t_f)) ∈ Icc 0 t_f := by
      rw [hx_eq_def]; exact delayEquilibriumDuration_mem_Icc htf hI₀ m
    have h_eq : logisticPrevalence I₀
        (t_f - (m - 1 - Real.lambertW ((1 / I₀ - 1) * Real.exp (m - 1 - t_f)))) =
        1 / (m - (m - 1 - Real.lambertW ((1 / I₀ - 1) * Real.exp (m - 1 - t_f)))) := by
      rw [hx_eq_def]; exact delayEquilibriumDuration_prevalence_eq hI₀_oc h₁ h₂
    set x := m - 1 - Real.lambertW ((1 / I₀ - 1) * Real.exp (m - 1 - t_f))
    by_cases hx0 : x = 0
    · rw [hx0] at h_eq ⊢
      have hIm : logisticPrevalence I₀ t_f * m ≤ 1 := by
        rw [← sub_zero t_f, h_eq, sub_zero, one_div_mul_cancel hm.ne']
      exact delay_zero_ess hm htf hI₀ ((logisticPrevalence_mul_le_one_iff hI₀).mp hIm)
    · by_cases hxtf : x = t_f
      · rw [hxtf] at h_eq ⊢
        rw [sub_self, logisticPrevalence_zero] at h_eq
        have hmtf_pos : 0 < m - t_f := one_div_pos.mp (h_eq ▸ hI₀_pos)
        have h_high : 1 ≤ I₀ * (m - t_f) := by
          rw [h_eq, one_div_mul_cancel hmtf_pos.ne']
        exact delay_full_ess hm htf hI₀ h_high
      · have hx_oo : x ∈ Ioo 0 t_f :=
          ⟨lt_of_le_of_ne hx_cc.1 (Ne.symm hx0), lt_of_le_of_ne hx_cc.2 hxtf⟩
        exact delay_interior_ess_of_Ioc hm hI₀_oc hx_oo h_eq

/-- Universal global strict Nash equilibrium theorem for `delayEquilibriumDuration`. -/
theorem delayEquilibriumDuration_strictNash {m t_f I₀ : ℝ} (hm : 0 < m) (htf : 0 < t_f)
    (hI₀ : I₀ ∈ Icc 0 1) :
    IsDSISDGStrictNash m t_f I₀ (delayEquilibriumDuration m I₀ t_f) :=
  (isDSISDGESS_iff.mp (delayEquilibriumDuration_ess hm htf hI₀)).1

/-- Universal global Nash equilibrium theorem for `delayEquilibriumDuration`. -/
theorem delayEquilibriumDuration_nash {m t_f I₀ : ℝ} (hm : 0 < m) (htf : 0 < t_f)
    (hI₀ : I₀ ∈ Icc 0 1) :
    IsDSISDGNashEquilibrium m t_f I₀ (delayEquilibriumDuration m I₀ t_f) := by
  obtain ⟨hmem, hstrict⟩ :=
    isDSISDGStrictNash_iff.mp (delayEquilibriumDuration_strictNash hm htf hI₀)
  rw [isDSISDGNashEquilibrium_iff]
  refine ⟨hmem, fun y hy ↦ ?_⟩
  rcases eq_or_ne y (delayEquilibriumDuration m I₀ t_f) with rfl | hne
  · exact le_rfl
  · exact (hstrict y hy hne).le

/-- Uniqueness of the DSISDG Nash equilibrium on `[0, t_f]`: `x ∈ [0, t_f]` is a Nash
equilibrium if and only if `x = delayEquilibriumDuration m I₀ t_f`. -/
theorem delayEquilibriumDuration_unique_nash {m t_f I₀ x : ℝ} (hm : 0 < m) (htf : 0 < t_f)
    (hI₀ : I₀ ∈ Icc 0 1) (hx : x ∈ Icc 0 t_f) :
    IsDSISDGNashEquilibrium m t_f I₀ x ↔ x = delayEquilibriumDuration m I₀ t_f := by
  constructor
  · intro h_nash
    by_contra hne
    have h1 := (isDSISDGNashEquilibrium_iff.mp h_nash).2 (delayEquilibriumDuration m I₀ t_f)
      (delayEquilibriumDuration_mem_Icc htf hI₀ m)
    have h2 := (isDSISDGInvasionStable_iff.mp
      (isDSISDGESS_iff.mp (delayEquilibriumDuration_ess hm htf hI₀)).2).2 x hx hne
    linarith
  · rintro rfl
    exact delayEquilibriumDuration_nash hm htf hI₀

end EquilibriumDuration

/-! ### 2. Large-Horizon and Threshold Asymptotics -/

section EquilibriumAsymptotics

private lemma sub_lambertW_nonneg_and_le_sq {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ u - Real.lambertW u ∧ u - Real.lambertW u ≤ u ^ 2 := by
  have hu_ge : -Real.exp (-1) ≤ u := by linarith [Real.exp_pos (-1)]
  set w := Real.lambertW u
  have hw_nonneg : 0 ≤ w := Real.lambertW_nonneg hu
  have hw_le : w ≤ u := Real.lambertW_le_self hu
  have hw_mul : w * Real.exp w = u := Real.lambertW_mul_exp hu_ge
  refine ⟨sub_nonneg.mpr hw_le, ?_⟩
  have hexp1 : (1 - w) * Real.exp w ≤ 1 := by
    calc (1 - w) * Real.exp w ≤ Real.exp (-w) * Real.exp w :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-w)]) (Real.exp_pos w).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hmul : w * ((1 - w) * Real.exp w) ≤ w := by
    simpa using mul_le_mul_of_nonneg_left hexp1 hw_nonneg
  have hid : w * ((1 - w) * Real.exp w) = u - w * u := by
    calc w * ((1 - w) * Real.exp w) = w * Real.exp w - w * (w * Real.exp w) := by ring
      _ = u - w * u := by rw [hw_mul]
  have hwu : w * u ≤ u ^ 2 := by nlinarith
  linarith

/-- Quantitative large-horizon error bound for `m > 1`, `I₀ ∈ (0, 1]`, and
`t_f ≥ max m (log (1 / (I₀ * (m - 1))))`. -/
theorem delayEquilibriumDuration_large_horizon_bound {m I₀ t_f : ℝ} (hm : 1 < m)
    (hI₀ : I₀ ∈ Ioc 0 1) (htf : max m (Real.log (1 / (I₀ * (m - 1)))) ≤ t_f) :
    0 ≤ delayEquilibriumDuration m I₀ t_f -
        (m - 1 - (1 / I₀ - 1) * Real.exp (m - 1 - t_f)) ∧
      delayEquilibriumDuration m I₀ t_f -
        (m - 1 - (1 / I₀ - 1) * Real.exp (m - 1 - t_f)) ≤
        ((1 / I₀ - 1) * Real.exp (m - 1 - t_f)) ^ 2 := by
  have hm1_pos : 0 < m - 1 := sub_pos.mpr hm
  have h_log_le : Real.log (1 / (I₀ * (m - 1))) ≤ t_f := (le_max_right _ _).trans htf
  have h_m_le : m ≤ t_f := (le_max_left _ _).trans htf
  have h_inv_le : 1 / (I₀ * (m - 1)) ≤ Real.exp t_f := by
    have := Real.exp_le_exp.mpr h_log_le
    rwa [Real.exp_log (div_pos zero_lt_one (mul_pos hI₀.1 hm1_pos))] at this
  have h₁ : 1 ≤ I₀ * (1 + (m - 1) * Real.exp t_f) := by
    have hmul := mul_le_mul_of_nonneg_left h_inv_le (mul_pos hI₀.1 hm1_pos).le
    rw [mul_one_div_cancel (mul_pos hI₀.1 hm1_pos).ne'] at hmul
    nlinarith [hI₀.1]
  have h₂ : I₀ * (m - t_f) ≤ 1 := by
    have : I₀ * (m - t_f) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hI₀.1.le (sub_nonpos.mpr h_m_le)
    linarith
  rw [delayEquilibriumDuration_of_interior h₁ h₂]
  have hu_nonneg : 0 ≤ (1 / I₀ - 1) * Real.exp (m - 1 - t_f) :=
    mul_nonneg (sub_nonneg.mpr (one_le_one_div hI₀.1 hI₀.2)) (Real.exp_pos _).le
  have hdiff : m - 1 - Real.lambertW ((1 / I₀ - 1) * Real.exp (m - 1 - t_f)) -
      (m - 1 - (1 / I₀ - 1) * Real.exp (m - 1 - t_f)) =
      (1 / I₀ - 1) * Real.exp (m - 1 - t_f) -
        Real.lambertW ((1 / I₀ - 1) * Real.exp (m - 1 - t_f)) := by ring
  rw [hdiff]
  exact sub_lambertW_nonneg_and_le_sq hu_nonneg

/-- Eventually as `t_f → +∞`, `delayEquilibriumDuration m I₀ t_f` satisfies the quantitative
exponential approximation bounds for `m > 1` and `I₀ ∈ (0, 1]`. -/
theorem delayEquilibriumDuration_eventually_asymptotic_bound {m I₀ : ℝ} (hm : 1 < m)
    (hI₀ : I₀ ∈ Ioc 0 1) :
    ∀ᶠ t_f in atTop,
      0 ≤ delayEquilibriumDuration m I₀ t_f -
          (m - 1 - (1 / I₀ - 1) * Real.exp (m - 1 - t_f)) ∧
        delayEquilibriumDuration m I₀ t_f -
          (m - 1 - (1 / I₀ - 1) * Real.exp (m - 1 - t_f)) ≤
          ((1 / I₀ - 1) * Real.exp (m - 1 - t_f)) ^ 2 :=
  (eventually_ge_atTop _).mono fun _ htf ↦
    delayEquilibriumDuration_large_horizon_bound hm hI₀ htf

/-- Large-horizon asymptotic expansion `x*(m, I₀, t_f) = m - 1 - (1 / I₀ - 1) exp(m - 1 - t_f) +
o(exp(-t_f))` as `t_f → +∞` for `m > 1` and `I₀ ∈ (0, 1]`. -/
theorem delayEquilibriumDuration_isLittleO_exp_neg {m I₀ : ℝ} (hm : 1 < m)
    (hI₀ : I₀ ∈ Ioc 0 1) :
    (fun t_f ↦ delayEquilibriumDuration m I₀ t_f -
        (m - 1 - (1 / I₀ - 1) * Real.exp (m - 1 - t_f))) =o[atTop]
      (fun t_f ↦ Real.exp (-t_f)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set C := ((1 / I₀ - 1) * Real.exp (m - 1)) ^ 2
  have hC_lim : Tendsto (fun t_f : ℝ ↦ C * Real.exp (-t_f)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C
  filter_upwards [delayEquilibriumDuration_eventually_asymptotic_bound hm hI₀,
    hC_lim.eventually (Iic_mem_nhds hc)] with t_f hbnd hC_le
  have hexp_pos : 0 < Real.exp (-t_f) := Real.exp_pos (-t_f)
  have hsq_eq : ((1 / I₀ - 1) * Real.exp (m - 1 - t_f)) ^ 2 =
      (C * Real.exp (-t_f)) * Real.exp (-t_f) := by
    have : Real.exp (m - 1 - t_f) = Real.exp (m - 1) * Real.exp (-t_f) := by
      rw [sub_eq_add_neg, Real.exp_add]
    rw [this]; dsimp only [C]; ring
  rw [Real.norm_of_nonneg hbnd.1, Real.norm_of_nonneg hexp_pos.le]
  exact hbnd.2.trans (hsq_eq ▸ mul_le_mul_of_nonneg_right hC_le hexp_pos.le)

/-- For `m > 1` and `I₀ ∈ (0, 1 / m)`, the threshold time
`t₀ = log (1 / I₀ - 1) - log (m - 1)` is strictly positive. -/
theorem thresholdTime_pos {m I₀ : ℝ} (hm : 1 < m) (hI₀ : I₀ ∈ Ioo 0 (1 / m)) :
    0 < Real.log (1 / I₀ - 1) - Real.log (m - 1) := by
  have hm_pos : 0 < m := zero_lt_one.trans hm
  have hm1_pos : 0 < m - 1 := sub_pos.mpr hm
  have hm_lt_inv : m < 1 / I₀ := by
    rw [lt_div_iff₀ hI₀.1]
    have := mul_lt_mul_of_pos_left hI₀.2 hm_pos
    rwa [mul_one_div_cancel hm_pos.ne'] at this
  exact sub_pos.mpr (Real.log_lt_log hm1_pos (by linarith))

/-- For `m > 1`, `I₀ ∈ (0, 1 / m)`, and `t_f > 0`, `I₀ * (m - t_f) < 1` holds everywhere. -/
theorem threshold_high_false {m I₀ t_f : ℝ} (hm : 1 < m) (hI₀ : I₀ ∈ Ioo 0 (1 / m))
    (htf : 0 < t_f) : I₀ * (m - t_f) < 1 := by
  have hm_pos : 0 < m := zero_lt_one.trans hm
  calc I₀ * (m - t_f) < I₀ * m := mul_lt_mul_of_pos_left (by linarith) hI₀.1
    _ < (1 / m) * m := mul_lt_mul_of_pos_right hI₀.2 hm_pos
    _ = 1 := one_div_mul_cancel hm_pos.ne'

/-- For `m > 1` and `I₀ ∈ (0, 1 / m)`, `I₀ * (1 + (m - 1) * exp t_f) < 1` holds if and only if
`t_f < log (1 / I₀ - 1) - log (m - 1)`. -/
theorem threshold_low_iff {m I₀ t_f : ℝ} (hm : 1 < m) (hI₀ : I₀ ∈ Ioo 0 (1 / m)) :
    I₀ * (1 + (m - 1) * Real.exp t_f) < 1 ↔
      t_f < Real.log (1 / I₀ - 1) - Real.log (m - 1) := by
  have hm_pos : 0 < m := zero_lt_one.trans hm
  have hm1_pos : 0 < m - 1 := sub_pos.mpr hm
  have h1m_lt : (1 : ℝ) / m < 1 := (div_lt_one hm_pos).mpr hm
  have hI₀_lt_one : I₀ < 1 := hI₀.2.trans h1m_lt
  have h_inv_sub : 0 < 1 / I₀ - 1 := sub_pos.mpr (one_lt_one_div hI₀.1 hI₀_lt_one)
  have hexp_t0 : Real.exp (Real.log (1 / I₀ - 1) - Real.log (m - 1)) =
      (1 / I₀ - 1) / (m - 1) := by
    rw [Real.exp_sub, Real.exp_log h_inv_sub, Real.exp_log hm1_pos]
  have hequiv : Real.exp t_f < (1 / I₀ - 1) / (m - 1) ↔
      t_f < Real.log (1 / I₀ - 1) - Real.log (m - 1) := by
    rw [← hexp_t0, Real.exp_lt_exp]
  rw [← hequiv, lt_div_iff₀' hm1_pos]
  constructor
  · intro h
    have : 1 + (m - 1) * Real.exp t_f < 1 / I₀ := by
      have := mul_lt_mul_of_pos_left h (inv_pos.mpr hI₀.1)
      rwa [← mul_assoc, inv_mul_cancel₀ hI₀.1.ne', one_mul, mul_one, ← one_div] at this
    linarith
  · intro h
    have : 1 + (m - 1) * Real.exp t_f < 1 / I₀ := by linarith
    have := mul_lt_mul_of_pos_left this hI₀.1
    rwa [mul_one_div_cancel hI₀.1.ne'] at this

private lemma div_one_add_cube_bounds {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ w / (1 + w) ^ 3 ∧ w / (1 + w) ^ 3 ≤ 4 / 27 := by
  have hden : 0 < (1 + w) ^ 3 := pow_pos (by linarith) 3
  refine ⟨div_nonneg hw hden.le, (div_le_iff₀ hden).mpr ?_⟩
  have hsq : 0 ≤ (2 * w - 1) ^ 2 * (w + 4) := mul_nonneg (sq_nonneg _) (by linarith)
  linarith [show 4 / 27 * (1 + w) ^ 3 - w = (2 * w - 1) ^ 2 * (w + 4) / 27 by ring]

private lemma hasDerivAt_lambertW_exp_shift {a : ℝ} (ha : 0 < a) (δ : ℝ) :
    HasDerivAt (fun s ↦ a - Real.lambertW (a * Real.exp (a - s)))
      (Real.lambertW (a * Real.exp (a - δ)) / (1 + Real.lambertW (a * Real.exp (a - δ)))) δ ∧
    HasDerivAt
      (fun s ↦ Real.lambertW (a * Real.exp (a - s)) / (1 + Real.lambertW (a * Real.exp (a - s))))
      (-Real.lambertW (a * Real.exp (a - δ)) /
        (1 + Real.lambertW (a * Real.exp (a - δ))) ^ 3) δ := by
  let g : ℝ → ℝ := fun s ↦ a * Real.exp (a - s)
  have hg_pos : 0 < g δ := mul_pos ha (Real.exp_pos (a - δ))
  have hg_gt : -Real.exp (-1) < g δ := by linarith [Real.exp_pos (-1)]
  set w := Real.lambertW (g δ)
  have hw_pos : 0 < w := Real.lambertW_pos hg_pos
  have hw_mul : w * Real.exp w = g δ := Real.lambertW_mul_exp hg_gt.le
  have h1w_ne : 1 + w ≠ 0 := by linarith
  have hg_deriv : HasDerivAt g (-g δ) δ := by
    have hsub : HasDerivAt (fun s : ℝ ↦ a - s) (-1) δ := by
      simpa [sub_eq_add_neg] using (hasDerivAt_id δ).neg.const_add a
    exact (hsub.exp.const_mul a).congr_deriv (by dsimp [g]; ring)
  have hw_deriv : HasDerivAt (fun s ↦ Real.lambertW (g s)) (-w / (1 + w)) δ := by
    refine ((Real.hasDerivAt_lambertW hg_gt).comp δ hg_deriv).congr_deriv ?_
    have hexp_inv : Real.exp (-w) * Real.exp w = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hg_eq : g δ = w * Real.exp w := hw_mul.symm
    change Real.exp (-w) / (1 + w) * -g δ = -w / (1 + w)
    rw [hg_eq]
    calc Real.exp (-w) / (1 + w) * -(w * Real.exp w)
        = -(w * (Real.exp (-w) * Real.exp w)) / (1 + w) := by ring
      _ = -w / (1 + w) := by rw [hexp_inv, mul_one]
  refine ⟨((hasDerivAt_const δ a).sub hw_deriv).congr_deriv (by dsimp [w, g]; ring), ?_⟩
  have hinv_deriv : HasDerivAt (fun s ↦ (1 + Real.lambertW (g s))⁻¹)
      (-(-w / (1 + w)) / (1 + w) ^ 2) δ :=
    (hw_deriv.const_add 1).inv h1w_ne
  refine (hw_deriv.mul hinv_deriv).congr_deriv ?_
  change -w / (1 + w) * (1 + w)⁻¹ + w * (-(-w / (1 + w)) / (1 + w) ^ 2) = -w / (1 + w) ^ 3
  field_simp [h1w_ne]
  ring

private lemma lambertW_shift_taylor_bound {a δ : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ) :
    0 ≤ (a / (1 + a)) * δ - (a - Real.lambertW (a * Real.exp (a - δ))) ∧
      (a / (1 + a)) * δ - (a - Real.lambertW (a * Real.exp (a - δ))) ≤ (2 / 27) * δ ^ 2 := by
  let f : ℝ → ℝ := fun s ↦ a - Real.lambertW (a * Real.exp (a - s))
  let f' : ℝ → ℝ := fun s ↦
    Real.lambertW (a * Real.exp (a - s)) / (1 + Real.lambertW (a * Real.exp (a - s)))
  let h : ℝ → ℝ := fun s ↦ (a / (1 + a)) * s - f s
  let h' : ℝ → ℝ := fun s ↦ a / (1 + a) - f' s
  let h'' : ℝ → ℝ := fun s ↦
    Real.lambertW (a * Real.exp (a - s)) / (1 + Real.lambertW (a * Real.exp (a - s))) ^ 3
  have hw0 : Real.lambertW (a * Real.exp (a - 0)) = a := by
    rw [sub_zero]; exact Real.lambertW_mul_exp_self (by linarith)
  have hh0 : h 0 = 0 := by dsimp [h, f]; rw [hw0]; ring
  have hh'0 : h' 0 = 0 := by dsimp [h', f']; rw [hw0]; ring
  have hh_deriv : ∀ s : ℝ, HasDerivAt h (h' s) s := fun s ↦
    (((hasDerivAt_id s).const_mul (a / (1 + a))).sub (hasDerivAt_lambertW_exp_shift ha s).1)
      |>.congr_deriv (by dsimp [h', f']; ring)
  have hh'_deriv : ∀ s : ℝ, HasDerivAt h' (h'' s) s := fun s ↦
    ((hasDerivAt_const s (a / (1 + a))).sub (hasDerivAt_lambertW_exp_shift ha s).2).congr_deriv
      (by dsimp [h'']; ring)
  rcases hδ.eq_or_lt with rfl | hδ_pos
  · simp [Real.lambertW_mul_exp_self (by linarith : (-1 : ℝ) ≤ a)]
  · have hh_cont : ContinuousOn h (Icc 0 δ) :=
      fun s _ ↦ (hh_deriv s).continuousAt.continuousWithinAt
    have hh'_cont : ContinuousOn h' (Icc 0 δ) :=
      fun s _ ↦ (hh'_deriv s).continuousAt.continuousWithinAt
    have hq_cont : ContinuousOn (fun s : ℝ ↦ s ^ 2) (Icc 0 δ) :=
      (continuous_pow 2).continuousOn
    have hq_deriv : ∀ s ∈ Ioo 0 δ, HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := fun s _ ↦ by
      simpa using (hasDerivAt_pow 2 s)
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope h h' hδ_pos hh_cont
      (fun s _ ↦ hh_deriv s) (fun s : ℝ ↦ s ^ 2) (fun s : ℝ ↦ 2 * s) hq_cont hq_deriv
    obtain ⟨ξ, _, hξ_eq⟩ := exists_hasDerivAt_eq_slope h' h'' hc_mem.1
      (hh'_cont.mono (Icc_subset_Icc_right hc_mem.2.le)) fun s _ ↦ hh'_deriv s
    have h'c_eq : h' c = h'' ξ * c := by
      have := hξ_eq
      rw [hh'0, sub_zero, sub_zero] at this
      exact (div_eq_iff hc_mem.1.ne').mp this.symm
    have h_rel : h δ * (2 * c) = δ ^ 2 * (h'' ξ * c) := by
      have := hc_eq
      rw [hh0, sub_zero] at this
      simpa [h'c_eq] using this.symm
    have hhδ_eq : h δ = (h'' ξ / 2) * δ ^ 2 := by
      have hmul : (h δ * 2) * c = ((h'' ξ * δ ^ 2) * c) := by linarith
      have hc_cancel := mul_right_cancel₀ hc_mem.1.ne' hmul
      linarith
    have hbnd := div_one_add_cube_bounds
      (Real.lambertW_nonneg (mul_pos ha (Real.exp_pos (a - ξ))).le)
    change 0 ≤ h δ ∧ h δ ≤ (2 / 27) * δ ^ 2
    rw [hhδ_eq]
    exact ⟨mul_nonneg (by linarith [hbnd.1]) (sq_nonneg δ),
      mul_le_mul_of_nonneg_right (by linarith [hbnd.2]) (sq_nonneg δ)⟩

/-- Threshold piecewise-linear expansion with explicit quadratic error bound: for `m > 1`,
`I₀ ∈ (0, 1 / m)`, `t₀ = log (1 / I₀ - 1) - log (m - 1)`, and every `t_f : ℝ`,
`0 ≤ (1 - 1 / m) * max 0 (t_f - t₀) - delayEquilibriumDuration m I₀ t_f ≤`
`(2 / 27) * (max 0 (t_f - t₀)) ^ 2`. -/
theorem delayEquilibriumDuration_threshold_approx_bound {m I₀ : ℝ} (hm : 1 < m)
    (hI₀ : I₀ ∈ Ioo 0 (1 / m)) (t_f : ℝ) :
    let t₀ := Real.log (1 / I₀ - 1) - Real.log (m - 1)
    0 ≤ (1 - 1 / m) * max 0 (t_f - t₀) - delayEquilibriumDuration m I₀ t_f ∧
      (1 - 1 / m) * max 0 (t_f - t₀) - delayEquilibriumDuration m I₀ t_f ≤
        (2 / 27) * (max 0 (t_f - t₀)) ^ 2 := by
  intro t₀
  have hm_pos : 0 < m := zero_lt_one.trans hm
  have hm1_pos : 0 < m - 1 := sub_pos.mpr hm
  have ht₀_pos : 0 < t₀ := thresholdTime_pos hm hI₀
  have h1m_lt : (1 : ℝ) / m < 1 := (div_lt_one hm_pos).mpr hm
  have hI₀_oo : I₀ ∈ Ioo 0 1 := ⟨hI₀.1, hI₀.2.trans h1m_lt⟩
  have h_inv_sub : 0 < 1 / I₀ - 1 := sub_pos.mpr (one_lt_one_div hI₀_oo.1 hI₀_oo.2)
  rcases lt_trichotomy t_f t₀ with hlt | rfl | hgt
  · rw [delayEquilibriumDuration_of_low ((threshold_low_iff hm hI₀).mpr hlt),
      max_eq_left (sub_nonpos.mpr hlt.le)]
    norm_num
  · have h_low_eq : I₀ * (1 + (m - 1) * Real.exp t₀) = 1 := by
      have hexp : Real.exp t₀ = (1 / I₀ - 1) / (m - 1) := by
        dsimp only [t₀]; rw [Real.exp_sub, Real.exp_log h_inv_sub, Real.exp_log hm1_pos]
      rw [hexp, mul_div_cancel₀ _ hm1_pos.ne']
      field_simp [hI₀_oo.1.ne']
      ring
    have h_high_lt : I₀ * (m - t₀) < 1 := threshold_high_false hm hI₀ ht₀_pos
    rw [delayEquilibriumDuration_of_interior (by linarith) h_high_lt.le]
    have h_arg : (1 / I₀ - 1) * Real.exp (m - 1 - t₀) = (m - 1) * Real.exp (m - 1) := by
      have hexp : Real.exp (m - 1 - t₀) = Real.exp (m - 1) * (Real.exp t₀)⁻¹ := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg]
      have hexp0 : Real.exp t₀ = (1 / I₀ - 1) / (m - 1) := by
        dsimp only [t₀]; rw [Real.exp_sub, Real.exp_log h_inv_sub, Real.exp_log hm1_pos]
      rw [hexp, hexp0]; field_simp [h_inv_sub.ne', hm1_pos.ne']
    rw [h_arg, Real.lambertW_mul_exp_self (by linarith)]
    norm_num
  · have htf_pos : 0 < t_f := ht₀_pos.trans hgt
    have h_not_low : 1 ≤ I₀ * (1 + (m - 1) * Real.exp t_f) :=
      not_lt.mp fun h ↦ absurd ((threshold_low_iff hm hI₀).mp h) (not_lt.mpr hgt.le)
    have h_not_high : I₀ * (m - t_f) ≤ 1 := (threshold_high_false hm hI₀ htf_pos).le
    rw [delayEquilibriumDuration_of_interior h_not_low h_not_high,
      max_eq_right (sub_nonneg.mpr hgt.le)]
    have h_arg : (1 / I₀ - 1) * Real.exp (m - 1 - t_f) =
        (m - 1) * Real.exp (m - 1 - (t_f - t₀)) := by
      have hexp : Real.exp (m - 1 - t_f) =
          (Real.exp t₀)⁻¹ * Real.exp (m - 1 - (t_f - t₀)) := by
        rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
      have hexp0 : Real.exp t₀ = (1 / I₀ - 1) / (m - 1) := by
        dsimp only [t₀]; rw [Real.exp_sub, Real.exp_log h_inv_sub, Real.exp_log hm1_pos]
      rw [hexp, hexp0]; field_simp [h_inv_sub.ne', hm1_pos.ne']
    rw [h_arg]
    have hslope : 1 - 1 / m = (m - 1) / (1 + (m - 1)) := by field_simp [hm_pos.ne']; ring
    rw [hslope]
    exact lambertW_shift_taylor_bound hm1_pos (sub_nonneg.mpr hgt.le)

/-- Quadratic bound in `t_f ^ 2` for the threshold piecewise-linear approximation: for `m > 1`,
`I₀ ∈ (0, 1 / m)`, `t₀ = log (1 / I₀ - 1) - log (m - 1)`, and every `t_f : ℝ`,
`0 ≤ (1 - 1 / m) * max 0 (t_f - t₀) - delayEquilibriumDuration m I₀ t_f ≤ (2 / 27) * t_f ^ 2`. -/
theorem delayEquilibriumDuration_threshold_approx_sq_bound {m I₀ : ℝ} (hm : 1 < m)
    (hI₀ : I₀ ∈ Ioo 0 (1 / m)) (t_f : ℝ) :
    let t₀ := Real.log (1 / I₀ - 1) - Real.log (m - 1)
    0 ≤ (1 - 1 / m) * max 0 (t_f - t₀) - delayEquilibriumDuration m I₀ t_f ∧
      (1 - 1 / m) * max 0 (t_f - t₀) - delayEquilibriumDuration m I₀ t_f ≤
        (2 / 27) * t_f ^ 2 := by
  intro t₀
  have ht₀_pos : 0 < t₀ := thresholdTime_pos hm hI₀
  obtain ⟨h0, h1⟩ := delayEquilibriumDuration_threshold_approx_bound hm hI₀ t_f
  refine ⟨h0, h1.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))⟩
  rcases le_total t_f t₀ with hle | hge
  · rw [max_eq_left (sub_nonpos.mpr hle)]; norm_num; exact sq_nonneg t_f
  · rw [max_eq_right (sub_nonneg.mpr hge)]
    nlinarith [ht₀_pos.trans_le hge]

/-- Big-$O$ threshold expansion at `𝓝 t₀` with remainder `(max 0 (t_f - t₀)) ^ 2`. -/
theorem delayEquilibriumDuration_isBigO_threshold_nhds {m I₀ : ℝ} (hm : 1 < m)
    (hI₀ : I₀ ∈ Ioo 0 (1 / m)) :
    let t₀ := Real.log (1 / I₀ - 1) - Real.log (m - 1)
    (fun t_f ↦ delayEquilibriumDuration m I₀ t_f - (1 - 1 / m) * max 0 (t_f - t₀)) =O[𝓝 t₀]
      (fun t_f ↦ (max 0 (t_f - t₀)) ^ 2) := by
  intro t₀
  refine Asymptotics.IsBigO.of_bound (2 / 27) (Filter.Eventually.of_forall fun t_f ↦ ?_)
  obtain ⟨h0, h1⟩ := delayEquilibriumDuration_threshold_approx_bound hm hI₀ t_f
  rw [norm_sub_rev, Real.norm_of_nonneg h0, Real.norm_of_nonneg (sq_nonneg _)]
  exact h1

/-- Big-$O$ threshold expansion at `𝓝[>] t₀` with remainder `(max 0 (t_f - t₀)) ^ 2`. -/
theorem delayEquilibriumDuration_isBigO_threshold_nhdsWithin {m I₀ : ℝ} (hm : 1 < m)
    (hI₀ : I₀ ∈ Ioo 0 (1 / m)) :
    let t₀ := Real.log (1 / I₀ - 1) - Real.log (m - 1)
    (fun t_f ↦ delayEquilibriumDuration m I₀ t_f - (1 - 1 / m) * max 0 (t_f - t₀)) =O[𝓝[>] t₀]
      (fun t_f ↦ (max 0 (t_f - t₀)) ^ 2) :=
  (delayEquilibriumDuration_isBigO_threshold_nhds hm hI₀).mono nhdsWithin_le_nhds

/-- Big-$O$ threshold expansion in `t_f ^ 2` along any filter `l : Filter ℝ`. -/
theorem delayEquilibriumDuration_isBigO_sq {m I₀ : ℝ} (hm : 1 < m)
    (hI₀ : I₀ ∈ Ioo 0 (1 / m)) (l : Filter ℝ) :
    let t₀ := Real.log (1 / I₀ - 1) - Real.log (m - 1)
    (fun t_f ↦ delayEquilibriumDuration m I₀ t_f - (1 - 1 / m) * max 0 (t_f - t₀)) =O[l]
      (fun t_f ↦ t_f ^ 2) := by
  intro t₀
  refine Asymptotics.IsBigO.of_bound (2 / 27) (Filter.Eventually.of_forall fun t_f ↦ ?_)
  obtain ⟨h0, h1⟩ := delayEquilibriumDuration_threshold_approx_sq_bound hm hI₀ t_f
  rw [norm_sub_rev, Real.norm_of_nonneg h0, Real.norm_of_nonneg (sq_nonneg _)]
  exact h1

end EquilibriumAsymptotics

/-! ### 3. Emblematic Disutility, Epidemic Burden, and Equilibrium Improvement -/

section BurdenAndImprovement

/-- Emblematic restricted disutility `𝓔(xbar) = D(xbar, xbar)` experienced by a typical
initially-susceptible individual under population delay strategy `xbar`. -/
noncomputable def emblematicDisutility (m t_f I₀ xbar : ℝ) : ℝ :=
  restrictedDisutility m t_f I₀ xbar xbar

/-- Definitional equality for `emblematicDisutility`. -/
theorem emblematicDisutility_def (m t_f I₀ : ℝ) :
    emblematicDisutility m t_f I₀ = fun xbar ↦ restrictedDisutility m t_f I₀ xbar xbar := by rfl

/-- Pointwise evaluation of `emblematicDisutility`. -/
@[simp, grind =] theorem emblematicDisutility_apply (m t_f I₀ xbar : ℝ) :
    emblematicDisutility m t_f I₀ xbar = restrictedDisutility m t_f I₀ xbar xbar := by rfl

/-- Exact closed-form formula for `emblematicDisutility` when `I₀ ∈ [0, 1]`. -/
theorem emblematicDisutility_eq_of_Icc {I₀ : ℝ} (hI₀ : I₀ ∈ Icc 0 1) (m t_f xbar : ℝ) :
    emblematicDisutility m t_f I₀ xbar =
      1 - (1 - xbar / m) / (1 - I₀ + I₀ * Real.exp (t_f - xbar)) := by
  rcases hI₀.2.eq_or_lt with rfl | hlt
  · rw [emblematicDisutility_apply, restrictedDisutility_of_one, sub_self, zero_add, one_mul,
      show Real.exp (xbar - t_f) = (Real.exp (t_f - xbar))⁻¹ from by
        rw [← Real.exp_neg, neg_sub], div_eq_inv_mul]
    ring
  · have h1I₀ : 1 - I₀ ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hden1 : I₀ + (1 - I₀) * Real.exp (-(t_f - xbar)) ≠ 0 := by
      have : 0 < I₀ + (1 - I₀) * Real.exp (-(t_f - xbar)) := by
        nlinarith [hI₀.1, Real.exp_pos (-(t_f - xbar))]
      exact this.ne'
    have hden2 : 1 - I₀ + I₀ * Real.exp (t_f - xbar) ≠ 0 := by
      have : 0 < 1 - I₀ + I₀ * Real.exp (t_f - xbar) := by
        nlinarith [hI₀.1, Real.exp_pos (t_f - xbar)]
      exact this.ne'
    rw [emblematicDisutility_apply, restrictedDisutility_of_lt_one hlt, restrictedSurvival_diag,
      one_sub_logisticPrevalence hI₀ (t_f - xbar)]
    have hexp_inv : Real.exp (-(t_f - xbar)) * Real.exp (t_f - xbar) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    field_simp [h1I₀, hden1, hden2]
    calc (I₀ + (1 - I₀) * Real.exp (-(t_f - xbar)) - Real.exp (-(t_f - xbar)) * (1 - xbar / m)) *
          (1 - I₀ + I₀ * Real.exp (t_f - xbar))
        = I₀ * (1 - I₀) + (1 - I₀) ^ 2 * Real.exp (-(t_f - xbar)) + I₀ ^ 2 * Real.exp (t_f - xbar) -
            (1 - I₀) * Real.exp (-(t_f - xbar)) * (1 - xbar / m) +
            (I₀ * (1 - I₀) - I₀ * (1 - xbar / m)) *
              (Real.exp (-(t_f - xbar)) * Real.exp (t_f - xbar)) := by ring
      _ = I₀ * (1 - I₀) + (1 - I₀) ^ 2 * Real.exp (-(t_f - xbar)) + I₀ ^ 2 * Real.exp (t_f - xbar) -
            (1 - I₀) * Real.exp (-(t_f - xbar)) * (1 - xbar / m) +
            (I₀ * (1 - I₀) - I₀ * (1 - xbar / m)) := by rw [hexp_inv, mul_one]
      _ = (I₀ + (1 - I₀) * Real.exp (-(t_f - xbar))) *
            (1 - I₀ + I₀ * Real.exp (t_f - xbar) - (1 - xbar / m)) := by
          linear_combination -(I₀ * (1 - I₀) * hexp_inv)

/-- Exact closed-form formula for `emblematicDisutility` when `I₀ ∈ [0, 1)`. -/
theorem emblematicDisutility_of_lt_one {I₀ : ℝ} (hI₀ : I₀ ∈ Ico 0 1) (m t_f xbar : ℝ) :
    emblematicDisutility m t_f I₀ xbar =
      1 - (1 - xbar / m) / (1 - I₀ + I₀ * Real.exp (t_f - xbar)) :=
  emblematicDisutility_eq_of_Icc ⟨hI₀.1, hI₀.2.le⟩ m t_f xbar

/-- Relative restricted disutility `D̂(x, xbar) = D(x, xbar) / 𝓔(xbar)`. -/
noncomputable def relativeRestrictedDisutility (m t_f I₀ x xbar : ℝ) : ℝ :=
  restrictedDisutility m t_f I₀ x xbar / emblematicDisutility m t_f I₀ xbar

/-- Definitional equality for `relativeRestrictedDisutility`. -/
theorem relativeRestrictedDisutility_def (m t_f I₀ : ℝ) :
    relativeRestrictedDisutility m t_f I₀ =
      fun x xbar ↦ restrictedDisutility m t_f I₀ x xbar / emblematicDisutility m t_f I₀ xbar := by
  rfl

/-- Pointwise evaluation of `relativeRestrictedDisutility`. -/
@[simp, grind =] theorem relativeRestrictedDisutility_apply (m t_f I₀ x xbar : ℝ) :
    relativeRestrictedDisutility m t_f I₀ x xbar =
      restrictedDisutility m t_f I₀ x xbar / emblematicDisutility m t_f I₀ xbar := by rfl

/-- Along the diagonal `x = xbar`, `relativeRestrictedDisutility` equals `1` for `m > 0`,
`t_f > 0`, `I₀ ∈ (0, 1]`, and `xbar ∈ [0, t_f]`. -/
theorem relativeRestrictedDisutility_diag {m t_f I₀ xbar : ℝ} (hm : 0 < m) (htf : 0 < t_f)
    (hI₀ : I₀ ∈ Ioc 0 1) (hxbar : xbar ∈ Icc 0 t_f) :
    relativeRestrictedDisutility m t_f I₀ xbar xbar = 1 := by
  rw [relativeRestrictedDisutility_apply, emblematicDisutility_apply]
  exact div_self (restrictedDisutility_pos hm htf hI₀ hxbar hxbar).ne'

/-- **No free-riding global social optimality**: for `m > 0`, `t_f > 0`, and `I₀ ∈ [0, 1]`,
`x* = delayEquilibriumDuration m I₀ t_f` is the unique global minimizer of
`emblematicDisutility m t_f I₀` on `[0, t_f]`. -/
theorem emblematicDisutility_strictMin {m t_f I₀ xbar : ℝ} (hm : 0 < m) (htf : 0 < t_f)
    (hI₀ : I₀ ∈ Icc 0 1) (hxbar : xbar ∈ Icc 0 t_f)
    (hne : xbar ≠ delayEquilibriumDuration m I₀ t_f) :
    emblematicDisutility m t_f I₀ (delayEquilibriumDuration m I₀ t_f) <
      emblematicDisutility m t_f I₀ xbar := by
  rw [delayEquilibriumDuration_apply] at hne ⊢
  split_ifs with h₁ h₂
  · have hne0 : xbar ≠ 0 := by simpa only [ite_eq_left h₁] using hne
    have h_nash := (isDSISDGStrictNash_iff.mp
      (isDSISDGESS_iff.mp (delay_zero_ess hm htf hI₀ h₁.le)).1).2 xbar hxbar hne0
    have h_eq : restrictedDisutility m t_f I₀ xbar 0 = emblematicDisutility m t_f I₀ xbar := by
      by_cases h1 : I₀ = 1
      · subst h1; simp [emblematicDisutility_apply]
      · have hlt : I₀ < 1 := lt_of_le_of_ne hI₀.2 h1
        rw [emblematicDisutility_apply, restrictedDisutility_of_lt_one hlt,
          restrictedDisutility_of_lt_one hlt, restrictedSurvival_apply, restrictedSurvival_diag,
          max_eq_left hxbar.1, max_eq_left (sub_nonpos.mpr hxbar.1), mul_zero, Real.exp_zero,
          mul_one]
    change restrictedDisutility m t_f I₀ 0 0 < emblematicDisutility m t_f I₀ xbar
    linarith [h_nash]
  · have hnetf : xbar ≠ t_f := by simpa only [ite_eq_right h₁, ite_eq_left h₂] using hne
    have h_inv := (isDSISDGInvasionStable_iff.mp
      (isDSISDGESS_iff.mp (delay_full_ess hm htf hI₀ h₂.le)).2).2 xbar hxbar hnetf
    have h_eq : restrictedDisutility m t_f I₀ t_f xbar = emblematicDisutility m t_f I₀ t_f := by
      by_cases h1 : I₀ = 1
      · subst h1; simp [emblematicDisutility_apply]
      · have hlt : I₀ < 1 := lt_of_le_of_ne hI₀.2 h1
        rw [emblematicDisutility_apply, restrictedDisutility_of_lt_one hlt,
          restrictedDisutility_of_lt_one hlt, restrictedSurvival_apply, restrictedSurvival_diag,
          max_eq_left hxbar.2, max_eq_left (sub_nonpos.mpr hxbar.2), mul_zero, Real.exp_zero,
          mul_one]
    change emblematicDisutility m t_f I₀ t_f < restrictedDisutility m t_f I₀ xbar xbar
    linarith [h_inv]
  · push Not at h₁ h₂
    have hI₀_pos : 0 < I₀ := by
      rcases hI₀.1.eq_or_lt with rfl | hpos
      · norm_num at h₁
      · exact hpos
    have hx_eq_def : m - 1 - Real.lambertW ((1 / I₀ - 1) * Real.exp (m - 1 - t_f)) =
        delayEquilibriumDuration m I₀ t_f :=
      (delayEquilibriumDuration_of_interior h₁ h₂).symm
    have h_eq : logisticPrevalence I₀
        (t_f - (m - 1 - Real.lambertW ((1 / I₀ - 1) * Real.exp (m - 1 - t_f)))) =
        1 / (m - (m - 1 - Real.lambertW ((1 / I₀ - 1) * Real.exp (m - 1 - t_f)))) := by
      rw [hx_eq_def]; exact delayEquilibriumDuration_prevalence_eq ⟨hI₀_pos, hI₀.2⟩ h₁ h₂
    have hx_lt_m : m - 1 - Real.lambertW ((1 / I₀ - 1) * Real.exp (m - 1 - t_f)) < m := by
      have : 0 ≤ Real.lambertW ((1 / I₀ - 1) * Real.exp (m - 1 - t_f)) :=
        Real.lambertW_nonneg (mul_nonneg (sub_nonneg.mpr (one_le_one_div hI₀_pos hI₀.2))
          (Real.exp_pos _).le)
      linarith
    set x := m - 1 - Real.lambertW ((1 / I₀ - 1) * Real.exp (m - 1 - t_f))
    have hne_x : xbar ≠ x := by
      simpa only [ite_eq_right (not_lt.mpr h₁), ite_eq_right (not_lt.mpr h₂)] using hne
    by_cases h1 : I₀ = 1
    · subst h1
      have h_nash := delay_interior_nash hm hI₀ hx_lt_m.ne h_eq hne_x
      simpa [emblematicDisutility_apply, restrictedDisutility_of_one] using h_nash
    · have hI₀_oo : I₀ ∈ Ioo 0 1 := ⟨hI₀_pos, lt_of_le_of_ne hI₀.2 h1⟩
      have hmin := second_special_global_min hm hI₀_oo h_eq hne_x
      have h1I₀_pos : 0 < 1 - I₀ := sub_pos.mpr hI₀_oo.2
      have hrew : ∀ z : ℝ, emblematicDisutility m t_f I₀ z =
          1 + ((1 - logisticPrevalence I₀ (t_f - z)) * (z / m - 1)) / (1 - I₀) := fun z ↦ by
        rw [emblematicDisutility_apply, restrictedDisutility_of_lt_one hI₀_oo.2,
          restrictedSurvival_diag]
        ring
      rw [hrew x, hrew xbar]
      linarith [div_lt_div_of_pos_right hmin h1I₀_pos]

/-- Non-strict global minimization of `emblematicDisutility m t_f I₀` on `[0, t_f]` at
`delayEquilibriumDuration m I₀ t_f`. -/
theorem emblematicDisutility_min {m t_f I₀ xbar : ℝ} (hm : 0 < m) (htf : 0 < t_f)
    (hI₀ : I₀ ∈ Icc 0 1) (hxbar : xbar ∈ Icc 0 t_f) :
    emblematicDisutility m t_f I₀ (delayEquilibriumDuration m I₀ t_f) ≤
      emblematicDisutility m t_f I₀ xbar := by
  rcases eq_or_ne xbar (delayEquilibriumDuration m I₀ t_f) with rfl | hne
  · exact le_rfl
  · exact (emblematicDisutility_strictMin hm htf hI₀ hxbar hne).le

/-- Evaluation of `emblematicDisutility` at `xbar = 0` for `I₀ < 1`. -/
theorem emblematicDisutility_at_zero {I₀ : ℝ} (hI₀ : I₀ < 1) (m t_f : ℝ) :
    emblematicDisutility m t_f I₀ 0 = (logisticPrevalence I₀ t_f - I₀) / (1 - I₀) := by
  have h1 : 1 - I₀ ≠ 0 := sub_ne_zero.mpr hI₀.ne'
  rw [emblematicDisutility_apply, restrictedDisutility_of_lt_one hI₀, restrictedSurvival_diag]
  simp only [sub_zero, zero_div, mul_one]
  field_simp [h1]
  ring

/-- Evaluation of `emblematicDisutility` at full distancing `xbar = t_f`. -/
theorem emblematicDisutility_at_full (m t_f I₀ : ℝ) :
    emblematicDisutility m t_f I₀ t_f = t_f / m := by
  rw [emblematicDisutility_apply, restrictedDisutility_apply]
  split_ifs with h1
  · simp
  · have h1_ne : 1 - I₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    rw [restrictedSurvival_diag, sub_self, logisticPrevalence_zero]
    field_simp [h1_ne]
    ring

/-- Equilibrium formula for `emblematicDisutility` when
`logisticPrevalence I₀ (t_f - x) = 1 / (m - x)`, `I₀ < 1`, `m > 0`, and `x < m`. -/
theorem emblematicDisutility_of_prevalence_eq {m t_f I₀ x : ℝ} (hm : 0 < m) (hI₀ : I₀ < 1)
    (hxm : x < m) (h_eq : logisticPrevalence I₀ (t_f - x) = 1 / (m - x)) :
    emblematicDisutility m t_f I₀ x = (1 + x - m * I₀) / (m * (1 - I₀)) := by
  have h1 : 1 - I₀ ≠ 0 := sub_ne_zero.mpr hI₀.ne'
  have hmx : m - x ≠ 0 := (sub_pos.mpr hxm).ne'
  rw [emblematicDisutility_apply, restrictedDisutility_of_lt_one hI₀, restrictedSurvival_diag, h_eq]
  field_simp [hm.ne', h1, hmx]
  ring

/-- Interior equilibrium formula for `emblematicDisutility`: when `m > 0`, `t_f > 0`, `I₀ ∈ [0, 1)`,
and `x* = delayEquilibriumDuration m I₀ t_f` lies in `(0, t_f)`,
`emblematicDisutility m t_f I₀ x* = (1 + x* - m * I₀) / (m * (1 - I₀))`. -/
theorem emblematicDisutility_interior {m t_f I₀ : ℝ} (hm : 0 < m) (htf : 0 < t_f)
    (hI₀ : I₀ ∈ Ico 0 1) (hx_mem : delayEquilibriumDuration m I₀ t_f ∈ Ioo 0 t_f) :
    emblematicDisutility m t_f I₀ (delayEquilibriumDuration m I₀ t_f) =
      (1 + delayEquilibriumDuration m I₀ t_f - m * I₀) / (m * (1 - I₀)) := by
  have hI₀_pos : 0 < I₀ := by
    rcases hI₀.1.eq_or_lt with rfl | hpos
    · rw [delayEquilibriumDuration_zero_infected] at hx_mem; linarith [hx_mem.1]
    · exact hpos
  have h_not_low : 1 ≤ I₀ * (1 + (m - 1) * Real.exp t_f) := by
    by_contra hlt; push Not at hlt
    rw [delayEquilibriumDuration_of_low hlt] at hx_mem
    linarith [hx_mem.1]
  have h_not_high : I₀ * (m - t_f) ≤ 1 := by
    by_contra hgt; push Not at hgt
    rw [delayEquilibriumDuration_of_high htf ⟨hI₀.1, hI₀.2.le⟩ m hgt] at hx_mem
    linarith [hx_mem.2]
  have h_eq := delayEquilibriumDuration_prevalence_eq ⟨hI₀_pos, hI₀.2.le⟩ h_not_low h_not_high
  have hx_lt_m : delayEquilibriumDuration m I₀ t_f < m :=
    sub_pos.mp (one_div_pos.mp (h_eq ▸ logisticPrevalence_pos ⟨hI₀_pos, hI₀.2.le⟩ _))
  exact emblematicDisutility_of_prevalence_eq hm hI₀.2 hx_lt_m h_eq

/-- Piecewise closed-form summary of `emblematicDisutility` at
`x* = delayEquilibriumDuration m I₀ t_f` for `m > 0`, `t_f > 0`, and `I₀ ∈ [0, 1)`. -/
theorem emblematicDisutility_equilibrium_cases {m t_f I₀ : ℝ} (hm : 0 < m) (htf : 0 < t_f)
    (hI₀ : I₀ ∈ Ico 0 1) :
    let x := delayEquilibriumDuration m I₀ t_f
    (x = 0 → emblematicDisutility m t_f I₀ x = (logisticPrevalence I₀ t_f - I₀) / (1 - I₀)) ∧
      (x ∈ Ioo 0 t_f → emblematicDisutility m t_f I₀ x = (1 + x - m * I₀) / (m * (1 - I₀))) ∧
      (x = t_f → emblematicDisutility m t_f I₀ x = t_f / m) := by
  intro x
  refine ⟨fun hx0 ↦ ?_, fun hx_oo ↦ emblematicDisutility_interior hm htf hI₀ hx_oo, fun hxtf ↦ ?_⟩
  · rw [hx0]; exact emblematicDisutility_at_zero hI₀.2 m t_f
  · rw [hxtf]; exact emblematicDisutility_at_full m t_f I₀

/-- Epidemic burden `B(xbar) = I₀ + (1 - I₀) * 𝓔(xbar)` across the whole population. -/
noncomputable def epidemicBurden (m t_f I₀ xbar : ℝ) : ℝ :=
  I₀ + (1 - I₀) * emblematicDisutility m t_f I₀ xbar

/-- Definitional equality for `epidemicBurden`. -/
theorem epidemicBurden_def (m t_f I₀ : ℝ) :
    epidemicBurden m t_f I₀ = fun xbar ↦ I₀ + (1 - I₀) * emblematicDisutility m t_f I₀ xbar := by
  rfl

/-- Pointwise evaluation of `epidemicBurden`. -/
@[simp, grind =] theorem epidemicBurden_apply (m t_f I₀ xbar : ℝ) :
    epidemicBurden m t_f I₀ xbar = I₀ + (1 - I₀) * emblematicDisutility m t_f I₀ xbar := by rfl

/-- Closed-form epidemic burden `B(xbar) = I(t_f - xbar) + (xbar / m) * (1 - I(t_f - xbar))` for
`I₀ ∈ [0, 1]`. -/
theorem epidemicBurden_eq {I₀ : ℝ} (hI₀ : I₀ ∈ Icc 0 1) (m t_f xbar : ℝ) :
    epidemicBurden m t_f I₀ xbar =
      logisticPrevalence I₀ (t_f - xbar) +
        (xbar / m) * (1 - logisticPrevalence I₀ (t_f - xbar)) := by
  rw [epidemicBurden_apply, emblematicDisutility_apply]
  by_cases h1 : I₀ = 1
  · subst h1; simp
  · have hlt : I₀ < 1 := lt_of_le_of_ne hI₀.2 h1
    have h1_ne : 1 - I₀ ≠ 0 := sub_ne_zero.mpr hlt.ne'
    rw [restrictedDisutility_of_lt_one hlt, restrictedSurvival_diag]
    field_simp [h1_ne]
    ring

/-- Global minimization of `epidemicBurden m t_f I₀` on `[0, t_f]` at
`delayEquilibriumDuration m I₀ t_f`. -/
theorem epidemicBurden_min {m t_f I₀ xbar : ℝ} (hm : 0 < m) (htf : 0 < t_f)
    (hI₀ : I₀ ∈ Icc 0 1) (hxbar : xbar ∈ Icc 0 t_f) :
    epidemicBurden m t_f I₀ (delayEquilibriumDuration m I₀ t_f) ≤
      epidemicBurden m t_f I₀ xbar := by
  rw [epidemicBurden_apply, epidemicBurden_apply]
  exact add_le_add_right
    (mul_le_mul_of_nonneg_left (emblematicDisutility_min hm htf hI₀ hxbar) (sub_nonneg.mpr hI₀.2))
    I₀

/-- Strict global minimization of `epidemicBurden m t_f I₀` on `[0, t_f]` at
`delayEquilibriumDuration m I₀ t_f` when `I₀ < 1`. -/
theorem epidemicBurden_strictMin {m t_f I₀ xbar : ℝ} (hm : 0 < m) (htf : 0 < t_f)
    (hI₀ : I₀ ∈ Ico 0 1) (hxbar : xbar ∈ Icc 0 t_f)
    (hne : xbar ≠ delayEquilibriumDuration m I₀ t_f) :
    epidemicBurden m t_f I₀ (delayEquilibriumDuration m I₀ t_f) <
      epidemicBurden m t_f I₀ xbar := by
  rw [epidemicBurden_apply, epidemicBurden_apply]
  exact add_lt_add_right
    (mul_lt_mul_of_pos_left (emblematicDisutility_strictMin hm htf ⟨hI₀.1, hI₀.2.le⟩ hxbar hne)
      (sub_pos.mpr hI₀.2))
    I₀

private lemma epidemicBurden_mono_horizon_right {m I₀ x t₁ t₂ : ℝ} (hm : 0 < m)
    (hI₀ : I₀ ∈ Icc 0 1) (hx : x ≤ m) (ht : t₁ ≤ t₂) :
    epidemicBurden m t₁ I₀ x ≤ epidemicBurden m t₂ I₀ x := by
  rw [epidemicBurden_eq hI₀, epidemicBurden_eq hI₀]
  have hI_le : logisticPrevalence I₀ (t₁ - x) ≤ logisticPrevalence I₀ (t₂ - x) := by
    rcases hI₀.1.eq_or_lt with rfl | hpos
    · simp
    · rcases hI₀.2.eq_or_lt with rfl | hlt
      · simp
      · exact (logisticPrevalence_strictMono ⟨hpos, hlt⟩).monotone (by linarith)
  have hxm_nn : 0 ≤ 1 - x / m := sub_nonneg.mpr ((div_le_one hm).mpr hx)
  nlinarith

/-- Monotonicity of equilibrium epidemic burden in game duration `t_f`: if `m > 0`,
`I₀ ∈ [0, 1]`, and `0 < t₁ ≤ t₂`, then
`epidemicBurden m t₁ I₀ (delayEquilibriumDuration m I₀ t₁) ≤`
`epidemicBurden m t₂ I₀ (delayEquilibriumDuration m I₀ t₂)`. -/
theorem epidemicBurden_equilibrium_monotone_horizon {m I₀ t₁ t₂ : ℝ} (hm : 0 < m)
    (hI₀ : I₀ ∈ Icc 0 1) (ht₁ : 0 < t₁) (ht : t₁ ≤ t₂) :
    epidemicBurden m t₁ I₀ (delayEquilibriumDuration m I₀ t₁) ≤
      epidemicBurden m t₂ I₀ (delayEquilibriumDuration m I₀ t₂) := by
  have ht₂ : 0 < t₂ := ht₁.trans_le ht
  set x₂ := delayEquilibriumDuration m I₀ t₂
  have hx₂_cc : x₂ ∈ Icc 0 t₂ := delayEquilibriumDuration_mem_Icc ht₂ hI₀ m
  have hx₂_le_m : x₂ ≤ m := delayEquilibriumDuration_le_self hm ht₂ hI₀
  rcases le_total x₂ t₁ with hle | hgt
  · exact (epidemicBurden_min hm ht₁ hI₀ ⟨hx₂_cc.1, hle⟩).trans
      (epidemicBurden_mono_horizon_right hm hI₀ hx₂_le_m ht)
  · have hI₀_pos : 0 < I₀ := by
      rcases hI₀.1.eq_or_lt with rfl | hpos
      · dsimp only [x₂] at hgt; rw [delayEquilibriumDuration_zero_infected] at hgt
        linarith
      · exact hpos
    rcases hI₀.2.eq_or_lt with rfl | hlt
    · simp [epidemicBurden_apply]
    · have hoo : I₀ ∈ Ioo 0 1 := ⟨hI₀_pos, hlt⟩
      have hB1_le : epidemicBurden m t₁ I₀ (delayEquilibriumDuration m I₀ t₁) ≤
          I₀ + (t₁ / m) * (1 - I₀) := by
        have hmin := epidemicBurden_min hm ht₁ hI₀ ⟨ht₁.le, le_rfl⟩
        rw [epidemicBurden_eq hI₀ m t₁ t₁, sub_self, logisticPrevalence_zero] at hmin
        exact hmin
      rcases eq_or_lt_of_le hx₂_cc.2 with hx₂_eq | hx₂_lt
      · have hB2_eq : epidemicBurden m t₂ I₀ x₂ = I₀ + (t₂ / m) * (1 - I₀) := by
          rw [hx₂_eq, epidemicBurden_eq hI₀, sub_self, logisticPrevalence_zero]
        have h1I₀_nn : 0 ≤ 1 - I₀ := sub_nonneg.mpr hI₀.2
        have h_inc : I₀ + (t₁ / m) * (1 - I₀) ≤ I₀ + (t₂ / m) * (1 - I₀) := by
          nlinarith [div_le_div_of_nonneg_right ht hm.le]
        exact hB1_le.trans (hB2_eq ▸ h_inc)
      · have h_not_low : 1 ≤ I₀ * (1 + (m - 1) * Real.exp t₂) := by
          by_contra hlow; push Not at hlow
          dsimp only [x₂] at hgt; rw [delayEquilibriumDuration_of_low hlow] at hgt
          linarith
        have h_not_high : I₀ * (m - t₂) ≤ 1 := by
          by_contra hhigh; push Not at hhigh
          have : x₂ = t₂ := delayEquilibriumDuration_of_high ht₂ hI₀ m hhigh
          linarith
        have h_eq : logisticPrevalence I₀ (t₂ - x₂) = 1 / (m - x₂) :=
          delayEquilibriumDuration_prevalence_eq ⟨hI₀_pos, hI₀.2⟩ h_not_low h_not_high
        have hx₂_lt_m : x₂ < m :=
          sub_pos.mp (one_div_pos.mp (h_eq ▸ logisticPrevalence_pos ⟨hI₀_pos, hI₀.2⟩ _))
        have hmx₂_ne : m - x₂ ≠ 0 := (sub_pos.mpr hx₂_lt_m).ne'
        have hB2_eq : epidemicBurden m t₂ I₀ x₂ = (1 + x₂) / m := by
          rw [epidemicBurden_eq hI₀, h_eq]
          field_simp [hm.ne', hmx₂_ne]
          ring
        have hI₀_lt_inv : I₀ < 1 / (m - x₂) := by
          have h0 : logisticPrevalence I₀ 0 < logisticPrevalence I₀ (t₂ - x₂) :=
            logisticPrevalence_strictMono hoo (sub_pos.mpr hx₂_lt)
          rwa [logisticPrevalence_zero, h_eq] at h0
        have hI₀_mul_lt : I₀ * (m - x₂) < 1 := (lt_div_iff₀ (sub_pos.mpr hx₂_lt_m)).mp hI₀_lt_inv
        have h_gap : 0 ≤ (1 + x₂) / m - (I₀ + (t₁ / m) * (1 - I₀)) := by
          have hnum : 0 ≤ (1 - I₀ * (m - x₂)) + (1 - I₀) * (x₂ - t₁) :=
            add_nonneg (sub_nonneg.mpr hI₀_mul_lt.le)
              (mul_nonneg (sub_nonneg.mpr hI₀.2) (sub_nonneg.mpr hgt))
          have hid : (1 + x₂) / m - (I₀ + (t₁ / m) * (1 - I₀)) =
              ((1 - I₀ * (m - x₂)) + (1 - I₀) * (x₂ - t₁)) / m := by
            field_simp [hm.ne']
            ring
          rw [hid]
          exact div_nonneg hnum hm.le
        linarith

/-- Equilibrium improvement-over-indifference `ΔB* = B(0) - B(x*)` measuring the population
burden reduction achieved by equilibrium distancing relative to zero distancing. -/
noncomputable def equilibriumImprovement (m t_f I₀ : ℝ) : ℝ :=
  epidemicBurden m t_f I₀ 0 - epidemicBurden m t_f I₀ (delayEquilibriumDuration m I₀ t_f)

/-- Definitional equality for `equilibriumImprovement`. -/
theorem equilibriumImprovement_def (m t_f I₀ : ℝ) :
    equilibriumImprovement m t_f I₀ =
      epidemicBurden m t_f I₀ 0 - epidemicBurden m t_f I₀ (delayEquilibriumDuration m I₀ t_f) := by
  rfl

/-- Pointwise evaluation of `equilibriumImprovement`. -/
@[simp, grind =] theorem equilibriumImprovement_apply (m t_f I₀ : ℝ) :
    equilibriumImprovement m t_f I₀ =
      epidemicBurden m t_f I₀ 0 - epidemicBurden m t_f I₀ (delayEquilibriumDuration m I₀ t_f) := by
  rfl

/-- Equilibrium improvement-over-indifference is always nonnegative for `m > 0`, `t_f > 0`,
and `I₀ ∈ [0, 1]`. -/
theorem equilibriumImprovement_nonneg {m t_f I₀ : ℝ} (hm : 0 < m) (htf : 0 < t_f)
    (hI₀ : I₀ ∈ Icc 0 1) :
    0 ≤ equilibriumImprovement m t_f I₀ :=
  sub_nonneg.mpr (epidemicBurden_min hm htf hI₀ ⟨le_rfl, htf.le⟩)

/-- Upper bound `equilibriumImprovement m t_f I₀ ≤ epidemicBurden m t_f I₀ 0`. -/
theorem equilibriumImprovement_le_burden_zero {m t_f I₀ : ℝ} (hm : 0 < m) (htf : 0 < t_f)
    (hI₀ : I₀ ∈ Icc 0 1) :
    equilibriumImprovement m t_f I₀ ≤ epidemicBurden m t_f I₀ 0 := by
  have hx := delayEquilibriumDuration_mem_Icc htf hI₀ m
  have hB_nn : 0 ≤ epidemicBurden m t_f I₀ (delayEquilibriumDuration m I₀ t_f) := by
    rw [epidemicBurden_eq hI₀]
    have hI_nonneg : 0 ≤ logisticPrevalence I₀ (t_f - delayEquilibriumDuration m I₀ t_f) := by
      rcases hI₀.1.eq_or_lt with rfl | hpos
      · simp
      · exact (logisticPrevalence_pos ⟨hpos, hI₀.2⟩ _).le
    have hI_le_one : logisticPrevalence I₀ (t_f - delayEquilibriumDuration m I₀ t_f) ≤ 1 := by
      rcases hI₀.2.eq_or_lt with rfl | hlt
      · simp
      · exact (logisticPrevalence_lt_one ⟨hI₀.1, hlt⟩ _).le
    have hxm : 0 ≤ delayEquilibriumDuration m I₀ t_f / m := div_nonneg hx.1 hm.le
    exact add_nonneg hI_nonneg (mul_nonneg hxm (sub_nonneg.mpr hI_le_one))
  linarith [equilibriumImprovement_apply m t_f I₀]

/-- Small-initial-prevalence limit: for fixed `m > 0` and `t_f > 0`,
`equilibriumImprovement m t_f I₀ → 0` as `I₀ → 0⁺`. -/
theorem tendsto_equilibriumImprovement_zero_right {m t_f : ℝ} (hm : 0 < m) (htf : 0 < t_f) :
    Tendsto (fun I₀ ↦ equilibriumImprovement m t_f I₀) (𝓝[>] 0) (𝓝 0) := by
  have hB0_lim : Tendsto (fun I₀ ↦ logisticPrevalence I₀ t_f) (𝓝[>] 0) (𝓝 0) := by
    have hden_lim : Tendsto (fun I₀ : ℝ ↦ I₀ + (1 - I₀) * Real.exp (-t_f)) (𝓝 0)
        (𝓝 (Real.exp (-t_f))) := by
      have hc : Continuous fun I₀ : ℝ ↦ I₀ + (1 - I₀) * Real.exp (-t_f) := by fun_prop
      simpa using hc.continuousAt.tendsto (x := (0 : ℝ))
    have hlim : Tendsto (fun I₀ : ℝ ↦ I₀ / (I₀ + (1 - I₀) * Real.exp (-t_f))) (𝓝 0) (𝓝 0) := by
      have hdiv := continuousAt_id.tendsto.div hden_lim (Real.exp_pos (-t_f)).ne'
      have hdiv' : Tendsto (fun I₀ : ℝ ↦ I₀ / (I₀ + (1 - I₀) * Real.exp (-t_f)))
          (𝓝 0) (𝓝 (0 / Real.exp (-t_f))) := hdiv
      rwa [zero_div] at hdiv'
    exact (hlim.mono_left nhdsWithin_le_nhds).congr fun I₀ ↦ (logisticPrevalence_apply I₀ t_f).symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB0_lim ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with I₀ hI₀
    exact equilibriumImprovement_nonneg hm htf ⟨hI₀.1.le, hI₀.2.le⟩
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with I₀ hI₀
    have hB0_eq : epidemicBurden m t_f I₀ 0 = logisticPrevalence I₀ t_f := by
      rw [epidemicBurden_eq ⟨hI₀.1.le, hI₀.2.le⟩]
      simp
    rw [← hB0_eq]
    have hx := delayEquilibriumDuration_mem_Icc htf ⟨hI₀.1.le, hI₀.2.le⟩ m
    have hB_nn : 0 ≤ epidemicBurden m t_f I₀ (delayEquilibriumDuration m I₀ t_f) := by
      rw [epidemicBurden_eq ⟨hI₀.1.le, hI₀.2.le⟩]
      have hI_pos := (logisticPrevalence_pos ⟨hI₀.1, hI₀.2.le⟩
        (t_f - delayEquilibriumDuration m I₀ t_f)).le
      have hI_lt := (logisticPrevalence_lt_one ⟨hI₀.1.le, hI₀.2⟩
        (t_f - delayEquilibriumDuration m I₀ t_f)).le
      exact add_nonneg hI_pos (mul_nonneg (div_nonneg hx.1 hm.le) (sub_nonneg.mpr hI_lt))
    linarith [equilibriumImprovement_apply m t_f I₀]

/-- Large-horizon limit: for fixed `m > 0` and `I₀ ∈ (0, 1]`,
`equilibriumImprovement m t_f I₀ → 0` as `t_f → +∞`. -/
theorem tendsto_equilibriumImprovement_atTop {m I₀ : ℝ} (hm : 0 < m) (hI₀ : I₀ ∈ Ioc 0 1) :
    Tendsto (fun t_f ↦ equilibriumImprovement m t_f I₀) atTop (𝓝 0) := by
  have hI₀_cc : I₀ ∈ Icc 0 1 := ⟨hI₀.1.le, hI₀.2⟩
  have h_inv_lim : Tendsto (fun t_f ↦ 1 - logisticPrevalence I₀ t_f) atTop (𝓝 0) := by
    have hden_top : Tendsto (fun t_f : ℝ ↦ (I₀ + (1 - I₀) * Real.exp (-t_f))) atTop (𝓝 I₀) := by
      have hexp : Tendsto (fun t_f : ℝ ↦ Real.exp (-t_f)) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hexp)
    have hI_lim : Tendsto (fun t_f ↦ logisticPrevalence I₀ t_f) atTop (𝓝 1) := by
      have hdiv := (tendsto_const_nhds (x := I₀)).div hden_top hI₀.1.ne'
      rw [div_self hI₀.1.ne'] at hdiv
      exact hdiv.congr fun t_f ↦ (logisticPrevalence_apply I₀ t_f).symm
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hI_lim
    simpa only [sub_self] using hsub
  have h_gap_lim : Tendsto (fun t_f ↦
      1 - logisticPrevalence I₀ (t_f - delayEquilibriumDuration m I₀ t_f)) atTop (𝓝 0) := by
    have hsub_top : Tendsto (fun t_f ↦ t_f - delayEquilibriumDuration m I₀ t_f) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro M
      refine ⟨max 1 (M + m), fun t_f ht_f ↦ ?_⟩
      have htf_pos : 0 < t_f := lt_of_lt_of_le zero_lt_one ((le_max_left 1 (M + m)).trans ht_f)
      have hx_le : delayEquilibriumDuration m I₀ t_f ≤ m :=
        delayEquilibriumDuration_le_self hm htf_pos hI₀_cc
      linarith [(le_max_right 1 (M + m)).trans ht_f]
    exact h_inv_lim.comp hsub_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_gap_lim ?_ ?_
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t_f htf
    exact equilibriumImprovement_nonneg hm htf hI₀_cc
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t_f htf
    have hx_nn : 0 ≤ delayEquilibriumDuration m I₀ t_f :=
      (delayEquilibriumDuration_mem_Icc htf hI₀_cc m).1
    have hB0_le : epidemicBurden m t_f I₀ 0 ≤ 1 := by
      rw [epidemicBurden_eq hI₀_cc]
      simp only [sub_zero, zero_div, zero_mul, add_zero]
      rcases hI₀.2.eq_or_lt with rfl | hlt
      · simp
      · exact (logisticPrevalence_lt_one ⟨hI₀.1.le, hlt⟩ t_f).le
    have hBstar_ge : logisticPrevalence I₀ (t_f - delayEquilibriumDuration m I₀ t_f) ≤
        epidemicBurden m t_f I₀ (delayEquilibriumDuration m I₀ t_f) := by
      rw [epidemicBurden_eq hI₀_cc]
      have h1I_nn : 0 ≤ 1 - logisticPrevalence I₀ (t_f - delayEquilibriumDuration m I₀ t_f) := by
        rcases hI₀.2.eq_or_lt with rfl | hlt
        · simp
        · exact (sub_pos.mpr (logisticPrevalence_lt_one ⟨hI₀.1.le, hlt⟩ _)).le
      linarith [mul_nonneg (div_nonneg hx_nn hm.le) h1I_nn]
    rw [equilibriumImprovement_apply]
    linarith

/-- Antitonicity of equilibrium epidemic burden in distancing efficiency `m`: if `0 < m₁ ≤ m₂`,
`t_f > 0`, and `I₀ ∈ [0, 1]`, then
`epidemicBurden m₂ t_f I₀ (delayEquilibriumDuration m₂ I₀ t_f) ≤`
`epidemicBurden m₁ t_f I₀ (delayEquilibriumDuration m₁ I₀ t_f)`. -/
theorem epidemicBurden_equilibrium_antitone_efficiency {m₁ m₂ t_f I₀ : ℝ} (hm₁ : 0 < m₁)
    (hm : m₁ ≤ m₂) (htf : 0 < t_f) (hI₀ : I₀ ∈ Icc 0 1) :
    epidemicBurden m₂ t_f I₀ (delayEquilibriumDuration m₂ I₀ t_f) ≤
      epidemicBurden m₁ t_f I₀ (delayEquilibriumDuration m₁ I₀ t_f) := by
  have hm₂ : 0 < m₂ := hm₁.trans_le hm
  set x₁ := delayEquilibriumDuration m₁ I₀ t_f
  have hx₁_mem : x₁ ∈ Icc 0 t_f := delayEquilibriumDuration_mem_Icc htf hI₀ m₁
  refine (epidemicBurden_min hm₂ htf hI₀ hx₁_mem).trans ?_
  rw [epidemicBurden_eq hI₀, epidemicBurden_eq hI₀]
  have h1I_nn : 0 ≤ 1 - logisticPrevalence I₀ (t_f - x₁) := by
    rcases hI₀.2.eq_or_lt with rfl | hlt
    · simp
    · exact sub_nonneg.mpr (logisticPrevalence_lt_one ⟨hI₀.1, hlt⟩ _).le
  have hdiv_le : x₁ / m₂ ≤ x₁ / m₁ := div_le_div_of_nonneg_left hx₁_mem.1 hm₁ hm
  exact add_le_add_right (mul_le_mul_of_nonneg_right hdiv_le h1I_nn) _

/-- Uniform efficiency-only upper bound on improvement-over-indifference: for all `m > 0`,
`t_f > 0`, and `I₀ ∈ [0, 1]`, `equilibriumImprovement m t_f I₀ ≤ max 0 (1 - 1 / m)`. -/
theorem equilibriumImprovement_le_one_sub_inv {m t_f I₀ : ℝ} (hm : 0 < m) (htf : 0 < t_f)
    (hI₀ : I₀ ∈ Icc 0 1) :
    equilibriumImprovement m t_f I₀ ≤ max 0 (1 - 1 / m) := by
  rcases le_or_gt m 1 with hm_le | hm_gt
  · rw [equilibriumImprovement_apply, delayEquilibriumDuration_apply]
    split_ifs with h₁ h₂
    · simp
    · have : 0 < (1 - m + t_f) := by linarith
      exfalso; nlinarith [hI₀.1, hI₀.2]
    · have hm_exp : (m - 1) * Real.exp t_f ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hm_le) (Real.exp_pos t_f).le
      have hI₀_one : I₀ = 1 := le_antisymm hI₀.2 (by nlinarith [hI₀.1])
      subst hI₀_one; simp [epidemicBurden_apply]
  · have hmax : max (0 : ℝ) (1 - 1 / m) = 1 - 1 / m := by
      have : (0 : ℝ) ≤ 1 - 1 / m := sub_nonneg.mpr ((div_le_one hm).mpr hm_gt.le)
      exact max_eq_right this
    rw [hmax]
    have hB0_le : epidemicBurden m t_f I₀ 0 ≤ 1 := by
      rw [epidemicBurden_eq hI₀]; simp only [sub_zero, zero_div, zero_mul, add_zero]
      rcases hI₀.2.eq_or_lt with rfl | hlt
      · simp
      · exact (logisticPrevalence_lt_one ⟨hI₀.1, hlt⟩ t_f).le
    rw [equilibriumImprovement_apply, delayEquilibriumDuration_apply]
    split_ifs with h₁ h₂
    · rw [sub_self]; exact sub_nonneg.mpr ((div_le_one hm).mpr hm_gt.le)
    · have hB_eq : epidemicBurden m t_f I₀ t_f = (I₀ * (m - t_f) + t_f) / m := by
        rw [epidemicBurden_eq hI₀, sub_self, logisticPrevalence_zero]
        field_simp [hm.ne']; ring
      have hinv_le : 1 / m ≤ epidemicBurden m t_f I₀ t_f := by
        rw [hB_eq]; exact div_le_div_of_nonneg_right (by linarith) hm.le
      linarith
    · push Not at h₁ h₂
      rcases hI₀.1.eq_or_lt with rfl | hI₀_pos
      · norm_num at h₁
      · rcases hI₀.2.eq_or_lt with rfl | hI₀_lt
        · simp only [epidemicBurden_apply, sub_self, zero_mul, add_zero]
          exact sub_nonneg.mpr ((div_le_one hm).mpr hm_gt.le)
        · set x : ℝ := m - 1 - Real.lambertW ((1 / I₀ - 1) * Real.exp (m - 1 - t_f))
          have hx_def : x = delayEquilibriumDuration m I₀ t_f :=
            (delayEquilibriumDuration_of_interior h₁ h₂).symm
          have hx_nn : 0 ≤ x := hx_def ▸ (delayEquilibriumDuration_mem_Icc htf hI₀ m).1
          have h_eq : logisticPrevalence I₀ (t_f - x) = 1 / (m - x) :=
            hx_def ▸ delayEquilibriumDuration_prevalence_eq ⟨hI₀_pos, hI₀_lt.le⟩ h₁ h₂
          have hmx_pos : 0 < m - x :=
            one_div_pos.mp (h_eq ▸ logisticPrevalence_pos ⟨hI₀_pos, hI₀_lt.le⟩ _)
          have hB_eq : epidemicBurden m t_f I₀ x = (1 + x) / m := by
            rw [epidemicBurden_eq hI₀, h_eq]; field_simp [hm.ne', hmx_pos.ne']; ring
          have hinv_le : 1 / m ≤ (1 + x) / m := div_le_div_of_nonneg_right (by linarith) hm.le
          change epidemicBurden m t_f I₀ 0 - epidemicBurden m t_f I₀ x ≤ 1 - 1 / m
          linarith

/-- **Section 4.2 (`𝓔(xbar)`, Eq. (17) at `main.tex:710-712`) Discrepancy Witness**: at `m = 2`,
`t_f = 1`, `I₀ = 1 / 2`, `xbar = 0`, the true emblematic disutility
`1 - (1 - xbar / m) / (1 - I₀ + I₀ exp(t_f - xbar))` is strictly smaller than the value
`1 - (1 - xbar / m) / (1 - I₀ + exp(t_f - xbar))` printed in `arXiv:2603.12107v3` (which omits
`I₀` multiplying `exp(t_f - xbar)`). -/
theorem section42_emblematic_formula_erratum_witness :
    let m : ℝ := 2
    let t_f : ℝ := 1
    let I₀ : ℝ := 1 / 2
    let xbar : ℝ := 0
    0 < m ∧ 0 < t_f ∧ I₀ ∈ Ioo 0 1 ∧ xbar ∈ Icc 0 t_f ∧
      emblematicDisutility m t_f I₀ xbar <
        1 - (1 - xbar / m) / (1 - I₀ + Real.exp (t_f - xbar)) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨le_rfl, by norm_num⟩, ?_⟩
  rw [emblematicDisutility_of_lt_one ⟨by norm_num, by norm_num⟩]
  simp only [zero_div, sub_zero]
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  have hexp : 0 < Real.exp 1 := Real.exp_pos 1
  have hden₁ : 0 < (1 / 2 : ℝ) + (1 / 2) * Real.exp 1 := by linarith
  have hden_lt : (1 / 2 : ℝ) + (1 / 2) * Real.exp 1 < (1 / 2) + Real.exp 1 := by linarith
  linarith [one_div_lt_one_div_of_lt hden₁ hden_lt]

/-- **Section 4.2 (`𝓔(x*)` first branch, `main.tex:734`) Discrepancy Witness**: at `m = 1`,
`t_f = 2`, `I₀ = 1 / 2`, the equilibrium duration is `x* = 0`, and
`𝓔(0) = (I(2) - I₀) / (1 - I₀) > 1 / 2`, whereas the formula `(1 - I(t_f)) / (1 - I₀)` printed
for `x* = 0` equals `p(0, 0) < 1 / 2`. -/
theorem section42_emblematic_zero_branch_erratum_witness :
    let m : ℝ := 1
    let t_f : ℝ := 2
    let I₀ : ℝ := 1 / 2
    0 < m ∧ 0 < t_f ∧ I₀ ∈ Ioo 0 1 ∧ delayEquilibriumDuration m I₀ t_f = 0 ∧
      (1 - logisticPrevalence I₀ t_f) / (1 - I₀) <
        emblematicDisutility m t_f I₀ (delayEquilibriumDuration m I₀ t_f) := by
  dsimp only
  have hx0 : delayEquilibriumDuration 1 (1 / 2) 2 = 0 :=
    delayEquilibriumDuration_of_low (by norm_num)
  have hI_gt : 3 / 4 < logisticPrevalence (1 / 2) 2 := by
    have hexp1 : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hexp2 : 4 < Real.exp 2 := by
      have hre : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have hexp_neg2 : Real.exp (-2) < 1 / 4 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]; linarith
    have hden_pos : 0 < (1 / 2 : ℝ) + (1 - 1 / 2) * Real.exp (-2) := by positivity
    rw [logisticPrevalence_apply, lt_div_iff₀ hden_pos]
    linarith
  refine ⟨by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, hx0, ?_⟩
  rw [hx0, emblematicDisutility_at_zero (by norm_num),
    show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  linarith

end BurdenAndImprovement

end Papers.arxiv_2603_12107
