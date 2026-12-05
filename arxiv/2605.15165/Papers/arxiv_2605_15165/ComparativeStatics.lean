module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Daw, Chloe Pache, Angela Zhou, "Due
   Process on Hold: A Queueing Framework for Improving Access in SNAP", arXiv:2605.15165 (v1),
   https://arxiv.org/abs/2605.15165v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Monotone.Defs
public import Papers.arxiv_2605_15165.SensitivityProps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Directional Comparative Statics and Regime Separation for the SNAP Fluid Model

This module formalizes the regime-separation properties and directional comparative statics in
Section 6 (*Evaluating system design changes*) of:

* Andrew Daw, Chloe Pache, and Angela Zhou, *Due Process on Hold: A Queueing Framework for
  Improving Access in SNAP*, `arXiv:2605.15165v1` (`for-EAAMO.tex`, lines 1064–1112).

Local elasticities, bundled-lever staffing-slope synergies, and calibrated Missouri DSS SNAP Call
Center #2 benchmarks are formalized in `Papers.arxiv_2605_15165.Elasticities`.

## Source Correspondence

* Strict positivity of all six focal performance metrics and `1 < impliedUtilization` in the
  strictly overloaded regime (`c < steadyQueue`), together with the strictly underloaded regime
  characterization: `overloaded_focal_metrics_pos`, `overloaded_impliedUtilization_gt_one`,
  `underloaded_focal_metrics_and_utilization`.
* Corollary (*Directional comparative statics*, `for-EAAMO.tex`, lines 1107–1109), established
  both for interior partial-derivative signs (`directional_comparative_statics`) and for global
  order monotonicity across the closed overloaded parameter domains
  (`directional_comparative_statics_monotoneOn`).
* Genuine-carrier counterexample to the unedited `c`-scaled redial-congestion inequality on line
  1108: `exists_counterexample_unrepaired_ecr_condition`.

All results are proved unconditionally under standard Lean axioms.

Source discrepancies: In Corollary (*Directional comparative statics*, `for-EAAMO.tex`, line
1108), the
displayed threshold
`thetaA * (1 - pPos) * (gamma + deltaB) > pPos * gamma * c * (thetaS + thetaL)` for endogenous
congestion from redials (`EC_R`) to increase in `c` and `mu` contains an extraneous factor of `c`
on the right-hand side relative to the partial derivatives proved in Proposition `dECRprop`
(`for-EAAMO.tex`, lines 2150–2164). Theorem `exists_counterexample_unrepaired_ecr_condition`
exhibits a strictly overloaded call center with positive integer staffing levels (`c = 3` and
`c = 4`) where the printed inequality fails yet `redialCongestion` strictly increases in both `c`
and `mu`; `directional_comparative_statics` and `directional_comparative_statics_monotoneOn`
prove the exact repaired threshold
`thetaA * (1 - pPos) * (gamma + deltaB) > pPos * gamma * (thetaS + thetaL)`.
-/

public section

namespace Papers.arxiv_2605_15165

/-! ### Strict Positivity of Focal Metrics and Regime Separation -/

private theorem totalServiceRate_split_eq' (mu pPos : ℝ) :
    totalServiceRate (mu * pPos) (mu * (1 - pPos)) = mu := by
  rw [totalServiceRate_apply]; ring

/-- Strict overload with positive staffing, service, success share, and orbit hazards implies a
strictly positive exogenous fresh arrival rate `0 < lam`. -/
theorem freshArrival_pos_of_strict_overloaded {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hgamma : 0 < gamma)
    (hdeltaB : 0 < deltaB) (hthetaA : 0 < thetaA)
    (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    0 < lam := by
  have hlt := (overloaded_steadyQueue_lt_iff_freshArrival (mul_pos hmu hpPos) hgamma hdeltaB
    hthetaA).mp hover
  have hcap : 0 < gamma * c * (mu * pPos) / (gamma + deltaB) := by positivity
  linarith

/-- Strict positivity of `proceduralDenialRate` in the strictly overloaded regime. -/
theorem proceduralDenialRate_pos_of_strict_overloaded {lam c muPos gamma deltaB thetaA : ℝ}
    (hthetaA : 0 < thetaA) (hover : c < steadyQueue lam c muPos gamma deltaB thetaA) :
    0 < proceduralDenialRate lam c muPos gamma deltaB thetaA := by
  rw [proceduralDenialRate_apply, max_eq_left (sub_nonneg.mpr hover.le)]
  exact mul_pos hthetaA (sub_pos.mpr hover)

/-- Strict positivity of `meanWaitingCallers` in the strictly overloaded regime. -/
theorem meanWaitingCallers_pos_of_strict_overloaded {lam c muPos gamma deltaB thetaA : ℝ}
    (hover : c < steadyQueue lam c muPos gamma deltaB thetaA) :
    0 < meanWaitingCallers lam c muPos gamma deltaB thetaA := by
  rw [meanWaitingCallers_apply, max_eq_left (sub_nonneg.mpr hover.le)]
  exact sub_pos.mpr hover

/-- Strict positivity of `meanWaitingTime` in the strictly overloaded regime. -/
theorem meanWaitingTime_pos_of_strict_overloaded
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos ≤ 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hthetaS : 0 ≤ thetaS) (hthetaL : 0 ≤ thetaL)
    (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    0 < meanWaitingTime lam c (mu * pPos) (mu * (1 - pPos)) gamma deltaB deltaS deltaL
      thetaA thetaS thetaL := by
  have hmp : 0 < mu * pPos := mul_pos hmu hpPos
  have hmn : 0 ≤ mu * (1 - pPos) := mul_nonneg hmu.le (sub_nonneg.mpr hpPos1)
  have hpd := proceduralDenialRate_pos_of_strict_overloaded hthetaA hover
  have hden := meanWaitingTime_denom_pos_of_overloaded (lam := lam) (gamma := gamma)
    (deltaB := deltaB) hc hmp hmn hthetaA hthetaS hthetaL
  rw [meanWaitingTime_of_overloaded hmp hmn hgamma hdeltaB hdeltaS hdeltaL hthetaA hover.le]
  exact div_pos hpd hden

/-- Strict positivity of `avgSpeedToAnswer` in the strictly overloaded regime. -/
theorem avgSpeedToAnswer_pos_of_strict_overloaded
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos ≤ 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA)
    (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    0 < avgSpeedToAnswer lam c (mu * pPos) (mu * (1 - pPos)) gamma deltaB deltaS deltaL
      thetaA thetaS thetaL := by
  have hmp : 0 < mu * pPos := mul_pos hmu hpPos
  have hmn : 0 ≤ mu * (1 - pPos) := mul_nonneg hmu.le (sub_nonneg.mpr hpPos1)
  have hpd := proceduralDenialRate_pos_of_strict_overloaded hthetaA hover
  rw [avgSpeedToAnswer_of_overloaded hmp hmn hgamma hdeltaB hdeltaS hdeltaL hthetaA hover.le,
    totalServiceRate_split_eq']
  positivity

/-- Strict positivity of `redialCongestion` across the overloaded regime when `pPos < 1`. -/
theorem redialCongestion_pos_of_overloaded
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos < 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hthetaS : 0 ≤ thetaS) (hthetaL : 0 ≤ thetaL)
    (hover : c ≤ steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    0 < redialCongestion lam c (mu * pPos) (mu * (1 - pPos)) gamma deltaB deltaS deltaL
      thetaA thetaS thetaL := by
  have hmp : 0 < mu * pPos := mul_pos hmu hpPos
  have hmn : 0 < mu * (1 - pPos) := mul_pos hmu (sub_pos.mpr hpPos1)
  have hpd := proceduralDenialRate_nonneg (lam := lam) (c := c) (muPos := mu * pPos)
    (gamma := gamma) (deltaB := deltaB) hthetaA.le
  rw [redialCongestion_of_overloaded hmp hmn.le hgamma hdeltaB hdeltaS hdeltaL hthetaA hover]
  have hterm1 : 0 < c * (mu * (1 - pPos)) := mul_pos hc hmn
  have hterm2 : 0 ≤ ((thetaS + thetaL) / thetaA) *
      proceduralDenialRate lam c (mu * pPos) gamma deltaB thetaA := by positivity
  linarith

/-- Strict positivity of `recertCongestion` across the overloaded regime. -/
theorem recertCongestion_pos_of_overloaded {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hgamma : 0 < gamma)
    (hdeltaB : 0 < deltaB) (hthetaA : 0 < thetaA)
    (hover : c ≤ steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    0 < recertCongestion lam c (mu * pPos) gamma deltaB := by
  have hmp : 0 < mu * pPos := mul_pos hmu hpPos
  rw [recertCongestion_apply, steadyEnrolled_of_overloaded hmp hgamma hdeltaB hthetaA hover]
  positivity

/-- Joint strict positivity of all six focal steady-state performance metrics in the strictly
overloaded regime, ensuring non-vanishing denominators in every local elasticity. -/
theorem overloaded_focal_metrics_pos
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos < 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hthetaS : 0 ≤ thetaS) (hthetaL : 0 ≤ thetaL)
    (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    0 < proceduralDenialRate lam c (mu * pPos) gamma deltaB thetaA ∧
      0 < meanWaitingCallers lam c (mu * pPos) gamma deltaB thetaA ∧
      0 < meanWaitingTime lam c (mu * pPos) (mu * (1 - pPos)) gamma deltaB deltaS deltaL
            thetaA thetaS thetaL ∧
      0 < avgSpeedToAnswer lam c (mu * pPos) (mu * (1 - pPos)) gamma deltaB deltaS deltaL
            thetaA thetaS thetaL ∧
      0 < redialCongestion lam c (mu * pPos) (mu * (1 - pPos)) gamma deltaB deltaS deltaL
            thetaA thetaS thetaL ∧
      0 < recertCongestion lam c (mu * pPos) gamma deltaB :=
  ⟨proceduralDenialRate_pos_of_strict_overloaded hthetaA hover,
    meanWaitingCallers_pos_of_strict_overloaded hover,
    meanWaitingTime_pos_of_strict_overloaded hc hmu hpPos hpPos1.le hgamma hdeltaB hdeltaS hdeltaL
      hthetaA hthetaS hthetaL hover,
    avgSpeedToAnswer_pos_of_strict_overloaded hc hmu hpPos hpPos1.le hgamma hdeltaB hdeltaS
      hdeltaL hthetaA hover,
    redialCongestion_pos_of_overloaded hc hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL hthetaA
      hthetaS hthetaL hover.le,
    recertCongestion_pos_of_overloaded hc hmu hpPos hgamma hdeltaB hthetaA hover.le⟩

/-- In the strictly overloaded regime (`c < steadyQueue`), `impliedUtilization` strictly exceeds
`1` while `utilization` equals `1`. -/
theorem overloaded_impliedUtilization_gt_one
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos ≤ 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hthetaS : 0 ≤ thetaS) (hthetaL : 0 ≤ thetaL)
    (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    utilization lam c (mu * pPos) (mu * (1 - pPos)) gamma deltaB deltaS deltaL
        thetaA thetaS thetaL = 1 ∧
      1 < impliedUtilization lam c (mu * pPos) (mu * (1 - pPos)) gamma deltaB deltaS deltaL
        thetaA thetaS thetaL := by
  have hmp : 0 < mu * pPos := mul_pos hmu hpPos
  have hmn : 0 ≤ mu * (1 - pPos) := mul_nonneg hmu.le (sub_nonneg.mpr hpPos1)
  have hu := (overloaded_utilization_eq_one_and_impliedUtilization_ge_one hc hmp hmn hgamma
    hdeltaB hdeltaS hdeltaL hthetaA hthetaS hthetaL hover.le).2.2.1
  have htot := (overloaded_steadyQueue_lt_iff_totalArrival hmp hmn hgamma hdeltaB hdeltaS hdeltaL
    hthetaA hthetaS hthetaL).mp hover
  have hcap : 0 < c * totalServiceRate (mu * pPos) (mu * (1 - pPos)) := by
    rw [totalServiceRate_split_eq']; exact mul_pos hc hmu
  refine ⟨hu, ?_⟩
  rw [impliedUtilization_apply, one_lt_div hcap]
  exact htot

/-- Strictly underloaded regime characterization: when
`lam < gamma * c * (mu * pPos) / (gamma + deltaB)`, the equilibrium queue satisfies
`steadyQueue < c`, all queue-excess metrics vanish, and `utilization < 1`. -/
theorem underloaded_focal_metrics_and_utilization
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos ≤ 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA)
    (hunder : lam < gamma * c * (mu * pPos) / (gamma + deltaB)) :
    steadyQueue lam c (mu * pPos) gamma deltaB thetaA < c ∧
      proceduralDenialRate lam c (mu * pPos) gamma deltaB thetaA = 0 ∧
      meanWaitingCallers lam c (mu * pPos) gamma deltaB thetaA = 0 ∧
      meanWaitingTime lam c (mu * pPos) (mu * (1 - pPos)) gamma deltaB deltaS deltaL
        thetaA thetaS thetaL = 0 ∧
      avgSpeedToAnswer lam c (mu * pPos) (mu * (1 - pPos)) gamma deltaB deltaS deltaL
        thetaA thetaS thetaL = 0 ∧
      utilization lam c (mu * pPos) (mu * (1 - pPos)) gamma deltaB deltaS deltaL
        thetaA thetaS thetaL < 1 := by
  have hmp : 0 < mu * pPos := mul_pos hmu hpPos
  have hmn : 0 ≤ mu * (1 - pPos) := mul_nonneg hmu.le (sub_nonneg.mpr hpPos1)
  have hqlt : steadyQueue lam c (mu * pPos) gamma deltaB thetaA < c := by
    by_contra hge
    push Not at hge
    linarith [(overloaded_steadyQueue_iff_freshArrival hmp hgamma hdeltaB hthetaA).mp hge]
  have hmax : max (steadyQueue lam c (mu * pPos) gamma deltaB thetaA - c) 0 = 0 :=
    max_eq_right (sub_nonpos.mpr hqlt.le)
  have hpd : proceduralDenialRate lam c (mu * pPos) gamma deltaB thetaA = 0 := by
    rw [proceduralDenialRate_apply, hmax, mul_zero]
  have hmwc : meanWaitingCallers lam c (mu * pPos) gamma deltaB thetaA = 0 := by
    rw [meanWaitingCallers_apply, hmax]
  have hmwt : meanWaitingTime lam c (mu * pPos) (mu * (1 - pPos)) gamma deltaB deltaS deltaL
      thetaA thetaS thetaL = 0 := by
    rw [meanWaitingTime_apply, hmwc, zero_div]
  have hasa : avgSpeedToAnswer lam c (mu * pPos) (mu * (1 - pPos)) gamma deltaB deltaS deltaL
      thetaA thetaS thetaL = 0 := by
    rw [avgSpeedToAnswer_apply, hmwc, zero_div]
  have hcap : 0 < c * totalServiceRate (mu * pPos) (mu * (1 - pPos)) := by
    rw [totalServiceRate_split_eq']; exact mul_pos hc hmu
  have hutil : utilization lam c (mu * pPos) (mu * (1 - pPos)) gamma deltaB deltaS deltaL
      thetaA thetaS thetaL < 1 := by
    rw [utilization_apply,
      steadyEffectiveArrivalRate_eq_service hmp hmn hgamma hdeltaB hdeltaS hdeltaL hthetaA,
      min_eq_left hqlt.le, div_lt_one hcap]
    have hts : 0 < totalServiceRate (mu * pPos) (mu * (1 - pPos)) := by
      rw [totalServiceRate_split_eq']; exact hmu
    nlinarith
  exact ⟨hqlt, hpd, hmwc, hmwt, hasa, hutil⟩

/-! ### Directional Comparative Statics: Interior Partial-Derivative Signs -/

/-- Interior partial-derivative signs of `proceduralDenialRate` across all four operational
parameters in the strictly overloaded regime. -/
theorem proceduralDenialRate_deriv_signs {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos < 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hthetaA : 0 < thetaA)
    (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    0 < deriv (fun d ↦ proceduralDenialRate lam c (mu * pPos) gamma d thetaA) deltaB ∧
      deriv (fun c' ↦ proceduralDenialRate lam c' (mu * pPos) gamma deltaB thetaA) c < 0 ∧
      deriv (fun mu' ↦ proceduralDenialRate lam c (mu' * pPos) gamma deltaB thetaA) mu < 0 ∧
      deriv (fun p' ↦ proceduralDenialRate lam c (mu * p') gamma deltaB thetaA) pPos < 0 := by
  rcases partialDeriv_proceduralDenialRate hc hmu hpPos hpPos1 hgamma hdeltaB hthetaA hover with
    ⟨hd, hc', hmu', hp'⟩
  rw [hd.deriv, hc'.deriv, hmu'.deriv, hp'.deriv]
  refine ⟨by positivity, ?_, ?_, ?_⟩ <;>
    exact neg_lt_zero.mpr (by positivity)

/-- Interior partial-derivative signs of `meanWaitingCallers` across all four operational
parameters in the strictly overloaded regime. -/
theorem meanWaitingCallers_deriv_signs {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos < 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hthetaA : 0 < thetaA)
    (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    0 < deriv (fun d ↦ meanWaitingCallers lam c (mu * pPos) gamma d thetaA) deltaB ∧
      deriv (fun c' ↦ meanWaitingCallers lam c' (mu * pPos) gamma deltaB thetaA) c < 0 ∧
      deriv (fun mu' ↦ meanWaitingCallers lam c (mu' * pPos) gamma deltaB thetaA) mu < 0 ∧
      deriv (fun p' ↦ meanWaitingCallers lam c (mu * p') gamma deltaB thetaA) pPos < 0 := by
  rcases partialDeriv_meanWaitingCallers hc hmu hpPos hpPos1 hgamma hdeltaB hthetaA hover with
    ⟨hd, hc', hmu', hp'⟩
  rw [hd.deriv, hc'.deriv, hmu'.deriv, hp'.deriv]
  refine ⟨by positivity, ?_, ?_, ?_⟩ <;>
    exact neg_lt_zero.mpr (by positivity)

/-- Interior partial-derivative signs of `meanWaitingTime` across all four operational parameters
in the strictly overloaded regime. -/
theorem meanWaitingTime_deriv_signs
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos < 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hthetaS : 0 ≤ thetaS) (hthetaL : 0 ≤ thetaL)
    (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    0 < deriv (fun d ↦ meanWaitingTime lam c (mu * pPos) (mu * (1 - pPos)) gamma d deltaS deltaL
          thetaA thetaS thetaL) deltaB ∧
      deriv (fun c' ↦ meanWaitingTime lam c' (mu * pPos) (mu * (1 - pPos)) gamma deltaB
          deltaS deltaL thetaA thetaS thetaL) c < 0 ∧
      deriv (fun mu' ↦ meanWaitingTime lam c (mu' * pPos) (mu' * (1 - pPos)) gamma deltaB
          deltaS deltaL thetaA thetaS thetaL) mu < 0 ∧
      deriv (fun p' ↦ meanWaitingTime lam c (mu * p') (mu * (1 - p')) gamma deltaB
          deltaS deltaL thetaA thetaS thetaL) pPos < 0 := by
  have hlam := freshArrival_pos_of_strict_overloaded hc hmu hpPos hgamma hdeltaB hthetaA hover
  have hden := meanWaitingTime_denom_pos_of_overloaded (lam := lam) (gamma := gamma)
    (deltaB := deltaB) hc (mul_pos hmu hpPos)
    (mul_nonneg hmu.le (sub_nonneg.mpr hpPos1.le)) hthetaA hthetaS hthetaL
  rw [totalServiceRate_split_eq'] at hden
  rcases partialDeriv_meanWaitingTime hc hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL
    hthetaA hthetaS hthetaL hover with ⟨hd, hc', hmu', hp'⟩
  rw [hd.deriv, hc'.deriv, hmu'.deriv, hp'.deriv]
  refine ⟨by positivity, neg_lt_zero.mpr (by positivity), neg_lt_zero.mpr (by positivity), ?_⟩
  have hpos : 0 < (gamma * thetaA / (gamma + deltaB)) *
      (c * mu / (c * mu * thetaA + totalAbandonRate thetaA thetaS thetaL *
        proceduralDenialRate lam c (mu * pPos) gamma deltaB thetaA)) ^ 2 := by positivity
  linarith

/-- Interior partial-derivative signs of `avgSpeedToAnswer` across all four operational parameters
in the strictly overloaded regime. -/
theorem avgSpeedToAnswer_deriv_signs
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos < 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA)
    (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    0 < deriv (fun d ↦ avgSpeedToAnswer lam c (mu * pPos) (mu * (1 - pPos)) gamma d deltaS deltaL
          thetaA thetaS thetaL) deltaB ∧
      deriv (fun c' ↦ avgSpeedToAnswer lam c' (mu * pPos) (mu * (1 - pPos)) gamma deltaB
          deltaS deltaL thetaA thetaS thetaL) c < 0 ∧
      deriv (fun mu' ↦ avgSpeedToAnswer lam c (mu' * pPos) (mu' * (1 - pPos)) gamma deltaB
          deltaS deltaL thetaA thetaS thetaL) mu < 0 ∧
      deriv (fun p' ↦ avgSpeedToAnswer lam c (mu * p') (mu * (1 - p')) gamma deltaB
          deltaS deltaL thetaA thetaS thetaL) pPos < 0 := by
  have hpd := proceduralDenialRate_pos_of_strict_overloaded hthetaA hover
  rcases partialDeriv_avgSpeedToAnswer (thetaS := thetaS) (thetaL := thetaL)
    hc hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL hthetaA hover with ⟨hd, hc', hmu', hp'⟩
  rw [hd.deriv, hc'.deriv, hmu'.deriv, hp'.deriv]
  refine ⟨by positivity, ?_, ?_, neg_lt_zero.mpr (by positivity)⟩
  · have h1 : 0 < gamma * pPos / (c * thetaA * (gamma + deltaB)) := by positivity
    have h2 : 0 < proceduralDenialRate lam c (mu * pPos) gamma deltaB thetaA /
        (c ^ 2 * mu * thetaA) := by positivity
    linarith
  · have h1 : 0 < gamma * pPos / (mu * thetaA * (gamma + deltaB)) := by positivity
    have h2 : 0 < proceduralDenialRate lam c (mu * pPos) gamma deltaB thetaA /
        (c * mu ^ 2 * thetaA) := by positivity
    linarith

/-- Interior partial-derivative signs of `recertCongestion` across all four operational parameters
in the strictly overloaded regime. -/
theorem recertCongestion_deriv_signs {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos < 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hthetaA : 0 < thetaA)
    (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    0 < deriv (fun d ↦ recertCongestion lam c (mu * pPos) gamma d) deltaB ∧
      0 < deriv (fun c' ↦ recertCongestion lam c' (mu * pPos) gamma deltaB) c ∧
      0 < deriv (fun mu' ↦ recertCongestion lam c (mu' * pPos) gamma deltaB) mu ∧
      0 < deriv (fun p' ↦ recertCongestion lam c (mu * p') gamma deltaB) pPos := by
  rcases partialDeriv_recertCongestion hc hmu hpPos hpPos1 hgamma hdeltaB hthetaA hover with
    ⟨hd, hc', hmu', hp'⟩
  rw [hd.deriv, hc'.deriv, hmu'.deriv, hp'.deriv]
  exact ⟨by positivity, by positivity, by positivity, by positivity⟩

/-- Interior partial-derivative sign characterization of `redialCongestion` across all four
operational parameters in the strictly overloaded regime, including the exact threshold for `c`
and `mu`. -/
theorem redialCongestion_deriv_signs
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos < 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hthetaS : 0 ≤ thetaS) (hthetaL : 0 ≤ thetaL)
    (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    let dDeltaB := deriv (fun d ↦ redialCongestion lam c (mu * pPos) (mu * (1 - pPos))
      gamma d deltaS deltaL thetaA thetaS thetaL) deltaB
    let dc := deriv (fun c' ↦ redialCongestion lam c' (mu * pPos) (mu * (1 - pPos))
      gamma deltaB deltaS deltaL thetaA thetaS thetaL) c
    let dmu := deriv (fun mu' ↦ redialCongestion lam c (mu' * pPos) (mu' * (1 - pPos))
      gamma deltaB deltaS deltaL thetaA thetaS thetaL) mu
    let dpPos := deriv (fun p' ↦ redialCongestion lam c (mu * p') (mu * (1 - p'))
      gamma deltaB deltaS deltaL thetaA thetaS thetaL) pPos
    0 ≤ dDeltaB ∧ (0 < dDeltaB ↔ 0 < thetaS + thetaL) ∧
      dpPos < 0 ∧
      (0 < dc ↔ pPos * gamma * (thetaS + thetaL) < thetaA * (1 - pPos) * (gamma + deltaB)) ∧
      (dc ≤ 0 ↔ thetaA * (1 - pPos) * (gamma + deltaB) ≤ pPos * gamma * (thetaS + thetaL)) ∧
      (0 < dmu ↔ pPos * gamma * (thetaS + thetaL) < thetaA * (1 - pPos) * (gamma + deltaB)) ∧
      (dmu ≤ 0 ↔ thetaA * (1 - pPos) * (gamma + deltaB) ≤ pPos * gamma * (thetaS + thetaL)) := by
  dsimp only
  have hgb : 0 < gamma + deltaB := add_pos hgamma hdeltaB
  have hden : 0 < thetaA * (gamma + deltaB) := mul_pos hthetaA hgb
  rcases partialDeriv_redialCongestion hc hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL
    hthetaA hover with ⟨hd, hc', hmu', hp'⟩
  rw [hd.deriv, hc'.deriv, hmu'.deriv, hp'.deriv]
  have hdc_fac : mu * (1 - pPos) - gamma * mu * pPos * (thetaS + thetaL) /
        (thetaA * (gamma + deltaB)) =
      (mu / (thetaA * (gamma + deltaB))) *
        (thetaA * (1 - pPos) * (gamma + deltaB) - pPos * gamma * (thetaS + thetaL)) := by
    field_simp [hden.ne']
  have hdmu_fac : c * (1 - pPos) - gamma * c * pPos * (thetaS + thetaL) /
        (thetaA * (gamma + deltaB)) =
      (c / (thetaA * (gamma + deltaB))) *
        (thetaA * (1 - pPos) * (gamma + deltaB) - pPos * gamma * (thetaS + thetaL)) := by
    field_simp [hden.ne']
  have hmuden : 0 < mu / (thetaA * (gamma + deltaB)) := div_pos hmu hden
  have hcden : 0 < c / (thetaA * (gamma + deltaB)) := div_pos hc hden
  refine ⟨by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hfac : 0 < gamma * c * mu * pPos / (thetaA * (gamma + deltaB) ^ 2) := by positivity
    have heq : gamma * c * mu * pPos * (thetaS + thetaL) / (thetaA * (gamma + deltaB) ^ 2) =
        (gamma * c * mu * pPos / (thetaA * (gamma + deltaB) ^ 2)) * (thetaS + thetaL) := by ring
    rw [heq, mul_pos_iff_of_pos_left hfac]
  · have h1 : 0 < c * mu := mul_pos hc hmu
    have h2 : 0 ≤ gamma * c * mu * (thetaS + thetaL) / (thetaA * (gamma + deltaB)) := by
      positivity
    linarith
  · rw [hdc_fac, mul_pos_iff_of_pos_left hmuden, sub_pos]
  · rw [hdc_fac, mul_nonpos_iff]; constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
      · linarith
      · linarith
    · intro hle; exact Or.inl ⟨hmuden.le, sub_nonpos.mpr hle⟩
  · rw [hdmu_fac, mul_pos_iff_of_pos_left hcden, sub_pos]
  · rw [hdmu_fac, mul_nonpos_iff]; constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
      · linarith
      · linarith
    · intro hle; exact Or.inl ⟨hcden.le, sub_nonpos.mpr hle⟩

/-- Directional comparative statics of all six focal performance metrics with respect to `deltaB`,
`c`, `mu`, and `pPos` in the strictly overloaded regime (interior partial-derivative signs). -/
theorem directional_comparative_statics
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos < 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hthetaS : 0 ≤ thetaS) (hthetaL : 0 ≤ thetaL)
    (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    (0 < deriv (fun d ↦ proceduralDenialRate lam c (mu * pPos) gamma d thetaA) deltaB ∧
        deriv (fun c' ↦ proceduralDenialRate lam c' (mu * pPos) gamma deltaB thetaA) c < 0 ∧
        deriv (fun mu' ↦ proceduralDenialRate lam c (mu' * pPos) gamma deltaB thetaA) mu < 0 ∧
        deriv (fun p' ↦ proceduralDenialRate lam c (mu * p') gamma deltaB thetaA) pPos < 0) ∧
      (0 < deriv (fun d ↦ meanWaitingCallers lam c (mu * pPos) gamma d thetaA) deltaB ∧
        deriv (fun c' ↦ meanWaitingCallers lam c' (mu * pPos) gamma deltaB thetaA) c < 0 ∧
        deriv (fun mu' ↦ meanWaitingCallers lam c (mu' * pPos) gamma deltaB thetaA) mu < 0 ∧
        deriv (fun p' ↦ meanWaitingCallers lam c (mu * p') gamma deltaB thetaA) pPos < 0) ∧
      (0 < deriv (fun d ↦ meanWaitingTime lam c (mu * pPos) (mu * (1 - pPos)) gamma d
            deltaS deltaL thetaA thetaS thetaL) deltaB ∧
        deriv (fun c' ↦ meanWaitingTime lam c' (mu * pPos) (mu * (1 - pPos)) gamma deltaB
            deltaS deltaL thetaA thetaS thetaL) c < 0 ∧
        deriv (fun mu' ↦ meanWaitingTime lam c (mu' * pPos) (mu' * (1 - pPos)) gamma deltaB
            deltaS deltaL thetaA thetaS thetaL) mu < 0 ∧
        deriv (fun p' ↦ meanWaitingTime lam c (mu * p') (mu * (1 - p')) gamma deltaB
            deltaS deltaL thetaA thetaS thetaL) pPos < 0) ∧
      (0 < deriv (fun d ↦ avgSpeedToAnswer lam c (mu * pPos) (mu * (1 - pPos)) gamma d
            deltaS deltaL thetaA thetaS thetaL) deltaB ∧
        deriv (fun c' ↦ avgSpeedToAnswer lam c' (mu * pPos) (mu * (1 - pPos)) gamma deltaB
            deltaS deltaL thetaA thetaS thetaL) c < 0 ∧
        deriv (fun mu' ↦ avgSpeedToAnswer lam c (mu' * pPos) (mu' * (1 - pPos)) gamma deltaB
            deltaS deltaL thetaA thetaS thetaL) mu < 0 ∧
        deriv (fun p' ↦ avgSpeedToAnswer lam c (mu * p') (mu * (1 - p')) gamma deltaB
            deltaS deltaL thetaA thetaS thetaL) pPos < 0) ∧
      (0 < deriv (fun d ↦ recertCongestion lam c (mu * pPos) gamma d) deltaB ∧
        0 < deriv (fun c' ↦ recertCongestion lam c' (mu * pPos) gamma deltaB) c ∧
        0 < deriv (fun mu' ↦ recertCongestion lam c (mu' * pPos) gamma deltaB) mu ∧
        0 < deriv (fun p' ↦ recertCongestion lam c (mu * p') gamma deltaB) pPos) ∧
      (let dDeltaB := deriv (fun d ↦ redialCongestion lam c (mu * pPos) (mu * (1 - pPos))
          gamma d deltaS deltaL thetaA thetaS thetaL) deltaB
       let dc := deriv (fun c' ↦ redialCongestion lam c' (mu * pPos) (mu * (1 - pPos))
          gamma deltaB deltaS deltaL thetaA thetaS thetaL) c
       let dmu := deriv (fun mu' ↦ redialCongestion lam c (mu' * pPos) (mu' * (1 - pPos))
          gamma deltaB deltaS deltaL thetaA thetaS thetaL) mu
       let dpPos := deriv (fun p' ↦ redialCongestion lam c (mu * p') (mu * (1 - p'))
          gamma deltaB deltaS deltaL thetaA thetaS thetaL) pPos
       0 ≤ dDeltaB ∧ (0 < dDeltaB ↔ 0 < thetaS + thetaL) ∧
        dpPos < 0 ∧
        (0 < dc ↔ pPos * gamma * (thetaS + thetaL) < thetaA * (1 - pPos) * (gamma + deltaB)) ∧
        (dc ≤ 0 ↔ thetaA * (1 - pPos) * (gamma + deltaB) ≤ pPos * gamma * (thetaS + thetaL)) ∧
        (0 < dmu ↔ pPos * gamma * (thetaS + thetaL) < thetaA * (1 - pPos) * (gamma + deltaB)) ∧
        (dmu ≤ 0 ↔ thetaA * (1 - pPos) * (gamma + deltaB) ≤ pPos * gamma * (thetaS + thetaL))) :=
  ⟨proceduralDenialRate_deriv_signs hc hmu hpPos hpPos1 hgamma hdeltaB hthetaA hover,
    meanWaitingCallers_deriv_signs hc hmu hpPos hpPos1 hgamma hdeltaB hthetaA hover,
    meanWaitingTime_deriv_signs hc hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL hthetaA
      hthetaS hthetaL hover,
    avgSpeedToAnswer_deriv_signs hc hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL hthetaA hover,
    recertCongestion_deriv_signs hc hmu hpPos hpPos1 hgamma hdeltaB hthetaA hover,
    redialCongestion_deriv_signs hc hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL hthetaA
      hthetaS hthetaL hover⟩

/-! ### Directional Comparative Statics: Global Set Monotonicity -/

/-- Global strict monotonicity of `proceduralDenialRate` across the four closed overloaded
operational parameter domains. -/
theorem proceduralDenialRate_monotoneOn {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hgamma : 0 < gamma)
    (hdeltaB : 0 < deltaB) (hthetaA : 0 < thetaA) :
    StrictMonoOn (fun d ↦ proceduralDenialRate lam c (mu * pPos) gamma d thetaA)
        (overloadedDeltaBSet lam c mu pPos gamma thetaA) ∧
      StrictAntiOn (fun c' ↦ proceduralDenialRate lam c' (mu * pPos) gamma deltaB thetaA)
        (overloadedStaffingSet lam mu pPos gamma deltaB thetaA) ∧
      StrictAntiOn (fun mu' ↦ proceduralDenialRate lam c (mu' * pPos) gamma deltaB thetaA)
        (overloadedServiceSet lam c pPos gamma deltaB thetaA) ∧
      StrictAntiOn (fun p' ↦ proceduralDenialRate lam c (mu * p') gamma deltaB thetaA)
        (overloadedSuccessSet lam c mu gamma deltaB thetaA) := by
  have hmp : 0 < mu * pPos := mul_pos hmu hpPos
  have hgb : 0 < gamma + deltaB := add_pos hgamma hdeltaB
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d₁ hd₁ d₂ hd₂ hlt; dsimp only
    rcases (mem_overloadedDeltaBSet_iff _ _ _ _ _ _ _).mp hd₁ with ⟨hd₁0, hd₁ov⟩
    rcases (mem_overloadedDeltaBSet_iff _ _ _ _ _ _ _).mp hd₂ with ⟨hd₂0, hd₂ov⟩
    rw [proceduralDenialRate_of_overloaded hmp hgamma hd₁0 hthetaA hd₁ov,
      proceduralDenialRate_of_overloaded hmp hgamma hd₂0 hthetaA hd₂ov]
    have hdiv : gamma / (gamma + d₂) < gamma / (gamma + d₁) :=
      div_lt_div_of_pos_left hgamma (add_pos hgamma hd₁0) (by linarith)
    have hcm : 0 < c * (mu * pPos) := mul_pos hc hmp
    nlinarith [mul_lt_mul_of_pos_right hdiv hcm]
  · intro c₁ hc₁ c₂ hc₂ hlt; dsimp only
    rcases (mem_overloadedStaffingSet_iff _ _ _ _ _ _ _).mp hc₁ with ⟨_, hc₁ov⟩
    rcases (mem_overloadedStaffingSet_iff _ _ _ _ _ _ _).mp hc₂ with ⟨_, hc₂ov⟩
    rw [proceduralDenialRate_of_overloaded hmp hgamma hdeltaB hthetaA hc₁ov,
      proceduralDenialRate_of_overloaded hmp hgamma hdeltaB hthetaA hc₂ov]
    have hfac : 0 < (gamma / (gamma + deltaB)) * (mu * pPos) := by positivity
    nlinarith [mul_lt_mul_of_pos_left hlt hfac]
  · intro mu₁ hmu₁ mu₂ hmu₂ hlt; dsimp only
    rcases (mem_overloadedServiceSet_iff _ _ _ _ _ _ _).mp hmu₁ with ⟨hmu₁0, hmu₁ov⟩
    rcases (mem_overloadedServiceSet_iff _ _ _ _ _ _ _).mp hmu₂ with ⟨hmu₂0, hmu₂ov⟩
    rw [proceduralDenialRate_of_overloaded (mul_pos hmu₁0 hpPos) hgamma hdeltaB hthetaA hmu₁ov,
      proceduralDenialRate_of_overloaded (mul_pos hmu₂0 hpPos) hgamma hdeltaB hthetaA hmu₂ov]
    have hfac : 0 < (gamma / (gamma + deltaB)) * (c * pPos) := by positivity
    nlinarith [mul_lt_mul_of_pos_left hlt hfac]
  · intro p₁ hp₁ p₂ hp₂ hlt; dsimp only
    rcases (mem_overloadedSuccessSet_iff _ _ _ _ _ _ _).mp hp₁ with ⟨hp₁0, _, hp₁ov⟩
    rcases (mem_overloadedSuccessSet_iff _ _ _ _ _ _ _).mp hp₂ with ⟨hp₂0, _, hp₂ov⟩
    rw [proceduralDenialRate_of_overloaded (mul_pos hmu hp₁0) hgamma hdeltaB hthetaA hp₁ov,
      proceduralDenialRate_of_overloaded (mul_pos hmu hp₂0) hgamma hdeltaB hthetaA hp₂ov]
    have hfac : 0 < (gamma / (gamma + deltaB)) * (c * mu) := by positivity
    nlinarith [mul_lt_mul_of_pos_left hlt hfac]

/-- Global strict monotonicity of `meanWaitingCallers` across the four closed overloaded
operational parameter domains. -/
theorem meanWaitingCallers_monotoneOn {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hgamma : 0 < gamma)
    (hdeltaB : 0 < deltaB) (hthetaA : 0 < thetaA) :
    StrictMonoOn (fun d ↦ meanWaitingCallers lam c (mu * pPos) gamma d thetaA)
        (overloadedDeltaBSet lam c mu pPos gamma thetaA) ∧
      StrictAntiOn (fun c' ↦ meanWaitingCallers lam c' (mu * pPos) gamma deltaB thetaA)
        (overloadedStaffingSet lam mu pPos gamma deltaB thetaA) ∧
      StrictAntiOn (fun mu' ↦ meanWaitingCallers lam c (mu' * pPos) gamma deltaB thetaA)
        (overloadedServiceSet lam c pPos gamma deltaB thetaA) ∧
      StrictAntiOn (fun p' ↦ meanWaitingCallers lam c (mu * p') gamma deltaB thetaA)
        (overloadedSuccessSet lam c mu gamma deltaB thetaA) := by
  rcases proceduralDenialRate_monotoneOn (lam := lam) hc hmu hpPos hgamma hdeltaB hthetaA with
    ⟨hd, hc', hmu', hp'⟩
  have hinv : 0 < 1 / thetaA := one_div_pos.mpr hthetaA
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x₁ hx₁ x₂ hx₂ hlt; dsimp only
    rw [meanWaitingCallers_eq_in_terms_of_pd hthetaA,
      meanWaitingCallers_eq_in_terms_of_pd hthetaA]
    exact mul_lt_mul_of_pos_left (hd hx₁ hx₂ hlt) hinv
  · intro x₁ hx₁ x₂ hx₂ hlt; dsimp only
    rw [meanWaitingCallers_eq_in_terms_of_pd hthetaA,
      meanWaitingCallers_eq_in_terms_of_pd hthetaA]
    exact mul_lt_mul_of_pos_left (hc' hx₁ hx₂ hlt) hinv
  · intro x₁ hx₁ x₂ hx₂ hlt; dsimp only
    rw [meanWaitingCallers_eq_in_terms_of_pd hthetaA,
      meanWaitingCallers_eq_in_terms_of_pd hthetaA]
    exact mul_lt_mul_of_pos_left (hmu' hx₁ hx₂ hlt) hinv
  · intro x₁ hx₁ x₂ hx₂ hlt; dsimp only
    rw [meanWaitingCallers_eq_in_terms_of_pd hthetaA,
      meanWaitingCallers_eq_in_terms_of_pd hthetaA]
    exact mul_lt_mul_of_pos_left (hp' hx₁ hx₂ hlt) hinv

private theorem wait_quotient_lt_iff {P₁ P₂ A₁ A₂ theta : ℝ}
    (hD₁ : 0 < A₁ + theta * P₁) (hD₂ : 0 < A₂ + theta * P₂) :
    P₁ / (A₁ + theta * P₁) < P₂ / (A₂ + theta * P₂) ↔ P₁ * A₂ < P₂ * A₁ := by
  rw [div_lt_div_iff₀ hD₁ hD₂]
  constructor <;> intro h <;> linarith [
    show P₁ * (A₂ + theta * P₂) = P₁ * A₂ + theta * P₁ * P₂ by ring,
    show P₂ * (A₁ + theta * P₁) = P₂ * A₁ + theta * P₁ * P₂ by ring]

/-- Global strict monotonicity of `meanWaitingTime` across the four closed overloaded operational
parameter domains. -/
theorem meanWaitingTime_monotoneOn
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos ≤ 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hthetaS : 0 ≤ thetaS) (hthetaL : 0 ≤ thetaL) :
    StrictMonoOn (fun d ↦ meanWaitingTime lam c (mu * pPos) (mu * (1 - pPos)) gamma d
          deltaS deltaL thetaA thetaS thetaL)
        (overloadedDeltaBSet lam c mu pPos gamma thetaA) ∧
      StrictAntiOn (fun c' ↦ meanWaitingTime lam c' (mu * pPos) (mu * (1 - pPos)) gamma deltaB
          deltaS deltaL thetaA thetaS thetaL)
        (overloadedStaffingSet lam mu pPos gamma deltaB thetaA) ∧
      StrictAntiOn (fun mu' ↦ meanWaitingTime lam c (mu' * pPos) (mu' * (1 - pPos)) gamma deltaB
          deltaS deltaL thetaA thetaS thetaL)
        (overloadedServiceSet lam c pPos gamma deltaB thetaA) ∧
      StrictAntiOn (fun p' ↦ meanWaitingTime lam c (mu * p') (mu * (1 - p')) gamma deltaB
          deltaS deltaL thetaA thetaS thetaL)
        (overloadedSuccessSet lam c mu gamma deltaB thetaA) := by
  rcases proceduralDenialRate_monotoneOn (lam := lam) hc hmu hpPos hgamma hdeltaB hthetaA with
    ⟨hpd_d, hpd_c, hpd_mu, hpd_p⟩
  have hmp : 0 < mu * pPos := mul_pos hmu hpPos
  have hmn : 0 ≤ mu * (1 - pPos) := mul_nonneg hmu.le (sub_nonneg.mpr hpPos1)
  have htheta : 0 < totalAbandonRate thetaA thetaS thetaL := by
    rw [totalAbandonRate_apply]; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d₁ hd₁ d₂ hd₂ hlt; dsimp only
    rcases (mem_overloadedDeltaBSet_iff _ _ _ _ _ _ _).mp hd₁ with ⟨hd₁0, hd₁ov⟩
    rcases (mem_overloadedDeltaBSet_iff _ _ _ _ _ _ _).mp hd₂ with ⟨hd₂0, hd₂ov⟩
    rw [meanWaitingTime_of_overloaded hmp hmn hgamma hd₁0 hdeltaS hdeltaL hthetaA hd₁ov,
      meanWaitingTime_of_overloaded hmp hmn hgamma hd₂0 hdeltaS hdeltaL hthetaA hd₂ov,
      totalServiceRate_split_eq']
    have hA : 0 < c * mu * thetaA := by positivity
    have hD₁ : 0 < c * mu * thetaA + totalAbandonRate thetaA thetaS thetaL *
        proceduralDenialRate lam c (mu * pPos) gamma d₁ thetaA :=
      add_pos_of_pos_of_nonneg hA (mul_nonneg htheta.le (proceduralDenialRate_nonneg hthetaA.le))
    have hD₂ : 0 < c * mu * thetaA + totalAbandonRate thetaA thetaS thetaL *
        proceduralDenialRate lam c (mu * pPos) gamma d₂ thetaA :=
      add_pos_of_pos_of_nonneg hA (mul_nonneg htheta.le (proceduralDenialRate_nonneg hthetaA.le))
    rw [wait_quotient_lt_iff hD₁ hD₂]
    exact mul_lt_mul_of_pos_right (hpd_d hd₁ hd₂ hlt) hA
  · intro c₁ hc₁ c₂ hc₂ hlt; dsimp only
    rcases (mem_overloadedStaffingSet_iff _ _ _ _ _ _ _).mp hc₁ with ⟨hc₁0, hc₁ov⟩
    rcases (mem_overloadedStaffingSet_iff _ _ _ _ _ _ _).mp hc₂ with ⟨hc₂0, hc₂ov⟩
    rw [meanWaitingTime_of_overloaded hmp hmn hgamma hdeltaB hdeltaS hdeltaL hthetaA hc₁ov,
      meanWaitingTime_of_overloaded hmp hmn hgamma hdeltaB hdeltaS hdeltaL hthetaA hc₂ov,
      totalServiceRate_split_eq']
    have hA₁ : 0 < c₁ * mu * thetaA := by positivity
    have hA₂ : 0 < c₂ * mu * thetaA := by positivity
    have hP₂0 := proceduralDenialRate_nonneg (lam := lam) (c := c₂) (muPos := mu * pPos)
      (gamma := gamma) (deltaB := deltaB) hthetaA.le
    have hD₁ : 0 < c₁ * mu * thetaA + totalAbandonRate thetaA thetaS thetaL *
        proceduralDenialRate lam c₁ (mu * pPos) gamma deltaB thetaA :=
      add_pos_of_pos_of_nonneg hA₁ (mul_nonneg htheta.le (proceduralDenialRate_nonneg hthetaA.le))
    have hD₂ : 0 < c₂ * mu * thetaA + totalAbandonRate thetaA thetaS thetaL *
        proceduralDenialRate lam c₂ (mu * pPos) gamma deltaB thetaA :=
      add_pos_of_pos_of_nonneg hA₂ (mul_nonneg htheta.le hP₂0)
    rw [wait_quotient_lt_iff hD₂ hD₁]
    have hPlt := hpd_c hc₁ hc₂ hlt
    have hAlt : c₁ * mu * thetaA < c₂ * mu * thetaA :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hlt hmu) hthetaA
    nlinarith
  · intro mu₁ hmu₁ mu₂ hmu₂ hlt; dsimp only
    rcases (mem_overloadedServiceSet_iff _ _ _ _ _ _ _).mp hmu₁ with ⟨hmu₁0, hmu₁ov⟩
    rcases (mem_overloadedServiceSet_iff _ _ _ _ _ _ _).mp hmu₂ with ⟨hmu₂0, hmu₂ov⟩
    rw [meanWaitingTime_of_overloaded (mul_pos hmu₁0 hpPos)
        (mul_nonneg hmu₁0.le (sub_nonneg.mpr hpPos1)) hgamma hdeltaB hdeltaS hdeltaL
        hthetaA hmu₁ov,
      meanWaitingTime_of_overloaded (mul_pos hmu₂0 hpPos)
        (mul_nonneg hmu₂0.le (sub_nonneg.mpr hpPos1)) hgamma hdeltaB hdeltaS hdeltaL
        hthetaA hmu₂ov,
      totalServiceRate_split_eq', totalServiceRate_split_eq']
    have hA₁ : 0 < c * mu₁ * thetaA := by positivity
    have hA₂ : 0 < c * mu₂ * thetaA := by positivity
    have hP₂0 := proceduralDenialRate_nonneg (lam := lam) (c := c) (muPos := mu₂ * pPos)
      (gamma := gamma) (deltaB := deltaB) hthetaA.le
    have hD₁ : 0 < c * mu₁ * thetaA + totalAbandonRate thetaA thetaS thetaL *
        proceduralDenialRate lam c (mu₁ * pPos) gamma deltaB thetaA :=
      add_pos_of_pos_of_nonneg hA₁ (mul_nonneg htheta.le (proceduralDenialRate_nonneg hthetaA.le))
    have hD₂ : 0 < c * mu₂ * thetaA + totalAbandonRate thetaA thetaS thetaL *
        proceduralDenialRate lam c (mu₂ * pPos) gamma deltaB thetaA :=
      add_pos_of_pos_of_nonneg hA₂ (mul_nonneg htheta.le hP₂0)
    rw [wait_quotient_lt_iff hD₂ hD₁]
    have hPlt := hpd_mu hmu₁ hmu₂ hlt
    have hAlt : c * mu₁ * thetaA < c * mu₂ * thetaA :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt hc) hthetaA
    nlinarith
  · intro p₁ hp₁ p₂ hp₂ hlt; dsimp only
    rcases (mem_overloadedSuccessSet_iff _ _ _ _ _ _ _).mp hp₁ with ⟨hp₁0, hp₁1, hp₁ov⟩
    rcases (mem_overloadedSuccessSet_iff _ _ _ _ _ _ _).mp hp₂ with ⟨hp₂0, hp₂1, hp₂ov⟩
    rw [meanWaitingTime_of_overloaded (mul_pos hmu hp₁0)
        (mul_nonneg hmu.le (sub_nonneg.mpr hp₁1)) hgamma hdeltaB hdeltaS hdeltaL hthetaA hp₁ov,
      meanWaitingTime_of_overloaded (mul_pos hmu hp₂0)
        (mul_nonneg hmu.le (sub_nonneg.mpr hp₂1)) hgamma hdeltaB hdeltaS hdeltaL hthetaA hp₂ov,
      totalServiceRate_split_eq', totalServiceRate_split_eq']
    have hA : 0 < c * mu * thetaA := by positivity
    have hD₁ : 0 < c * mu * thetaA + totalAbandonRate thetaA thetaS thetaL *
        proceduralDenialRate lam c (mu * p₁) gamma deltaB thetaA :=
      add_pos_of_pos_of_nonneg hA (mul_nonneg htheta.le (proceduralDenialRate_nonneg hthetaA.le))
    have hD₂ : 0 < c * mu * thetaA + totalAbandonRate thetaA thetaS thetaL *
        proceduralDenialRate lam c (mu * p₂) gamma deltaB thetaA :=
      add_pos_of_pos_of_nonneg hA (mul_nonneg htheta.le (proceduralDenialRate_nonneg hthetaA.le))
    rw [wait_quotient_lt_iff hD₂ hD₁]
    exact mul_lt_mul_of_pos_right (hpd_p hp₁ hp₂ hlt) hA

/-- Global strict monotonicity of `avgSpeedToAnswer` across the four closed overloaded operational
parameter domains. -/
theorem avgSpeedToAnswer_monotoneOn
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos ≤ 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) :
    StrictMonoOn (fun d ↦ avgSpeedToAnswer lam c (mu * pPos) (mu * (1 - pPos)) gamma d
          deltaS deltaL thetaA thetaS thetaL)
        (overloadedDeltaBSet lam c mu pPos gamma thetaA) ∧
      StrictAntiOn (fun c' ↦ avgSpeedToAnswer lam c' (mu * pPos) (mu * (1 - pPos)) gamma deltaB
          deltaS deltaL thetaA thetaS thetaL)
        (overloadedStaffingSet lam mu pPos gamma deltaB thetaA) ∧
      StrictAntiOn (fun mu' ↦ avgSpeedToAnswer lam c (mu' * pPos) (mu' * (1 - pPos)) gamma deltaB
          deltaS deltaL thetaA thetaS thetaL)
        (overloadedServiceSet lam c pPos gamma deltaB thetaA) ∧
      StrictAntiOn (fun p' ↦ avgSpeedToAnswer lam c (mu * p') (mu * (1 - p')) gamma deltaB
          deltaS deltaL thetaA thetaS thetaL)
        (overloadedSuccessSet lam c mu gamma deltaB thetaA) := by
  rcases proceduralDenialRate_monotoneOn (lam := lam) hc hmu hpPos hgamma hdeltaB hthetaA with
    ⟨hpd_d, hpd_c, hpd_mu, hpd_p⟩
  have hmp : 0 < mu * pPos := mul_pos hmu hpPos
  have hmn : 0 ≤ mu * (1 - pPos) := mul_nonneg hmu.le (sub_nonneg.mpr hpPos1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d₁ hd₁ d₂ hd₂ hlt; dsimp only
    rcases (mem_overloadedDeltaBSet_iff _ _ _ _ _ _ _).mp hd₁ with ⟨hd₁0, hd₁ov⟩
    rcases (mem_overloadedDeltaBSet_iff _ _ _ _ _ _ _).mp hd₂ with ⟨hd₂0, hd₂ov⟩
    rw [avgSpeedToAnswer_of_overloaded hmp hmn hgamma hd₁0 hdeltaS hdeltaL hthetaA hd₁ov,
      avgSpeedToAnswer_of_overloaded hmp hmn hgamma hd₂0 hdeltaS hdeltaL hthetaA hd₂ov,
      totalServiceRate_split_eq']
    have hfac : 0 < 1 / (c * mu * thetaA) := by positivity
    exact mul_lt_mul_of_pos_left (hpd_d hd₁ hd₂ hlt) hfac
  · intro c₁ hc₁ c₂ hc₂ hlt; dsimp only
    rcases (mem_overloadedStaffingSet_iff _ _ _ _ _ _ _).mp hc₁ with ⟨hc₁0, hc₁ov⟩
    rcases (mem_overloadedStaffingSet_iff _ _ _ _ _ _ _).mp hc₂ with ⟨hc₂0, hc₂ov⟩
    rw [avgSpeedToAnswer_of_overloaded hmp hmn hgamma hdeltaB hdeltaS hdeltaL hthetaA hc₁ov,
      avgSpeedToAnswer_of_overloaded hmp hmn hgamma hdeltaB hdeltaS hdeltaL hthetaA hc₂ov,
      totalServiceRate_split_eq', one_div_mul_eq_div, one_div_mul_eq_div]
    have hA₁ : 0 < c₁ * mu * thetaA := by positivity
    have hA₂ : 0 < c₂ * mu * thetaA := by positivity
    have hAlt : c₁ * mu * thetaA < c₂ * mu * thetaA :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hlt hmu) hthetaA
    have hP₂0 := proceduralDenialRate_nonneg (lam := lam) (c := c₂) (muPos := mu * pPos)
      (gamma := gamma) (deltaB := deltaB) hthetaA.le
    rw [div_lt_div_iff₀ hA₂ hA₁]
    have hPlt := hpd_c hc₁ hc₂ hlt
    nlinarith
  · intro mu₁ hmu₁ mu₂ hmu₂ hlt; dsimp only
    rcases (mem_overloadedServiceSet_iff _ _ _ _ _ _ _).mp hmu₁ with ⟨hmu₁0, hmu₁ov⟩
    rcases (mem_overloadedServiceSet_iff _ _ _ _ _ _ _).mp hmu₂ with ⟨hmu₂0, hmu₂ov⟩
    rw [avgSpeedToAnswer_of_overloaded (mul_pos hmu₁0 hpPos)
        (mul_nonneg hmu₁0.le (sub_nonneg.mpr hpPos1)) hgamma hdeltaB hdeltaS hdeltaL
        hthetaA hmu₁ov,
      avgSpeedToAnswer_of_overloaded (mul_pos hmu₂0 hpPos)
        (mul_nonneg hmu₂0.le (sub_nonneg.mpr hpPos1)) hgamma hdeltaB hdeltaS hdeltaL
        hthetaA hmu₂ov,
      totalServiceRate_split_eq', totalServiceRate_split_eq',
      one_div_mul_eq_div, one_div_mul_eq_div]
    have hA₁ : 0 < c * mu₁ * thetaA := by positivity
    have hA₂ : 0 < c * mu₂ * thetaA := by positivity
    have hAlt : c * mu₁ * thetaA < c * mu₂ * thetaA :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt hc) hthetaA
    have hP₂0 := proceduralDenialRate_nonneg (lam := lam) (c := c) (muPos := mu₂ * pPos)
      (gamma := gamma) (deltaB := deltaB) hthetaA.le
    rw [div_lt_div_iff₀ hA₂ hA₁]
    have hPlt := hpd_mu hmu₁ hmu₂ hlt
    nlinarith
  · intro p₁ hp₁ p₂ hp₂ hlt; dsimp only
    rcases (mem_overloadedSuccessSet_iff _ _ _ _ _ _ _).mp hp₁ with ⟨hp₁0, hp₁1, hp₁ov⟩
    rcases (mem_overloadedSuccessSet_iff _ _ _ _ _ _ _).mp hp₂ with ⟨hp₂0, hp₂1, hp₂ov⟩
    rw [avgSpeedToAnswer_of_overloaded (mul_pos hmu hp₁0)
        (mul_nonneg hmu.le (sub_nonneg.mpr hp₁1)) hgamma hdeltaB hdeltaS hdeltaL hthetaA hp₁ov,
      avgSpeedToAnswer_of_overloaded (mul_pos hmu hp₂0)
        (mul_nonneg hmu.le (sub_nonneg.mpr hp₂1)) hgamma hdeltaB hdeltaS hdeltaL hthetaA hp₂ov,
      totalServiceRate_split_eq', totalServiceRate_split_eq']
    have hfac : 0 < 1 / (c * mu * thetaA) := by positivity
    exact mul_lt_mul_of_pos_left (hpd_p hp₁ hp₂ hlt) hfac

/-- Global strict monotonicity (`StrictMonoOn`) of `recertCongestion` in all four operational
parameters across the closed overloaded parameter domains. -/
theorem recertCongestion_monotoneOn {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hgamma : 0 < gamma)
    (hdeltaB : 0 < deltaB) (hthetaA : 0 < thetaA) :
    StrictMonoOn (fun d ↦ recertCongestion lam c (mu * pPos) gamma d)
        (overloadedDeltaBSet lam c mu pPos gamma thetaA) ∧
      StrictMonoOn (fun c' ↦ recertCongestion lam c' (mu * pPos) gamma deltaB)
        (overloadedStaffingSet lam mu pPos gamma deltaB thetaA) ∧
      StrictMonoOn (fun mu' ↦ recertCongestion lam c (mu' * pPos) gamma deltaB)
        (overloadedServiceSet lam c pPos gamma deltaB thetaA) ∧
      StrictMonoOn (fun p' ↦ recertCongestion lam c (mu * p') gamma deltaB)
        (overloadedSuccessSet lam c mu gamma deltaB thetaA) := by
  have hmp : 0 < mu * pPos := mul_pos hmu hpPos
  have hgb : 0 < gamma + deltaB := add_pos hgamma hdeltaB
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d₁ hd₁ d₂ hd₂ hlt; dsimp only
    rcases (mem_overloadedDeltaBSet_iff _ _ _ _ _ _ _).mp hd₁ with ⟨hd₁0, hd₁ov⟩
    rcases (mem_overloadedDeltaBSet_iff _ _ _ _ _ _ _).mp hd₂ with ⟨hd₂0, hd₂ov⟩
    rw [recertCongestion_apply, recertCongestion_apply,
      steadyEnrolled_of_overloaded hmp hgamma hd₁0 hthetaA hd₁ov,
      steadyEnrolled_of_overloaded hmp hgamma hd₂0 hthetaA hd₂ov,
      mul_div_assoc', mul_div_assoc',
      div_lt_div_iff₀ (add_pos hgamma hd₁0) (add_pos hgamma hd₂0)]
    have hcm : 0 < c * (mu * pPos) * gamma := by positivity
    nlinarith
  · intro c₁ hc₁ c₂ hc₂ hlt; dsimp only
    rcases (mem_overloadedStaffingSet_iff _ _ _ _ _ _ _).mp hc₁ with ⟨_, hc₁ov⟩
    rcases (mem_overloadedStaffingSet_iff _ _ _ _ _ _ _).mp hc₂ with ⟨_, hc₂ov⟩
    rw [recertCongestion_apply, recertCongestion_apply,
      steadyEnrolled_of_overloaded hmp hgamma hdeltaB hthetaA hc₁ov,
      steadyEnrolled_of_overloaded hmp hgamma hdeltaB hthetaA hc₂ov]
    have hfac : 0 < deltaB * (mu * pPos / (gamma + deltaB)) := by positivity
    nlinarith [mul_lt_mul_of_pos_left hlt hfac,
      show deltaB * (c₁ * (mu * pPos) / (gamma + deltaB)) =
        deltaB * (mu * pPos / (gamma + deltaB)) * c₁ by ring,
      show deltaB * (c₂ * (mu * pPos) / (gamma + deltaB)) =
        deltaB * (mu * pPos / (gamma + deltaB)) * c₂ by ring]
  · intro mu₁ hmu₁ mu₂ hmu₂ hlt; dsimp only
    rcases (mem_overloadedServiceSet_iff _ _ _ _ _ _ _).mp hmu₁ with ⟨hmu₁0, hmu₁ov⟩
    rcases (mem_overloadedServiceSet_iff _ _ _ _ _ _ _).mp hmu₂ with ⟨hmu₂0, hmu₂ov⟩
    rw [recertCongestion_apply, recertCongestion_apply,
      steadyEnrolled_of_overloaded (mul_pos hmu₁0 hpPos) hgamma hdeltaB hthetaA hmu₁ov,
      steadyEnrolled_of_overloaded (mul_pos hmu₂0 hpPos) hgamma hdeltaB hthetaA hmu₂ov]
    have hfac : 0 < deltaB * (c * pPos / (gamma + deltaB)) := by positivity
    nlinarith [mul_lt_mul_of_pos_left hlt hfac,
      show deltaB * (c * (mu₁ * pPos) / (gamma + deltaB)) =
        deltaB * (c * pPos / (gamma + deltaB)) * mu₁ by ring,
      show deltaB * (c * (mu₂ * pPos) / (gamma + deltaB)) =
        deltaB * (c * pPos / (gamma + deltaB)) * mu₂ by ring]
  · intro p₁ hp₁ p₂ hp₂ hlt; dsimp only
    rcases (mem_overloadedSuccessSet_iff _ _ _ _ _ _ _).mp hp₁ with ⟨hp₁0, _, hp₁ov⟩
    rcases (mem_overloadedSuccessSet_iff _ _ _ _ _ _ _).mp hp₂ with ⟨hp₂0, _, hp₂ov⟩
    rw [recertCongestion_apply, recertCongestion_apply,
      steadyEnrolled_of_overloaded (mul_pos hmu hp₁0) hgamma hdeltaB hthetaA hp₁ov,
      steadyEnrolled_of_overloaded (mul_pos hmu hp₂0) hgamma hdeltaB hthetaA hp₂ov]
    have hfac : 0 < deltaB * (c * mu / (gamma + deltaB)) := by positivity
    nlinarith [mul_lt_mul_of_pos_left hlt hfac,
      show deltaB * (c * (mu * p₁) / (gamma + deltaB)) =
        deltaB * (c * mu / (gamma + deltaB)) * p₁ by ring,
      show deltaB * (c * (mu * p₂) / (gamma + deltaB)) =
        deltaB * (c * mu / (gamma + deltaB)) * p₂ by ring]

/-- Global order-monotonicity characterization of `redialCongestion` across the four closed
overloaded operational parameter domains. -/
theorem redialCongestion_monotoneOn
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos ≤ 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hthetaS : 0 ≤ thetaS) (hthetaL : 0 ≤ thetaL)
    (hover : c ≤ steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    let fDeltaB := fun d ↦ redialCongestion lam c (mu * pPos) (mu * (1 - pPos)) gamma d
      deltaS deltaL thetaA thetaS thetaL
    let fc := fun c' ↦ redialCongestion lam c' (mu * pPos) (mu * (1 - pPos)) gamma deltaB
      deltaS deltaL thetaA thetaS thetaL
    let fmu := fun mu' ↦ redialCongestion lam c (mu' * pPos) (mu' * (1 - pPos)) gamma deltaB
      deltaS deltaL thetaA thetaS thetaL
    let fpPos := fun p' ↦ redialCongestion lam c (mu * p') (mu * (1 - p')) gamma deltaB
      deltaS deltaL thetaA thetaS thetaL
    MonotoneOn fDeltaB (overloadedDeltaBSet lam c mu pPos gamma thetaA) ∧
      (0 < thetaS + thetaL →
        StrictMonoOn fDeltaB (overloadedDeltaBSet lam c mu pPos gamma thetaA)) ∧
      StrictAntiOn fpPos (overloadedSuccessSet lam c mu gamma deltaB thetaA) ∧
      (StrictMonoOn fc (overloadedStaffingSet lam mu pPos gamma deltaB thetaA) ↔
        pPos * gamma * (thetaS + thetaL) < thetaA * (1 - pPos) * (gamma + deltaB)) ∧
      (AntitoneOn fc (overloadedStaffingSet lam mu pPos gamma deltaB thetaA) ↔
        thetaA * (1 - pPos) * (gamma + deltaB) ≤ pPos * gamma * (thetaS + thetaL)) ∧
      (StrictMonoOn fmu (overloadedServiceSet lam c pPos gamma deltaB thetaA) ↔
        pPos * gamma * (thetaS + thetaL) < thetaA * (1 - pPos) * (gamma + deltaB)) ∧
      (AntitoneOn fmu (overloadedServiceSet lam c pPos gamma deltaB thetaA) ↔
        thetaA * (1 - pPos) * (gamma + deltaB) ≤ pPos * gamma * (thetaS + thetaL)) := by
  dsimp only
  rcases proceduralDenialRate_monotoneOn (lam := lam) hc hmu hpPos hgamma hdeltaB hthetaA with
    ⟨hpd_d, _, _, hpd_p⟩
  have hmp : 0 < mu * pPos := mul_pos hmu hpPos
  have hmn : 0 ≤ mu * (1 - pPos) := mul_nonneg hmu.le (sub_nonneg.mpr hpPos1)
  have hgb : 0 < gamma + deltaB := add_pos hgamma hdeltaB
  have hden : 0 < thetaA * (gamma + deltaB) := mul_pos hthetaA hgb
  have hlam_ge := (overloaded_steadyQueue_iff_freshArrival hmp hgamma hdeltaB hthetaA).mp hover
  have hc_mem : c ∈ overloadedStaffingSet lam mu pPos gamma deltaB thetaA :=
    (mem_overloadedStaffingSet_iff _ _ _ _ _ _ _).mpr ⟨hc, hover⟩
  have hc2_mem : c / 2 ∈ overloadedStaffingSet lam mu pPos gamma deltaB thetaA := by
    refine (mem_overloadedStaffingSet_iff _ _ _ _ _ _ _).mpr
      ⟨half_pos hc, (overloaded_steadyQueue_iff_freshArrival hmp hgamma hdeltaB hthetaA).mpr ?_⟩
    have hlt : gamma * (c / 2) * (mu * pPos) / (gamma + deltaB) <
        gamma * c * (mu * pPos) / (gamma + deltaB) := by
      rw [div_lt_div_iff_of_pos_right hgb]; nlinarith [mul_pos hgamma hmp]
    linarith
  have hmu_mem : mu ∈ overloadedServiceSet lam c pPos gamma deltaB thetaA :=
    (mem_overloadedServiceSet_iff _ _ _ _ _ _ _).mpr ⟨hmu, hover⟩
  have hmu2_mem : mu / 2 ∈ overloadedServiceSet lam c pPos gamma deltaB thetaA := by
    refine (mem_overloadedServiceSet_iff _ _ _ _ _ _ _).mpr
      ⟨half_pos hmu, (overloaded_steadyQueue_iff_freshArrival
        (mul_pos (half_pos hmu) hpPos) hgamma hdeltaB hthetaA).mpr ?_⟩
    have hlt : gamma * c * (mu / 2 * pPos) / (gamma + deltaB) <
        gamma * c * (mu * pPos) / (gamma + deltaB) := by
      rw [div_lt_div_iff_of_pos_right hgb]; nlinarith [mul_pos (mul_pos hgamma hc) hpPos]
    linarith
  have hfc_eq : ∀ {c' : ℝ}, c' ∈ overloadedStaffingSet lam mu pPos gamma deltaB thetaA →
      redialCongestion lam c' (mu * pPos) (mu * (1 - pPos)) gamma deltaB deltaS deltaL
        thetaA thetaS thetaL =
      ((thetaS + thetaL) / thetaA) * lam +
        c' * (mu / (thetaA * (gamma + deltaB))) *
          (thetaA * (1 - pPos) * (gamma + deltaB) - pPos * gamma * (thetaS + thetaL)) := by
    intro c' hc'
    rcases (mem_overloadedStaffingSet_iff _ _ _ _ _ _ _).mp hc' with ⟨_, hc'ov⟩
    rw [redialCongestion_of_overloaded hmp hmn hgamma hdeltaB hdeltaS hdeltaL hthetaA hc'ov,
      proceduralDenialRate_of_overloaded hmp hgamma hdeltaB hthetaA hc'ov]
    field_simp [hthetaA.ne', hgb.ne']; ring
  have hfmu_eq : ∀ {mu' : ℝ}, mu' ∈ overloadedServiceSet lam c pPos gamma deltaB thetaA →
      redialCongestion lam c (mu' * pPos) (mu' * (1 - pPos)) gamma deltaB deltaS deltaL
        thetaA thetaS thetaL =
      ((thetaS + thetaL) / thetaA) * lam +
        mu' * (c / (thetaA * (gamma + deltaB))) *
          (thetaA * (1 - pPos) * (gamma + deltaB) - pPos * gamma * (thetaS + thetaL)) := by
    intro mu' hmu'
    rcases (mem_overloadedServiceSet_iff _ _ _ _ _ _ _).mp hmu' with ⟨hmu'0, hmu'ov⟩
    rw [redialCongestion_of_overloaded (mul_pos hmu'0 hpPos)
        (mul_nonneg hmu'0.le (sub_nonneg.mpr hpPos1)) hgamma hdeltaB hdeltaS hdeltaL hthetaA
        hmu'ov,
      proceduralDenialRate_of_overloaded (mul_pos hmu'0 hpPos) hgamma hdeltaB hthetaA hmu'ov]
    field_simp [hthetaA.ne', hgb.ne']; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d₁ hd₁ d₂ hd₂ hle; dsimp only
    rcases (mem_overloadedDeltaBSet_iff _ _ _ _ _ _ _).mp hd₁ with ⟨hd₁0, hd₁ov⟩
    rcases (mem_overloadedDeltaBSet_iff _ _ _ _ _ _ _).mp hd₂ with ⟨hd₂0, hd₂ov⟩
    rw [redialCongestion_of_overloaded hmp hmn hgamma hd₁0 hdeltaS hdeltaL hthetaA hd₁ov,
      redialCongestion_of_overloaded hmp hmn hgamma hd₂0 hdeltaS hdeltaL hthetaA hd₂ov]
    have hpd_le := hpd_d.monotoneOn hd₁ hd₂ hle
    have hfac : 0 ≤ (thetaS + thetaL) / thetaA := by positivity
    linarith [mul_le_mul_of_nonneg_left hpd_le hfac]
  · intro htheta_pos d₁ hd₁ d₂ hd₂ hlt; dsimp only
    rcases (mem_overloadedDeltaBSet_iff _ _ _ _ _ _ _).mp hd₁ with ⟨hd₁0, hd₁ov⟩
    rcases (mem_overloadedDeltaBSet_iff _ _ _ _ _ _ _).mp hd₂ with ⟨hd₂0, hd₂ov⟩
    rw [redialCongestion_of_overloaded hmp hmn hgamma hd₁0 hdeltaS hdeltaL hthetaA hd₁ov,
      redialCongestion_of_overloaded hmp hmn hgamma hd₂0 hdeltaS hdeltaL hthetaA hd₂ov]
    have hfac : 0 < (thetaS + thetaL) / thetaA := div_pos htheta_pos hthetaA
    linarith [mul_lt_mul_of_pos_left (hpd_d hd₁ hd₂ hlt) hfac]
  · intro p₁ hp₁ p₂ hp₂ hlt; dsimp only
    rcases (mem_overloadedSuccessSet_iff _ _ _ _ _ _ _).mp hp₁ with ⟨hp₁0, hp₁1, hp₁ov⟩
    rcases (mem_overloadedSuccessSet_iff _ _ _ _ _ _ _).mp hp₂ with ⟨hp₂0, hp₂1, hp₂ov⟩
    rw [redialCongestion_of_overloaded (mul_pos hmu hp₁0)
        (mul_nonneg hmu.le (sub_nonneg.mpr hp₁1)) hgamma hdeltaB hdeltaS hdeltaL hthetaA hp₁ov,
      redialCongestion_of_overloaded (mul_pos hmu hp₂0)
        (mul_nonneg hmu.le (sub_nonneg.mpr hp₂1)) hgamma hdeltaB hdeltaS hdeltaL hthetaA hp₂ov]
    have h1 : c * (mu * (1 - p₂)) < c * (mu * (1 - p₁)) := by nlinarith [mul_pos hc hmu]
    have hfac : 0 ≤ (thetaS + thetaL) / thetaA := by positivity
    have h2 := mul_le_mul_of_nonneg_left (hpd_p hp₁ hp₂ hlt).le hfac
    linarith
  · constructor
    · intro hmono
      have hval := hmono hc2_mem hc_mem (half_lt_self hc); dsimp only at hval
      rw [hfc_eq hc2_mem, hfc_eq hc_mem] at hval
      have hmuden : 0 < (c / 2) * (mu / (thetaA * (gamma + deltaB))) := by positivity
      nlinarith
    · intro hcond c₁ hc₁ c₂ hc₂ hlt; dsimp only
      rw [hfc_eq hc₁, hfc_eq hc₂]
      have hslope : 0 < (mu / (thetaA * (gamma + deltaB))) *
          (thetaA * (1 - pPos) * (gamma + deltaB) - pPos * gamma * (thetaS + thetaL)) :=
        mul_pos (div_pos hmu hden) (sub_pos.mpr hcond)
      nlinarith [mul_lt_mul_of_pos_right hlt hslope]
  · constructor
    · intro hanti
      have hval := hanti hc2_mem hc_mem (half_lt_self hc).le; dsimp only at hval
      rw [hfc_eq hc2_mem, hfc_eq hc_mem] at hval
      have hmuden : 0 < (c / 2) * (mu / (thetaA * (gamma + deltaB))) := by positivity
      nlinarith
    · intro hcond c₁ hc₁ c₂ hc₂ hle; dsimp only
      rw [hfc_eq hc₁, hfc_eq hc₂]
      have hslope : (mu / (thetaA * (gamma + deltaB))) *
          (thetaA * (1 - pPos) * (gamma + deltaB) - pPos * gamma * (thetaS + thetaL)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (div_pos hmu hden).le (sub_nonpos.mpr hcond)
      nlinarith [mul_le_mul_of_nonpos_right hle hslope]
  · constructor
    · intro hmono
      have hval := hmono hmu2_mem hmu_mem (half_lt_self hmu); dsimp only at hval
      rw [hfmu_eq hmu2_mem, hfmu_eq hmu_mem] at hval
      have hcden : 0 < (mu / 2) * (c / (thetaA * (gamma + deltaB))) := by positivity
      nlinarith
    · intro hcond mu₁ hmu₁ mu₂ hmu₂ hlt; dsimp only
      rw [hfmu_eq hmu₁, hfmu_eq hmu₂]
      have hslope : 0 < (c / (thetaA * (gamma + deltaB))) *
          (thetaA * (1 - pPos) * (gamma + deltaB) - pPos * gamma * (thetaS + thetaL)) :=
        mul_pos (div_pos hc hden) (sub_pos.mpr hcond)
      nlinarith [mul_lt_mul_of_pos_right hlt hslope]
  · constructor
    · intro hanti
      have hval := hanti hmu2_mem hmu_mem (half_lt_self hmu).le; dsimp only at hval
      rw [hfmu_eq hmu2_mem, hfmu_eq hmu_mem] at hval
      have hcden : 0 < (mu / 2) * (c / (thetaA * (gamma + deltaB))) := by positivity
      nlinarith
    · intro hcond mu₁ hmu₁ mu₂ hmu₂ hle; dsimp only
      rw [hfmu_eq hmu₁, hfmu_eq hmu₂]
      have hslope : (c / (thetaA * (gamma + deltaB))) *
          (thetaA * (1 - pPos) * (gamma + deltaB) - pPos * gamma * (thetaS + thetaL)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (div_pos hc hden).le (sub_nonpos.mpr hcond)
      nlinarith [mul_le_mul_of_nonpos_right hle hslope]

/-- Complete global set-monotonicity formulation of directional comparative statics across the
closed overloaded parameter domains for all six focal performance metrics. -/
theorem directional_comparative_statics_monotoneOn
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos ≤ 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hthetaS : 0 ≤ thetaS) (hthetaL : 0 ≤ thetaL)
    (hover : c ≤ steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    let sDeltaB := overloadedDeltaBSet lam c mu pPos gamma thetaA
    let sc := overloadedStaffingSet lam mu pPos gamma deltaB thetaA
    let smu := overloadedServiceSet lam c pPos gamma deltaB thetaA
    let spPos := overloadedSuccessSet lam c mu gamma deltaB thetaA
    (StrictMonoOn (fun d ↦ proceduralDenialRate lam c (mu * pPos) gamma d thetaA) sDeltaB ∧
        StrictAntiOn (fun c' ↦ proceduralDenialRate lam c' (mu * pPos) gamma deltaB thetaA) sc ∧
        StrictAntiOn (fun mu' ↦ proceduralDenialRate lam c (mu' * pPos) gamma deltaB thetaA) smu ∧
        StrictAntiOn (fun p' ↦ proceduralDenialRate lam c (mu * p') gamma deltaB thetaA) spPos) ∧
      (StrictMonoOn (fun d ↦ meanWaitingCallers lam c (mu * pPos) gamma d thetaA) sDeltaB ∧
        StrictAntiOn (fun c' ↦ meanWaitingCallers lam c' (mu * pPos) gamma deltaB thetaA) sc ∧
        StrictAntiOn (fun mu' ↦ meanWaitingCallers lam c (mu' * pPos) gamma deltaB thetaA) smu ∧
        StrictAntiOn (fun p' ↦ meanWaitingCallers lam c (mu * p') gamma deltaB thetaA) spPos) ∧
      (StrictMonoOn (fun d ↦ meanWaitingTime lam c (mu * pPos) (mu * (1 - pPos)) gamma d
            deltaS deltaL thetaA thetaS thetaL) sDeltaB ∧
        StrictAntiOn (fun c' ↦ meanWaitingTime lam c' (mu * pPos) (mu * (1 - pPos)) gamma deltaB
            deltaS deltaL thetaA thetaS thetaL) sc ∧
        StrictAntiOn (fun mu' ↦ meanWaitingTime lam c (mu' * pPos) (mu' * (1 - pPos)) gamma deltaB
            deltaS deltaL thetaA thetaS thetaL) smu ∧
        StrictAntiOn (fun p' ↦ meanWaitingTime lam c (mu * p') (mu * (1 - p')) gamma deltaB
            deltaS deltaL thetaA thetaS thetaL) spPos) ∧
      (StrictMonoOn (fun d ↦ avgSpeedToAnswer lam c (mu * pPos) (mu * (1 - pPos)) gamma d
            deltaS deltaL thetaA thetaS thetaL) sDeltaB ∧
        StrictAntiOn (fun c' ↦ avgSpeedToAnswer lam c' (mu * pPos) (mu * (1 - pPos)) gamma deltaB
            deltaS deltaL thetaA thetaS thetaL) sc ∧
        StrictAntiOn (fun mu' ↦ avgSpeedToAnswer lam c (mu' * pPos) (mu' * (1 - pPos))
            gamma deltaB deltaS deltaL thetaA thetaS thetaL) smu ∧
        StrictAntiOn (fun p' ↦ avgSpeedToAnswer lam c (mu * p') (mu * (1 - p')) gamma deltaB
            deltaS deltaL thetaA thetaS thetaL) spPos) ∧
      (StrictMonoOn (fun d ↦ recertCongestion lam c (mu * pPos) gamma d) sDeltaB ∧
        StrictMonoOn (fun c' ↦ recertCongestion lam c' (mu * pPos) gamma deltaB) sc ∧
        StrictMonoOn (fun mu' ↦ recertCongestion lam c (mu' * pPos) gamma deltaB) smu ∧
        StrictMonoOn (fun p' ↦ recertCongestion lam c (mu * p') gamma deltaB) spPos) ∧
      (MonotoneOn (fun d ↦ redialCongestion lam c (mu * pPos) (mu * (1 - pPos)) gamma d
            deltaS deltaL thetaA thetaS thetaL) sDeltaB ∧
        (0 < thetaS + thetaL →
          StrictMonoOn (fun d ↦ redialCongestion lam c (mu * pPos) (mu * (1 - pPos)) gamma d
              deltaS deltaL thetaA thetaS thetaL) sDeltaB) ∧
        StrictAntiOn (fun p' ↦ redialCongestion lam c (mu * p') (mu * (1 - p')) gamma deltaB
            deltaS deltaL thetaA thetaS thetaL) spPos ∧
        (StrictMonoOn (fun c' ↦ redialCongestion lam c' (mu * pPos) (mu * (1 - pPos)) gamma deltaB
              deltaS deltaL thetaA thetaS thetaL) sc ↔
          pPos * gamma * (thetaS + thetaL) < thetaA * (1 - pPos) * (gamma + deltaB)) ∧
        (AntitoneOn (fun c' ↦ redialCongestion lam c' (mu * pPos) (mu * (1 - pPos)) gamma deltaB
              deltaS deltaL thetaA thetaS thetaL) sc ↔
          thetaA * (1 - pPos) * (gamma + deltaB) ≤ pPos * gamma * (thetaS + thetaL)) ∧
        (StrictMonoOn (fun mu' ↦ redialCongestion lam c (mu' * pPos) (mu' * (1 - pPos))
              gamma deltaB deltaS deltaL thetaA thetaS thetaL) smu ↔
          pPos * gamma * (thetaS + thetaL) < thetaA * (1 - pPos) * (gamma + deltaB)) ∧
        (AntitoneOn (fun mu' ↦ redialCongestion lam c (mu' * pPos) (mu' * (1 - pPos))
              gamma deltaB deltaS deltaL thetaA thetaS thetaL) smu ↔
          thetaA * (1 - pPos) * (gamma + deltaB) ≤ pPos * gamma * (thetaS + thetaL))) :=
  ⟨proceduralDenialRate_monotoneOn hc hmu hpPos hgamma hdeltaB hthetaA,
    meanWaitingCallers_monotoneOn hc hmu hpPos hgamma hdeltaB hthetaA,
    meanWaitingTime_monotoneOn hc hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL hthetaA
      hthetaS hthetaL,
    avgSpeedToAnswer_monotoneOn hc hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL hthetaA,
    recertCongestion_monotoneOn hc hmu hpPos hgamma hdeltaB hthetaA,
    redialCongestion_monotoneOn hc hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL hthetaA
      hthetaS hthetaL hover⟩

/-! ### Counterexample to the Unedited `c`-Scaled Redial-Congestion Inequality -/

/-- Genuine-carrier counterexample with positive integer staffing counts (`c₁ = 3 < 4 = c₂`)
showing that the unedited inequality `thetaA * (1 - pPos) * (gamma + deltaB) > pPos * gamma * c *
(thetaS + thetaL)` fails while `redialCongestion` is strictly increasing in both `c` and `mu`. -/
theorem exists_counterexample_unrepaired_ecr_condition :
    ∃ (c₁ c₂ : ℕ) (lam mu₁ mu₂ pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ),
      0 < c₁ ∧ c₁ < c₂ ∧ 0 < lam ∧ 0 < mu₁ ∧ mu₁ < mu₂ ∧ 0 < pPos ∧ pPos < 1 ∧
      0 < gamma ∧ 0 < deltaB ∧ 0 < deltaS ∧ 0 < deltaL ∧
      0 < thetaA ∧ 0 < thetaS ∧ 0 < thetaL ∧
      (c₁ : ℝ) < steadyQueue lam (c₁ : ℝ) (mu₁ * pPos) gamma deltaB thetaA ∧
      (c₂ : ℝ) < steadyQueue lam (c₂ : ℝ) (mu₁ * pPos) gamma deltaB thetaA ∧
      (c₂ : ℝ) < steadyQueue lam (c₂ : ℝ) (mu₂ * pPos) gamma deltaB thetaA ∧
      ¬ (thetaA * (1 - pPos) * (gamma + deltaB) > pPos * gamma * (c₁ : ℝ) * (thetaS + thetaL)) ∧
      ¬ (thetaA * (1 - pPos) * (gamma + deltaB) > pPos * gamma * (c₂ : ℝ) * (thetaS + thetaL)) ∧
      redialCongestion lam (c₁ : ℝ) (mu₁ * pPos) (mu₁ * (1 - pPos)) gamma deltaB deltaS deltaL
          thetaA thetaS thetaL <
        redialCongestion lam (c₂ : ℝ) (mu₁ * pPos) (mu₁ * (1 - pPos)) gamma deltaB deltaS deltaL
          thetaA thetaS thetaL ∧
      redialCongestion lam (c₂ : ℝ) (mu₁ * pPos) (mu₁ * (1 - pPos)) gamma deltaB deltaS deltaL
          thetaA thetaS thetaL <
        redialCongestion lam (c₂ : ℝ) (mu₂ * pPos) (mu₂ * (1 - pPos)) gamma deltaB deltaS deltaL
          thetaA thetaS thetaL ∧
      0 < deriv (fun c' ↦ redialCongestion lam c' (mu₁ * pPos) (mu₁ * (1 - pPos))
            gamma deltaB deltaS deltaL thetaA thetaS thetaL) (c₂ : ℝ) ∧
      0 < deriv (fun mu' ↦ redialCongestion lam (c₂ : ℝ) (mu' * pPos) (mu' * (1 - pPos))
            gamma deltaB deltaS deltaL thetaA thetaS thetaL) mu₁ := by
  refine ⟨3, 4, 10, 1, 2, 1 / 2, 1, 1, 1, 1, 1, 1 / 2, 1 / 2, ?_⟩
  have hov31 : ((3 : ℕ) : ℝ) < steadyQueue 10 ((3 : ℕ) : ℝ) (1 * (1 / 2)) 1 1 1 := by
    rw [overloaded_steadyQueue_lt_iff_freshArrival] <;> norm_num
  have hov41 : ((4 : ℕ) : ℝ) < steadyQueue 10 ((4 : ℕ) : ℝ) (1 * (1 / 2)) 1 1 1 := by
    rw [overloaded_steadyQueue_lt_iff_freshArrival] <;> norm_num
  have hov42 : ((4 : ℕ) : ℝ) < steadyQueue 10 ((4 : ℕ) : ℝ) (2 * (1 / 2)) 1 1 1 := by
    rw [overloaded_steadyQueue_lt_iff_freshArrival] <;> norm_num
  have hdc := (hasDerivAt_redialCongestion_c (lam := 10) (c := ((4 : ℕ) : ℝ)) (mu := 1)
    (pPos := 1 / 2) (gamma := 1) (deltaB := 1) (deltaS := 1) (deltaL := 1) (thetaA := 1)
    (thetaS := 1 / 2) (thetaL := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hov41).deriv
  have hdmu := (hasDerivAt_redialCongestion_mu (lam := 10) (c := ((4 : ℕ) : ℝ)) (mu := 1)
    (pPos := 1 / 2) (gamma := 1) (deltaB := 1) (deltaS := 1) (deltaL := 1) (thetaA := 1)
    (thetaS := 1 / 2) (thetaL := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hov41).deriv
  refine ⟨by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hov31, hov41, hov42, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · simp only [redialCongestion_apply, steadyShortOrbit_apply, steadyLongOrbit_apply]; norm_num
  · simp only [redialCongestion_apply, steadyShortOrbit_apply, steadyLongOrbit_apply]; norm_num
  · rw [hdc]; norm_num
  · rw [hdmu]; norm_num

end Papers.arxiv_2605_15165
