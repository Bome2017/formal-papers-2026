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

public import Papers.arxiv_2605_15165.ComparativeStatics
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Elasticities, Bundled-Lever Synergies, and Calibrated Benchmarks for the SNAP Fluid Model

This module formalizes the local elasticity equivalences, bundled staffing-design slope synergies,
and calibrated Missouri DSS SNAP Call Center #2 empirical witnesses in Section 6 (*Evaluating
system design changes*) of:

* Andrew Daw, Chloe Pache, and Angela Zhou, *Due Process on Hold: A Queueing Framework for
  Improving Access in SNAP*, `arXiv:2605.15165v1` (`for-EAAMO.tex`, lines 1113–1200, together
  with the calibrated Missouri DSS SNAP Call Center #2 parameters from lines 972–976, 1029–1033,
  1135–1160, and 1196–1198).

## Source Correspondence

* Local elasticity (`for-EAAMO.tex`, line 1115) and Corollary (*Elasticity equivalences*, lines
  1117–1119 and 1130): `localElasticity`, `HasDerivAt.localElasticity_eq`,
  `localElasticity_proceduralDenialRate`, `localElasticity_meanWaitingCallers`,
  `localElasticity_recertCongestion`, `localElasticity_meanWaitingTime`,
  `localElasticity_avgSpeedToAnswer`, `localElasticity_redialCongestion`,
  `elasticity_equivalences`.
* Bundled-lever staffing-slope synergy for procedural denials under service-rate improvements
  (shorter AHT) and longer recertification cycles (`for-EAAMO.tex`, lines 1196–1198):
  `hasDerivAt_staffingSlope_proceduralDenialRate_mu`,
  `hasDerivAt_staffingSlope_proceduralDenialRate_deltaB`,
  `bundled_staffing_efficiency_proceduralDenialRate`,
  `staffingSlope_proceduralDenialRate_lt_of_mu_lt`,
  `staffingSlope_proceduralDenialRate_lt_of_deltaB_lt`.
* Calibrated Missouri DSS Call Center #2 overloaded (`c = 52`) and expanded-staffing underloaded
  (`c = 200`) witnesses and redial-congestion sign-regime separation:
  `missouri_dss_callCenter2_overloaded_witness`,
  `missouri_dss_callCenter2_underloaded_witness`,
  `exists_overloaded_ecr_increasing_and_decreasing_witnesses`.

All results are proved unconditionally under standard Lean axioms.

Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2605_15165

open scoped Topology

private theorem totalServiceRate_split_eq'' (mu pPos : ℝ) :
    totalServiceRate (mu * pPos) (mu * (1 - pPos)) = mu := by
  rw [totalServiceRate_apply]; ring

/-! ### Local Elasticity and Elasticity Equivalences -/

/-- Local elasticity `(x / f x) * deriv f x` of a real-valued performance metric `f` with respect
to a scalar operational parameter `x`. -/
noncomputable def localElasticity (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (x / f x) * deriv f x

/-- Function-level unfolding equation for `localElasticity`. -/
theorem localElasticity_def : localElasticity = fun f x ↦ (x / f x) * deriv f x := by rfl

/-- Pointwise evaluation of `localElasticity`. -/
@[simp, grind =]
theorem localElasticity_apply (f : ℝ → ℝ) (x : ℝ) :
    localElasticity f x = (x / f x) * deriv f x := by rfl

/-- Evaluation of `localElasticity` from an explicit `HasDerivAt` certificate. -/
theorem HasDerivAt.localElasticity_eq {f : ℝ → ℝ} {f' x : ℝ} (hd : HasDerivAt f f' x) :
    localElasticity f x = (x / f x) * f' := by
  rw [localElasticity_apply, hd.deriv]

/-- Closed-form identity and parameter equivalences for the local elasticity of
`proceduralDenialRate` across `c`, `mu`, and `pPos` in the strictly overloaded regime. -/
theorem localElasticity_proceduralDenialRate {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos < 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hthetaA : 0 < thetaA)
    (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    let pd := proceduralDenialRate lam c (mu * pPos) gamma deltaB thetaA
    let E := -(gamma * c * mu * pPos / ((gamma + deltaB) * pd))
    localElasticity (fun c' ↦ proceduralDenialRate lam c' (mu * pPos) gamma deltaB thetaA) c = E ∧
      localElasticity (fun mu' ↦ proceduralDenialRate lam c (mu' * pPos) gamma deltaB thetaA)
        mu = E ∧
      localElasticity (fun p' ↦ proceduralDenialRate lam c (mu * p') gamma deltaB thetaA)
        pPos = E := by
  dsimp only
  have hpd := (proceduralDenialRate_pos_of_strict_overloaded hthetaA hover).ne'
  have hgb := (add_pos hgamma hdeltaB).ne'
  rcases partialDeriv_proceduralDenialRate hc hmu hpPos hpPos1 hgamma hdeltaB hthetaA hover with
    ⟨_, hc', hmu', hp'⟩
  rw [HasDerivAt.localElasticity_eq hc', HasDerivAt.localElasticity_eq hmu',
    HasDerivAt.localElasticity_eq hp']
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [hpd, hgb]

/-- Closed-form identity and parameter equivalences for the local elasticity of
`meanWaitingCallers` and excess queue length `steadyQueue - c` across `c`, `mu`, and `pPos`. -/
theorem localElasticity_meanWaitingCallers {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos < 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hthetaA : 0 < thetaA)
    (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    let pd := proceduralDenialRate lam c (mu * pPos) gamma deltaB thetaA
    let E := -(gamma * c * mu * pPos / ((gamma + deltaB) * pd))
    localElasticity (fun c' ↦ meanWaitingCallers lam c' (mu * pPos) gamma deltaB thetaA) c = E ∧
      localElasticity (fun mu' ↦ meanWaitingCallers lam c (mu' * pPos) gamma deltaB thetaA)
        mu = E ∧
      localElasticity (fun p' ↦ meanWaitingCallers lam c (mu * p') gamma deltaB thetaA)
        pPos = E ∧
      localElasticity (fun c' ↦ steadyQueue lam c' (mu * pPos) gamma deltaB thetaA - c') c = E ∧
      localElasticity (fun mu' ↦ steadyQueue lam c (mu' * pPos) gamma deltaB thetaA - c) mu = E ∧
      localElasticity (fun p' ↦ steadyQueue lam c (mu * p') gamma deltaB thetaA - c)
        pPos = E := by
  dsimp only
  have hpd := (proceduralDenialRate_pos_of_strict_overloaded hthetaA hover).ne'
  have hgb := (add_pos hgamma hdeltaB).ne'
  rcases partialDeriv_meanWaitingCallers hc hmu hpPos hpPos1 hgamma hdeltaB hthetaA hover with
    ⟨_, hc', hmu', hp'⟩
  rcases partialDeriv_steadyQueue_sub hc hmu hpPos hpPos1 hgamma hdeltaB hthetaA hover with
    ⟨_, sqc', sqmu', sqp'⟩
  rw [HasDerivAt.localElasticity_eq hc', HasDerivAt.localElasticity_eq hmu',
    HasDerivAt.localElasticity_eq hp', HasDerivAt.localElasticity_eq sqc',
    HasDerivAt.localElasticity_eq sqmu', HasDerivAt.localElasticity_eq sqp',
    meanWaitingCallers_eq_in_terms_of_pd hthetaA,
    steadyQueue_sub_of_overloaded hthetaA hover.le]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp [hpd, hgb, hthetaA.ne']

/-- In the strictly overloaded regime, the local elasticities of `recertCongestion` with respect
to `c`, `mu`, and `pPos` are all identically equal to `1`. -/
theorem localElasticity_recertCongestion {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos < 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hthetaA : 0 < thetaA)
    (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    localElasticity (fun c' ↦ recertCongestion lam c' (mu * pPos) gamma deltaB) c = 1 ∧
      localElasticity (fun mu' ↦ recertCongestion lam c (mu' * pPos) gamma deltaB) mu = 1 ∧
      localElasticity (fun p' ↦ recertCongestion lam c (mu * p') gamma deltaB) pPos = 1 := by
  have hmp : 0 < mu * pPos := mul_pos hmu hpPos
  have hgb := (add_pos hgamma hdeltaB).ne'
  rcases partialDeriv_recertCongestion hc hmu hpPos hpPos1 hgamma hdeltaB hthetaA hover with
    ⟨_, hc', hmu', hp'⟩
  rw [HasDerivAt.localElasticity_eq hc', HasDerivAt.localElasticity_eq hmu',
    HasDerivAt.localElasticity_eq hp', recertCongestion_apply,
    steadyEnrolled_of_overloaded hmp hgamma hdeltaB hthetaA hover.le]
  refine ⟨?_, ?_, ?_⟩ <;>
    field_simp [hc.ne', hmu.ne', hpPos.ne', hdeltaB.ne', hgb]

/-- Local elasticity equivalence across `c` and `mu` and strict separation from `pPos` for
`meanWaitingTime` in the strictly overloaded regime. -/
theorem localElasticity_meanWaitingTime
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos < 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hthetaS : 0 ≤ thetaS) (hthetaL : 0 ≤ thetaL)
    (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    let pd := proceduralDenialRate lam c (mu * pPos) gamma deltaB thetaA
    let theta := totalAbandonRate thetaA thetaS thetaL
    let Ec := localElasticity (fun c' ↦ meanWaitingTime lam c' (mu * pPos) (mu * (1 - pPos))
      gamma deltaB deltaS deltaL thetaA thetaS thetaL) c
    let Emu := localElasticity (fun mu' ↦ meanWaitingTime lam c (mu' * pPos) (mu' * (1 - pPos))
      gamma deltaB deltaS deltaL thetaA thetaS thetaL) mu
    let EpPos := localElasticity (fun p' ↦ meanWaitingTime lam c (mu * p') (mu * (1 - p'))
      gamma deltaB deltaS deltaL thetaA thetaS thetaL) pPos
    Ec = Emu ∧
      Ec - EpPos = -(c * mu * thetaA / (c * mu * thetaA + theta * pd)) ∧
      Ec ≠ EpPos := by
  dsimp only
  have hmp : 0 < mu * pPos := mul_pos hmu hpPos
  have hmn : 0 ≤ mu * (1 - pPos) := mul_nonneg hmu.le (sub_nonneg.mpr hpPos1.le)
  have hpd := proceduralDenialRate_pos_of_strict_overloaded hthetaA hover
  have hgb := add_pos hgamma hdeltaB
  have hden := meanWaitingTime_denom_pos_of_overloaded (lam := lam) (gamma := gamma)
    (deltaB := deltaB) hc hmp hmn hthetaA hthetaS hthetaL
  rw [totalServiceRate_split_eq''] at hden
  rcases partialDeriv_meanWaitingTime hc hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL
    hthetaA hthetaS hthetaL hover with ⟨_, hc', hmu', hp'⟩
  have hw := meanWaitingTime_of_overloaded (thetaS := thetaS) (thetaL := thetaL)
    hmp hmn hgamma hdeltaB hdeltaS hdeltaL hthetaA hover.le
  rw [totalServiceRate_split_eq''] at hw
  have hpd_closed := proceduralDenialRate_of_overloaded hmp hgamma hdeltaB hthetaA hover.le
  have hdiff : localElasticity (fun c' ↦ meanWaitingTime lam c' (mu * pPos) (mu * (1 - pPos))
        gamma deltaB deltaS deltaL thetaA thetaS thetaL) c -
      localElasticity (fun p' ↦ meanWaitingTime lam c (mu * p') (mu * (1 - p'))
        gamma deltaB deltaS deltaL thetaA thetaS thetaL) pPos =
      -(c * mu * thetaA / (c * mu * thetaA + totalAbandonRate thetaA thetaS thetaL *
        proceduralDenialRate lam c (mu * pPos) gamma deltaB thetaA)) := by
    rw [HasDerivAt.localElasticity_eq hc', HasDerivAt.localElasticity_eq hp', hw]
    have hlam_eq : lam = proceduralDenialRate lam c (mu * pPos) gamma deltaB thetaA +
        (gamma / (gamma + deltaB)) * (c * (mu * pPos)) := by linarith [hpd_closed]
    conv_lhs => enter [1, 2, 1, 1, 1]; rw [hlam_eq]
    field_simp [hpd.ne', hden.ne', hgb.ne']; ring
  refine ⟨?_, hdiff, ?_⟩
  · rw [HasDerivAt.localElasticity_eq hc', HasDerivAt.localElasticity_eq hmu', hw]
    field_simp [hpd.ne', hden.ne']
  · intro heq
    have hneg : -(c * mu * thetaA / (c * mu * thetaA + totalAbandonRate thetaA thetaS thetaL *
        proceduralDenialRate lam c (mu * pPos) gamma deltaB thetaA)) < 0 :=
      neg_lt_zero.mpr (by positivity)
    linarith

/-- Local elasticity equivalence across `c` and `mu` and exact unit shift relative to `pPos` and
`proceduralDenialRate` for `avgSpeedToAnswer` in the strictly overloaded regime. -/
theorem localElasticity_avgSpeedToAnswer
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos < 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA)
    (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    let Ec := localElasticity (fun c' ↦ avgSpeedToAnswer lam c' (mu * pPos) (mu * (1 - pPos))
      gamma deltaB deltaS deltaL thetaA thetaS thetaL) c
    let Emu := localElasticity (fun mu' ↦ avgSpeedToAnswer lam c (mu' * pPos) (mu' * (1 - pPos))
      gamma deltaB deltaS deltaL thetaA thetaS thetaL) mu
    let EpPos := localElasticity (fun p' ↦ avgSpeedToAnswer lam c (mu * p') (mu * (1 - p'))
      gamma deltaB deltaS deltaL thetaA thetaS thetaL) pPos
    let Epd := localElasticity (fun c' ↦ proceduralDenialRate lam c' (mu * pPos) gamma deltaB
      thetaA) c
    Ec = Emu ∧ EpPos = Epd ∧ Ec - EpPos = -1 ∧ Ec ≠ EpPos ∧ Ec ≠ Epd := by
  dsimp only
  have hmp : 0 < mu * pPos := mul_pos hmu hpPos
  have hmn : 0 ≤ mu * (1 - pPos) := mul_nonneg hmu.le (sub_nonneg.mpr hpPos1.le)
  have hpd := (proceduralDenialRate_pos_of_strict_overloaded hthetaA hover).ne'
  have hgb := (add_pos hgamma hdeltaB).ne'
  rcases partialDeriv_avgSpeedToAnswer (thetaS := thetaS) (thetaL := thetaL)
    hc hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL hthetaA hover with ⟨_, hc', hmu', hp'⟩
  have hpdc := hasDerivAt_proceduralDenialRate_c hc hmu hpPos hgamma hdeltaB hthetaA hover
  have hasa := avgSpeedToAnswer_of_overloaded (thetaS := thetaS) (thetaL := thetaL)
    hmp hmn hgamma hdeltaB hdeltaS hdeltaL hthetaA hover.le
  rw [totalServiceRate_split_eq''] at hasa
  have h1 : localElasticity (fun c' ↦ avgSpeedToAnswer lam c' (mu * pPos) (mu * (1 - pPos))
        gamma deltaB deltaS deltaL thetaA thetaS thetaL) c =
      localElasticity (fun mu' ↦ avgSpeedToAnswer lam c (mu' * pPos) (mu' * (1 - pPos))
        gamma deltaB deltaS deltaL thetaA thetaS thetaL) mu := by
    rw [HasDerivAt.localElasticity_eq hc', HasDerivAt.localElasticity_eq hmu', hasa]
    field_simp [hc.ne', hmu.ne', hthetaA.ne', hpd, hgb]
  have h2 : localElasticity (fun p' ↦ avgSpeedToAnswer lam c (mu * p') (mu * (1 - p'))
        gamma deltaB deltaS deltaL thetaA thetaS thetaL) pPos =
      localElasticity (fun c' ↦ proceduralDenialRate lam c' (mu * pPos) gamma deltaB
        thetaA) c := by
    rw [HasDerivAt.localElasticity_eq hp', HasDerivAt.localElasticity_eq hpdc, hasa]
    field_simp [hc.ne', hmu.ne', hthetaA.ne', hpd, hgb]
  have h3 : localElasticity (fun c' ↦ avgSpeedToAnswer lam c' (mu * pPos) (mu * (1 - pPos))
        gamma deltaB deltaS deltaL thetaA thetaS thetaL) c -
      localElasticity (fun p' ↦ avgSpeedToAnswer lam c (mu * p') (mu * (1 - p'))
        gamma deltaB deltaS deltaL thetaA thetaS thetaL) pPos = -1 := by
    rw [HasDerivAt.localElasticity_eq hc', HasDerivAt.localElasticity_eq hp', hasa]
    field_simp [hc.ne', hmu.ne', hthetaA.ne', hpd, hgb]; ring
  refine ⟨h1, h2, h3, by linarith, by linarith⟩

/-- Local elasticity equivalence across `c` and `mu` and strict separation from `pPos` for
`redialCongestion` in the strictly overloaded regime. -/
theorem localElasticity_redialCongestion
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos < 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hthetaS : 0 ≤ thetaS) (hthetaL : 0 ≤ thetaL)
    (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    let ecr := redialCongestion lam c (mu * pPos) (mu * (1 - pPos)) gamma deltaB deltaS deltaL
      thetaA thetaS thetaL
    let Ec := localElasticity (fun c' ↦ redialCongestion lam c' (mu * pPos) (mu * (1 - pPos))
      gamma deltaB deltaS deltaL thetaA thetaS thetaL) c
    let Emu := localElasticity (fun mu' ↦ redialCongestion lam c (mu' * pPos) (mu' * (1 - pPos))
      gamma deltaB deltaS deltaL thetaA thetaS thetaL) mu
    let EpPos := localElasticity (fun p' ↦ redialCongestion lam c (mu * p') (mu * (1 - p'))
      gamma deltaB deltaS deltaL thetaA thetaS thetaL) pPos
    Ec = Emu ∧ Ec - EpPos = c * mu / ecr ∧ Ec ≠ EpPos := by
  dsimp only
  have hecr := redialCongestion_pos_of_overloaded hc hmu hpPos hpPos1 hgamma hdeltaB hdeltaS
    hdeltaL hthetaA hthetaS hthetaL hover.le
  have hden := (mul_pos hthetaA (add_pos hgamma hdeltaB)).ne'
  rcases partialDeriv_redialCongestion hc hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL
    hthetaA hover with ⟨_, hc', hmu', hp'⟩
  have h1 : localElasticity (fun c' ↦ redialCongestion lam c' (mu * pPos) (mu * (1 - pPos))
        gamma deltaB deltaS deltaL thetaA thetaS thetaL) c =
      localElasticity (fun mu' ↦ redialCongestion lam c (mu' * pPos) (mu' * (1 - pPos))
        gamma deltaB deltaS deltaL thetaA thetaS thetaL) mu := by
    rw [HasDerivAt.localElasticity_eq hc', HasDerivAt.localElasticity_eq hmu']
    field_simp [hecr.ne', hden]
  have h2 : localElasticity (fun c' ↦ redialCongestion lam c' (mu * pPos) (mu * (1 - pPos))
        gamma deltaB deltaS deltaL thetaA thetaS thetaL) c -
      localElasticity (fun p' ↦ redialCongestion lam c (mu * p') (mu * (1 - p'))
        gamma deltaB deltaS deltaL thetaA thetaS thetaL) pPos =
      c * mu / redialCongestion lam c (mu * pPos) (mu * (1 - pPos)) gamma deltaB deltaS deltaL
        thetaA thetaS thetaL := by
    rw [HasDerivAt.localElasticity_eq hc', HasDerivAt.localElasticity_eq hp']
    field_simp [hecr.ne', hden]; ring
  refine ⟨h1, h2, ?_⟩
  intro heq
  have hpos : 0 < c * mu / redialCongestion lam c (mu * pPos) (mu * (1 - pPos)) gamma deltaB
      deltaS deltaL thetaA thetaS thetaL := div_pos (mul_pos hc hmu) hecr
  linarith

/-- Complete elasticity-equivalence characterization across all six focal steady-state performance
metrics in the strictly overloaded regime: `proceduralDenialRate`, `meanWaitingCallers` (and
`steadyQueue - c`), and `recertCongestion` each have identical elasticities across `c`, `mu`, and
`pPos` (with `recertCongestion` having unit elasticity `1`), whereas `meanWaitingTime`,
`avgSpeedToAnswer`, and `redialCongestion` each have identical elasticities across `c` and `mu`
that are strictly separated from their elasticities with respect to `pPos`. -/
theorem elasticity_equivalences
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos < 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hthetaS : 0 ≤ thetaS) (hthetaL : 0 ≤ thetaL)
    (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    (localElasticity (fun c' ↦ proceduralDenialRate lam c' (mu * pPos) gamma deltaB thetaA) c =
        localElasticity (fun mu' ↦ proceduralDenialRate lam c (mu' * pPos) gamma deltaB thetaA)
          mu ∧
      localElasticity (fun mu' ↦ proceduralDenialRate lam c (mu' * pPos) gamma deltaB thetaA) mu =
        localElasticity (fun p' ↦ proceduralDenialRate lam c (mu * p') gamma deltaB thetaA)
          pPos) ∧
    (localElasticity (fun c' ↦ meanWaitingCallers lam c' (mu * pPos) gamma deltaB thetaA) c =
        localElasticity (fun mu' ↦ meanWaitingCallers lam c (mu' * pPos) gamma deltaB thetaA)
          mu ∧
      localElasticity (fun mu' ↦ meanWaitingCallers lam c (mu' * pPos) gamma deltaB thetaA) mu =
        localElasticity (fun p' ↦ meanWaitingCallers lam c (mu * p') gamma deltaB thetaA) pPos ∧
      localElasticity (fun c' ↦ steadyQueue lam c' (mu * pPos) gamma deltaB thetaA - c') c =
        localElasticity (fun mu' ↦ steadyQueue lam c (mu' * pPos) gamma deltaB thetaA - c) mu ∧
      localElasticity (fun mu' ↦ steadyQueue lam c (mu' * pPos) gamma deltaB thetaA - c) mu =
        localElasticity (fun p' ↦ steadyQueue lam c (mu * p') gamma deltaB thetaA - c) pPos ∧
      localElasticity (fun c' ↦ meanWaitingCallers lam c' (mu * pPos) gamma deltaB thetaA) c =
        localElasticity (fun c' ↦ proceduralDenialRate lam c' (mu * pPos) gamma deltaB thetaA)
          c) ∧
    (localElasticity (fun c' ↦ recertCongestion lam c' (mu * pPos) gamma deltaB) c =
        localElasticity (fun mu' ↦ recertCongestion lam c (mu' * pPos) gamma deltaB) mu ∧
      localElasticity (fun mu' ↦ recertCongestion lam c (mu' * pPos) gamma deltaB) mu =
        localElasticity (fun p' ↦ recertCongestion lam c (mu * p') gamma deltaB) pPos ∧
      localElasticity (fun c' ↦ recertCongestion lam c' (mu * pPos) gamma deltaB) c = 1) ∧
    (localElasticity (fun c' ↦ meanWaitingTime lam c' (mu * pPos) (mu * (1 - pPos))
          gamma deltaB deltaS deltaL thetaA thetaS thetaL) c =
        localElasticity (fun mu' ↦ meanWaitingTime lam c (mu' * pPos) (mu' * (1 - pPos))
          gamma deltaB deltaS deltaL thetaA thetaS thetaL) mu ∧
      localElasticity (fun c' ↦ meanWaitingTime lam c' (mu * pPos) (mu * (1 - pPos))
          gamma deltaB deltaS deltaL thetaA thetaS thetaL) c ≠
        localElasticity (fun p' ↦ meanWaitingTime lam c (mu * p') (mu * (1 - p'))
          gamma deltaB deltaS deltaL thetaA thetaS thetaL) pPos) ∧
    (localElasticity (fun c' ↦ avgSpeedToAnswer lam c' (mu * pPos) (mu * (1 - pPos))
          gamma deltaB deltaS deltaL thetaA thetaS thetaL) c =
        localElasticity (fun mu' ↦ avgSpeedToAnswer lam c (mu' * pPos) (mu' * (1 - pPos))
          gamma deltaB deltaS deltaL thetaA thetaS thetaL) mu ∧
      localElasticity (fun c' ↦ avgSpeedToAnswer lam c' (mu * pPos) (mu * (1 - pPos))
          gamma deltaB deltaS deltaL thetaA thetaS thetaL) c -
        localElasticity (fun p' ↦ avgSpeedToAnswer lam c (mu * p') (mu * (1 - p'))
          gamma deltaB deltaS deltaL thetaA thetaS thetaL) pPos = -1 ∧
      localElasticity (fun c' ↦ avgSpeedToAnswer lam c' (mu * pPos) (mu * (1 - pPos))
          gamma deltaB deltaS deltaL thetaA thetaS thetaL) c ≠
        localElasticity (fun p' ↦ avgSpeedToAnswer lam c (mu * p') (mu * (1 - p'))
          gamma deltaB deltaS deltaL thetaA thetaS thetaL) pPos) ∧
    (localElasticity (fun c' ↦ redialCongestion lam c' (mu * pPos) (mu * (1 - pPos))
          gamma deltaB deltaS deltaL thetaA thetaS thetaL) c =
        localElasticity (fun mu' ↦ redialCongestion lam c (mu' * pPos) (mu' * (1 - pPos))
          gamma deltaB deltaS deltaL thetaA thetaS thetaL) mu ∧
      localElasticity (fun c' ↦ redialCongestion lam c' (mu * pPos) (mu * (1 - pPos))
          gamma deltaB deltaS deltaL thetaA thetaS thetaL) c ≠
        localElasticity (fun p' ↦ redialCongestion lam c (mu * p') (mu * (1 - p'))
          gamma deltaB deltaS deltaL thetaA thetaS thetaL) pPos) := by
  rcases localElasticity_proceduralDenialRate hc hmu hpPos hpPos1 hgamma hdeltaB hthetaA hover
    with ⟨hpd1, hpd2, hpd3⟩
  rcases localElasticity_meanWaitingCallers hc hmu hpPos hpPos1 hgamma hdeltaB hthetaA hover
    with ⟨hmw1, hmw2, hmw3, hsq1, hsq2, hsq3⟩
  rcases localElasticity_recertCongestion hc hmu hpPos hpPos1 hgamma hdeltaB hthetaA hover
    with ⟨hrc1, hrc2, hrc3⟩
  rcases localElasticity_meanWaitingTime hc hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL
    hthetaA hthetaS hthetaL hover with ⟨hw1, _, hwne⟩
  rcases localElasticity_avgSpeedToAnswer (thetaS := thetaS) (thetaL := thetaL)
    hc hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL hthetaA hover with
    ⟨hasa1, _, hasadiff, hasane, _⟩
  rcases localElasticity_redialCongestion hc hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL
    hthetaA hthetaS hthetaL hover with ⟨hecr1, _, hecrne⟩
  exact ⟨⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩,
    ⟨by linarith, by linarith, hrc1⟩,
    ⟨hw1, hwne⟩,
    ⟨hasa1, hasadiff, hasane⟩,
    ⟨hecr1, hecrne⟩⟩

/-! ### Bundled-Lever Staffing-Slope Synergies for Procedural Denials -/

/-- Cross-partial derivative of the marginal staffing slope of `proceduralDenialRate` with respect
to the service rate `mu` in the strictly overloaded regime, quantifying how faster service
(shorter handling time) steepens the per-staff reduction in procedural denials. -/
theorem hasDerivAt_staffingSlope_proceduralDenialRate_mu
    {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hgamma : 0 < gamma)
    (hdeltaB : 0 < deltaB) (hthetaA : 0 < thetaA)
    (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    HasDerivAt
      (fun mu' ↦ deriv (fun c' ↦
        proceduralDenialRate lam c' (mu' * pPos) gamma deltaB thetaA) c)
      (-(gamma * pPos / (gamma + deltaB))) mu := by
  have hmp : 0 < mu * pPos := mul_pos hmu hpPos
  have hgb : 0 < gamma + deltaB := add_pos hgamma hdeltaB
  have hlt := (overloaded_steadyQueue_lt_iff_freshArrival hmp hgamma hdeltaB hthetaA).mp hover
  have hcont : ContinuousAt (fun mu' : ℝ ↦ gamma * c * (mu' * pPos) / (gamma + deltaB)) mu :=
    (continuousAt_const.mul (continuousAt_id.mul continuousAt_const)).div
      continuousAt_const hgb.ne'
  have hev :
      (fun mu' : ℝ ↦ deriv (fun c' ↦
        proceduralDenialRate lam c' (mu' * pPos) gamma deltaB thetaA) c) =ᶠ[𝓝 mu]
      (fun mu' : ℝ ↦ mu' * (-(gamma * pPos / (gamma + deltaB)))) := by
    filter_upwards [Ioi_mem_nhds hmu, (tendsto_order.mp hcont.tendsto).2 lam hlt]
      with mu' hmu' hmult
    have hov' := (overloaded_steadyQueue_lt_iff_freshArrival
      (mul_pos hmu' hpPos) hgamma hdeltaB hthetaA).mpr hmult
    rw [(hasDerivAt_proceduralDenialRate_c hc hmu' hpPos hgamma hdeltaB hthetaA hov').deriv]
    ring
  have hlin : HasDerivAt (fun mu' : ℝ ↦ mu' * -(gamma * pPos / (gamma + deltaB)))
      (-(gamma * pPos / (gamma + deltaB))) mu :=
    ((hasDerivAt_id mu).mul_const (-(gamma * pPos / (gamma + deltaB)))).congr_deriv (by ring)
  exact hlin.congr_of_eventuallyEq hev

/-- Cross-partial derivative of the marginal staffing slope of `proceduralDenialRate` with respect
to the recertification rate `deltaB` in the strictly overloaded regime, quantifying how longer
recertification cycles (smaller `deltaB`) steepen the per-staff denial reduction. -/
theorem hasDerivAt_staffingSlope_proceduralDenialRate_deltaB
    {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hgamma : 0 < gamma)
    (hdeltaB : 0 < deltaB) (hthetaA : 0 < thetaA)
    (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    HasDerivAt
      (fun d ↦ deriv (fun c' ↦
        proceduralDenialRate lam c' (mu * pPos) gamma d thetaA) c)
      (gamma * mu * pPos / (gamma + deltaB) ^ 2) deltaB := by
  have hmp : 0 < mu * pPos := mul_pos hmu hpPos
  have hgb : 0 < gamma + deltaB := add_pos hgamma hdeltaB
  have hlt := (overloaded_steadyQueue_lt_iff_freshArrival hmp hgamma hdeltaB hthetaA).mp hover
  have hcont : ContinuousAt (fun d : ℝ ↦ gamma * c * (mu * pPos) / (gamma + d)) deltaB :=
    continuousAt_const.div (continuousAt_const.add continuousAt_id) hgb.ne'
  have hev :
      (fun d : ℝ ↦ deriv (fun c' ↦
        proceduralDenialRate lam c' (mu * pPos) gamma d thetaA) c) =ᶠ[𝓝 deltaB]
      (fun d : ℝ ↦ -(gamma * mu * pPos) * (gamma + d)⁻¹) := by
    filter_upwards [Ioi_mem_nhds hdeltaB, (tendsto_order.mp hcont.tendsto).2 lam hlt]
      with d hd hdlt
    have hov' := (overloaded_steadyQueue_lt_iff_freshArrival hmp hgamma hd hthetaA).mpr hdlt
    rw [(hasDerivAt_proceduralDenialRate_c hc hmu hpPos hgamma hd hthetaA hov').deriv]
    ring
  have hden : HasDerivAt (fun d : ℝ ↦ gamma + d) 1 deltaB :=
    (hasDerivAt_id deltaB).const_add gamma
  have hclosed : HasDerivAt (fun d : ℝ ↦ -(gamma * mu * pPos) * (gamma + d)⁻¹)
      (gamma * mu * pPos / (gamma + deltaB) ^ 2) deltaB :=
    ((hden.inv hgb.ne').const_mul (-(gamma * mu * pPos))).congr_deriv (by ring)
  exact hclosed.congr_of_eventuallyEq hev

/-- Bundled staffing-efficiency characterization for `proceduralDenialRate` in the strictly
overloaded regime: procedural denials decrease linearly in staffing with negative marginal slope
`-(gamma * mu * pPos / (gamma + deltaB))`, and this marginal staffing slope becomes strictly more
negative when service rate `mu` increases (cross-partial `< 0`) or when recertification hazard
`deltaB` decreases (cross-partial `> 0`). -/
theorem bundled_staffing_efficiency_proceduralDenialRate
    {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hgamma : 0 < gamma)
    (hdeltaB : 0 < deltaB) (hthetaA : 0 < thetaA)
    (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    let slope (mu' d : ℝ) :=
      deriv (fun c' ↦ proceduralDenialRate lam c' (mu' * pPos) gamma d thetaA) c
    slope mu deltaB = -(gamma * mu * pPos / (gamma + deltaB)) ∧
      slope mu deltaB < 0 ∧
      deriv (fun mu' ↦ slope mu' deltaB) mu = -(gamma * pPos / (gamma + deltaB)) ∧
      deriv (fun mu' ↦ slope mu' deltaB) mu < 0 ∧
      deriv (fun d ↦ slope mu d) deltaB = gamma * mu * pPos / (gamma + deltaB) ^ 2 ∧
      0 < deriv (fun d ↦ slope mu d) deltaB := by
  dsimp only
  have hc' := (hasDerivAt_proceduralDenialRate_c hc hmu hpPos hgamma hdeltaB hthetaA hover).deriv
  have hmu' := (hasDerivAt_staffingSlope_proceduralDenialRate_mu
    hc hmu hpPos hgamma hdeltaB hthetaA hover).deriv
  have hd' := (hasDerivAt_staffingSlope_proceduralDenialRate_deltaB
    hc hmu hpPos hgamma hdeltaB hthetaA hover).deriv
  refine ⟨hc', ?_, hmu', ?_, hd', ?_⟩
  · rw [hc']; exact neg_lt_zero.mpr (by positivity)
  · rw [hmu']; exact neg_lt_zero.mpr (by positivity)
  · rw [hd']; positivity

/-- Finite-change synergy between staffing and service rate: if `0 < mu₁ < mu₂` and the system
remains strictly overloaded at `mu₂`, then `mu₁` is also strictly overloaded and the marginal
staffing slope of `proceduralDenialRate` at `mu₂` is strictly more negative than at `mu₁`. -/
theorem staffingSlope_proceduralDenialRate_lt_of_mu_lt
    {lam c mu₁ mu₂ pPos gamma deltaB thetaA : ℝ}
    (hc : 0 < c) (hmu₁ : 0 < mu₁) (hlt : mu₁ < mu₂) (hpPos : 0 < pPos)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hthetaA : 0 < thetaA)
    (hover₂ : c < steadyQueue lam c (mu₂ * pPos) gamma deltaB thetaA) :
    c < steadyQueue lam c (mu₁ * pPos) gamma deltaB thetaA ∧
      deriv (fun c' ↦ proceduralDenialRate lam c' (mu₂ * pPos) gamma deltaB thetaA) c <
        deriv (fun c' ↦ proceduralDenialRate lam c' (mu₁ * pPos) gamma deltaB thetaA) c ∧
      deriv (fun c' ↦ proceduralDenialRate lam c' (mu₁ * pPos) gamma deltaB thetaA) c < 0 := by
  have hmu₂ : 0 < mu₂ := hmu₁.trans hlt
  have hgb : 0 < gamma + deltaB := add_pos hgamma hdeltaB
  have hlt₂ := (overloaded_steadyQueue_lt_iff_freshArrival (mul_pos hmu₂ hpPos) hgamma hdeltaB
    hthetaA).mp hover₂
  have hcap_lt : gamma * c * (mu₁ * pPos) / (gamma + deltaB) <
      gamma * c * (mu₂ * pPos) / (gamma + deltaB) := by
    rw [div_lt_div_iff_of_pos_right hgb]
    nlinarith [mul_pos (mul_pos hgamma hc) hpPos]
  have hover₁ : c < steadyQueue lam c (mu₁ * pPos) gamma deltaB thetaA :=
    (overloaded_steadyQueue_lt_iff_freshArrival (mul_pos hmu₁ hpPos) hgamma hdeltaB
      hthetaA).mpr (hcap_lt.trans hlt₂)
  rw [(hasDerivAt_proceduralDenialRate_c hc hmu₁ hpPos hgamma hdeltaB hthetaA hover₁).deriv,
    (hasDerivAt_proceduralDenialRate_c hc hmu₂ hpPos hgamma hdeltaB hthetaA hover₂).deriv]
  refine ⟨hover₁, ?_, neg_lt_zero.mpr (by positivity)⟩
  have hfac : 0 < gamma * pPos / (gamma + deltaB) := by positivity
  nlinarith [mul_lt_mul_of_pos_right hlt hfac,
    show gamma * mu₁ * pPos / (gamma + deltaB) = mu₁ * (gamma * pPos / (gamma + deltaB)) by ring,
    show gamma * mu₂ * pPos / (gamma + deltaB) = mu₂ * (gamma * pPos / (gamma + deltaB)) by ring]

/-- Finite-change synergy between staffing and recertification cycle length: if
`0 < deltaB₁ < deltaB₂` and the system remains strictly overloaded at the longer recertification
cycle `deltaB₁`, then `deltaB₂` is also strictly overloaded and the marginal staffing slope of
`proceduralDenialRate` at `deltaB₁` is strictly more negative than at `deltaB₂`. -/
theorem staffingSlope_proceduralDenialRate_lt_of_deltaB_lt
    {lam c mu pPos gamma deltaB₁ deltaB₂ thetaA : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hgamma : 0 < gamma)
    (hdeltaB₁ : 0 < deltaB₁) (hlt : deltaB₁ < deltaB₂) (hthetaA : 0 < thetaA)
    (hover₁ : c < steadyQueue lam c (mu * pPos) gamma deltaB₁ thetaA) :
    c < steadyQueue lam c (mu * pPos) gamma deltaB₂ thetaA ∧
      deriv (fun c' ↦ proceduralDenialRate lam c' (mu * pPos) gamma deltaB₁ thetaA) c <
        deriv (fun c' ↦ proceduralDenialRate lam c' (mu * pPos) gamma deltaB₂ thetaA) c ∧
      deriv (fun c' ↦ proceduralDenialRate lam c' (mu * pPos) gamma deltaB₂ thetaA) c < 0 := by
  have hdeltaB₂ : 0 < deltaB₂ := hdeltaB₁.trans hlt
  have hmp : 0 < mu * pPos := mul_pos hmu hpPos
  have hlt₁ := (overloaded_steadyQueue_lt_iff_freshArrival hmp hgamma hdeltaB₁ hthetaA).mp hover₁
  have hcap_lt : gamma * c * (mu * pPos) / (gamma + deltaB₂) <
      gamma * c * (mu * pPos) / (gamma + deltaB₁) :=
    div_lt_div_of_pos_left (by positivity) (add_pos hgamma hdeltaB₁) (by linarith)
  have hover₂ : c < steadyQueue lam c (mu * pPos) gamma deltaB₂ thetaA :=
    (overloaded_steadyQueue_lt_iff_freshArrival hmp hgamma hdeltaB₂ hthetaA).mpr
      (hcap_lt.trans hlt₁)
  rw [(hasDerivAt_proceduralDenialRate_c hc hmu hpPos hgamma hdeltaB₁ hthetaA hover₁).deriv,
    (hasDerivAt_proceduralDenialRate_c hc hmu hpPos hgamma hdeltaB₂ hthetaA hover₂).deriv]
  refine ⟨hover₂, ?_, neg_lt_zero.mpr (by positivity)⟩
  have hdiv : gamma * mu * pPos / (gamma + deltaB₂) < gamma * mu * pPos / (gamma + deltaB₁) :=
    div_lt_div_of_pos_left (by positivity) (add_pos hgamma hdeltaB₁) (by linarith)
  linarith

/-! ### Calibrated Missouri DSS SNAP Call Center #2 Non-Vacuity and Regime Separation -/

/-- Joint non-vacuity witness on the calibrated Missouri DSS SNAP Call Center #2 parameters
(`c = 52`, `mu = 540 / 21.9`, `pPos = 1 / 2`, `lam = 623.3`, `deltaB = gamma = 1 / 128.5`,
`deltaS = 3`, `deltaL = 1 / 9`, `thetaA = 4`, `thetaS = 3`, `thetaL = 3`), verifying strict
overload, strict positivity of all six focal performance metrics, `utilization = 1`, and
`1 < impliedUtilization`. -/
theorem missouri_dss_callCenter2_overloaded_witness :
    let c : ℕ := 52
    let mu : ℝ := 540 / (219 / 10)
    let pPos : ℝ := 1 / 2
    let lam : ℝ := 6233 / 10
    let deltaB : ℝ := 1 / (257 / 2)
    let gamma : ℝ := 1 / (257 / 2)
    let deltaS : ℝ := 3
    let deltaL : ℝ := 1 / 9
    let thetaA : ℝ := 4
    let thetaS : ℝ := 3
    let thetaL : ℝ := 3
    0 < c ∧ 0 < mu ∧ 0 < pPos ∧ pPos < 1 ∧ 0 < lam ∧
      0 < gamma ∧ 0 < deltaB ∧ 0 < deltaS ∧ 0 < deltaL ∧
      0 < thetaA ∧ 0 < thetaS ∧ 0 < thetaL ∧
      (c : ℝ) < steadyQueue lam (c : ℝ) (mu * pPos) gamma deltaB thetaA ∧
      0 < proceduralDenialRate lam (c : ℝ) (mu * pPos) gamma deltaB thetaA ∧
      0 < meanWaitingCallers lam (c : ℝ) (mu * pPos) gamma deltaB thetaA ∧
      0 < meanWaitingTime lam (c : ℝ) (mu * pPos) (mu * (1 - pPos)) gamma deltaB deltaS deltaL
            thetaA thetaS thetaL ∧
      0 < avgSpeedToAnswer lam (c : ℝ) (mu * pPos) (mu * (1 - pPos)) gamma deltaB deltaS deltaL
            thetaA thetaS thetaL ∧
      0 < redialCongestion lam (c : ℝ) (mu * pPos) (mu * (1 - pPos)) gamma deltaB deltaS deltaL
            thetaA thetaS thetaL ∧
      0 < recertCongestion lam (c : ℝ) (mu * pPos) gamma deltaB ∧
      utilization lam (c : ℝ) (mu * pPos) (mu * (1 - pPos)) gamma deltaB deltaS deltaL
            thetaA thetaS thetaL = 1 ∧
      1 < impliedUtilization lam (c : ℝ) (mu * pPos) (mu * (1 - pPos)) gamma deltaB deltaS deltaL
            thetaA thetaS thetaL := by
  dsimp only
  have hov : ((52 : ℕ) : ℝ) <
      steadyQueue (6233 / 10) ((52 : ℕ) : ℝ) (540 / (219 / 10) * (1 / 2))
        (1 / (257 / 2)) (1 / (257 / 2)) 4 := by
    rw [overloaded_steadyQueue_lt_iff_freshArrival] <;> norm_num
  rcases overloaded_focal_metrics_pos (lam := 6233 / 10) (c := ((52 : ℕ) : ℝ))
    (mu := 540 / (219 / 10)) (pPos := 1 / 2) (gamma := 1 / (257 / 2)) (deltaB := 1 / (257 / 2))
    (deltaS := 3) (deltaL := 1 / 9) (thetaA := 4) (thetaS := 3) (thetaL := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hov with
    ⟨hpd, hmwc, hmwt, hasa, hecr, hecb⟩
  rcases overloaded_impliedUtilization_gt_one (lam := 6233 / 10) (c := ((52 : ℕ) : ℝ))
    (mu := 540 / (219 / 10)) (pPos := 1 / 2) (gamma := 1 / (257 / 2)) (deltaB := 1 / (257 / 2))
    (deltaS := 3) (deltaL := 1 / 9) (thetaA := 4) (thetaS := 3) (thetaL := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hov with ⟨hu, hiu⟩
  exact ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hov, hpd, hmwc, hmwt, hasa,
    hecr, hecb, hu, hiu⟩

/-- Expanded-staffing Missouri DSS SNAP Call Center #2 witness (`c = 200`, exceeding the `c ≥ 194`
target benchmark), verifying transition into the strictly underloaded regime with
`steadyQueue < 200`, zero procedural denials and waiting time, and `utilization < 1`. -/
theorem missouri_dss_callCenter2_underloaded_witness :
    let c : ℕ := 200
    let mu : ℝ := 540 / (219 / 10)
    let pPos : ℝ := 1 / 2
    let lam : ℝ := 6233 / 10
    let deltaB : ℝ := 1 / (257 / 2)
    let gamma : ℝ := 1 / (257 / 2)
    let deltaS : ℝ := 3
    let deltaL : ℝ := 1 / 9
    let thetaA : ℝ := 4
    let thetaS : ℝ := 3
    let thetaL : ℝ := 3
    steadyQueue lam (c : ℝ) (mu * pPos) gamma deltaB thetaA < (c : ℝ) ∧
      proceduralDenialRate lam (c : ℝ) (mu * pPos) gamma deltaB thetaA = 0 ∧
      meanWaitingCallers lam (c : ℝ) (mu * pPos) gamma deltaB thetaA = 0 ∧
      meanWaitingTime lam (c : ℝ) (mu * pPos) (mu * (1 - pPos)) gamma deltaB deltaS deltaL
        thetaA thetaS thetaL = 0 ∧
      avgSpeedToAnswer lam (c : ℝ) (mu * pPos) (mu * (1 - pPos)) gamma deltaB deltaS deltaL
        thetaA thetaS thetaL = 0 ∧
      utilization lam (c : ℝ) (mu * pPos) (mu * (1 - pPos)) gamma deltaB deltaS deltaL
        thetaA thetaS thetaL < 1 := by
  dsimp only
  exact underloaded_focal_metrics_and_utilization (lam := 6233 / 10) (c := ((200 : ℕ) : ℝ))
    (mu := 540 / (219 / 10)) (pPos := 1 / 2) (gamma := 1 / (257 / 2)) (deltaB := 1 / (257 / 2))
    (deltaS := 3) (deltaL := 1 / 9) (thetaA := 4) (thetaS := 3) (thetaL := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Both strict sign regimes (`> 0` and `< 0`) of the partial derivatives of `redialCongestion`
with respect to staffing `c` and service rate `mu` are inhabited by strictly overloaded call
centers with positive integer staffing (`c = 52` on Missouri DSS Call Center #2 operational
parameters under abandonment splits `(4, 3, 3)` and `(1, 4, 5)`). -/
theorem exists_overloaded_ecr_increasing_and_decreasing_witnesses :
    (∃ (c : ℕ) (lam mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ),
      0 < c ∧ 0 < lam ∧ 0 < mu ∧ 0 < pPos ∧ pPos < 1 ∧
      0 < gamma ∧ 0 < deltaB ∧ 0 < deltaS ∧ 0 < deltaL ∧
      0 < thetaA ∧ 0 < thetaS ∧ 0 < thetaL ∧
      (c : ℝ) < steadyQueue lam (c : ℝ) (mu * pPos) gamma deltaB thetaA ∧
      0 < deriv (fun c' ↦ redialCongestion lam c' (mu * pPos) (mu * (1 - pPos))
            gamma deltaB deltaS deltaL thetaA thetaS thetaL) (c : ℝ) ∧
      0 < deriv (fun mu' ↦ redialCongestion lam (c : ℝ) (mu' * pPos) (mu' * (1 - pPos))
            gamma deltaB deltaS deltaL thetaA thetaS thetaL) mu) ∧
    (∃ (c : ℕ) (lam mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ),
      0 < c ∧ 0 < lam ∧ 0 < mu ∧ 0 < pPos ∧ pPos < 1 ∧
      0 < gamma ∧ 0 < deltaB ∧ 0 < deltaS ∧ 0 < deltaL ∧
      0 < thetaA ∧ 0 < thetaS ∧ 0 < thetaL ∧
      (c : ℝ) < steadyQueue lam (c : ℝ) (mu * pPos) gamma deltaB thetaA ∧
      deriv (fun c' ↦ redialCongestion lam c' (mu * pPos) (mu * (1 - pPos))
            gamma deltaB deltaS deltaL thetaA thetaS thetaL) (c : ℝ) < 0 ∧
      deriv (fun mu' ↦ redialCongestion lam (c : ℝ) (mu' * pPos) (mu' * (1 - pPos))
            gamma deltaB deltaS deltaL thetaA thetaS thetaL) mu < 0) := by
  constructor
  · refine ⟨52, 6233 / 10, 540 / (219 / 10), 1 / 2, 1 / (257 / 2), 1 / (257 / 2), 3, 1 / 9,
      4, 3, 3, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    have hov : ((52 : ℕ) : ℝ) <
        steadyQueue (6233 / 10) ((52 : ℕ) : ℝ) (540 / (219 / 10) * (1 / 2))
          (1 / (257 / 2)) (1 / (257 / 2)) 4 := by
      rw [overloaded_steadyQueue_lt_iff_freshArrival] <;> norm_num
    have hdc := (hasDerivAt_redialCongestion_c (lam := 6233 / 10) (c := ((52 : ℕ) : ℝ))
      (mu := 540 / (219 / 10)) (pPos := 1 / 2) (gamma := 1 / (257 / 2)) (deltaB := 1 / (257 / 2))
      (deltaS := 3) (deltaL := 1 / 9) (thetaA := 4) (thetaS := 3) (thetaL := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hov).deriv
    have hdmu := (hasDerivAt_redialCongestion_mu (lam := 6233 / 10) (c := ((52 : ℕ) : ℝ))
      (mu := 540 / (219 / 10)) (pPos := 1 / 2) (gamma := 1 / (257 / 2)) (deltaB := 1 / (257 / 2))
      (deltaS := 3) (deltaL := 1 / 9) (thetaA := 4) (thetaS := 3) (thetaL := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hov).deriv
    exact ⟨hov, by rw [hdc]; norm_num, by rw [hdmu]; norm_num⟩
  · refine ⟨52, 6233 / 10, 540 / (219 / 10), 1 / 2, 1 / (257 / 2), 1 / (257 / 2), 3, 1 / 9,
      1, 4, 5, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    have hov : ((52 : ℕ) : ℝ) <
        steadyQueue (6233 / 10) ((52 : ℕ) : ℝ) (540 / (219 / 10) * (1 / 2))
          (1 / (257 / 2)) (1 / (257 / 2)) 1 := by
      rw [overloaded_steadyQueue_lt_iff_freshArrival] <;> norm_num
    have hdc := (hasDerivAt_redialCongestion_c (lam := 6233 / 10) (c := ((52 : ℕ) : ℝ))
      (mu := 540 / (219 / 10)) (pPos := 1 / 2) (gamma := 1 / (257 / 2)) (deltaB := 1 / (257 / 2))
      (deltaS := 3) (deltaL := 1 / 9) (thetaA := 1) (thetaS := 4) (thetaL := 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hov).deriv
    have hdmu := (hasDerivAt_redialCongestion_mu (lam := 6233 / 10) (c := ((52 : ℕ) : ℝ))
      (mu := 540 / (219 / 10)) (pPos := 1 / 2) (gamma := 1 / (257 / 2)) (deltaB := 1 / (257 / 2))
      (deltaS := 3) (deltaL := 1 / 9) (thetaA := 1) (thetaS := 4) (thetaL := 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hov).deriv
    exact ⟨hov, by rw [hdc]; norm_num, by rw [hdmu]; norm_num⟩

end Papers.arxiv_2605_15165
