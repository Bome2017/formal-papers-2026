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

public import Mathlib.Algebra.Group.Prod
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Steady-State Equilibrium, Overloaded Regime, and Performance Metrics for the SNAP Fluid Model

This module formalizes the deterministic fluid vector field, general steady-state equilibrium
existence and uniqueness, transient and steady-state total and effective arrival rates, the
overloaded regime characterization, the observable parameter-matching equations, utilization
metrics, and the closed-form performance metric representations in terms of the procedural denial
rate from:

* Andrew Daw, Chloe Pache, and Angela Zhou, *Due Process on Hold: A Queueing Framework for
  Improving Access in SNAP*, `arXiv:2605.15165v1` (`for-EAAMO.tex`).

## Source Correspondence

* Aggregate rates and four-station fluid ODE vector field (`qDef`, `rlDef`, lines 548–554 and
  641–685): `totalServiceRate`, `totalAbandonRate`, `snapFluidField`.
* General steady-state equilibrium formulas and uniqueness (lines 718–767): `steadyQueue`,
  `steadyEnrolled`, `steadyShortOrbit`, `steadyLongOrbit`, `snapFluidField_eq_zero_iff_steadyState`,
  `steadyState_nonneg`, plus underloaded and overloaded simplifications.
* Transient and steady-state total and effective arrival rates (lines 769–792):
  `totalArrivalRateAt`, `steadyTotalArrivalRate`, `effectiveArrivalRateAt`,
  `steadyEffectiveArrivalRate`.
* Overloaded equilibrium characterization (`overCor`, `eqn-steady-state-simplified`, lines
  819–836): `overloaded_steadyQueue_iff_freshArrival`,
  `overloaded_steadyQueue_lt_iff_freshArrival`, `overloaded_steadyQueue_iff_totalArrival`,
  `overloaded_steadyQueue_lt_iff_totalArrival`, `overloaded_regime_characterization`.
* Observable parameter-matching system and steady-state performance and utilization metrics (lines
  875–1003, 1072): `proceduralDenialRate`, `meanWaitingCallers`, `meanWaitingTime`,
  `avgSpeedToAnswer`, `abandonmentFraction`, `redialCongestion`, `recertCongestion`,
  `utilization`, `impliedUtilization`, `overloaded_parameter_matching_system`,
  `overloaded_utilization_eq_one_and_impliedUtilization_ge_one`.
* Overloaded arrival-rate identities and expressions in terms of procedural denials (`rateLemma`,
  lines 1810–1949): `overloaded_arrival_rates`, `proceduralDenialRate_of_overloaded`,
  `overloaded_metrics_in_terms_of_pd`.

All results are proved unconditionally under standard Lean axioms.

Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2605_15165

/-! ### Aggregate Service and Abandonment Rates and Fluid Vector Field -/

/-- Aggregate per-server call completion rate combining successful enrollments and unsuccessful
calls that require calling back. -/
def totalServiceRate (muPos muNeg : ℝ) : ℝ := muPos + muNeg

/-- Function-level unfolding equation for `totalServiceRate`. -/
theorem totalServiceRate_def : totalServiceRate = fun muPos muNeg ↦ muPos + muNeg := by rfl

/-- Pointwise evaluation of `totalServiceRate`. -/
@[simp, grind =]
theorem totalServiceRate_apply (muPos muNeg : ℝ) :
    totalServiceRate muPos muNeg = muPos + muNeg := by rfl

/-- Aggregate individual abandonment rate of waiting callers across permanent abandonment,
short-orbit redial, and long-orbit redial paths. -/
def totalAbandonRate (thetaA thetaS thetaL : ℝ) : ℝ := thetaA + thetaS + thetaL

/-- Function-level unfolding equation for `totalAbandonRate`. -/
theorem totalAbandonRate_def :
    totalAbandonRate = fun thetaA thetaS thetaL ↦ thetaA + thetaS + thetaL := by rfl

/-- Pointwise evaluation of `totalAbandonRate`. -/
@[simp, grind =]
theorem totalAbandonRate_apply (thetaA thetaS thetaL : ℝ) :
    totalAbandonRate thetaA thetaS thetaL = thetaA + thetaS + thetaL := by rfl

/-- Autonomous deterministic fluid drift vector field on `(q, b, r_S, r_L) ∈ ℝ × ℝ × ℝ × ℝ` for
the four-station SNAP call center queueing network. -/
noncomputable def snapFluidField
    (lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ)
    (x : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (lam + deltaB * x.2.1 + deltaS * x.2.2.1 + deltaL * x.2.2.2
      - (thetaA + thetaS + thetaL) * max (x.1 - c) 0 - (muPos + muNeg) * min x.1 c,
    muPos * min x.1 c - (deltaB + gamma) * x.2.1,
    thetaS * max (x.1 - c) 0 - deltaS * x.2.2.1,
    muNeg * min x.1 c + thetaL * max (x.1 - c) 0 - deltaL * x.2.2.2)

/-- Function-level unfolding equation for `snapFluidField`. -/
theorem snapFluidField_def :
    snapFluidField =
      fun lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL x ↦
        (lam + deltaB * x.2.1 + deltaS * x.2.2.1 + deltaL * x.2.2.2
            - (thetaA + thetaS + thetaL) * max (x.1 - c) 0 - (muPos + muNeg) * min x.1 c,
          muPos * min x.1 c - (deltaB + gamma) * x.2.1,
          thetaS * max (x.1 - c) 0 - deltaS * x.2.2.1,
          muNeg * min x.1 c + thetaL * max (x.1 - c) 0 - deltaL * x.2.2.2) := by rfl

/-- Pointwise evaluation of `snapFluidField` on a four-station state tuple `(q, b, rS, rL)`. -/
@[simp, grind =]
theorem snapFluidField_apply
    (lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL q b rS rL : ℝ) :
    snapFluidField lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL
        (q, b, rS, rL) =
      (lam + deltaB * b + deltaS * rS + deltaL * rL
          - (thetaA + thetaS + thetaL) * max (q - c) 0 - (muPos + muNeg) * min q c,
        muPos * min q c - (deltaB + gamma) * b,
        thetaS * max (q - c) 0 - deltaS * rS,
        muNeg * min q c + thetaL * max (q - c) 0 - deltaL * rL) := by rfl

/-- Queue-station drift component of `snapFluidField`. -/
@[simp, grind =]
theorem snapFluidField_fst
    (lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ)
    (x : ℝ × ℝ × ℝ × ℝ) :
    (snapFluidField lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL x).1 =
      lam + deltaB * x.2.1 + deltaS * x.2.2.1 + deltaL * x.2.2.2
        - (thetaA + thetaS + thetaL) * max (x.1 - c) 0 - (muPos + muNeg) * min x.1 c := by rfl

/-- Enrolled-beneficiary drift component of `snapFluidField`. -/
@[simp, grind =]
theorem snapFluidField_snd_fst
    (lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ)
    (x : ℝ × ℝ × ℝ × ℝ) :
    (snapFluidField lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL x).2.1 =
      muPos * min x.1 c - (deltaB + gamma) * x.2.1 := by rfl

/-- Short-redial orbit drift component of `snapFluidField`. -/
@[simp, grind =]
theorem snapFluidField_snd_snd_fst
    (lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ)
    (x : ℝ × ℝ × ℝ × ℝ) :
    (snapFluidField lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL x).2.2.1 =
      thetaS * max (x.1 - c) 0 - deltaS * x.2.2.1 := by rfl

/-- Long-redial orbit drift component of `snapFluidField`. -/
@[simp, grind =]
theorem snapFluidField_snd_snd_snd
    (lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ)
    (x : ℝ × ℝ × ℝ × ℝ) :
    (snapFluidField lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL x).2.2.2 =
      muNeg * min x.1 c + thetaL * max (x.1 - c) 0 - deltaL * x.2.2.2 := by rfl

/-- Componentwise zero-drift characterization of `snapFluidField` at `(q, b, rS, rL)`. -/
theorem snapFluidField_eq_zero_iff
    (lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL q b rS rL : ℝ) :
    snapFluidField lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL
        (q, b, rS, rL) = 0 ↔
      lam + deltaB * b + deltaS * rS + deltaL * rL
          - (thetaA + thetaS + thetaL) * max (q - c) 0 - (muPos + muNeg) * min q c = 0 ∧
        muPos * min q c - (deltaB + gamma) * b = 0 ∧
        thetaS * max (q - c) 0 - deltaS * rS = 0 ∧
        muNeg * min q c + thetaL * max (q - c) 0 - deltaL * rL = 0 := by
  simp [Prod.ext_iff]

/-! ### General Steady-State Equilibrium Expressions and Uniqueness -/

/-- Equilibrium fluid queue content combining active and waiting callers across underloaded and
overloaded regimes. -/
noncomputable def steadyQueue (lam c muPos gamma deltaB thetaA : ℝ) : ℝ :=
  min c ((1 + deltaB / gamma) * (lam / muPos)) +
    (1 / thetaA) * max (lam - gamma * c * muPos / (gamma + deltaB)) 0

/-- Function-level unfolding equation for `steadyQueue`. -/
theorem steadyQueue_def :
    steadyQueue = fun lam c muPos gamma deltaB thetaA ↦
      min c ((1 + deltaB / gamma) * (lam / muPos)) +
        (1 / thetaA) * max (lam - gamma * c * muPos / (gamma + deltaB)) 0 := by rfl

/-- Pointwise evaluation of `steadyQueue`. -/
@[simp, grind =]
theorem steadyQueue_apply (lam c muPos gamma deltaB thetaA : ℝ) :
    steadyQueue lam c muPos gamma deltaB thetaA =
      min c ((1 + deltaB / gamma) * (lam / muPos)) +
        (1 / thetaA) * max (lam - gamma * c * muPos / (gamma + deltaB)) 0 := by rfl

/-- Equilibrium fluid pool of currently enrolled benefit recipients. -/
noncomputable def steadyEnrolled (lam c muPos gamma deltaB : ℝ) : ℝ :=
  min (lam / gamma) (c * muPos / (gamma + deltaB))

/-- Function-level unfolding equation for `steadyEnrolled`. -/
theorem steadyEnrolled_def :
    steadyEnrolled = fun lam c muPos gamma deltaB ↦
      min (lam / gamma) (c * muPos / (gamma + deltaB)) := by rfl

/-- Pointwise evaluation of `steadyEnrolled`. -/
@[simp, grind =]
theorem steadyEnrolled_apply (lam c muPos gamma deltaB : ℝ) :
    steadyEnrolled lam c muPos gamma deltaB =
      min (lam / gamma) (c * muPos / (gamma + deltaB)) := by rfl

/-- Equilibrium fluid content of the short-timeframe redial orbit. -/
noncomputable def steadyShortOrbit (lam c muPos gamma deltaB deltaS thetaA thetaS : ℝ) : ℝ :=
  (thetaS / (deltaS * thetaA)) * max (lam - gamma * c * muPos / (gamma + deltaB)) 0

/-- Function-level unfolding equation for `steadyShortOrbit`. -/
theorem steadyShortOrbit_def :
    steadyShortOrbit = fun lam c muPos gamma deltaB deltaS thetaA thetaS ↦
      (thetaS / (deltaS * thetaA)) * max (lam - gamma * c * muPos / (gamma + deltaB)) 0 := by rfl

/-- Pointwise evaluation of `steadyShortOrbit`. -/
@[simp, grind =]
theorem steadyShortOrbit_apply (lam c muPos gamma deltaB deltaS thetaA thetaS : ℝ) :
    steadyShortOrbit lam c muPos gamma deltaB deltaS thetaA thetaS =
      (thetaS / (deltaS * thetaA)) * max (lam - gamma * c * muPos / (gamma + deltaB)) 0 := by rfl

/-- Equilibrium fluid content of the long-timeframe redial and unsuccessful-call orbit. -/
noncomputable def steadyLongOrbit
    (lam c muPos muNeg gamma deltaB deltaL thetaA thetaL : ℝ) : ℝ :=
  min (c * muNeg / deltaL) ((1 + deltaB / gamma) * (lam * muNeg / (deltaL * muPos))) +
    (thetaL / (deltaL * thetaA)) * max (lam - gamma * c * muPos / (gamma + deltaB)) 0

/-- Function-level unfolding equation for `steadyLongOrbit`. -/
theorem steadyLongOrbit_def :
    steadyLongOrbit = fun lam c muPos muNeg gamma deltaB deltaL thetaA thetaL ↦
      min (c * muNeg / deltaL) ((1 + deltaB / gamma) * (lam * muNeg / (deltaL * muPos))) +
        (thetaL / (deltaL * thetaA)) * max (lam - gamma * c * muPos / (gamma + deltaB)) 0 := by rfl

/-- Pointwise evaluation of `steadyLongOrbit`. -/
@[simp, grind =]
theorem steadyLongOrbit_apply (lam c muPos muNeg gamma deltaB deltaL thetaA thetaL : ℝ) :
    steadyLongOrbit lam c muPos muNeg gamma deltaB deltaL thetaA thetaL =
      min (c * muNeg / deltaL) ((1 + deltaB / gamma) * (lam * muNeg / (deltaL * muPos))) +
        (thetaL / (deltaL * thetaA)) * max (lam - gamma * c * muPos / (gamma + deltaB)) 0 := by rfl

private theorem underload_queue_le_iff {lam c muPos gamma deltaB : ℝ}
    (hmuPos : 0 < muPos) (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) :
    (1 + deltaB / gamma) * (lam / muPos) ≤ c ↔
      lam ≤ gamma * c * muPos / (gamma + deltaB) := by
  have hgb : 0 < gamma + deltaB := add_pos hgamma hdeltaB
  have hgm : 0 < gamma * muPos := mul_pos hgamma hmuPos
  have hrew : (1 + deltaB / gamma) * (lam / muPos) = (gamma + deltaB) * lam / (gamma * muPos) := by
    field_simp [hgamma.ne', hmuPos.ne']
  rw [hrew, div_le_iff₀ hgm, le_div_iff₀ hgb]
  constructor <;> intro h <;> linarith [
    show (gamma + deltaB) * lam = lam * (gamma + deltaB) by ring,
    show c * (gamma * muPos) = gamma * c * muPos by ring]

private theorem overload_queue_le_iff {lam c muPos gamma deltaB : ℝ}
    (hmuPos : 0 < muPos) (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) :
    c ≤ (1 + deltaB / gamma) * (lam / muPos) ↔
      gamma * c * muPos / (gamma + deltaB) ≤ lam := by
  have hgb : 0 < gamma + deltaB := add_pos hgamma hdeltaB
  have hgm : 0 < gamma * muPos := mul_pos hgamma hmuPos
  have hrew : (1 + deltaB / gamma) * (lam / muPos) = (gamma + deltaB) * lam / (gamma * muPos) := by
    field_simp [hgamma.ne', hmuPos.ne']
  rw [hrew, le_div_iff₀ hgm, div_le_iff₀ hgb]
  constructor <;> intro h <;> linarith [
    show (gamma + deltaB) * lam = lam * (gamma + deltaB) by ring,
    show c * (gamma * muPos) = gamma * c * muPos by ring]

/-- Underloaded simplification of `steadyQueue` when fresh arrivals do not exceed effective
enrollment capacity. -/
theorem steadyQueue_of_underloaded {lam c muPos gamma deltaB thetaA : ℝ}
    (hmuPos : 0 < muPos) (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB)
    (hunder : lam ≤ gamma * c * muPos / (gamma + deltaB)) :
    steadyQueue lam c muPos gamma deltaB thetaA = (1 + deltaB / gamma) * (lam / muPos) := by
  have hle := (underload_queue_le_iff hmuPos hgamma hdeltaB).mpr hunder
  simp [steadyQueue_apply, min_eq_right hle, max_eq_right (sub_nonpos.mpr hunder)]

/-- Underloaded simplification of `steadyEnrolled` when fresh arrivals do not exceed effective
enrollment capacity. -/
theorem steadyEnrolled_of_underloaded {lam c muPos gamma deltaB : ℝ}
    (hgamma : 0 < gamma) (hunder : lam ≤ gamma * c * muPos / (gamma + deltaB)) :
    steadyEnrolled lam c muPos gamma deltaB = lam / gamma := by
  have hle : lam / gamma ≤ c * muPos / (gamma + deltaB) := by
    rw [div_le_iff₀ hgamma]
    linarith [show c * muPos / (gamma + deltaB) * gamma = gamma * c * muPos / (gamma + deltaB)
      by ring]
  simp [steadyEnrolled_apply, min_eq_left hle]

/-- Underloaded simplification of `steadyShortOrbit` when fresh arrivals do not exceed effective
enrollment capacity. -/
theorem steadyShortOrbit_of_underloaded {lam c muPos gamma deltaB deltaS thetaA thetaS : ℝ}
    (hunder : lam ≤ gamma * c * muPos / (gamma + deltaB)) :
    steadyShortOrbit lam c muPos gamma deltaB deltaS thetaA thetaS = 0 := by
  simp [steadyShortOrbit_apply, max_eq_right (sub_nonpos.mpr hunder)]

/-- Underloaded simplification of `steadyLongOrbit` when fresh arrivals do not exceed effective
enrollment capacity. -/
theorem steadyLongOrbit_of_underloaded {lam c muPos muNeg gamma deltaB deltaL thetaA thetaL : ℝ}
    (hmuPos : 0 < muPos) (hmuNeg : 0 ≤ muNeg) (hgamma : 0 < gamma)
    (hdeltaB : 0 < deltaB) (hdeltaL : 0 < deltaL)
    (hunder : lam ≤ gamma * c * muPos / (gamma + deltaB)) :
    steadyLongOrbit lam c muPos muNeg gamma deltaB deltaL thetaA thetaL =
      (1 + deltaB / gamma) * (lam * muNeg / (deltaL * muPos)) := by
  have hq := (underload_queue_le_iff hmuPos hgamma hdeltaB).mpr hunder
  have hle : (1 + deltaB / gamma) * (lam * muNeg / (deltaL * muPos)) ≤ c * muNeg / deltaL := by
    have hm := mul_le_mul_of_nonneg_right hq (div_nonneg hmuNeg hdeltaL.le)
    calc (1 + deltaB / gamma) * (lam * muNeg / (deltaL * muPos))
        = (1 + deltaB / gamma) * (lam / muPos) * (muNeg / deltaL) := by ring
      _ ≤ c * (muNeg / deltaL) := hm
      _ = c * muNeg / deltaL := by ring
  simp [steadyLongOrbit_apply, min_eq_right hle, max_eq_right (sub_nonpos.mpr hunder)]

/-- Overloaded simplification of `steadyQueue` when fresh arrivals meet or exceed effective
enrollment capacity. -/
theorem steadyQueue_of_freshArrival_ge {lam c muPos gamma deltaB thetaA : ℝ}
    (hmuPos : 0 < muPos) (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB)
    (hover : gamma * c * muPos / (gamma + deltaB) ≤ lam) :
    steadyQueue lam c muPos gamma deltaB thetaA =
      (1 / thetaA) * (lam - gamma * c * muPos / (gamma + deltaB)) + c := by
  have hle := (overload_queue_le_iff hmuPos hgamma hdeltaB).mpr hover
  rw [steadyQueue_apply, min_eq_left hle, max_eq_left (sub_nonneg.mpr hover)]
  ring

/-- Overloaded simplification of `steadyEnrolled` when fresh arrivals meet or exceed effective
enrollment capacity. -/
theorem steadyEnrolled_of_freshArrival_ge {lam c muPos gamma deltaB : ℝ}
    (hgamma : 0 < gamma) (hover : gamma * c * muPos / (gamma + deltaB) ≤ lam) :
    steadyEnrolled lam c muPos gamma deltaB = c * muPos / (gamma + deltaB) := by
  have hle : c * muPos / (gamma + deltaB) ≤ lam / gamma := by
    rw [le_div_iff₀ hgamma]
    linarith [show c * muPos / (gamma + deltaB) * gamma = gamma * c * muPos / (gamma + deltaB)
      by ring]
  simp [steadyEnrolled_apply, min_eq_right hle]

/-- Overloaded simplification of `steadyShortOrbit` when fresh arrivals meet or exceed effective
enrollment capacity. -/
theorem steadyShortOrbit_of_freshArrival_ge {lam c muPos gamma deltaB deltaS thetaA thetaS : ℝ}
    (hover : gamma * c * muPos / (gamma + deltaB) ≤ lam) :
    steadyShortOrbit lam c muPos gamma deltaB deltaS thetaA thetaS =
      (thetaS / (thetaA * deltaS)) * (lam - gamma * c * muPos / (gamma + deltaB)) := by
  rw [steadyShortOrbit_apply, max_eq_left (sub_nonneg.mpr hover)]
  ring

/-- Overloaded simplification of `steadyLongOrbit` when fresh arrivals meet or exceed effective
enrollment capacity. -/
theorem steadyLongOrbit_of_freshArrival_ge {lam c muPos muNeg gamma deltaB deltaL thetaA thetaL : ℝ}
    (hmuPos : 0 < muPos) (hmuNeg : 0 ≤ muNeg) (hgamma : 0 < gamma)
    (hdeltaB : 0 < deltaB) (hdeltaL : 0 < deltaL)
    (hover : gamma * c * muPos / (gamma + deltaB) ≤ lam) :
    steadyLongOrbit lam c muPos muNeg gamma deltaB deltaL thetaA thetaL =
      c * muNeg / deltaL +
        (thetaL / (deltaL * thetaA)) * (lam - gamma * c * muPos / (gamma + deltaB)) := by
  have hq := (overload_queue_le_iff hmuPos hgamma hdeltaB).mpr hover
  have hle : c * muNeg / deltaL ≤ (1 + deltaB / gamma) * (lam * muNeg / (deltaL * muPos)) := by
    have hm := mul_le_mul_of_nonneg_right hq (div_nonneg hmuNeg hdeltaL.le)
    calc c * muNeg / deltaL = c * (muNeg / deltaL) := by ring
      _ ≤ (1 + deltaB / gamma) * (lam / muPos) * (muNeg / deltaL) := hm
      _ = (1 + deltaB / gamma) * (lam * muNeg / (deltaL * muPos)) := by ring
  rw [steadyLongOrbit_apply, min_eq_left hle, max_eq_left (sub_nonneg.mpr hover)]

/-- Nonnegativity of all four steady-state fluid equilibrium components under nonnegative arrival,
capacity, and abandonment parameters and positive service and orbit rates. -/
theorem steadyState_nonneg {lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hlam : 0 ≤ lam) (hc : 0 ≤ c) (hmuPos : 0 < muPos) (hmuNeg : 0 ≤ muNeg)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS)
    (hdeltaL : 0 < deltaL) (hthetaA : 0 < thetaA) (hthetaS : 0 ≤ thetaS)
    (hthetaL : 0 ≤ thetaL) :
    0 ≤ steadyQueue lam c muPos gamma deltaB thetaA ∧
      0 ≤ steadyEnrolled lam c muPos gamma deltaB ∧
      0 ≤ steadyShortOrbit lam c muPos gamma deltaB deltaS thetaA thetaS ∧
      0 ≤ steadyLongOrbit lam c muPos muNeg gamma deltaB deltaL thetaA thetaL := by
  refine ⟨by rw [steadyQueue_apply]; positivity, by rw [steadyEnrolled_apply]; positivity,
    by rw [steadyShortOrbit_apply]; positivity, by rw [steadyLongOrbit_apply]; positivity⟩

/-- Existence and uniqueness of the steady-state equilibrium of `snapFluidField`: a state
`(q, b, rS, rL)` has zero fluid drift if and only if its four components equal `steadyQueue`,
`steadyEnrolled`, `steadyShortOrbit`, and `steadyLongOrbit`. -/
theorem snapFluidField_eq_zero_iff_steadyState
    {lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL q b rS rL : ℝ}
    (hmuPos : 0 < muPos) (hmuNeg : 0 ≤ muNeg) (hgamma : 0 < gamma)
    (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) :
    snapFluidField lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL
        (q, b, rS, rL) = 0 ↔
      q = steadyQueue lam c muPos gamma deltaB thetaA ∧
        b = steadyEnrolled lam c muPos gamma deltaB ∧
        rS = steadyShortOrbit lam c muPos gamma deltaB deltaS thetaA thetaS ∧
        rL = steadyLongOrbit lam c muPos muNeg gamma deltaB deltaL thetaA thetaL := by
  have hgb : 0 < gamma + deltaB := add_pos hgamma hdeltaB
  rw [snapFluidField_eq_zero_iff]
  constructor
  · rintro ⟨hq0, hb0, hrS0, hrL0⟩
    have hb_eq : b = muPos * min q c / (gamma + deltaB) := by
      rw [eq_div_iff hgb.ne']; linarith
    have hrS_eq : rS = thetaS * max (q - c) 0 / deltaS := by
      rw [eq_div_iff hdeltaS.ne']; linarith
    have hrL_eq : rL = (muNeg * min q c + thetaL * max (q - c) 0) / deltaL := by
      rw [eq_div_iff hdeltaL.ne']; linarith
    have hbal :
        gamma * muPos / (gamma + deltaB) * min q c + thetaA * max (q - c) 0 = lam := by
      have hsub := hq0
      rw [hb_eq, hrS_eq, hrL_eq] at hsub
      have h1 : deltaS * (thetaS * max (q - c) 0 / deltaS) = thetaS * max (q - c) 0 := by
        field_simp [hdeltaS.ne']
      have h2 : deltaL * ((muNeg * min q c + thetaL * max (q - c) 0) / deltaL) =
          muNeg * min q c + thetaL * max (q - c) 0 := by
        field_simp [hdeltaL.ne']
      have h3 : deltaB * (muPos * min q c / (gamma + deltaB)) - muPos * min q c =
          -(gamma * muPos / (gamma + deltaB) * min q c) := by
        field_simp [hgb.ne']; ring
      linarith
    rcases le_total q c with hqc | hcq
    · have hmin : min q c = q := min_eq_left hqc
      have hmax : max (q - c) 0 = 0 := max_eq_right (sub_nonpos.mpr hqc)
      rw [hmin] at hbal hb_eq hrL_eq
      rw [hmax] at hbal hrS_eq hrL_eq
      have hq_val : q = (1 + deltaB / gamma) * (lam / muPos) := by
        have hbal' : gamma * muPos * q = lam * (gamma + deltaB) := by
          have := congrArg (· * (gamma + deltaB)) hbal
          field_simp [hgb.ne'] at this
          linarith
        field_simp [hgamma.ne', hmuPos.ne']; linarith
      have hunder : lam ≤ gamma * c * muPos / (gamma + deltaB) :=
        (underload_queue_le_iff hmuPos hgamma hdeltaB).mp (hq_val ▸ hqc)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [steadyQueue_of_underloaded hmuPos hgamma hdeltaB hunder, hq_val]
      · rw [steadyEnrolled_of_underloaded hgamma hunder, hb_eq, hq_val]
        field_simp [hgamma.ne', hmuPos.ne', hgb.ne']
      · rw [steadyShortOrbit_of_underloaded hunder, hrS_eq]; ring
      · rw [steadyLongOrbit_of_underloaded hmuPos hmuNeg hgamma hdeltaB hdeltaL hunder,
          hrL_eq, hq_val]
        field_simp [hgamma.ne', hmuPos.ne', hdeltaL.ne']; ring
    · have hmin : min q c = c := min_eq_right hcq
      have hmax : max (q - c) 0 = q - c := max_eq_left (sub_nonneg.mpr hcq)
      rw [hmin] at hbal hb_eq hrL_eq
      rw [hmax] at hbal hrS_eq hrL_eq
      have hover : gamma * c * muPos / (gamma + deltaB) ≤ lam := by
        have hnonneg : 0 ≤ thetaA * (q - c) := mul_nonneg hthetaA.le (sub_nonneg.mpr hcq)
        linarith [show gamma * muPos / (gamma + deltaB) * c = gamma * c * muPos / (gamma + deltaB)
          by ring]
      have hqmc : q - c = (1 / thetaA) * (lam - gamma * c * muPos / (gamma + deltaB)) := by
        rw [one_div_mul_eq_div, eq_div_iff hthetaA.ne']
        linarith [show gamma * muPos / (gamma + deltaB) * c = gamma * c * muPos / (gamma + deltaB)
          by ring]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [steadyQueue_of_freshArrival_ge hmuPos hgamma hdeltaB hover]; linarith
      · rw [steadyEnrolled_of_freshArrival_ge hgamma hover, hb_eq]; ring
      · rw [steadyShortOrbit_of_freshArrival_ge hover, hrS_eq, hqmc]
        field_simp [hthetaA.ne', hdeltaS.ne']
      · rw [steadyLongOrbit_of_freshArrival_ge hmuPos hmuNeg hgamma hdeltaB hdeltaL hover,
          hrL_eq, hqmc]
        field_simp [hthetaA.ne', hdeltaL.ne']
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rcases le_total lam (gamma * c * muPos / (gamma + deltaB)) with hunder | hover
    · have hq := steadyQueue_of_underloaded (thetaA := thetaA) hmuPos hgamma hdeltaB hunder
      have hb := steadyEnrolled_of_underloaded hgamma hunder
      have hrS := steadyShortOrbit_of_underloaded (deltaS := deltaS) (thetaA := thetaA)
        (thetaS := thetaS) hunder
      have hrL := steadyLongOrbit_of_underloaded (thetaA := thetaA) (thetaL := thetaL)
        hmuPos hmuNeg hgamma hdeltaB hdeltaL hunder
      have hle := (underload_queue_le_iff hmuPos hgamma hdeltaB).mpr hunder
      rw [hq, hb, hrS, hrL, min_eq_left hle, max_eq_right (sub_nonpos.mpr hle)]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [hgamma.ne', hmuPos.ne', hdeltaL.ne'] <;> ring
    · have hq := steadyQueue_of_freshArrival_ge (thetaA := thetaA) hmuPos hgamma hdeltaB hover
      have hb := steadyEnrolled_of_freshArrival_ge hgamma hover
      have hrS := steadyShortOrbit_of_freshArrival_ge (deltaS := deltaS) (thetaA := thetaA)
        (thetaS := thetaS) hover
      have hrL := steadyLongOrbit_of_freshArrival_ge (thetaA := thetaA) (thetaL := thetaL)
        hmuPos hmuNeg hgamma hdeltaB hdeltaL hover
      have hdiff : 0 ≤ (1 / thetaA) * (lam - gamma * c * muPos / (gamma + deltaB)) :=
        mul_nonneg (one_div_nonneg.mpr hthetaA.le) (sub_nonneg.mpr hover)
      have hcq : c ≤ (1 / thetaA) * (lam - gamma * c * muPos / (gamma + deltaB)) + c := by linarith
      rw [hq, hb, hrS, hrL, min_eq_right hcq, max_eq_left (sub_nonneg.mpr hcq)]
      refine ⟨?_, ?_, ?_, ?_⟩
      · field_simp [hgb.ne', hthetaA.ne', hdeltaS.ne', hdeltaL.ne']; ring
      · field_simp [hgb.ne']; ring
      · field_simp [hthetaA.ne', hdeltaS.ne']; ring
      · field_simp [hthetaA.ne', hdeltaL.ne']; ring

/-- Direct confirmation that `snapFluidField` vanishes at the steady-state equilibrium point. -/
theorem snapFluidField_steadyState_eq_zero
    {lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hmuPos : 0 < muPos) (hmuNeg : 0 ≤ muNeg) (hgamma : 0 < gamma)
    (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) :
    snapFluidField lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL
      (steadyQueue lam c muPos gamma deltaB thetaA,
        steadyEnrolled lam c muPos gamma deltaB,
        steadyShortOrbit lam c muPos gamma deltaB deltaS thetaA thetaS,
        steadyLongOrbit lam c muPos muNeg gamma deltaB deltaL thetaA thetaL) = 0 :=
  (snapFluidField_eq_zero_iff_steadyState hmuPos hmuNeg hgamma hdeltaB hdeltaS hdeltaL hthetaA).mpr
    ⟨rfl, rfl, rfl, rfl⟩

/-! ### Transient and Steady-State Total and Effective Arrival Rates -/

/-- Instantaneous total fluid arrival rate combining fresh exogenous callers, recertifying
beneficiaries, and returning short- and long-orbit callers. -/
def totalArrivalRateAt (lam deltaB deltaS deltaL b rS rL : ℝ) : ℝ :=
  lam + deltaB * b + deltaS * rS + deltaL * rL

/-- Function-level unfolding equation for `totalArrivalRateAt`. -/
theorem totalArrivalRateAt_def :
    totalArrivalRateAt = fun lam deltaB deltaS deltaL b rS rL ↦
      lam + deltaB * b + deltaS * rS + deltaL * rL := by rfl

/-- Pointwise evaluation of `totalArrivalRateAt`. -/
@[simp, grind =]
theorem totalArrivalRateAt_apply (lam deltaB deltaS deltaL b rS rL : ℝ) :
    totalArrivalRateAt lam deltaB deltaS deltaL b rS rL =
      lam + deltaB * b + deltaS * rS + deltaL * rL := by rfl

/-- Steady-state total fluid arrival rate evaluated at the equilibrium enrolled and orbit
populations. -/
noncomputable def steadyTotalArrivalRate
    (lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ) : ℝ :=
  totalArrivalRateAt lam deltaB deltaS deltaL
    (steadyEnrolled lam c muPos gamma deltaB)
    (steadyShortOrbit lam c muPos gamma deltaB deltaS thetaA thetaS)
    (steadyLongOrbit lam c muPos muNeg gamma deltaB deltaL thetaA thetaL)

/-- Function-level unfolding equation for `steadyTotalArrivalRate`. -/
theorem steadyTotalArrivalRate_def :
    steadyTotalArrivalRate =
      fun lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL ↦
        totalArrivalRateAt lam deltaB deltaS deltaL
          (steadyEnrolled lam c muPos gamma deltaB)
          (steadyShortOrbit lam c muPos gamma deltaB deltaS thetaA thetaS)
          (steadyLongOrbit lam c muPos muNeg gamma deltaB deltaL thetaA thetaL) := by rfl

/-- Pointwise evaluation of `steadyTotalArrivalRate`. -/
@[simp, grind =]
theorem steadyTotalArrivalRate_apply
    (lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ) :
    steadyTotalArrivalRate lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL =
      lam + deltaB * steadyEnrolled lam c muPos gamma deltaB +
        deltaS * steadyShortOrbit lam c muPos gamma deltaB deltaS thetaA thetaS +
        deltaL * steadyLongOrbit lam c muPos muNeg gamma deltaB deltaL thetaA thetaL := by rfl

/-- Instantaneous effective fluid arrival rate equal to total arrivals minus callers abandoning
from the queue prior to service. -/
noncomputable def effectiveArrivalRateAt
    (lam c deltaB deltaS deltaL thetaA thetaS thetaL q b rS rL : ℝ) : ℝ :=
  totalArrivalRateAt lam deltaB deltaS deltaL b rS rL -
    totalAbandonRate thetaA thetaS thetaL * max (q - c) 0

/-- Function-level unfolding equation for `effectiveArrivalRateAt`. -/
theorem effectiveArrivalRateAt_def :
    effectiveArrivalRateAt =
      fun lam c deltaB deltaS deltaL thetaA thetaS thetaL q b rS rL ↦
        totalArrivalRateAt lam deltaB deltaS deltaL b rS rL -
          totalAbandonRate thetaA thetaS thetaL * max (q - c) 0 := by rfl

/-- Pointwise evaluation of `effectiveArrivalRateAt`. -/
@[simp, grind =]
theorem effectiveArrivalRateAt_apply
    (lam c deltaB deltaS deltaL thetaA thetaS thetaL q b rS rL : ℝ) :
    effectiveArrivalRateAt lam c deltaB deltaS deltaL thetaA thetaS thetaL q b rS rL =
      lam + deltaB * b + deltaS * rS + deltaL * rL -
        (thetaA + thetaS + thetaL) * max (q - c) 0 := by rfl

/-- Steady-state effective fluid arrival rate evaluated at the four-station equilibrium. -/
noncomputable def steadyEffectiveArrivalRate
    (lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ) : ℝ :=
  effectiveArrivalRateAt lam c deltaB deltaS deltaL thetaA thetaS thetaL
    (steadyQueue lam c muPos gamma deltaB thetaA)
    (steadyEnrolled lam c muPos gamma deltaB)
    (steadyShortOrbit lam c muPos gamma deltaB deltaS thetaA thetaS)
    (steadyLongOrbit lam c muPos muNeg gamma deltaB deltaL thetaA thetaL)

/-- Function-level unfolding equation for `steadyEffectiveArrivalRate`. -/
theorem steadyEffectiveArrivalRate_def :
    steadyEffectiveArrivalRate =
      fun lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL ↦
        effectiveArrivalRateAt lam c deltaB deltaS deltaL thetaA thetaS thetaL
          (steadyQueue lam c muPos gamma deltaB thetaA)
          (steadyEnrolled lam c muPos gamma deltaB)
          (steadyShortOrbit lam c muPos gamma deltaB deltaS thetaA thetaS)
          (steadyLongOrbit lam c muPos muNeg gamma deltaB deltaL thetaA thetaL) := by rfl

/-- Pointwise evaluation of `steadyEffectiveArrivalRate` in terms of `steadyTotalArrivalRate` and
equilibrium queue abandonment. -/
@[simp, grind =]
theorem steadyEffectiveArrivalRate_apply
    (lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ) :
    steadyEffectiveArrivalRate lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL =
      steadyTotalArrivalRate lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL -
        totalAbandonRate thetaA thetaS thetaL *
          max (steadyQueue lam c muPos gamma deltaB thetaA - c) 0 := by rfl

/-- General steady-state flow conservation expressing `steadyTotalArrivalRate` as completed
service throughput plus queue abandonments. -/
theorem steadyTotalArrivalRate_eq_service_add_abandon
    {lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hmuPos : 0 < muPos) (hmuNeg : 0 ≤ muNeg) (hgamma : 0 < gamma)
    (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) :
    steadyTotalArrivalRate lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL =
      totalServiceRate muPos muNeg * min (steadyQueue lam c muPos gamma deltaB thetaA) c +
        totalAbandonRate thetaA thetaS thetaL *
          max (steadyQueue lam c muPos gamma deltaB thetaA - c) 0 := by
  have hzero := snapFluidField_steadyState_eq_zero
    (lam := lam) (c := c) (thetaS := thetaS) (thetaL := thetaL)
    hmuPos hmuNeg hgamma hdeltaB hdeltaS hdeltaL hthetaA
  have hq0 : (snapFluidField lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL
      (steadyQueue lam c muPos gamma deltaB thetaA,
        steadyEnrolled lam c muPos gamma deltaB,
        steadyShortOrbit lam c muPos gamma deltaB deltaS thetaA thetaS,
        steadyLongOrbit lam c muPos muNeg gamma deltaB deltaL thetaA thetaL)).1 = 0 := by
    rw [hzero]; rfl
  simp only [snapFluidField_fst, steadyTotalArrivalRate_apply, totalServiceRate_apply,
    totalAbandonRate_apply] at hq0 ⊢
  linarith

/-- General steady-state throughput identity equating `steadyEffectiveArrivalRate` to aggregate
service completions. -/
theorem steadyEffectiveArrivalRate_eq_service
    {lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hmuPos : 0 < muPos) (hmuNeg : 0 ≤ muNeg) (hgamma : 0 < gamma)
    (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) :
    steadyEffectiveArrivalRate lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL =
      totalServiceRate muPos muNeg * min (steadyQueue lam c muPos gamma deltaB thetaA) c := by
  rw [steadyEffectiveArrivalRate_apply,
    steadyTotalArrivalRate_eq_service_add_abandon hmuPos hmuNeg hgamma hdeltaB hdeltaS hdeltaL
      hthetaA]
  ring

/-! ### Overloaded Equilibrium Regime Characterization -/

/-- The equilibrium fluid queue is overloaded (`c ≤ steadyQueue`) if and only if the fresh arrival
rate meets or exceeds effective enrollment capacity `gamma * c * muPos / (gamma + deltaB)`. -/
theorem overloaded_steadyQueue_iff_freshArrival {lam c muPos gamma deltaB thetaA : ℝ}
    (hmuPos : 0 < muPos) (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hthetaA : 0 < thetaA) :
    c ≤ steadyQueue lam c muPos gamma deltaB thetaA ↔
      gamma * c * muPos / (gamma + deltaB) ≤ lam := by
  constructor
  · intro hcq
    by_contra hlt
    push Not at hlt
    have hq := steadyQueue_of_underloaded (thetaA := thetaA) hmuPos hgamma hdeltaB hlt.le
    have hstrict : (1 + deltaB / gamma) * (lam / muPos) < c := by
      by_contra hge
      push Not at hge
      linarith [(overload_queue_le_iff hmuPos hgamma hdeltaB).mp hge]
    linarith
  · intro hover
    rw [steadyQueue_of_freshArrival_ge hmuPos hgamma hdeltaB hover]
    linarith [mul_nonneg (one_div_nonneg.mpr hthetaA.le) (sub_nonneg.mpr hover)]

/-- Strict overload characterization: `c < steadyQueue` if and only if the fresh arrival rate
strictly exceeds effective enrollment capacity `gamma * c * muPos / (gamma + deltaB)`. -/
theorem overloaded_steadyQueue_lt_iff_freshArrival {lam c muPos gamma deltaB thetaA : ℝ}
    (hmuPos : 0 < muPos) (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hthetaA : 0 < thetaA) :
    c < steadyQueue lam c muPos gamma deltaB thetaA ↔
      gamma * c * muPos / (gamma + deltaB) < lam := by
  constructor
  · intro hlt
    by_contra hle
    push Not at hle
    have hq := steadyQueue_of_underloaded (thetaA := thetaA) hmuPos hgamma hdeltaB hle
    linarith [(underload_queue_le_iff hmuPos hgamma hdeltaB).mpr hle]
  · intro hlt
    rw [steadyQueue_of_freshArrival_ge hmuPos hgamma hdeltaB hlt.le]
    linarith [mul_pos (one_div_pos.mpr hthetaA) (sub_pos.mpr hlt)]

/-- The equilibrium fluid queue is overloaded (`c ≤ steadyQueue`) if and only if the steady-state
total arrival rate meets or exceeds maximum service capacity `c * totalServiceRate muPos muNeg`. -/
theorem overloaded_steadyQueue_iff_totalArrival
    {lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hmuPos : 0 < muPos) (hmuNeg : 0 ≤ muNeg) (hgamma : 0 < gamma)
    (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hthetaS : 0 ≤ thetaS) (hthetaL : 0 ≤ thetaL) :
    c ≤ steadyQueue lam c muPos gamma deltaB thetaA ↔
      c * totalServiceRate muPos muNeg ≤
        steadyTotalArrivalRate lam c muPos muNeg gamma deltaB deltaS deltaL
          thetaA thetaS thetaL := by
  rw [steadyTotalArrivalRate_eq_service_add_abandon hmuPos hmuNeg hgamma hdeltaB hdeltaS hdeltaL
    hthetaA]
  have hmu : 0 < totalServiceRate muPos muNeg := by rw [totalServiceRate_apply]; linarith
  have htheta : 0 ≤ totalAbandonRate thetaA thetaS thetaL := by
    rw [totalAbandonRate_apply]; linarith
  constructor
  · intro hcq
    rw [min_eq_right hcq, max_eq_left (sub_nonneg.mpr hcq)]
    linarith [mul_nonneg htheta (sub_nonneg.mpr hcq)]
  · intro hcap
    by_contra hlt
    push Not at hlt
    rw [min_eq_left hlt.le, max_eq_right (sub_nonpos.mpr hlt.le)] at hcap
    nlinarith

/-- Strict total-arrival overload characterization: `c < steadyQueue` if and only if the
steady-state total arrival rate strictly exceeds maximum service capacity. -/
theorem overloaded_steadyQueue_lt_iff_totalArrival
    {lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hmuPos : 0 < muPos) (hmuNeg : 0 ≤ muNeg) (hgamma : 0 < gamma)
    (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hthetaS : 0 ≤ thetaS) (hthetaL : 0 ≤ thetaL) :
    c < steadyQueue lam c muPos gamma deltaB thetaA ↔
      c * totalServiceRate muPos muNeg <
        steadyTotalArrivalRate lam c muPos muNeg gamma deltaB deltaS deltaL
          thetaA thetaS thetaL := by
  rw [steadyTotalArrivalRate_eq_service_add_abandon hmuPos hmuNeg hgamma hdeltaB hdeltaS hdeltaL
    hthetaA]
  have hmu : 0 < totalServiceRate muPos muNeg := by rw [totalServiceRate_apply]; linarith
  have htheta : 0 < totalAbandonRate thetaA thetaS thetaL := by
    rw [totalAbandonRate_apply]; linarith
  constructor
  · intro hlt
    rw [min_eq_right hlt.le, max_eq_left (sub_nonneg.mpr hlt.le)]
    linarith [mul_pos htheta (sub_pos.mpr hlt)]
  · intro hcap
    by_contra hle
    push Not at hle
    rw [min_eq_left hle, max_eq_right (sub_nonpos.mpr hle)] at hcap
    nlinarith

/-- Overloaded simplification of `steadyQueue` directly from `c ≤ steadyQueue`. -/
theorem steadyQueue_of_overloaded {lam c muPos gamma deltaB thetaA : ℝ}
    (hmuPos : 0 < muPos) (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hthetaA : 0 < thetaA)
    (hover : c ≤ steadyQueue lam c muPos gamma deltaB thetaA) :
    steadyQueue lam c muPos gamma deltaB thetaA =
      (1 / thetaA) * (lam - gamma * c * muPos / (gamma + deltaB)) + c :=
  steadyQueue_of_freshArrival_ge hmuPos hgamma hdeltaB
    ((overloaded_steadyQueue_iff_freshArrival hmuPos hgamma hdeltaB hthetaA).mp hover)

/-- Overloaded simplification of `steadyEnrolled` directly from `c ≤ steadyQueue`. -/
theorem steadyEnrolled_of_overloaded {lam c muPos gamma deltaB thetaA : ℝ}
    (hmuPos : 0 < muPos) (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hthetaA : 0 < thetaA)
    (hover : c ≤ steadyQueue lam c muPos gamma deltaB thetaA) :
    steadyEnrolled lam c muPos gamma deltaB = c * muPos / (gamma + deltaB) :=
  steadyEnrolled_of_freshArrival_ge hgamma
    ((overloaded_steadyQueue_iff_freshArrival hmuPos hgamma hdeltaB hthetaA).mp hover)

/-- Overloaded simplification of `steadyShortOrbit` directly from `c ≤ steadyQueue`. -/
theorem steadyShortOrbit_of_overloaded {lam c muPos gamma deltaB deltaS thetaA thetaS : ℝ}
    (hmuPos : 0 < muPos) (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hthetaA : 0 < thetaA)
    (hover : c ≤ steadyQueue lam c muPos gamma deltaB thetaA) :
    steadyShortOrbit lam c muPos gamma deltaB deltaS thetaA thetaS =
      (thetaS / (thetaA * deltaS)) * (lam - gamma * c * muPos / (gamma + deltaB)) :=
  steadyShortOrbit_of_freshArrival_ge
    ((overloaded_steadyQueue_iff_freshArrival hmuPos hgamma hdeltaB hthetaA).mp hover)

/-- Overloaded simplification of `steadyLongOrbit` directly from `c ≤ steadyQueue`. -/
theorem steadyLongOrbit_of_overloaded {lam c muPos muNeg gamma deltaB deltaL thetaA thetaL : ℝ}
    (hmuPos : 0 < muPos) (hmuNeg : 0 ≤ muNeg) (hgamma : 0 < gamma)
    (hdeltaB : 0 < deltaB) (hdeltaL : 0 < deltaL) (hthetaA : 0 < thetaA)
    (hover : c ≤ steadyQueue lam c muPos gamma deltaB thetaA) :
    steadyLongOrbit lam c muPos muNeg gamma deltaB deltaL thetaA thetaL =
      c * muNeg / deltaL +
        (thetaL / (deltaL * thetaA)) * (lam - gamma * c * muPos / (gamma + deltaB)) :=
  steadyLongOrbit_of_freshArrival_ge hmuPos hmuNeg hgamma hdeltaB hdeltaL
    ((overloaded_steadyQueue_iff_freshArrival hmuPos hgamma hdeltaB hthetaA).mp hover)

/-- Complete characterization of the overloaded steady-state regime: equivalence of
`c ≤ steadyQueue`, fresh-arrival overload, and total-arrival overload, together with the closed-form
overloaded steady-state expressions for all four stations. -/
theorem overloaded_regime_characterization
    {lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hmuPos : 0 < muPos) (hmuNeg : 0 ≤ muNeg) (hgamma : 0 < gamma)
    (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hthetaS : 0 ≤ thetaS) (hthetaL : 0 ≤ thetaL) :
    (c ≤ steadyQueue lam c muPos gamma deltaB thetaA ↔
        gamma * c * muPos / (gamma + deltaB) ≤ lam) ∧
      (c ≤ steadyQueue lam c muPos gamma deltaB thetaA ↔
        c * totalServiceRate muPos muNeg ≤
          steadyTotalArrivalRate lam c muPos muNeg gamma deltaB deltaS deltaL
            thetaA thetaS thetaL) ∧
      (c ≤ steadyQueue lam c muPos gamma deltaB thetaA →
        steadyQueue lam c muPos gamma deltaB thetaA =
            (1 / thetaA) * (lam - gamma * c * muPos / (gamma + deltaB)) + c ∧
          steadyEnrolled lam c muPos gamma deltaB = c * muPos / (gamma + deltaB) ∧
          steadyShortOrbit lam c muPos gamma deltaB deltaS thetaA thetaS =
            (thetaS / (thetaA * deltaS)) * (lam - gamma * c * muPos / (gamma + deltaB)) ∧
          steadyLongOrbit lam c muPos muNeg gamma deltaB deltaL thetaA thetaL =
            c * muNeg / deltaL +
              (thetaL / (deltaL * thetaA)) * (lam - gamma * c * muPos / (gamma + deltaB))) := by
  refine ⟨overloaded_steadyQueue_iff_freshArrival hmuPos hgamma hdeltaB hthetaA,
    overloaded_steadyQueue_iff_totalArrival hmuPos hmuNeg hgamma hdeltaB hdeltaS hdeltaL
      hthetaA hthetaS hthetaL, fun hover ↦ ?_⟩
  exact ⟨steadyQueue_of_overloaded hmuPos hgamma hdeltaB hthetaA hover,
    steadyEnrolled_of_overloaded hmuPos hgamma hdeltaB hthetaA hover,
    steadyShortOrbit_of_overloaded hmuPos hgamma hdeltaB hthetaA hover,
    steadyLongOrbit_of_overloaded hmuPos hmuNeg hgamma hdeltaB hdeltaL hthetaA hover⟩

/-! ### Observable Parameter-Matching Equations, Performance Metrics, and Utilization -/

/-- Steady-state procedural denial rate (permanent queue-abandonment flow). -/
noncomputable def proceduralDenialRate (lam c muPos gamma deltaB thetaA : ℝ) : ℝ :=
  thetaA * max (steadyQueue lam c muPos gamma deltaB thetaA - c) 0

/-- Function-level unfolding equation for `proceduralDenialRate`. -/
theorem proceduralDenialRate_def :
    proceduralDenialRate = fun lam c muPos gamma deltaB thetaA ↦
      thetaA * max (steadyQueue lam c muPos gamma deltaB thetaA - c) 0 := by rfl

/-- Pointwise evaluation of `proceduralDenialRate`. -/
@[simp, grind =]
theorem proceduralDenialRate_apply (lam c muPos gamma deltaB thetaA : ℝ) :
    proceduralDenialRate lam c muPos gamma deltaB thetaA =
      thetaA * max (steadyQueue lam c muPos gamma deltaB thetaA - c) 0 := by rfl

/-- Steady-state mean number of callers waiting in queue prior to reaching an agent. -/
noncomputable def meanWaitingCallers (lam c muPos gamma deltaB thetaA : ℝ) : ℝ :=
  max (steadyQueue lam c muPos gamma deltaB thetaA - c) 0

/-- Function-level unfolding equation for `meanWaitingCallers`. -/
theorem meanWaitingCallers_def :
    meanWaitingCallers = fun lam c muPos gamma deltaB thetaA ↦
      max (steadyQueue lam c muPos gamma deltaB thetaA - c) 0 := by rfl

/-- Pointwise evaluation of `meanWaitingCallers`. -/
@[simp, grind =]
theorem meanWaitingCallers_apply (lam c muPos gamma deltaB thetaA : ℝ) :
    meanWaitingCallers lam c muPos gamma deltaB thetaA =
      max (steadyQueue lam c muPos gamma deltaB thetaA - c) 0 := by rfl

/-- Steady-state mean waiting time across all arriving callers (including those who abandon). -/
noncomputable def meanWaitingTime
    (lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ) : ℝ :=
  meanWaitingCallers lam c muPos gamma deltaB thetaA /
    steadyTotalArrivalRate lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL

/-- Function-level unfolding equation for `meanWaitingTime`. -/
theorem meanWaitingTime_def :
    meanWaitingTime =
      fun lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL ↦
        meanWaitingCallers lam c muPos gamma deltaB thetaA /
          steadyTotalArrivalRate lam c muPos muNeg gamma deltaB deltaS deltaL
            thetaA thetaS thetaL := by rfl

/-- Pointwise evaluation of `meanWaitingTime`. -/
@[simp, grind =]
theorem meanWaitingTime_apply
    (lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ) :
    meanWaitingTime lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL =
      meanWaitingCallers lam c muPos gamma deltaB thetaA /
        steadyTotalArrivalRate lam c muPos muNeg gamma deltaB deltaS deltaL
          thetaA thetaS thetaL := by rfl

/-- Steady-state average speed to answer (mean waiting time among callers who do not abandon). -/
noncomputable def avgSpeedToAnswer
    (lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ) : ℝ :=
  meanWaitingCallers lam c muPos gamma deltaB thetaA /
    steadyEffectiveArrivalRate lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL

/-- Function-level unfolding equation for `avgSpeedToAnswer`. -/
theorem avgSpeedToAnswer_def :
    avgSpeedToAnswer =
      fun lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL ↦
        meanWaitingCallers lam c muPos gamma deltaB thetaA /
          steadyEffectiveArrivalRate lam c muPos muNeg gamma deltaB deltaS deltaL
            thetaA thetaS thetaL := by rfl

/-- Pointwise evaluation of `avgSpeedToAnswer`. -/
@[simp, grind =]
theorem avgSpeedToAnswer_apply
    (lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ) :
    avgSpeedToAnswer lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL =
      meanWaitingCallers lam c muPos gamma deltaB thetaA /
        steadyEffectiveArrivalRate lam c muPos muNeg gamma deltaB deltaS deltaL
          thetaA thetaS thetaL := by rfl

/-- Steady-state fraction of arriving calls that abandon before reaching an agent. -/
noncomputable def abandonmentFraction
    (lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ) : ℝ :=
  1 -
    steadyEffectiveArrivalRate lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL /
      steadyTotalArrivalRate lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL

/-- Function-level unfolding equation for `abandonmentFraction`. -/
theorem abandonmentFraction_def :
    abandonmentFraction =
      fun lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL ↦
        1 -
          steadyEffectiveArrivalRate lam c muPos muNeg gamma deltaB deltaS deltaL
              thetaA thetaS thetaL /
            steadyTotalArrivalRate lam c muPos muNeg gamma deltaB deltaS deltaL
              thetaA thetaS thetaL := by rfl

/-- Pointwise evaluation of `abandonmentFraction`. -/
@[simp, grind =]
theorem abandonmentFraction_apply
    (lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ) :
    abandonmentFraction lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL =
      1 -
        steadyEffectiveArrivalRate lam c muPos muNeg gamma deltaB deltaS deltaL
            thetaA thetaS thetaL /
          steadyTotalArrivalRate lam c muPos muNeg gamma deltaB deltaS deltaL
            thetaA thetaS thetaL := by rfl

/-- Steady-state endogenous arrival congestion generated by returning short- and long-orbit
callers. -/
noncomputable def redialCongestion
    (lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ) : ℝ :=
  deltaS * steadyShortOrbit lam c muPos gamma deltaB deltaS thetaA thetaS +
    deltaL * steadyLongOrbit lam c muPos muNeg gamma deltaB deltaL thetaA thetaL

/-- Function-level unfolding equation for `redialCongestion`. -/
theorem redialCongestion_def :
    redialCongestion =
      fun lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL ↦
        deltaS * steadyShortOrbit lam c muPos gamma deltaB deltaS thetaA thetaS +
          deltaL * steadyLongOrbit lam c muPos muNeg gamma deltaB deltaL thetaA thetaL := by rfl

/-- Pointwise evaluation of `redialCongestion`. -/
@[simp, grind =]
theorem redialCongestion_apply
    (lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ) :
    redialCongestion lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL =
      deltaS * steadyShortOrbit lam c muPos gamma deltaB deltaS thetaA thetaS +
        deltaL * steadyLongOrbit lam c muPos muNeg gamma deltaB deltaL thetaA thetaL := by rfl

/-- Steady-state endogenous arrival congestion generated by enrolled beneficiaries returning to
recertify. -/
noncomputable def recertCongestion (lam c muPos gamma deltaB : ℝ) : ℝ :=
  deltaB * steadyEnrolled lam c muPos gamma deltaB

/-- Function-level unfolding equation for `recertCongestion`. -/
theorem recertCongestion_def :
    recertCongestion = fun lam c muPos gamma deltaB ↦
      deltaB * steadyEnrolled lam c muPos gamma deltaB := by rfl

/-- Pointwise evaluation of `recertCongestion`. -/
@[simp, grind =]
theorem recertCongestion_apply (lam c muPos gamma deltaB : ℝ) :
    recertCongestion lam c muPos gamma deltaB =
      deltaB * steadyEnrolled lam c muPos gamma deltaB := by rfl

/-- Steady-state agent utilization measuring the ratio of effective arrival rate to total service
capacity. -/
noncomputable def utilization
    (lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ) : ℝ :=
  steadyEffectiveArrivalRate lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL /
    (c * totalServiceRate muPos muNeg)

/-- Function-level unfolding equation for `utilization`. -/
theorem utilization_def :
    utilization =
      fun lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL ↦
        steadyEffectiveArrivalRate lam c muPos muNeg gamma deltaB deltaS deltaL
            thetaA thetaS thetaL /
          (c * totalServiceRate muPos muNeg) := by rfl

/-- Pointwise evaluation of `utilization`. -/
@[simp, grind =]
theorem utilization_apply
    (lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ) :
    utilization lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL =
      steadyEffectiveArrivalRate lam c muPos muNeg gamma deltaB deltaS deltaL
          thetaA thetaS thetaL /
        (c * totalServiceRate muPos muNeg) := by rfl

/-- Steady-state implied utilization measuring the ratio of total arrival rate (including callers
who will abandon) to total service capacity. -/
noncomputable def impliedUtilization
    (lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ) : ℝ :=
  steadyTotalArrivalRate lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL /
    (c * totalServiceRate muPos muNeg)

/-- Function-level unfolding equation for `impliedUtilization`. -/
theorem impliedUtilization_def :
    impliedUtilization =
      fun lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL ↦
        steadyTotalArrivalRate lam c muPos muNeg gamma deltaB deltaS deltaL
            thetaA thetaS thetaL /
          (c * totalServiceRate muPos muNeg) := by rfl

/-- Pointwise evaluation of `impliedUtilization`. -/
@[simp, grind =]
theorem impliedUtilization_apply
    (lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ) :
    impliedUtilization lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL =
      steadyTotalArrivalRate lam c muPos muNeg gamma deltaB deltaS deltaL
          thetaA thetaS thetaL /
        (c * totalServiceRate muPos muNeg) := by rfl

/-- Seven-equation overloaded equilibrium parameter-matching system relating observable call center
quantities to underlying arrival, service, abandonment, and orbit parameters. -/
theorem overloaded_parameter_matching_system
    {lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hmuPos : 0 < muPos) (hmuNeg : 0 ≤ muNeg) (hgamma : 0 < gamma)
    (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA)
    (hover : c ≤ steadyQueue lam c muPos gamma deltaB thetaA) :
    (0 = lam + deltaB * steadyEnrolled lam c muPos gamma deltaB +
          deltaS * steadyShortOrbit lam c muPos gamma deltaB deltaS thetaA thetaS +
          deltaL * steadyLongOrbit lam c muPos muNeg gamma deltaB deltaL thetaA thetaL -
          totalAbandonRate thetaA thetaS thetaL *
            (steadyQueue lam c muPos gamma deltaB thetaA - c) -
          c * totalServiceRate muPos muNeg) ∧
      (0 = c * muPos - (gamma + deltaB) * steadyEnrolled lam c muPos gamma deltaB) ∧
      (0 = thetaS * (steadyQueue lam c muPos gamma deltaB thetaA - c) -
          deltaS * steadyShortOrbit lam c muPos gamma deltaB deltaS thetaA thetaS) ∧
      (0 = c * muNeg + thetaL * (steadyQueue lam c muPos gamma deltaB thetaA - c) -
          deltaL * steadyLongOrbit lam c muPos muNeg gamma deltaB deltaL thetaA thetaL) ∧
      (steadyTotalArrivalRate lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL =
          lam + deltaB * steadyEnrolled lam c muPos gamma deltaB +
            deltaS * steadyShortOrbit lam c muPos gamma deltaB deltaS thetaA thetaS +
            deltaL * steadyLongOrbit lam c muPos muNeg gamma deltaB deltaL thetaA thetaL) ∧
      (totalAbandonRate thetaA thetaS thetaL = thetaA + thetaL + thetaS) ∧
      (totalServiceRate muPos muNeg = muNeg + muPos) := by
  have hzero := (snapFluidField_eq_zero_iff
    lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL
    (steadyQueue lam c muPos gamma deltaB thetaA)
    (steadyEnrolled lam c muPos gamma deltaB)
    (steadyShortOrbit lam c muPos gamma deltaB deltaS thetaA thetaS)
    (steadyLongOrbit lam c muPos muNeg gamma deltaB deltaL thetaA thetaL)).mp
    (snapFluidField_steadyState_eq_zero hmuPos hmuNeg hgamma hdeltaB hdeltaS hdeltaL hthetaA)
  rw [min_eq_right hover, max_eq_left (sub_nonneg.mpr hover)] at hzero
  rcases hzero with ⟨h1, h2, h3, h4⟩
  rw [totalAbandonRate_apply, totalServiceRate_apply, steadyTotalArrivalRate_apply]
  refine ⟨by linarith, by linarith, by linarith, by linarith, rfl, by ring, by ring⟩

/-- General upper bound `utilization ≤ 1` whenever server capacity is strictly positive. -/
theorem utilization_le_one
    {lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hc : 0 < c) (hmuPos : 0 < muPos) (hmuNeg : 0 ≤ muNeg) (hgamma : 0 < gamma)
    (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) :
    utilization lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL ≤ 1 := by
  have hmu : 0 < totalServiceRate muPos muNeg := by rw [totalServiceRate_apply]; linarith
  have hcap : 0 < c * totalServiceRate muPos muNeg := mul_pos hc hmu
  rw [utilization_apply,
    steadyEffectiveArrivalRate_eq_service hmuPos hmuNeg hgamma hdeltaB hdeltaS hdeltaL hthetaA,
    div_le_one hcap]
  have hmin : min (steadyQueue lam c muPos gamma deltaB thetaA) c ≤ c := min_le_right _ _
  nlinarith

/-- Positivity of steady-state effective and total arrival rates together with `utilization = 1` and
`1 ≤ impliedUtilization` in the overloaded regime with positive staffing. -/
theorem overloaded_utilization_eq_one_and_impliedUtilization_ge_one
    {lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hc : 0 < c) (hmuPos : 0 < muPos) (hmuNeg : 0 ≤ muNeg) (hgamma : 0 < gamma)
    (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hthetaS : 0 ≤ thetaS) (hthetaL : 0 ≤ thetaL)
    (hover : c ≤ steadyQueue lam c muPos gamma deltaB thetaA) :
    0 < steadyEffectiveArrivalRate lam c muPos muNeg gamma deltaB deltaS deltaL
          thetaA thetaS thetaL ∧
      0 < steadyTotalArrivalRate lam c muPos muNeg gamma deltaB deltaS deltaL
            thetaA thetaS thetaL ∧
      utilization lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL = 1 ∧
      1 ≤ impliedUtilization lam c muPos muNeg gamma deltaB deltaS deltaL
            thetaA thetaS thetaL := by
  have hmu : 0 < totalServiceRate muPos muNeg := by rw [totalServiceRate_apply]; linarith
  have hcap : 0 < c * totalServiceRate muPos muNeg := mul_pos hc hmu
  have heff : steadyEffectiveArrivalRate lam c muPos muNeg gamma deltaB deltaS deltaL
      thetaA thetaS thetaL = c * totalServiceRate muPos muNeg := by
    rw [steadyEffectiveArrivalRate_eq_service hmuPos hmuNeg hgamma hdeltaB hdeltaS hdeltaL hthetaA,
      min_eq_right hover]; ring
  have htot_ge := (overloaded_steadyQueue_iff_totalArrival hmuPos hmuNeg hgamma hdeltaB
    hdeltaS hdeltaL hthetaA hthetaS hthetaL).mp hover
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · rw [utilization_apply, heff, div_self hcap.ne']
  · rw [impliedUtilization_apply, one_le_div hcap]; exact htot_ge

/-! ### Overloaded Arrival Rates and Performance Metrics in Terms of Procedural Denials -/

/-- Closed-form expression for `steadyTotalArrivalRate` in the overloaded regime. -/
theorem steadyTotalArrivalRate_of_overloaded
    {lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hmuPos : 0 < muPos) (hmuNeg : 0 ≤ muNeg) (hgamma : 0 < gamma)
    (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA)
    (hover : c ≤ steadyQueue lam c muPos gamma deltaB thetaA) :
    steadyTotalArrivalRate lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL =
      c * totalServiceRate muPos muNeg +
        (totalAbandonRate thetaA thetaS thetaL / thetaA) *
          (lam - (gamma / (gamma + deltaB)) * (c * muPos)) := by
  rw [steadyTotalArrivalRate_eq_service_add_abandon hmuPos hmuNeg hgamma hdeltaB hdeltaS hdeltaL
      hthetaA,
    min_eq_right hover, max_eq_left (sub_nonneg.mpr hover),
    steadyQueue_of_overloaded hmuPos hgamma hdeltaB hthetaA hover]
  ring

/-- Closed-form expression for `steadyEffectiveArrivalRate` in the overloaded regime. -/
theorem steadyEffectiveArrivalRate_of_overloaded
    {lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hmuPos : 0 < muPos) (hmuNeg : 0 ≤ muNeg) (hgamma : 0 < gamma)
    (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA)
    (hover : c ≤ steadyQueue lam c muPos gamma deltaB thetaA) :
    steadyEffectiveArrivalRate lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL =
      c * totalServiceRate muPos muNeg := by
  rw [steadyEffectiveArrivalRate_eq_service hmuPos hmuNeg hgamma hdeltaB hdeltaS hdeltaL hthetaA,
    min_eq_right hover]
  ring

/-- Joint closed-form identities for total and effective steady-state arrival rates in the
overloaded regime. -/
theorem overloaded_arrival_rates
    {lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hmuPos : 0 < muPos) (hmuNeg : 0 ≤ muNeg) (hgamma : 0 < gamma)
    (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA)
    (hover : c ≤ steadyQueue lam c muPos gamma deltaB thetaA) :
    steadyTotalArrivalRate lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL =
        c * totalServiceRate muPos muNeg +
          (totalAbandonRate thetaA thetaS thetaL / thetaA) *
            (lam - (gamma / (gamma + deltaB)) * (c * muPos)) ∧
      steadyEffectiveArrivalRate lam c muPos muNeg gamma deltaB deltaS deltaL
          thetaA thetaS thetaL =
        c * totalServiceRate muPos muNeg :=
  ⟨steadyTotalArrivalRate_of_overloaded hmuPos hmuNeg hgamma hdeltaB hdeltaS hdeltaL hthetaA hover,
    steadyEffectiveArrivalRate_of_overloaded hmuPos hmuNeg hgamma hdeltaB hdeltaS hdeltaL hthetaA
      hover⟩

/-- Closed-form expression for `proceduralDenialRate` when fresh arrivals meet or exceed effective
enrollment capacity. -/
theorem proceduralDenialRate_of_freshArrival_ge {lam c muPos gamma deltaB thetaA : ℝ}
    (hmuPos : 0 < muPos) (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hthetaA : 0 < thetaA)
    (hover : gamma * c * muPos / (gamma + deltaB) ≤ lam) :
    proceduralDenialRate lam c muPos gamma deltaB thetaA =
      lam - (gamma / (gamma + deltaB)) * (c * muPos) := by
  have hcq := (overloaded_steadyQueue_iff_freshArrival hmuPos hgamma hdeltaB hthetaA).mpr hover
  rw [proceduralDenialRate_apply, max_eq_left (sub_nonneg.mpr hcq),
    steadyQueue_of_freshArrival_ge hmuPos hgamma hdeltaB hover]
  field_simp [hthetaA.ne']; ring

/-- Closed-form expression for `proceduralDenialRate` in the overloaded regime. -/
theorem proceduralDenialRate_of_overloaded {lam c muPos gamma deltaB thetaA : ℝ}
    (hmuPos : 0 < muPos) (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hthetaA : 0 < thetaA)
    (hover : c ≤ steadyQueue lam c muPos gamma deltaB thetaA) :
    proceduralDenialRate lam c muPos gamma deltaB thetaA =
      lam - (gamma / (gamma + deltaB)) * (c * muPos) :=
  proceduralDenialRate_of_freshArrival_ge hmuPos hgamma hdeltaB hthetaA
    ((overloaded_steadyQueue_iff_freshArrival hmuPos hgamma hdeltaB hthetaA).mp hover)

/-- Nonnegativity of `proceduralDenialRate` whenever permanent abandonment rate `thetaA` is
nonnegative. -/
theorem proceduralDenialRate_nonneg {lam c muPos gamma deltaB thetaA : ℝ} (hthetaA : 0 ≤ thetaA) :
    0 ≤ proceduralDenialRate lam c muPos gamma deltaB thetaA := by
  rw [proceduralDenialRate_apply]; positivity

/-- Representation of `steadyTotalArrivalRate` in terms of `proceduralDenialRate` in the overloaded
regime. -/
theorem steadyTotalArrivalRate_eq_in_terms_of_pd
    {lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hmuPos : 0 < muPos) (hmuNeg : 0 ≤ muNeg) (hgamma : 0 < gamma)
    (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA)
    (hover : c ≤ steadyQueue lam c muPos gamma deltaB thetaA) :
    steadyTotalArrivalRate lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL =
      c * totalServiceRate muPos muNeg +
        (totalAbandonRate thetaA thetaS thetaL / thetaA) *
          proceduralDenialRate lam c muPos gamma deltaB thetaA := by
  rw [steadyTotalArrivalRate_of_overloaded hmuPos hmuNeg hgamma hdeltaB hdeltaS hdeltaL hthetaA
      hover,
    proceduralDenialRate_of_overloaded hmuPos hgamma hdeltaB hthetaA hover]

/-- Representation of excess queue length `steadyQueue - c` in terms of `proceduralDenialRate` in
the overloaded regime. -/
theorem steadyQueue_sub_of_overloaded {lam c muPos gamma deltaB thetaA : ℝ}
    (hthetaA : 0 < thetaA) (hover : c ≤ steadyQueue lam c muPos gamma deltaB thetaA) :
    steadyQueue lam c muPos gamma deltaB thetaA - c =
      (1 / thetaA) * proceduralDenialRate lam c muPos gamma deltaB thetaA := by
  rw [proceduralDenialRate_apply, max_eq_left (sub_nonneg.mpr hover)]
  field_simp [hthetaA.ne']

/-- Representation of `meanWaitingCallers` in terms of `proceduralDenialRate` for positive
permanent abandonment rate `thetaA`. -/
theorem meanWaitingCallers_eq_in_terms_of_pd {lam c muPos gamma deltaB thetaA : ℝ}
    (hthetaA : 0 < thetaA) :
    meanWaitingCallers lam c muPos gamma deltaB thetaA =
      (1 / thetaA) * proceduralDenialRate lam c muPos gamma deltaB thetaA := by
  rw [meanWaitingCallers_apply, proceduralDenialRate_apply]
  field_simp [hthetaA.ne']

/-- Overloaded simplification identifying `meanWaitingCallers` with `steadyQueue - c`. -/
theorem meanWaitingCallers_of_overloaded {lam c muPos gamma deltaB thetaA : ℝ}
    (hover : c ≤ steadyQueue lam c muPos gamma deltaB thetaA) :
    meanWaitingCallers lam c muPos gamma deltaB thetaA =
      steadyQueue lam c muPos gamma deltaB thetaA - c := by
  rw [meanWaitingCallers_apply, max_eq_left (sub_nonneg.mpr hover)]

/-- Strict positivity of the denominator `c * mu * thetaA + theta * PD` in the overloaded
`meanWaitingTime` representation. -/
theorem meanWaitingTime_denom_pos_of_overloaded
    {lam c muPos muNeg gamma deltaB thetaA thetaS thetaL : ℝ}
    (hc : 0 < c) (hmuPos : 0 < muPos) (hmuNeg : 0 ≤ muNeg)
    (hthetaA : 0 < thetaA) (hthetaS : 0 ≤ thetaS) (hthetaL : 0 ≤ thetaL) :
    0 < c * totalServiceRate muPos muNeg * thetaA +
      totalAbandonRate thetaA thetaS thetaL *
        proceduralDenialRate lam c muPos gamma deltaB thetaA := by
  have hmu : 0 < totalServiceRate muPos muNeg := by rw [totalServiceRate_apply]; linarith
  have htheta : 0 < totalAbandonRate thetaA thetaS thetaL := by
    rw [totalAbandonRate_apply]; linarith
  have hpd := proceduralDenialRate_nonneg (lam := lam) (c := c) (muPos := muPos)
    (gamma := gamma) (deltaB := deltaB) hthetaA.le
  linarith [mul_pos (mul_pos hc hmu) hthetaA, mul_nonneg htheta.le hpd]

/-- Representation of `meanWaitingTime` in terms of `proceduralDenialRate` in the overloaded
regime. -/
theorem meanWaitingTime_of_overloaded
    {lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hmuPos : 0 < muPos) (hmuNeg : 0 ≤ muNeg) (hgamma : 0 < gamma)
    (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA)
    (hover : c ≤ steadyQueue lam c muPos gamma deltaB thetaA) :
    meanWaitingTime lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL =
      proceduralDenialRate lam c muPos gamma deltaB thetaA /
        (c * totalServiceRate muPos muNeg * thetaA +
          totalAbandonRate thetaA thetaS thetaL *
            proceduralDenialRate lam c muPos gamma deltaB thetaA) := by
  rw [meanWaitingTime_apply, meanWaitingCallers_eq_in_terms_of_pd hthetaA,
    steadyTotalArrivalRate_eq_in_terms_of_pd hmuPos hmuNeg hgamma hdeltaB hdeltaS hdeltaL
      hthetaA hover]
  set pd := proceduralDenialRate lam c muPos gamma deltaB thetaA
  have hnum : (1 / thetaA) * pd = pd / thetaA := one_div_mul_eq_div thetaA pd
  have hden : c * totalServiceRate muPos muNeg +
      (totalAbandonRate thetaA thetaS thetaL / thetaA) * pd =
      (c * totalServiceRate muPos muNeg * thetaA +
        totalAbandonRate thetaA thetaS thetaL * pd) / thetaA := by
    field_simp [hthetaA.ne']
  rw [hnum, hden, div_div_div_cancel_right₀ hthetaA.ne']

/-- Representation of `avgSpeedToAnswer` in terms of `proceduralDenialRate` in the overloaded
regime. -/
theorem avgSpeedToAnswer_of_overloaded
    {lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hmuPos : 0 < muPos) (hmuNeg : 0 ≤ muNeg) (hgamma : 0 < gamma)
    (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA)
    (hover : c ≤ steadyQueue lam c muPos gamma deltaB thetaA) :
    avgSpeedToAnswer lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL =
      (1 / (c * totalServiceRate muPos muNeg * thetaA)) *
        proceduralDenialRate lam c muPos gamma deltaB thetaA := by
  rw [avgSpeedToAnswer_apply, meanWaitingCallers_eq_in_terms_of_pd hthetaA,
    steadyEffectiveArrivalRate_of_overloaded hmuPos hmuNeg hgamma hdeltaB hdeltaS hdeltaL
      hthetaA hover]
  ring

/-- Representation of `redialCongestion` in terms of `proceduralDenialRate` in the overloaded
regime. -/
theorem redialCongestion_of_overloaded
    {lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hmuPos : 0 < muPos) (hmuNeg : 0 ≤ muNeg) (hgamma : 0 < gamma)
    (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA)
    (hover : c ≤ steadyQueue lam c muPos gamma deltaB thetaA) :
    redialCongestion lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL =
      c * muNeg +
        ((thetaS + thetaL) / thetaA) * proceduralDenialRate lam c muPos gamma deltaB thetaA := by
  rw [redialCongestion_apply,
    steadyShortOrbit_of_overloaded hmuPos hgamma hdeltaB hthetaA hover,
    steadyLongOrbit_of_overloaded hmuPos hmuNeg hgamma hdeltaB hdeltaL hthetaA hover,
    proceduralDenialRate_of_overloaded hmuPos hgamma hdeltaB hthetaA hover]
  field_simp [hdeltaS.ne', hdeltaL.ne', hthetaA.ne']; ring

/-- Representation of `recertCongestion` in terms of `proceduralDenialRate` in the overloaded
regime. -/
theorem recertCongestion_of_overloaded {lam c muPos gamma deltaB thetaA : ℝ}
    (hmuPos : 0 < muPos) (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hthetaA : 0 < thetaA)
    (hover : c ≤ steadyQueue lam c muPos gamma deltaB thetaA) :
    recertCongestion lam c muPos gamma deltaB =
      c * muPos - lam + proceduralDenialRate lam c muPos gamma deltaB thetaA := by
  have hgb : 0 < gamma + deltaB := add_pos hgamma hdeltaB
  rw [recertCongestion_apply,
    steadyEnrolled_of_overloaded hmuPos hgamma hdeltaB hthetaA hover,
    proceduralDenialRate_of_overloaded hmuPos hgamma hdeltaB hthetaA hover]
  field_simp [hgb.ne']; ring

/-- Closed-form representations of all five focal overloaded steady-state performance metrics in
terms of `proceduralDenialRate`, together with strict positivity of the waiting-time denominator. -/
theorem overloaded_metrics_in_terms_of_pd
    {lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hc : 0 < c) (hmuPos : 0 < muPos) (hmuNeg : 0 ≤ muNeg) (hgamma : 0 < gamma)
    (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hthetaS : 0 ≤ thetaS) (hthetaL : 0 ≤ thetaL)
    (hover : c ≤ steadyQueue lam c muPos gamma deltaB thetaA) :
    let pd := proceduralDenialRate lam c muPos gamma deltaB thetaA
    0 < c * totalServiceRate muPos muNeg * thetaA +
        totalAbandonRate thetaA thetaS thetaL * pd ∧
      steadyQueue lam c muPos gamma deltaB thetaA - c = (1 / thetaA) * pd ∧
      meanWaitingCallers lam c muPos gamma deltaB thetaA = (1 / thetaA) * pd ∧
      meanWaitingTime lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL =
        pd / (c * totalServiceRate muPos muNeg * thetaA +
          totalAbandonRate thetaA thetaS thetaL * pd) ∧
      avgSpeedToAnswer lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL =
        (1 / (c * totalServiceRate muPos muNeg * thetaA)) * pd ∧
      redialCongestion lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL =
        c * muNeg + ((thetaS + thetaL) / thetaA) * pd ∧
      recertCongestion lam c muPos gamma deltaB = c * muPos - lam + pd := by
  dsimp only
  exact ⟨meanWaitingTime_denom_pos_of_overloaded hc hmuPos hmuNeg hthetaA hthetaS hthetaL,
    steadyQueue_sub_of_overloaded hthetaA hover,
    meanWaitingCallers_eq_in_terms_of_pd hthetaA,
    meanWaitingTime_of_overloaded hmuPos hmuNeg hgamma hdeltaB hdeltaS hdeltaL hthetaA hover,
    avgSpeedToAnswer_of_overloaded hmuPos hmuNeg hgamma hdeltaB hdeltaS hdeltaL hthetaA hover,
    redialCongestion_of_overloaded hmuPos hmuNeg hgamma hdeltaB hdeltaS hdeltaL hthetaA hover,
    recertCongestion_of_overloaded hmuPos hgamma hdeltaB hthetaA hover⟩

end Papers.arxiv_2605_15165
