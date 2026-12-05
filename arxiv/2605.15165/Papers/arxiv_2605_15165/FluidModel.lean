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

public import PaperLib.Probability.LevyProcess.UnitPoissonProcess
public import PaperLib.Probability.Queueing.PoissonNetworkFluid
public import PaperLib.Probability.Queueing.PoissonNetworkPath
public import Papers.arxiv_2605_15165.SteadyState
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stochastic SNAP Call Center Network, Fluid ODE Flow, and Functional Strong Law Limit

This module formalizes the ten-channel Markovian SNAP call center queueing network, its Poisson
thinning and superposition rate identities, global well-posedness and nonnegative orthant
invariance of the deterministic fluid ODE system, and the functional strong law of large numbers
fluid limit from Section 4 and Appendix C of:

* Andrew Daw, Chloe Pache, and Angela Zhou, *Due Process on Hold: A Queueing Framework for
  Improving Access in SNAP*, `arXiv:2605.15165v1` (`for-EAAMO.tex`, lines 471–715 and 1275–1280).

## Source Correspondence

* Ten-channel Markovian service network transitions and jump vectors (`queueFig`, prose lines
  548–560, and repaired `QDef`–`RLDef`, lines 563–627): `SnapChannel`, `snapJumpVec`,
  `snapChannelRate`, `snapChannelRate_nonneg`, `lipschitzWith_snapChannelRate`,
  `poissonNetworkDrift_snap_eq_snapFluidField_of_nonneg`.
* Competing-clock superposition and Poisson thinning branching shares (`for-EAAMO.tex`, lines
  631–634 and Appendix C lines 1278–1280): `snap_thinning_split_identities`.
* Deterministic fluid ODE global well-posedness and `[0, ∞)^4` positive invariance
  (`qDef`–`rlDef`, lines 641–685): `lipschitzWith_snapFluidField`, `snapFluidFlow`,
  `isGlobalODESolutionIci_snapFluidFlow`, `eqOn_snapFluidFlow`, `snapFluidFlow_ode_system`,
  `eqOn_clampedFlow_snapFluidFlow_of_nonneg`, `snapFluidFlow_nonneg`.
* Time-changed Poisson sample-path system, arrival/server scaling identity, Proposition
  `fluidLimit` (`for-EAAMO.tex`, lines 690–708), and unconditional end-to-end stochastic
  realization: `IsSnapQueueingPath`, `isSnapQueueingPath_iff_stations_of_nonneg`,
  `snapChannelRate_scaled_eq`, `snap_fluidLimit`, `snap_fluidLimit_compact`,
  `exists_snap_fluidLimit_realization`.
* Genuine-carrier counterexample to the literal nine-channel printed equation `BDef` omitting
  enrolled attrition: `exists_counterexample_literal_bDef_fluidLimit`.

All results are proved unconditionally under standard Lean axioms.

Source discrepancies: In the displayed stochastic integral system `QDef`–`RLDef`
(`for-EAAMO.tex`, lines
563–627), the enrolled-recipient equation `BDef` (lines 595–603) omits the enrolled-attrition
departure counting term `-Π_γ(∫_0^t γ B(s) ds)` that appears in Figure `queueFig` (line 497), the
model prose ("at rate `γ B(t)`, `B(t)` will simply be decremented", line 550), and the fluid ODE
`\dot{b}(t) = μ_+(q(t) ∧ c) - (δ_B + γ) b(t)` (line 664); in addition, `QDef` (line 568) writes
`Π_λ(t)` while line 627 declares `Π_i` to be unit-rate Poisson processes (repaired in Proposition
`fluidLimit`, line 691, which specifies external arrival rate `λ n` and server count `c n`).
Theorem `exists_counterexample_literal_bDef_fluidLimit` proves that even with external arrivals
scaled at rate `λ n`, a sequence of stochastic SNAP networks governed by the literal nine-channel
`γ`-omitted `BDef` under strictly positive parameters (`γ = 1`, all rates equal to `1`) and
initial fluid state `(0, 1, 0, 0)` fails almost surely to converge uniformly on `[0, 1]` to the
unique fluid ODE trajectory of `qDef`–`rlDef`. `SnapChannel`, `snapChannelRate`,
`IsSnapQueueingPath`, and `snap_fluidLimit` include all ten transitions of Figure `queueFig` and
lines 548–560.
-/

public section

namespace Papers.arxiv_2605_15165

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped NNReal Topology

/-! ### Ten-Channel SNAP Markovian Service Network -/

/-- Transition channels of the four-station SNAP call center Markovian service network tracking
active/waiting callers, enrolled beneficiaries, short-timeframe redialers, and long-timeframe
redialers. -/
inductive SnapChannel : Type
  | freshArrival
  | recertB
  | redialS
  | redialL
  | abandonA
  | abandonS
  | abandonL
  | servicePos
  | serviceNeg
  | attrition
  deriving DecidableEq

/-- Explicit finite enumeration of the ten transition channels in `SnapChannel`. -/
instance instFintypeSnapChannel : Fintype SnapChannel where
  elems :=
    ⟨([.freshArrival, .recertB, .redialS, .redialL, .abandonA,
      .abandonS, .abandonL, .servicePos, .serviceNeg, .attrition] : List SnapChannel),
      by decide⟩
  complete ch := by cases ch <;> simp

/-- Explicit expansion of a finite sum over all ten transition channels in `SnapChannel`. -/
theorem sum_snapChannel {M : Type*} [AddCommMonoid M] (f : SnapChannel → M) :
    ∑ ch : SnapChannel, f ch =
      f .freshArrival + f .recertB + f .redialS + f .redialL + f .abandonA +
        f .abandonS + f .abandonL + f .servicePos + f .serviceNeg + f .attrition := by
  change Finset.sum
      ⟨([.freshArrival, .recertB, .redialS, .redialL, .abandonA,
        .abandonS, .abandonL, .servicePos, .serviceNeg, .attrition] : List SnapChannel), _⟩ f = _
  simp [Finset.sum_mk, add_assoc]

/-- State-transition jump vector in `(Q, B, R_S, R_L) ∈ ℝ × ℝ × ℝ × ℝ` associated with each
transition channel of the SNAP call center network. -/
def snapJumpVec : SnapChannel → ℝ × ℝ × ℝ × ℝ
  | .freshArrival => (1, 0, 0, 0)
  | .recertB => (1, -1, 0, 0)
  | .redialS => (1, 0, -1, 0)
  | .redialL => (1, 0, 0, -1)
  | .abandonA => (-1, 0, 0, 0)
  | .abandonS => (-1, 0, 1, 0)
  | .abandonL => (-1, 0, 0, 1)
  | .servicePos => (-1, 1, 0, 0)
  | .serviceNeg => (-1, 0, 0, 1)
  | .attrition => (0, -1, 0, 0)

/-- Function-level unfolding equation for `snapJumpVec`. -/
theorem snapJumpVec_def :
    snapJumpVec = fun ch ↦ match ch with
      | .freshArrival => (1, 0, 0, 0)
      | .recertB => (1, -1, 0, 0)
      | .redialS => (1, 0, -1, 0)
      | .redialL => (1, 0, 0, -1)
      | .abandonA => (-1, 0, 0, 0)
      | .abandonS => (-1, 0, 1, 0)
      | .abandonL => (-1, 0, 0, 1)
      | .servicePos => (-1, 1, 0, 0)
      | .serviceNeg => (-1, 0, 0, 1)
      | .attrition => (0, -1, 0, 0) := by rfl

/-- Jump vector for exogenous fresh arrivals to the call center queue. -/
@[simp, grind =]
theorem snapJumpVec_freshArrival : snapJumpVec .freshArrival = (1, 0, 0, 0) := by rfl

/-- Jump vector for enrolled beneficiaries returning to the call center to recertify. -/
@[simp, grind =]
theorem snapJumpVec_recertB : snapJumpVec .recertB = (1, -1, 0, 0) := by rfl

/-- Jump vector for short-orbit redialers returning to the call center queue. -/
@[simp, grind =]
theorem snapJumpVec_redialS : snapJumpVec .redialS = (1, 0, -1, 0) := by rfl

/-- Jump vector for long-orbit redialers returning to the call center queue. -/
@[simp, grind =]
theorem snapJumpVec_redialL : snapJumpVec .redialL = (1, 0, 0, -1) := by rfl

/-- Jump vector for waiting callers who permanently abandon enrollment. -/
@[simp, grind =]
theorem snapJumpVec_abandonA : snapJumpVec .abandonA = (-1, 0, 0, 0) := by rfl

/-- Jump vector for waiting callers who hang up and enter the short redial orbit. -/
@[simp, grind =]
theorem snapJumpVec_abandonS : snapJumpVec .abandonS = (-1, 0, 1, 0) := by rfl

/-- Jump vector for waiting callers who hang up and enter the long redial orbit. -/
@[simp, grind =]
theorem snapJumpVec_abandonL : snapJumpVec .abandonL = (-1, 0, 0, 1) := by rfl

/-- Jump vector for completed calls resulting in successful benefit enrollment. -/
@[simp, grind =]
theorem snapJumpVec_servicePos : snapJumpVec .servicePos = (-1, 1, 0, 0) := by rfl

/-- Jump vector for unsuccessful completed calls entering the long reconnect orbit. -/
@[simp, grind =]
theorem snapJumpVec_serviceNeg : snapJumpVec .serviceNeg = (-1, 0, 0, 1) := by rfl

/-- Jump vector for enrolled beneficiaries departing the system via attrition. -/
@[simp, grind =]
theorem snapJumpVec_attrition : snapJumpVec .attrition = (0, -1, 0, 0) := by rfl

/-- Transition intensity function for each channel of the SNAP Markovian service network on
`x = (q, b, r_S, r_L) ∈ ℝ × ℝ × ℝ × ℝ`, extended to all of `ℝ^4` via nonnegative state clamping
so every intensity is globally nonnegative and globally Lipschitz for nonnegative parameters. -/
noncomputable def snapChannelRate
    (lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ)
    (ch : SnapChannel) (x : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  match ch with
  | .freshArrival => lam
  | .recertB => deltaB * max x.2.1 0
  | .redialS => deltaS * max x.2.2.1 0
  | .redialL => deltaL * max x.2.2.2 0
  | .abandonA => thetaA * max (x.1 - c) 0
  | .abandonS => thetaS * max (x.1 - c) 0
  | .abandonL => thetaL * max (x.1 - c) 0
  | .servicePos => muPos * min (max x.1 0) c
  | .serviceNeg => muNeg * min (max x.1 0) c
  | .attrition => gamma * max x.2.1 0

/-- Function-level unfolding equation for `snapChannelRate`. -/
theorem snapChannelRate_def :
    snapChannelRate =
      fun lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL ch x ↦
        match ch with
        | .freshArrival => lam
        | .recertB => deltaB * max x.2.1 0
        | .redialS => deltaS * max x.2.2.1 0
        | .redialL => deltaL * max x.2.2.2 0
        | .abandonA => thetaA * max (x.1 - c) 0
        | .abandonS => thetaS * max (x.1 - c) 0
        | .abandonL => thetaL * max (x.1 - c) 0
        | .servicePos => muPos * min (max x.1 0) c
        | .serviceNeg => muNeg * min (max x.1 0) c
        | .attrition => gamma * max x.2.1 0 := by rfl

/-- Fresh-arrival channel intensity of `snapChannelRate`. -/
@[simp, grind =]
theorem snapChannelRate_freshArrival
    (lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ)
    (x : ℝ × ℝ × ℝ × ℝ) :
    snapChannelRate lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL
        .freshArrival x = lam := by rfl

/-- Recertification channel intensity of `snapChannelRate`. -/
@[simp, grind =]
theorem snapChannelRate_recertB
    (lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ)
    (x : ℝ × ℝ × ℝ × ℝ) :
    snapChannelRate lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL
        .recertB x = deltaB * max x.2.1 0 := by rfl

/-- Short-orbit redial channel intensity of `snapChannelRate`. -/
@[simp, grind =]
theorem snapChannelRate_redialS
    (lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ)
    (x : ℝ × ℝ × ℝ × ℝ) :
    snapChannelRate lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL
        .redialS x = deltaS * max x.2.2.1 0 := by rfl

/-- Long-orbit redial channel intensity of `snapChannelRate`. -/
@[simp, grind =]
theorem snapChannelRate_redialL
    (lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ)
    (x : ℝ × ℝ × ℝ × ℝ) :
    snapChannelRate lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL
        .redialL x = deltaL * max x.2.2.2 0 := by rfl

/-- Permanent-abandonment channel intensity of `snapChannelRate`. -/
@[simp, grind =]
theorem snapChannelRate_abandonA
    (lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ)
    (x : ℝ × ℝ × ℝ × ℝ) :
    snapChannelRate lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL
        .abandonA x = thetaA * max (x.1 - c) 0 := by rfl

/-- Short-redial abandonment channel intensity of `snapChannelRate`. -/
@[simp, grind =]
theorem snapChannelRate_abandonS
    (lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ)
    (x : ℝ × ℝ × ℝ × ℝ) :
    snapChannelRate lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL
        .abandonS x = thetaS * max (x.1 - c) 0 := by rfl

/-- Long-redial abandonment channel intensity of `snapChannelRate`. -/
@[simp, grind =]
theorem snapChannelRate_abandonL
    (lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ)
    (x : ℝ × ℝ × ℝ × ℝ) :
    snapChannelRate lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL
        .abandonL x = thetaL * max (x.1 - c) 0 := by rfl

/-- Successful-service completion channel intensity of `snapChannelRate`. -/
@[simp, grind =]
theorem snapChannelRate_servicePos
    (lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ)
    (x : ℝ × ℝ × ℝ × ℝ) :
    snapChannelRate lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL
        .servicePos x = muPos * min (max x.1 0) c := by rfl

/-- Unsuccessful-service completion channel intensity of `snapChannelRate`. -/
@[simp, grind =]
theorem snapChannelRate_serviceNeg
    (lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ)
    (x : ℝ × ℝ × ℝ × ℝ) :
    snapChannelRate lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL
        .serviceNeg x = muNeg * min (max x.1 0) c := by rfl

/-- Enrolled-beneficiary attrition channel intensity of `snapChannelRate`. -/
@[simp, grind =]
theorem snapChannelRate_attrition
    (lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ)
    (x : ℝ × ℝ × ℝ × ℝ) :
    snapChannelRate lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL
        .attrition x = gamma * max x.2.1 0 := by rfl

/-- Global nonnegativity of all ten transition channel rates on `ℝ × ℝ × ℝ × ℝ` whenever all model
rate and server parameters are nonnegative. -/
theorem snapChannelRate_nonneg
    {lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hlam : 0 ≤ lam) (hc : 0 ≤ c) (hmuPos : 0 ≤ muPos) (hmuNeg : 0 ≤ muNeg)
    (hgamma : 0 ≤ gamma) (hdeltaB : 0 ≤ deltaB) (hdeltaS : 0 ≤ deltaS)
    (hdeltaL : 0 ≤ deltaL) (hthetaA : 0 ≤ thetaA) (hthetaS : 0 ≤ thetaS)
    (hthetaL : 0 ≤ thetaL) (ch : SnapChannel) (x : ℝ × ℝ × ℝ × ℝ) :
    0 ≤ snapChannelRate lam c muPos muNeg gamma deltaB deltaS deltaL
      thetaA thetaS thetaL ch x := by
  cases ch <;> simp only [snapChannelRate_freshArrival, snapChannelRate_recertB,
    snapChannelRate_redialS, snapChannelRate_redialL, snapChannelRate_abandonA,
    snapChannelRate_abandonS, snapChannelRate_abandonL, snapChannelRate_servicePos,
    snapChannelRate_serviceNeg, snapChannelRate_attrition]
  · exact hlam
  · exact mul_nonneg hdeltaB (le_max_right _ _)
  · exact mul_nonneg hdeltaS (le_max_right _ _)
  · exact mul_nonneg hdeltaL (le_max_right _ _)
  · exact mul_nonneg hthetaA (le_max_right _ _)
  · exact mul_nonneg hthetaS (le_max_right _ _)
  · exact mul_nonneg hthetaL (le_max_right _ _)
  · exact mul_nonneg hmuPos (le_min (le_max_right _ _) hc)
  · exact mul_nonneg hmuNeg (le_min (le_max_right _ _) hc)
  · exact mul_nonneg hgamma (le_max_right _ _)

/-- Explicit global Lipschitz constant for each channel of `snapChannelRate` with respect to the
product sup metric on `ℝ × ℝ × ℝ × ℝ`. -/
noncomputable def snapChannelLipConst
    (muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ) : SnapChannel → ℝ≥0
  | .freshArrival => 0
  | .recertB => ‖deltaB‖₊
  | .redialS => ‖deltaS‖₊
  | .redialL => ‖deltaL‖₊
  | .abandonA => ‖thetaA‖₊
  | .abandonS => ‖thetaS‖₊
  | .abandonL => ‖thetaL‖₊
  | .servicePos => ‖muPos‖₊
  | .serviceNeg => ‖muNeg‖₊
  | .attrition => ‖gamma‖₊

/-- Function-level unfolding equation for `snapChannelLipConst`. -/
theorem snapChannelLipConst_def :
    snapChannelLipConst =
      fun muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL ch ↦
        match ch with
        | .freshArrival => 0
        | .recertB => ‖deltaB‖₊
        | .redialS => ‖deltaS‖₊
        | .redialL => ‖deltaL‖₊
        | .abandonA => ‖thetaA‖₊
        | .abandonS => ‖thetaS‖₊
        | .abandonL => ‖thetaL‖₊
        | .servicePos => ‖muPos‖₊
        | .serviceNeg => ‖muNeg‖₊
        | .attrition => ‖gamma‖₊ := by rfl

/-- Pointwise evaluation of `snapChannelLipConst` on `freshArrival`. -/
@[simp, grind =]
theorem snapChannelLipConst_freshArrival
    (muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ) :
    snapChannelLipConst muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL
        .freshArrival = 0 := by rfl

/-- Pointwise evaluation of `snapChannelLipConst` on `recertB`. -/
@[simp, grind =]
theorem snapChannelLipConst_recertB
    (muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ) :
    snapChannelLipConst muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL
        .recertB = ‖deltaB‖₊ := by rfl

/-- Pointwise evaluation of `snapChannelLipConst` on `redialS`. -/
@[simp, grind =]
theorem snapChannelLipConst_redialS
    (muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ) :
    snapChannelLipConst muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL
        .redialS = ‖deltaS‖₊ := by rfl

/-- Pointwise evaluation of `snapChannelLipConst` on `redialL`. -/
@[simp, grind =]
theorem snapChannelLipConst_redialL
    (muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ) :
    snapChannelLipConst muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL
        .redialL = ‖deltaL‖₊ := by rfl

/-- Pointwise evaluation of `snapChannelLipConst` on `abandonA`. -/
@[simp, grind =]
theorem snapChannelLipConst_abandonA
    (muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ) :
    snapChannelLipConst muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL
        .abandonA = ‖thetaA‖₊ := by rfl

/-- Pointwise evaluation of `snapChannelLipConst` on `abandonS`. -/
@[simp, grind =]
theorem snapChannelLipConst_abandonS
    (muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ) :
    snapChannelLipConst muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL
        .abandonS = ‖thetaS‖₊ := by rfl

/-- Pointwise evaluation of `snapChannelLipConst` on `abandonL`. -/
@[simp, grind =]
theorem snapChannelLipConst_abandonL
    (muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ) :
    snapChannelLipConst muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL
        .abandonL = ‖thetaL‖₊ := by rfl

/-- Pointwise evaluation of `snapChannelLipConst` on `servicePos`. -/
@[simp, grind =]
theorem snapChannelLipConst_servicePos
    (muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ) :
    snapChannelLipConst muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL
        .servicePos = ‖muPos‖₊ := by rfl

/-- Pointwise evaluation of `snapChannelLipConst` on `serviceNeg`. -/
@[simp, grind =]
theorem snapChannelLipConst_serviceNeg
    (muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ) :
    snapChannelLipConst muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL
        .serviceNeg = ‖muNeg‖₊ := by rfl

/-- Pointwise evaluation of `snapChannelLipConst` on `attrition`. -/
@[simp, grind =]
theorem snapChannelLipConst_attrition
    (muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ) :
    snapChannelLipConst muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL
        .attrition = ‖gamma‖₊ := by rfl

private lemma abs_max_sub_le (u v c : ℝ) : |max (u - c) 0 - max (v - c) 0| ≤ |u - v| := by
  simpa [sub_sub_sub_cancel_right] using abs_max_sub_max_le_abs (u - c) (v - c) 0

private lemma abs_min_sub_le (u v c : ℝ) : |min u c - min v c| ≤ |u - v| := by
  cases le_total u c <;> cases le_total v c <;>
    simp only [min_eq_left, min_eq_right, *] <;>
    rw [abs_le] <;> constructor <;> linarith [le_abs_self (u - v), neg_le_abs (u - v)]

private lemma abs_min_max_sub_le (u v c : ℝ) :
    |min (max u 0) c - min (max v 0) c| ≤ |u - v| :=
  (abs_min_sub_le (max u 0) (max v 0) c).trans (abs_max_sub_max_le_abs u v 0)

private lemma abs_mul_le_of_le (a : ℝ) {u d : ℝ} (hu : |u| ≤ d) : |a * u| ≤ |a| * d := by
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left hu (abs_nonneg a)

private lemma coord_dist_le (x y : ℝ × ℝ × ℝ × ℝ) :
    |x.1 - y.1| ≤ dist x y ∧ |x.2.1 - y.2.1| ≤ dist x y ∧
      |x.2.2.1 - y.2.2.1| ≤ dist x y ∧ |x.2.2.2 - y.2.2.2| ≤ dist x y := by
  have h1 : |x.1 - y.1| ≤ dist x y := by simp [Prod.dist_eq, Real.dist_eq]
  have h2_tail : dist x.2 y.2 ≤ dist x y := by simp [Prod.dist_eq]
  have h2_loc : |x.2.1 - y.2.1| ≤ dist x.2 y.2 := by simp [Prod.dist_eq, Real.dist_eq]
  have h3_tail_loc : dist x.2.2 y.2.2 ≤ dist x.2 y.2 := by simp [Prod.dist_eq]
  have h3_tail : dist x.2.2 y.2.2 ≤ dist x y := h3_tail_loc.trans h2_tail
  have h3_loc : |x.2.2.1 - y.2.2.1| ≤ dist x.2.2 y.2.2 := by simp [Prod.dist_eq, Real.dist_eq]
  have h4_loc : |x.2.2.2 - y.2.2.2| ≤ dist x.2.2 y.2.2 := by simp [Prod.dist_eq, Real.dist_eq]
  exact ⟨h1, h2_loc.trans h2_tail, h3_loc.trans h3_tail, h4_loc.trans h3_tail⟩

/-- Each channel of `snapChannelRate` is globally Lipschitz on `ℝ × ℝ × ℝ × ℝ` with constant
`snapChannelLipConst`. -/
theorem lipschitzWith_snapChannelRate
    (lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ)
    (ch : SnapChannel) :
    LipschitzWith
      (snapChannelLipConst muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL ch)
      (snapChannelRate lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL ch) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  obtain ⟨h1, h2, h3, h4⟩ := coord_dist_le x y
  cases ch <;> simp only [snapChannelRate_def, snapChannelLipConst_def, Real.dist_eq,
    NNReal.coe_zero, zero_mul, sub_self, abs_zero, le_rfl, coe_nnNorm, Real.norm_eq_abs,
    ← mul_sub, abs_mul]
  · exact mul_le_mul_of_nonneg_left
      ((abs_max_sub_max_le_abs x.2.1 y.2.1 0).trans h2) (abs_nonneg _)
  · exact mul_le_mul_of_nonneg_left
      ((abs_max_sub_max_le_abs x.2.2.1 y.2.2.1 0).trans h3) (abs_nonneg _)
  · exact mul_le_mul_of_nonneg_left
      ((abs_max_sub_max_le_abs x.2.2.2 y.2.2.2 0).trans h4) (abs_nonneg _)
  · exact mul_le_mul_of_nonneg_left ((abs_max_sub_le x.1 y.1 c).trans h1) (abs_nonneg _)
  · exact mul_le_mul_of_nonneg_left ((abs_max_sub_le x.1 y.1 c).trans h1) (abs_nonneg _)
  · exact mul_le_mul_of_nonneg_left ((abs_max_sub_le x.1 y.1 c).trans h1) (abs_nonneg _)
  · exact mul_le_mul_of_nonneg_left ((abs_min_max_sub_le x.1 y.1 c).trans h1) (abs_nonneg _)
  · exact mul_le_mul_of_nonneg_left ((abs_min_max_sub_le x.1 y.1 c).trans h1) (abs_nonneg _)
  · exact mul_le_mul_of_nonneg_left
      ((abs_max_sub_max_le_abs x.2.1 y.2.1 0).trans h2) (abs_nonneg _)

/-- Explicit global Lipschitz constant for the deterministic fluid vector field `snapFluidField`
on `ℝ × ℝ × ℝ × ℝ`. -/
noncomputable def snapFluidLipConst
    (muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ) : ℝ≥0 :=
  (‖deltaB‖₊ + ‖deltaS‖₊ + ‖deltaL‖₊ + ‖thetaA + thetaS + thetaL‖₊ + ‖muPos + muNeg‖₊) +
    (‖muPos‖₊ + ‖deltaB + gamma‖₊) + (‖thetaS‖₊ + ‖deltaS‖₊) +
    (‖muNeg‖₊ + ‖thetaL‖₊ + ‖deltaL‖₊)

/-- Function-level unfolding equation for `snapFluidLipConst`. -/
theorem snapFluidLipConst_def :
    snapFluidLipConst =
      fun muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL ↦
        (‖deltaB‖₊ + ‖deltaS‖₊ + ‖deltaL‖₊ + ‖thetaA + thetaS + thetaL‖₊ + ‖muPos + muNeg‖₊) +
          (‖muPos‖₊ + ‖deltaB + gamma‖₊) + (‖thetaS‖₊ + ‖deltaS‖₊) +
          (‖muNeg‖₊ + ‖thetaL‖₊ + ‖deltaL‖₊) := by rfl

/-- Pointwise evaluation of `snapFluidLipConst`. -/
@[simp, grind =]
theorem snapFluidLipConst_apply
    (muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ) :
    snapFluidLipConst muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL =
      (‖deltaB‖₊ + ‖deltaS‖₊ + ‖deltaL‖₊ + ‖thetaA + thetaS + thetaL‖₊ + ‖muPos + muNeg‖₊) +
        (‖muPos‖₊ + ‖deltaB + gamma‖₊) + (‖thetaS‖₊ + ‖deltaS‖₊) +
        (‖muNeg‖₊ + ‖thetaL‖₊ + ‖deltaL‖₊) := by rfl

/-- The deterministic SNAP fluid vector field `snapFluidField` is globally Lipschitz on
`ℝ × ℝ × ℝ × ℝ`. -/
theorem lipschitzWith_snapFluidField
    (lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ) :
    LipschitzWith
      (snapFluidLipConst muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL)
      (snapFluidField lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  obtain ⟨h1, h2, h3, h4⟩ := coord_dist_le x y
  have hd : dist x y ≥ 0 := dist_nonneg
  have hmax : |max (x.1 - c) 0 - max (y.1 - c) 0| ≤ dist x y :=
    (abs_max_sub_le x.1 y.1 c).trans h1
  have hmin : |min x.1 c - min y.1 c| ≤ dist x y := (abs_min_sub_le x.1 y.1 c).trans h1
  let K : ℝ := (snapFluidLipConst muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ)
  have hK_eq : K =
      (|deltaB| + |deltaS| + |deltaL| + |thetaA + thetaS + thetaL| + |muPos + muNeg|) +
        (|muPos| + |deltaB + gamma|) + (|thetaS| + |deltaS|) +
        (|muNeg| + |thetaL| + |deltaL|) := by
    simp [K, snapFluidLipConst_apply, Real.norm_eq_abs, add_assoc]
  rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
  simp only [Real.dist_eq, snapFluidField_fst, snapFluidField_snd_fst,
    snapFluidField_snd_snd_fst, snapFluidField_snd_snd_snd]
  have hc1 :
      |(lam + deltaB * x.2.1 + deltaS * x.2.2.1 + deltaL * x.2.2.2
          - (thetaA + thetaS + thetaL) * max (x.1 - c) 0 - (muPos + muNeg) * min x.1 c) -
        (lam + deltaB * y.2.1 + deltaS * y.2.2.1 + deltaL * y.2.2.2
          - (thetaA + thetaS + thetaL) * max (y.1 - c) 0 - (muPos + muNeg) * min y.1 c)| ≤
      (|deltaB| + |deltaS| + |deltaL| + |thetaA + thetaS + thetaL| + |muPos + muNeg|) *
        dist x y := by
    set e1 := deltaB * (x.2.1 - y.2.1)
    set e2 := deltaS * (x.2.2.1 - y.2.2.1)
    set e3 := deltaL * (x.2.2.2 - y.2.2.2)
    set e4 := -((thetaA + thetaS + thetaL) * (max (x.1 - c) 0 - max (y.1 - c) 0))
    set e5 := -((muPos + muNeg) * (min x.1 c - min y.1 c))
    have hrew :
        (lam + deltaB * x.2.1 + deltaS * x.2.2.1 + deltaL * x.2.2.2
            - (thetaA + thetaS + thetaL) * max (x.1 - c) 0 - (muPos + muNeg) * min x.1 c) -
          (lam + deltaB * y.2.1 + deltaS * y.2.2.1 + deltaL * y.2.2.2
            - (thetaA + thetaS + thetaL) * max (y.1 - c) 0 - (muPos + muNeg) * min y.1 c) =
        ((e1 + e2) + e3) + (e4 + e5) := by
      dsimp only [e1, e2, e3, e4, e5]; ring
    rw [hrew]
    have b1 : |e1| ≤ |deltaB| * dist x y := abs_mul_le_of_le deltaB h2
    have b2 : |e2| ≤ |deltaS| * dist x y := abs_mul_le_of_le deltaS h3
    have b3 : |e3| ≤ |deltaL| * dist x y := abs_mul_le_of_le deltaL h4
    have b4 : |e4| ≤ |thetaA + thetaS + thetaL| * dist x y := by
      dsimp only [e4]; rw [abs_neg]; exact abs_mul_le_of_le (thetaA + thetaS + thetaL) hmax
    have b5 : |e5| ≤ |muPos + muNeg| * dist x y := by
      dsimp only [e5]; rw [abs_neg]; exact abs_mul_le_of_le (muPos + muNeg) hmin
    have s12 := abs_add_le e1 e2
    have s123 := abs_add_le (e1 + e2) e3
    have s45 := abs_add_le e4 e5
    have s_all := abs_add_le ((e1 + e2) + e3) (e4 + e5)
    linarith
  have hc2 :
      |(muPos * min x.1 c - (deltaB + gamma) * x.2.1) -
        (muPos * min y.1 c - (deltaB + gamma) * y.2.1)| ≤
      (|muPos| + |deltaB + gamma|) * dist x y := by
    set e1 := muPos * (min x.1 c - min y.1 c)
    set e2 := -((deltaB + gamma) * (x.2.1 - y.2.1))
    have hrew : (muPos * min x.1 c - (deltaB + gamma) * x.2.1) -
        (muPos * min y.1 c - (deltaB + gamma) * y.2.1) = e1 + e2 := by
      dsimp only [e1, e2]; ring
    rw [hrew]
    have b1 : |e1| ≤ |muPos| * dist x y := abs_mul_le_of_le muPos hmin
    have b2 : |e2| ≤ |deltaB + gamma| * dist x y := by
      dsimp only [e2]; rw [abs_neg]; exact abs_mul_le_of_le (deltaB + gamma) h2
    linarith [abs_add_le e1 e2]
  have hc3 :
      |(thetaS * max (x.1 - c) 0 - deltaS * x.2.2.1) -
        (thetaS * max (y.1 - c) 0 - deltaS * y.2.2.1)| ≤
      (|thetaS| + |deltaS|) * dist x y := by
    set e1 := thetaS * (max (x.1 - c) 0 - max (y.1 - c) 0)
    set e2 := -(deltaS * (x.2.2.1 - y.2.2.1))
    have hrew : (thetaS * max (x.1 - c) 0 - deltaS * x.2.2.1) -
        (thetaS * max (y.1 - c) 0 - deltaS * y.2.2.1) = e1 + e2 := by
      dsimp only [e1, e2]; ring
    rw [hrew]
    have b1 : |e1| ≤ |thetaS| * dist x y := abs_mul_le_of_le thetaS hmax
    have b2 : |e2| ≤ |deltaS| * dist x y := by
      dsimp only [e2]; rw [abs_neg]; exact abs_mul_le_of_le deltaS h3
    linarith [abs_add_le e1 e2]
  have hc4 :
      |(muNeg * min x.1 c + thetaL * max (x.1 - c) 0 - deltaL * x.2.2.2) -
        (muNeg * min y.1 c + thetaL * max (y.1 - c) 0 - deltaL * y.2.2.2)| ≤
      (|muNeg| + |thetaL| + |deltaL|) * dist x y := by
    set e1 := muNeg * (min x.1 c - min y.1 c)
    set e2 := thetaL * (max (x.1 - c) 0 - max (y.1 - c) 0)
    set e3 := -(deltaL * (x.2.2.2 - y.2.2.2))
    have hrew : (muNeg * min x.1 c + thetaL * max (x.1 - c) 0 - deltaL * x.2.2.2) -
        (muNeg * min y.1 c + thetaL * max (y.1 - c) 0 - deltaL * y.2.2.2) =
        (e1 + e2) + e3 := by
      dsimp only [e1, e2, e3]; ring
    rw [hrew]
    have b1 : |e1| ≤ |muNeg| * dist x y := abs_mul_le_of_le muNeg hmin
    have b2 : |e2| ≤ |thetaL| * dist x y := abs_mul_le_of_le thetaL hmax
    have b3 : |e3| ≤ |deltaL| * dist x y := by
      dsimp only [e3]; rw [abs_neg]; exact abs_mul_le_of_le deltaL h4
    linarith [abs_add_le e1 e2, abs_add_le (e1 + e2) e3]
  have hnonneg1 : 0 ≤ (|deltaB| + |deltaS| + |deltaL| + |thetaA + thetaS + thetaL| +
      |muPos + muNeg|) * dist x y := by positivity
  have hnonneg2 : 0 ≤ (|muPos| + |deltaB + gamma|) * dist x y := by positivity
  have hnonneg3 : 0 ≤ (|thetaS| + |deltaS|) * dist x y := by positivity
  have hnonneg4 : 0 ≤ (|muNeg| + |thetaL| + |deltaL|) * dist x y := by positivity
  change max _ (max _ (max _ _)) ≤ K * dist x y
  rw [hK_eq]
  refine max_le (hc1.trans (by linarith)) (max_le (hc2.trans (by linarith))
    (max_le (hc3.trans (by linarith)) (hc4.trans (by linarith))))

/-- Agreement of the state-clamped channel intensities `snapChannelRate` with the unclamped queue,
enrolled, and orbit intensities on the nonnegative orthant `[0, ∞)^4`. -/
theorem snapChannelRate_eq_unclamped_of_nonneg
    (lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ)
    {x : ℝ × ℝ × ℝ × ℝ} (hx1 : 0 ≤ x.1) (hx2 : 0 ≤ x.2.1) (hx3 : 0 ≤ x.2.2.1)
    (hx4 : 0 ≤ x.2.2.2) :
    let r := snapChannelRate lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL
    r .freshArrival x = lam ∧
      r .recertB x = deltaB * x.2.1 ∧
      r .redialS x = deltaS * x.2.2.1 ∧
      r .redialL x = deltaL * x.2.2.2 ∧
      r .abandonA x = thetaA * max (x.1 - c) 0 ∧
      r .abandonS x = thetaS * max (x.1 - c) 0 ∧
      r .abandonL x = thetaL * max (x.1 - c) 0 ∧
      r .servicePos x = muPos * min x.1 c ∧
      r .serviceNeg x = muNeg * min x.1 c ∧
      r .attrition x = gamma * x.2.1 := by
  dsimp only
  simp [max_eq_left hx1, max_eq_left hx2, max_eq_left hx3, max_eq_left hx4]

private lemma poissonNetworkDrift_snap_coords
    (lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ)
    (z : ℝ × ℝ × ℝ × ℝ) :
    let F := poissonNetworkDrift snapJumpVec
      (snapChannelRate lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL)
    (F z).1 = lam + deltaB * max z.2.1 0 + deltaS * max z.2.2.1 0 + deltaL * max z.2.2.2 0 -
        (thetaA + thetaS + thetaL) * max (z.1 - c) 0 -
        (muPos + muNeg) * min (max z.1 0) c ∧
      (F z).2.1 = muPos * min (max z.1 0) c - (deltaB + gamma) * max z.2.1 0 ∧
      (F z).2.2.1 = thetaS * max (z.1 - c) 0 - deltaS * max z.2.2.1 0 ∧
      (F z).2.2.2 = muNeg * min (max z.1 0) c + thetaL * max (z.1 - c) 0 -
        deltaL * max z.2.2.2 0 := by
  dsimp only
  rw [poissonNetworkDrift_apply, sum_snapChannel]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [snapChannelRate_def, snapJumpVec_def] <;> ring

/-- On the nonnegative state orthant `[0, ∞)^4`, the Markovian network drift
`poissonNetworkDrift snapJumpVec (snapChannelRate ...)` coincides identically with
`snapFluidField`. -/
theorem poissonNetworkDrift_snap_eq_snapFluidField_of_nonneg
    (lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ)
    {x : ℝ × ℝ × ℝ × ℝ} (hx1 : 0 ≤ x.1) (hx2 : 0 ≤ x.2.1) (hx3 : 0 ≤ x.2.2.1)
    (hx4 : 0 ≤ x.2.2.2) :
    poissonNetworkDrift snapJumpVec
        (snapChannelRate lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL) x =
      snapFluidField lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL x := by
  obtain ⟨hc1, hc2, hc3, hc4⟩ := poissonNetworkDrift_snap_coords
    lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL x
  rw [Prod.ext_iff, Prod.ext_iff, Prod.ext_iff, hc1, hc2, hc3, hc4,
    max_eq_left hx1, max_eq_left hx2, max_eq_left hx3, max_eq_left hx4]
  simp only [snapFluidField_fst, snapFluidField_snd_fst, snapFluidField_snd_snd_fst,
    snapFluidField_snd_snd_snd, and_self]

/-- Competing-clock superposition and Poisson thinning identities across enrolled departures
(recertification vs. attrition), waiting-caller abandonments (permanent loss vs. short/long redial
orbits), and completed calls (successful enrollment vs. unsuccessful reconnect orbit). -/
theorem snap_thinning_split_identities
    (lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ)
    {x : ℝ × ℝ × ℝ × ℝ} (hx1 : 0 ≤ x.1) (hx2 : 0 ≤ x.2.1)
    (hgb : gamma + deltaB ≠ 0) (htheta : totalAbandonRate thetaA thetaS thetaL ≠ 0)
    (hmu : totalServiceRate muPos muNeg ≠ 0) :
    let r := snapChannelRate lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL
    let θ := totalAbandonRate thetaA thetaS thetaL
    let μ := totalServiceRate muPos muNeg
    (r .recertB x + r .attrition x = (deltaB + gamma) * x.2.1 ∧
      gamma / (gamma + deltaB) + deltaB / (gamma + deltaB) = 1 ∧
      r .attrition x = (gamma / (gamma + deltaB)) * (r .recertB x + r .attrition x) ∧
      r .recertB x = (deltaB / (gamma + deltaB)) * (r .recertB x + r .attrition x)) ∧
    (r .abandonA x + r .abandonS x + r .abandonL x = θ * max (x.1 - c) 0 ∧
      thetaA / θ + thetaS / θ + thetaL / θ = 1 ∧
      r .abandonA x = (thetaA / θ) * (θ * max (x.1 - c) 0) ∧
      r .abandonS x = (thetaS / θ) * (θ * max (x.1 - c) 0) ∧
      r .abandonL x = (thetaL / θ) * (θ * max (x.1 - c) 0)) ∧
    (r .servicePos x + r .serviceNeg x = μ * min x.1 c ∧
      muPos / μ + muNeg / μ = 1 ∧
      r .servicePos x = (muPos / μ) * (μ * min x.1 c) ∧
      r .serviceNeg x = (muNeg / μ) * (μ * min x.1 c)) := by
  dsimp only
  simp only [snapChannelRate_recertB, snapChannelRate_attrition, snapChannelRate_abandonA,
    snapChannelRate_abandonS, snapChannelRate_abandonL, snapChannelRate_servicePos,
    snapChannelRate_serviceNeg, max_eq_left hx1, max_eq_left hx2]
  have hθ_def : totalAbandonRate thetaA thetaS thetaL = thetaA + thetaS + thetaL :=
    totalAbandonRate_apply _ _ _
  have hμ_def : totalServiceRate muPos muNeg = muPos + muNeg :=
    totalServiceRate_apply _ _
  refine ⟨⟨by ring, ?_, ?_, ?_⟩, ⟨by rw [hθ_def]; ring, ?_, ?_, ?_, ?_⟩,
    ⟨by rw [hμ_def]; ring, ?_, ?_, ?_⟩⟩
  · rw [← add_div, div_self hgb]
  · field_simp [hgb]; ring
  · field_simp [hgb]; ring
  · rw [← add_div, ← add_div, ← hθ_def, div_self htheta]
  · field_simp [htheta]
  · field_simp [htheta]
  · field_simp [htheta]
  · rw [← add_div, ← hμ_def, div_self hmu]
  · field_simp [hmu]
  · field_simp [hmu]

/-! ### Global Well-Posedness and Positive Orthant Invariance of the Fluid ODE -/

private lemma nonneg_of_hasDerivWithinAt_Icc_of_neg_imp_nonneg {φ φ' : ℝ → ℝ} {T : ℝ}
    (h0 : 0 ≤ φ 0)
    (hderiv : ∀ s ∈ Icc 0 T, HasDerivWithinAt φ (φ' s) (Icc 0 T) s)
    (hneg : ∀ s ∈ Icc 0 T, φ s < 0 → 0 ≤ φ' s) :
    ∀ t ∈ Icc 0 T, 0 ≤ φ t := by
  intro t ht
  by_contra hlt
  push Not at hlt
  have hIcc_sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hcont : ContinuousOn φ (Icc 0 t) := fun s hs ↦
    ((hderiv s (hIcc_sub hs)).mono hIcc_sub).continuousWithinAt
  let S : Set ℝ := Icc 0 t ∩ φ ⁻¹' Ici 0
  have hS_closed : IsClosed S :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, ht.1⟩, h0⟩
  have hS_bdd : BddAbove S := ⟨t, fun s hs ↦ hs.1.2⟩
  set s₀ : ℝ := sSup S
  have hs₀_mem : s₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hmono : MonotoneOn φ (Icc s₀ t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := φ') (convex_Icc s₀ t)
      (hcont.mono (Icc_subset_Icc_left hs₀_mem.1.1)) (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · rw [interior_Icc] at hu
      have hu_T : u ∈ Icc 0 T := ⟨hs₀_mem.1.1.trans hu.1.le, hu.2.le.trans ht.2⟩
      exact (hderiv u hu_T).mono
        ((interior_subset).trans ((Icc_subset_Icc_left hs₀_mem.1.1).trans hIcc_sub))
    · rw [interior_Icc] at hu
      have hu_t : u ∈ Icc 0 t := ⟨hs₀_mem.1.1.trans hu.1.le, hu.2.le⟩
      have hφu_neg : φ u < 0 := by
        by_contra hnn
        push Not at hnn
        exact not_le_of_gt hu.1 (le_csSup hS_bdd ⟨hu_t, hnn⟩)
      exact hneg u (hIcc_sub hu_t) hφu_neg
  have hle : φ s₀ ≤ φ t :=
    hmono ⟨le_rfl, hs₀_mem.1.2⟩ ⟨hs₀_mem.1.2, le_rfl⟩ hs₀_mem.1.2
  have hs₀_nn : 0 ≤ φ s₀ := hs₀_mem.2
  linarith

/-- Canonical global trajectory `(q(t), b(t), r_S(t), r_L(t))` on `[0, ∞)` of the deterministic
four-station SNAP fluid ODE system starting from initial state `x₀`. -/
noncomputable def snapFluidFlow
    (lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ)
    (x₀ : ℝ × ℝ × ℝ × ℝ) : ℝ → ℝ × ℝ × ℝ × ℝ :=
  globalAutonomousFlow
    (snapFluidField lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL) x₀

/-- Function-level unfolding equation for `snapFluidFlow`. -/
theorem snapFluidFlow_def :
    snapFluidFlow =
      fun lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL x₀ ↦
        globalAutonomousFlow
          (snapFluidField lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL) x₀ :=
  by rfl

/-- Pointwise relation between `snapFluidFlow` and `globalAutonomousFlow`. -/
theorem snapFluidFlow_apply
    (lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ)
    (x₀ : ℝ × ℝ × ℝ × ℝ) (t : ℝ) :
    snapFluidFlow lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL x₀ t =
      globalAutonomousFlow
        (snapFluidField lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL)
        x₀ t := by rfl

/-- Initial-condition evaluation `snapFluidFlow ... x₀ 0 = x₀`. -/
@[simp, grind =]
theorem snapFluidFlow_zero
    (lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ)
    (x₀ : ℝ × ℝ × ℝ × ℝ) :
    snapFluidFlow lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL x₀ 0 = x₀ :=
  globalAutonomousFlow_zero _ x₀

/-- Global ODE existence on `[0, ∞)`: for any parameters and initial state `x₀`,
`snapFluidFlow` is a global ODE solution of `snapFluidField` on `[0, ∞)`. -/
theorem isGlobalODESolutionIci_snapFluidFlow
    (lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ)
    (x₀ : ℝ × ℝ × ℝ × ℝ) :
    IsGlobalODESolutionIci
      (fun _ ↦ snapFluidField lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL)
      x₀ (snapFluidFlow lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL x₀) :=
  isGlobalODESolutionIci_globalAutonomousFlow
    (lipschitzWith_snapFluidField
      lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL) x₀

/-- Global ODE uniqueness on `[0, ∞)`: any global ODE solution `y` of `snapFluidField` starting at
`x₀` coincides with `snapFluidFlow` at every `t ≥ 0`. -/
theorem eqOn_snapFluidFlow
    {lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    {x₀ : ℝ × ℝ × ℝ × ℝ} {y : ℝ → ℝ × ℝ × ℝ × ℝ}
    (hy : IsGlobalODESolutionIci
      (fun _ ↦ snapFluidField lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL)
      x₀ y) :
    EqOn y
      (snapFluidFlow lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL x₀)
      (Ici 0) :=
  eqOn_globalAutonomousFlow
    (lipschitzWith_snapFluidField
      lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL) hy

private lemma hasDerivWithinAt_coords {y : ℝ → ℝ × ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ × ℝ}
    {S : Set ℝ} {s : ℝ} (h : HasDerivWithinAt y v S s) :
    HasDerivWithinAt (fun r ↦ (y r).1) v.1 S s ∧
      HasDerivWithinAt (fun r ↦ (y r).2.1) v.2.1 S s ∧
      HasDerivWithinAt (fun r ↦ (y r).2.2.1) v.2.2.1 S s ∧
      HasDerivWithinAt (fun r ↦ (y r).2.2.2) v.2.2.2 S s := by
  have h1 : HasDerivWithinAt (Prod.fst ∘ y) v.1 S s :=
    hasFDerivAt_fst.comp_hasDerivWithinAt s h
  have ht1 : HasDerivWithinAt (Prod.snd ∘ y) v.2 S s :=
    hasFDerivAt_snd.comp_hasDerivWithinAt s h
  have h2 : HasDerivWithinAt (Prod.fst ∘ (Prod.snd ∘ y)) v.2.1 S s :=
    hasFDerivAt_fst.comp_hasDerivWithinAt s ht1
  have ht2 : HasDerivWithinAt (Prod.snd ∘ (Prod.snd ∘ y)) v.2.2 S s :=
    hasFDerivAt_snd.comp_hasDerivWithinAt s ht1
  have h3 : HasDerivWithinAt (Prod.fst ∘ (Prod.snd ∘ (Prod.snd ∘ y))) v.2.2.1 S s :=
    hasFDerivAt_fst.comp_hasDerivWithinAt s ht2
  have h4 : HasDerivWithinAt (Prod.snd ∘ (Prod.snd ∘ (Prod.snd ∘ y))) v.2.2.2 S s :=
    hasFDerivAt_snd.comp_hasDerivWithinAt s ht2
  exact ⟨h1, h2, h3, h4⟩

/-- Componentwise differential equations satisfied by `snapFluidFlow` on `[0, ∞)` for the call
center queue, enrolled beneficiary pool, short redial orbit, and long redial orbit. -/
theorem snapFluidFlow_ode_system
    (lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ)
    (x₀ : ℝ × ℝ × ℝ × ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let z := snapFluidFlow lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL x₀
    let θ := totalAbandonRate thetaA thetaS thetaL
    let μ := totalServiceRate muPos muNeg
    HasDerivWithinAt (fun s ↦ (z s).1)
        (lam + deltaB * (z t).2.1 + deltaS * (z t).2.2.1 + deltaL * (z t).2.2.2 -
          θ * max ((z t).1 - c) 0 - μ * min (z t).1 c) (Ici 0) t ∧
      HasDerivWithinAt (fun s ↦ (z s).2.1)
        (muPos * min (z t).1 c - (deltaB + gamma) * (z t).2.1) (Ici 0) t ∧
      HasDerivWithinAt (fun s ↦ (z s).2.2.1)
        (thetaS * max ((z t).1 - c) 0 - deltaS * (z t).2.2.1) (Ici 0) t ∧
      HasDerivWithinAt (fun s ↦ (z s).2.2.2)
        (muNeg * min (z t).1 c + thetaL * max ((z t).1 - c) 0 - deltaL * (z t).2.2.2)
        (Ici 0) t := by
  dsimp only
  obtain ⟨h1, h2, h3, h4⟩ := hasDerivWithinAt_coords ((isGlobalODESolutionIci_snapFluidFlow
    lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL x₀).hasDerivWithinAt ht)
  rw [snapFluidField_fst] at h1
  rw [snapFluidField_snd_fst] at h2
  rw [snapFluidField_snd_snd_fst] at h3
  rw [snapFluidField_snd_snd_snd] at h4
  rw [totalAbandonRate_apply, totalServiceRate_apply]
  exact ⟨h1, h2, h3, h4⟩

private theorem clampedFlow_nonneg_of_nonneg
    {lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hlam : 0 ≤ lam) (hc : 0 ≤ c) (hmuPos : 0 ≤ muPos) (hmuNeg : 0 ≤ muNeg)
    (hdeltaB : 0 ≤ deltaB) (hdeltaS : 0 ≤ deltaS) (hdeltaL : 0 ≤ deltaL)
    (hthetaS : 0 ≤ thetaS) (hthetaL : 0 ≤ thetaL)
    {x₀ : ℝ × ℝ × ℝ × ℝ} (hx1 : 0 ≤ x₀.1) (hx2 : 0 ≤ x₀.2.1) (hx3 : 0 ≤ x₀.2.2.1)
    (hx4 : 0 ≤ x₀.2.2.2) {t : ℝ} (ht : 0 ≤ t) :
    let y := globalAutonomousFlow
      (poissonNetworkDrift snapJumpVec
        (snapChannelRate lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL)) x₀
    0 ≤ (y t).1 ∧ 0 ≤ (y t).2.1 ∧ 0 ≤ (y t).2.2.1 ∧ 0 ≤ (y t).2.2.2 := by
  dsimp only
  set F := poissonNetworkDrift snapJumpVec
    (snapChannelRate lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL)
  set y := globalAutonomousFlow F x₀
  have hF_lip := lipschitzWith_poissonNetworkDrift snapJumpVec
    (lipschitzWith_snapChannelRate
      lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL)
  have hy : IsGlobalODESolutionIci (fun _ ↦ F) x₀ y :=
    isGlobalODESolutionIci_globalAutonomousFlow hF_lip x₀
  have hy0 : y 0 = x₀ := hy.apply_zero
  have ht_mem : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
  have hF_coords := poissonNetworkDrift_snap_coords
    lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL
  have hd_all : ∀ s ∈ Icc 0 t,
      HasDerivWithinAt (fun r ↦ (y r).1) (F (y s)).1 (Icc 0 t) s ∧
        HasDerivWithinAt (fun r ↦ (y r).2.1) (F (y s)).2.1 (Icc 0 t) s ∧
        HasDerivWithinAt (fun r ↦ (y r).2.2.1) (F (y s)).2.2.1 (Icc 0 t) s ∧
        HasDerivWithinAt (fun r ↦ (y r).2.2.2) (F (y s)).2.2.2 (Icc 0 t) s :=
    fun s hs ↦ hasDerivWithinAt_coords (hy.hasDerivWithinAt_Icc t hs)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine nonneg_of_hasDerivWithinAt_Icc_of_neg_imp_nonneg (by simpa [hy0] using hx1)
      (fun s hs ↦ (hd_all s hs).1) (fun s _ hneg ↦ ?_) t ht_mem
    rw [(hF_coords (y s)).1, max_eq_right (by linarith : (y s).1 - c ≤ 0),
      max_eq_right hneg.le, min_eq_left hc]
    have hb : 0 ≤ deltaB * max (y s).2.1 0 := mul_nonneg hdeltaB (le_max_right _ _)
    have hsS : 0 ≤ deltaS * max (y s).2.2.1 0 := mul_nonneg hdeltaS (le_max_right _ _)
    have hsL : 0 ≤ deltaL * max (y s).2.2.2 0 := mul_nonneg hdeltaL (le_max_right _ _)
    linarith
  · refine nonneg_of_hasDerivWithinAt_Icc_of_neg_imp_nonneg (by simpa [hy0] using hx2)
      (fun s hs ↦ (hd_all s hs).2.1) (fun s _ hneg ↦ ?_) t ht_mem
    rw [(hF_coords (y s)).2.1, max_eq_right hneg.le]
    have hserv : 0 ≤ muPos * min (max (y s).1 0) c :=
      mul_nonneg hmuPos (le_min (le_max_right _ _) hc)
    linarith
  · refine nonneg_of_hasDerivWithinAt_Icc_of_neg_imp_nonneg (by simpa [hy0] using hx3)
      (fun s hs ↦ (hd_all s hs).2.2.1) (fun s _ hneg ↦ ?_) t ht_mem
    rw [(hF_coords (y s)).2.2.1, max_eq_right hneg.le]
    have hab : 0 ≤ thetaS * max ((y s).1 - c) 0 := mul_nonneg hthetaS (le_max_right _ _)
    linarith
  · refine nonneg_of_hasDerivWithinAt_Icc_of_neg_imp_nonneg (by simpa [hy0] using hx4)
      (fun s hs ↦ (hd_all s hs).2.2.2) (fun s _ hneg ↦ ?_) t ht_mem
    rw [(hF_coords (y s)).2.2.2, max_eq_right hneg.le]
    have hserv : 0 ≤ muNeg * min (max (y s).1 0) c :=
      mul_nonneg hmuNeg (le_min (le_max_right _ _) hc)
    have hab : 0 ≤ thetaL * max ((y s).1 - c) 0 := mul_nonneg hthetaL (le_max_right _ _)
    linarith

/-- When server capacity, arrival/inflow rates, and initial coordinates are nonnegative, the
global autonomous flow of the state-clamped network drift `poissonNetworkDrift snapJumpVec
(snapChannelRate ...)` coincides with `snapFluidFlow` on `[0, ∞)`. -/
theorem eqOn_clampedFlow_snapFluidFlow_of_nonneg
    {lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hlam : 0 ≤ lam) (hc : 0 ≤ c) (hmuPos : 0 ≤ muPos) (hmuNeg : 0 ≤ muNeg)
    (hdeltaB : 0 ≤ deltaB) (hdeltaS : 0 ≤ deltaS) (hdeltaL : 0 ≤ deltaL)
    (hthetaS : 0 ≤ thetaS) (hthetaL : 0 ≤ thetaL)
    {x₀ : ℝ × ℝ × ℝ × ℝ} (hx1 : 0 ≤ x₀.1) (hx2 : 0 ≤ x₀.2.1) (hx3 : 0 ≤ x₀.2.2.1)
    (hx4 : 0 ≤ x₀.2.2.2) :
    EqOn
      (globalAutonomousFlow
        (poissonNetworkDrift snapJumpVec
          (snapChannelRate lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL)) x₀)
      (snapFluidFlow lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL x₀)
      (Ici 0) := by
  set F_clamp := poissonNetworkDrift snapJumpVec
    (snapChannelRate lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL)
  set y := globalAutonomousFlow F_clamp x₀
  have hF_lip := lipschitzWith_poissonNetworkDrift snapJumpVec
    (lipschitzWith_snapChannelRate
      lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL)
  have hy_clamp : IsGlobalODESolutionIci (fun _ ↦ F_clamp) x₀ y :=
    isGlobalODESolutionIci_globalAutonomousFlow hF_lip x₀
  refine eqOn_snapFluidFlow (isGlobalODESolutionIci_iff.mpr ⟨hy_clamp.continuousOn,
    hy_clamp.apply_zero, fun t ht ↦ ?_⟩)
  obtain ⟨hy1, hy2, hy3, hy4⟩ := clampedFlow_nonneg_of_nonneg (gamma := gamma) (thetaA := thetaA)
    hlam hc hmuPos hmuNeg hdeltaB hdeltaS hdeltaL hthetaS hthetaL hx1 hx2 hx3 hx4 ht
  have heq : F_clamp (y t) =
      snapFluidField lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL (y t) :=
    poissonNetworkDrift_snap_eq_snapFluidField_of_nonneg
      lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL hy1 hy2 hy3 hy4
  simpa [heq] using hy_clamp.hasDerivWithinAt ht

/-- Forward invariance of the nonnegative orthant `[0, ∞)^4` under `snapFluidFlow` whenever server
capacity, inflow rates, and initial coordinates are nonnegative. -/
theorem snapFluidFlow_nonneg
    (gamma thetaA : ℝ)
    {lam c muPos muNeg deltaB deltaS deltaL thetaS thetaL : ℝ}
    (hlam : 0 ≤ lam) (hc : 0 ≤ c) (hmuPos : 0 ≤ muPos) (hmuNeg : 0 ≤ muNeg)
    (hdeltaB : 0 ≤ deltaB) (hdeltaS : 0 ≤ deltaS) (hdeltaL : 0 ≤ deltaL)
    (hthetaS : 0 ≤ thetaS) (hthetaL : 0 ≤ thetaL)
    {x₀ : ℝ × ℝ × ℝ × ℝ} (hx1 : 0 ≤ x₀.1) (hx2 : 0 ≤ x₀.2.1) (hx3 : 0 ≤ x₀.2.2.1)
    (hx4 : 0 ≤ x₀.2.2.2) {t : ℝ} (ht : 0 ≤ t) :
    let z := snapFluidFlow lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL x₀ t
    0 ≤ z.1 ∧ 0 ≤ z.2.1 ∧ 0 ≤ z.2.2.1 ∧ 0 ≤ z.2.2.2 := by
  dsimp only
  rw [← eqOn_clampedFlow_snapFluidFlow_of_nonneg (gamma := gamma) (thetaA := thetaA)
    hlam hc hmuPos hmuNeg hdeltaB hdeltaS hdeltaL hthetaS hthetaL hx1 hx2 hx3 hx4 ht]
  exact clampedFlow_nonneg_of_nonneg (gamma := gamma) (thetaA := thetaA)
    hlam hc hmuPos hmuNeg hdeltaB hdeltaS hdeltaL hthetaS hthetaL hx1 hx2 hx3 hx4 ht

/-! ### Stochastic SNAP Queueing Paths and Functional Strong Law Fluid Limit -/

/-- Sample-path time-changed Poisson integral equation for a four-station stochastic SNAP call
center process `X = (Q, B, R_S, R_L)` driven by counting paths `N : SnapChannel → ℝ → ℝ` from
initial state `x₀`. -/
def IsSnapQueueingPath
    (lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ)
    (N : SnapChannel → ℝ → ℝ) (x₀ : ℝ × ℝ × ℝ × ℝ)
    (X : ℝ → ℝ × ℝ × ℝ × ℝ) : Prop :=
  IsPoissonNetworkPath snapJumpVec
    (snapChannelRate lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL)
    N x₀ X

/-- Function-level unfolding equation for `IsSnapQueueingPath`. -/
theorem isSnapQueueingPath_def :
    IsSnapQueueingPath =
      fun lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL N x₀ X ↦
        IsPoissonNetworkPath snapJumpVec
          (snapChannelRate lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL)
          N x₀ X := by rfl

/-- Definitional characterization of `IsSnapQueueingPath` in terms of `IsPoissonNetworkPath`. -/
@[simp, grind =]
theorem isSnapQueueingPath_iff
    {lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    {N : SnapChannel → ℝ → ℝ} {x₀ : ℝ × ℝ × ℝ × ℝ} {X : ℝ → ℝ × ℝ × ℝ × ℝ} :
    IsSnapQueueingPath lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL
        N x₀ X ↔
      IsPoissonNetworkPath snapJumpVec
        (snapChannelRate lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL)
        N x₀ X := Iff.rfl

/-- Equivalence between `IsSnapQueueingPath` and càdlàg regularity plus the four explicit
station-level time-changed Poisson integral equations for `(Q(t), B(t), R_S(t), R_L(t))` whenever
the sample path `X` remains in `[0, ∞)^4` for `t ≥ 0`. -/
theorem isSnapQueueingPath_iff_stations_of_nonneg
    (lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ)
    (N : SnapChannel → ℝ → ℝ) (x₀ : ℝ × ℝ × ℝ × ℝ) {X : ℝ → ℝ × ℝ × ℝ × ℝ}
    (hX_nn : ∀ t : ℝ, 0 ≤ t →
      0 ≤ (X t).1 ∧ 0 ≤ (X t).2.1 ∧ 0 ≤ (X t).2.2.1 ∧ 0 ≤ (X t).2.2.2) :
    IsSnapQueueingPath lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL N x₀ X ↔
      IsCadlag (fun t : ℝ≥0 ↦ X (t : ℝ)) ∧
        ∀ t : ℝ, 0 ≤ t →
          (X t).1 = x₀.1 + N .freshArrival (lam * t) +
              N .recertB (∫ s in (0 : ℝ)..t, deltaB * (X s).2.1) +
              N .redialS (∫ s in (0 : ℝ)..t, deltaS * (X s).2.2.1) +
              N .redialL (∫ s in (0 : ℝ)..t, deltaL * (X s).2.2.2) -
              N .abandonA (∫ s in (0 : ℝ)..t, thetaA * max ((X s).1 - c) 0) -
              N .abandonS (∫ s in (0 : ℝ)..t, thetaS * max ((X s).1 - c) 0) -
              N .abandonL (∫ s in (0 : ℝ)..t, thetaL * max ((X s).1 - c) 0) -
              N .servicePos (∫ s in (0 : ℝ)..t, muPos * min (X s).1 c) -
              N .serviceNeg (∫ s in (0 : ℝ)..t, muNeg * min (X s).1 c) ∧
            (X t).2.1 = x₀.2.1 +
              N .servicePos (∫ s in (0 : ℝ)..t, muPos * min (X s).1 c) -
              N .recertB (∫ s in (0 : ℝ)..t, deltaB * (X s).2.1) -
              N .attrition (∫ s in (0 : ℝ)..t, gamma * (X s).2.1) ∧
            (X t).2.2.1 = x₀.2.2.1 +
              N .abandonS (∫ s in (0 : ℝ)..t, thetaS * max ((X s).1 - c) 0) -
              N .redialS (∫ s in (0 : ℝ)..t, deltaS * (X s).2.2.1) ∧
            (X t).2.2.2 = x₀.2.2.2 +
              N .serviceNeg (∫ s in (0 : ℝ)..t, muNeg * min (X s).1 c) +
              N .abandonL (∫ s in (0 : ℝ)..t, thetaL * max ((X s).1 - c) 0) -
              N .redialL (∫ s in (0 : ℝ)..t, deltaL * (X s).2.2.2) := by
  rw [isSnapQueueingPath_iff, isPoissonNetworkPath_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun t ht ↦ ?_
  have hint_fresh : ∫ _ in (0 : ℝ)..t, lam = lam * t := by
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
  have hint_recert : ∫ s in (0 : ℝ)..t, deltaB * max (X s).2.1 0 =
      ∫ s in (0 : ℝ)..t, deltaB * (X s).2.1 :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht] at hs; simp [max_eq_left (hX_nn s hs.1).2.1]
  have hint_redS : ∫ s in (0 : ℝ)..t, deltaS * max (X s).2.2.1 0 =
      ∫ s in (0 : ℝ)..t, deltaS * (X s).2.2.1 :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht] at hs; simp [max_eq_left (hX_nn s hs.1).2.2.1]
  have hint_redL : ∫ s in (0 : ℝ)..t, deltaL * max (X s).2.2.2 0 =
      ∫ s in (0 : ℝ)..t, deltaL * (X s).2.2.2 :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht] at hs; simp [max_eq_left (hX_nn s hs.1).2.2.2]
  have hint_servP : ∫ s in (0 : ℝ)..t, muPos * min (max (X s).1 0) c =
      ∫ s in (0 : ℝ)..t, muPos * min (X s).1 c :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht] at hs; simp [max_eq_left (hX_nn s hs.1).1]
  have hint_servN : ∫ s in (0 : ℝ)..t, muNeg * min (max (X s).1 0) c =
      ∫ s in (0 : ℝ)..t, muNeg * min (X s).1 c :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht] at hs; simp [max_eq_left (hX_nn s hs.1).1]
  have hint_attr : ∫ s in (0 : ℝ)..t, gamma * max (X s).2.1 0 =
      ∫ s in (0 : ℝ)..t, gamma * (X s).2.1 :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht] at hs; simp [max_eq_left (hX_nn s hs.1).2.1]
  rw [sum_snapChannel]
  simp only [snapChannelRate_freshArrival, snapChannelRate_recertB, snapChannelRate_redialS,
    snapChannelRate_redialL, snapChannelRate_abandonA, snapChannelRate_abandonS,
    snapChannelRate_abandonL, snapChannelRate_servicePos, snapChannelRate_serviceNeg,
    snapChannelRate_attrition, snapJumpVec_freshArrival, snapJumpVec_recertB,
    snapJumpVec_redialS, snapJumpVec_redialL, snapJumpVec_abandonA, snapJumpVec_abandonS,
    snapJumpVec_abandonL, snapJumpVec_servicePos, snapJumpVec_serviceNeg,
    snapJumpVec_attrition, hint_fresh, hint_recert, hint_redS, hint_redL, hint_servP,
    hint_servN, hint_attr]
  rw [Prod.ext_iff, Prod.ext_iff, Prod.ext_iff]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one,
    mul_zero, mul_neg, add_zero, zero_add]
  exact and_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    (and_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      (and_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
        ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩))

/-- Exact homogeneity identity relating fluid-scaled SNAP channel intensities to the `n`-th SNAP
network with scaled external arrival rate `lam * n` and scaled server count `c * n`. -/
theorem snapChannelRate_scaled_eq
    (lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ)
    {n : ℕ} (hn : 1 ≤ n) (ch : SnapChannel) (y : ℝ × ℝ × ℝ × ℝ) :
    (n : ℝ) *
        snapChannelRate lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL ch
          ((n : ℝ)⁻¹ • y) =
      snapChannelRate (lam * n) (c * n) muPos muNeg gamma deltaB deltaS deltaL
        thetaA thetaS thetaL ch y := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hmul_max : ∀ u : ℝ, (n : ℝ) * max ((n : ℝ)⁻¹ * u) 0 = max u 0 := fun u ↦ by
    rw [mul_max_of_nonneg _ _ hn_pos.le, mul_inv_cancel_left₀ hn_ne, mul_zero]
  have hmul_aband : (n : ℝ) * max ((n : ℝ)⁻¹ * y.1 - c) 0 = max (y.1 - c * (n : ℝ)) 0 := by
    rw [mul_max_of_nonneg _ _ hn_pos.le, mul_sub, mul_inv_cancel_left₀ hn_ne, mul_zero,
      mul_comm (n : ℝ) c]
  have hmul_serv : (n : ℝ) * min (max ((n : ℝ)⁻¹ * y.1) 0) c = min (max y.1 0) (c * (n : ℝ)) := by
    rw [mul_min_of_nonneg _ _ hn_pos.le, hmul_max, mul_comm (n : ℝ) c]
  cases ch <;> simp only [snapChannelRate_freshArrival, snapChannelRate_recertB,
    snapChannelRate_redialS, snapChannelRate_redialL, snapChannelRate_abandonA,
    snapChannelRate_abandonS, snapChannelRate_abandonL, snapChannelRate_servicePos,
    snapChannelRate_serviceNeg, snapChannelRate_attrition, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  · exact mul_comm _ _
  · rw [← mul_assoc, mul_comm (n : ℝ) deltaB, mul_assoc, hmul_max]
  · rw [← mul_assoc, mul_comm (n : ℝ) deltaS, mul_assoc, hmul_max]
  · rw [← mul_assoc, mul_comm (n : ℝ) deltaL, mul_assoc, hmul_max]
  · rw [← mul_assoc, mul_comm (n : ℝ) thetaA, mul_assoc, hmul_aband]
  · rw [← mul_assoc, mul_comm (n : ℝ) thetaS, mul_assoc, hmul_aband]
  · rw [← mul_assoc, mul_comm (n : ℝ) thetaL, mul_assoc, hmul_aband]
  · rw [← mul_assoc, mul_comm (n : ℝ) muPos, mul_assoc, hmul_serv]
  · rw [← mul_assoc, mul_comm (n : ℝ) muNeg, mul_assoc, hmul_serv]
  · rw [← mul_assoc, mul_comm (n : ℝ) gamma, mul_assoc, hmul_max]

private lemma snapChannelRate_scaled_fun_eq
    (lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    (fun ch y ↦ (n : ℝ) *
        snapChannelRate lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL ch
          ((n : ℝ)⁻¹ • y)) =
      snapChannelRate (lam * n) (c * n) muPos muNeg gamma deltaB deltaS deltaL
        thetaA thetaS thetaL := by
  funext ch y
  exact snapChannelRate_scaled_eq
    lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL hn ch y

/-- Functional strong law of large numbers fluid limit for the stochastic SNAP call center
network: as `n → ∞`, the fluid-scaled processes `n⁻¹ • X^{(n)}` of the SNAP queueing model with
external arrival rate `lam * n` and server count `c * n` converge almost surely uniformly on
`[0, T]` for every `T ≥ 0` to `snapFluidFlow`, the unique global solution on `[0, ∞)` of the SNAP
fluid ODEs starting at `x₀`. -/
theorem snap_fluidLimit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : SnapChannel → ℝ → Ω → ℝ} (hN : ∀ ch, IsUnitPoissonProcess P (N ch))
    {lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hlam : 0 ≤ lam) (hc : 0 ≤ c) (hmuPos : 0 ≤ muPos) (hmuNeg : 0 ≤ muNeg)
    (hgamma : 0 ≤ gamma) (hdeltaB : 0 ≤ deltaB) (hdeltaS : 0 ≤ deltaS)
    (hdeltaL : 0 ≤ deltaL) (hthetaA : 0 ≤ thetaA) (hthetaS : 0 ≤ thetaS)
    (hthetaL : 0 ≤ thetaL)
    {x₀ : ℝ × ℝ × ℝ × ℝ} (hx1 : 0 ≤ x₀.1) (hx2 : 0 ≤ x₀.2.1) (hx3 : 0 ≤ x₀.2.2.1)
    (hx4 : 0 ≤ x₀.2.2.2)
    {X : ℕ → ℝ → Ω → ℝ × ℝ × ℝ × ℝ}
    (hpath : ∀ᵐ ω ∂P, ∀ n : ℕ, 1 ≤ n →
      IsSnapQueueingPath (lam * n) (c * n) muPos muNeg gamma deltaB deltaS deltaL
        thetaA thetaS thetaL (fun ch u ↦ N ch u ω) (X n 0 ω) (fun t ↦ X n t ω))
    (hinit : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • X n 0 ω) atTop (𝓝 x₀)) :
    IsGlobalODESolutionIci
        (fun _ ↦ snapFluidField lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL)
        x₀ (snapFluidFlow lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL x₀) ∧
      (∀ y : ℝ → ℝ × ℝ × ℝ × ℝ,
        IsGlobalODESolutionIci
          (fun _ ↦ snapFluidField lam c muPos muNeg gamma deltaB deltaS deltaL
            thetaA thetaS thetaL) x₀ y →
        EqOn y
          (snapFluidFlow lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL x₀)
          (Ici 0)) ∧
      (∀ᵐ ω ∂P, ∀ T : ℝ, 0 ≤ T →
        TendstoUniformlyOn (fun (n : ℕ) (t : ℝ) ↦ (n : ℝ)⁻¹ • X n t ω)
          (snapFluidFlow lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL x₀)
          atTop (Icc 0 T)) := by
  have hpath_scaled : ∀ᵐ ω ∂P, ∀ n : ℕ, 1 ≤ n →
      IsPoissonNetworkPath snapJumpVec
        (fun ch y ↦ (n : ℝ) *
          snapChannelRate lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL ch
            ((n : ℝ)⁻¹ • y))
        (fun ch u ↦ N ch u ω) (X n 0 ω) (fun t ↦ X n t ω) := by
    filter_upwards [hpath] with ω hω n hn
    rw [snapChannelRate_scaled_fun_eq
      lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL hn,
      ← isSnapQueueingPath_iff]
    exact hω n hn
  have hfslln := tendstoUniformlyOn_poissonNetwork_fluidLimit hN
    (snapChannelRate_nonneg hlam hc hmuPos hmuNeg hgamma hdeltaB hdeltaS hdeltaL
      hthetaA hthetaS hthetaL)
    (lipschitzWith_snapChannelRate
      lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL)
    hpath_scaled hinit
  have heq_flow := eqOn_clampedFlow_snapFluidFlow_of_nonneg (gamma := gamma) (thetaA := thetaA)
    hlam hc hmuPos hmuNeg hdeltaB hdeltaS hdeltaL hthetaS hthetaL hx1 hx2 hx3 hx4
  refine ⟨isGlobalODESolutionIci_snapFluidFlow _ _ _ _ _ _ _ _ _ _ _ x₀,
    fun y hy ↦ eqOn_snapFluidFlow hy, ?_⟩
  filter_upwards [hfslln] with ω hω T hT
  exact (hω T hT).congr_right (heq_flow.mono fun s hs ↦ hs.1)

/-- Arbitrary-compact-set formulation of `snap_fluidLimit`: almost surely, for every compact
subset `K ⊆ [0, ∞)`, `t ↦ n⁻¹ • X n t ω` converges uniformly on `K` to `snapFluidFlow`. -/
theorem snap_fluidLimit_compact {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : SnapChannel → ℝ → Ω → ℝ} (hN : ∀ ch, IsUnitPoissonProcess P (N ch))
    {lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hlam : 0 ≤ lam) (hc : 0 ≤ c) (hmuPos : 0 ≤ muPos) (hmuNeg : 0 ≤ muNeg)
    (hgamma : 0 ≤ gamma) (hdeltaB : 0 ≤ deltaB) (hdeltaS : 0 ≤ deltaS)
    (hdeltaL : 0 ≤ deltaL) (hthetaA : 0 ≤ thetaA) (hthetaS : 0 ≤ thetaS)
    (hthetaL : 0 ≤ thetaL)
    {x₀ : ℝ × ℝ × ℝ × ℝ} (hx1 : 0 ≤ x₀.1) (hx2 : 0 ≤ x₀.2.1) (hx3 : 0 ≤ x₀.2.2.1)
    (hx4 : 0 ≤ x₀.2.2.2)
    {X : ℕ → ℝ → Ω → ℝ × ℝ × ℝ × ℝ}
    (hpath : ∀ᵐ ω ∂P, ∀ n : ℕ, 1 ≤ n →
      IsSnapQueueingPath (lam * n) (c * n) muPos muNeg gamma deltaB deltaS deltaL
        thetaA thetaS thetaL (fun ch u ↦ N ch u ω) (X n 0 ω) (fun t ↦ X n t ω))
    (hinit : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • X n 0 ω) atTop (𝓝 x₀)) :
    ∀ᵐ ω ∂P, ∀ K : Set ℝ, IsCompact K → K ⊆ Ici 0 →
      TendstoUniformlyOn (fun (n : ℕ) (t : ℝ) ↦ (n : ℝ)⁻¹ • X n t ω)
        (snapFluidFlow lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL x₀)
        atTop K := by
  have hunif := (snap_fluidLimit hN hlam hc hmuPos hmuNeg hgamma hdeltaB hdeltaS hdeltaL
    hthetaA hthetaS hthetaL hx1 hx2 hx3 hx4 hpath hinit).2.2
  filter_upwards [hunif] with ω hω K hK hK_sub
  obtain ⟨T, hT⟩ := hK.bddAbove
  exact (hω (max T 0) (le_max_right T 0)).mono fun t ht ↦
    ⟨hK_sub ht, (hT ht).trans (le_max_left T 0)⟩

/-- Unconditional end-to-end realization of a probability space, ten mutually independent
unit-rate Poisson processes, and scaled stochastic SNAP call center trajectories converging almost
surely uniformly on compact intervals `[0, T]` to `snapFluidFlow`. -/
theorem exists_snap_fluidLimit_realization
    {lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hlam : 0 ≤ lam) (hc : 0 ≤ c) (hmuPos : 0 ≤ muPos) (hmuNeg : 0 ≤ muNeg)
    (hgamma : 0 ≤ gamma) (hdeltaB : 0 ≤ deltaB) (hdeltaS : 0 ≤ deltaS)
    (hdeltaL : 0 ≤ deltaL) (hthetaA : 0 ≤ thetaA) (hthetaS : 0 ≤ thetaS)
    (hthetaL : 0 ≤ thetaL)
    {x₀ : ℝ × ℝ × ℝ × ℝ} (hx1 : 0 ≤ x₀.1) (hx2 : 0 ≤ x₀.2.1) (hx3 : 0 ≤ x₀.2.2.1)
    (hx4 : 0 ≤ x₀.2.2.2)
    {x0_seq : ℕ → ℝ × ℝ × ℝ × ℝ}
    (hinit : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • x0_seq n) atTop (𝓝 x₀)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (N : SnapChannel → ℝ → Ω → ℝ) (X : ℕ → ℝ → Ω → ℝ × ℝ × ℝ × ℝ),
      IsIndepUnitPoissonFamily P N ∧
      (∀ n ω, X n 0 ω = x0_seq n) ∧
      (∀ᵐ ω ∂P, ∀ n : ℕ, 1 ≤ n →
        IsSnapQueueingPath (lam * n) (c * n) muPos muNeg gamma deltaB deltaS deltaL
          thetaA thetaS thetaL (fun ch u ↦ N ch u ω) (X n 0 ω) (fun t ↦ X n t ω)) ∧
      (∀ᵐ ω ∂P, ∀ T : ℝ, 0 ≤ T →
        TendstoUniformlyOn (fun (n : ℕ) (t : ℝ) ↦ (n : ℝ)⁻¹ • X n t ω)
          (snapFluidFlow lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL x₀)
          atTop (Icc 0 T)) := by
  classical
  obtain ⟨Ω, mΩ, P, N, hfam⟩ := exists_indepUnitPoissonFamily SnapChannel
  have hfamN : ∀ ch, IsUnitPoissonProcess P (N ch) := (isIndepUnitPoissonFamily_iff.mp hfam).2
  have hex_ae := ae_exists_isPoissonNetworkPath_scaled hfamN snapJumpVec
    (snapChannelRate_nonneg hlam hc hmuPos hmuNeg hgamma hdeltaB hdeltaS hdeltaL
      hthetaA hthetaS hthetaL)
    (lipschitzWith_snapChannelRate
      lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL)
  let X : ℕ → ℝ → Ω → ℝ × ℝ × ℝ × ℝ := fun n t ω ↦
    if h : ∃ Y : ℝ → ℝ × ℝ × ℝ × ℝ,
        IsSnapQueueingPath (lam * n) (c * n) muPos muNeg gamma deltaB deltaS deltaL
          thetaA thetaS thetaL (fun ch u ↦ N ch u ω) (x0_seq n) Y then
      Classical.choose h t
    else x0_seq n
  have hX0 : ∀ n ω, X n 0 ω = x0_seq n := fun n ω ↦ by
    dsimp only [X]
    split_ifs with h
    · exact (isSnapQueueingPath_iff.mp (Classical.choose_spec h)).apply_zero
        fun ch ↦ (hfamN ch).zero_of_nonpos ω le_rfl
    · rfl
  have hpath_ae : ∀ᵐ ω ∂P, ∀ n : ℕ, 1 ≤ n →
      IsSnapQueueingPath (lam * n) (c * n) muPos muNeg gamma deltaB deltaS deltaL
        thetaA thetaS thetaL (fun ch u ↦ N ch u ω) (X n 0 ω) (fun t ↦ X n t ω) := by
    filter_upwards [hex_ae] with ω hω n hn
    obtain ⟨Y, hY⟩ := hω n hn (x0_seq n)
    rw [snapChannelRate_scaled_fun_eq
      lam c muPos muNeg gamma deltaB deltaS deltaL thetaA thetaS thetaL hn,
      ← isSnapQueueingPath_iff] at hY
    have hex : ∃ Y' : ℝ → ℝ × ℝ × ℝ × ℝ,
        IsSnapQueueingPath (lam * n) (c * n) muPos muNeg gamma deltaB deltaS deltaL
          thetaA thetaS thetaL (fun ch u ↦ N ch u ω) (x0_seq n) Y' := ⟨Y, hY⟩
    have hX_eq : (fun t ↦ X n t ω) = Classical.choose hex := by
      funext t; dsimp only [X]; split_ifs; rfl
    rw [hX0 n ω, hX_eq]
    exact Classical.choose_spec hex
  have hinit_ae : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • X n 0 ω) atTop (𝓝 x₀) :=
    Filter.Eventually.of_forall fun ω ↦ by simpa [hX0] using hinit
  have hunif := (snap_fluidLimit hfamN hlam hc hmuPos hmuNeg hgamma hdeltaB hdeltaS hdeltaL
    hthetaA hthetaS hthetaL hx1 hx2 hx3 hx4 hpath_ae hinit_ae).2.2
  exact ⟨Ω, mΩ, P, N, X, hfam, hX0, hpath_ae, hunif⟩

/-! ### Genuine-Carrier Counterexample to the Attrition-Omitted Enrolled Equation -/

/-- Counterexample showing that if the enrolled-recipient stochastic equation omits the attrition
counting term `-Π_γ(∫_0^t γ B(s) ds)` (equivalently setting the stochastic attrition channel rate
to `0` while the fluid ODE retains `γ > 0`), the fluid-scaled stochastic process with strictly
positive parameters (all equal to `1`) and initial fluid state `(0, 1, 0, 0)` fails to converge
almost surely uniformly on `[0, 1]` to `snapFluidFlow`. -/
theorem exists_counterexample_literal_bDef_fluidLimit :
    let x₀ : ℝ × ℝ × ℝ × ℝ := (0, 1, 0, 0)
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (N : SnapChannel → ℝ → Ω → ℝ) (X_lit : ℕ → ℝ → Ω → ℝ × ℝ × ℝ × ℝ),
      IsIndepUnitPoissonFamily P N ∧
      (∀ n ω, X_lit n 0 ω = (0, (n : ℝ), 0, 0)) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • (0, (n : ℝ), 0, 0)) atTop (𝓝 x₀) ∧
      (∀ᵐ ω ∂P, ∀ n : ℕ, 1 ≤ n →
        IsSnapQueueingPath (1 * n) (1 * n) 1 1 0 1 1 1 1 1 1
          (fun ch u ↦ N ch u ω) (X_lit n 0 ω) (fun t ↦ X_lit n t ω)) ∧
      ¬ (∀ᵐ ω ∂P,
          TendstoUniformlyOn (fun (n : ℕ) (t : ℝ) ↦ (n : ℝ)⁻¹ • X_lit n t ω)
            (snapFluidFlow 1 1 1 1 1 1 1 1 1 1 1 x₀) atTop (Icc 0 1)) := by
  dsimp only
  set x₀ : ℝ × ℝ × ℝ × ℝ := (0, 1, 0, 0)
  have hinit : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ((0 : ℝ), (n : ℝ), (0 : ℝ), (0 : ℝ)))
      atTop (𝓝 x₀) := by
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hn
    ext <;> simp [x₀, hn_pos.ne']
  obtain ⟨Ω, mΩ, P, N, X_lit, hfam, hX0, hpath, hunif_y⟩ :=
    exists_snap_fluidLimit_realization zero_le_one zero_le_one zero_le_one zero_le_one
      le_rfl zero_le_one zero_le_one zero_le_one zero_le_one zero_le_one zero_le_one
      (x₀ := x₀) le_rfl zero_le_one le_rfl le_rfl hinit
  refine ⟨Ω, mΩ, P, N, X_lit, hfam, hX0, hinit, hpath, fun hunif_x ↦ ?_⟩
  have hprob : IsProbabilityMeasure P :=
    ((isIndepUnitPoissonFamily_iff.mp hfam).2 .freshArrival).isProbabilityMeasure
  have hae_both : ∀ᵐ ω ∂P,
      TendstoUniformlyOn (fun (n : ℕ) (t : ℝ) ↦ (n : ℝ)⁻¹ • X_lit n t ω)
          (snapFluidFlow 1 1 1 1 0 1 1 1 1 1 1 x₀) atTop (Icc 0 1) ∧
        TendstoUniformlyOn (fun (n : ℕ) (t : ℝ) ↦ (n : ℝ)⁻¹ • X_lit n t ω)
          (snapFluidFlow 1 1 1 1 1 1 1 1 1 1 1 x₀) atTop (Icc 0 1) := by
    filter_upwards [hunif_y, hunif_x] with ω hy hx
    exact ⟨hy 1 zero_le_one, hx⟩
  obtain ⟨ω, hωy, hωx⟩ := hae_both.exists
  set y := snapFluidFlow 1 1 1 1 0 1 1 1 1 1 1 x₀
  set x := snapFluidFlow 1 1 1 1 1 1 1 1 1 1 1 x₀
  have hy0 : y 0 = x₀ := snapFluidFlow_zero 1 1 1 1 0 1 1 1 1 1 1 x₀
  have hx0 : x 0 = x₀ := snapFluidFlow_zero 1 1 1 1 1 1 1 1 1 1 1 x₀
  have heq : EqOn y x (Icc 0 1) := fun t ht ↦
    tendsto_nhds_unique (hωy.tendsto_at ht) (hωx.tendsto_at ht)
  have heq_b : EqOn (fun t ↦ (y t).2.1) (fun t ↦ (x t).2.1) (Icc 0 1) :=
    fun t ht ↦ congrArg (fun z ↦ z.2.1) (heq ht)
  have hy_sol := isGlobalODESolutionIci_snapFluidFlow 1 1 1 1 0 1 1 1 1 1 1 x₀
  have hx_sol := isGlobalODESolutionIci_snapFluidFlow 1 1 1 1 1 1 1 1 1 1 1 x₀
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hdy : HasDerivWithinAt (fun t ↦ (y t).2.1) (-1) (Icc 0 1) 0 := by
    have hd := (hasDerivWithinAt_coords (hy_sol.hasDerivWithinAt_Icc 1 h0_mem)).2.1
    have hval : (snapFluidField 1 1 1 1 0 1 1 1 1 1 1 (y 0)).2.1 = -1 := by
      rw [hy0]; simp [x₀]
    rwa [hval] at hd
  have hdx : HasDerivWithinAt (fun t ↦ (x t).2.1) (-2) (Icc 0 1) 0 := by
    have hd := (hasDerivWithinAt_coords (hx_sol.hasDerivWithinAt_Icc 1 h0_mem)).2.1
    have hval : (snapFluidField 1 1 1 1 1 1 1 1 1 1 1 (x 0)).2.1 = -2 := by
      rw [hx0]; norm_num [x₀]
    rwa [hval] at hd
  have hdx' : HasDerivWithinAt (fun t ↦ (x t).2.1) (-1) (Icc 0 1) 0 :=
    hdy.congr heq_b.symm (heq_b h0_mem).symm
  have huniq : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) 0 :=
    uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1) 0 h0_mem
  have heq_deriv : (-1 : ℝ) = -2 := (hdx'.derivWithin huniq).symm.trans (hdx.derivWithin huniq)
  linarith

end Papers.arxiv_2605_15165
