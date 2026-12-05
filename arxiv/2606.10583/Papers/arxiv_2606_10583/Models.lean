module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ishak Abassi, Nassim Ali Bouazzouni, Farah
   Ibelaiden, Nadir Farhi, "NOVA: Symbolic Regression Discovery of Interpretable Car-Following
   and Lane-Change Models with Driver Heterogeneity", arXiv:2606.10583 (v1),
   https://arxiv.org/abs/2606.10583v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Softmax.Basic
public import Mathlib.Analysis.Complex.Trigonometric

import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# NOVA Car-Following and Lane-Change Models

Formalizes the mathematical definitions, kinematic state variables, symbolic car-following laws,
speed-regime hierarchical extensions, platoon string-stability ratio, IDM string-stability
criterion, and multinomial logit lane-change utility formulation from Abassi, Bouazzouni,
Ibelaiden, and Farhi (`arXiv:2606.10583v1`).

## Main declarations

- `relativeVelocity`, `timeHeadway`, `timeToCollision`, `opticalLoomingRate`,
  `IsActiveHighwayState`: primitive traffic kinematics and active-driving filter.
- `rank4Accel`, `novaRank4Accel`, `abs_rank4Accel_tanh_term_lt`: NOVA Rank-4 car-following law
  and bounded saturation of the closure-speed response.
- `SpeedRegime`, `speedRegimeOf`, `aggressivenessIndex`, `regimeKappaAccel`, `effectiveTanhGain`:
  three-regime velocity partition, standardized driver aggressiveness index $\kappa_i$, and
  piecewise-plus-$\kappa$ interaction law.
- `ttcResidual`, `threePassAccel`, `aggressiveLawAccel`: residual-cascade TTC correction, 3-pass
  car-following law, and regime-free
  aggressive-driver law.
- `platoonStabilityRatio`, `IsIdmStringStable`, `not_isIdmStringStable_calibrated`: platoon
  amplification ratio $\Lambda$ and analytical IDM string-stability condition.
- `LaneAction`, `laneChangeProb`, `laneChangeProb_pos`, `sum_laneChangeProb`,
  `log_laneChangeProb_div_stay`, `leftLaneUtility`, `rightLaneUtility`, `syntheticLeftUtility`:
  three-class multinomial logit lane-change model on `InformationTheory.softmax` and log-odds
  identifiability under $U(\mathrm{stay}) = 0$.

## Source correspondence

- `main.tex` (v1), Section 1.2 & Section 3.1 (kinematic state,
  THW, active-driving filter), Section 4.1, Section 4.2,
  Section 4.3, Section 4.10
  (platoon stability ratio $\Lambda$ and IDM string-stability condition), and Section 5.1–5.2
  (multinomial logit lane-change probabilities and directional utility functions).

## Formalization Notes

None in this module; see `Papers/arxiv_2606_10583/Errata.lean` and `README.md#formalization-notes`
for the velocity
partial derivative omitted in the proof sketch of Proposition 1.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_10583

/-! ### 1. Primitive Traffic Kinematics and Active-Driving Domain -/

/-- Relative velocity $\Delta v = v_{\mathrm{leader}} - v_{\mathrm{ego}}$ between the following
vehicle and its leader ($\Delta v < 0$ indicates a closing situation). -/
def relativeVelocity (vLeader vEgo : ℝ) : ℝ := vLeader - vEgo

/-- Definitional unfolding of `relativeVelocity`. -/
lemma relativeVelocity_def (vLeader vEgo : ℝ) :
    relativeVelocity vLeader vEgo = vLeader - vEgo := by
  unfold relativeVelocity; rfl

/-- Evaluation formula for `relativeVelocity`. -/
@[simp] lemma relativeVelocity_apply (vLeader vEgo : ℝ) :
    relativeVelocity vLeader vEgo = vLeader - vEgo := by
  unfold relativeVelocity; rfl

/-- Time headway $\mathrm{THW} = \mathrm{gap} / v$ (in seconds), guarded by $v > 0$
at call sites. -/
def timeHeadway (gap v : ℝ) : ℝ := gap / v

/-- Definitional unfolding of `timeHeadway`. -/
lemma timeHeadway_def (gap v : ℝ) : timeHeadway gap v = gap / v := by
  unfold timeHeadway; rfl

/-- Evaluation formula for `timeHeadway`. -/
@[simp] lemma timeHeadway_apply (gap v : ℝ) : timeHeadway gap v = gap / v := by
  unfold timeHeadway; rfl

/-- Time headway is strictly positive when `gap > 0` and `v > 0`. -/
theorem timeHeadway_pos {gap v : ℝ} (hgap : 0 < gap) (hv : 0 < v) :
    0 < timeHeadway gap v :=
  div_pos hgap hv

/-- Time-to-collision $\mathrm{TTC} = \mathrm{gap} / (-\Delta v)$ in closing traffic
($\Delta v < 0$). -/
def timeToCollision (gap dv : ℝ) : ℝ := gap / (-dv)

/-- Definitional unfolding of `timeToCollision`. -/
lemma timeToCollision_def (gap dv : ℝ) : timeToCollision gap dv = gap / (-dv) := by
  unfold timeToCollision; rfl

/-- Evaluation formula for `timeToCollision`. -/
@[simp] lemma timeToCollision_apply (gap dv : ℝ) : timeToCollision gap dv = gap / (-dv) := by
  unfold timeToCollision; rfl

/-- Time-to-collision is strictly positive when `gap > 0` and `dv < 0`. -/
theorem timeToCollision_pos {gap dv : ℝ} (hgap : 0 < gap) (hdv : dv < 0) :
    0 < timeToCollision gap dv :=
  div_pos hgap (neg_pos.mpr hdv)

/-- Optical looming rate $1 / \mathrm{TTC} = (-\Delta v) / \mathrm{gap}$ (angular expansion proxy
in Lee's $\tau$-theory). -/
def opticalLoomingRate (gap dv : ℝ) : ℝ := (timeToCollision gap dv)⁻¹

/-- Definitional unfolding of `opticalLoomingRate`. -/
lemma opticalLoomingRate_def (gap dv : ℝ) :
    opticalLoomingRate gap dv = (timeToCollision gap dv)⁻¹ := by
  unfold opticalLoomingRate; rfl

/-- Evaluation formula for `opticalLoomingRate`. -/
@[simp] lemma opticalLoomingRate_apply (gap dv : ℝ) :
    opticalLoomingRate gap dv = (timeToCollision gap dv)⁻¹ := by
  unfold opticalLoomingRate; rfl

/-- Optical looming rate simplifies to $(-\Delta v) / \mathrm{gap}$. -/
theorem opticalLoomingRate_eq_div (gap dv : ℝ) :
    opticalLoomingRate gap dv = (-dv) / gap := by
  simp [opticalLoomingRate_apply, timeToCollision_apply, inv_div]

/-- Highway active-driving quality filter (`Section 3.1`): $g \in (0, 100)$ m, $v \in (0, 40)$ m/s,
and $|a| > 0.2$ m/s$^2$. -/
def IsActiveHighwayState (gap v a : ℝ) : Prop :=
  0 < gap ∧ gap < 100 ∧ 0 < v ∧ v < 40 ∧ 0.2 < |a|

/-- Equational characterization of `IsActiveHighwayState`. -/
@[simp] lemma isActiveHighwayState_iff {gap v a : ℝ} :
    IsActiveHighwayState gap v a ↔
      0 < gap ∧ gap < 100 ∧ 0 < v ∧ v < 40 ∧ 0.2 < |a| := by
  unfold IsActiveHighwayState; rfl

/-! ### 2. Longitudinal Car-Following Laws -/

/-- General parametric NOVA Rank-4 car-following acceleration law (`\label{eq:rank4}`,
Proposition 1): $a = \beta_0 + \beta_1 \tanh(\Delta v) + \beta_2 \, \mathrm{THW}$. -/
def rank4Accel (β₀ β₁ β₂ dv v gap : ℝ) : ℝ :=
  β₀ + β₁ * Real.tanh dv + β₂ * timeHeadway gap v

/-- Definitional unfolding of `rank4Accel`. -/
lemma rank4Accel_def (β₀ β₁ β₂ dv v gap : ℝ) :
    rank4Accel β₀ β₁ β₂ dv v gap = β₀ + β₁ * Real.tanh dv + β₂ * (gap / v) := by
  unfold rank4Accel; simp [timeHeadway_apply]

/-- Evaluation formula for `rank4Accel`. -/
@[simp] lemma rank4Accel_apply (β₀ β₁ β₂ dv v gap : ℝ) :
    rank4Accel β₀ β₁ β₂ dv v gap = β₀ + β₁ * Real.tanh dv + β₂ * (gap / v) := by
  unfold rank4Accel; simp [timeHeadway_apply]

/-- Fitted Pipeline R Rank-4 car-following law:
$\hat{a} = -0.468 + 1.266 \tanh(\Delta v) + 0.194 \, \mathrm{THW}$. -/
def novaRank4Accel (dv v gap : ℝ) : ℝ :=
  rank4Accel (-0.468) 1.266 0.194 dv v gap

/-- Evaluation formula for `novaRank4Accel`. -/
@[simp] lemma novaRank4Accel_apply (dv v gap : ℝ) :
    novaRank4Accel dv v gap = -0.468 + 1.266 * Real.tanh dv + 0.194 * (gap / v) := by
  unfold novaRank4Accel; simp [rank4Accel_apply]

/-- Bounded saturation of the closure-speed response (`Section 4.1`): for any $\beta_1 \ne 0$ and
any $\Delta v \in \mathbb{R}$, $|\beta_1 \tanh(\Delta v)| < |\beta_1|$. -/
theorem abs_rank4Accel_tanh_term_lt {β₁ : ℝ} (hβ₁ : β₁ ≠ 0) (dv : ℝ) :
    |β₁ * Real.tanh dv| < |β₁| := by
  have ht : |Real.tanh dv| < 1 := abs_lt.mpr ⟨Real.neg_one_lt_tanh dv, Real.tanh_lt_one dv⟩
  rw [abs_mul]
  exact mul_lt_of_lt_one_right (abs_pos.mpr hβ₁) ht

/-- Three highway speed regimes (`Section 4.2`): stop-and-go ($v < 10$ m/s), transition
($10 \le v < 22$ m/s), and free-flow highway ($v \ge 22$ m/s). -/
inductive SpeedRegime : Type
  | stopAndGo
  | transition
  | freeFlow
  deriving DecidableEq, Repr

/-- Partition of ego velocity $v$ into `SpeedRegime`. -/
def speedRegimeOf (v : ℝ) : SpeedRegime :=
  if v < 10 then SpeedRegime.stopAndGo
  else if v < 22 then SpeedRegime.transition
  else SpeedRegime.freeFlow

/-- Speed-regime classification when $v < 10$. -/
@[simp] lemma speedRegimeOf_of_lt_ten {v : ℝ} (hv : v < 10) :
    speedRegimeOf v = SpeedRegime.stopAndGo := by
  unfold speedRegimeOf
  exact ite_eq_left_iff.mpr fun h ↦ absurd hv h

/-- Speed-regime classification when $10 \le v < 22$. -/
lemma speedRegimeOf_of_mem_transition {v : ℝ} (hv₁ : 10 ≤ v) (hv₂ : v < 22) :
    speedRegimeOf v = SpeedRegime.transition := by
  unfold speedRegimeOf
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hv₁)),
    ite_eq_left_iff.mpr (fun h ↦ absurd hv₂ h)]

/-- Speed-regime classification when $22 \le v$. -/
lemma speedRegimeOf_of_ge_twentyTwo {v : ℝ} (hv : 22 ≤ v) :
    speedRegimeOf v = SpeedRegime.freeFlow := by
  unfold speedRegimeOf
  rw [ite_eq_right_iff.mpr (fun h ↦ by linarith),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hv))]

/-- Continuous driver aggressiveness index (`Section 4.2`, Eq. (2)):
$\kappa_i = (\sigma_{a,i} - \bar{\sigma}_a) / \mathrm{std}(\sigma_a)$,
guarded by $\mathrm{std}(\sigma_a) > 0$. -/
def aggressivenessIndex (sigmaDriver sigmaFleetMean sigmaFleetStd : ℝ) : ℝ :=
  (sigmaDriver - sigmaFleetMean) / sigmaFleetStd

/-- Evaluation formula for `aggressivenessIndex`. -/
@[simp] lemma aggressivenessIndex_apply (sigmaDriver sigmaFleetMean sigmaFleetStd : ℝ) :
    aggressivenessIndex sigmaDriver sigmaFleetMean sigmaFleetStd =
      (sigmaDriver - sigmaFleetMean) / sigmaFleetStd := by
  unfold aggressivenessIndex; rfl

/-- Sign characterization of `aggressivenessIndex` when `0 < sigmaFleetStd`:
$\kappa_i > 0$ iff $\sigma_{a,i} > \bar{\sigma}_a$. -/
theorem aggressivenessIndex_pos_iff {sigmaDriver sigmaFleetMean sigmaFleetStd : ℝ}
    (hstd : 0 < sigmaFleetStd) :
    0 < aggressivenessIndex sigmaDriver sigmaFleetMean sigmaFleetStd ↔
      sigmaFleetMean < sigmaDriver := by
  rw [aggressivenessIndex_apply, div_pos_iff_of_pos_right hstd, sub_pos]

/-- Regime-specific prediction with continuous driver aggressiveness interaction:
$\hat{a}_r = \hat{a}^{\mathrm{base}}_r + \delta_r \, \kappa_i \, \tanh(\Delta v)$. -/
def regimeKappaAccel (aBase deltaRegime kappa dv : ℝ) : ℝ :=
  aBase + deltaRegime * kappa * Real.tanh dv

/-- Evaluation formula for `regimeKappaAccel`. -/
@[simp] lemma regimeKappaAccel_apply (aBase deltaRegime kappa dv : ℝ) :
    regimeKappaAccel aBase deltaRegime kappa dv = aBase + deltaRegime * kappa * Real.tanh dv := by
  unfold regimeKappaAccel; rfl

/-- Effective $\tanh(\Delta v)$ sensitivity gain $\beta_{\tanh}(\kappa) = \beta_0 + \delta_r \kappa$
(`Table 1`). -/
def effectiveTanhGain (betaBase deltaRegime kappa : ℝ) : ℝ :=
  betaBase + deltaRegime * kappa

/-- Evaluation formula for `effectiveTanhGain`. -/
@[simp] lemma effectiveTanhGain_apply (betaBase deltaRegime kappa : ℝ) :
    effectiveTanhGain betaBase deltaRegime kappa = betaBase + deltaRegime * kappa := by
  unfold effectiveTanhGain; rfl

/-- Phase 3 residual-cascade TTC correction:
$\hat{r}_{\mathrm{TTC}} = 3.197 - 3.223 \tanh(\mathrm{TTC})$. -/
def ttcResidual (ttc : ℝ) : ℝ :=
  3.197 - 3.223 * Real.tanh ttc

/-- Evaluation formula for `ttcResidual`. -/
@[simp] lemma ttcResidual_apply (ttc : ℝ) :
    ttcResidual ttc = 3.197 - 3.223 * Real.tanh ttc := by
  unfold ttcResidual; rfl

/-- Full 3-pass car-following law:
$\hat{a}_{\text{3-pass}} = \hat{a}_r^\kappa + \hat{r}_{\mathrm{TTC}}$. -/
def threePassAccel (aBase deltaRegime kappa dv ttc : ℝ) : ℝ :=
  regimeKappaAccel aBase deltaRegime kappa dv + ttcResidual ttc

/-- Evaluation formula for `threePassAccel`. -/
@[simp] lemma threePassAccel_apply (aBase deltaRegime kappa dv ttc : ℝ) :
    threePassAccel aBase deltaRegime kappa dv ttc =
      (aBase + deltaRegime * kappa * Real.tanh dv) + (3.197 - 3.223 * Real.tanh ttc) := by
  unfold threePassAccel; simp [regimeKappaAccel_apply, ttcResidual_apply]

/-- Aggressive-driver regime-free law:
$\hat{a} = -0.498 + 1.374 \tanh(\Delta v) + 0.011 \, (\mathrm{THW} \cdot \mathrm{TTC})$. -/
def aggressiveLawAccel (dv thw ttc : ℝ) : ℝ :=
  -0.498 + 1.374 * Real.tanh dv + 0.011 * (thw * ttc)

/-- Evaluation formula for `aggressiveLawAccel`. -/
@[simp] lemma aggressiveLawAccel_apply (dv thw ttc : ℝ) :
    aggressiveLawAccel dv thw ttc = -0.498 + 1.374 * Real.tanh dv + 0.011 * (thw * ttc) := by
  unfold aggressiveLawAccel; rfl

/-! ### 3. Platoon String-Stability Ratio and IDM Analytical Criterion -/

/-- Platoon wave stability ratio $\Lambda = \delta v_{\mathrm{rear}} / \delta v_{\mathrm{front}}$
(`Section 4.10`), guarded by $\delta v_{\mathrm{front}} > 0$. -/
def platoonStabilityRatio (dvRear dvFront : ℝ) : ℝ := dvRear / dvFront

/-- Evaluation formula for `platoonStabilityRatio`. -/
@[simp] lemma platoonStabilityRatio_apply (dvRear dvFront : ℝ) :
    platoonStabilityRatio dvRear dvFront = dvRear / dvFront := by
  unfold platoonStabilityRatio; rfl

/-- A platoon damps perturbations ($\Lambda < 1$) iff
$\delta v_{\mathrm{rear}} < \delta v_{\mathrm{front}}$ for positive front perturbation
$\delta v_{\mathrm{front}} > 0$. -/
theorem platoonStabilityRatio_lt_one_iff {dvRear dvFront : ℝ} (hFront : 0 < dvFront) :
    platoonStabilityRatio dvRear dvFront < 1 ↔ dvRear < dvFront :=
  div_lt_one hFront

/-- Analytical string-stability condition for the Intelligent Driver Model (`Section 4.10`,
citing Treiber & Kesting): $a_{\max} T^2 \ge v_0 / (4 b)$ with comfortable braking $b > 0$. -/
def IsIdmStringStable (aMax T v₀ b : ℝ) : Prop :=
  0 < b ∧ v₀ / (4 * b) ≤ aMax * T ^ 2

/-- The NGSIM-calibrated IDM parameters $(a_{\max}, T, v_0, b) = (0.57, 1.18, 40, 6)$ (`Section 2.1`
and `Section 4.10`) lie strictly in the string-unstable regime. -/
theorem not_isIdmStringStable_calibrated :
    ¬ IsIdmStringStable 0.57 1.18 40 6 := by
  unfold IsIdmStringStable
  norm_num

/-! ### 4. Lateral Dynamics: Multinomial Logit Lane-Change Model -/

/-- Discrete three-class lane-change action space (`Section 5.1`): turn left, stay,
or turn right. -/
inductive LaneAction : Type
  | left
  | stay
  | right
  deriving DecidableEq, Repr

instance : Fintype LaneAction where
  elems := {.left, .stay, .right}
  complete x := by cases x <;> simp

instance : Nonempty LaneAction := ⟨.stay⟩

/-- Multinomial logit choice probability $P(k) = \exp(U_k) / \sum_j \exp(U_j)$ (`Section 5.1`),
instantiating `InformationTheory.softmax` on `LaneAction`. -/
def laneChangeProb (U : LaneAction → ℝ) (k : LaneAction) : ℝ :=
  PaperLib.InformationTheory.softmax U k

/-- Definitional unfolding of `laneChangeProb`. -/
lemma laneChangeProb_def (U : LaneAction → ℝ) :
    laneChangeProb U = PaperLib.InformationTheory.softmax U := by
  unfold laneChangeProb; rfl

/-- Evaluation formula for `laneChangeProb`. -/
lemma laneChangeProb_apply (U : LaneAction → ℝ) (k : LaneAction) :
    laneChangeProb U k =
      Real.exp (U k) / (Real.exp (U .left) + Real.exp (U .stay) + Real.exp (U .right)) := by
  rw [laneChangeProb_def, PaperLib.InformationTheory.softmax_def]
  dsimp only
  have hsum : (∑ j : LaneAction, Real.exp (U j)) =
      Real.exp (U .left) + Real.exp (U .stay) + Real.exp (U .right) := by
    change Finset.sum {.left, .stay, .right} (fun j ↦ Real.exp (U j)) = _
    simp [add_assoc]
  rw [hsum]

/-- Every lane-change choice probability is strictly positive. -/
theorem laneChangeProb_pos (U : LaneAction → ℝ) (k : LaneAction) :
    0 < laneChangeProb U k :=
  PaperLib.InformationTheory.softmax_pos U k

/-- The three lane-change choice probabilities sum to $1$. -/
theorem sum_laneChangeProb (U : LaneAction → ℝ) :
    laneChangeProb U .left + laneChangeProb U .stay + laneChangeProb U .right = 1 := by
  have h := PaperLib.InformationTheory.sum_softmax U
  have hsum : (∑ j : LaneAction, PaperLib.InformationTheory.softmax U j) =
      laneChangeProb U .left + laneChangeProb U .stay + laneChangeProb U .right := by
    change Finset.sum {.left, .stay, .right}
      (fun j ↦ PaperLib.InformationTheory.softmax U j) = _
    simp [laneChangeProb_def, add_assoc]
  linarith

/-- Log-odds identifiability under the reference normalization $U(\mathrm{stay}) = 0$
(`Section 5.1`): $\log(P(k) / P(\mathrm{stay})) = U(k)$. -/
theorem log_laneChangeProb_div_stay {U : LaneAction → ℝ} (hStay : U .stay = 0) (k : LaneAction) :
    Real.log (laneChangeProb U k / laneChangeProb U .stay) = U k := by
  have hpos_k : 0 < laneChangeProb U k := laneChangeProb_pos U k
  have hpos_s : 0 < laneChangeProb U .stay := laneChangeProb_pos U .stay
  rw [Real.log_div hpos_k.ne' hpos_s.ne', laneChangeProb_def,
    PaperLib.InformationTheory.log_softmax, PaperLib.InformationTheory.log_softmax, hStay]
  ring

/-- Dominant left-lane utility structure (`Section 5.2`, Eq. (12)):
$U_{\mathrm{Left}} = \beta_{\mathrm{gap}_L} (1/\mathrm{gap}_L)
+ \beta_{\mathrm{TTC}_C} (1/\mathrm{TTC}_C) + \beta_{\mathrm{lane}} \, \mathrm{laneId}
+ u_{\mathrm{rem}}$. -/
def leftLaneUtility (βGapL βTtcC βLane gapL ttcC laneId uRem : ℝ) : ℝ :=
  βGapL * (1 / gapL) + βTtcC * (1 / ttcC) + βLane * laneId + uRem

/-- Evaluation formula for `leftLaneUtility`. -/
@[simp] lemma leftLaneUtility_apply (βGapL βTtcC βLane gapL ttcC laneId uRem : ℝ) :
    leftLaneUtility βGapL βTtcC βLane gapL ttcC laneId uRem =
      βGapL * (1 / gapL) + βTtcC * (1 / ttcC) + βLane * laneId + uRem := by
  unfold leftLaneUtility; rfl

/-- Dominant right-lane utility structure (`Section 5.2`, Eq. (13)):
$U_{\mathrm{Right}} = \beta_{\mathrm{gap}_R} (1/\mathrm{gap}_R)
+ \beta_{\mathrm{TTC}_C} (1/\mathrm{TTC}_C) + \beta_{\mathrm{lane}} \, \mathrm{laneId}
+ u_{\mathrm{rem}}$. -/
def rightLaneUtility (βGapR βTtcC βLane gapR ttcC laneId uRem : ℝ) : ℝ :=
  βGapR * (1 / gapR) + βTtcC * (1 / ttcC) + βLane * laneId + uRem

/-- Evaluation formula for `rightLaneUtility`. -/
@[simp] lemma rightLaneUtility_apply (βGapR βTtcC βLane gapR ttcC laneId uRem : ℝ) :
    rightLaneUtility βGapR βTtcC βLane gapR ttcC laneId uRem =
      βGapR * (1 / gapR) + βTtcC * (1 / ttcC) + βLane * laneId + uRem := by
  unfold rightLaneUtility; rfl

/-- Synthetic structural-recovery ground-truth left utility (`Section 5.1`):
$U_{\mathrm{Left}}^{\mathrm{synth}} = 3.0 \cdot (1/\mathrm{gap}_L) - 2.0 \cdot v$. -/
def syntheticLeftUtility (gapL v : ℝ) : ℝ :=
  3.0 * (1 / gapL) - 2.0 * v

/-- Evaluation formula for `syntheticLeftUtility`. -/
@[simp] lemma syntheticLeftUtility_apply (gapL v : ℝ) :
    syntheticLeftUtility gapL v = 3.0 * (1 / gapL) - 2.0 * v := by
  unfold syntheticLeftUtility; rfl

end Papers.arxiv_2606_10583
