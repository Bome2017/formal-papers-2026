module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hadi Hajieghrary, Paul Schmitt, "Passive
   Fault Tolerance through Tension-to-Thrust Feed-Forward: Hybrid Input-to-State Stability for
   Decentralized Multi-UAV Slung-Load Transport under Abrupt Cable Severance", arXiv:2605.05339
   (v1), https://arxiv.org/abs/2605.05339. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2605_05339.CascadeController
public import Papers.arxiv_2605_05339.ExtensionLayers
public import Papers.arxiv_2605_05339.HybridISSTheorem
public import Papers.arxiv_2605_05339.HybridLyapunovBridge
public import Papers.arxiv_2605_05339.InterFaultODEBridge
public import Papers.arxiv_2605_05339.PlantAndReduction
public import Papers.arxiv_2605_05339.StabilityLemmas

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Baseline Theorem Preservation Under $L_1$ and MPC Extension Layers (Subsection 5.4)

Formalization of the scalar $L_1$ adaptive altitude augmentation and soft-constrained
receding-horizon MPC preservation results from Subsection 5.4
of `arXiv:2605.05339v1` (Hajieghrary and Schmitt, 2026), proving under standard Lean axioms that
both optional layers preserve hypotheses H1--H3 and `IsHybridPracticalISSConclusion` at the
unchanged closed-loop decay rate `λ` and dwell contraction factor `ρ`:

* **Scalar $L_1$ altitude augmentation** (`l1AugmentedCascadeController`,
  `l1AugmentedCascadeController_mem_piLoc`, `l1_horizontal_channel_invariant`,
  `l1_closedLoop_altitude_error_ode_qpScaled`, `l1_closedLoop_horizontal_error_ode_qpScaled`,
  `l1_augmentation_preserves_stability`): injects `uAd` strictly in the vertical channel of
  `outerTargetAccel` between the outer PD and the QP, leaving horizontal commands and horizontal
  `qpActiveRegime` faces verbatim unchanged, and deriving `IsHybridPracticalISSConclusion` directly
  from the $L_1$-augmented closed-loop trajectory with contracted `(1 - cL1) * qBound` and
  identical `(β, γW, γQ, γEta, eFloor, λ, ρ)`.
* **Soft-constrained receding-horizon MPC** (`mpcCascadeController`,
  `mpcCascadeController_mem_piLoc`, `mpc_extension_preserves_stability`): replaces the single-step
  QP with `HorizonMPCProblem Np`, proves 1-step reduction (`Np = 1`) verbatim to `qpClosedFormSol`
  when the tension ceiling is loose using `qpClosedFormSol_isUniqueGlobalMin` and
  `mpc_zero_slack_when_unconstrained_feasible`, establishes unconditional box feasibility and
  `√Np * Lq * epsBar` slack bounds, and derives `IsHybridPracticalISSConclusion` from the
  closed-loop MPC trajectory with unchanged `(β, γW, γQ, γEta, λ, ρ)` while absorbing MPC
  projection/slack deviation into `cFloor + cMpc`.
-/

@[expose] public section

open Filter Matrix Set Topology

namespace Papers.arxiv_2605_05339

private lemma euclideanSpace_hasDerivAt_coord' {f : ℝ → EuclideanSpace ℝ (Fin 3)}
    {f' : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hf : HasDerivAt f f' t) (j : Fin 3) :
    HasDerivAt (fun s ↦ f s j) (f' j) t :=
  hasDerivAt_pi.mp ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).hasFDerivAt.comp_hasDerivAt
    t hf) j

private lemma companionMatrix2_mulVec_add' (kp kd x0 x1 d0 d1 : ℝ) :
    companionMatrix2 kp kd *ᵥ ![x0, x1] + ![d0, d1] = ![x1 + d0, -kp * x0 - kd * x1 + d1] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

private lemma channel_lyapunov_nonneg' {a b d : ℝ} (ha : 0 < a) (hdet : 0 < a * d - b ^ 2)
    (u v : ℝ) : 0 ≤ droneChannelLyapunov (symmMatrix2 a b d) u v := by
  rw [droneChannelLyapunov_def]
  have hGe := symmMatrix2_quadratic_ge_minEig a b d ![u, v]
  have hMin := (symmMatrix2MinEig_pos ha hdet).le
  have hSq : 0 ≤ (![u, v] : Fin 2 → ℝ) 0 ^ 2 + (![u, v] : Fin 2 → ℝ) 1 ^ 2 := by positivity
  change 0 ≤ (1 / 2 : ℝ) * dotProduct _ (symmMatrix2 a b d *ᵥ _)
  nlinarith [mul_nonneg hMin hSq]

private lemma modal_channel_bundle {gains : CascadeGains}
    (hOverZ : 4 * (qpTrackingWeightRatio gains.wt gains.we * gains.kpZ) <
      (qpTrackingWeightRatio gains.wt gains.we * gains.kdZ) ^ 2)
    (hOverXY : 4 * (qpTrackingWeightRatio gains.wt gains.we * gains.kpXY) <
      (qpTrackingWeightRatio gains.wt gains.we * gains.kdXY) ^ 2) :
    let kpZ := qpTrackingWeightRatio gains.wt gains.we * gains.kpZ
    let kdZ := qpTrackingWeightRatio gains.wt gains.we * gains.kdZ
    let kpXY := qpTrackingWeightRatio gains.wt gains.we * gains.kpXY
    let kdXY := qpTrackingWeightRatio gains.wt gains.we * gains.kdXY
    let alphaMin := min (modalDecayRate kpZ kdZ) (modalDecayRate kpXY kdXY)
    0 < kdZ ^ 2 - 2 * kpZ ∧ 0 < (kdZ ^ 2 - 2 * kpZ) * 2 - kdZ ^ 2 ∧
    0 < kdXY ^ 2 - 2 * kpXY ∧ 0 < (kdXY ^ 2 - 2 * kpXY) * 2 - kdXY ^ 2 ∧
    0 < alphaMin ∧ 0 < 1 / modalDecayRate kpZ kdZ ∧
    0 < (kdXY ^ 2 + 2) / modalDecayRate kpXY kdXY ∧
    ((∀ {ζ : ℝ → Fin 2 → ℝ} {d : ℝ → ℝ} {t v' : ℝ},
      HasDerivAt ζ (companionMatrix2 kpZ kdZ *ᵥ ζ t + ![0, d t]) t →
      HasDerivAt (fun s ↦ droneChannelLyapunov (symmMatrix2 (kdZ ^ 2 - 2 * kpZ) kdZ 2)
        (ζ s 0) (ζ s 1)) v' t →
      v' ≤ -alphaMin * droneChannelLyapunov
        (symmMatrix2 (kdZ ^ 2 - 2 * kpZ) kdZ 2) (ζ t 0) (ζ t 1) +
        (1 / modalDecayRate kpZ kdZ) * |d t| ^ 2) ∧
    (∀ {ζ : ℝ → Fin 2 → ℝ} {d0 d1 : ℝ → ℝ} {t v' : ℝ},
      HasDerivAt ζ (companionMatrix2 kpXY kdXY *ᵥ ζ t + ![d0 t, d1 t]) t →
      HasDerivAt (fun s ↦ droneChannelLyapunov (symmMatrix2 (kdXY ^ 2 - 2 * kpXY) kdXY 2)
        (ζ s 0) (ζ s 1)) v' t →
      v' ≤ -alphaMin * droneChannelLyapunov
        (symmMatrix2 (kdXY ^ 2 - 2 * kpXY) kdXY 2) (ζ t 0) (ζ t 1) +
        ((kdXY ^ 2 + 2) / modalDecayRate kpXY kdXY) * (|d0 t| ^ 2 + |d1 t| ^ 2))) := by
  intro kpZ kdZ kpXY kdXY alphaMin
  let kappaQP := qpTrackingWeightRatio gains.wt gains.we
  have hKappa : 0 < kappaQP := div_pos gains.hWt gains.wt_add_we_pos
  have hkpZ : 0 < kpZ := mul_pos hKappa gains.hKpZ
  have hkdZ : 0 < kdZ := mul_pos hKappa gains.hKdZ
  have hkpXY : 0 < kpXY := mul_pos hKappa gains.hKpXY
  have hkdXY : 0 < kdXY := mul_pos hKappa gains.hKdXY
  obtain ⟨_, _, hAlphaZPos⟩ := modalLyapunovP_posDef_and_rate_pos hkpZ hkdZ hOverZ
  obtain ⟨_, _, hAlphaXYPos⟩ := modalLyapunovP_posDef_and_rate_pos hkpXY hkdXY hOverXY
  have hDetZ : 0 < (kdZ ^ 2 - 2 * kpZ) * 2 - kdZ ^ 2 := by linarith
  have hDetXY : 0 < (kdXY ^ 2 - 2 * kpXY) * 2 - kdXY ^ 2 := by linarith
  have haZ0 : 0 < kdZ ^ 2 - 2 * kpZ := by linarith
  have haXY0 : 0 < kdXY ^ 2 - 2 * kpXY := by linarith
  refine ⟨haZ0, hDetZ, haXY0, hDetXY, lt_min hAlphaZPos hAlphaXYPos,
    one_div_pos.mpr hAlphaZPos, div_pos (by positivity) hAlphaXYPos, fun {ζ d t v'} hζ hV ↦ ?_,
    fun {ζ d0 d1 t v'} hζ hV ↦ ?_⟩
  · have hM := modal_channel_iss_aux hkpZ hkdZ hOverZ hζ hV
    have hVnn : 0 ≤ droneChannelLyapunov (modalLyapunovP kpZ kdZ) (ζ t 0) (ζ t 1) :=
      channel_lyapunov_nonneg' haZ0 hDetZ (ζ t 0) (ζ t 1)
    have hRateMul : -modalDecayRate kpZ kdZ *
          droneChannelLyapunov (symmMatrix2 (kdZ ^ 2 - 2 * kpZ) kdZ 2) (ζ t 0) (ζ t 1) ≤
        -alphaMin * droneChannelLyapunov (symmMatrix2 (kdZ ^ 2 - 2 * kpZ) kdZ 2)
          (ζ t 0) (ζ t 1) :=
      mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hVnn
    exact hM.trans (add_le_add hRateMul le_rfl)
  · have hM := modal_channel_iss_2d_aux hkpXY hkdXY hOverXY hζ hV
    have hVnn : 0 ≤ droneChannelLyapunov (modalLyapunovP kpXY kdXY) (ζ t 0) (ζ t 1) :=
      channel_lyapunov_nonneg' haXY0 hDetXY (ζ t 0) (ζ t 1)
    have hRateMul : -modalDecayRate kpXY kdXY *
          droneChannelLyapunov (symmMatrix2 (kdXY ^ 2 - 2 * kpXY) kdXY 2) (ζ t 0) (ζ t 1) ≤
        -alphaMin * droneChannelLyapunov (symmMatrix2 (kdXY ^ 2 - 2 * kpXY) kdXY 2)
          (ζ t 0) (ζ t 1) :=
      mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hVnn
    exact hM.trans (add_le_add hRateMul le_rfl)

private lemma not_fault_time_in_segment_Ioo {N F : ℕ} {L g : ℝ} (σ : FaultSchedule N F L g)
    {tPickup T : ℝ} (k : Fin (F + 1)) {t : ℝ}
    (ht : t ∈ Set.Ioo (segLeft tPickup σ.tStar k) (segRight T σ.tStar k)) (j : Fin F) :
    t ≠ σ.tStar j := fun hjEq ↦ by
  subst hjEq
  rcases lt_trichotomy j.1 k.1 with hjk | hjk | hjk
  · have hkPos : 0 < k.1 := Nat.lt_of_le_of_lt (Nat.zero_le j.1) hjk
    have hLeft := ht.1; rw [segLeft_of_pos hkPos] at hLeft
    have hMono : σ.tStar j ≤ σ.tStar ⟨k.1 - 1, by omega⟩ :=
      σ.htMono.monotone (Fin.mk_le_mk.mpr (by omega))
    linarith
  · have hkLt : k.1 < F := by omega
    have hRight := ht.2; rw [segRight_of_lt hkLt] at hRight
    rw [show (⟨k.1, hkLt⟩ : Fin F) = j from Fin.ext hjk.symm] at hRight; linarith
  · have hkLt : k.1 < F := Nat.lt_trans hjk j.isLt
    have hRight := ht.2; rw [segRight_of_lt hkLt] at hRight
    have hLt : σ.tStar ⟨k.1, hkLt⟩ < σ.tStar j := σ.htMono (Fin.mk_lt_mk.mpr hjk)
    linarith

private lemma nonneg_time_in_segment_Ioo {N F : ℕ} {L g : ℝ} (σ : FaultSchedule N F L g)
    {tPickup T : ℝ} (htPickup : 0 ≤ tPickup)
    (hHorizPos : ∀ h : 0 < F, tPickup < σ.tStar ⟨0, h⟩ ∧
      σ.tStar ⟨F - 1, Nat.sub_lt h Nat.one_pos⟩ ≤ T)
    (k : Fin (F + 1)) {t : ℝ}
    (ht : t ∈ Set.Ioo (segLeft tPickup σ.tStar k) (segRight T σ.tStar k)) : 0 ≤ t := by
  refine htPickup.trans ?_
  rcases Nat.eq_zero_or_pos k.1 with hk0 | hkPos
  · have hL : segLeft tPickup σ.tStar k = tPickup := by simp [segLeft_def, hk0]
    rw [hL] at ht; exact ht.1.le
  · rw [segLeft_of_pos hkPos] at ht
    have hF : 0 < F := by omega
    exact (hHorizPos hF).1.le.trans
      ((σ.htMono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))).trans ht.1.le)

/-! ### 1. Scalar $L_1$ Adaptive Altitude Augmentation Preservation -/

section L1Preservation

/-- Decentralized cascade controller augmented with causal scalar altitude correction `uAd`
injected strictly into the vertical component of `outerTargetAccel` between the outer PD and
the single-step convex QP (`fig:controller-cascade`, Eq. `eq:a-target`). -/
noncomputable def l1AugmentedCascadeController (gains : CascadeGains)
    (deltaI : EuclideanSpace ℝ (Fin 3)) (m g : ℝ) (hm : 0 < m) (hg : 0 < g)
    (uAd : (ℝ → LocalObservation) → ℝ → ℝ) :
    (ℝ → LocalObservation) → ℝ → ℝ × EuclideanSpace ℝ (Fin 3) :=
  fun obs t ↦
    let ob := obs t
    let ep := slotPosError (ob.refPos t) deltaI gains.dRope gains.kSwing gains.sMax
      ob.payloadVel ob.drone.pos
    let aTarget := outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing
      gains.kSwing ep (slotVelError (ob.refVel t) ob.drone.vel) ob.payloadVel (uAd obs t)
    let aTilt := qpTiltCeiling g gains.thetaMax
    let haTilt : 0 ≤ aTilt := (qpTiltCeiling_pos hg gains.thetaMax_mem_Ioo).le
    let azMin := qpVerticalMin gains.fMin ob.tension m g
    let azMax := qpVerticalMax gains.fMax ob.tension m g
    let adStar := qpClosedFormSol gains.wt gains.we aTilt azMin azMax haTilt
      (qpVerticalMin_le_qpVerticalMax hm gains.hfBounds.le) aTarget
    (commandedThrust m g (adStar 2) ob.tension gains.fMin gains.fMax gains.hfBounds.le,
      attitudeTorqueCmd gains.kpAtt gains.kdAtt gains.thetaMax gains.tauMax g
        gains.hThetaMax.1.le gains.hTauMax.le adStar ob.drone.att ob.drone.omega)

lemma l1AugmentedCascadeController_def (gains : CascadeGains)
    (deltaI : EuclideanSpace ℝ (Fin 3)) (m g : ℝ) (hm : 0 < m) (hg : 0 < g)
    (uAd : (ℝ → LocalObservation) → ℝ → ℝ) (obs : ℝ → LocalObservation) (t : ℝ) :
    l1AugmentedCascadeController gains deltaI m g hm hg uAd obs t =
      let ob := obs t
      let ep := slotPosError (ob.refPos t) deltaI gains.dRope gains.kSwing gains.sMax
        ob.payloadVel ob.drone.pos
      let aTarget := outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing
        gains.kSwing ep (slotVelError (ob.refVel t) ob.drone.vel) ob.payloadVel (uAd obs t)
      let aTilt := qpTiltCeiling g gains.thetaMax
      let haTilt : 0 ≤ aTilt := (qpTiltCeiling_pos hg gains.thetaMax_mem_Ioo).le
      let azMin := qpVerticalMin gains.fMin ob.tension m g
      let azMax := qpVerticalMax gains.fMax ob.tension m g
      let adStar := qpClosedFormSol gains.wt gains.we aTilt azMin azMax haTilt
        (qpVerticalMin_le_qpVerticalMax hm gains.hfBounds.le) aTarget
      (commandedThrust m g (adStar 2) ob.tension gains.fMin gains.fMax gains.hfBounds.le,
        attitudeTorqueCmd gains.kpAtt gains.kdAtt gains.thetaMax gains.tauMax g
          gains.hThetaMax.1.le gains.hTauMax.le adStar ob.drone.att ob.drone.omega) := rfl

/-- When `uAd` is causal with respect to `obs|_{[0, t]}`, `l1AugmentedCascadeController` belongs
to `IsCausalLocalController` (no peer communication and full actuator feasibility). -/
theorem l1AugmentedCascadeController_mem_piLoc (gains : CascadeGains)
    (deltaI : EuclideanSpace ℝ (Fin 3)) (m g : ℝ) (hm : 0 < m) (hg : 0 < g)
    (uAd : (ℝ → LocalObservation) → ℝ → ℝ)
    (hCausal : ∀ t, 0 ≤ t → ∀ obs₁ obs₂ : ℝ → LocalObservation,
      (∀ s ∈ Set.Icc 0 t, obs₁ s = obs₂ s) → uAd obs₁ t = uAd obs₂ t) :
    IsCausalLocalController gains.fMin gains.fMax gains.tauMax
      (l1AugmentedCascadeController gains deltaI m g hm hg uAd) := by
  rw [isCausalLocalController_iff]
  refine ⟨fun t ht obs₁ obs₂ hObs ↦ ?_, fun obs t _ ↦ ?_⟩
  · have hEq : obs₁ t = obs₂ t := hObs t ⟨ht, le_rfl⟩
    have hU := hCausal t ht obs₁ obs₂ hObs
    simp only [l1AugmentedCascadeController_def, hEq, hU]
  · rw [isInActuatorSet_iff]
    exact ⟨commandedThrust_mem_Icc _ _ _ _ _ _ gains.hfBounds.le, fun j ↦
      attitudeTorqueCmd_mem_Icc _ _ _ _ _ gains.hThetaMax.1.le gains.hTauMax.le _ _ _ j⟩

/-- Exact horizontal channel invariance under $L_1$ altitude augmentation: injecting `uAd` leaves
the horizontal target acceleration (`j ∈ {0, 1}`), horizontal QP active faces, horizontal `adStar`
coordinates, `desiredPitch`, `desiredRoll`, and the full inner-loop attitude torque command `τ_i`
identically equal to `baselineCascadeController`. -/
theorem l1_horizontal_channel_invariant (gains : CascadeGains)
    (deltaI : EuclideanSpace ℝ (Fin 3)) (m g : ℝ) (hm : 0 < m) (hg : 0 < g)
    (uAd : (ℝ → LocalObservation) → ℝ → ℝ) (obs : ℝ → LocalObservation) (t : ℝ) :
    let ob := obs t
    let ep := slotPosError (ob.refPos t) deltaI gains.dRope gains.kSwing gains.sMax
      ob.payloadVel ob.drone.pos
    let ev := slotVelError (ob.refVel t) ob.drone.vel
    let aTargetBase := outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing
      gains.kSwing ep ev ob.payloadVel 0
    let aTargetL1 := outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing
      gains.kSwing ep ev ob.payloadVel (uAd obs t)
    let aTilt := qpTiltCeiling g gains.thetaMax
    let haTilt : 0 ≤ aTilt := (qpTiltCeiling_pos hg gains.thetaMax_mem_Ioo).le
    let azMin := qpVerticalMin gains.fMin ob.tension m g
    let azMax := qpVerticalMax gains.fMax ob.tension m g
    let haz : azMin ≤ azMax := qpVerticalMin_le_qpVerticalMax hm gains.hfBounds.le
    let adBase := qpClosedFormSol gains.wt gains.we aTilt azMin azMax haTilt haz aTargetBase
    let adL1 := qpClosedFormSol gains.wt gains.we aTilt azMin azMax haTilt haz aTargetL1
    aTargetL1 0 = aTargetBase 0 ∧ aTargetL1 1 = aTargetBase 1 ∧
    (qpActiveRegime gains.wt gains.we aTilt azMin azMax aTargetL1).1 =
      (qpActiveRegime gains.wt gains.we aTilt azMin azMax aTargetBase).1 ∧
    (qpActiveRegime gains.wt gains.we aTilt azMin azMax aTargetL1).2.1 =
      (qpActiveRegime gains.wt gains.we aTilt azMin azMax aTargetBase).2.1 ∧
    adL1 0 = adBase 0 ∧ adL1 1 = adBase 1 ∧
    (l1AugmentedCascadeController gains deltaI m g hm hg uAd obs t).2 =
      (baselineCascadeController gains deltaI m g hm hg obs t).2 := by
  intro ob ep ev aTargetBase aTargetL1 aTilt haTilt azMin azMax haz adBase adL1
  have h0 : aTargetL1 0 = aTargetBase 0 := by simp [aTargetL1, aTargetBase, outerTargetAccel_apply]
  have h1 : aTargetL1 1 = aTargetBase 1 := by simp [aTargetL1, aTargetBase, outerTargetAccel_apply]
  have hReg0 : (qpActiveRegime gains.wt gains.we aTilt azMin azMax aTargetL1).1 =
      (qpActiveRegime gains.wt gains.we aTilt azMin azMax aTargetBase).1 := by
    rw [qpActiveRegime_def, qpActiveRegime_def, h0]
  have hReg1 : (qpActiveRegime gains.wt gains.we aTilt azMin azMax aTargetL1).2.1 =
      (qpActiveRegime gains.wt gains.we aTilt azMin azMax aTargetBase).2.1 := by
    rw [qpActiveRegime_def, qpActiveRegime_def, h1]
  have hAd0 : adL1 0 = adBase 0 := by simp [adL1, adBase, qpClosedFormSol_zero, h0]
  have hAd1 : adL1 1 = adBase 1 := by simp [adL1, adBase, qpClosedFormSol_one, h1]
  have hTau : (l1AugmentedCascadeController gains deltaI m g hm hg uAd obs t).2 =
      (baselineCascadeController gains deltaI m g hm hg obs t).2 := by
    rw [l1AugmentedCascadeController_def, baselineCascadeController_def]
    dsimp only
    simp only [attitudeTorqueCmd_def]
    have hAd0' : qpClosedFormSol gains.wt gains.we (qpTiltCeiling g gains.thetaMax)
        (qpVerticalMin gains.fMin (obs t).tension m g)
        (qpVerticalMax gains.fMax (obs t).tension m g)
        (qpTiltCeiling_pos hg gains.thetaMax_mem_Ioo).le
        (qpVerticalMin_le_qpVerticalMax hm gains.hfBounds.le)
        (outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing gains.kSwing
          (slotPosError ((obs t).refPos t) deltaI gains.dRope gains.kSwing gains.sMax
            (obs t).payloadVel (obs t).drone.pos)
          (slotVelError ((obs t).refVel t) (obs t).drone.vel) (obs t).payloadVel (uAd obs t)) 0 =
        qpClosedFormSol gains.wt gains.we (qpTiltCeiling g gains.thetaMax)
        (qpVerticalMin gains.fMin (obs t).tension m g)
        (qpVerticalMax gains.fMax (obs t).tension m g)
        (qpTiltCeiling_pos hg gains.thetaMax_mem_Ioo).le
        (qpVerticalMin_le_qpVerticalMax hm gains.hfBounds.le)
        (outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing gains.kSwing
          (slotPosError ((obs t).refPos t) deltaI gains.dRope gains.kSwing gains.sMax
            (obs t).payloadVel (obs t).drone.pos)
          (slotVelError ((obs t).refVel t) (obs t).drone.vel) (obs t).payloadVel 0) 0 := hAd0
    have hAd1' : qpClosedFormSol gains.wt gains.we (qpTiltCeiling g gains.thetaMax)
        (qpVerticalMin gains.fMin (obs t).tension m g)
        (qpVerticalMax gains.fMax (obs t).tension m g)
        (qpTiltCeiling_pos hg gains.thetaMax_mem_Ioo).le
        (qpVerticalMin_le_qpVerticalMax hm gains.hfBounds.le)
        (outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing gains.kSwing
          (slotPosError ((obs t).refPos t) deltaI gains.dRope gains.kSwing gains.sMax
            (obs t).payloadVel (obs t).drone.pos)
          (slotVelError ((obs t).refVel t) (obs t).drone.vel) (obs t).payloadVel (uAd obs t)) 1 =
        qpClosedFormSol gains.wt gains.we (qpTiltCeiling g gains.thetaMax)
        (qpVerticalMin gains.fMin (obs t).tension m g)
        (qpVerticalMax gains.fMax (obs t).tension m g)
        (qpTiltCeiling_pos hg gains.thetaMax_mem_Ioo).le
        (qpVerticalMin_le_qpVerticalMax hm gains.hfBounds.le)
        (outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing gains.kSwing
          (slotPosError ((obs t).refPos t) deltaI gains.dRope gains.kSwing gains.sMax
            (obs t).payloadVel (obs t).drone.pos)
          (slotVelError ((obs t).refVel t) (obs t).drone.vel) (obs t).payloadVel 0) 1 := hAd1
    rw [hAd0', hAd1']
  exact ⟨h0, h1, hReg0, hReg1, hAd0, hAd1, hTau⟩

/-- Closed-loop altitude error ODE under $L_1$ adaptive altitude augmentation: in the interior QP
regime, `l1AugmentedCascadeController` preserves `T_i^{ff} = T_i` cancellation identically and
subtracts `κ_QP * uAd` directly from the unmatched vertical residual `d_z` at the unchanged
companion matrix `companionMatrix2 (κ_QP * kpZ) (κ_QP * kdZ)`. -/
theorem l1_closedLoop_altitude_error_ode_qpScaled
    (gains : CascadeGains) (deltaI : EuclideanSpace ℝ (Fin 3)) (m g : ℝ)
    (hm : 0 < m) (hg : 0 < g) (uAd : (ℝ → LocalObservation) → ℝ → ℝ)
    (pRef vRef pDrone vDrone vL Tvec wDrone : ℝ → EuclideanSpace ℝ (Fin 3))
    (att : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (omega : ℝ → EuclideanSpace ℝ (Fin 3))
    (t : ℝ) (aRef vDot : EuclideanSpace ℝ (Fin 3)) (theta : ℝ)
    (hPRef : HasDerivAt pRef (vRef t) t) (hVRef : HasDerivAt vRef aRef t)
    (hPDrone : HasDerivAt pDrone (vDrone t) t) (hVDrone : HasDerivAt vDrone vDot t)
    (obs : ℝ → LocalObservation)
    (hObs : ∀ s, obs s = ⟨⟨pDrone s, vDrone s, att s, omega s⟩, cableTension (Tvec s),
      vL s, pRef, vRef⟩)
    (hEOM : IsDroneTranslationalEOM m g vDot
      (l1AugmentedCascadeController gains deltaI m g hm hg uAd obs t).1
      (att t) (Tvec t) (wDrone t))
    (hTensZ : Tvec t 2 = cableTension (Tvec t) * Real.cos theta)
    (hQPInt :
      let ep := slotPosError (pRef t) deltaI gains.dRope gains.kSwing gains.sMax (vL t) (pDrone t)
      let ev := slotVelError (vRef t) (vDrone t)
      let aTarget := outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing
        gains.kSwing ep ev (vL t) (uAd obs t)
      let kappaQP := qpTrackingWeightRatio gains.wt gains.we
      |kappaQP * aTarget 0| ≤ qpTiltCeiling g gains.thetaMax ∧
      |kappaQP * aTarget 1| ≤ qpTiltCeiling g gains.thetaMax ∧
      qpVerticalMin gains.fMin (cableTension (Tvec t)) m g ≤ kappaQP * aTarget 2 ∧
      kappaQP * aTarget 2 ≤ qpVerticalMax gains.fMax (cableTension (Tvec t)) m g) :
    let ep : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦
      slotPosError (pRef s) deltaI gains.dRope gains.kSwing gains.sMax (vL s) (pDrone s)
    let ev : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ slotVelError (vRef s) (vDrone s)
    let kappaQP := qpTrackingWeightRatio gains.wt gains.we
    let fCmd := (l1AugmentedCascadeController gains deltaI m g hm hg uAd obs t).1
    let dZ : ℝ := aRef 2 - kappaQP * uAd obs t -
      (cableTension (Tvec t) * (1 - Real.cos theta) -
        fCmd * (1 - (att t : Matrix (Fin 3) (Fin 3) ℝ) 2 2) + wDrone t 2) / m
    HasDerivAt (fun s ↦ ![ep s 2, ev s 2])
      (companionMatrix2 (kappaQP * gains.kpZ) (kappaQP * gains.kdZ) *ᵥ
        ![ep t 2, ev t 2] + ![0, dZ]) t := by
  intro ep ev kappaQP fCmd dZ
  have hepZ : ∀ s, ep s 2 = pRef s 2 + deltaI 2 + gains.dRope - pDrone s 2 := fun s ↦ by
    simp only [ep, slotPosError_apply, dynamicSlotPos_apply, nominalSlotPos_apply, unitE3_apply,
      antiSwingShift_z, add_zero]
    norm_num
  have hevZ : ∀ s, ev s 2 = vRef s 2 - vDrone s 2 := fun s ↦ by
    simp only [ev, slotVelError_apply]
  have hDerEpZ : HasDerivAt (fun s ↦ ep s 2) (ev t 2) t := by
    have h1 := (((euclideanSpace_hasDerivAt_coord' hPRef 2).add_const (deltaI 2)).add_const
      gains.dRope).sub (euclideanSpace_hasDerivAt_coord' hPDrone 2)
    exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ hepZ s)).congr_deriv
      (by rw [hevZ])
  have hDerEvZ : HasDerivAt (fun s ↦ ev s 2) (aRef 2 - vDot 2) t :=
    ((euclideanSpace_hasDerivAt_coord' hVRef 2).sub
      (euclideanSpace_hasDerivAt_coord' hVDrone 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ hevZ s)
  let aTarget := outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing
    gains.kSwing (ep t) (ev t) (vL t) (uAd obs t)
  have hadStarEq : qpClosedFormSol gains.wt gains.we (qpTiltCeiling g gains.thetaMax)
      (qpVerticalMin gains.fMin (cableTension (Tvec t)) m g)
      (qpVerticalMax gains.fMax (cableTension (Tvec t)) m g)
      (qpTiltCeiling_pos hg gains.thetaMax_mem_Ioo).le
      (qpVerticalMin_le_qpVerticalMax hm gains.hfBounds.le) aTarget = kappaQP • aTarget := by
    refine qpClosedFormSol_interior_eq (qpTiltCeiling_pos hg gains.thetaMax_mem_Ioo).le
      (qpVerticalMin_le_qpVerticalMax hm gains.hfBounds.le) ?_ ?_ ?_ ?_
    · simpa [aTarget, ep, ev, kappaQP, qpTrackingWeightRatio_apply] using hQPInt.1
    · simpa [aTarget, ep, ev, kappaQP, qpTrackingWeightRatio_apply] using hQPInt.2.1
    · simpa [aTarget, ep, ev, kappaQP, qpTrackingWeightRatio_apply] using hQPInt.2.2.1
    · simpa [aTarget, ep, ev, kappaQP, qpTrackingWeightRatio_apply] using hQPInt.2.2.2
  set adStar := qpClosedFormSol gains.wt gains.we (qpTiltCeiling g gains.thetaMax)
    (qpVerticalMin gains.fMin (cableTension (Tvec t)) m g)
    (qpVerticalMax gains.fMax (cableTension (Tvec t)) m g)
    (qpTiltCeiling_pos hg gains.thetaMax_mem_Ioo).le
    (qpVerticalMin_le_qpVerticalMax hm gains.hfBounds.le) aTarget
  have hadStarZ : adStar 2 = kappaQP * (gains.kpZ * ep t 2 + gains.kdZ * ev t 2 + uAd obs t) := by
    rw [hadStarEq, PiLp.smul_apply, smul_eq_mul]
    change kappaQP * (gains.kpZ * ep t 2 + gains.kdZ * ev t 2 + uAd obs t) = _
    rfl
  have hfCmdEq : fCmd = m * (g + adStar 2) + cableTension (Tvec t) := by
    dsimp [fCmd]
    rw [l1AugmentedCascadeController_def]
    dsimp only
    rw [hObs t]
    have hFeas := (isQPFeasible_iff.mp (qpClosedFormSol_feasible gains.wt gains.we
      (qpTiltCeiling g gains.thetaMax) (qpVerticalMin gains.fMin (cableTension (Tvec t)) m g)
      (qpVerticalMax gains.fMax (cableTension (Tvec t)) m g)
      (qpTiltCeiling_pos hg gains.thetaMax_mem_Ioo).le
      (qpVerticalMin_le_qpVerticalMax hm gains.hfBounds.le) aTarget)).2
    refine commandedThrust_eq_unclamped_of_qpVertical hm gains.hfBounds.le ?_ ?_
    · simpa [adStar, aTarget, ep, ev] using hFeas.2.1
    · simpa [adStar, aTarget, ep, ev] using hFeas.2.2
  have hDynZ : m * vDot 2 =
      fCmd * ((att t : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![0, 0, 1]) 2 - m * g -
        cableTension (Tvec t) * Real.cos theta + wDrone t 2 := by
    rw [isDroneTranslationalEOM_iff] at hEOM
    have h2 := congr_fun (congrArg WithLp.ofLp hEOM) 2
    have hUnitEq : (unitE3 : Fin 3 → ℝ) = ![0, 0, 1] := rfl
    have hUnit2 : (![0, 0, 1] : Fin 3 → ℝ) 2 = 1 := rfl
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, WithLp.ofLp_add, Pi.smul_apply, Pi.sub_apply,
      Pi.add_apply, smul_eq_mul, rotMatMulVec_apply, hUnitEq, hUnit2, mul_one, hTensZ] at h2
    exact h2
  obtain ⟨hCancelZ, _⟩ := tension_cancellation_so3_identity (att t) rfl hfCmdEq hDynZ
  have hvDotEq : vDot 2 = adStar 2 + (cableTension (Tvec t) * (1 - Real.cos theta) -
      fCmd * (1 - (att t : Matrix (Fin 3) (Fin 3) ℝ) 2 2) + wDrone t 2) / m := by
    calc vDot 2 = (m * vDot 2) / m := (mul_div_cancel_left₀ _ hm.ne').symm
      _ = (m * adStar 2 + cableTension (Tvec t) * (1 - Real.cos theta) -
            fCmd * (1 - (att t : Matrix (Fin 3) (Fin 3) ℝ) 2 2) + wDrone t 2) / m := by
          rw [hCancelZ]
      _ = adStar 2 + (cableTension (Tvec t) * (1 - Real.cos theta) -
            fCmd * (1 - (att t : Matrix (Fin 3) (Fin 3) ℝ) 2 2) + wDrone t 2) / m := by
          field_simp [hm.ne']; ring
  have hevDotEq : aRef 2 - vDot 2 =
      -(kappaQP * gains.kpZ) * ep t 2 - (kappaQP * gains.kdZ) * ev t 2 + dZ := by
    rw [hvDotEq, hadStarZ]; dsimp [dZ]; ring
  rw [companionMatrix2_mulVec_add', add_zero, hasDerivAt_pi]
  intro i
  fin_cases i
  · exact hDerEpZ
  · exact hDerEvZ.congr_deriv hevDotEq

/-- Closed-loop horizontal error ODE under $L_1$ altitude augmentation along axis `j ∈ {0, 1}`:
by `l1_horizontal_channel_invariant`, `l1AugmentedCascadeController` induces the exact same
horizontal companion-matrix ODE as `baselineCascadeController`. -/
theorem l1_closedLoop_horizontal_error_ode_qpScaled
    (gains : CascadeGains) (deltaI : EuclideanSpace ℝ (Fin 3)) (m g : ℝ)
    (hm : 0 < m) (hg : 0 < g) (uAd : (ℝ → LocalObservation) → ℝ → ℝ)
    (pRef vRef pDrone vDrone vL Tvec wDrone : ℝ → EuclideanSpace ℝ (Fin 3))
    (att : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (t : ℝ) (aRef vDot : EuclideanSpace ℝ (Fin 3)) (j : Fin 2) (sDotJ horizDist : ℝ)
    (hPRef : HasDerivAt pRef (vRef t) t) (hVRef : HasDerivAt vRef aRef t)
    (hPDrone : HasDerivAt pDrone (vDrone t) t) (hVDrone : HasDerivAt vDrone vDot t)
    (hShift : HasDerivAt
      (fun s ↦ antiSwingShift gains.kSwing gains.sMax (vL s) ⟨j.1, by omega⟩) sDotJ t)
    (obs : ℝ → LocalObservation)
    (hEOM : IsDroneTranslationalEOM m g vDot
      (l1AugmentedCascadeController gains deltaI m g hm hg uAd obs t).1
      (att t) (Tvec t) (wDrone t))
    (hQPInt :
      let ep := slotPosError (pRef t) deltaI gains.dRope gains.kSwing gains.sMax (vL t) (pDrone t)
      let ev := slotVelError (vRef t) (vDrone t)
      let aTarget := outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing
        gains.kSwing ep ev (vL t) (uAd obs t)
      let kappaQP := qpTrackingWeightRatio gains.wt gains.we
      |kappaQP * aTarget 0| ≤ qpTiltCeiling g gains.thetaMax ∧
      |kappaQP * aTarget 1| ≤ qpTiltCeiling g gains.thetaMax ∧
      qpVerticalMin gains.fMin (cableTension (Tvec t)) m g ≤ kappaQP * aTarget 2 ∧
      kappaQP * aTarget 2 ≤ qpVerticalMax gains.fMax (cableTension (Tvec t)) m g)
    (hHorizAccel :
      let ep := slotPosError (pRef t) deltaI gains.dRope gains.kSwing gains.sMax (vL t) (pDrone t)
      let ev := slotVelError (vRef t) (vDrone t)
      let aTarget := outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing
        gains.kSwing ep ev (vL t) (uAd obs t)
      let aTilt := qpTiltCeiling g gains.thetaMax
      let haTilt : 0 ≤ aTilt := (qpTiltCeiling_pos hg gains.thetaMax_mem_Ioo).le
      let azMin := qpVerticalMin gains.fMin (cableTension (Tvec t)) m g
      let azMax := qpVerticalMax gains.fMax (cableTension (Tvec t)) m g
      let haz : azMin ≤ azMax := qpVerticalMin_le_qpVerticalMax hm gains.hfBounds.le
      let adStar := qpClosedFormSol gains.wt gains.we aTilt azMin azMax haTilt haz aTarget
      let fCmd := (l1AugmentedCascadeController gains deltaI m g hm hg uAd obs t).1
      fCmd * ((att t : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![0, 0, 1]) ⟨j.1, by omega⟩ =
        m * adStar ⟨j.1, by omega⟩ + m * horizDist) :
    let ep : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦
      slotPosError (pRef s) deltaI gains.dRope gains.kSwing gains.sMax (vL s) (pDrone s)
    let ev : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ slotVelError (vRef s) (vDrone s)
    let j3 : Fin 3 := ⟨j.1, by omega⟩
    let kappaQP := qpTrackingWeightRatio gains.wt gains.we
    let dJ : ℝ := aRef j3 - horizDist + (Tvec t j3 - wDrone t j3) / m +
      kappaQP * gains.wSwing * gains.kSwing * vL t j3
    HasDerivAt (fun s ↦ ![ep s j3, ev s j3])
      (companionMatrix2 (kappaQP * gains.kpXY) (kappaQP * gains.kdXY) *ᵥ
        ![ep t j3, ev t j3] + ![sDotJ, dJ]) t := by
  intro ep ev j3 kappaQP dJ
  have hj0 : unitE3 j3 = 0 := by fin_cases j <;> simp [j3]
  have hepJ : ∀ s, ep s j3 = pRef s j3 + deltaI j3 +
      antiSwingShift gains.kSwing gains.sMax (vL s) j3 - pDrone s j3 := fun s ↦ by
    simp only [ep, slotPosError_apply, dynamicSlotPos_apply, nominalSlotPos_apply, hj0, mul_zero,
      add_zero]
  have hevJ : ∀ s, ev s j3 = vRef s j3 - vDrone s j3 := fun s ↦ by
    simp only [ev, slotVelError_apply]
  have hDerEpJ : HasDerivAt (fun s ↦ ep s j3) (ev t j3 + sDotJ) t := by
    have h1 := (((euclideanSpace_hasDerivAt_coord' hPRef j3).add_const (deltaI j3)).add hShift).sub
      (euclideanSpace_hasDerivAt_coord' hPDrone j3)
    exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ hepJ s)).congr_deriv
      (by rw [hevJ]; ring)
  have hDerEvJ : HasDerivAt (fun s ↦ ev s j3) (aRef j3 - vDot j3) t :=
    ((euclideanSpace_hasDerivAt_coord' hVRef j3).sub
      (euclideanSpace_hasDerivAt_coord' hVDrone j3)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ hevJ s)
  let aTarget := outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing
    gains.kSwing (ep t) (ev t) (vL t) (uAd obs t)
  have hadStarEq : qpClosedFormSol gains.wt gains.we (qpTiltCeiling g gains.thetaMax)
      (qpVerticalMin gains.fMin (cableTension (Tvec t)) m g)
      (qpVerticalMax gains.fMax (cableTension (Tvec t)) m g)
      (qpTiltCeiling_pos hg gains.thetaMax_mem_Ioo).le
      (qpVerticalMin_le_qpVerticalMax hm gains.hfBounds.le) aTarget = kappaQP • aTarget := by
    refine qpClosedFormSol_interior_eq (qpTiltCeiling_pos hg gains.thetaMax_mem_Ioo).le
      (qpVerticalMin_le_qpVerticalMax hm gains.hfBounds.le) ?_ ?_ ?_ ?_
    · simpa [aTarget, ep, ev, kappaQP, qpTrackingWeightRatio_apply] using hQPInt.1
    · simpa [aTarget, ep, ev, kappaQP, qpTrackingWeightRatio_apply] using hQPInt.2.1
    · simpa [aTarget, ep, ev, kappaQP, qpTrackingWeightRatio_apply] using hQPInt.2.2.1
    · simpa [aTarget, ep, ev, kappaQP, qpTrackingWeightRatio_apply] using hQPInt.2.2.2
  set adStar := qpClosedFormSol gains.wt gains.we (qpTiltCeiling g gains.thetaMax)
    (qpVerticalMin gains.fMin (cableTension (Tvec t)) m g)
    (qpVerticalMax gains.fMax (cableTension (Tvec t)) m g)
    (qpTiltCeiling_pos hg gains.thetaMax_mem_Ioo).le
    (qpVerticalMin_le_qpVerticalMax hm gains.hfBounds.le) aTarget
  have hadStarJ : adStar j3 =
      kappaQP * (gains.kpXY * ep t j3 + gains.kdXY * ev t j3 -
        gains.wSwing * gains.kSwing * vL t j3) := by
    rw [hadStarEq, PiLp.smul_apply, smul_eq_mul]
    fin_cases j
    · change kappaQP * (gains.kpXY * ep t 0 + gains.kdXY * ev t 0 +
        gains.wSwing * (-gains.kSwing * vL t 0)) = _
      dsimp [j3]; ring
    · change kappaQP * (gains.kpXY * ep t 1 + gains.kdXY * ev t 1 +
        gains.wSwing * (-gains.kSwing * vL t 1)) = _
      dsimp [j3]; ring
  have hDynJ : m * vDot j3 = m * adStar j3 + m * horizDist - Tvec t j3 + wDrone t j3 := by
    rw [isDroneTranslationalEOM_iff] at hEOM
    have h2 := congr_fun (congrArg WithLp.ofLp hEOM) j3
    have hUnitEq : (unitE3 : Fin 3 → ℝ) = ![0, 0, 1] := rfl
    have hj0' : (![0, 0, 1] : Fin 3 → ℝ) j3 = 0 := by fin_cases j <;> rfl
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, WithLp.ofLp_add, Pi.smul_apply, Pi.sub_apply,
      Pi.add_apply, smul_eq_mul, rotMatMulVec_apply, hUnitEq, hj0', mul_zero, sub_zero] at h2
    have hHoriz' : (l1AugmentedCascadeController gains deltaI m g hm hg uAd obs t).1 *
        ((att t : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![0, 0, 1]) j3 =
        m * adStar j3 + m * horizDist := by
      simpa [ep, ev, aTarget, adStar, j3] using hHorizAccel
    linarith
  have hvDotEq : vDot j3 = adStar j3 + horizDist - (Tvec t j3 - wDrone t j3) / m := by
    calc vDot j3 = (m * vDot j3) / m := (mul_div_cancel_left₀ _ hm.ne').symm
      _ = (m * adStar j3 + m * horizDist - Tvec t j3 + wDrone t j3) / m := by rw [hDynJ]
      _ = adStar j3 + horizDist - (Tvec t j3 - wDrone t j3) / m := by
        field_simp [hm.ne']; ring
  have hevDotEq : aRef j3 - vDot j3 =
      -(kappaQP * gains.kpXY) * ep t j3 - (kappaQP * gains.kdXY) * ev t j3 + dJ := by
    rw [hvDotEq, hadStarJ]; dsimp [dJ]; ring
  rw [companionMatrix2_mulVec_add', hasDerivAt_pi]
  intro i
  fin_cases i
  · exact hDerEpJ
  · exact hDerEvJ.congr_deriv hevDotEq

/-- Subsection 5.4 ($L_1$ adaptive altitude augmentation): closed-loop Theorem 2 preservation
directly from `IsClosedLoopTrajectory` for `l1AugmentedCascadeController`. Inside the admissible
adaptation gain window `(l1GammaMin, l1GammaStar)`, `l1AugmentedCascadeController ∈ Π_loc` preserves
H1, H2, and H3 (horizontal active faces identical to the baseline), cancels `T_i`, contracts
matched uncertainty residuals to `(1 - cL1) * qBound`, and **derives**
`IsHybridPracticalISSConclusion` (both at the tightened `(1 - cL1) * qBound` and at `qBound`) with
unchanged `(β, γW, γQ, γEta, eFloor, λ, ρ)`. -/
theorem l1_augmentation_preserves_stability
    (P : TransportPlant) (gains : CascadeGains)
    (hGainsFMin : gains.fMin = P.fMin) (hGainsFMax : gains.fMax = P.fMax)
    (hGainsTauMax : gains.tauMax = P.tauMax)
    (hOverZ : 4 * (qpTrackingWeightRatio gains.wt gains.we * gains.kpZ) <
      (qpTrackingWeightRatio gains.wt gains.we * gains.kdZ) ^ 2)
    (hOverXY : 4 * (qpTrackingWeightRatio gains.wt gains.we * gains.kpXY) <
      (qpTrackingWeightRatio gains.wt gains.we * gains.kdXY) ^ 2)
    {Ts p22 omegaC Gamma : ℝ} (hTs : 0 < Ts) (hp : 0 < p22) (hω : 0 ≤ omegaC)
    (hWin : l1GammaMin omegaC p22 < Gamma ∧ Gamma < l1GammaStar Ts p22)
    (deltaI : Fin P.N → EuclideanSpace ℝ (Fin 3))
    (uAd : Fin P.N → (ℝ → LocalObservation) → ℝ → ℝ)
    (hUCausal : ∀ i t, 0 ≤ t → ∀ obs₁ obs₂ : ℝ → LocalObservation,
      (∀ s ∈ Set.Icc 0 t, obs₁ s = obs₂ s) → uAd i obs₁ t = uAd i obs₂ t)
    (pRef vRef aRef : ℝ → EuclideanSpace ℝ (Fin 3))
    (hPRef : ∀ t, HasDerivAt pRef (vRef t) t) (hVRef : ∀ t, HasDerivAt vRef (aRef t) t)
    {F : ℕ} (σ : FaultSchedule P.N F P.L P.g)
    (wDrone : Fin P.N → ℝ → EuclideanSpace ℝ (Fin 3)) (wPayload : ℝ → EuclideanSpace ℝ (Fin 3))
    (x : ℝ → PlantState P.N) (Tvec : Fin P.N → ℝ → EuclideanSpace ℝ (Fin 3))
    (hTraj : IsClosedLoopTrajectory P pRef vRef
      (fun i ↦ l1AugmentedCascadeController gains (deltaI i) (P.mDrone i) P.g
        (P.hmDrone i) P.hg (uAd i))
      σ wDrone wPayload x Tvec)
    {tPickup T : ℝ} (htPickup : 0 ≤ tPickup) (hHoriz0 : F = 0 → tPickup ≤ T)
    (hHorizPos : ∀ h : 0 < F, tPickup < σ.tStar ⟨0, h⟩ ∧
      σ.tStar ⟨F - 1, Nat.sub_lt h Nat.one_pos⟩ ≤ T)
    {tauSlackMax etaMax : ℝ} (hH1 : SlackExcursionBudget tauSlackMax etaMax)
    (theta : Fin P.N → ℝ → ℝ) {thetaCMax : ℝ}
    (hThetaMax : thetaCMax ∈ Set.Ioo (0 : ℝ) (Real.pi / 2))
    (hTensZ : ∀ i t, Tvec i t 2 = cableTension (Tvec i t) * Real.cos (theta i t))
    (hMargin : ∀ k : ℕ, k < F → HasActuatorMargin P.mPayload P.g P.kappaAct P.fMax P.N (k + 1))
    {wBound qBound cL1 eta : ℝ} (hwBound : 0 ≤ wBound ∧ wBound ≤ P.wMax) (hqBound : 0 ≤ qBound)
    (hcL1 : cL1 ∈ Set.Ioo (0 : ℝ) 1)
    (hSlackDom : ∀ i : Fin P.N,
      (fun t ↦ cableLength ((x t).drone i).pos (x t).payload.pos, eta) ∈
        SlackExcursionDomain P.L tauSlackMax etaMax)
    (hDist : IsAdmissibleDisturbance wBound wDrone wPayload)
    (hTilt : ∀ i t, t ∈ Set.Icc tPickup T → |theta i t| ≤ thetaCMax)
    {alphaT wZ wXY kappaV cW cQ cEta cTilt cFloor cRedist : ℝ}
    (hAT : min
      (modalDecayRate (qpTrackingWeightRatio gains.wt gains.we * gains.kpZ)
        (qpTrackingWeightRatio gains.wt gains.we * gains.kdZ))
      (modalDecayRate (qpTrackingWeightRatio gains.wt gains.we * gains.kpXY)
        (qpTrackingWeightRatio gains.wt gains.we * gains.kdXY)) ≤ alphaT)
    (hwZ : 0 < wZ) (hwXY : 0 < wXY) (hKappa : 0 < kappaV)
    (hcW : 0 ≤ cW) (hcTilt : 0 ≤ cTilt) (hcFloor : 0 ≤ cFloor)
    (hcRedist : 0 ≤ cRedist)
    (Tqs : Fin P.N → ℝ → ℝ) (epsT_seg : Fin (F + 1) → Fin P.N → ℝ → ℝ)
    (dT : Fin (F + 1) → Fin P.N → ℝ → ℝ) (bf : Fin F → Fin P.N → ℝ)
    (sDot : Fin P.N → Fin 2 → ℝ → ℝ) (horizDist : Fin P.N → Fin 2 → ℝ → ℝ)
    (hTvecBound : ∀ i t, t ∈ Set.Icc tPickup T → cableTension (Tvec i t) ≤ P.fMax)
    (hEpsTCont : ∀ k : Fin (F + 1), ∀ i,
      ContinuousOn (epsT_seg k i) (Set.Icc (segLeft tPickup σ.tStar k) (segRight T σ.tStar k)))
    (hEpsTEq : ∀ (k : Fin (F + 1)) (t : ℝ),
      t ∈ Set.Icc (segLeft tPickup σ.tStar k) (segRight T σ.tStar k) →
      (k.1 < F → t < segRight T σ.tStar k) →
      ∀ i ∈ segSurvivorSet P.N F σ.tStar σ.iStar k,
        epsT_seg k i t = cableTension (Tvec i t) - Tqs i t)
    (hEpsTJump : ∀ m : Fin F, ∀ i ∈ segSurvivorSet P.N F σ.tStar σ.iStar m.succ,
      epsT_seg m.succ i (σ.tStar m) = epsT_seg m.castSucc i (σ.tStar m) - bf m i)
    (hBfBound : ∀ m : Fin F, ∀ i ∈ segSurvivorSet P.N F σ.tStar σ.iStar m.succ,
      |bf m i| ≤ cRedist * postFaultLoad P.mPayload P.g P.N (m.1 + 1))
    (hShiftDeriv : ∀ i t, ∀ j : Fin 2, HasDerivAt
      (fun s ↦ antiSwingShift gains.kSwing gains.sMax (x s).payload.vel ⟨j.1, by omega⟩)
      (sDot i j t) t)
    (hQPInt : ∀ (k : Fin (F + 1)) (t : ℝ) (i : Fin P.N),
      t ∈ Set.Ioo (segLeft tPickup σ.tStar k) (segRight T σ.tStar k) →
      let obs : ℝ → LocalObservation := fun s ↦
        ⟨(x s).drone i, cableTension (Tvec i s), (x s).payload.vel, pRef, vRef⟩
      let epVal := slotPosError (pRef t) (deltaI i) gains.dRope gains.kSwing gains.sMax
        (x t).payload.vel ((x t).drone i).pos
      let evVal := slotVelError (vRef t) ((x t).drone i).vel
      let aTarget := outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing
        gains.kSwing epVal evVal (x t).payload.vel (uAd i obs t)
      let kappaQP := qpTrackingWeightRatio gains.wt gains.we
      |kappaQP * aTarget 0| ≤ qpTiltCeiling P.g gains.thetaMax ∧
      |kappaQP * aTarget 1| ≤ qpTiltCeiling P.g gains.thetaMax ∧
      qpVerticalMin gains.fMin (cableTension (Tvec i t)) (P.mDrone i) P.g ≤
        kappaQP * aTarget 2 ∧
      kappaQP * aTarget 2 ≤
        qpVerticalMax gains.fMax (cableTension (Tvec i t)) (P.mDrone i) P.g)
    (hHorizAccel : ∀ (k : Fin (F + 1)) (t : ℝ) (i : Fin P.N) (j : Fin 2),
      t ∈ Set.Ioo (segLeft tPickup σ.tStar k) (segRight T σ.tStar k) →
      i ∈ segSurvivorSet P.N F σ.tStar σ.iStar k →
      let obs : ℝ → LocalObservation := fun s ↦
        ⟨(x s).drone i, cableTension (Tvec i s), (x s).payload.vel, pRef, vRef⟩
      let epVal := slotPosError (pRef t) (deltaI i) gains.dRope gains.kSwing gains.sMax
        (x t).payload.vel ((x t).drone i).pos
      let evVal := slotVelError (vRef t) ((x t).drone i).vel
      let aTarget := outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing
        gains.kSwing epVal evVal (x t).payload.vel (uAd i obs t)
      let aTilt := qpTiltCeiling P.g gains.thetaMax
      let haTilt : 0 ≤ aTilt := (qpTiltCeiling_pos P.hg gains.thetaMax_mem_Ioo).le
      let azMin := qpVerticalMin gains.fMin (cableTension (Tvec i t)) (P.mDrone i) P.g
      let azMax := qpVerticalMax gains.fMax (cableTension (Tvec i t)) (P.mDrone i) P.g
      let haz : azMin ≤ azMax := qpVerticalMin_le_qpVerticalMax (P.hmDrone i) gains.hfBounds.le
      let adStar := qpClosedFormSol gains.wt gains.we aTilt azMin azMax haTilt haz aTarget
      let fCmd := (l1AugmentedCascadeController gains (deltaI i) (P.mDrone i) P.g
        (P.hmDrone i) P.hg (uAd i) obs t).1
      fCmd * ((((x t).drone i).att : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![0, 0, 1]) ⟨j.1, by omega⟩ =
        P.mDrone i * adStar ⟨j.1, by omega⟩ + P.mDrone i * horizDist i j t)
    (hResidContract : ∀ (k : Fin (F + 1)),
      ∀ t ∈ Set.Ioo (segLeft tPickup σ.tStar k) (segRight T σ.tStar k),
      ∀ i ∈ segSurvivorSet P.N F σ.tStar σ.iStar k,
        let kappaQP := qpTrackingWeightRatio gains.wt gains.we
        let obs : ℝ → LocalObservation := fun s ↦
          ⟨(x s).drone i, cableTension (Tvec i s), (x s).payload.vel, pRef, vRef⟩
        let fCmd := (l1AugmentedCascadeController gains (deltaI i) (P.mDrone i) P.g
          (P.hmDrone i) P.hg (uAd i) obs t).1
        let dZVal := aRef t 2 - kappaQP * uAd i obs t -
          (cableTension (Tvec i t) * (1 - Real.cos (theta i t)) -
            fCmd * (1 - (((x t).drone i).att : Matrix (Fin 3) (Fin 3) ℝ) 2 2) +
            wDrone i t 2) / P.mDrone i
        let dXVal := aRef t 0 - horizDist i 0 t + (Tvec i t 0 - wDrone i t 0) / P.mDrone i +
          kappaQP * gains.wSwing * gains.kSwing * (x t).payload.vel 0
        let dYVal := aRef t 1 - horizDist i 1 t + (Tvec i t 1 - wDrone i t 1) / P.mDrone i +
          kappaQP * gains.wSwing * gains.kSwing * (x t).payload.vel 1
        let qEff := (1 - cL1) * qBound
        HasDerivAt (fun s ↦ epsT_seg k i s) (-alphaT * epsT_seg k i t + dT k i t) t ∧
        |sDot i 0 t| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qEff + cEta * eta + cFloor ∧
        |sDot i 1 t| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qEff + cEta * eta + cFloor ∧
        |dZVal| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qEff + cEta * eta + cFloor +
          cTilt * (cableTension (Tvec i t) * (1 - Real.cos (theta i t))) ∧
        |dXVal| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qEff + cEta * eta + cFloor ∧
        |dYVal| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qEff + cEta * eta + cFloor ∧
        |dT k i t| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qEff + cEta * eta + cFloor) :
    let piL1 : Fin P.N → (ℝ → LocalObservation) → ℝ → ℝ × EuclideanSpace ℝ (Fin 3) :=
      fun i ↦ l1AugmentedCascadeController gains (deltaI i) (P.mDrone i) P.g
        (P.hmDrone i) P.hg (uAd i)
    let ep : Fin P.N → ℝ → EuclideanSpace ℝ (Fin 3) := fun i s ↦
      slotPosError (pRef s) (deltaI i) gains.dRope gains.kSwing gains.sMax
        (x s).payload.vel ((x s).drone i).pos
    let ev : Fin P.N → ℝ → EuclideanSpace ℝ (Fin 3) := fun i s ↦
      slotVelError (vRef s) ((x s).drone i).vel
    let epsT : Fin P.N → ℝ → ℝ := fun i t ↦ cableTension (Tvec i t) - Tqs i t
    let xiNorm : ℝ → ℝ := trajectoryErrorNorm P.N F σ.tStar σ.iStar ep ev epsT
    let kappaQP := qpTrackingWeightRatio gains.wt gains.we
    let kpZ := kappaQP * gains.kpZ
    let kdZ := kappaQP * gains.kdZ
    let kpXY := kappaQP * gains.kpXY
    let kdXY := kappaQP * gains.kdXY
    let alphaMin := min (modalDecayRate kpZ kdZ) (modalDecayRate kpXY kdXY)
    let Vpre : ℕ → ℝ :=
      preFaultCompositeLyapunov P.N F σ.tStar σ.iStar
        (modalLyapunovP kpZ kdZ) (modalLyapunovP kpXY kdXY) wZ wXY kappaV ep ev epsT_seg
    let ρ := dwellContraction alphaMin (pendulumPeriod P.L P.g)
    let lam := alphaMin / 2
    let aZ := kdZ ^ 2 - 2 * kpZ
    let dZMat := (2 : ℝ)
    let aXY := kdXY ^ 2 - 2 * kpXY
    let dXYMat := (2 : ℝ)
    let gZ := 1 / modalDecayRate kpZ kdZ
    let gXY := (kdXY ^ 2 + 2) / modalDecayRate kpXY kdXY
    let cLow := issLowCoeff wZ aZ kdZ dZMat wXY aXY kdXY dXYMat kappaV
    let cCommon := issCommonGain wZ gZ wXY gXY kappaV alphaMin
    let β := issKLKernel wZ aZ kdZ dZMat wXY aXY kdXY dXYMat kappaV alphaMin
    let γW : ℝ → ℝ := issLinearGain (issWeightConst P.N cCommon (2 * cW) 1) cLow alphaMin
    let γQ : ℝ → ℝ := issLinearGain (issWeightConst P.N cCommon cQ 1) cLow alphaMin
    let γEta : ℝ → ℝ := issLinearGain (issWeightConst P.N cCommon cEta 1) cLow alphaMin
    let eFloor : ℝ := issLinearGain (issWeightConst P.N cCommon 1 0) cLow alphaMin
      (cFloor + cTilt * P.fMax * (1 - Real.cos thetaCMax))
    |1 - Ts * Gamma * p22| < 1 ∧
    (omegaC < Gamma * p22) ∧
    (∀ i, IsCausalLocalController P.fMin P.fMax P.tauMax (piL1 i)) ∧
    eta ≤ 0.025 ∧
    γQ ((1 - cL1) * qBound) ≤ γQ qBound ∧
    ∃ (Γf cDwell TOvershoot TFloor : ℝ),
      IsHybridPracticalISSConclusion P.N F σ.tStar σ.iStar tPickup T wBound ((1 - cL1) * qBound)
        eta lam ρ xiNorm Vpre Tvec Tqs β γW γQ γEta eFloor Γf cDwell TOvershoot TFloor ∧
      IsHybridPracticalISSConclusion P.N F σ.tStar σ.iStar tPickup T wBound qBound eta lam ρ
        xiNorm Vpre Tvec Tqs β γW γQ γEta eFloor Γf cDwell TOvershoot TFloor := by
  intro piL1 ep ev epsT xiNorm kappaQP kpZ kdZ kpXY kdXY alphaMin Vpre ρ lam
    aZ dZMat aXY dXYMat gZ gXY cLow cCommon β γW γQ γEta eFloor
  have hEquiv := (l1_admissible_gain_window_iff hTs hp hω).mpr hWin
  have hCausal : ∀ i, IsCausalLocalController P.fMin P.fMax P.tauMax (piL1 i) := fun i ↦ by
    rw [← hGainsFMin, ← hGainsFMax, ← hGainsTauMax]
    exact l1AugmentedCascadeController_mem_piLoc gains (deltaI i) (P.mDrone i) P.g
      (P.hmDrone i) P.hg (uAd i) (hUCausal i)
  have hi0 : Fin P.N := ⟨0, by have := P.hN; omega⟩
  have hEtaDom := mem_slackExcursionDomain_iff.mp (hSlackDom hi0)
  have hEta0 : 0 ≤ eta := hEtaDom.2.2.1
  have hEtaMax : eta ≤ 0.025 := hEtaDom.2.2.2.1.trans (slackExcursionBudget_iff.mp hH1).2.2.2
  have hSubNn : 0 ≤ 1 - cL1 := sub_nonneg.mpr hcL1.2.le
  have hQEffNn : 0 ≤ (1 - cL1) * qBound := mul_nonneg hSubNn hqBound
  have hQEffLe : (1 - cL1) * qBound ≤ qBound := by nlinarith [hcL1.1]
  obtain ⟨haZ0, hDetZ, haXY0, hDetXY, hAlphaMinPos, hgZPos, hgXYPos, hChanZ, hChanXY⟩ :=
    modal_channel_bundle hOverZ hOverXY
  let activeSet : ℝ → Fin P.N → Fin 3 × Fin 3 × Fin 3 := fun t i ↦
    let obs : ℝ → LocalObservation := fun s ↦
      ⟨(x s).drone i, cableTension (Tvec i s), (x s).payload.vel, pRef, vRef⟩
    let aTarget := outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing
      gains.kSwing (ep i t) (ev i t) (x t).payload.vel (uAd i obs t)
    qpActiveRegime gains.wt gains.we (qpTiltCeiling P.g gains.thetaMax)
      (qpVerticalMin gains.fMin (cableTension (Tvec i t)) (P.mDrone i) P.g)
      (qpVerticalMax gains.fMax (cableTension (Tvec i t)) (P.mDrone i) P.g) aTarget
  have hH3 : ActiveRegimeQP activeSet (missionSchedule tPickup T σ.tStar) (F + 2) := by
    rw [activeRegimeQP_iff]
    intro k hk t ht
    have hk' : k < F + 1 := by omega
    rw [missionSchedule_eq_segLeft tPickup T σ.tStar ⟨k, hk'⟩,
      missionSchedule_succ_eq_segRight tPickup T σ.tStar ⟨k, hk'⟩] at ht
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    funext i
    have hIntS := hQPInt ⟨k, hk'⟩ s i hs
    have hIntT := hQPInt ⟨k, hk'⟩ t i ht
    exact (qpActiveRegime_eq_interior hIntS.1 hIntS.2.1 hIntS.2.2.1 hIntS.2.2.2).trans
      (qpActiveRegime_eq_interior hIntT.1 hIntT.2.1 hIntT.2.2.1 hIntT.2.2.2).symm
  have hSub : Set.Icc tPickup T ⊆ Set.Ici 0 := fun _ ht ↦ htPickup.trans ht.1
  have hEpCont : ∀ i, ContinuousOn (ep i) (Set.Icc tPickup T) := fun i ↦ by
    have hpRefCont : ContinuousOn pRef (Set.Icc tPickup T) :=
      (continuous_iff_continuousAt.mpr fun t ↦ (hPRef t).continuousAt).continuousOn
    have hShiftCont : ContinuousOn
        (fun s ↦ antiSwingShift gains.kSwing gains.sMax (x s).payload.vel) (Set.Icc tPickup T) :=
      (continuous_antiSwingShift gains.hKSwing gains.hSMax).comp_continuousOn (hTraj.2.1.mono hSub)
    have hEqEp : ep i = fun s ↦ (pRef s + deltaI i + gains.dRope • unitE3) +
        antiSwingShift gains.kSwing gains.sMax (x s).payload.vel - ((x s).drone i).pos := by
      ext s j; simp [ep, slotPosError_apply, dynamicSlotPos_apply, nominalSlotPos_apply]
    rw [hEqEp]
    exact (((hpRefCont.add continuousOn_const).add continuousOn_const).add hShiftCont).sub
      ((hTraj.2.2.1 i).1.mono hSub)
  have hEvCont : ∀ i, ContinuousOn (ev i) (Set.Icc tPickup T) := fun i ↦
    ((continuous_iff_continuousAt.mpr fun t ↦ (hVRef t).continuousAt).continuousOn).sub
      ((hTraj.2.2.1 i).2.1.mono hSub)
  let sDotX : Fin (F + 1) → Fin P.N → ℝ → ℝ := fun _ i t ↦ sDot i 0 t
  let sDotY : Fin (F + 1) → Fin P.N → ℝ → ℝ := fun _ i t ↦ sDot i 1 t
  let dZ : Fin (F + 1) → Fin P.N → ℝ → ℝ := fun _ i t ↦
    let obs : ℝ → LocalObservation := fun s ↦
      ⟨(x s).drone i, cableTension (Tvec i s), (x s).payload.vel, pRef, vRef⟩
    aRef t 2 - kappaQP * uAd i obs t -
      (cableTension (Tvec i t) * (1 - Real.cos (theta i t)) -
        (piL1 i obs t).1 * (1 - (((x t).drone i).att : Matrix (Fin 3) (Fin 3) ℝ) 2 2) +
        wDrone i t 2) / P.mDrone i
  let dX : Fin (F + 1) → Fin P.N → ℝ → ℝ := fun _ i t ↦
    aRef t 0 - horizDist i 0 t + (Tvec i t 0 - wDrone i t 0) / P.mDrone i +
      kappaQP * gains.wSwing * gains.kSwing * (x t).payload.vel 0
  let dY : Fin (F + 1) → Fin P.N → ℝ → ℝ := fun _ i t ↦
    aRef t 1 - horizDist i 1 t + (Tvec i t 1 - wDrone i t 1) / P.mDrone i +
      kappaQP * gains.wSwing * gains.kSwing * (x t).payload.vel 1
  have hClosedLoopODE : ∀ (k : Fin (F + 1)) (reg : Fin P.N → Fin 3 × Fin 3 × Fin 3),
      (∀ t ∈ Set.Ioo (segLeft tPickup σ.tStar k) (segRight T σ.tStar k), activeSet t = reg) →
      ∀ t ∈ Set.Ioo (segLeft tPickup σ.tStar k) (segRight T σ.tStar k),
      ∀ i ∈ segSurvivorSet P.N F σ.tStar σ.iStar k,
        HasDerivAt (fun s ↦ ![ep i s 2, ev i s 2])
          (companionMatrix2 kpZ kdZ *ᵥ ![ep i t 2, ev i t 2] + ![0, dZ k i t]) t ∧
        HasDerivAt (fun s ↦ ![ep i s 0, ev i s 0])
          (companionMatrix2 kpXY kdXY *ᵥ ![ep i t 0, ev i t 0] + ![sDotX k i t, dX k i t]) t ∧
        HasDerivAt (fun s ↦ ![ep i s 1, ev i s 1])
          (companionMatrix2 kpXY kdXY *ᵥ ![ep i t 1, ev i t 1] + ![sDotY k i t, dY k i t]) t ∧
        HasDerivAt (fun s ↦ epsT_seg k i s) (-alphaT * epsT_seg k i t + dT k i t) t ∧
        |sDotX k i t| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) +
          cQ * ((1 - cL1) * qBound) + cEta * eta + cFloor ∧
        |sDotY k i t| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) +
          cQ * ((1 - cL1) * qBound) + cEta * eta + cFloor ∧
        |dZ k i t| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) +
          cQ * ((1 - cL1) * qBound) + cEta * eta + cFloor +
          cTilt * (cableTension (Tvec i t) * (1 - Real.cos (theta i t))) ∧
        |dX k i t| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) +
          cQ * ((1 - cL1) * qBound) + cEta * eta + cFloor ∧
        |dY k i t| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) +
          cQ * ((1 - cL1) * qBound) + cEta * eta + cFloor ∧
        |dT k i t| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) +
          cQ * ((1 - cL1) * qBound) + cEta * eta + cFloor := by
    intro k _ _ t ht i hik
    have htGe0 := nonneg_time_in_segment_Ioo σ htPickup hHorizPos k ht
    have hNoFault := not_fault_time_in_segment_Ioo σ k ht
    obtain ⟨_, _, hDrones⟩ := hTraj.2.2.2.1 t htGe0 hNoFault
    obtain ⟨hPDrone, vDot, _, _, hVDrone, _, _, hEOM, _⟩ := hDrones i
    let obs : ℝ → LocalObservation := fun s ↦
      ⟨(x s).drone i, cableTension (Tvec i s), (x s).payload.vel, pRef, vRef⟩
    have hAltODE := l1_closedLoop_altitude_error_ode_qpScaled gains (deltaI i) (P.mDrone i) P.g
      (P.hmDrone i) P.hg (uAd i) pRef vRef (fun s ↦ ((x s).drone i).pos)
      (fun s ↦ ((x s).drone i).vel) (fun s ↦ (x s).payload.vel) (Tvec i) (wDrone i)
      (fun s ↦ ((x s).drone i).att) (fun s ↦ ((x s).drone i).omega) t (aRef t) vDot (theta i t)
      (hPRef t) (hVRef t) hPDrone hVDrone obs (fun _ ↦ rfl) hEOM (hTensZ i t) (hQPInt k t i ht)
    have hXODE := l1_closedLoop_horizontal_error_ode_qpScaled gains (deltaI i) (P.mDrone i) P.g
      (P.hmDrone i) P.hg (uAd i) pRef vRef (fun s ↦ ((x s).drone i).pos)
      (fun s ↦ ((x s).drone i).vel) (fun s ↦ (x s).payload.vel) (Tvec i) (wDrone i)
      (fun s ↦ ((x s).drone i).att) t (aRef t) vDot 0 (sDot i 0 t) (horizDist i 0 t)
      (hPRef t) (hVRef t) hPDrone hVDrone (hShiftDeriv i t 0) obs hEOM
      (hQPInt k t i ht) (hHorizAccel k t i 0 ht hik)
    have hYODE := l1_closedLoop_horizontal_error_ode_qpScaled gains (deltaI i) (P.mDrone i) P.g
      (P.hmDrone i) P.hg (uAd i) pRef vRef (fun s ↦ ((x s).drone i).pos)
      (fun s ↦ ((x s).drone i).vel) (fun s ↦ (x s).payload.vel) (Tvec i) (wDrone i)
      (fun s ↦ ((x s).drone i).att) t (aRef t) vDot 1 (sDot i 1 t) (horizDist i 1 t)
      (hPRef t) (hVRef t) hPDrone hVDrone (hShiftDeriv i t 1) obs hEOM
      (hQPInt k t i ht) (hHorizAccel k t i 1 ht hik)
    obtain ⟨hdEpsT, hs0Bd, hs1Bd, hdZBd, hdXBd, hdYBd, hdTBd⟩ := hResidContract k t ht i hik
    exact ⟨hAltODE, hXODE, hYODE, hdEpsT, hs0Bd, hs1Bd, hdZBd, hdXBd, hdYBd, hdTBd⟩
  obtain ⟨Γf, cDwell, TOvershoot, TFloor, _, hGen⟩ := hybridPracticalISS_general P σ htPickup
    hHoriz0 hHorizPos activeSet hH3 theta hThetaMax hMargin wDrone wPayload hwBound.1 hQEffNn hEta0
    hDist hTilt (kpZ := kpZ) (kdZ := kdZ) (kpXY := kpXY) (kdXY := kdXY)
    haZ0 hDetZ haXY0 hDetXY hAlphaMinPos hAT hwZ hwXY hKappa
    hcW hcTilt hcFloor hcRedist hgZPos hgXYPos ⟨hChanZ, hChanXY⟩ ep ev Tvec Tqs epsT_seg sDotX
    sDotY dZ dX dY dT bf hEpCont hEvCont hTvecBound hEpsTCont hEpsTEq hEpsTJump hBfBound
    hClosedLoopODE
  have hGen' : IsHybridPracticalISSConclusion P.N F σ.tStar σ.iStar tPickup T wBound
      ((1 - cL1) * qBound) eta lam ρ xiNorm Vpre Tvec Tqs β γW γQ γEta eFloor Γf cDwell
      TOvershoot TFloor := by
    simpa only [← modalLyapunovP_def] using hGen
  have hQMono : γQ ((1 - cL1) * qBound) ≤ γQ qBound :=
    hGen'.1.2.2.2.1.monotoneOn hQEffNn hqBound hQEffLe
  refine ⟨hEquiv.2, hEquiv.1, hCausal, hEtaMax, hQMono, Γf, cDwell, TOvershoot, TFloor, hGen',
    ⟨⟨hGen'.1.1, hGen'.1.2.1, hGen'.1.2.2.1, hGen'.1.2.2.2.1, hGen'.1.2.2.2.2.1,
      hGen'.1.2.2.2.2.2.1, hGen'.1.2.2.2.2.2.2.1, hGen'.1.2.2.2.2.2.2.2.1, fun t ht ↦ ?_⟩,
      hGen'.2.1, hGen'.2.2⟩⟩
  obtain ⟨ht0, hXi⟩ := hGen'.1.2.2.2.2.2.2.2.2 t ht
  exact ⟨ht0, by linarith⟩

end L1Preservation

/-! ### 2. Soft-Constrained Receding-Horizon MPC Preservation -/

section MPCPreservation

/-- Decentralized cascade controller with the single-step convex QP replaced by the first input
`UOpt 0` of a solved receding-horizon MPC program `HorizonMPCProblem Np` (Subsection 5.2/5.4,
`fig:controller-cascade`). -/
noncomputable def mpcCascadeController (gains : CascadeGains) (m g : ℝ)
    (uStep0 : (ℝ → LocalObservation) → ℝ → EuclideanSpace ℝ (Fin 3)) :
    (ℝ → LocalObservation) → ℝ → ℝ × EuclideanSpace ℝ (Fin 3) :=
  fun obs t ↦
    let ob := obs t
    let adStar := uStep0 obs t
    (commandedThrust m g (adStar 2) ob.tension gains.fMin gains.fMax gains.hfBounds.le,
      attitudeTorqueCmd gains.kpAtt gains.kdAtt gains.thetaMax gains.tauMax g
        gains.hThetaMax.1.le gains.hTauMax.le adStar ob.drone.att ob.drone.omega)

lemma mpcCascadeController_def (gains : CascadeGains) (m g : ℝ)
    (uStep0 : (ℝ → LocalObservation) → ℝ → EuclideanSpace ℝ (Fin 3))
    (obs : ℝ → LocalObservation) (t : ℝ) :
    mpcCascadeController gains m g uStep0 obs t =
      let ob := obs t
      let adStar := uStep0 obs t
      (commandedThrust m g (adStar 2) ob.tension gains.fMin gains.fMax gains.hfBounds.le,
        attitudeTorqueCmd gains.kpAtt gains.kdAtt gains.thetaMax gains.tauMax g
          gains.hThetaMax.1.le gains.hTauMax.le adStar ob.drone.att ob.drone.omega) := rfl

/-- When `uStep0` depends causally on `obs|_{[0, t]}`, `mpcCascadeController` belongs to
`IsCausalLocalController` regardless of MPC horizon slack activation. -/
theorem mpcCascadeController_mem_piLoc (gains : CascadeGains) (m g : ℝ)
    (uStep0 : (ℝ → LocalObservation) → ℝ → EuclideanSpace ℝ (Fin 3))
    (hCausal : ∀ t, 0 ≤ t → ∀ obs₁ obs₂ : ℝ → LocalObservation,
      (∀ s ∈ Set.Icc 0 t, obs₁ s = obs₂ s) → uStep0 obs₁ t = uStep0 obs₂ t) :
    IsCausalLocalController gains.fMin gains.fMax gains.tauMax
      (mpcCascadeController gains m g uStep0) := by
  rw [isCausalLocalController_iff]
  refine ⟨fun t ht obs₁ obs₂ hObs ↦ ?_, fun obs t _ ↦ ?_⟩
  · have hEq : obs₁ t = obs₂ t := hObs t ⟨ht, le_rfl⟩
    have hU := hCausal t ht obs₁ obs₂ hObs
    simp only [mpcCascadeController_def, hEq, hU]
  · rw [isInActuatorSet_iff]
    exact ⟨commandedThrust_mem_Icc _ _ _ _ _ _ gains.hfBounds.le, fun j ↦
      attitudeTorqueCmd_mem_Icc _ _ _ _ _ gains.hThetaMax.1.le gains.hTauMax.le _ _ _ j⟩

/-- Subsection 5.4 (Soft-constrained receding-horizon MPC): replacing the single-step QP with
`HorizonMPCProblem Np` on a closed-loop trajectory `hTraj`:
1. ensures unconditional box feasibility at every tick (`mpc_unconditional_feasibility_box`),
2. bounds tension slacks by `√Np * Lq * epsBar` (`mpc_slack_activation_bound`),
3. collapses to `sOpt = 0` when the nominal optimizer satisfies the perturbed ceiling,
4. when `Np = 1` with stage cost `qpObjective` and box `IsQPFeasible` and non-binding ceiling at
   `qpClosedFormSol`, recovers `(UOpt 0, sOpt) = (qpClosedFormSol, 0)` and equals
   `baselineCascadeController` verbatim, and
5. derives `IsHybridPracticalISSConclusion` from the MPC closed-loop trajectory with unchanged
   `(β, γW, γQ, γEta, λ, ρ)` while absorbing `|κ_QP a_target - u_0| ≤ cMpc` into `cFloor + cMpc`.
-/
theorem mpc_extension_preserves_stability
    (P : TransportPlant) (gains : CascadeGains)
    (hGainsFMin : gains.fMin = P.fMin) (hGainsFMax : gains.fMax = P.fMax)
    (hGainsTauMax : gains.tauMax = P.tauMax)
    (hOverZ : 4 * (qpTrackingWeightRatio gains.wt gains.we * gains.kpZ) <
      (qpTrackingWeightRatio gains.wt gains.we * gains.kdZ) ^ 2)
    (hOverXY : 4 * (qpTrackingWeightRatio gains.wt gains.we * gains.kpXY) <
      (qpTrackingWeightRatio gains.wt gains.we * gains.kdXY) ^ 2)
    {Np : ℕ} (hNpPos : 0 < Np)
    (deltaI : Fin P.N → EuclideanSpace ℝ (Fin 3))
    (probNom probPert : Fin P.N → (ℝ → LocalObservation) → ℝ → HorizonMPCProblem Np)
    (UNom UOpt : Fin P.N → (ℝ → LocalObservation) → ℝ → Fin Np → EuclideanSpace ℝ (Fin 3))
    (sOpt : Fin P.N → (ℝ → LocalObservation) → ℝ → Fin Np → ℝ)
    (q qStar : Fin 2 → ℝ) (epsBar Lq : ℝ) (hq : ‖q - qStar‖ ≤ epsBar) (hLq : 0 ≤ Lq)
    (hProbMatch : ∀ i obs t,
      (probPert i obs t).uMin = (probNom i obs t).uMin ∧
      (probPert i obs t).uMax = (probNom i obs t).uMax ∧
      (probPert i obs t).tMax = (probNom i obs t).tMax ∧
      (probPert i obs t).stageCost = (probNom i obs t).stageCost ∧
      (∀ U k, |(probPert i obs t).predTension U k - (probNom i obs t).predTension U k| ≤
        Lq * ‖q - qStar‖) ∧
      (∀ k j, (probNom i obs t).uMin k j ≤ UNom i obs t k j ∧
        UNom i obs t k j ≤ (probNom i obs t).uMax k j) ∧
      (∀ U, (∀ k j, (probNom i obs t).uMin k j ≤ U k j ∧ U k j ≤ (probNom i obs t).uMax k j) →
        (probNom i obs t).stageCost (UNom i obs t) ≤ (probNom i obs t).stageCost U) ∧
      (∀ k, (probNom i obs t).predTension (UNom i obs t) k ≤ (probNom i obs t).tMax) ∧
      IsMPCOptimal (probPert i obs t) (UOpt i obs t) (sOpt i obs t))
    (hUCausal : ∀ i t, 0 ≤ t → ∀ obs₁ obs₂ : ℝ → LocalObservation,
      (∀ s ∈ Set.Icc 0 t, obs₁ s = obs₂ s) → UOpt i obs₁ t ⟨0, hNpPos⟩ = UOpt i obs₂ t ⟨0, hNpPos⟩)
    (hOneStepLink : ∀ h1 : Np = 1, ∀ i obs t,
      let ob := obs t
      let ep := slotPosError (ob.refPos t) (deltaI i) gains.dRope gains.kSwing gains.sMax
        ob.payloadVel ob.drone.pos
      let ev := slotVelError (ob.refVel t) ob.drone.vel
      let aTarget := outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing
        gains.kSwing ep ev ob.payloadVel 0
      let aTilt := qpTiltCeiling P.g gains.thetaMax
      let azMin := qpVerticalMin gains.fMin ob.tension (P.mDrone i) P.g
      let azMax := qpVerticalMax gains.fMax ob.tension (P.mDrone i) P.g
      (∀ ad : EuclideanSpace ℝ (Fin 3),
        (∀ j, (probPert i obs t).uMin ⟨0, hNpPos⟩ j ≤ ad j ∧
          ad j ≤ (probPert i obs t).uMax ⟨0, hNpPos⟩ j) ↔
        IsQPFeasible aTilt azMin azMax ad) ∧
      (∀ U, (probPert i obs t).stageCost U =
        qpObjective gains.wt gains.we aTarget (U ⟨0, hNpPos⟩)))
    (pRef vRef aRef : ℝ → EuclideanSpace ℝ (Fin 3))
    (hPRef : ∀ t, HasDerivAt pRef (vRef t) t) (hVRef : ∀ t, HasDerivAt vRef (aRef t) t)
    {F : ℕ} (σ : FaultSchedule P.N F P.L P.g)
    (wDrone : Fin P.N → ℝ → EuclideanSpace ℝ (Fin 3)) (wPayload : ℝ → EuclideanSpace ℝ (Fin 3))
    (x : ℝ → PlantState P.N) (Tvec : Fin P.N → ℝ → EuclideanSpace ℝ (Fin 3))
    (hTraj : IsClosedLoopTrajectory P pRef vRef
      (fun i ↦ mpcCascadeController gains (P.mDrone i) P.g
        (fun obs t ↦ UOpt i obs t ⟨0, hNpPos⟩))
      σ wDrone wPayload x Tvec)
    {tPickup T : ℝ} (htPickup : 0 ≤ tPickup) (hHoriz0 : F = 0 → tPickup ≤ T)
    (hHorizPos : ∀ h : 0 < F, tPickup < σ.tStar ⟨0, h⟩ ∧
      σ.tStar ⟨F - 1, Nat.sub_lt h Nat.one_pos⟩ ≤ T)
    {tauSlackMax etaMax : ℝ} (hH1 : SlackExcursionBudget tauSlackMax etaMax)
    (theta : Fin P.N → ℝ → ℝ) {thetaCMax : ℝ}
    (hThetaMax : thetaCMax ∈ Set.Ioo (0 : ℝ) (Real.pi / 2))
    (hTensZ : ∀ i t, Tvec i t 2 = cableTension (Tvec i t) * Real.cos (theta i t))
    (hMargin : ∀ k : ℕ, k < F → HasActuatorMargin P.mPayload P.g P.kappaAct P.fMax P.N (k + 1))
    {wBound qBound eta : ℝ} (hwBound : 0 ≤ wBound ∧ wBound ≤ P.wMax) (hqBound : 0 ≤ qBound)
    (hSlackDom : ∀ i : Fin P.N,
      (fun t ↦ cableLength ((x t).drone i).pos (x t).payload.pos, eta) ∈
        SlackExcursionDomain P.L tauSlackMax etaMax)
    (hDist : IsAdmissibleDisturbance wBound wDrone wPayload)
    (hTilt : ∀ i t, t ∈ Set.Icc tPickup T → |theta i t| ≤ thetaCMax)
    {alphaT wZ wXY kappaV cW cQ cEta cTilt cFloor cMpc cRedist : ℝ}
    (hAT : min
      (modalDecayRate (qpTrackingWeightRatio gains.wt gains.we * gains.kpZ)
        (qpTrackingWeightRatio gains.wt gains.we * gains.kdZ))
      (modalDecayRate (qpTrackingWeightRatio gains.wt gains.we * gains.kpXY)
        (qpTrackingWeightRatio gains.wt gains.we * gains.kdXY)) ≤ alphaT)
    (hwZ : 0 < wZ) (hwXY : 0 < wXY) (hKappa : 0 < kappaV)
    (hcW : 0 ≤ cW) (hcTilt : 0 ≤ cTilt) (hcFloor : 0 ≤ cFloor) (hcMpc : 0 ≤ cMpc)
    (hcRedist : 0 ≤ cRedist)
    (Tqs : Fin P.N → ℝ → ℝ) (epsT_seg : Fin (F + 1) → Fin P.N → ℝ → ℝ)
    (dT : Fin (F + 1) → Fin P.N → ℝ → ℝ) (bf : Fin F → Fin P.N → ℝ)
    (sDot : Fin P.N → Fin 2 → ℝ → ℝ) (horizDist : Fin P.N → Fin 2 → ℝ → ℝ)
    (hTvecBound : ∀ i t, t ∈ Set.Icc tPickup T → cableTension (Tvec i t) ≤ P.fMax)
    (hEpsTCont : ∀ k : Fin (F + 1), ∀ i,
      ContinuousOn (epsT_seg k i) (Set.Icc (segLeft tPickup σ.tStar k) (segRight T σ.tStar k)))
    (hEpsTEq : ∀ (k : Fin (F + 1)) (t : ℝ),
      t ∈ Set.Icc (segLeft tPickup σ.tStar k) (segRight T σ.tStar k) →
      (k.1 < F → t < segRight T σ.tStar k) →
      ∀ i ∈ segSurvivorSet P.N F σ.tStar σ.iStar k,
        epsT_seg k i t = cableTension (Tvec i t) - Tqs i t)
    (hEpsTJump : ∀ m : Fin F, ∀ i ∈ segSurvivorSet P.N F σ.tStar σ.iStar m.succ,
      epsT_seg m.succ i (σ.tStar m) = epsT_seg m.castSucc i (σ.tStar m) - bf m i)
    (hBfBound : ∀ m : Fin F, ∀ i ∈ segSurvivorSet P.N F σ.tStar σ.iStar m.succ,
      |bf m i| ≤ cRedist * postFaultLoad P.mPayload P.g P.N (m.1 + 1))
    (hShiftDeriv : ∀ i t, ∀ j : Fin 2, HasDerivAt
      (fun s ↦ antiSwingShift gains.kSwing gains.sMax (x s).payload.vel ⟨j.1, by omega⟩)
      (sDot i j t) t)
    (hMPCVertInt : ∀ (k : Fin (F + 1)) (t : ℝ) (i : Fin P.N),
      t ∈ Set.Ioo (segLeft tPickup σ.tStar k) (segRight T σ.tStar k) →
      let obs : ℝ → LocalObservation := fun s ↦
        ⟨(x s).drone i, cableTension (Tvec i s), (x s).payload.vel, pRef, vRef⟩
      let epVal := slotPosError (pRef t) (deltaI i) gains.dRope gains.kSwing gains.sMax
        (x t).payload.vel ((x t).drone i).pos
      let evVal := slotVelError (vRef t) ((x t).drone i).vel
      let aTarget := outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing
        gains.kSwing epVal evVal (x t).payload.vel 0
      let kappaQP := qpTrackingWeightRatio gains.wt gains.we
      let u0 := UOpt i obs t ⟨0, hNpPos⟩
      |kappaQP * aTarget 0| ≤ qpTiltCeiling P.g gains.thetaMax ∧
      |kappaQP * aTarget 1| ≤ qpTiltCeiling P.g gains.thetaMax ∧
      qpVerticalMin gains.fMin (cableTension (Tvec i t)) (P.mDrone i) P.g ≤
        kappaQP * aTarget 2 ∧
      kappaQP * aTarget 2 ≤
        qpVerticalMax gains.fMax (cableTension (Tvec i t)) (P.mDrone i) P.g ∧
      qpVerticalMin gains.fMin (cableTension (Tvec i t)) (P.mDrone i) P.g ≤ u0 2 ∧
      u0 2 ≤ qpVerticalMax gains.fMax (cableTension (Tvec i t)) (P.mDrone i) P.g)
    (hHorizAccel : ∀ (k : Fin (F + 1)) (t : ℝ) (i : Fin P.N) (j : Fin 2),
      t ∈ Set.Ioo (segLeft tPickup σ.tStar k) (segRight T σ.tStar k) →
      i ∈ segSurvivorSet P.N F σ.tStar σ.iStar k →
      let obs : ℝ → LocalObservation := fun s ↦
        ⟨(x s).drone i, cableTension (Tvec i s), (x s).payload.vel, pRef, vRef⟩
      let u0 := UOpt i obs t ⟨0, hNpPos⟩
      let fCmd := (mpcCascadeController gains (P.mDrone i) P.g
        (fun o s ↦ UOpt i o s ⟨0, hNpPos⟩) obs t).1
      fCmd * ((((x t).drone i).att : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![0, 0, 1]) ⟨j.1, by omega⟩ =
        P.mDrone i * u0 ⟨j.1, by omega⟩ + P.mDrone i * horizDist i j t)
    (hResidMPC : ∀ (k : Fin (F + 1)),
      ∀ t ∈ Set.Ioo (segLeft tPickup σ.tStar k) (segRight T σ.tStar k),
      ∀ i ∈ segSurvivorSet P.N F σ.tStar σ.iStar k,
        let kappaQP := qpTrackingWeightRatio gains.wt gains.we
        let obs : ℝ → LocalObservation := fun s ↦
          ⟨(x s).drone i, cableTension (Tvec i s), (x s).payload.vel, pRef, vRef⟩
        let epVal := slotPosError (pRef t) (deltaI i) gains.dRope gains.kSwing gains.sMax
          (x t).payload.vel ((x t).drone i).pos
        let evVal := slotVelError (vRef t) ((x t).drone i).vel
        let aTarget := outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing
          gains.kSwing epVal evVal (x t).payload.vel 0
        let u0 := UOpt i obs t ⟨0, hNpPos⟩
        let fCmd := (mpcCascadeController gains (P.mDrone i) P.g
          (fun o s ↦ UOpt i o s ⟨0, hNpPos⟩) obs t).1
        let dZBase := aRef t 2 - (cableTension (Tvec i t) * (1 - Real.cos (theta i t)) -
          fCmd * (1 - (((x t).drone i).att : Matrix (Fin 3) (Fin 3) ℝ) 2 2) +
          wDrone i t 2) / P.mDrone i
        let dXBase := aRef t 0 - horizDist i 0 t + (Tvec i t 0 - wDrone i t 0) / P.mDrone i +
          kappaQP * gains.wSwing * gains.kSwing * (x t).payload.vel 0
        let dYBase := aRef t 1 - horizDist i 1 t + (Tvec i t 1 - wDrone i t 1) / P.mDrone i +
          kappaQP * gains.wSwing * gains.kSwing * (x t).payload.vel 1
        |kappaQP * aTarget 0 - u0 0| ≤ cMpc ∧
        |kappaQP * aTarget 1 - u0 1| ≤ cMpc ∧
        |kappaQP * aTarget 2 - u0 2| ≤ cMpc ∧
        HasDerivAt (fun s ↦ epsT_seg k i s) (-alphaT * epsT_seg k i t + dT k i t) t ∧
        |sDot i 0 t| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qBound + cEta * eta + cFloor ∧
        |sDot i 1 t| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qBound + cEta * eta + cFloor ∧
        |dZBase| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qBound + cEta * eta + cFloor +
          cTilt * (cableTension (Tvec i t) * (1 - Real.cos (theta i t))) ∧
        |dXBase| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qBound + cEta * eta + cFloor ∧
        |dYBase| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qBound + cEta * eta + cFloor ∧
        |dT k i t| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qBound + cEta * eta + cFloor) :
    let piMPC : Fin P.N → (ℝ → LocalObservation) → ℝ → ℝ × EuclideanSpace ℝ (Fin 3) :=
      fun i ↦ mpcCascadeController gains (P.mDrone i) P.g
        (fun obs t ↦ UOpt i obs t ⟨0, hNpPos⟩)
    let ep : Fin P.N → ℝ → EuclideanSpace ℝ (Fin 3) := fun i s ↦
      slotPosError (pRef s) (deltaI i) gains.dRope gains.kSwing gains.sMax
        (x s).payload.vel ((x s).drone i).pos
    let ev : Fin P.N → ℝ → EuclideanSpace ℝ (Fin 3) := fun i s ↦
      slotVelError (vRef s) ((x s).drone i).vel
    let epsT : Fin P.N → ℝ → ℝ := fun i t ↦ cableTension (Tvec i t) - Tqs i t
    let xiNorm : ℝ → ℝ := trajectoryErrorNorm P.N F σ.tStar σ.iStar ep ev epsT
    let kappaQP := qpTrackingWeightRatio gains.wt gains.we
    let kpZ := kappaQP * gains.kpZ
    let kdZ := kappaQP * gains.kdZ
    let kpXY := kappaQP * gains.kpXY
    let kdXY := kappaQP * gains.kdXY
    let alphaMin := min (modalDecayRate kpZ kdZ) (modalDecayRate kpXY kdXY)
    let Vpre : ℕ → ℝ :=
      preFaultCompositeLyapunov P.N F σ.tStar σ.iStar
        (modalLyapunovP kpZ kdZ) (modalLyapunovP kpXY kdXY) wZ wXY kappaV ep ev epsT_seg
    let ρ := dwellContraction alphaMin (pendulumPeriod P.L P.g)
    let lam := alphaMin / 2
    let aZ := kdZ ^ 2 - 2 * kpZ
    let dZMat := (2 : ℝ)
    let aXY := kdXY ^ 2 - 2 * kpXY
    let dXYMat := (2 : ℝ)
    let gZ := 1 / modalDecayRate kpZ kdZ
    let gXY := (kdXY ^ 2 + 2) / modalDecayRate kpXY kdXY
    let cLow := issLowCoeff wZ aZ kdZ dZMat wXY aXY kdXY dXYMat kappaV
    let cCommon := issCommonGain wZ gZ wXY gXY kappaV alphaMin
    let β := issKLKernel wZ aZ kdZ dZMat wXY aXY kdXY dXYMat kappaV alphaMin
    let γW : ℝ → ℝ := issLinearGain (issWeightConst P.N cCommon (2 * cW) 1) cLow alphaMin
    let γQ : ℝ → ℝ := issLinearGain (issWeightConst P.N cCommon cQ 1) cLow alphaMin
    let γEta : ℝ → ℝ := issLinearGain (issWeightConst P.N cCommon cEta 1) cLow alphaMin
    let eFloor : ℝ := issLinearGain (issWeightConst P.N cCommon 1 0) cLow alphaMin
      ((cFloor + cMpc) + cTilt * P.fMax * (1 - Real.cos thetaCMax))
    (∀ i, IsCausalLocalController P.fMin P.fMax P.tauMax (piMPC i)) ∧
    (∀ i obs t, ∃ U s, IsMPCFeasible (probPert i obs t) U s) ∧
    (∀ i obs t (k : Fin Np), |sOpt i obs t k| ≤ Real.sqrt Np * (Lq * epsBar)) ∧
    (∀ i obs t, (∀ k, (probPert i obs t).predTension (UNom i obs t) k ≤
      (probPert i obs t).tMax) → sOpt i obs t = 0) ∧
    (∀ h1 : Np = 1, ∀ i obs t,
      let ob := obs t
      let epVal := slotPosError (ob.refPos t) (deltaI i) gains.dRope gains.kSwing gains.sMax
        ob.payloadVel ob.drone.pos
      let evVal := slotVelError (ob.refVel t) ob.drone.vel
      let aTarget := outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing
        gains.kSwing epVal evVal ob.payloadVel 0
      let aTilt := qpTiltCeiling P.g gains.thetaMax
      let haTilt : 0 ≤ aTilt := (qpTiltCeiling_pos P.hg gains.thetaMax_mem_Ioo).le
      let azMin := qpVerticalMin gains.fMin ob.tension (P.mDrone i) P.g
      let azMax := qpVerticalMax gains.fMax ob.tension (P.mDrone i) P.g
      let haz : azMin ≤ azMax := qpVerticalMin_le_qpVerticalMax (P.hmDrone i) gains.hfBounds.le
      let adStar := qpClosedFormSol gains.wt gains.we aTilt azMin azMax haTilt haz aTarget
      (probPert i obs t).predTension (fun _ ↦ adStar) ⟨0, hNpPos⟩ ≤ (probPert i obs t).tMax →
      UOpt i obs t ⟨0, hNpPos⟩ = adStar ∧ sOpt i obs t = 0 ∧
      piMPC i obs t = baselineCascadeController gains (deltaI i) (P.mDrone i) P.g
        (P.hmDrone i) P.hg obs t) ∧
    eta ≤ 0.025 ∧
    ∃ (Γf cDwell TOvershoot TFloor : ℝ),
      IsHybridPracticalISSConclusion P.N F σ.tStar σ.iStar tPickup T wBound qBound eta lam ρ
        xiNorm Vpre Tvec Tqs β γW γQ γEta eFloor Γf cDwell TOvershoot TFloor := by
  intro piMPC ep ev epsT xiNorm kappaQP kpZ kdZ kpXY kdXY alphaMin Vpre ρ lam
    aZ dZMat aXY dXYMat gZ gXY cLow cCommon β γW γQ γEta eFloor
  have hCausal : ∀ i, IsCausalLocalController P.fMin P.fMax P.tauMax (piMPC i) := fun i ↦ by
    rw [← hGainsFMin, ← hGainsFMax, ← hGainsTauMax]
    exact mpcCascadeController_mem_piLoc gains (P.mDrone i) P.g
      (fun obs t ↦ UOpt i obs t ⟨0, hNpPos⟩) (hUCausal i)
  have hFeas : ∀ i obs t, ∃ U s, IsMPCFeasible (probPert i obs t) U s := fun i obs t ↦
    mpc_unconditional_feasibility_box (probPert i obs t)
  have hSlackBd : ∀ i obs t (k : Fin Np),
      |sOpt i obs t k| ≤ Real.sqrt Np * (Lq * epsBar) := fun i obs t k ↦ by
    obtain ⟨huMin, huMax, htMax, hCost, hLip, hBox, hOptN, hCeil, hOpt⟩ := hProbMatch i obs t
    exact (mpc_slack_activation_bound (probNom i obs t) (probPert i obs t) huMin huMax htMax
      hCost q qStar epsBar Lq hq hLq hLip (UNom i obs t) hBox hOptN hCeil
      (UOpt i obs t) (sOpt i obs t) hOpt).2.1 k
  have hZeroSlack : ∀ i obs t,
      (∀ k, (probPert i obs t).predTension (UNom i obs t) k ≤ (probPert i obs t).tMax) →
      sOpt i obs t = 0 := fun i obs t hCeil ↦ by
    obtain ⟨huMin, huMax, _, hCost, _, hBox, hOptN, _, hOpt⟩ := hProbMatch i obs t
    have hBoxP : ∀ k j, (probPert i obs t).uMin k j ≤ UNom i obs t k j ∧
        UNom i obs t k j ≤ (probPert i obs t).uMax k j := by
      simpa [huMin, huMax] using hBox
    have hOptP : ∀ U, (∀ k j, (probPert i obs t).uMin k j ≤ U k j ∧
          U k j ≤ (probPert i obs t).uMax k j) →
        (probPert i obs t).stageCost (UNom i obs t) ≤ (probPert i obs t).stageCost U := by
      intro U hU
      rw [hCost]
      exact hOptN U (by simpa [huMin, huMax] using hU)
    exact mpc_zero_slack_when_unconstrained_feasible (probPert i obs t) (UNom i obs t) hBoxP hOptP
      hCeil (UOpt i obs t) (sOpt i obs t) hOpt
  have hReduce1 : ∀ h1 : Np = 1, ∀ i obs t,
      let ob := obs t
      let epVal := slotPosError (ob.refPos t) (deltaI i) gains.dRope gains.kSwing gains.sMax
        ob.payloadVel ob.drone.pos
      let evVal := slotVelError (ob.refVel t) ob.drone.vel
      let aTarget := outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing
        gains.kSwing epVal evVal ob.payloadVel 0
      let aTilt := qpTiltCeiling P.g gains.thetaMax
      let haTilt : 0 ≤ aTilt := (qpTiltCeiling_pos P.hg gains.thetaMax_mem_Ioo).le
      let azMin := qpVerticalMin gains.fMin ob.tension (P.mDrone i) P.g
      let azMax := qpVerticalMax gains.fMax ob.tension (P.mDrone i) P.g
      let haz : azMin ≤ azMax := qpVerticalMin_le_qpVerticalMax (P.hmDrone i) gains.hfBounds.le
      let adStar := qpClosedFormSol gains.wt gains.we aTilt azMin azMax haTilt haz aTarget
      (probPert i obs t).predTension (fun _ ↦ adStar) ⟨0, hNpPos⟩ ≤ (probPert i obs t).tMax →
      UOpt i obs t ⟨0, hNpPos⟩ = adStar ∧ sOpt i obs t = 0 ∧
      piMPC i obs t = baselineCascadeController gains (deltaI i) (P.mDrone i) P.g
        (P.hmDrone i) P.hg obs t := by
    intro h1 i obs t ob epVal evVal aTarget aTilt haTilt azMin azMax haz adStar hLoose
    obtain ⟨hBoxIff, hStageEq⟩ := hOneStepLink h1 i obs t
    obtain ⟨_, _, _, _, _, _, _, _, hOpt⟩ := hProbMatch i obs t
    obtain ⟨hAdFeas, hAdOpt, hAdUniq⟩ :=
      qpClosedFormSol_isUniqueGlobalMin gains.hWt gains.hWe haTilt haz aTarget
    let UAd : Fin Np → EuclideanSpace ℝ (Fin 3) := fun _ ↦ adStar
    have hIdxEq : ∀ k : Fin Np, k = ⟨0, hNpPos⟩ := fun k ↦ Fin.ext (by omega)
    have hUAdBox : ∀ k j, (probPert i obs t).uMin k j ≤ UAd k j ∧
        UAd k j ≤ (probPert i obs t).uMax k j := fun k j ↦ by
      rw [hIdxEq k]
      exact ((hBoxIff adStar).mpr hAdFeas) j
    have hUAdOpt : ∀ U, (∀ k j, (probPert i obs t).uMin k j ≤ U k j ∧
          U k j ≤ (probPert i obs t).uMax k j) →
        (probPert i obs t).stageCost UAd ≤ (probPert i obs t).stageCost U := fun U hU ↦ by
      rw [hStageEq UAd, hStageEq U]
      exact hAdOpt (U ⟨0, hNpPos⟩) ((hBoxIff (U ⟨0, hNpPos⟩)).mp (hU ⟨0, hNpPos⟩))
    have hUAdCeil : ∀ k, (probPert i obs t).predTension UAd k ≤ (probPert i obs t).tMax :=
      fun k ↦ by rw [hIdxEq k]; exact hLoose
    have hs : sOpt i obs t = 0 :=
      mpc_zero_slack_when_unconstrained_feasible (probPert i obs t) UAd hUAdBox hUAdOpt
        hUAdCeil (UOpt i obs t) (sOpt i obs t) hOpt
    have hOptUFeas : IsQPFeasible aTilt azMin azMax (UOpt i obs t ⟨0, hNpPos⟩) :=
      (hBoxIff _).mp (hOpt.1.1 ⟨0, hNpPos⟩)
    have hObjLe : mpcObjective (probPert i obs t) (UOpt i obs t) (sOpt i obs t) ≤
        mpcObjective (probPert i obs t) UAd 0 :=
      hOpt.2 UAd 0 ⟨hUAdBox, fun _ ↦ le_rfl, fun k ↦ by simpa using hUAdCeil k⟩
    simp only [mpcObjective_def, hs, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero, add_zero] at hObjLe
    rw [hStageEq (UOpt i obs t), hStageEq UAd] at hObjLe
    have hU : UOpt i obs t ⟨0, hNpPos⟩ = adStar :=
      hAdUniq (UOpt i obs t ⟨0, hNpPos⟩) hOptUFeas
        (le_antisymm hObjLe (hAdOpt (UOpt i obs t ⟨0, hNpPos⟩) hOptUFeas))
    refine ⟨hU, hs, ?_⟩
    dsimp only [piMPC]
    rw [mpcCascadeController_def, baselineCascadeController_def]
    dsimp only
    rw [hU]
  have hi0 : Fin P.N := ⟨0, by have := P.hN; omega⟩
  have hEtaDom := mem_slackExcursionDomain_iff.mp (hSlackDom hi0)
  have hEta0 : 0 ≤ eta := hEtaDom.2.2.1
  have hEtaMax : eta ≤ 0.025 := hEtaDom.2.2.2.1.trans (slackExcursionBudget_iff.mp hH1).2.2.2
  obtain ⟨haZ0, hDetZ, haXY0, hDetXY, hAlphaMinPos, hgZPos, hgXYPos, hChanZ, hChanXY⟩ :=
    modal_channel_bundle hOverZ hOverXY
  let activeSet : ℝ → Fin P.N → Fin 3 × Fin 3 × Fin 3 := fun t i ↦
    let aTarget := outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing
      gains.kSwing (ep i t) (ev i t) (x t).payload.vel 0
    qpActiveRegime gains.wt gains.we (qpTiltCeiling P.g gains.thetaMax)
      (qpVerticalMin gains.fMin (cableTension (Tvec i t)) (P.mDrone i) P.g)
      (qpVerticalMax gains.fMax (cableTension (Tvec i t)) (P.mDrone i) P.g) aTarget
  have hH3 : ActiveRegimeQP activeSet (missionSchedule tPickup T σ.tStar) (F + 2) := by
    rw [activeRegimeQP_iff]
    intro k hk t ht
    have hk' : k < F + 1 := by omega
    rw [missionSchedule_eq_segLeft tPickup T σ.tStar ⟨k, hk'⟩,
      missionSchedule_succ_eq_segRight tPickup T σ.tStar ⟨k, hk'⟩] at ht
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    funext i
    have hIntS := hMPCVertInt ⟨k, hk'⟩ s i hs
    have hIntT := hMPCVertInt ⟨k, hk'⟩ t i ht
    exact (qpActiveRegime_eq_interior hIntS.1 hIntS.2.1 hIntS.2.2.1 hIntS.2.2.2.1).trans
      (qpActiveRegime_eq_interior hIntT.1 hIntT.2.1 hIntT.2.2.1 hIntT.2.2.2.1).symm
  have hSub : Set.Icc tPickup T ⊆ Set.Ici 0 := fun _ ht ↦ htPickup.trans ht.1
  have hEpCont : ∀ i, ContinuousOn (ep i) (Set.Icc tPickup T) := fun i ↦ by
    have hpRefCont : ContinuousOn pRef (Set.Icc tPickup T) :=
      (continuous_iff_continuousAt.mpr fun t ↦ (hPRef t).continuousAt).continuousOn
    have hShiftCont : ContinuousOn
        (fun s ↦ antiSwingShift gains.kSwing gains.sMax (x s).payload.vel) (Set.Icc tPickup T) :=
      (continuous_antiSwingShift gains.hKSwing gains.hSMax).comp_continuousOn (hTraj.2.1.mono hSub)
    have hEqEp : ep i = fun s ↦ (pRef s + deltaI i + gains.dRope • unitE3) +
        antiSwingShift gains.kSwing gains.sMax (x s).payload.vel - ((x s).drone i).pos := by
      ext s j; simp [ep, slotPosError_apply, dynamicSlotPos_apply, nominalSlotPos_apply]
    rw [hEqEp]
    exact (((hpRefCont.add continuousOn_const).add continuousOn_const).add hShiftCont).sub
      ((hTraj.2.2.1 i).1.mono hSub)
  have hEvCont : ∀ i, ContinuousOn (ev i) (Set.Icc tPickup T) := fun i ↦
    ((continuous_iff_continuousAt.mpr fun t ↦ (hVRef t).continuousAt).continuousOn).sub
      ((hTraj.2.2.1 i).2.1.mono hSub)
  let sDotX : Fin (F + 1) → Fin P.N → ℝ → ℝ := fun _ i t ↦ sDot i 0 t
  let sDotY : Fin (F + 1) → Fin P.N → ℝ → ℝ := fun _ i t ↦ sDot i 1 t
  let dZ : Fin (F + 1) → Fin P.N → ℝ → ℝ := fun _ i t ↦
    let obs : ℝ → LocalObservation := fun s ↦
      ⟨(x s).drone i, cableTension (Tvec i s), (x s).payload.vel, pRef, vRef⟩
    let aTarget := outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing
      gains.kSwing (ep i t) (ev i t) (x t).payload.vel 0
    let u0 := UOpt i obs t ⟨0, hNpPos⟩
    aRef t 2 - (cableTension (Tvec i t) * (1 - Real.cos (theta i t)) -
      (piMPC i obs t).1 * (1 - (((x t).drone i).att : Matrix (Fin 3) (Fin 3) ℝ) 2 2) +
      wDrone i t 2) / P.mDrone i + (kappaQP * aTarget 2 - u0 2)
  let dX : Fin (F + 1) → Fin P.N → ℝ → ℝ := fun _ i t ↦
    let obs : ℝ → LocalObservation := fun s ↦
      ⟨(x s).drone i, cableTension (Tvec i s), (x s).payload.vel, pRef, vRef⟩
    let aTarget := outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing
      gains.kSwing (ep i t) (ev i t) (x t).payload.vel 0
    let u0 := UOpt i obs t ⟨0, hNpPos⟩
    aRef t 0 - horizDist i 0 t + (Tvec i t 0 - wDrone i t 0) / P.mDrone i +
      kappaQP * gains.wSwing * gains.kSwing * (x t).payload.vel 0 + (kappaQP * aTarget 0 - u0 0)
  let dY : Fin (F + 1) → Fin P.N → ℝ → ℝ := fun _ i t ↦
    let obs : ℝ → LocalObservation := fun s ↦
      ⟨(x s).drone i, cableTension (Tvec i s), (x s).payload.vel, pRef, vRef⟩
    let aTarget := outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing
      gains.kSwing (ep i t) (ev i t) (x t).payload.vel 0
    let u0 := UOpt i obs t ⟨0, hNpPos⟩
    aRef t 1 - horizDist i 1 t + (Tvec i t 1 - wDrone i t 1) / P.mDrone i +
      kappaQP * gains.wSwing * gains.kSwing * (x t).payload.vel 1 + (kappaQP * aTarget 1 - u0 1)
  have hClosedLoopODE : ∀ (k : Fin (F + 1)) (reg : Fin P.N → Fin 3 × Fin 3 × Fin 3),
      (∀ t ∈ Set.Ioo (segLeft tPickup σ.tStar k) (segRight T σ.tStar k), activeSet t = reg) →
      ∀ t ∈ Set.Ioo (segLeft tPickup σ.tStar k) (segRight T σ.tStar k),
      ∀ i ∈ segSurvivorSet P.N F σ.tStar σ.iStar k,
        HasDerivAt (fun s ↦ ![ep i s 2, ev i s 2])
          (companionMatrix2 kpZ kdZ *ᵥ ![ep i t 2, ev i t 2] + ![0, dZ k i t]) t ∧
        HasDerivAt (fun s ↦ ![ep i s 0, ev i s 0])
          (companionMatrix2 kpXY kdXY *ᵥ ![ep i t 0, ev i t 0] + ![sDotX k i t, dX k i t]) t ∧
        HasDerivAt (fun s ↦ ![ep i s 1, ev i s 1])
          (companionMatrix2 kpXY kdXY *ᵥ ![ep i t 1, ev i t 1] + ![sDotY k i t, dY k i t]) t ∧
        HasDerivAt (fun s ↦ epsT_seg k i s) (-alphaT * epsT_seg k i t + dT k i t) t ∧
        |sDotX k i t| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qBound + cEta * eta +
          (cFloor + cMpc) ∧
        |sDotY k i t| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qBound + cEta * eta +
          (cFloor + cMpc) ∧
        |dZ k i t| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qBound + cEta * eta +
          (cFloor + cMpc) + cTilt * (cableTension (Tvec i t) * (1 - Real.cos (theta i t))) ∧
        |dX k i t| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qBound + cEta * eta +
          (cFloor + cMpc) ∧
        |dY k i t| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qBound + cEta * eta +
          (cFloor + cMpc) ∧
        |dT k i t| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qBound + cEta * eta +
          (cFloor + cMpc) := by
    intro k _ _ t ht i hik
    have htGe0 := nonneg_time_in_segment_Ioo σ htPickup hHorizPos k ht
    have hNoFault := not_fault_time_in_segment_Ioo σ k ht
    obtain ⟨_, _, hDrones⟩ := hTraj.2.2.2.1 t htGe0 hNoFault
    obtain ⟨hPDrone, vDot, _, _, hVDrone, _, _, hEOM, _⟩ := hDrones i
    let obs : ℝ → LocalObservation := fun s ↦
      ⟨(x s).drone i, cableTension (Tvec i s), (x s).payload.vel, pRef, vRef⟩
    let u0 := UOpt i obs t ⟨0, hNpPos⟩
    have hmPos := P.hmDrone i
    have hAltODE : HasDerivAt (fun s ↦ ![ep i s 2, ev i s 2])
        (companionMatrix2 kpZ kdZ *ᵥ ![ep i t 2, ev i t 2] + ![0, dZ k i t]) t := by
      have hepZ : ∀ s, ep i s 2 = pRef s 2 + deltaI i 2 + gains.dRope -
          ((x s).drone i).pos 2 := fun s ↦ by
        simp only [ep, slotPosError_apply, dynamicSlotPos_apply, nominalSlotPos_apply, unitE3_apply,
          antiSwingShift_z, add_zero]
        norm_num
      have hevZ : ∀ s, ev i s 2 = vRef s 2 - ((x s).drone i).vel 2 := fun s ↦ rfl
      have hDerEpZ : HasDerivAt (fun s ↦ ep i s 2) (ev i t 2) t := by
        have h1 := (((euclideanSpace_hasDerivAt_coord' (hPRef t) 2).add_const
          (deltaI i 2)).add_const gains.dRope).sub (euclideanSpace_hasDerivAt_coord' hPDrone 2)
        exact (h1.congr_of_eventuallyEq (Eventually.of_forall hepZ)).congr_deriv (by rw [hevZ])
      have hDerEvZ : HasDerivAt (fun s ↦ ev i s 2) (aRef t 2 - vDot 2) t :=
        ((euclideanSpace_hasDerivAt_coord' (hVRef t) 2).sub
          (euclideanSpace_hasDerivAt_coord' hVDrone 2)).congr_of_eventuallyEq
          (Eventually.of_forall hevZ)
      have hfCmdEq : (piMPC i obs t).1 = P.mDrone i * (P.g + u0 2) + cableTension (Tvec i t) := by
        dsimp only [piMPC]; rw [mpcCascadeController_def]; dsimp only [obs]
        have hVert := (hMPCVertInt k t i ht).2.2.2.2
        exact commandedThrust_eq_unclamped_of_qpVertical hmPos gains.hfBounds.le hVert.1 hVert.2
      have hDynZ : P.mDrone i * vDot 2 =
          (piMPC i obs t).1 * ((((x t).drone i).att : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![0, 0, 1]) 2 -
            P.mDrone i * P.g - cableTension (Tvec i t) * Real.cos (theta i t) + wDrone i t 2 := by
        rw [isDroneTranslationalEOM_iff] at hEOM
        have h2 := congr_fun (congrArg WithLp.ofLp hEOM) 2
        have hUnitEq : (unitE3 : Fin 3 → ℝ) = ![0, 0, 1] := rfl
        have hUnit2 : (![0, 0, 1] : Fin 3 → ℝ) 2 = 1 := rfl
        simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, WithLp.ofLp_add, Pi.smul_apply, Pi.sub_apply,
          Pi.add_apply, smul_eq_mul, rotMatMulVec_apply, hUnitEq, hUnit2, mul_one, hTensZ i t] at h2
        exact h2
      obtain ⟨hCancelZ, _⟩ :=
        tension_cancellation_so3_identity ((x t).drone i).att rfl hfCmdEq hDynZ
      have hvDotEq : vDot 2 = u0 2 + (cableTension (Tvec i t) * (1 - Real.cos (theta i t)) -
          (piMPC i obs t).1 * (1 - (((x t).drone i).att : Matrix (Fin 3) (Fin 3) ℝ) 2 2) +
          wDrone i t 2) / P.mDrone i := by
        calc vDot 2 = (P.mDrone i * vDot 2) / P.mDrone i := (mul_div_cancel_left₀ _ hmPos.ne').symm
          _ = _ := by rw [hCancelZ]; field_simp [hmPos.ne']; ring
      have hevDotEq : aRef t 2 - vDot 2 = -kpZ * ep i t 2 - kdZ * ev i t 2 + dZ k i t := by
        rw [hvDotEq]
        change (aRef t).ofLp 2 - (u0.ofLp 2 + _) = -(kappaQP * gains.kpZ) * (ep i t).ofLp 2 -
          (kappaQP * gains.kdZ) * (ev i t).ofLp 2 +
          ((aRef t).ofLp 2 - _ + (kappaQP * (gains.kpZ * (ep i t).ofLp 2 +
            gains.kdZ * (ev i t).ofLp 2 + 0) - u0.ofLp 2))
        ring
      rw [companionMatrix2_mulVec_add', add_zero, hasDerivAt_pi]
      intro m; fin_cases m
      · exact hDerEpZ
      · exact hDerEvZ.congr_deriv hevDotEq
    have hHorizODE : ∀ j : Fin 2, HasDerivAt
        (fun s ↦ ![ep i s ⟨j.1, by omega⟩, ev i s ⟨j.1, by omega⟩])
        (companionMatrix2 kpXY kdXY *ᵥ ![ep i t ⟨j.1, by omega⟩, ev i t ⟨j.1, by omega⟩] +
          ![sDot i j t, if j = 0 then dX k i t else dY k i t]) t := fun j ↦ by
      let j3 : Fin 3 := ⟨j.1, by omega⟩
      have hj0 : unitE3 j3 = 0 := by fin_cases j <;> simp [j3]
      have hepJ : ∀ s, ep i s j3 = pRef s j3 + deltaI i j3 +
          antiSwingShift gains.kSwing gains.sMax (x s).payload.vel j3 -
          ((x s).drone i).pos j3 := fun s ↦ by
        simp only [ep, slotPosError_apply, dynamicSlotPos_apply, nominalSlotPos_apply, hj0,
          add_zero, mul_zero]
      have hevJ : ∀ s, ev i s j3 = vRef s j3 - ((x s).drone i).vel j3 := fun s ↦ rfl
      have hDerEpJ : HasDerivAt (fun s ↦ ep i s j3) (ev i t j3 + sDot i j t) t := by
        have h1 := (((euclideanSpace_hasDerivAt_coord' (hPRef t) j3).add_const (deltaI i j3)).add
          (hShiftDeriv i t j)).sub (euclideanSpace_hasDerivAt_coord' hPDrone j3)
        exact (h1.congr_of_eventuallyEq (Eventually.of_forall hepJ)).congr_deriv
          (by rw [hevJ]; ring)
      have hDerEvJ : HasDerivAt (fun s ↦ ev i s j3) (aRef t j3 - vDot j3) t :=
        ((euclideanSpace_hasDerivAt_coord' (hVRef t) j3).sub
          (euclideanSpace_hasDerivAt_coord' hVDrone j3)).congr_of_eventuallyEq
          (Eventually.of_forall hevJ)
      have hDynJ : P.mDrone i * vDot j3 =
          P.mDrone i * u0 j3 + P.mDrone i * horizDist i j t - Tvec i t j3 + wDrone i t j3 := by
        rw [isDroneTranslationalEOM_iff] at hEOM
        have h2 := congr_fun (congrArg WithLp.ofLp hEOM) j3
        have hUnitEq : (unitE3 : Fin 3 → ℝ) = ![0, 0, 1] := rfl
        have hj0' : (![0, 0, 1] : Fin 3 → ℝ) j3 = 0 := by fin_cases j <;> rfl
        simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, WithLp.ofLp_add, Pi.smul_apply, Pi.sub_apply,
          Pi.add_apply, smul_eq_mul, rotMatMulVec_apply, hUnitEq, hj0', mul_zero, sub_zero] at h2
        have hHoriz := hHorizAccel k t i j ht hik
        linarith
      have hvDotEq : vDot j3 =
          u0 j3 + horizDist i j t - (Tvec i t j3 - wDrone i t j3) / P.mDrone i := by
        calc vDot j3 = (P.mDrone i * vDot j3) / P.mDrone i :=
              (mul_div_cancel_left₀ _ hmPos.ne').symm
          _ = _ := by rw [hDynJ]; field_simp [hmPos.ne']; ring
      have hevDotEq : aRef t j3 - vDot j3 =
          -kpXY * ep i t j3 - kdXY * ev i t j3 +
            (if j = 0 then dX k i t else dY k i t) := by
        rw [hvDotEq]
        fin_cases j
        · change (aRef t).ofLp 0 - (u0.ofLp 0 + horizDist i 0 t -
            ((Tvec i t).ofLp 0 - (wDrone i t).ofLp 0) / P.mDrone i) =
            -(kappaQP * gains.kpXY) * (ep i t).ofLp 0 -
            (kappaQP * gains.kdXY) * (ev i t).ofLp 0 +
            ((aRef t).ofLp 0 - horizDist i 0 t +
              ((Tvec i t).ofLp 0 - (wDrone i t).ofLp 0) / P.mDrone i +
              kappaQP * gains.wSwing * gains.kSwing * (x t).payload.vel.ofLp 0 +
              (kappaQP * (gains.kpXY * (ep i t).ofLp 0 + gains.kdXY * (ev i t).ofLp 0 +
                gains.wSwing * (-gains.kSwing * (x t).payload.vel.ofLp 0)) - u0.ofLp 0))
          ring
        · change (aRef t).ofLp 1 - (u0.ofLp 1 + horizDist i 1 t -
            ((Tvec i t).ofLp 1 - (wDrone i t).ofLp 1) / P.mDrone i) =
            -(kappaQP * gains.kpXY) * (ep i t).ofLp 1 -
            (kappaQP * gains.kdXY) * (ev i t).ofLp 1 +
            ((aRef t).ofLp 1 - horizDist i 1 t +
              ((Tvec i t).ofLp 1 - (wDrone i t).ofLp 1) / P.mDrone i +
              kappaQP * gains.wSwing * gains.kSwing * (x t).payload.vel.ofLp 1 +
              (kappaQP * (gains.kpXY * (ep i t).ofLp 1 + gains.kdXY * (ev i t).ofLp 1 +
                gains.wSwing * (-gains.kSwing * (x t).payload.vel.ofLp 1)) - u0.ofLp 1))
          ring
      rw [companionMatrix2_mulVec_add', hasDerivAt_pi]
      intro m; fin_cases m
      · exact hDerEpJ
      · exact hDerEvJ.congr_deriv hevDotEq
    obtain ⟨hMpc0, hMpc1, hMpc2, hdEpsT, hs0Bd, hs1Bd, hdZBd, hdXBd, hdYBd, hdTBd⟩ :=
      hResidMPC k t ht i hik
    refine ⟨hAltODE, by simpa using hHorizODE 0, by simpa using hHorizODE 1, hdEpsT,
      hs0Bd.trans (by linarith), hs1Bd.trans (by linarith),
      (abs_add_le _ _).trans (by linarith [add_le_add hdZBd hMpc2]),
      (abs_add_le _ _).trans (by linarith [add_le_add hdXBd hMpc0]),
      (abs_add_le _ _).trans (by linarith [add_le_add hdYBd hMpc1]), hdTBd.trans (by linarith)⟩
  obtain ⟨Γf, cDwell, TOvershoot, TFloor, _, hGen⟩ := hybridPracticalISS_general P σ htPickup
    hHoriz0 hHorizPos activeSet hH3 theta hThetaMax hMargin wDrone wPayload hwBound.1 hqBound hEta0
    hDist hTilt (kpZ := kpZ) (kdZ := kdZ) (kpXY := kpXY) (kdXY := kdXY)
    haZ0 hDetZ haXY0 hDetXY hAlphaMinPos hAT hwZ hwXY hKappa
    hcW hcTilt (add_nonneg hcFloor hcMpc) hcRedist hgZPos hgXYPos ⟨hChanZ, hChanXY⟩ ep ev Tvec Tqs
    epsT_seg sDotX sDotY dZ dX dY dT bf hEpCont hEvCont hTvecBound hEpsTCont hEpsTEq hEpsTJump
    hBfBound hClosedLoopODE
  have hGen' : IsHybridPracticalISSConclusion P.N F σ.tStar σ.iStar tPickup T wBound qBound eta
      lam ρ xiNorm Vpre Tvec Tqs β γW γQ γEta eFloor Γf cDwell TOvershoot TFloor := by
    simpa only [← modalLyapunovP_def] using hGen
  exact ⟨hCausal, hFeas, hSlackBd, hZeroSlack, hReduce1, hEtaMax, Γf, cDwell, TOvershoot, TFloor,
    hGen'⟩

end MPCPreservation

end Papers.arxiv_2605_05339
