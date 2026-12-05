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

public import PaperLib.Dynamics.HybridSystem.Stability
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2605_05339.CascadeController
public import Papers.arxiv_2605_05339.HybridISSTheorem
public import Papers.arxiv_2605_05339.HybridLyapunovBridge
public import Papers.arxiv_2605_05339.InterFaultODEBridge
public import Papers.arxiv_2605_05339.PlantAndReduction
public import Papers.arxiv_2605_05339.StabilityLemmas

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed-Loop Hybrid-ISS Bridge, Zero-Floor Counterexample, and Non-Stationary Witness

End-to-end closed-loop bridge from `baselineCascadeController` to `IsHybridPracticalISSConclusion`
and causal locality `IsCausalLocalController`, together with the static ring-hover
counterexample showing why a
non-zero practical floor `eFloor > 0` is unavoidable on non-vertical formations and a
non-stationary sinusoidal closed-loop witness instantiating `baseline_closedLoop_iss_bridge` on
`canonicalTransportPlant` and `canonicalCascadeGains` for `arXiv:2605.05339v1` (Hajieghrary and
Schmitt, 2026), proved under standard Lean axioms.

## Main declarations & source correspondence

* `Section_IV_Stability_Analysis.tex` (lines 250--320) and `Section_II_Problem_Statement.tex`
  (`\label{def:problem}`, lines 176--195):
* `baseline_closedLoop_iss_bridge`: end-to-end closed-loop bridge deriving causal locality
  `Π_loc`, disturbance admissibility, concrete `qpActiveRegime` H3 satisfaction, and the exact
  QP-scaled hybrid practical-ISS recovery envelope and dwell-cycle contraction directly from
  `IsClosedLoopTrajectory` for `baselineCascadeController`.
* `counterexample_zero_floor_ring_hover`: static ring-hover counterexample demonstrating that a
  non-zero geometric cable-tilt floor `T_i (1 - cos θ_i) > 0` prevents `γ_q(0) = 0` bounds with
  `eFloor = 0` on non-vertical formations.
* `canonical_nonstationary_closedLoop_bridge_witness`: non-stationary time-varying vertical
  sinusoidal closed-loop witness instantiating `baseline_closedLoop_iss_bridge` on
  `canonicalTransportPlant` and `canonicalCascadeGains`.
-/

@[expose] public section
open Filter Matrix Set Topology
namespace Papers.arxiv_2605_05339

/-- Closed-loop bridge connecting `IsClosedLoopTrajectory` for the baseline decentralized cascade
`baselineCascadeController` (`T_i^{\mathrm{ff}} = T_i`) on the interior QP operating domain to
causal locality `Π_loc` (Definition 1), disturbance admissibility, concrete `qpActiveRegime` H3
satisfaction, and the exact QP-scaled hybrid practical-ISS recovery envelope and dwell-cycle
contraction (`α_min = min (modalDecayRate (κ_QP * kpZ) (κ_QP * kdZ)) (modalDecayRate (κ_QP * kpXY)
(κ_QP * kdXY))`). -/
theorem baseline_closedLoop_iss_bridge
    (P : TransportPlant) (gains : CascadeGains)
    (hGainsFMin : gains.fMin = P.fMin) (hGainsFMax : gains.fMax = P.fMax)
    (hGainsTauMax : gains.tauMax = P.tauMax)
    (hOverZ : 4 * (qpTrackingWeightRatio gains.wt gains.we * gains.kpZ) <
      (qpTrackingWeightRatio gains.wt gains.we * gains.kdZ) ^ 2)
    (hOverXY : 4 * (qpTrackingWeightRatio gains.wt gains.we * gains.kpXY) <
      (qpTrackingWeightRatio gains.wt gains.we * gains.kdXY) ^ 2)
    (deltaI : Fin P.N → EuclideanSpace ℝ (Fin 3))
    (pRef vRef aRef : ℝ → EuclideanSpace ℝ (Fin 3))
    (hPRef : ∀ t, HasDerivAt pRef (vRef t) t)
    (hVRef : ∀ t, HasDerivAt vRef (aRef t) t)
    {F : ℕ} (σ : FaultSchedule P.N F P.L P.g)
    (wDrone : Fin P.N → ℝ → EuclideanSpace ℝ (Fin 3)) (wPayload : ℝ → EuclideanSpace ℝ (Fin 3))
    (x : ℝ → PlantState P.N) (Tvec : Fin P.N → ℝ → EuclideanSpace ℝ (Fin 3))
    (hTraj : IsClosedLoopTrajectory P pRef vRef
      (fun i ↦ baselineCascadeController gains (deltaI i) (P.mDrone i) P.g (P.hmDrone i) P.hg)
      σ wDrone wPayload x Tvec)
    {tPickup T : ℝ} (htPickup : 0 ≤ tPickup) (hHoriz0 : F = 0 → tPickup ≤ T)
    (hHorizPos : ∀ h : 0 < F, tPickup < σ.tStar ⟨0, h⟩ ∧
      σ.tStar ⟨F - 1, Nat.sub_lt h Nat.one_pos⟩ ≤ T)
    {tauSlackMax etaMax : ℝ} (hH1 : SlackExcursionBudget tauSlackMax etaMax)
    (theta : Fin P.N → ℝ → ℝ)
    {thetaCMax : ℝ} (hThetaMax : thetaCMax ∈ Set.Ioo (0 : ℝ) (Real.pi / 2))
    (hTensZ : ∀ i t, Tvec i t 2 = cableTension (Tvec i t) * Real.cos (theta i t))
    (hMargin : ∀ k : ℕ, k < F → HasActuatorMargin P.mPayload P.g P.kappaAct P.fMax P.N (k + 1))
    {wBound qBound eta : ℝ} (hwBound : 0 ≤ wBound ∧ wBound ≤ P.wMax) (hqBound : 0 ≤ qBound)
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
      let epVal := slotPosError (pRef t) (deltaI i) gains.dRope gains.kSwing gains.sMax
        (x t).payload.vel ((x t).drone i).pos
      let evVal := slotVelError (vRef t) ((x t).drone i).vel
      let aTarget := outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing
        gains.kSwing epVal evVal (x t).payload.vel 0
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
      let epVal := slotPosError (pRef t) (deltaI i) gains.dRope gains.kSwing gains.sMax
        (x t).payload.vel ((x t).drone i).pos
      let evVal := slotVelError (vRef t) ((x t).drone i).vel
      let aTarget := outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing
        gains.kSwing epVal evVal (x t).payload.vel 0
      let aTilt := qpTiltCeiling P.g gains.thetaMax
      let haTilt : 0 ≤ aTilt := (qpTiltCeiling_pos P.hg gains.thetaMax_mem_Ioo).le
      let azMin := qpVerticalMin gains.fMin (cableTension (Tvec i t)) (P.mDrone i) P.g
      let azMax := qpVerticalMax gains.fMax (cableTension (Tvec i t)) (P.mDrone i) P.g
      let haz : azMin ≤ azMax := qpVerticalMin_le_qpVerticalMax (P.hmDrone i) gains.hfBounds.le
      let adStar := qpClosedFormSol gains.wt gains.we aTilt azMin azMax haTilt haz aTarget
      let obs : ℝ → LocalObservation := fun s ↦
        ⟨(x s).drone i, cableTension (Tvec i s), (x s).payload.vel, pRef, vRef⟩
      let fCmd := (baselineCascadeController gains (deltaI i) (P.mDrone i) P.g
        (P.hmDrone i) P.hg obs t).1
      fCmd * ((((x t).drone i).att : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![0, 0, 1]) ⟨j.1, by omega⟩ =
        P.mDrone i * adStar ⟨j.1, by omega⟩ + P.mDrone i * horizDist i j t)
    (hResidBounds : ∀ (k : Fin (F + 1)),
      ∀ t ∈ Set.Ioo (segLeft tPickup σ.tStar k) (segRight T σ.tStar k),
      ∀ i ∈ segSurvivorSet P.N F σ.tStar σ.iStar k,
        let kappaQP := qpTrackingWeightRatio gains.wt gains.we
        let obs : ℝ → LocalObservation := fun s ↦
          ⟨(x s).drone i, cableTension (Tvec i s), (x s).payload.vel, pRef, vRef⟩
        let fCmd := (baselineCascadeController gains (deltaI i) (P.mDrone i) P.g
          (P.hmDrone i) P.hg obs t).1
        let dZVal := aRef t 2 - (cableTension (Tvec i t) * (1 - Real.cos (theta i t)) -
          fCmd * (1 - (((x t).drone i).att : Matrix (Fin 3) (Fin 3) ℝ) 2 2) +
          wDrone i t 2) / P.mDrone i
        let dXVal := aRef t 0 - horizDist i 0 t + (Tvec i t 0 - wDrone i t 0) / P.mDrone i +
          kappaQP * gains.wSwing * gains.kSwing * (x t).payload.vel 0
        let dYVal := aRef t 1 - horizDist i 1 t + (Tvec i t 1 - wDrone i t 1) / P.mDrone i +
          kappaQP * gains.wSwing * gains.kSwing * (x t).payload.vel 1
        HasDerivAt (fun s ↦ epsT_seg k i s) (-alphaT * epsT_seg k i t + dT k i t) t ∧
        |sDot i 0 t| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qBound + cEta * eta + cFloor ∧
        |sDot i 1 t| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qBound + cEta * eta + cFloor ∧
        |dZVal| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qBound + cEta * eta + cFloor +
          cTilt * (cableTension (Tvec i t) * (1 - Real.cos (theta i t))) ∧
        |dXVal| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qBound + cEta * eta + cFloor ∧
        |dYVal| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qBound + cEta * eta + cFloor ∧
        |dT k i t| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qBound + cEta * eta + cFloor) :
    let pi : Fin P.N → (ℝ → LocalObservation) → ℝ → ℝ × EuclideanSpace ℝ (Fin 3) :=
      fun i ↦ baselineCascadeController gains (deltaI i) (P.mDrone i) P.g (P.hmDrone i) P.hg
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
    (∀ i, IsCausalLocalController P.fMin P.fMax P.tauMax (pi i)) ∧
    IsAdmissibleDisturbance P.wMax wDrone wPayload ∧
    eta ≤ 0.025 ∧
    ∃ (Γf cDwell TOvershoot TFloor : ℝ),
      IsHybridPracticalISSConclusion P.N F σ.tStar σ.iStar tPickup T wBound qBound eta lam ρ
        xiNorm Vpre Tvec Tqs β γW γQ γEta eFloor Γf cDwell TOvershoot TFloor := by
  intro pi ep ev epsT xiNorm kappaQP kpZ kdZ kpXY kdXY alphaMin Vpre ρ lam
    aZ dZMat aXY dXYMat gZ gXY cLow cCommon β γW γQ γEta eFloor
  have hCausal : ∀ i, IsCausalLocalController P.fMin P.fMax P.tauMax (pi i) := fun i ↦ by
    rw [← hGainsFMin, ← hGainsFMax, ← hGainsTauMax]
    exact baselineCascadeController_mem_piLoc gains (deltaI i) (P.mDrone i) P.g (P.hmDrone i) P.hg
  have hAdmissP : IsAdmissibleDisturbance P.wMax wDrone wPayload :=
    (isAdmissibleDisturbance_iff).mpr
      ⟨fun i t ↦ (hDist.1 i t).trans hwBound.2, fun t ↦ (hDist.2 t).trans hwBound.2⟩
  have hi0 : Fin P.N := ⟨0, by have := P.hN; omega⟩
  have hEtaDom := mem_slackExcursionDomain_iff.mp (hSlackDom hi0)
  have hEta0 : 0 ≤ eta := hEtaDom.2.2.1
  have hEtaMax : eta ≤ 0.025 := hEtaDom.2.2.2.1.trans (slackExcursionBudget_iff.mp hH1).2.2.2
  have hKappaQPPos : 0 < kappaQP := div_pos gains.hWt gains.wt_add_we_pos
  have hkpZ : 0 < kpZ := mul_pos hKappaQPPos gains.hKpZ
  have hkdZ : 0 < kdZ := mul_pos hKappaQPPos gains.hKdZ
  have hkpXY : 0 < kpXY := mul_pos hKappaQPPos gains.hKpXY
  have hkdXY : 0 < kdXY := mul_pos hKappaQPPos gains.hKdXY
  obtain ⟨_, hPZpd, hAlphaZPos⟩ := modalLyapunovP_posDef_and_rate_pos hkpZ hkdZ hOverZ
  obtain ⟨_, hPXYpd, hAlphaXYPos⟩ := modalLyapunovP_posDef_and_rate_pos hkpXY hkdXY hOverXY
  have hAlphaMinPos : 0 < alphaMin := lt_min hAlphaZPos hAlphaXYPos
  have hDetZ : 0 < (kdZ ^ 2 - 2 * kpZ) * 2 - kdZ ^ 2 := by linarith
  have hDetXY : 0 < (kdXY ^ 2 - 2 * kpXY) * 2 - kdXY ^ 2 := by linarith
  have haZ0 : 0 < kdZ ^ 2 - 2 * kpZ := by linarith
  have haXY0 : 0 < kdXY ^ 2 - 2 * kpXY := by linarith
  have hgZPos : 0 < gZ := one_div_pos.mpr hAlphaZPos
  have hgXYPos : 0 < gXY := div_pos (by positivity) hAlphaXYPos
  have hChan :
      (∀ {ζ : ℝ → Fin 2 → ℝ} {d : ℝ → ℝ} {t v' : ℝ},
        HasDerivAt ζ (companionMatrix2 kpZ kdZ *ᵥ ζ t + ![0, d t]) t →
        HasDerivAt (fun s ↦ droneChannelLyapunov (symmMatrix2 (kdZ ^ 2 - 2 * kpZ) kdZ 2)
          (ζ s 0) (ζ s 1)) v' t →
        v' ≤ -alphaMin * droneChannelLyapunov (symmMatrix2 (kdZ ^ 2 - 2 * kpZ) kdZ 2)
          (ζ t 0) (ζ t 1) + gZ * |d t| ^ 2) ∧
      (∀ {ζ : ℝ → Fin 2 → ℝ} {d0 d1 : ℝ → ℝ} {t v' : ℝ},
        HasDerivAt ζ (companionMatrix2 kpXY kdXY *ᵥ ζ t + ![d0 t, d1 t]) t →
        HasDerivAt (fun s ↦ droneChannelLyapunov (symmMatrix2 (kdXY ^ 2 - 2 * kpXY) kdXY 2)
          (ζ s 0) (ζ s 1)) v' t →
        v' ≤ -alphaMin * droneChannelLyapunov (symmMatrix2 (kdXY ^ 2 - 2 * kpXY) kdXY 2)
          (ζ t 0) (ζ t 1) + gXY * (|d0 t| ^ 2 + |d1 t| ^ 2)) := by
    refine ⟨fun {ζ d t v'} hζ hV ↦ ?_, fun {ζ d0 d1 t v'} hζ hV ↦ ?_⟩
    · have hM := modal_channel_iss_aux hkpZ hkdZ hOverZ hζ hV
      have hVnn : 0 ≤ droneChannelLyapunov (modalLyapunovP kpZ kdZ) (ζ t 0) (ζ t 1) :=
        channel_lyapunov_nonneg haZ0 hDetZ (ζ t 0) (ζ t 1)
      have hRateMul : -modalDecayRate kpZ kdZ *
            droneChannelLyapunov (symmMatrix2 (kdZ ^ 2 - 2 * kpZ) kdZ 2) (ζ t 0) (ζ t 1) ≤
          -alphaMin * droneChannelLyapunov (symmMatrix2 (kdZ ^ 2 - 2 * kpZ) kdZ 2)
            (ζ t 0) (ζ t 1) :=
        mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hVnn
      exact hM.trans (add_le_add hRateMul le_rfl)
    · have hM := modal_channel_iss_2d_aux hkpXY hkdXY hOverXY hζ hV
      have hVnn : 0 ≤ droneChannelLyapunov (modalLyapunovP kpXY kdXY) (ζ t 0) (ζ t 1) :=
        channel_lyapunov_nonneg haXY0 hDetXY (ζ t 0) (ζ t 1)
      have hRateMul : -modalDecayRate kpXY kdXY *
            droneChannelLyapunov (symmMatrix2 (kdXY ^ 2 - 2 * kpXY) kdXY 2) (ζ t 0) (ζ t 1) ≤
          -alphaMin * droneChannelLyapunov (symmMatrix2 (kdXY ^ 2 - 2 * kpXY) kdXY 2)
            (ζ t 0) (ζ t 1) :=
        mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hVnn
      exact hM.trans (add_le_add hRateMul le_rfl)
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
    have hLeftEq : missionSchedule tPickup T σ.tStar k = segLeft tPickup σ.tStar ⟨k, hk'⟩ :=
      missionSchedule_eq_segLeft tPickup T σ.tStar ⟨k, hk'⟩
    have hRightEq : missionSchedule tPickup T σ.tStar (k + 1) =
        segRight T σ.tStar ⟨k, hk'⟩ :=
      missionSchedule_succ_eq_segRight tPickup T σ.tStar ⟨k, hk'⟩
    rw [hLeftEq, hRightEq] at ht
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
    aRef t 2 - (cableTension (Tvec i t) * (1 - Real.cos (theta i t)) -
      (pi i obs t).1 * (1 - (((x t).drone i).att : Matrix (Fin 3) (Fin 3) ℝ) 2 2) +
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
        |sDotX k i t| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qBound + cEta * eta + cFloor ∧
        |sDotY k i t| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qBound + cEta * eta + cFloor ∧
        |dZ k i t| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qBound + cEta * eta + cFloor +
          cTilt * (cableTension (Tvec i t) * (1 - Real.cos (theta i t))) ∧
        |dX k i t| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qBound + cEta * eta + cFloor ∧
        |dY k i t| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qBound + cEta * eta + cFloor ∧
        |dT k i t| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qBound + cEta * eta + cFloor := by
    intro k _ _ t ht i hik
    have htGe0 : 0 ≤ t := htPickup.trans (by
      rcases Nat.eq_zero_or_pos k.1 with hk0 | hkPos
      · have hL : segLeft tPickup σ.tStar k = tPickup := by simp [segLeft_def, hk0]
        rw [hL] at ht; exact ht.1.le
      · rw [segLeft_of_pos hkPos] at ht
        have hF : 0 < F := by omega
        exact (hHorizPos hF).1.le.trans
          ((σ.htMono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))).trans ht.1.le))
    have hNoFault : ∀ j : Fin F, t ≠ σ.tStar j := fun j hjEq ↦ by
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
    obtain ⟨_, _, hDrones⟩ := hTraj.2.2.2.1 t htGe0 hNoFault
    obtain ⟨hPDrone, vDot, _, _, hVDrone, _, _, hEOM, _⟩ := hDrones i
    let obs : ℝ → LocalObservation := fun s ↦
      ⟨(x s).drone i, cableTension (Tvec i s), (x s).payload.vel, pRef, vRef⟩
    have hAltODE := closedLoop_altitude_error_ode_qpScaled gains (deltaI i) (P.mDrone i) P.g
      (P.hmDrone i) P.hg pRef vRef (fun s ↦ ((x s).drone i).pos) (fun s ↦ ((x s).drone i).vel)
      (fun s ↦ (x s).payload.vel) (Tvec i) (wDrone i) (fun s ↦ ((x s).drone i).att)
      (fun s ↦ ((x s).drone i).omega) t (aRef t) vDot (theta i t) (hPRef t) (hVRef t)
      hPDrone hVDrone obs (fun _ ↦ rfl) hEOM (hTensZ i t) (by
        simpa [qpTrackingWeightRatio_apply] using hQPInt k t i ht)
    have hXODE := closedLoop_horizontal_error_ode_qpScaled gains (deltaI i) (P.mDrone i) P.g
      (P.hmDrone i) P.hg pRef vRef (fun s ↦ ((x s).drone i).pos) (fun s ↦ ((x s).drone i).vel)
      (fun s ↦ (x s).payload.vel) (Tvec i) (wDrone i) (fun s ↦ ((x s).drone i).att)
      t (aRef t) vDot 0 (sDot i 0 t) (horizDist i 0 t) (hPRef t) (hVRef t)
      hPDrone hVDrone (hShiftDeriv i t 0) obs hEOM (hQPInt k t i ht) (hHorizAccel k t i 0 ht hik)
    have hYODE := closedLoop_horizontal_error_ode_qpScaled gains (deltaI i) (P.mDrone i) P.g
      (P.hmDrone i) P.hg pRef vRef (fun s ↦ ((x s).drone i).pos) (fun s ↦ ((x s).drone i).vel)
      (fun s ↦ (x s).payload.vel) (Tvec i) (wDrone i) (fun s ↦ ((x s).drone i).att)
      t (aRef t) vDot 1 (sDot i 1 t) (horizDist i 1 t) (hPRef t) (hVRef t)
      hPDrone hVDrone (hShiftDeriv i t 1) obs hEOM (hQPInt k t i ht) (hHorizAccel k t i 1 ht hik)
    obtain ⟨hdEpsT, hs0Bd, hs1Bd, hdZBd, hdXBd, hdYBd, hdTBd⟩ := hResidBounds k t ht i hik
    exact ⟨hAltODE, hXODE, hYODE, hdEpsT, hs0Bd, hs1Bd, hdZBd, hdXBd, hdYBd, hdTBd⟩
  obtain ⟨Γf, cDwell, TOvershoot, TFloor, _, hGen⟩ := hybridPracticalISS_general P σ htPickup
    hHoriz0 hHorizPos activeSet hH3 theta hThetaMax hMargin wDrone wPayload hwBound.1 hqBound hEta0
    hDist hTilt (kpZ := kpZ) (kdZ := kdZ) (kpXY := kpXY) (kdXY := kdXY)
    haZ0 hDetZ haXY0 hDetXY hAlphaMinPos hAT hwZ hwXY hKappa
    hcW hcTilt hcFloor hcRedist hgZPos hgXYPos hChan ep ev Tvec Tqs epsT_seg sDotX sDotY dZ dX dY
    dT bf hEpCont hEvCont hTvecBound hEpsTCont hEpsTEq hEpsTJump hBfBound hClosedLoopODE
  have hGen' : IsHybridPracticalISSConclusion P.N F σ.tStar σ.iStar tPickup T wBound qBound eta
      lam ρ xiNorm Vpre Tvec Tqs β γW γQ γEta eFloor Γf cDwell TOvershoot TFloor := by
    simpa only [← modalLyapunovP_def] using hGen
  exact ⟨hCausal, hAdmissP, hEtaMax, Γf, cDwell, TOvershoot, TFloor, hGen'⟩

/-- Static ring-hover counterexample showing why a non-zero practical floor `eFloor > 0` is
unavoidable on non-vertical formations: on `canonicalTransportPlant` (`N = 5`, `m_L = 10`,
`g = 9.81`, `L = 1.25`) with horizontal ring radius `R = 0.80` (`\sin\theta = R / L = 16 / 25 =
0.64`, `\cos\theta = \sqrt{369} / 25 \in (3/4, 4/5)`), at zero exogenous disturbance (`w = 0`),
zero shape-mode deformation (`q = q⋆`), and taut cables (`η = 0`), each cable tension
`T_i = 19.62 / \cos\theta` yields a strictly positive tension-cancellation tilt residual
`T_i (1 - \cos\theta_i) > 4.9 N > 0`, which cannot be bounded by `γ_q(0) = 0` for any
class-$\mathcal{K}$ function `γ_q`. -/
theorem counterexample_zero_floor_ring_hover
    {γq : ℝ → ℝ} (hγq : ODE.IsClassK γq) :
    let R : ℝ := 0.80
    let L : ℝ := canonicalTransportPlant.L
    let cosTheta : ℝ := Real.sqrt (L ^ 2 - R ^ 2) / L
    let TNorm : ℝ := nominalPerDroneTension canonicalTransportPlant.mPayload
      canonicalTransportPlant.g canonicalTransportPlant.N / cosTheta
    3 / 4 < cosTheta ∧ cosTheta < 4 / 5 ∧
    4.9 < TNorm * (1 - cosTheta) ∧
    ¬ (TNorm * (1 - cosTheta) ≤ γq 0) := by
  intro R L cosTheta TNorm
  have hL : L = 1.25 := canonicalTransportPlant_L
  have hR : R = 0.80 := rfl
  have hSqrtLow : 0.96 < Real.sqrt (L ^ 2 - R ^ 2) := by
    rw [Real.lt_sqrt (by norm_num), hL, hR]; norm_num
  have hSqrtUp : Real.sqrt (L ^ 2 - R ^ 2) < 0.961 := by
    rw [Real.sqrt_lt' (by norm_num), hL, hR]; norm_num
  have hCosLow : 3 / 4 < cosTheta := by
    dsimp only [cosTheta]
    rw [lt_div_iff₀ (by rw [hL]; norm_num)]
    linarith
  have hCosUp : cosTheta < 4 / 5 := by
    dsimp only [cosTheta]
    rw [div_lt_iff₀ (by rw [hL]; norm_num)]
    linarith
  have hCosPos : 0 < cosTheta := by linarith
  have hVal : 4.9 < TNorm * (1 - cosTheta) := by
    dsimp only [TNorm]
    rw [nominalPerDroneTension_apply, canonicalTransportPlant_mPayload,
      canonicalTransportPlant_g, canonicalTransportPlant_N, div_mul_eq_mul_div,
      lt_div_iff₀ hCosPos]
    linarith
  refine ⟨hCosLow, hCosUp, hVal, ?_⟩
  rw [hγq.map_zero]; linarith

/-- Non-stationary intended-domain witness instantiating `baseline_closedLoop_iss_bridge` on
`canonicalTransportPlant` and `canonicalCascadeGains` for the oscillating vertical trajectory
`pRef(t) = (0, 0, (1/10) sin t)` with non-zero velocity, non-zero acceleration, time-varying cable
tensions `T_i(t) = 2 (9.81 - (1/10) sin t)`, and non-zero bounded wind `w_i(t)`. -/
theorem canonical_nonstationary_closedLoop_bridge_witness :
    let P := canonicalTransportPlant
    let gains := canonicalCascadeGains
    let pRef : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun t ↦ WithLp.toLp 2 ![0, 0, (1 / 10) * Real.sin t]
    let vRef : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun t ↦ WithLp.toLp 2 ![0, 0, (1 / 10) * Real.cos t]
    let σ0 : FaultSchedule P.N 0 P.L P.g :=
      { tStar := Fin.elim0, iStar := Fin.elim0, hF := by norm_num, ht0 := fun k ↦ Fin.elim0 k,
        htMono := fun a ↦ Fin.elim0 a, hDwell := fun k ↦ Fin.elim0 k,
        hInSurv := fun k ↦ Fin.elim0 k }
    let x : ℝ → PlantState P.N := fun t ↦
      { drone := fun _ ↦ { pos := pRef t + P.L • unitE3, vel := vRef t, att := 1, omega := 0 }
        payload := { pos := pRef t, vel := vRef t } }
    let Tvec : Fin P.N → ℝ → EuclideanSpace ℝ (Fin 3) := fun _ t ↦
      (2 * (9.81 - (1 / 10) * Real.sin t)) • unitE3
    let wDrone : Fin P.N → ℝ → EuclideanSpace ℝ (Fin 3) := fun _ t ↦
      WithLp.toLp 2 ![0, 0, -(3 / 20) * Real.sin t]
    let kappaQP := qpTrackingWeightRatio gains.wt gains.we
    let alphaMin := min
      (modalDecayRate (kappaQP * gains.kpZ) (kappaQP * gains.kdZ))
      (modalDecayRate (kappaQP * gains.kpXY) (kappaQP * gains.kdXY))
    let ρ := dwellContraction alphaMin (pendulumPeriod P.L P.g)
    let lam := alphaMin / 2
    let pi : Fin P.N → (ℝ → LocalObservation) → ℝ → ℝ × EuclideanSpace ℝ (Fin 3) :=
      fun i ↦ baselineCascadeController gains 0 (P.mDrone i) P.g (P.hmDrone i) P.hg
    let ep : Fin P.N → ℝ → EuclideanSpace ℝ (Fin 3) := fun i s ↦
      slotPosError (pRef s) 0 gains.dRope gains.kSwing gains.sMax
        (x s).payload.vel ((x s).drone i).pos
    let ev : Fin P.N → ℝ → EuclideanSpace ℝ (Fin 3) := fun i s ↦
      slotVelError (vRef s) ((x s).drone i).vel
    let Tqs : Fin P.N → ℝ → ℝ := fun i t ↦ cableTension (Tvec i t)
    let epsT : Fin P.N → ℝ → ℝ := fun i t ↦ cableTension (Tvec i t) - Tqs i t
    let xiNorm : ℝ → ℝ := trajectoryErrorNorm P.N 0 σ0.tStar σ0.iStar ep ev epsT
    let Vpre : ℕ → ℝ := preFaultCompositeLyapunov P.N 0 σ0.tStar σ0.iStar
      (modalLyapunovP (kappaQP * gains.kpZ) (kappaQP * gains.kdZ))
      (modalLyapunovP (kappaQP * gains.kpXY) (kappaQP * gains.kdXY)) 1 1 1 ep ev (fun _ _ _ ↦ 0)
    (∀ t, x t ≠ x (t + Real.pi)) ∧
    IsClosedLoopTrajectory P pRef vRef pi σ0 wDrone (fun _ ↦ 0) x Tvec ∧
    (∀ i, IsCausalLocalController P.fMin P.fMax P.tauMax (pi i)) ∧
    IsAdmissibleDisturbance P.wMax wDrone (fun _ ↦ 0) ∧
    ∃ (β : ℝ → ℝ → ℝ) (γW γQ γEta : ℝ → ℝ) (eFloor Γf cDwell TOvershoot TFloor : ℝ),
      IsHybridPracticalISSConclusion P.N 0 σ0.tStar σ0.iStar 0 2 0.15 0 0 lam ρ
        xiNorm Vpre Tvec Tqs β γW γQ γEta eFloor Γf cDwell TOvershoot TFloor := by
  intro P gains pRef vRef σ0 x Tvec wDrone kappaQP alphaMin ρ lam pi ep ev Tqs epsT xiNorm Vpre
  let aRef : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun t ↦ WithLp.toLp 2 ![0, 0, -(1 / 10) * Real.sin t]
  have hPRef : ∀ t, HasDerivAt pRef (vRef t) t := by
    intro t
    have hPi : HasDerivAt (fun s : ℝ ↦ (![0, 0, (1 / 10) * Real.sin s] : Fin 3 → ℝ))
        (![0, 0, (1 / 10) * Real.cos t] : Fin 3 → ℝ) t := by
      rw [hasDerivAt_pi]; intro j; fin_cases j
      · simpa using hasDerivAt_const t (0 : ℝ)
      · simpa using hasDerivAt_const t (0 : ℝ)
      · simpa using (Real.hasDerivAt_sin t).const_mul (1 / 10 : ℝ)
    exact (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 3 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt t hPi
  have hVRef : ∀ t, HasDerivAt vRef (aRef t) t := by
    intro t
    have hPi : HasDerivAt (fun s : ℝ ↦ (![0, 0, (1 / 10) * Real.cos s] : Fin 3 → ℝ))
        (![0, 0, -(1 / 10) * Real.sin t] : Fin 3 → ℝ) t := by
      rw [hasDerivAt_pi]; intro j; fin_cases j
      · simpa using hasDerivAt_const t (0 : ℝ)
      · simpa using hasDerivAt_const t (0 : ℝ)
      · simpa [neg_mul] using (Real.hasDerivAt_cos t).const_mul (1 / 10 : ℝ)
    exact (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 3 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt t hPi
  have hTensPos : ∀ t : ℝ, 0 ≤ 2 * (9.81 - (1 / 10) * Real.sin t) := fun t ↦ by
    have hs := Real.sin_le_one t; linarith
  have hCableT : ∀ i t, cableTension (Tvec i t) = 2 * (9.81 - (1 / 10) * Real.sin t) :=
    fun i t ↦ by
      rw [cableTension_apply, norm_smul, Real.norm_of_nonneg (hTensPos t), norm_unitE3, mul_one]
  have hShiftZero : ∀ s : ℝ, antiSwingShift gains.kSwing gains.sMax (x s).payload.vel = 0 :=
    fun s ↦ by
      have hv0 : horizVelProj (x s).payload.vel = 0 := by
        ext m; fin_cases m <;> simp [horizVelProj_apply, x, vRef]
      rw [antiSwingShift_eq_linear (by rw [hv0, norm_zero, mul_zero]; exact gains.hSMax),
        hv0, smul_zero]
  have hZeroEp : ∀ i t, ep i t = 0 := fun i t ↦ by
    dsimp only [ep]
    ext j
    rw [slotPosError_apply, dynamicSlotPos_apply, nominalSlotPos_apply, hShiftZero t]
    fin_cases j <;> simp [x, gains, P]
  have hZeroEv : ∀ i t, ev i t = 0 := fun i t ↦ by
    ext j; fin_cases j <;> simp [ev, slotVelError_apply, x]
  have hZeroAt : ∀ i t,
      outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing gains.kSwing
        (slotPosError (pRef t) 0 gains.dRope gains.kSwing gains.sMax (x t).payload.vel
          ((x t).drone i).pos)
        (slotVelError (vRef t) ((x t).drone i).vel) (x t).payload.vel 0 = 0 := fun i t ↦ by
    change outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing gains.kSwing
      (ep i t) (ev i t) (x t).payload.vel 0 = 0
    rw [hZeroEp, hZeroEv]
    ext j; fin_cases j <;> simp [outerTargetAccel_apply, outerTrackAccel_apply, x, vRef]
  have hVertMin : ∀ i t,
      qpVerticalMin gains.fMin (cableTension (Tvec i t)) (P.mDrone i) P.g ≤ 0 := fun i t ↦ by
    rw [qpVerticalMin_apply, hCableT i t]
    have hM : P.mDrone i = 1.5 := rfl
    have hG : P.g = 9.81 := rfl
    have hFMin : gains.fMin = 0 := rfl
    rw [hM, hG, hFMin]
    have hs := Real.sin_le_one t
    have hDiv : (0 - 2 * (9.81 - 1 / 10 * Real.sin t)) / 1.5 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)
    linarith
  have hVertMax : ∀ i t,
      0 ≤ qpVerticalMax gains.fMax (cableTension (Tvec i t)) (P.mDrone i) P.g := fun i t ↦ by
    rw [qpVerticalMax_apply, hCableT i t]
    have hM : P.mDrone i = 1.5 := rfl
    have hG : P.g = 9.81 := rfl
    have hFMax : gains.fMax = 150 := rfl
    rw [hM, hG, hFMax]
    have hs := Real.neg_one_le_sin t
    have hGe : 1.5 * 9.81 ≤ 150 - 2 * (9.81 - 1 / 10 * Real.sin t) := by linarith
    have hDiv : 9.81 ≤ (150 - 2 * (9.81 - 1 / 10 * Real.sin t)) / 1.5 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1.5)]; linarith
    linarith
  have hHover : ∀ i t,
      let obs : ℝ → LocalObservation := fun s ↦
        ⟨(x s).drone i, cableTension (Tvec i s), (x s).payload.vel, pRef, vRef⟩
      pi i obs t = (1.5 * 9.81 + cableTension (Tvec i t), 0) := fun i t ↦ by
    dsimp only [pi]
    rw [baselineCascadeController_def]
    dsimp only
    have hTiltPos := (qpTiltCeiling_pos P.hg gains.thetaMax_mem_Ioo).le
    have hAd0 : qpClosedFormSol gains.wt gains.we (qpTiltCeiling P.g gains.thetaMax)
        (qpVerticalMin gains.fMin (cableTension (Tvec i t)) (P.mDrone i) P.g)
        (qpVerticalMax gains.fMax (cableTension (Tvec i t)) (P.mDrone i) P.g)
        hTiltPos (qpVerticalMin_le_qpVerticalMax (P.hmDrone i) gains.hfBounds.le)
        (outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing gains.kSwing
          (slotPosError (pRef t) 0 gains.dRope gains.kSwing gains.sMax (x t).payload.vel
            ((x t).drone i).pos)
          (slotVelError (vRef t) ((x t).drone i).vel) (x t).payload.vel 0) = 0 := by
      rw [qpClosedFormSol_interior_eq hTiltPos
        (qpVerticalMin_le_qpVerticalMax (P.hmDrone i) gains.hfBounds.le)
        (by rw [hZeroAt i t]; simpa using hTiltPos)
        (by rw [hZeroAt i t]; simpa using hTiltPos)
        (by rw [hZeroAt i t]; simpa using hVertMin i t)
        (by rw [hZeroAt i t]; simpa using hVertMax i t),
        hZeroAt i t, smul_zero]
    rw [hAd0]
    have hTau0 : attitudeTorqueCmd gains.kpAtt gains.kdAtt gains.thetaMax gains.tauMax P.g
        gains.hThetaMax.1.le gains.hTauMax.le 0 (((x t).drone i).att) (((x t).drone i).omega) =
        0 := by
      dsimp only [x]
      exact attitudeTorqueCmd_zero gains.kpAtt gains.kdAtt gains.thetaMax gains.tauMax P.g
        gains.hThetaMax.1.le gains.hTauMax.le
    have hCmdEq : commandedThrust (P.mDrone i) P.g ((0 : EuclideanSpace ℝ (Fin 3)) 2)
        (cableTension (Tvec i t)) gains.fMin gains.fMax gains.hfBounds.le =
        1.5 * 9.81 + cableTension (Tvec i t) := by
      rw [PiLp.zero_apply, commandedThrust_eq_unclamped_of_qpVertical (P.hmDrone i)
        gains.hfBounds.le (hVertMin i t) (hVertMax i t), add_zero]
      rfl
    exact Prod.ext hCmdEq hTau0
  have hNonStat : ∀ t, x t ≠ x (t + Real.pi) := fun t hEq ↦ by
    have hz := congrArg (fun st : PlantState P.N ↦ st.payload.pos 2) hEq
    simp only [x, pRef, Matrix.cons_val, Real.sin_add_pi] at hz
    have hCosNe := congrArg (fun st : PlantState P.N ↦ st.payload.vel 2) hEq
    simp only [x, vRef, Matrix.cons_val, Real.cos_add_pi] at hCosNe
    have hSin0 : Real.sin t = 0 := by linarith
    have hCos0 : Real.cos t = 0 := by linarith
    have h1 := Real.sin_sq_add_cos_sq t
    rw [hSin0, hCos0] at h1; norm_num at h1
  have hTraj : IsClosedLoopTrajectory P pRef vRef pi σ0 wDrone (fun _ ↦ 0) x Tvec := by
    refine ⟨(continuous_iff_continuousAt.mpr fun t ↦ (hPRef t).continuousAt).continuousOn,
      (continuous_iff_continuousAt.mpr fun t ↦ (hVRef t).continuousAt).continuousOn,
      fun i ↦ ⟨(continuous_iff_continuousAt.mpr fun t ↦
          ((hPRef t).add_const (P.L • unitE3)).continuousAt).continuousOn,
        (continuous_iff_continuousAt.mpr fun t ↦ (hVRef t).continuousAt).continuousOn,
        continuousOn_const, continuousOn_const⟩,
      fun t _ _ ↦ ⟨hPRef t, ⟨aRef t, hVRef t, ?_⟩, fun i ↦ ?_⟩,
      fun i t _ ↦ ⟨fun _ ↦ ?_, fun hnot ↦ absurd (by simp) hnot⟩⟩
    · rw [isPayloadTranslationalEOM_iff,
        show survivorSetAt P.N 0 σ0.tStar σ0.iStar t = Finset.univ by ext j; simp,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      ext j; fin_cases j
      · simp [P, aRef]
      · simp [P, aRef]
      · simp [P, aRef]; ring
    · refine ⟨(hPRef t).add_const (P.L • unitE3), aRef t, 0, 0, hVRef t,
        hasDerivAt_const t _, fun _ _ ↦ hasDerivAt_const t _, ?_, ?_⟩
      · rw [isDroneTranslationalEOM_iff, hHover i t, hCableT i t]
        ext j; fin_cases j
        · simp [P, x, aRef, Tvec, wDrone, rotMatMulVec_apply]
        · simp [P, x, aRef, Tvec, wDrone, rotMatMulVec_apply]
        · simp [P, x, aRef, Tvec, wDrone, rotMatMulVec_apply]
          ring
      · rw [isDroneRotationalEOM_iff, hHover i t]
        refine ⟨by ext j; simp [x, crossProduct], ?_⟩
        ext a b; fin_cases a <;> fin_cases b <;> simp [x, TauCeti.crossProductMatrix_apply]
    · rw [isCableComplementarity_iff, cableLength_apply, hCableT i t]
      have hNorm : ‖((x t).drone i).pos - (x t).payload.pos‖ = P.L := by
        dsimp only [x]
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg P.hL.le, norm_unitE3, mul_one]
      rw [hNorm, sub_self]
      exact ⟨hTensPos t, le_rfl, mul_zero _⟩
  have hDist : IsAdmissibleDisturbance 0.15 wDrone (fun _ ↦ 0) := by
    rw [isAdmissibleDisturbance_iff]
    refine ⟨fun i t ↦ ?_, fun t ↦ by rw [norm_zero]; norm_num⟩
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    have hVal : ‖wDrone i t 0‖ ^ 2 + ‖wDrone i t 1‖ ^ 2 + ‖wDrone i t 2‖ ^ 2 ≤ 0.15 ^ 2 := by
      simp only [wDrone, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Real.norm_eq_abs, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero, zero_add]
      rw [sq_abs]
      nlinarith [Real.sin_sq_le_one t]
    exact (Real.sqrt_le_sqrt hVal).trans_eq (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.15))
  have hOverZ : 4 * (kappaQP * gains.kpZ) < (kappaQP * gains.kdZ) ^ 2 := by
    dsimp only [kappaQP, gains]
    rw [qpTrackingWeightRatio_apply, canonicalCascadeGains_wt, canonicalCascadeGains_we,
      canonicalCascadeGains_kpZ, canonicalCascadeGains_kdZ]
    norm_num
  have hOverXY : 4 * (kappaQP * gains.kpXY) < (kappaQP * gains.kdXY) ^ 2 := by
    dsimp only [kappaQP, gains]
    rw [qpTrackingWeightRatio_apply, canonicalCascadeGains_wt, canonicalCascadeGains_we,
      canonicalCascadeGains_kpXY, canonicalCascadeGains_kdXY]
    norm_num
  have hAT : alphaMin ≤ 10 := by
    refine le_trans (min_le_right _ _) ?_
    dsimp only [alphaMin, kappaQP, gains]
    rw [modalDecayRate_def, qpTrackingWeightRatio_apply, canonicalCascadeGains_wt,
      canonicalCascadeGains_we, canonicalCascadeGains_kpXY, canonicalCascadeGains_kdXY]
    have hSq : 0 ≤ Real.sqrt ((1.0 / (1.0 + 0.02) * 15) ^ 2 - 4 * (1.0 / (1.0 + 0.02) * 30)) :=
      Real.sqrt_nonneg _
    norm_num at hSq ⊢; linarith
  have hSlackDom : ∀ i : Fin P.N,
      (fun t ↦ cableLength ((x t).drone i).pos (x t).payload.pos, 0) ∈
        SlackExcursionDomain P.L 0.04 0.025 := fun i ↦ by
    rw [mem_slackExcursionDomain_iff]
    refine ⟨by norm_num, fun a b _ hab hlt ↦ ?_, le_rfl, by norm_num, fun _ ↦ rfl⟩
    exfalso
    have hL : cableLength ((x a).drone i).pos (x a).payload.pos = P.L := by
      simp [cableLength_apply, x, norm_smul, Real.norm_of_nonneg P.hL.le, norm_unitE3]
    linarith [hlt a ⟨le_rfl, hab⟩]
  have hBridge := baseline_closedLoop_iss_bridge P gains rfl rfl rfl hOverZ hOverXY (fun _ ↦ 0)
    pRef vRef aRef hPRef hVRef σ0 wDrone (fun _ ↦ 0) x Tvec hTraj (tPickup := 0) (T := 2)
    le_rfl (fun _ ↦ by norm_num) (fun h ↦ by omega)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩ (fun _ _ ↦ 0) (thetaCMax := 0.5)
    ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
    (fun i t ↦ by rw [hCableT i t]; simp [Tvec]) (fun _ hk ↦ by omega)
    (wBound := 0.15) (qBound := 0) (eta := 0)
    ⟨by norm_num, by dsimp only [P]; rw [canonicalTransportPlant_wMax]; norm_num⟩ le_rfl hSlackDom
    hDist (fun _ _ _ ↦ by norm_num)
    (alphaT := 10) (wZ := 1) (wXY := 1) (kappaV := 1)
    (cW := 1) (cQ := 0) (cEta := 0) (cTilt := 0) (cFloor := 0.2) (cRedist := 0)
    hAT (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    Tqs (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) Fin.elim0 (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
    (fun i t _ ↦ by
      rw [hCableT i t]; dsimp only [P]; rw [canonicalTransportPlant_fMax]
      linarith [Real.neg_one_le_sin t])
    (fun _ _ ↦ continuousOn_const) (fun _ _ _ _ _ _ ↦ by simp [Tqs])
    (fun m ↦ Fin.elim0 m) (fun m ↦ Fin.elim0 m)
    (fun _ t j ↦ by
      have hZ : (fun s ↦ antiSwingShift gains.kSwing gains.sMax (x s).payload.vel
          ⟨j.1, by omega⟩) = fun _ ↦ 0 := by
        ext s; simp [hShiftZero s]
      rw [hZ]; exact hasDerivAt_const t 0)
    (fun _ t i _ ↦ by
      dsimp only
      have hTiltPos := (qpTiltCeiling_pos P.hg gains.thetaMax_mem_Ioo).le
      rw [hZeroAt i t]
      refine ⟨by simpa using hTiltPos, by simpa using hTiltPos,
        by simpa using hVertMin i t, by simpa using hVertMax i t⟩)
    (fun _ t i j _ _ ↦ by
      dsimp only
      have hTiltPos := (qpTiltCeiling_pos P.hg gains.thetaMax_mem_Ioo).le
      have hAd0 : qpClosedFormSol gains.wt gains.we (qpTiltCeiling P.g gains.thetaMax)
          (qpVerticalMin gains.fMin (cableTension (Tvec i t)) (P.mDrone i) P.g)
          (qpVerticalMax gains.fMax (cableTension (Tvec i t)) (P.mDrone i) P.g)
          hTiltPos (qpVerticalMin_le_qpVerticalMax (P.hmDrone i) gains.hfBounds.le)
          (outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing gains.kSwing
            (slotPosError (pRef t) 0 gains.dRope gains.kSwing gains.sMax (x t).payload.vel
              ((x t).drone i).pos)
            (slotVelError (vRef t) ((x t).drone i).vel) (x t).payload.vel 0) = 0 := by
        rw [qpClosedFormSol_interior_eq hTiltPos
          (qpVerticalMin_le_qpVerticalMax (P.hmDrone i) gains.hfBounds.le)
          (by rw [hZeroAt i t]; simpa using hTiltPos)
          (by rw [hZeroAt i t]; simpa using hTiltPos)
          (by rw [hZeroAt i t]; simpa using hVertMin i t)
          (by rw [hZeroAt i t]; simpa using hVertMax i t),
          hZeroAt i t, smul_zero]
      rw [hAd0]
      fin_cases j <;> simp [x])
    (fun _ t _ i _ ↦ by
      dsimp only
      have hAtt : (((x t).drone i).att : Matrix (Fin 3) (Fin 3) ℝ) 2 2 = 1 := by simp [x]
      refine ⟨by simpa using hasDerivAt_const t (0 : ℝ), by norm_num; positivity,
        by norm_num; positivity, ?_, ?_, ?_, ?_⟩
      · have hM : P.mDrone i = 1.5 := rfl
        have hZ0 : aRef t 2 - (cableTension (Tvec i t) * (1 - Real.cos 0) -
            (baselineCascadeController gains 0 (P.mDrone i) P.g (P.hmDrone i) P.hg
              (fun s ↦ ⟨(x s).drone i, cableTension (Tvec i s), (x s).payload.vel, pRef, vRef⟩)
              t).1 * (1 - (((x t).drone i).att : Matrix (Fin 3) (Fin 3) ℝ) 2 2) +
            wDrone i t 2) / P.mDrone i = 0 := by
          rw [hAtt, Real.cos_zero, sub_self, mul_zero, mul_zero, sub_zero, zero_add, hM]
          dsimp [aRef, wDrone]
          ring
        rw [hZ0, abs_zero]
        have hNormNn : 0 ≤ ‖wDrone i t‖ := norm_nonneg _
        norm_num
        linarith
      · have hDX0 : |aRef t 0 - 0 + (Tvec i t 0 - wDrone i t 0) / P.mDrone i +
            qpTrackingWeightRatio gains.wt gains.we * gains.wSwing * gains.kSwing *
              (x t).payload.vel 0| = 0 := by
          simp [aRef, Tvec, wDrone, x, vRef]
        rw [hDX0]
        have hNormNn : 0 ≤ ‖wDrone i t‖ := norm_nonneg _
        norm_num
        linarith
      · have hDY0 : |aRef t 1 - 0 + (Tvec i t 1 - wDrone i t 1) / P.mDrone i +
            qpTrackingWeightRatio gains.wt gains.we * gains.wSwing * gains.kSwing *
              (x t).payload.vel 1| = 0 := by
          simp [aRef, Tvec, wDrone, x, vRef]
        rw [hDY0]
        have hNormNn : 0 ≤ ‖wDrone i t‖ := norm_nonneg _
        norm_num
        linarith
      · norm_num; positivity)
  exact ⟨hNonStat, hTraj, hBridge.1, hBridge.2.1, _, _, _, _, _, hBridge.2.2.2⟩

end Papers.arxiv_2605_05339
