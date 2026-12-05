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
public import Papers.arxiv_2605_05339.HybridLyapunovBridge
public import Papers.arxiv_2605_05339.InterFaultODEBridge
public import Papers.arxiv_2605_05339.PlantAndReduction
public import Papers.arxiv_2605_05339.StabilityLemmas

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hybrid Practical-ISS Theorem

Formalization of Theorem 2 in both modal-spectral and
companion-Lyapunov forms for `arXiv:2605.05339v1` (Hajieghrary and Schmitt, 2026), proved in Lean
under standard Lean axioms.

## Main declarations & source correspondence

* `Section_IV_Stability_Analysis.tex` (lines 250--320) and `Section_II_Problem_Statement.tex`
  (`\label{def:problem}`, lines 176--195):
* `IsHybridPracticalISSConclusion`: explicit hybrid practical-ISS recovery envelope (with
  exogenous gains `γ_w, γ_q, γ_η` and practical floor `eFloor ≥ 0`), dwell-cycle Lyapunov
  contraction, and per-cable tension tracking conclusion.
* `hybridPracticalISS_general`: general 2×2 quadratic-channel hybrid practical-ISS telescope and
  dwell-cycle contraction certificate.
* `hybridPracticalISS_theorem`: main hybrid practical-ISS certificate achieving the closed-loop
  spectral decay rate `α_min = modalDecayRate 30 15` (`λ = α_min / 2`) using `compositeLyapunov`
  with `modalTrackingLyapunov` (`\label{thm:hybrid-stability}`, `\eqref{eq:iss-envelope-explicit}`,
  `\eqref{eq:tension-envelope-thm}`).
* `hybridPracticalISS_companion_theorem`: companion-Lyapunov practical-ISS certificate using
  `trackingLyapunov` (`altitudeLyapunovP` and `horizontalLyapunovP`) with verified decay rate
  `α_min = (1 - ε) / lyapunovMaxEig2 100 24` (`ε ∈ Set.Ioo 0 1`).
-/

@[expose] public section
open Filter Matrix Set Topology
namespace Papers.arxiv_2605_05339

lemma channel_lyapunov_nonneg {a b d : ℝ} (ha : 0 < a) (hdet : 0 < a * d - b ^ 2)
    (u v : ℝ) : 0 ≤ droneChannelLyapunov (symmMatrix2 a b d) u v := by
  rw [droneChannelLyapunov_def]
  have hGe := symmMatrix2_quadratic_ge_minEig a b d ![u, v]
  have hMin := (symmMatrix2MinEig_pos ha hdet).le
  have hSq : 0 ≤ (![u, v] : Fin 2 → ℝ) 0 ^ 2 + (![u, v] : Fin 2 → ℝ) 1 ^ 2 := by positivity
  change 0 ≤ (1 / 2 : ℝ) * dotProduct _ (symmMatrix2 a b d *ᵥ _)
  nlinarith [mul_nonneg hMin hSq]

private lemma six_sum_sq_le {a1 a2 a3 a4 a5 s : ℝ}
    (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ a3) (h4 : 0 ≤ a4) (h5 : 0 ≤ a5) (hs : 0 ≤ s) :
    a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 + a5 ^ 2 + s ^ 2 ≤
      (a1 + a2 + a3 + a4 + a5 + s) ^ 2 := by
  have hCross : 0 ≤ 2 * (a1 * a2 + a1 * a3 + a1 * a4 + a1 * a5 + a1 * s +
      a2 * a3 + a2 * a4 + a2 * a5 + a2 * s + a3 * a4 + a3 * a5 + a3 * s +
      a4 * a5 + a4 * s + a5 * s) := by positivity
  linarith [show (a1 + a2 + a3 + a4 + a5 + s) ^ 2 =
    a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 + a5 ^ 2 + s ^ 2 +
    2 * (a1 * a2 + a1 * a3 + a1 * a4 + a1 * a5 + a1 * s +
      a2 * a3 + a2 * a4 + a2 * a5 + a2 * s + a3 * a4 + a3 * a5 + a3 * s +
      a4 * a5 + a4 * s + a5 * s) by ring]

private lemma two_sum_sq_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 + b ^ 2 ≤ (a + b) ^ 2 := by
  nlinarith [mul_nonneg ha hb]

/-- Explicit hybrid practical-ISS recovery envelope (including explicit practical floor
`eFloor ≥ 0` matching Definition 1's `ē_∞`), dwell-cycle Lyapunov contraction, and per-cable
tension tracking conclusion of Theorem 2 (`\label{thm:hybrid-stability}`,
`\eqref{eq:iss-envelope-explicit}`, `\eqref{eq:tension-envelope-thm}`). Parameterizing directly
by `(β, γW, γQ, γEta, eFloor, Γf, cDwell, TOvershoot, TFloor)` avoids existential quantifier
capture over `(tPickup, T, xiNorm, Vpre, Tvec, Tqs)` and exposes uniform gain/floor preservation. -/
def IsHybridPracticalISSConclusion (N F : ℕ) (tStar : Fin F → ℝ) (iStar : Fin F → Fin N)
    (tPickup T wBound qBound eta lam ρ : ℝ) (xiNorm : ℝ → ℝ) (Vpre : ℕ → ℝ)
    (Tvec : Fin N → ℝ → EuclideanSpace ℝ (Fin 3)) (Tqs : Fin N → ℝ → ℝ)
    (β : ℝ → ℝ → ℝ) (γW γQ γEta : ℝ → ℝ) (eFloor Γf cDwell TOvershoot TFloor : ℝ) : Prop :=
  (ODE.IsClassKL β ∧ Dynamics.IsRelaxedClassKL β ∧
    ODE.IsClassK γW ∧ ODE.IsClassK γQ ∧ ODE.IsClassK γEta ∧ 0 ≤ eFloor ∧ 0 < Γf ∧ 0 < lam ∧
    ∀ t ∈ Set.Icc tPickup T, 0 ≤ t ∧
      xiNorm t ≤ β (xiNorm tPickup) (t - tPickup) +
        γW wBound + γQ qBound + γEta eta + eFloor +
        ∑ j : Fin F, if tStar j ≤ t then
          Γf * Real.exp (-lam * (t - tStar j)) else 0) ∧
  ((0 < ρ ∧ ρ < 1) ∧ 0 < cDwell ∧
    (∀ k, k + 1 < F → Vpre (k + 1) ≤ ρ * Vpre k + cDwell) ∧
    (∀ k, k < F → Vpre k ≤ Vpre 0 + cDwell / (1 - ρ))) ∧
  (0 < TOvershoot ∧ 0 ≤ TFloor ∧
    ∀ t ∈ Set.Icc tPickup T,
      let tLast := lastFaultTime tPickup tStar t
      ∀ i ∈ survivorSetAt N F tStar iStar t,
        |cableTension (Tvec i t) - Tqs i t| ≤
          TOvershoot * Real.exp (-lam * (t - tLast)) + TFloor)

@[simp, grind =]
theorem isHybridPracticalISSConclusion_iff (N F : ℕ) (tStar : Fin F → ℝ) (iStar : Fin F → Fin N)
    (tPickup T wBound qBound eta lam ρ : ℝ) (xiNorm : ℝ → ℝ) (Vpre : ℕ → ℝ)
    (Tvec : Fin N → ℝ → EuclideanSpace ℝ (Fin 3)) (Tqs : Fin N → ℝ → ℝ)
    (β : ℝ → ℝ → ℝ) (γW γQ γEta : ℝ → ℝ) (eFloor Γf cDwell TOvershoot TFloor : ℝ) :
    IsHybridPracticalISSConclusion N F tStar iStar tPickup T wBound qBound eta lam ρ
        xiNorm Vpre Tvec Tqs β γW γQ γEta eFloor Γf cDwell TOvershoot TFloor ↔
      (ODE.IsClassKL β ∧ Dynamics.IsRelaxedClassKL β ∧
        ODE.IsClassK γW ∧ ODE.IsClassK γQ ∧ ODE.IsClassK γEta ∧ 0 ≤ eFloor ∧ 0 < Γf ∧ 0 < lam ∧
        ∀ t ∈ Set.Icc tPickup T, 0 ≤ t ∧
          xiNorm t ≤ β (xiNorm tPickup) (t - tPickup) +
            γW wBound + γQ qBound + γEta eta + eFloor +
            ∑ j : Fin F, if tStar j ≤ t then
              Γf * Real.exp (-lam * (t - tStar j)) else 0) ∧
      ((0 < ρ ∧ ρ < 1) ∧ 0 < cDwell ∧
        (∀ k, k + 1 < F → Vpre (k + 1) ≤ ρ * Vpre k + cDwell) ∧
        (∀ k, k < F → Vpre k ≤ Vpre 0 + cDwell / (1 - ρ))) ∧
      (0 < TOvershoot ∧ 0 ≤ TFloor ∧
        ∀ t ∈ Set.Icc tPickup T,
          let tLast := lastFaultTime tPickup tStar t
          ∀ i ∈ survivorSetAt N F tStar iStar t,
            |cableTension (Tvec i t) - Tqs i t| ≤
              TOvershoot * Real.exp (-lam * (t - tLast)) + TFloor) := Iff.rfl

/-- Lower quadratic equivalence coefficient of `compositeLyapunov` from channel minimum
eigenvalues and tension weight `kappaV`. -/
noncomputable def issLowCoeff (wZ aZ bZ dZMat wXY aXY bXY dXYMat kappaV : ℝ) : ℝ :=
  min (min (wZ * symmMatrix2MinEig aZ bZ dZMat / 2)
    (wXY * symmMatrix2MinEig aXY bXY dXYMat / 2)) (kappaV / 2)

/-- Upper quadratic equivalence coefficient of `compositeLyapunov` from channel maximum
eigenvalues and tension weight `kappaV`. -/
noncomputable def issHighCoeff (wZ aZ bZ dZMat wXY aXY bXY dXYMat kappaV : ℝ) : ℝ :=
  max (max (wZ * symmMatrix2MaxEig aZ bZ dZMat / 2)
    (wXY * symmMatrix2MaxEig aXY bXY dXYMat / 2)) (kappaV / 2)

/-- Common weighted disturbance-to-Lyapunov sensitivity factor across vertical, horizontal, and
tension channels. -/
noncomputable def issCommonGain (wZ gZ wXY gXY kappaV alphaMin : ℝ) : ℝ :=
  4 * (wZ * gZ + 4 * wXY * gXY + kappaV / (2 * alphaMin))

/-- Linear class-K ISS gain `r ↦ √(C / (cLow * alphaMin)) * r` derived from Lyapunov comparison. -/
noncomputable def issLinearGain (C cLow alphaMin r : ℝ) : ℝ :=
  Real.sqrt (C / (cLow * alphaMin)) * r

/-- Agent-count-weighted disturbance coefficient `(N : ℝ) * cCommon * cCoeff^2 + offset`. -/
noncomputable def issWeightConst (N : ℕ) (cCommon cCoeff offset : ℝ) : ℝ :=
  (N : ℝ) * cCommon * cCoeff ^ 2 + offset

/-- Exponential class-KL envelope `expClassKL (√(cHigh / cLow)) (alphaMin / 2)` for the
stacked closed-loop error norm. -/
noncomputable def issKLKernel (wZ aZ bZ dZMat wXY aXY bXY dXYMat kappaV alphaMin : ℝ) :
    ℝ → ℝ → ℝ :=
  expClassKL
    (Real.sqrt (issHighCoeff wZ aZ bZ dZMat wXY aXY bXY dXYMat kappaV /
      issLowCoeff wZ aZ bZ dZMat wXY aXY bXY dXYMat kappaV))
    (alphaMin / 2)

/-- General 2×2 quadratic-channel hybrid practical-ISS telescope and dwell-cycle contraction
certificate parameterized by positive-definite channel matrices `(aZ, bZ, dZMat)` and
`(aXY, bXY, dXYMat)` and Hurwitz gains `(kpZ, kdZ)`, `(kpXY, kdXY)`, producing explicit
`(xiNorm, tPickup, T)`-independent ISS gains `(β, γW, γQ, γEta)` and explicit floor/overshoot
bounds. -/
theorem hybridPracticalISS_general
    (P : TransportPlant) {F : ℕ} (σ : FaultSchedule P.N F P.L P.g)
    {tPickup T : ℝ} (htPickup : 0 ≤ tPickup) (hHoriz0 : F = 0 → tPickup ≤ T)
    (hHorizPos : ∀ h : 0 < F, tPickup < σ.tStar ⟨0, h⟩ ∧
      σ.tStar ⟨F - 1, Nat.sub_lt h Nat.one_pos⟩ ≤ T)
    {alpha : Type*} (activeSet : ℝ → alpha)
    (hH3 : ActiveRegimeQP activeSet (missionSchedule tPickup T σ.tStar) (F + 2))
    (theta : Fin P.N → ℝ → ℝ)
    {thetaCMax : ℝ} (hThetaMax : thetaCMax ∈ Set.Ioo (0 : ℝ) (Real.pi / 2))
    (hMargin : ∀ k : ℕ, k < F → HasActuatorMargin P.mPayload P.g P.kappaAct P.fMax P.N (k + 1))
    (wDrone : Fin P.N → ℝ → EuclideanSpace ℝ (Fin 3)) (wPayload : ℝ → EuclideanSpace ℝ (Fin 3))
    {wBound qBound eta : ℝ} (hwBound : 0 ≤ wBound) (hqBound : 0 ≤ qBound) (hEta0 : 0 ≤ eta)
    (hDist : IsAdmissibleDisturbance wBound wDrone wPayload)
    (hTilt : ∀ i t, t ∈ Set.Icc tPickup T → |theta i t| ≤ thetaCMax)
    {kpZ kdZ kpXY kdXY aZ bZ dZMat aXY bXY dXYMat alphaMin alphaT wZ wXY kappaV
      cW cQ cEta cTilt cFloor cRedist gZ gXY : ℝ}
    (haZ : 0 < aZ) (hdetZ : 0 < aZ * dZMat - bZ ^ 2)
    (haXY : 0 < aXY) (hdetXY : 0 < aXY * dXYMat - bXY ^ 2)
    (hAlpha : 0 < alphaMin) (hAT : alphaMin ≤ alphaT)
    (hwZ : 0 < wZ) (hwXY : 0 < wXY) (hKappa : 0 < kappaV)
    (hcW : 0 ≤ cW) (hcTilt : 0 ≤ cTilt) (hcFloor : 0 ≤ cFloor)
    (hcRedist : 0 ≤ cRedist)
    (hgZ : 0 < gZ) (hgXY : 0 < gXY)
    (hChannelISS :
      (∀ {ζ : ℝ → Fin 2 → ℝ} {d : ℝ → ℝ} {t v' : ℝ},
        HasDerivAt ζ (companionMatrix2 kpZ kdZ *ᵥ ζ t + ![0, d t]) t →
        HasDerivAt
          (fun s ↦ droneChannelLyapunov (symmMatrix2 aZ bZ dZMat) (ζ s 0) (ζ s 1)) v' t →
        v' ≤ -alphaMin * droneChannelLyapunov (symmMatrix2 aZ bZ dZMat) (ζ t 0) (ζ t 1) +
          gZ * |d t| ^ 2) ∧
      (∀ {ζ : ℝ → Fin 2 → ℝ} {d0 d1 : ℝ → ℝ} {t v' : ℝ},
        HasDerivAt ζ (companionMatrix2 kpXY kdXY *ᵥ ζ t + ![d0 t, d1 t]) t →
        HasDerivAt
          (fun s ↦ droneChannelLyapunov (symmMatrix2 aXY bXY dXYMat) (ζ s 0) (ζ s 1)) v' t →
        v' ≤ -alphaMin * droneChannelLyapunov (symmMatrix2 aXY bXY dXYMat) (ζ t 0) (ζ t 1) +
          gXY * (|d0 t| ^ 2 + |d1 t| ^ 2)))
    (ep ev : Fin P.N → ℝ → EuclideanSpace ℝ (Fin 3))
    (Tvec : Fin P.N → ℝ → EuclideanSpace ℝ (Fin 3)) (Tqs : Fin P.N → ℝ → ℝ)
    (epsT_seg : Fin (F + 1) → Fin P.N → ℝ → ℝ)
    (sDotX sDotY dZ dX dY dT : Fin (F + 1) → Fin P.N → ℝ → ℝ)
    (bf : Fin F → Fin P.N → ℝ)
    (hEpCont : ∀ i, ContinuousOn (ep i) (Set.Icc tPickup T))
    (hEvCont : ∀ i, ContinuousOn (ev i) (Set.Icc tPickup T))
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
    (hClosedLoopODE : ∀ (k : Fin (F + 1)) (reg : alpha),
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
        |dT k i t| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qBound + cEta * eta + cFloor) :
    let PZ := symmMatrix2 aZ bZ dZMat
    let PXY := symmMatrix2 aXY bXY dXYMat
    let epsT : Fin P.N → ℝ → ℝ := fun i t ↦ cableTension (Tvec i t) - Tqs i t
    let xiNorm : ℝ → ℝ := trajectoryErrorNorm P.N F σ.tStar σ.iStar ep ev epsT
    let Vpre : ℕ → ℝ :=
      preFaultCompositeLyapunov P.N F σ.tStar σ.iStar PZ PXY wZ wXY kappaV ep ev epsT_seg
    let ρ := dwellContraction alphaMin (pendulumPeriod P.L P.g)
    let lam := alphaMin / 2
    let cLow := issLowCoeff wZ aZ bZ dZMat wXY aXY bXY dXYMat kappaV
    let cCommon := issCommonGain wZ gZ wXY gXY kappaV alphaMin
    let CW := issWeightConst P.N cCommon (2 * cW) 1
    let CQ := issWeightConst P.N cCommon cQ 1
    let CEta := issWeightConst P.N cCommon cEta 1
    let CFloor := issWeightConst P.N cCommon 1 0
    let kFloor := cFloor + cTilt * P.fMax * (1 - Real.cos thetaCMax)
    let β := issKLKernel wZ aZ bZ dZMat wXY aXY bXY dXYMat kappaV alphaMin
    let γW : ℝ → ℝ := issLinearGain CW cLow alphaMin
    let γQ : ℝ → ℝ := issLinearGain CQ cLow alphaMin
    let γEta : ℝ → ℝ := issLinearGain CEta cLow alphaMin
    let eFloor : ℝ := issLinearGain CFloor cLow alphaMin kFloor
    let c0 := CW * wBound ^ 2 + CQ * qBound ^ 2 + CEta * eta ^ 2 + CFloor * kFloor ^ 2
    ∃ (Γf cDwell TOvershoot TFloor : ℝ),
      TFloor = Real.sqrt (2 * c0 / (kappaV * alphaMin)) ∧
      IsHybridPracticalISSConclusion P.N F σ.tStar σ.iStar tPickup T wBound qBound eta lam ρ
        xiNorm Vpre Tvec Tqs β γW γQ γEta eFloor Γf cDwell TOvershoot TFloor := by
  intro PZ PXY epsT xiNorm Vpre ρ lam cLow cCommon CW CQ CEta CFloor kFloor β γW γQ γEta
    eFloor c0
  let cHigh := issHighCoeff wZ aZ bZ dZMat wXY aXY bXY dXYMat kappaV
  have hi0 : Fin P.N := ⟨0, by have := P.hN; omega⟩
  have hTauPos : 0 < pendulumPeriod P.L P.g := pendulumPeriod_pos P.hL P.hg
  have hSegSub : ∀ k : Fin (F + 1),
      Set.Icc (segLeft tPickup σ.tStar k) (segRight T σ.tStar k) ⊆ Set.Icc tPickup T := by
    intro k t ht
    refine ⟨?_, ?_⟩
    · by_cases hk0 : k.1 = 0
      · have hL : segLeft tPickup σ.tStar k = tPickup := by simp [segLeft_def, hk0]
        rw [hL] at ht; exact ht.1
      · have hkPos : 0 < k.1 := Nat.pos_of_ne_zero hk0
        rw [segLeft_of_pos hkPos] at ht
        have hF : 0 < F := by omega
        exact (hHorizPos hF).1.le.trans
          ((σ.htMono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))).trans ht.1)
    · by_cases hkF : k.1 < F
      · rw [segRight_of_lt hkF] at ht
        have hF : 0 < F := by omega
        exact ht.2.trans ((σ.htMono.monotone
          (Fin.mk_le_mk.mpr (by omega : k.1 ≤ F - 1))).trans (hHorizPos hF).2)
      · rw [segRight_of_not_lt hkF] at ht; exact ht.2
  have hODEOnSeg : ∀ k : Fin (F + 1),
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
    intro k t ht
    let tMid := (segLeft tPickup σ.tStar k + segRight T σ.tStar k) / 2
    have hkLt : segLeft tPickup σ.tStar k < segRight T σ.tStar k := ht.1.trans ht.2
    have htMid : tMid ∈ Set.Ioo (segLeft tPickup σ.tStar k) (segRight T σ.tStar k) :=
      ⟨by dsimp [tMid]; linarith, by dsimp [tMid]; linarith⟩
    refine hClosedLoopODE k (activeSet tMid) (fun s hs ↦ ?_) t ht
    rw [← missionSchedule_eq_segLeft tPickup T σ.tStar k,
      ← missionSchedule_succ_eq_segRight tPickup T σ.tStar k] at hs htMid
    exact hH3.constant_on_interFault_window (by omega) hs htMid
  set DT : ℝ := cW * (2 * wBound) + cQ * qBound + cEta * eta + cFloor
  set Bf : ℝ := cRedist * (P.kappaAct * P.fMax)
  have hfMaxNonneg : 0 ≤ P.fMax := (cableTension_nonneg (Tvec hi0 tPickup)).trans
    (hTvecBound hi0 tPickup (hSegSub ⟨0, Nat.succ_pos F⟩
      ⟨le_rfl, segLeft_le_segRight σ hHoriz0 hHorizPos ⟨0, Nat.succ_pos F⟩⟩))
  have hEpsTODEReal : ∀ k : Fin (F + 1),
      ∀ t ∈ Set.Ioo (segLeft tPickup σ.tStar k) (segRight T σ.tStar k),
        ∀ i ∈ segSurvivorSet P.N F σ.tStar σ.iStar k,
          HasDerivAt (fun s ↦ epsT_seg k i s) (-alphaT * epsT_seg k i t + dT k i t) t ∧
          |dT k i t| ≤ DT := by
    intro k t ht i hik
    obtain ⟨_, _, _, hDer, _, _, _, _, _, hdT⟩ := hODEOnSeg k t ht i hik
    exact ⟨hDer, hdT.trans (by nlinarith [hDist.1 i t, hDist.2 t])⟩
  have hBfBoundUnif : ∀ m : Fin F, ∀ i ∈ segSurvivorSet P.N F σ.tStar σ.iStar m.succ,
      |bf m i| ≤ Bf := fun m i him ↦
    (hBfBound m i him).trans (mul_le_mul_of_nonneg_left (hMargin m.1 m.isLt) hcRedist)
  obtain ⟨M_eps, _, hM_eps⟩ := uniform_prefault_tension_bound σ hAlpha hAT
    hTauPos hHoriz0 hHorizPos epsT_seg dT bf hEpsTCont hEpsTODEReal hEpsTJump hBfBoundUnif
  set cBarF := kappaV * max M_eps (1 / 2 : ℝ)
  let χ : ℝ → ℝ := fun Δ ↦ cBarF * (Δ + Δ ^ 2)
  have hcBarFPos : 0 < cBarF := mul_pos hKappa (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
  have hChiClassK : ODE.IsClassK χ :=
    (ODE.isClassK_id.add (ODE.isClassK_pow (by norm_num))).const_mul hcBarFPos
  let Vseg : Fin (F + 1) → ℝ → ℝ := fun k t ↦
    let S := segSurvivorSet P.N F σ.tStar σ.iStar k
    compositeLyapunov
      (generalTrackingLyapunov PZ PXY wZ wXY
        (fun i : S ↦ fun j ↦ ep i.1 t j) (fun i : S ↦ fun j ↦ ev i.1 t j))
      kappaV (fun i : S ↦ epsT_seg k i.1 t)
  have hJumpSeg : ∀ m : Fin F,
      Vseg m.succ (σ.tStar m) ≤ Vseg m.castSucc (σ.tStar m) +
        χ (Real.sqrt (∑ i : segSurvivorSet P.N F σ.tStar σ.iStar m.succ, (bf m i.1) ^ 2)) := by
    intro m
    let Sminus := segSurvivorSet P.N F σ.tStar σ.iStar m.castSucc
    let Splus := segSurvivorSet P.N F σ.tStar σ.iStar m.succ
    have hS : Splus ⊆ Sminus := segSurvivorSet_succ_subset σ m
    have hTrack :
        generalTrackingLyapunov PZ PXY wZ wXY
          (fun i : Splus ↦ fun j ↦ ep i.1 (σ.tStar m) j)
          (fun i : Splus ↦ fun j ↦ ev i.1 (σ.tStar m) j) ≤
        generalTrackingLyapunov PZ PXY wZ wXY
          (fun i : Sminus ↦ fun j ↦ ep i.1 (σ.tStar m) j)
          (fun i : Sminus ↦ fun j ↦ ev i.1 (σ.tStar m) j) := by
      let f : Sminus → ℝ := fun j ↦
        wZ * droneChannelLyapunov PZ (ep j.1 (σ.tStar m) 2) (ev j.1 (σ.tStar m) 2) +
          wXY * (droneChannelLyapunov PXY (ep j.1 (σ.tStar m) 0) (ev j.1 (σ.tStar m) 0) +
            droneChannelLyapunov PXY (ep j.1 (σ.tStar m) 1) (ev j.1 (σ.tStar m) 1))
      let emb : Splus ↪ Sminus :=
        ⟨fun i ↦ ⟨i.1, hS i.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
      have hMap :
          generalTrackingLyapunov PZ PXY wZ wXY
            (fun i : Splus ↦ fun j ↦ ep i.1 (σ.tStar m) j)
            (fun i : Splus ↦ fun j ↦ ev i.1 (σ.tStar m) j) =
          ∑ j ∈ Finset.univ.map emb, f j := by rw [Finset.sum_map, generalTrackingLyapunov_def]; rfl
      rw [hMap, generalTrackingLyapunov_def]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ ?_
      exact add_nonneg
        (mul_nonneg hwZ.le (channel_lyapunov_nonneg haZ hdetZ _ _))
        (mul_nonneg hwXY.le
          (add_nonneg (channel_lyapunov_nonneg haXY hdetXY _ _)
            (channel_lyapunov_nonneg haXY hdetXY _ _)))
    let epsT_minus : EuclideanSpace ℝ Sminus :=
      WithLp.toLp 2 (fun i : Sminus ↦ epsT_seg m.castSucc i.1 (σ.tStar m))
    have hJumpRaw := (bounded_fault_jump_with_explicit_chi hS hTrack hKappa epsT_minus
      (hM_eps m) (fun i : Splus ↦ bf m i.1)).2.2
    have hEqPlus : (restrictSurvivors hS epsT_minus - fun i : Splus ↦ bf m i.1) =
        fun i : Splus ↦ epsT_seg m.succ i.1 (σ.tStar m) := by
      ext i; simp [epsT_minus, restrictSurvivors_apply, hEpsTJump m i.1 i.2]
    rw [hEqPlus] at hJumpRaw
    exact hJumpRaw
  obtain ⟨hISSZ, hISSXY⟩ := hChannelISS
  have hkFloorNn : 0 ≤ kFloor := by
    have h1 : 0 ≤ 1 - Real.cos thetaCMax := sub_nonneg.mpr (Real.cos_le_one _)
    positivity
  have hcCommonPos : 0 < cCommon := by dsimp [cCommon, issCommonGain]; positivity
  have hCWPos : 0 < CW := by dsimp [CW, issWeightConst]; positivity
  have hCQPos : 0 < CQ := by dsimp [CQ, issWeightConst]; positivity
  have hCEtaPos : 0 < CEta := by dsimp [CEta, issWeightConst]; positivity
  have hCFloorNn : 0 ≤ CFloor := by dsimp [CFloor, issWeightConst]; positivity
  have hc0 : 0 ≤ c0 := by positivity
  have hVsegCont : ∀ k : Fin (F + 1),
      ContinuousOn (Vseg k) (Set.Icc (segLeft tPickup σ.tStar k) (segRight T σ.tStar k)) := by
    intro k
    have hCoordEp : ∀ (i : Fin P.N) (j : Fin 3),
        ContinuousOn (fun t ↦ ep i t j)
          (Set.Icc (segLeft tPickup σ.tStar k) (segRight T σ.tStar k)) := fun i j ↦
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).comp_continuousOn (hEpCont i)).mono
        (hSegSub k)
    have hCoordEv : ∀ (i : Fin P.N) (j : Fin 3),
        ContinuousOn (fun t ↦ ev i t j)
          (Set.Icc (segLeft tPickup σ.tStar k) (segRight T σ.tStar k)) := fun i j ↦
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).comp_continuousOn (hEvCont i)).mono
        (hSegSub k)
    have hEqV : Vseg k = fun t ↦ ∑ i : segSurvivorSet P.N F σ.tStar σ.iStar k,
        (wZ * ((1 / 2 : ℝ) *
          (aZ * ep i.1 t 2 ^ 2 + 2 * bZ * ep i.1 t 2 * ev i.1 t 2 + dZMat * ev i.1 t 2 ^ 2)) +
        wXY * (((1 / 2 : ℝ) *
          (aXY * ep i.1 t 0 ^ 2 + 2 * bXY * ep i.1 t 0 * ev i.1 t 0 + dXYMat * ev i.1 t 0 ^ 2)) +
          ((1 / 2 : ℝ) *
          (aXY * ep i.1 t 1 ^ 2 + 2 * bXY * ep i.1 t 1 * ev i.1 t 1 + dXYMat * ev i.1 t 1 ^ 2))) +
        (kappaV / 2) * epsT_seg k i.1 t ^ 2) := by
      ext t
      dsimp only [Vseg, PZ, PXY]
      simp only [compositeLyapunov_def, generalTrackingLyapunov_def, tensionLyapunov_def,
        droneChannelLyapunov_def, dotProduct_symmMatrix2_eq, Matrix.cons_val_zero,
        Matrix.cons_val_one, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [hEqV]
    fun_prop
  have hVsegDeriv : ∀ k : Fin (F + 1),
      ∃ v' : ℝ → ℝ,
        (∀ t ∈ Set.Ioo (segLeft tPickup σ.tStar k) (segRight T σ.tStar k),
          HasDerivAt (Vseg k) (v' t) t ∧ v' t ≤ -alphaMin * Vseg k t + c0) := by
    intro k
    let S := segSurvivorSet P.N F σ.tStar σ.iStar k
    let vAgent : S → ℝ → ℝ := fun i t ↦
      wZ * dotProduct (companionMatrix2 kpZ kdZ *ᵥ ![ep i.1 t 2, ev i.1 t 2] + ![0, dZ k i.1 t])
        (PZ *ᵥ ![ep i.1 t 2, ev i.1 t 2]) +
      wXY * (dotProduct (companionMatrix2 kpXY kdXY *ᵥ ![ep i.1 t 0, ev i.1 t 0] +
          ![sDotX k i.1 t, dX k i.1 t]) (PXY *ᵥ ![ep i.1 t 0, ev i.1 t 0]) +
        dotProduct (companionMatrix2 kpXY kdXY *ᵥ ![ep i.1 t 1, ev i.1 t 1] +
          ![sDotY k i.1 t, dY k i.1 t]) (PXY *ᵥ ![ep i.1 t 1, ev i.1 t 1]))
    let vTens : S → ℝ → ℝ := fun i t ↦
      kappaV * epsT_seg k i.1 t * (-alphaT * epsT_seg k i.1 t + dT k i.1 t)
    refine ⟨fun t ↦ (∑ i : S, vAgent i t) + ∑ i : S, vTens i t, fun t ht ↦ ?_⟩
    have hDerTrack : HasDerivAt
        (fun s ↦ generalTrackingLyapunov PZ PXY wZ wXY
          (fun i : S ↦ fun j ↦ ep i.1 s j) (fun i : S ↦ fun j ↦ ev i.1 s j))
        (∑ i : S, vAgent i t) t := by
      simp_rw [generalTrackingLyapunov_def]
      have hSum := HasDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset S)) ↦ by
        obtain ⟨hZ, hX, hY, _⟩ := hODEOnSeg k t ht i.1 i.2
        exact ((hasDerivAt_droneChannelLyapunov
            (a := aZ) (b := bZ) (d := dZMat) hZ).const_mul wZ).add
          (((hasDerivAt_droneChannelLyapunov (a := aXY) (b := bXY) (d := dXYMat) hX).add
            (hasDerivAt_droneChannelLyapunov
              (a := aXY) (b := bXY) (d := dXYMat) hY)).const_mul wXY)
      refine hSum.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
      dsimp only [PZ, PXY]; simp
    have hDerTens : HasDerivAt
        (fun s ↦ tensionLyapunov kappaV (fun i : S ↦ epsT_seg k i.1 s))
        (∑ i : S, vTens i t) t := by
      simp_rw [tensionLyapunov_def]
      have hSum := (HasDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset S)) ↦
        (hODEOnSeg k t ht i.1 i.2).2.2.2.1.pow 2).const_mul (kappaV / 2)
      refine (hSum.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by simp)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp [vTens]; ring
    refine ⟨hDerTrack.add hDerTens, ?_⟩
    have hAgentLe : ∀ i : S,
        vAgent i t + vTens i t ≤
          -alphaMin * ((wZ * droneChannelLyapunov PZ (ep i.1 t 2) (ev i.1 t 2) +
            wXY * (droneChannelLyapunov PXY (ep i.1 t 0) (ev i.1 t 0) +
              droneChannelLyapunov PXY (ep i.1 t 1) (ev i.1 t 1))) +
            (kappaV / 2) * (epsT_seg k i.1 t) ^ 2) +
          cCommon * ((2 * cW) ^ 2 * wBound ^ 2 + cQ ^ 2 * qBound ^ 2 +
            cEta ^ 2 * eta ^ 2 + kFloor ^ 2) := by
      intro i
      obtain ⟨hZ, hX, hY, _, hs0, hs1, hdZ, hdX, hdY, hdT⟩ := hODEOnSeg k t ht i.1 i.2
      have htIcc := hSegSub k ⟨ht.1.le, ht.2.le⟩
      have hZLe := hISSZ hZ (hasDerivAt_droneChannelLyapunov (a := aZ) (b := bZ) (d := dZMat) hZ)
      have hXLe := hISSXY hX
        (hasDerivAt_droneChannelLyapunov (a := aXY) (b := bXY) (d := dXYMat) hX)
      have hYLe := hISSXY hY
        (hasDerivAt_droneChannelLyapunov (a := aXY) (b := bXY) (d := dXYMat) hY)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hZLe hXLe hYLe
      exact singleAgent_lyapunov_deriv_le
        (aZ := aZ) (bZ := bZ) (dZ := dZMat) (aXY := aXY) (bXY := bXY) (dXY := dXYMat)
        (cQ := cQ) (cEta := cEta) (qBound := qBound) (wBound := wBound) (eta := eta)
        (ep0 := ep i.1 t 0) (ep1 := ep i.1 t 1) (ep2 := ep i.1 t 2)
        (ev0 := ev i.1 t 0) (ev1 := ev i.1 t 1) (ev2 := ev i.1 t 2)
        (epsT := epsT_seg k i.1 t)
        hwZ hwXY hKappa hAlpha hAT hgZ hgXY hcW hcTilt hcFloor
        rfl rfl hThetaMax (cableTension_nonneg (Tvec i.1 t))
        (hTvecBound i.1 t htIcc) (hTilt i.1 t htIcc) (hDist.1 i.1 t) (hDist.2 t)
        hZLe hXLe hYLe hs0 hs1 hdZ hdX hdY hdT
    have hCardLe : (Fintype.card S : ℝ) ≤ (P.N : ℝ) := by
      rw [Fintype.card_coe]
      exact Nat.cast_le.mpr ((Finset.card_le_univ S).trans_eq (Fintype.card_fin P.N))
    have hTermPos : 0 ≤ cCommon * ((2 * cW) ^ 2 * wBound ^ 2 + cQ ^ 2 * qBound ^ 2 +
        cEta ^ 2 * eta ^ 2 + kFloor ^ 2) := by
      positivity
    have hConstLe : (Fintype.card S : ℝ) *
        (cCommon * ((2 * cW) ^ 2 * wBound ^ 2 + cQ ^ 2 * qBound ^ 2 +
          cEta ^ 2 * eta ^ 2 + kFloor ^ 2)) ≤ c0 := by
      have h1 := mul_le_mul_of_nonneg_right hCardLe hTermPos
      have h2 : (P.N : ℝ) * (cCommon * ((2 * cW) ^ 2 * wBound ^ 2 +
            cQ ^ 2 * qBound ^ 2 + cEta ^ 2 * eta ^ 2 + kFloor ^ 2)) ≤ c0 := by
        dsimp only [c0, CW, CQ, CEta, CFloor, issWeightConst]
        linarith [sq_nonneg wBound, sq_nonneg qBound, sq_nonneg eta]
      exact h1.trans h2
    change (∑ i : S, vAgent i t) + ∑ i : S, vTens i t ≤ -alphaMin * Vseg k t + c0
    rw [← Finset.sum_add_distrib]
    have hS1 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset S)) ↦ hAgentLe i
    have hRHS_eq : (∑ x : S,
        (-alphaMin * ((wZ * droneChannelLyapunov PZ (ep x.1 t 2) (ev x.1 t 2) +
          wXY * (droneChannelLyapunov PXY (ep x.1 t 0) (ev x.1 t 0) +
            droneChannelLyapunov PXY (ep x.1 t 1) (ev x.1 t 1))) +
          (kappaV / 2) * (epsT_seg k x.1 t) ^ 2) +
        cCommon * ((2 * cW) ^ 2 * wBound ^ 2 + cQ ^ 2 * qBound ^ 2 +
          cEta ^ 2 * eta ^ 2 + kFloor ^ 2))) =
        -alphaMin * Vseg k t + (Fintype.card S : ℝ) *
          (cCommon * ((2 * cW) ^ 2 * wBound ^ 2 + cQ ^ 2 * qBound ^ 2 +
            cEta ^ 2 * eta ^ 2 + kFloor ^ 2)) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      refine congrArg (· + _) ?_
      simp only [Vseg, compositeLyapunov_def, generalTrackingLyapunov_def, tensionLyapunov_def,
        Finset.mul_sum, mul_add, ← Finset.sum_add_distrib]
      exact rfl
    rw [hRHS_eq] at hS1
    exact hS1.trans (add_le_add_right hConstLe _)
  classical
  choose vSeg' hvSeg' using hVsegDeriv
  have hVpreEq : ∀ (k : ℕ) (hk : k < F),
      Vpre k = Vseg ⟨k, Nat.lt_succ_of_lt hk⟩ (σ.tStar ⟨k, hk⟩) := fun k hk ↦ by
    simp [Vpre, preFaultCompositeLyapunov_def, Vseg, hk]
  have hQuadEquiv := generalCompositeLyapunov_quadratic_equiv.{0} haZ hdetZ haXY hdetXY hwZ
    hwXY hKappa
  have hcLowPos : 0 < cLow := hQuadEquiv.1
  have hcLowLeHigh : cLow ≤ cHigh := hQuadEquiv.2.1
  have hEquiv : ∀ {S : Type} [Fintype S] (ep' ev' : S → EuclideanSpace ℝ (Fin 3)) (epsT' : S → ℝ),
      cLow * stackedErrorNormSq ep' ev' epsT' ≤
        compositeLyapunov
          (generalTrackingLyapunov PZ PXY wZ wXY (fun i j ↦ ep' i j) (fun i j ↦ ev' i j))
          kappaV epsT' ∧
      compositeLyapunov
          (generalTrackingLyapunov PZ PXY wZ wXY (fun i j ↦ ep' i j) (fun i j ↦ ev' i j))
          kappaV epsT' ≤
        cHigh * stackedErrorNormSq ep' ev' epsT' := fun {S} _ ep' ev' epsT' ↦
    hQuadEquiv.2.2 ep' ev' epsT'
  have hVsegNonneg : ∀ k t, 0 ≤ Vseg k t := fun k t ↦
    le_trans (mul_nonneg hcLowPos.le (stackedErrorNormSq_nonneg _ _ _))
      (hEquiv (fun i : segSurvivorSet P.N F σ.tStar σ.iStar k ↦ ep i.1 t)
        (fun i : segSurvivorSet P.N F σ.tStar σ.iStar k ↦ ev i.1 t)
        (fun i : segSurvivorSet P.N F σ.tStar σ.iStar k ↦ epsT_seg k i.1 t)).1
  have hBfNonneg : 0 ≤ Bf := mul_nonneg hcRedist (mul_nonneg P.hKappaAct.1.le hfMaxNonneg)
  have hSqrtN_Bf : 0 ≤ Real.sqrt (P.N : ℝ) * Bf := mul_nonneg (Real.sqrt_nonneg _) hBfNonneg
  let chiMax := χ (Real.sqrt (P.N : ℝ) * Bf)
  have hChiJumpLe : ∀ m : Fin F,
      χ (Real.sqrt (∑ i : segSurvivorSet P.N F σ.tStar σ.iStar m.succ, (bf m i.1) ^ 2)) ≤
        chiMax := by
    intro m
    refine hChiClassK.monotoneOn (Real.sqrt_nonneg _) hSqrtN_Bf ?_
    calc Real.sqrt (∑ i : segSurvivorSet P.N F σ.tStar σ.iStar m.succ, (bf m i.1) ^ 2)
        ≤ Real.sqrt (∑ _i : segSurvivorSet P.N F σ.tStar σ.iStar m.succ, Bf ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦
            sq_le_sq' (by linarith [(abs_le.mp (hBfBoundUnif m i.1 i.2)).1])
              (abs_le.mp (hBfBoundUnif m i.1 i.2)).2)
      _ = Real.sqrt (((segSurvivorSet P.N F σ.tStar σ.iStar m.succ).card : ℝ) * Bf ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Real.sqrt ((P.N : ℝ) * Bf ^ 2) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin P.N)))
            (sq_nonneg Bf))
      _ = Real.sqrt (P.N : ℝ) * Bf := by
          rw [Real.sqrt_mul (Nat.cast_nonneg P.N), Real.sqrt_sq hBfNonneg]
  let cDwell := ρ * (chiMax + 1) + c0 / alphaMin
  obtain ⟨hRhoPos, hRhoLt1⟩ := dwellContraction_mem_Ioo hAlpha hTauPos
  have hChiMax : 0 ≤ chiMax := hChiClassK.nonneg hSqrtN_Bf
  have hcDwellPos : 0 < cDwell := by positivity
  have hCycle : ∀ k, k + 1 < F → Vpre (k + 1) ≤ ρ * Vpre k + cDwell := by
    intro k hk
    let fk : Fin F := ⟨k, Nat.lt_of_succ_lt hk⟩
    let fk1 : Fin F := ⟨k + 1, hk⟩
    have hLeftFk : segLeft tPickup σ.tStar fk.succ = σ.tStar fk := segLeft_succ fk
    have hRightFk : segRight T σ.tStar fk.succ = σ.tStar fk1 := by
      have hEq : fk.succ = fk1.castSucc := Fin.ext (by simp [fk, fk1])
      rw [hEq, segRight_castSucc]
    have hDwellThm := dwell_cycle_contraction
      (Vflow := Vseg fk.succ) (v' := vSeg' fk.succ)
      (tCurr := σ.tStar fk) (tNext := σ.tStar fk1) (tauPend := pendulumPeriod P.L P.g)
      (VpreCurr := Vseg fk.castSucc (σ.tStar fk))
      (chiDelta := χ (Real.sqrt (∑ i : segSurvivorSet P.N F σ.tStar σ.iStar fk.succ,
        (bf fk i.1) ^ 2)))
      (alphaMin := alphaMin) (c0 := c0)
      (σ.htMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))) hTauPos
      ((spacedFaultDwell_iff).mpr (σ.hDwell ⟨k, by omega⟩)) (hJumpSeg fk)
      (hVsegNonneg fk.castSucc (σ.tStar fk)) (hChiClassK.nonneg (Real.sqrt_nonneg _)) hAlpha hc0
      (by simpa only [hLeftFk, hRightFk] using hVsegCont fk.succ)
      (fun t ht ↦ (hvSeg' fk.succ t (by simpa only [hLeftFk, hRightFk])).1)
      (fun t ht ↦ (hvSeg' fk.succ t (by simpa only [hLeftFk, hRightFk])).2)
    rw [hVpreEq k (Nat.lt_of_succ_lt hk), hVpreEq (k + 1) hk]
    have h1 := hDwellThm.2
    have hChiLt :
        χ (Real.sqrt (∑ i : segSurvivorSet P.N F σ.tStar σ.iStar fk.succ, (bf fk i.1) ^ 2)) ≤
          chiMax + 1 := by linarith [hChiJumpLe fk]
    have hMul := mul_le_mul_of_nonneg_left hChiLt hRhoPos.le
    have h2 : dwellContraction alphaMin (pendulumPeriod P.L P.g) *
          χ (Real.sqrt (∑ i : segSurvivorSet P.N F σ.tStar σ.iStar fk.succ, (bf fk i.1) ^ 2)) +
          c0 / alphaMin ≤ cDwell := by
      change ρ * _ + c0 / alphaMin ≤ ρ * (chiMax + 1) + c0 / alphaMin; linarith
    have h3 : dwellContraction alphaMin (pendulumPeriod P.L P.g) * Vseg fk.castSucc (σ.tStar fk) +
          (dwellContraction alphaMin (pendulumPeriod P.L P.g) *
            χ (Real.sqrt (∑ i : segSurvivorSet P.N F σ.tStar σ.iStar fk.succ, (bf fk i.1) ^ 2)) +
            c0 / alphaMin) ≤
        ρ * Vseg ⟨k, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hk)⟩ (σ.tStar ⟨k, Nat.lt_of_succ_lt hk⟩) +
          cDwell := by
      have hVeq : Vseg fk.castSucc (σ.tStar fk) =
          Vseg ⟨k, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hk)⟩ (σ.tStar fk) := rfl
      change ρ * Vseg fk.castSucc (σ.tStar fk) + _ ≤ _
      rw [hVeq]; exact add_le_add le_rfl h2
    exact h1.trans h3
  have hUnifVpre : ∀ k, k < F → Vpre k ≤ Vpre 0 + cDwell / (1 - ρ) := by
    intro k hk
    have hV0nn : 0 ≤ Vpre 0 := by
      by_cases h0 : 0 < F
      · rw [hVpreEq 0 h0]; exact hVsegNonneg _ _
      · simp [Vpre, preFaultCompositeLyapunov_def, h0]
    exact (multiFault_lyapunov_uniform_bound F Vpre hRhoPos.le hRhoLt1 hV0nn hcDwellPos.le
      hCycle k hk).2
  have hTelescope := multiSegment_lyapunov_telescope σ hAlpha hc0 hHoriz0 hHorizPos
    Vseg vSeg' (fun m ↦ χ (Real.sqrt (∑ i : segSurvivorSet P.N F σ.tStar σ.iStar m.succ,
      (bf m i.1) ^ 2)))
    hVsegCont (fun k t ht ↦ (hvSeg' k t ht).1) (fun k t ht ↦ (hvSeg' k t ht).2)
    (fun m ↦ hChiClassK.nonneg (Real.sqrt_nonneg _)) hJumpSeg
  have hV0Pickup : Vseg ⟨0, Nat.succ_pos F⟩ tPickup ≤ cHigh * xiNorm tPickup ^ 2 := by
    have hStartSeg : tPickup ∈ Set.Icc (segLeft tPickup σ.tStar ⟨0, Nat.succ_pos F⟩)
        (segRight T σ.tStar ⟨0, Nat.succ_pos F⟩) :=
      ⟨le_rfl, segLeft_le_segRight σ hHoriz0 hHorizPos ⟨0, Nat.succ_pos F⟩⟩
    have hStartLt : (0 : ℕ) < F → tPickup < segRight T σ.tStar ⟨0, Nat.succ_pos F⟩ :=
      fun hF ↦ by rw [segRight_of_lt hF]; exact (hHorizPos hF).1
    have hSurv0 : survivorSetAt P.N F σ.tStar σ.iStar tPickup =
        segSurvivorSet P.N F σ.tStar σ.iStar ⟨0, Nat.succ_pos F⟩ := by
      ext i
      rw [mem_survivorSetAt_iff, show (⟨0, Nat.succ_pos F⟩ : Fin (F + 1)) = 0 from rfl,
        segSurvivorSet_zero]
      refine ⟨fun _ ↦ Finset.mem_univ i, fun _ j _ ↦ ?_⟩
      have hF : 0 < F := Fin.pos j
      have h0le : σ.tStar ⟨0, hF⟩ ≤ σ.tStar j :=
        σ.htMono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
      linarith [(hHorizPos hF).1]
    let e : segSurvivorSet P.N F σ.tStar σ.iStar ⟨0, Nat.succ_pos F⟩ ≃
        survivorSetAt P.N F σ.tStar σ.iStar tPickup :=
      ⟨fun i ↦ ⟨i.1, hSurv0.symm ▸ i.2⟩, fun i ↦ ⟨i.1, hSurv0 ▸ i.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hEqV : Vseg ⟨0, Nat.succ_pos F⟩ tPickup =
        compositeLyapunov
          (generalTrackingLyapunov PZ PXY wZ wXY
            (fun i : survivorSetAt P.N F σ.tStar σ.iStar tPickup ↦ fun j ↦ ep i.1 tPickup j)
            (fun i : survivorSetAt P.N F σ.tStar σ.iStar tPickup ↦ fun j ↦ ev i.1 tPickup j))
          kappaV (fun i : survivorSetAt P.N F σ.tStar σ.iStar tPickup ↦ epsT i.1 tPickup) := by
      simp only [Vseg, compositeLyapunov_def, generalTrackingLyapunov_def, tensionLyapunov_def]
      congr 1
      · exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
      · congr 1
        refine Fintype.sum_equiv e _ _ fun i ↦ ?_
        have hEqSeg : epsT_seg ⟨0, Nat.succ_pos F⟩ i.1 tPickup = epsT i.1 tPickup :=
          hEpsTEq ⟨0, Nat.succ_pos F⟩ tPickup hStartSeg hStartLt i.1 i.2
        change (epsT_seg ⟨0, Nat.succ_pos F⟩ i.1 tPickup) ^ 2 = (epsT (e i).1 tPickup) ^ 2
        rw [hEqSeg]; rfl
    rw [hEqV]; dsimp only [xiNorm]; rw [trajectoryErrorNorm_def, stackedErrorNorm_sq]
    exact (hEquiv _ _ _).2
  let gainKL := Real.sqrt (cHigh / cLow)
  have hGainKL : 0 < gainKL :=
    Real.sqrt_pos.mpr (div_pos (hcLowPos.trans_le hcLowLeHigh) hcLowPos)
  have hLamPos : 0 < lam := half_pos hAlpha
  let Γf := Real.sqrt ((chiMax + 1) / cLow)
  have heFloorNn : 0 ≤ eFloor := mul_nonneg (Real.sqrt_nonneg _) hkFloorNn
  have hISSPart : ODE.IsClassKL β ∧ Dynamics.IsRelaxedClassKL β ∧
      ODE.IsClassK γW ∧ ODE.IsClassK γQ ∧ ODE.IsClassK γEta ∧ 0 ≤ eFloor ∧ 0 < Γf ∧ 0 < lam ∧
      ∀ t ∈ Set.Icc tPickup T, 0 ≤ t ∧
        xiNorm t ≤ β (xiNorm tPickup) (t - tPickup) +
          γW wBound + γQ qBound + γEta eta + eFloor +
          ∑ j : Fin F, if σ.tStar j ≤ t then
            Γf * Real.exp (-lam * (t - σ.tStar j)) else 0 := by
    refine ⟨isClassKL_expClassKL hGainKL hLamPos, isRelaxedClassKL_expClassKL hGainKL hLamPos,
      ODE.isClassK_mul_left (Real.sqrt_pos.mpr (by positivity)),
      ODE.isClassK_mul_left (Real.sqrt_pos.mpr (by positivity)),
      ODE.isClassK_mul_left (Real.sqrt_pos.mpr (by positivity)),
      heFloorNn, Real.sqrt_pos.mpr (by positivity), hLamPos, fun t ht ↦ ⟨htPickup.trans ht.1, ?_⟩⟩
    obtain ⟨k, htSeg, htLt, hSurvEq, _⟩ := exists_active_segment σ hHoriz0 hHorizPos ht
    let e : survivorSetAt P.N F σ.tStar σ.iStar t ≃ segSurvivorSet P.N F σ.tStar σ.iStar k :=
      ⟨fun i ↦ ⟨i.1, hSurvEq ▸ i.2⟩, fun i ↦ ⟨i.1, hSurvEq.symm ▸ i.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hVsegEq : Vseg k t =
        compositeLyapunov
          (generalTrackingLyapunov PZ PXY wZ wXY
            (fun i : survivorSetAt P.N F σ.tStar σ.iStar t ↦ fun j ↦ ep i.1 t j)
            (fun i : survivorSetAt P.N F σ.tStar σ.iStar t ↦ fun j ↦ ev i.1 t j))
          kappaV (fun i : survivorSetAt P.N F σ.tStar σ.iStar t ↦ epsT i.1 t) := by
      simp only [Vseg, compositeLyapunov_def, generalTrackingLyapunov_def, tensionLyapunov_def]
      congr 1
      · refine Fintype.sum_equiv e.symm _ _ fun i ↦ ?_; rfl
      · congr 1
        refine Fintype.sum_equiv e.symm _ _ fun i ↦ ?_
        dsimp [epsT]
        rw [hEpsTEq k t htSeg htLt i.1 i.2]
        rfl
    have hLowNorm : cLow * xiNorm t ^ 2 ≤ Vseg k t := by
      rw [hVsegEq]
      dsimp only [xiNorm]; rw [trajectoryErrorNorm_def, stackedErrorNorm_sq]
      exact (hEquiv _ _ _).1
    have hTeleK := hTelescope k t htSeg
    have hChiSumLe :
        (∑ j : Fin F, if σ.tStar j ≤ t then
          χ (Real.sqrt (∑ i : segSurvivorSet P.N F σ.tStar σ.iStar j.succ, (bf j i.1) ^ 2)) *
            Real.exp (-alphaMin * (t - σ.tStar j)) else 0) ≤
        ∑ j : Fin F, if σ.tStar j ≤ t then
          (chiMax + 1) * Real.exp (-alphaMin * (t - σ.tStar j)) else 0 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs
      · exact mul_le_mul_of_nonneg_right (by linarith [hChiJumpLe j]) (Real.exp_pos _).le
      · exact le_rfl
    have hVLe : Vseg k t ≤
        (cHigh * xiNorm tPickup ^ 2) * Real.exp (-alphaMin * (t - tPickup)) + c0 / alphaMin +
        ∑ j : Fin F, if σ.tStar j ≤ t then
          (chiMax + 1) * Real.exp (-alphaMin * (t - σ.tStar j)) else 0 := by
      have h1 := mul_le_mul_of_nonneg_right hV0Pickup (Real.exp_pos (-alphaMin * (t - tPickup))).le
      linarith
    have hDivLow : xiNorm t ^ 2 ≤
        (cHigh / cLow) * xiNorm tPickup ^ 2 * Real.exp (-alphaMin * (t - tPickup)) +
        (CW / (cLow * alphaMin)) * wBound ^ 2 + (CQ / (cLow * alphaMin)) * qBound ^ 2 +
        (CEta / (cLow * alphaMin)) * eta ^ 2 + (CFloor / (cLow * alphaMin)) * kFloor ^ 2 +
        ∑ j : Fin F, if σ.tStar j ≤ t then
          ((chiMax + 1) / cLow) * Real.exp (-alphaMin * (t - σ.tStar j)) else 0 := by
      have hDiv := div_le_div_of_nonneg_right hVLe hcLowPos.le
      have hLHS : xiNorm t ^ 2 ≤ Vseg k t / cLow :=
        (le_div_iff₀ hcLowPos).mpr (by rw [mul_comm]; exact hLowNorm)
      have hSumDiv :
           (∑ j : Fin F, if σ.tStar j ≤ t then
            (chiMax + 1) * Real.exp (-alphaMin * (t - σ.tStar j)) else 0) / cLow =
          ∑ j : Fin F, if σ.tStar j ≤ t then
            ((chiMax + 1) / cLow) * Real.exp (-alphaMin * (t - σ.tStar j)) else 0 := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring
      have hC0Div : (c0 / alphaMin) / cLow =
          (CW / (cLow * alphaMin)) * wBound ^ 2 + (CQ / (cLow * alphaMin)) * qBound ^ 2 +
          (CEta / (cLow * alphaMin)) * eta ^ 2 + (CFloor / (cLow * alphaMin)) * kFloor ^ 2 := by
        dsimp only [c0]; ring
      have hInitDiv :
          (cHigh * xiNorm tPickup ^ 2) * Real.exp (-alphaMin * (t - tPickup)) / cLow =
          (cHigh / cLow) * xiNorm tPickup ^ 2 * Real.exp (-alphaMin * (t - tPickup)) := by ring
      rw [add_div, add_div, hSumDiv, hC0Div, hInitDiv] at hDiv
      exact hLHS.trans (hDiv.trans_eq (by ring))
    have hExpHalf : ∀ s : ℝ, Real.exp (-alphaMin * s) = Real.exp (-lam * s) ^ 2 := fun s ↦ by
      rw [← Real.exp_nat_mul]; congr 1; dsimp [lam]; ring
    let A1 := β (xiNorm tPickup) (t - tPickup)
    let A2 := γW wBound
    let A3 := γQ qBound
    let A4 := γEta eta
    let g : Fin F → ℝ := fun j ↦
      if σ.tStar j ≤ t then Γf * Real.exp (-lam * (t - σ.tStar j)) else 0
    have hA1 : 0 ≤ A1 := mul_nonneg (mul_nonneg hGainKL.le (stackedErrorNorm_nonneg _ _ _))
      (Real.exp_pos _).le
    have hA2 : 0 ≤ A2 := mul_nonneg (Real.sqrt_nonneg _) hwBound
    have hA3 : 0 ≤ A3 := mul_nonneg (Real.sqrt_nonneg _) hqBound
    have hA4 : 0 ≤ A4 := mul_nonneg (Real.sqrt_nonneg _) hEta0
    have hgNn : ∀ j ∈ (Finset.univ : Finset (Fin F)), 0 ≤ g j := fun j _ ↦ by
      by_cases hj : σ.tStar j ≤ t
      · simp only [g, hj, ↓reduceIte]
        exact mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
      · simp [g, hj]
    have hRatioNn : 0 ≤ cHigh / cLow :=
      div_nonneg (hcLowPos.trans_le hcLowLeHigh).le hcLowPos.le
    have hCWDivNn : 0 ≤ CW / (cLow * alphaMin) :=
      div_nonneg hCWPos.le (mul_pos hcLowPos hAlpha).le
    have hCQDivNn : 0 ≤ CQ / (cLow * alphaMin) :=
      div_nonneg hCQPos.le (mul_pos hcLowPos hAlpha).le
    have hCEtaDivNn : 0 ≤ CEta / (cLow * alphaMin) :=
      div_nonneg hCEtaPos.le (mul_pos hcLowPos hAlpha).le
    have hCFloorDivNn : 0 ≤ CFloor / (cLow * alphaMin) :=
      div_nonneg hCFloorNn (mul_pos hcLowPos hAlpha).le
    have hChiDivNn : 0 ≤ (chiMax + 1) / cLow :=
      div_nonneg (by linarith) hcLowPos.le
    have hA1Sq : A1 ^ 2 =
        (cHigh / cLow) * xiNorm tPickup ^ 2 * Real.exp (-alphaMin * (t - tPickup)) := by
      dsimp only [A1, β, issKLKernel, gainKL, cHigh, cLow, lam]
      rw [expClassKL_def, mul_pow, mul_pow, Real.sq_sqrt hRatioNn, ← hExpHalf]
    have hA2Sq : A2 ^ 2 = (CW / (cLow * alphaMin)) * wBound ^ 2 := by
      dsimp [A2, γW, issLinearGain]; rw [mul_pow, Real.sq_sqrt hCWDivNn]
    have hA3Sq : A3 ^ 2 = (CQ / (cLow * alphaMin)) * qBound ^ 2 := by
      dsimp [A3, γQ, issLinearGain]; rw [mul_pow, Real.sq_sqrt hCQDivNn]
    have hA4Sq : A4 ^ 2 = (CEta / (cLow * alphaMin)) * eta ^ 2 := by
      dsimp [A4, γEta, issLinearGain]; rw [mul_pow, Real.sq_sqrt hCEtaDivNn]
    have hFloorSq : eFloor ^ 2 = (CFloor / (cLow * alphaMin)) * kFloor ^ 2 := by
      dsimp [eFloor, issLinearGain]; rw [mul_pow, Real.sq_sqrt hCFloorDivNn]
    have hgSq : (∑ j : Fin F, g j ^ 2) =
        ∑ j : Fin F, if σ.tStar j ≤ t then
          ((chiMax + 1) / cLow) * Real.exp (-alphaMin * (t - σ.tStar j)) else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : σ.tStar j ≤ t
      · simp only [g, hj, ↓reduceIte, Γf]
        rw [mul_pow, Real.sq_sqrt hChiDivNn, ← hExpHalf]
      · simp [g, hj]
    have hSumSqF : ∑ j : Fin F, g j ^ 2 ≤ (∑ j : Fin F, g j) ^ 2 :=
      sum_sq_le_sq_sum_of_nonneg Finset.univ g hgNn
    have hSumPos : 0 ≤ ∑ j : Fin F, g j := Finset.sum_nonneg hgNn
    have hXiSq : xiNorm t ^ 2 ≤
        A1 ^ 2 + A2 ^ 2 + A3 ^ 2 + A4 ^ 2 + eFloor ^ 2 + (∑ j : Fin F, g j) ^ 2 := by
      have hDivLow' : xiNorm t ^ 2 ≤
          A1 ^ 2 + A2 ^ 2 + A3 ^ 2 + A4 ^ 2 + eFloor ^ 2 + ∑ j : Fin F, g j ^ 2 := by
        rw [hA1Sq, hA2Sq, hA3Sq, hA4Sq, hFloorSq, hgSq]
        exact hDivLow
      linarith [hDivLow', hSumSqF]
    have hSqTot : xiNorm t ^ 2 ≤ (A1 + A2 + A3 + A4 + eFloor + ∑ j : Fin F, g j) ^ 2 :=
      hXiSq.trans (six_sum_sq_le hA1 hA2 hA3 hA4 heFloorNn hSumPos)
    have hTotNn : 0 ≤ A1 + A2 + A3 + A4 + eFloor + ∑ j : Fin F, g j := by linarith
    exact le_of_sq_le_sq hSqTot hTotNn
  let VStartMax := Vseg ⟨0, Nat.succ_pos F⟩ tPickup + c0 / alphaMin +
    cDwell / (1 - ρ) + chiMax + 1
  have hVStartMaxPos : 0 < VStartMax := by
    have h1 := hVsegNonneg ⟨0, Nat.succ_pos F⟩ tPickup
    have h2 : 0 < cDwell / (1 - ρ) := div_pos hcDwellPos (sub_pos.mpr hRhoLt1)
    have h3 : 0 ≤ c0 / alphaMin := div_nonneg hc0 hAlpha.le
    linarith
  let TOvershoot := Real.sqrt (2 * VStartMax / kappaV)
  let TFloor := Real.sqrt (2 * c0 / (kappaV * alphaMin))
  have hTensPart : 0 < TOvershoot ∧ 0 ≤ TFloor ∧
      ∀ t ∈ Set.Icc tPickup T,
        let tLast := lastFaultTime tPickup σ.tStar t
        ∀ i ∈ survivorSetAt P.N F σ.tStar σ.iStar t,
          |cableTension (Tvec i t) - Tqs i t| ≤
            TOvershoot * Real.exp (-lam * (t - tLast)) + TFloor := by
    refine ⟨Real.sqrt_pos.mpr (by positivity), Real.sqrt_nonneg _, fun t ht i hi ↦ ?_⟩
    set tLast := lastFaultTime tPickup σ.tStar t
    obtain ⟨k, htSeg, htLt, hSurvEq, hLastEq⟩ := exists_active_segment σ hHoriz0 hHorizPos ht
    have hSegStartLe : Vseg k (segLeft tPickup σ.tStar k) ≤ VStartMax := by
      rcases Nat.eq_zero_or_pos k.1 with hk0 | hkPos
      · have hkEq : k = ⟨0, Nat.succ_pos F⟩ := Fin.ext hk0
        rw [hkEq]
        have hL0 : segLeft tPickup σ.tStar ⟨0, Nat.succ_pos F⟩ = tPickup := rfl
        rw [hL0]
        have h2 : 0 ≤ cDwell / (1 - ρ) := (div_pos hcDwellPos (sub_pos.mpr hRhoLt1)).le
        have h3 : 0 ≤ c0 / alphaMin := div_nonneg hc0 hAlpha.le
        dsimp [VStartMax]
        linarith
      · let m : Fin F := ⟨k.1 - 1, by omega⟩
        have hkEq : k = m.succ := Fin.ext (by simp [m]; omega)
        rw [hkEq, segLeft_succ]
        have hJumpM := hJumpSeg m
        have hChiM := hChiJumpLe m
        have hVpreM : Vseg m.castSucc (σ.tStar m) ≤ Vpre 0 + cDwell / (1 - ρ) := by
          have h1 := hUnifVpre m.1 m.isLt; rw [hVpreEq m.1 m.isLt] at h1; exact h1
        have hFPos : 0 < F := Fin.pos m
        have hVpre0 : Vpre 0 ≤ Vseg ⟨0, Nat.succ_pos F⟩ tPickup + c0 / alphaMin := by
          rw [hVpreEq 0 hFPos]
          have hDec0 := affine_decay_on_Icc_of_le
            (segLeft_le_segRight σ hHoriz0 hHorizPos ⟨0, Nat.succ_pos F⟩)
            hAlpha (hVsegCont ⟨0, Nat.succ_pos F⟩)
            (fun s hs ↦ (hvSeg' ⟨0, Nat.succ_pos F⟩ s hs).1)
            (fun s hs ↦ (hvSeg' ⟨0, Nat.succ_pos F⟩ s hs).2)
            (σ.tStar ⟨0, hFPos⟩)
            ⟨by rw [segLeft_def]; simp [(hHorizPos hFPos).1.le],
              by rw [segRight_def]; simp [hFPos]⟩
          have hL0 : segLeft tPickup σ.tStar ⟨0, Nat.succ_pos F⟩ = tPickup := rfl
          rw [hL0] at hDec0
          have hDiffNn : 0 ≤ σ.tStar ⟨0, hFPos⟩ - tPickup := sub_nonneg.mpr (hHorizPos hFPos).1.le
          have hExpArg : -alphaMin * (σ.tStar ⟨0, hFPos⟩ - tPickup) ≤ 0 := by
            rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg hAlpha.le hDiffNn)
          have hExp1 : Real.exp (-alphaMin * (σ.tStar ⟨0, hFPos⟩ - tPickup)) ≤ 1 :=
            Real.exp_le_one_iff.mpr hExpArg
          have hTerm1 :
              Vseg ⟨0, Nat.succ_pos F⟩ tPickup *
                Real.exp (-alphaMin * (σ.tStar ⟨0, hFPos⟩ - tPickup)) ≤
              Vseg ⟨0, Nat.succ_pos F⟩ tPickup :=
            mul_le_of_le_one_right (hVsegNonneg ⟨0, Nat.succ_pos F⟩ tPickup) hExp1
          have hExp2 : (c0 / alphaMin) *
              (1 - Real.exp (-alphaMin * (σ.tStar ⟨0, hFPos⟩ - tPickup))) ≤ c0 / alphaMin :=
            mul_le_of_le_one_right (div_nonneg hc0 hAlpha.le)
              (sub_le_self 1 (Real.exp_pos _).le)
          exact hDec0.trans (add_le_add hTerm1 hExp2)
        have hV0Eq : Vseg ⟨0, Nat.succ_pos F⟩ tPickup = Vseg 0 tPickup := rfl
        rw [hV0Eq] at hVpre0
        have hStep1 : Vpre 0 + cDwell / (1 - ρ) ≤
            (Vseg 0 tPickup + c0 / alphaMin) + cDwell / (1 - ρ) :=
          add_le_add hVpre0 le_rfl
        have hStep2 : Vseg m.castSucc (σ.tStar m) ≤
            Vseg 0 tPickup + c0 / alphaMin + cDwell / (1 - ρ) := hVpreM.trans hStep1
        have hStep3 : Vseg m.succ (σ.tStar m) ≤
            Vseg 0 tPickup + c0 / alphaMin + cDwell / (1 - ρ) + chiMax :=
          hJumpM.trans (add_le_add hStep2 hChiM)
        exact hStep3.trans (le_add_of_nonneg_right zero_le_one)
    have hDecK := affine_decay_on_Icc_of_le
      (segLeft_le_segRight σ hHoriz0 hHorizPos k) hAlpha (hVsegCont k)
      (fun s hs ↦ (hvSeg' k s hs).1) (fun s hs ↦ (hvSeg' k s hs).2) t htSeg
    have hVsegBound : Vseg k t ≤
        VStartMax * Real.exp (-alphaMin * (t - tLast)) + c0 / alphaMin := by
      have h1 : Vseg k (segLeft tPickup σ.tStar k) *
          Real.exp (-alphaMin * (t - segLeft tPickup σ.tStar k)) ≤
          VStartMax * Real.exp (-alphaMin * (t - tLast)) := by
        change Vseg k (segLeft tPickup σ.tStar k) *
            Real.exp (-alphaMin * (t - segLeft tPickup σ.tStar k)) ≤
          VStartMax * Real.exp (-alphaMin * (t - lastFaultTime tPickup σ.tStar t))
        rw [hLastEq]
        exact mul_le_mul_of_nonneg_right hSegStartLe (Real.exp_pos _).le
      have h2 : (c0 / alphaMin) *
          (1 - Real.exp (-alphaMin * (t - segLeft tPickup σ.tStar k))) ≤ c0 / alphaMin :=
        mul_le_of_le_one_right (div_nonneg hc0 hAlpha.le)
          (sub_le_self 1 (Real.exp_pos _).le)
      exact hDecK.trans (add_le_add h1 h2)
    have hik : i ∈ segSurvivorSet P.N F σ.tStar σ.iStar k := by simpa [hSurvEq] using hi
    have hTensSingle : (kappaV / 2) * (epsT_seg k i t) ^ 2 ≤ Vseg k t := by
      let S := segSurvivorSet P.N F σ.tStar σ.iStar k
      have hTrackNn : 0 ≤ generalTrackingLyapunov PZ PXY wZ wXY
          (fun j : S ↦ fun m ↦ ep j.1 t m) (fun j : S ↦ fun m ↦ ev j.1 t m) := by
        rw [generalTrackingLyapunov_def]
        refine Finset.sum_nonneg fun j _ ↦ ?_
        exact add_nonneg
          (mul_nonneg hwZ.le (channel_lyapunov_nonneg haZ hdetZ _ _))
          (mul_nonneg hwXY.le
            (add_nonneg (channel_lyapunov_nonneg haXY hdetXY _ _)
              (channel_lyapunov_nonneg haXY hdetXY _ _)))
      have hSingle : (epsT_seg k i t) ^ 2 ≤ ∑ j : S, (epsT_seg k j.1 t) ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (epsT_seg k j.1 t))
          (Finset.mem_univ (⟨i, hik⟩ : S))
      have hMul := mul_le_mul_of_nonneg_left hSingle (by positivity : 0 ≤ kappaV / 2)
      change _ ≤ generalTrackingLyapunov PZ PXY wZ wXY _ _ + (kappaV / 2) * ∑ j : S, _
      exact hMul.trans (le_add_of_nonneg_left hTrackNn)
    rw [hEpsTEq k t htSeg htLt i hik] at hTensSingle
    have hSqLe : (cableTension (Tvec i t) - Tqs i t) ^ 2 ≤
        (TOvershoot * Real.exp (-lam * (t - tLast)) + TFloor) ^ 2 := by
      have h1 : (cableTension (Tvec i t) - Tqs i t) ^ 2 ≤ (2 / kappaV) * Vseg k t := by
        have hMul := mul_le_mul_of_nonneg_left hTensSingle (div_nonneg zero_le_two hKappa.le)
        refine hMul.trans_eq' ?_
        have hK0 : kappaV ≠ 0 := hKappa.ne'
        field_simp [hK0]
      have h2 : (2 / kappaV) * Vseg k t ≤
          (2 * VStartMax / kappaV) * Real.exp (-alphaMin * (t - tLast)) +
            2 * c0 / (kappaV * alphaMin) := by
        have hMul := mul_le_mul_of_nonneg_left hVsegBound (div_nonneg zero_le_two hKappa.le)
        refine hMul.trans_eq ?_
        have hK0 : kappaV ≠ 0 := hKappa.ne'
        have hA0 : alphaMin ≠ 0 := hAlpha.ne'
        field_simp [hK0, hA0]
      have hExpHalf : Real.exp (-alphaMin * (t - tLast)) = Real.exp (-lam * (t - tLast)) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; dsimp [lam]; ring
      let B1 := TOvershoot * Real.exp (-lam * (t - tLast))
      have hA : 0 ≤ B1 := mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
      have hB : 0 ≤ TFloor := Real.sqrt_nonneg _
      have hASq : B1 ^ 2 = (2 * VStartMax / kappaV) * Real.exp (-alphaMin * (t - tLast)) := by
        dsimp [B1, TOvershoot]
        rw [mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two hVStartMaxPos.le) hKappa.le),
          ← hExpHalf]
      have hBSq : TFloor ^ 2 = 2 * c0 / (kappaV * alphaMin) :=
        Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two hc0) (mul_pos hKappa hAlpha).le)
      have hSum2 : (cableTension (Tvec i t) - Tqs i t) ^ 2 ≤ B1 ^ 2 + TFloor ^ 2 := by
        rw [hASq, hBSq]; exact h1.trans h2
      exact hSum2.trans (two_sum_sq_le hA hB)
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_iff.mpr ⟨add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
      (Real.sqrt_nonneg _), hSqLe⟩
  exact ⟨Γf, cDwell, TOvershoot, TFloor, rfl,
    hISSPart, ⟨⟨hRhoPos, hRhoLt1⟩, hcDwellPos, hCycle, hUnifVpre⟩, hTensPart⟩

/-- **Theorem 2 (Hybrid practical-ISS with explicit recovery envelope)**: under hypotheses H1--H3,
cable-tilt ceiling `|θ_i(t)| ≤ θ_{c,max}`, practical floor `cFloor ≥ 0` (absorbing reference
acceleration, slot-shift rate, and cable tilt), any admissible fault schedule `σ` with per-fault
actuator margin `m_L g / (N - k) ≤ κ_act f_max`, and admissible disturbances
`‖w_i(t)‖, ‖w_L(t)‖ ≤ wBound ≤ W_max`, the stacked error norm `‖ξ(t)‖` satisfies the explicit
hybrid practical-ISS envelope with rate `λ = modalDecayRate 30 15 / 2` and explicit trajectory-
and horizon-independent gains `(β, γW, γQ, γEta, eFloor)`, the pre-fault composite Lyapunov
sequence satisfies `Vpre (k + 1) ≤ ρ Vpre k + c` with `ρ = dwellContraction α_min τ_pend`, and
each surviving cable tension tracks `T_i^qs(t)` within an exponentially decaying overshoot plus
disturbance floor. -/
theorem hybridPracticalISS_theorem
    (P : TransportPlant) {F : ℕ} (σ : FaultSchedule P.N F P.L P.g)
    {tPickup T : ℝ} (htPickup : 0 ≤ tPickup) (hHoriz0 : F = 0 → tPickup ≤ T)
    (hHorizPos : ∀ h : 0 < F, tPickup < σ.tStar ⟨0, h⟩ ∧
      σ.tStar ⟨F - 1, Nat.sub_lt h Nat.one_pos⟩ ≤ T)
    {tauSlackMax etaMax : ℝ} (hH1 : SlackExcursionBudget tauSlackMax etaMax)
    {alpha : Type*} (activeSet : ℝ → alpha)
    (hH3 : ActiveRegimeQP activeSet (missionSchedule tPickup T σ.tStar) (F + 2))
    (theta : Fin P.N → ℝ → ℝ) {thetaCMax : ℝ}
    (hThetaMax : thetaCMax ∈ Set.Ioo (0 : ℝ) (Real.pi / 2))
    (hMargin : ∀ k : ℕ, k < F → HasActuatorMargin P.mPayload P.g P.kappaAct P.fMax P.N (k + 1))
    (wDrone : Fin P.N → ℝ → EuclideanSpace ℝ (Fin 3)) (wPayload : ℝ → EuclideanSpace ℝ (Fin 3))
    {wBound qBound eta : ℝ} (hwBound : 0 ≤ wBound ∧ wBound ≤ P.wMax) (hqBound : 0 ≤ qBound)
    (ell : Fin P.N → ℝ → ℝ)
    (hSlackDom : ∀ i : Fin P.N, (ell i, eta) ∈ SlackExcursionDomain P.L tauSlackMax etaMax)
    (hDist : IsAdmissibleDisturbance wBound wDrone wPayload)
    (hTilt : ∀ i t, t ∈ Set.Icc tPickup T → |theta i t| ≤ thetaCMax)
    {alphaT wZ wXY kappaV cW cQ cEta cTilt cFloor cRedist : ℝ}
    (hAT : modalDecayRate 30 15 ≤ alphaT)
    (hwZ : 0 < wZ) (hwXY : 0 < wXY) (hKappa : 0 < kappaV)
    (hcW : 0 ≤ cW) (hcTilt : 0 ≤ cTilt) (hcFloor : 0 ≤ cFloor)
    (hcRedist : 0 ≤ cRedist)
    (ep ev : Fin P.N → ℝ → EuclideanSpace ℝ (Fin 3))
    (Tvec : Fin P.N → ℝ → EuclideanSpace ℝ (Fin 3)) (Tqs : Fin P.N → ℝ → ℝ)
    {kEff : ℝ} (hkEff : 0 ≤ kEff)
    (hTqs : ∀ i t, t ∈ Set.Icc tPickup T → Tqs i t = quasiStaticTension kEff (ell i t) P.L)
    (epsT_seg : Fin (F + 1) → Fin P.N → ℝ → ℝ)
    (sDotX sDotY dZ dX dY dT : Fin (F + 1) → Fin P.N → ℝ → ℝ)
    (bf : Fin F → Fin P.N → ℝ)
    (hEpCont : ∀ i, ContinuousOn (ep i) (Set.Icc tPickup T))
    (hEvCont : ∀ i, ContinuousOn (ev i) (Set.Icc tPickup T))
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
    (hClosedLoopODE : ∀ (k : Fin (F + 1)) (reg : alpha),
      (∀ t ∈ Set.Ioo (segLeft tPickup σ.tStar k) (segRight T σ.tStar k), activeSet t = reg) →
      ∀ t ∈ Set.Ioo (segLeft tPickup σ.tStar k) (segRight T σ.tStar k),
      ∀ i ∈ segSurvivorSet P.N F σ.tStar σ.iStar k,
        HasDerivAt (fun s ↦ ![ep i s 2, ev i s 2])
          (companionMatrix2 100 24 *ᵥ ![ep i t 2, ev i t 2] + ![0, dZ k i t]) t ∧
        HasDerivAt (fun s ↦ ![ep i s 0, ev i s 0])
          (companionMatrix2 30 15 *ᵥ ![ep i t 0, ev i t 0] + ![sDotX k i t, dX k i t]) t ∧
        HasDerivAt (fun s ↦ ![ep i s 1, ev i s 1])
          (companionMatrix2 30 15 *ᵥ ![ep i t 1, ev i t 1] + ![sDotY k i t, dY k i t]) t ∧
        HasDerivAt (fun s ↦ epsT_seg k i s) (-alphaT * epsT_seg k i t + dT k i t) t ∧
        |sDotX k i t| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qBound + cEta * eta + cFloor ∧
        |sDotY k i t| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qBound + cEta * eta + cFloor ∧
        |dZ k i t| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qBound + cEta * eta + cFloor +
          cTilt * (cableTension (Tvec i t) * (1 - Real.cos (theta i t))) ∧
        |dX k i t| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qBound + cEta * eta + cFloor ∧
        |dY k i t| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qBound + cEta * eta + cFloor ∧
        |dT k i t| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qBound + cEta * eta + cFloor) :
    let alphaMin := modalDecayRate 30 15
    let epsT : Fin P.N → ℝ → ℝ := fun i t ↦ cableTension (Tvec i t) - Tqs i t
    let xiNorm : ℝ → ℝ := trajectoryErrorNorm P.N F σ.tStar σ.iStar ep ev epsT
    let Vpre : ℕ → ℝ :=
      preFaultCompositeLyapunov P.N F σ.tStar σ.iStar
        (modalLyapunovP 100 24) (modalLyapunovP 30 15) wZ wXY kappaV ep ev epsT_seg
    let ρ := dwellContraction alphaMin (pendulumPeriod P.L P.g)
    let lam := alphaMin / 2
    let aZ := (24 : ℝ) ^ 2 - 2 * 100
    let bZ := (24 : ℝ)
    let dZMat := (2 : ℝ)
    let aXY := (15 : ℝ) ^ 2 - 2 * 30
    let bXY := (15 : ℝ)
    let dXYMat := (2 : ℝ)
    let gZ := 1 / modalDecayRate 100 24
    let gXY := (15 ^ 2 + 2) / modalDecayRate 30 15
    let cLow := issLowCoeff wZ aZ bZ dZMat wXY aXY bXY dXYMat kappaV
    let cCommon := issCommonGain wZ gZ wXY gXY kappaV alphaMin
    let β := issKLKernel wZ aZ bZ dZMat wXY aXY bXY dXYMat kappaV alphaMin
    let γW : ℝ → ℝ := issLinearGain (issWeightConst P.N cCommon (2 * cW) 1) cLow alphaMin
    let γQ : ℝ → ℝ := issLinearGain (issWeightConst P.N cCommon cQ 1) cLow alphaMin
    let γEta : ℝ → ℝ := issLinearGain (issWeightConst P.N cCommon cEta 1) cLow alphaMin
    let kFloor := cFloor + cTilt * P.fMax * (1 - Real.cos thetaCMax)
    let eFloor : ℝ := issLinearGain (issWeightConst P.N cCommon 1 0) cLow alphaMin kFloor
    IsAdmissibleDisturbance P.wMax wDrone wPayload ∧
    eta ≤ 0.025 ∧
    (∀ i t, t ∈ Set.Icc tPickup T → 0 ≤ Tqs i t) ∧
    ∃ (Γf cDwell TOvershoot TFloor : ℝ),
      IsHybridPracticalISSConclusion P.N F σ.tStar σ.iStar tPickup T wBound qBound eta lam ρ
        xiNorm Vpre Tvec Tqs β γW γQ γEta eFloor Γf cDwell TOvershoot TFloor := by
  intro alphaMin epsT xiNorm Vpre ρ lam aZ bZ dZMat aXY bXY dXYMat gZ gXY cLow cCommon β
    γW γQ γEta kFloor eFloor
  have hi0 : Fin P.N := ⟨0, by have := P.hN; omega⟩
  have hEtaDom := mem_slackExcursionDomain_iff.mp (hSlackDom hi0)
  have hEta0 : 0 ≤ eta := hEtaDom.2.2.1
  have hEtaMax : eta ≤ 0.025 := hEtaDom.2.2.2.1.trans (slackExcursionBudget_iff.mp hH1).2.2.2
  have hAdmissP : IsAdmissibleDisturbance P.wMax wDrone wPayload :=
    (isAdmissibleDisturbance_iff).mpr
      ⟨fun i t ↦ (hDist.1 i t).trans hwBound.2, fun t ↦ (hDist.2 t).trans hwBound.2⟩
  have hAlphaXYPos : 0 < modalDecayRate 30 15 :=
    (modalLyapunovP_posDef_and_rate_pos (kp := 30) (kd := 15)
      (by norm_num) (by norm_num) (by norm_num)).2.2
  have hAlphaOrd : modalDecayRate 30 15 ≤ modalDecayRate 100 24 :=
    canonical_spectral_rates_ordering_and_approx.1.le
  have hAlphaZPos : 0 < modalDecayRate 100 24 :=
    (modalLyapunovP_posDef_and_rate_pos (kp := 100) (kd := 24)
      (by norm_num) (by norm_num) (by norm_num)).2.2
  have hChan :
      (∀ {ζ : ℝ → Fin 2 → ℝ} {d : ℝ → ℝ} {t v' : ℝ},
        HasDerivAt ζ (companionMatrix2 100 24 *ᵥ ζ t + ![0, d t]) t →
        HasDerivAt
          (fun s ↦ droneChannelLyapunov (symmMatrix2 (24 ^ 2 - 2 * 100) 24 2) (ζ s 0) (ζ s 1))
          v' t →
        v' ≤ -modalDecayRate 30 15 *
          droneChannelLyapunov (symmMatrix2 (24 ^ 2 - 2 * 100) 24 2) (ζ t 0) (ζ t 1) +
          (1 / modalDecayRate 100 24) * |d t| ^ 2) ∧
      (∀ {ζ : ℝ → Fin 2 → ℝ} {d0 d1 : ℝ → ℝ} {t v' : ℝ},
        HasDerivAt ζ (companionMatrix2 30 15 *ᵥ ζ t + ![d0 t, d1 t]) t →
        HasDerivAt
          (fun s ↦ droneChannelLyapunov (symmMatrix2 (15 ^ 2 - 2 * 30) 15 2) (ζ s 0) (ζ s 1))
          v' t →
        v' ≤ -modalDecayRate 30 15 *
          droneChannelLyapunov (symmMatrix2 (15 ^ 2 - 2 * 30) 15 2) (ζ t 0) (ζ t 1) +
          ((15 ^ 2 + 2) / modalDecayRate 30 15) * (|d0 t| ^ 2 + |d1 t| ^ 2)) := by
    refine ⟨fun {ζ d t v'} hζ hV ↦ ?_, fun {ζ d0 d1 t v'} hζ hV ↦
      modal_channel_iss_2d_aux (kp := 30) (kd := 15) (by norm_num) (by norm_num) (by norm_num)
        hζ hV⟩
    have hM := modal_channel_iss_aux (kp := 100) (kd := 24)
      (by norm_num) (by norm_num) (by norm_num) hζ hV
    have hVnn : 0 ≤ droneChannelLyapunov (modalLyapunovP 100 24) (ζ t 0) (ζ t 1) :=
      channel_lyapunov_nonneg (a := 24 ^ 2 - 2 * 100) (b := 24) (d := 2)
        (by norm_num) (by norm_num) (ζ t 0) (ζ t 1)
    have hRateMul : -modalDecayRate 100 24 *
          droneChannelLyapunov (symmMatrix2 (24 ^ 2 - 2 * 100) 24 2) (ζ t 0) (ζ t 1) ≤
        -modalDecayRate 30 15 *
          droneChannelLyapunov (symmMatrix2 (24 ^ 2 - 2 * 100) 24 2) (ζ t 0) (ζ t 1) :=
      mul_le_mul_of_nonneg_right (neg_le_neg hAlphaOrd) hVnn
    exact hM.trans (add_le_add hRateMul le_rfl)
  obtain ⟨Γf, cDwell, TOvershoot, TFloor, _, hGen⟩ := hybridPracticalISS_general P σ htPickup
    hHoriz0 hHorizPos activeSet hH3 theta hThetaMax hMargin wDrone wPayload hwBound.1 hqBound hEta0
    hDist hTilt (kpZ := 100) (kdZ := 24) (kpXY := 30) (kdXY := 15)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hAlphaXYPos hAT hwZ hwXY hKappa
    hcW hcTilt hcFloor hcRedist (one_div_pos.mpr hAlphaZPos) (div_pos (by norm_num) hAlphaXYPos)
    hChan ep ev Tvec Tqs epsT_seg sDotX sDotY dZ dX dY dT bf
    hEpCont hEvCont hTvecBound hEpsTCont hEpsTEq hEpsTJump hBfBound hClosedLoopODE
  have hTqsNn : ∀ i t, t ∈ Set.Icc tPickup T → 0 ≤ Tqs i t := fun i t ht ↦ by
    rw [hTqs i t ht]
    exact quasiStaticTension_nonneg hkEff _ _
  refine ⟨hAdmissP, hEtaMax, hTqsNn, Γf, cDwell, TOvershoot, TFloor, ?_⟩
  simpa only [← modalLyapunovP_def] using hGen

/-- Companion-matrix Hybrid Practical-ISS theorem using `compositeLyapunov` with
`trackingLyapunov` (`altitudeLyapunovP` and `horizontalLyapunovP`) and verified decay rate
`α_min = (1 - ε) / lyapunovMaxEig2 100 24` (`ε ∈ Set.Ioo 0 1`). -/
theorem hybridPracticalISS_companion_theorem
    (P : TransportPlant) {F : ℕ} (σ : FaultSchedule P.N F P.L P.g)
    {tPickup T ε : ℝ} (htPickup : 0 ≤ tPickup) (hHoriz0 : F = 0 → tPickup ≤ T)
    (hHorizPos : ∀ h : 0 < F, tPickup < σ.tStar ⟨0, h⟩ ∧
      σ.tStar ⟨F - 1, Nat.sub_lt h Nat.one_pos⟩ ≤ T)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {tauSlackMax etaMax : ℝ} (hH1 : SlackExcursionBudget tauSlackMax etaMax)
    {alpha : Type*} (activeSet : ℝ → alpha)
    (hH3 : ActiveRegimeQP activeSet (missionSchedule tPickup T σ.tStar) (F + 2))
    (theta : Fin P.N → ℝ → ℝ) {thetaCMax : ℝ}
    (hThetaMax : thetaCMax ∈ Set.Ioo (0 : ℝ) (Real.pi / 2))
    (hMargin : ∀ k : ℕ, k < F → HasActuatorMargin P.mPayload P.g P.kappaAct P.fMax P.N (k + 1))
    (wDrone : Fin P.N → ℝ → EuclideanSpace ℝ (Fin 3)) (wPayload : ℝ → EuclideanSpace ℝ (Fin 3))
    {wBound qBound eta : ℝ} (hwBound : 0 ≤ wBound ∧ wBound ≤ P.wMax) (hqBound : 0 ≤ qBound)
    (ell : Fin P.N → ℝ → ℝ)
    (hSlackDom : ∀ i : Fin P.N, (ell i, eta) ∈ SlackExcursionDomain P.L tauSlackMax etaMax)
    (hDist : IsAdmissibleDisturbance wBound wDrone wPayload)
    (hTilt : ∀ i t, t ∈ Set.Icc tPickup T → |theta i t| ≤ thetaCMax)
    {alphaT wZ wXY kappaV cW cQ cEta cTilt cFloor cRedist : ℝ}
    (hAT : (1 - ε) / lyapunovMaxEig2 100 24 ≤ alphaT)
    (hwZ : 0 < wZ) (hwXY : 0 < wXY) (hKappa : 0 < kappaV)
    (hcW : 0 ≤ cW) (hcTilt : 0 ≤ cTilt) (hcFloor : 0 ≤ cFloor)
    (hcRedist : 0 ≤ cRedist)
    (ep ev : Fin P.N → ℝ → EuclideanSpace ℝ (Fin 3))
    (Tvec : Fin P.N → ℝ → EuclideanSpace ℝ (Fin 3)) (Tqs : Fin P.N → ℝ → ℝ)
    {kEff : ℝ} (hkEff : 0 ≤ kEff)
    (hTqs : ∀ i t, t ∈ Set.Icc tPickup T → Tqs i t = quasiStaticTension kEff (ell i t) P.L)
    (epsT_seg : Fin (F + 1) → Fin P.N → ℝ → ℝ)
    (sDotX sDotY dZ dX dY dT : Fin (F + 1) → Fin P.N → ℝ → ℝ)
    (bf : Fin F → Fin P.N → ℝ)
    (hEpCont : ∀ i, ContinuousOn (ep i) (Set.Icc tPickup T))
    (hEvCont : ∀ i, ContinuousOn (ev i) (Set.Icc tPickup T))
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
    (hClosedLoopODE : ∀ (k : Fin (F + 1)) (reg : alpha),
      (∀ t ∈ Set.Ioo (segLeft tPickup σ.tStar k) (segRight T σ.tStar k), activeSet t = reg) →
      ∀ t ∈ Set.Ioo (segLeft tPickup σ.tStar k) (segRight T σ.tStar k),
      ∀ i ∈ segSurvivorSet P.N F σ.tStar σ.iStar k,
        HasDerivAt (fun s ↦ ![ep i s 2, ev i s 2])
          (companionMatrix2 100 24 *ᵥ ![ep i t 2, ev i t 2] + ![0, dZ k i t]) t ∧
        HasDerivAt (fun s ↦ ![ep i s 0, ev i s 0])
          (companionMatrix2 30 15 *ᵥ ![ep i t 0, ev i t 0] + ![sDotX k i t, dX k i t]) t ∧
        HasDerivAt (fun s ↦ ![ep i s 1, ev i s 1])
          (companionMatrix2 30 15 *ᵥ ![ep i t 1, ev i t 1] + ![sDotY k i t, dY k i t]) t ∧
        HasDerivAt (fun s ↦ epsT_seg k i s) (-alphaT * epsT_seg k i t + dT k i t) t ∧
        |sDotX k i t| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qBound + cEta * eta + cFloor ∧
        |sDotY k i t| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qBound + cEta * eta + cFloor ∧
        |dZ k i t| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qBound + cEta * eta + cFloor +
          cTilt * (cableTension (Tvec i t) * (1 - Real.cos (theta i t))) ∧
        |dX k i t| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qBound + cEta * eta + cFloor ∧
        |dY k i t| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qBound + cEta * eta + cFloor ∧
        |dT k i t| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qBound + cEta * eta + cFloor) :
    let alphaMin := (1 - ε) / lyapunovMaxEig2 100 24
    let epsT : Fin P.N → ℝ → ℝ := fun i t ↦ cableTension (Tvec i t) - Tqs i t
    let xiNorm : ℝ → ℝ := trajectoryErrorNorm P.N F σ.tStar σ.iStar ep ev epsT
    let Vpre : ℕ → ℝ :=
      preFaultCompositeLyapunov P.N F σ.tStar σ.iStar
        altitudeLyapunovP horizontalLyapunovP wZ wXY kappaV ep ev epsT_seg
    let ρ := dwellContraction alphaMin (pendulumPeriod P.L P.g)
    let lam := alphaMin / 2
    let PZ := lyapunovMatrix2 100 24
    let PXY := lyapunovMatrix2 30 15
    let aZ := (24 ^ 2 + 100 * (100 + 1)) / (2 * 100 * 24 : ℝ)
    let bZ := (1 / (2 * 100 : ℝ))
    let dZMat := ((100 + 1) / (2 * 100 * 24 : ℝ))
    let aXY := (15 ^ 2 + 30 * (30 + 1)) / (2 * 30 * 15 : ℝ)
    let bXY := (1 / (2 * 30 : ℝ))
    let dXYMat := ((30 + 1) / (2 * 30 * 15 : ℝ))
    let gZ := (PZ 0 1 ^ 2 + PZ 1 1 ^ 2) / (2 * ε)
    let gXY := (PXY 0 0 ^ 2 + 2 * PXY 0 1 ^ 2 + PXY 1 1 ^ 2) / ε
    let cLow := issLowCoeff wZ aZ bZ dZMat wXY aXY bXY dXYMat kappaV
    let cCommon := issCommonGain wZ gZ wXY gXY kappaV alphaMin
    let γW : ℝ → ℝ := issLinearGain (issWeightConst P.N cCommon (2 * cW) 1) cLow alphaMin
    let γQ : ℝ → ℝ := issLinearGain (issWeightConst P.N cCommon cQ 1) cLow alphaMin
    let γEta : ℝ → ℝ := issLinearGain (issWeightConst P.N cCommon cEta 1) cLow alphaMin
    let eFloor : ℝ := issLinearGain (issWeightConst P.N cCommon 1 0) cLow alphaMin
      (cFloor + cTilt * P.fMax * (1 - Real.cos thetaCMax))
    let β := issKLKernel wZ aZ bZ dZMat wXY aXY bXY dXYMat kappaV alphaMin
    IsAdmissibleDisturbance P.wMax wDrone wPayload ∧
    eta ≤ 0.025 ∧
    (∀ i t, t ∈ Set.Icc tPickup T → 0 ≤ Tqs i t) ∧
    ∃ (Γf cDwell TOvershoot TFloor : ℝ),
      IsHybridPracticalISSConclusion P.N F σ.tStar σ.iStar tPickup T wBound qBound eta lam ρ
        xiNorm Vpre Tvec Tqs β γW γQ γEta eFloor Γf cDwell TOvershoot TFloor := by
  intro alphaMin epsT xiNorm Vpre ρ lam PZ PXY aZ bZ dZMat aXY bXY dXYMat gZ gXY cLow cCommon
    γW γQ γEta eFloor β
  have hi0 : Fin P.N := ⟨0, by have := P.hN; omega⟩
  have hEtaDom := mem_slackExcursionDomain_iff.mp (hSlackDom hi0)
  have hEta0 : 0 ≤ eta := hEtaDom.2.2.1
  have hEtaMax : eta ≤ 0.025 := hEtaDom.2.2.2.1.trans (slackExcursionBudget_iff.mp hH1).2.2.2
  have hAdmissP : IsAdmissibleDisturbance P.wMax wDrone wPayload :=
    (isAdmissibleDisturbance_iff).mpr
      ⟨fun i t ↦ (hDist.1 i t).trans hwBound.2, fun t ↦ (hDist.2 t).trans hwBound.2⟩
  obtain ⟨hLamZPos, _⟩ :=
    lyapunovMaxEig2_pos_and_lt_trace (kp := 100) (kd := 24) (by norm_num) (by norm_num)
  obtain ⟨hLamXYPos, hTrXY⟩ :=
    lyapunovMaxEig2_pos_and_lt_trace (kp := 30) (kd := 15) (by norm_num) (by norm_num)
  have hOneSub : 0 < 1 - ε := sub_pos.mpr hε.2
  have hAlphaMinPos : 0 < (1 - ε) / lyapunovMaxEig2 100 24 := div_pos hOneSub hLamZPos
  have hLamOrder : lyapunovMaxEig2 30 15 ≤ lyapunovMaxEig2 100 24 := by
    have hTrXYVal : (lyapunovMatrix2 30 15).trace = 593 / 450 := by
      norm_num [Matrix.trace, Fin.sum_univ_two]
    have hZ00 : lyapunovMatrix2 100 24 0 0 = 2669 / 1200 := by
      rw [lyapunovMatrix2_apply_00]; norm_num
    have hZ11 : lyapunovMatrix2 100 24 1 1 = 101 / 4800 := by
      rw [lyapunovMatrix2_apply_11]; norm_num
    have hZDiffNn : 0 ≤ lyapunovMatrix2 100 24 0 0 - lyapunovMatrix2 100 24 1 1 := by
      rw [hZ00, hZ11]; norm_num
    have hSqrtGe : lyapunovMatrix2 100 24 0 0 - lyapunovMatrix2 100 24 1 1 ≤
        Real.sqrt (((lyapunovMatrix2 100 24 0 0) - lyapunovMatrix2 100 24 1 1) ^ 2 +
          4 * lyapunovMatrix2 100 24 0 1 ^ 2) :=
      calc lyapunovMatrix2 100 24 0 0 - lyapunovMatrix2 100 24 1 1
          = Real.sqrt ((lyapunovMatrix2 100 24 0 0 - lyapunovMatrix2 100 24 1 1) ^ 2) :=
            (Real.sqrt_sq hZDiffNn).symm
        _ ≤ _ := Real.sqrt_le_sqrt (by linarith [sq_nonneg (lyapunovMatrix2 100 24 0 1)])
    have hGeZ00 : lyapunovMatrix2 100 24 0 0 ≤ lyapunovMaxEig2 100 24 := by
      rw [lyapunovMaxEig2_def]
      dsimp only
      linarith [hSqrtGe]
    linarith [hTrXY, hTrXYVal, hZ00, hGeZ00]
  have hRateLe : (1 - ε) / lyapunovMaxEig2 100 24 ≤ (1 - ε) / lyapunovMaxEig2 30 15 :=
    div_le_div_of_nonneg_left hOneSub.le hLamXYPos hLamOrder
  have hPZeq : symmMatrix2 ((24 ^ 2 + 100 * (100 + 1)) / (2 * 100 * 24)) (1 / (2 * 100))
      ((100 + 1) / (2 * 100 * 24)) = PZ := rfl
  have hPXYeq : symmMatrix2 ((15 ^ 2 + 30 * (30 + 1)) / (2 * 30 * 15)) (1 / (2 * 30))
      ((30 + 1) / (2 * 30 * 15)) = PXY := rfl
  have hEps : 0 < ε := hε.1
  have hgZPos : 0 < gZ := by
    have : 0 < PZ 1 1 := by dsimp [PZ]; norm_num
    dsimp [gZ]; positivity
  have hgXYPos : 0 < gXY := by
    have : 0 < PXY 1 1 := by dsimp [PXY]; norm_num
    dsimp [gXY]; positivity
  have hChan :
      (∀ {ζ : ℝ → Fin 2 → ℝ} {d : ℝ → ℝ} {t v' : ℝ},
        HasDerivAt ζ (companionMatrix2 100 24 *ᵥ ζ t + ![0, d t]) t →
        HasDerivAt (fun s ↦ droneChannelLyapunov PZ (ζ s 0) (ζ s 1)) v' t →
        v' ≤ -alphaMin * droneChannelLyapunov PZ (ζ t 0) (ζ t 1) + gZ * |d t| ^ 2) ∧
      (∀ {ζ : ℝ → Fin 2 → ℝ} {d0 d1 : ℝ → ℝ} {t v' : ℝ},
        HasDerivAt ζ (companionMatrix2 30 15 *ᵥ ζ t + ![d0 t, d1 t]) t →
        HasDerivAt (fun s ↦ droneChannelLyapunov PXY (ζ s 0) (ζ s 1)) v' t →
        v' ≤ -alphaMin * droneChannelLyapunov PXY (ζ t 0) (ζ t 1) +
          gXY * (|d0 t| ^ 2 + |d1 t| ^ 2)) := by
    refine ⟨fun {ζ d t v'} hζ hV ↦ companion_channel_iss_aux (kp := 100) (kd := 24)
        (by norm_num) (by norm_num) hε hζ hV,
      fun {ζ d0 d1 t v'} hζ hV ↦ by
        have hC := companion_channel_iss_2d_aux (kp := 30) (kd := 15)
          (by norm_num) (by norm_num) hε hζ hV
        have hVnn : 0 ≤ droneChannelLyapunov PXY (ζ t 0) (ζ t 1) :=
          channel_lyapunov_nonneg (a := (15 ^ 2 + 30 * (30 + 1)) / (2 * 30 * 15))
            (b := 1 / (2 * 30)) (d := (30 + 1) / (2 * 30 * 15))
            (by norm_num) (by norm_num) (ζ t 0) (ζ t 1)
        have hMul : -((1 - ε) / lyapunovMaxEig2 30 15) *
              droneChannelLyapunov PXY (ζ t 0) (ζ t 1) ≤
            -alphaMin * droneChannelLyapunov PXY (ζ t 0) (ζ t 1) :=
          mul_le_mul_of_nonneg_right (neg_le_neg hRateLe) hVnn
        exact hC.trans (add_le_add hMul le_rfl)⟩
  rw [← hPZeq, ← hPXYeq] at hChan
  obtain ⟨Γf, cDwell, TOvershoot, TFloor, _, hGen⟩ := hybridPracticalISS_general P σ htPickup
    hHoriz0 hHorizPos activeSet hH3 theta hThetaMax hMargin wDrone wPayload hwBound.1 hqBound hEta0
    hDist hTilt (kpZ := 100) (kdZ := 24) (kpXY := 30) (kdXY := 15)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hAlphaMinPos hAT hwZ hwXY hKappa
    hcW hcTilt hcFloor hcRedist hgZPos hgXYPos hChan ep ev Tvec Tqs epsT_seg sDotX sDotY dZ dX dY
    dT bf hEpCont hEvCont hTvecBound hEpsTCont hEpsTEq hEpsTJump hBfBound hClosedLoopODE
  have hTqsNn : ∀ i t, t ∈ Set.Icc tPickup T → 0 ≤ Tqs i t := fun i t ht ↦ by
    rw [hTqs i t ht]
    exact quasiStaticTension_nonneg hkEff _ _
  refine ⟨hAdmissP, hEtaMax, hTqsNn, Γf, cDwell, TOvershoot, TFloor, ?_⟩
  have hVpreEq : preFaultCompositeLyapunov P.N F σ.tStar σ.iStar
      (symmMatrix2 ((24 ^ 2 + 100 * (100 + 1)) / (2 * 100 * 24)) (1 / (2 * 100))
        ((100 + 1) / (2 * 100 * 24)))
      (symmMatrix2 ((15 ^ 2 + 30 * (30 + 1)) / (2 * 30 * 15)) (1 / (2 * 30))
        ((30 + 1) / (2 * 30 * 15))) wZ wXY kappaV ep ev epsT_seg = Vpre := by
    rw [hPZeq, hPXYeq]
    rfl
  simpa only [← hVpreEq] using hGen

end Papers.arxiv_2605_05339
