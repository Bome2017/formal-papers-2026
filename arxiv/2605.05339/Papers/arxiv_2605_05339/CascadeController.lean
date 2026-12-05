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

public import PaperLib.Dynamics.RigidBody.EulerAngles
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Order.Interval.Set.ProjIcc
public import Papers.arxiv_2605_05339.PlantAndReduction

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-Layer Cascade Controller and Tension-to-Thrust Feed-Forward

Formalization of the decentralized three-layer per-drone control cascade and tension-to-thrust
feed-forward law from `arXiv:2605.05339v1` (Hajieghrary and Schmitt, 2026), proved in Lean with
standard axioms:

1. **Parameters**: `CascadeGains` structure, `canonicalCascadeGains` (Table I), QP tracking-weight
   ratio $\kappa_{\mathrm{QP}} = w_t / (w_t + w_e) = 50 / 51 \approx 0.98$, and nominal tension
   $\bar{T} = m_L g / N = 19.62\,\mathrm{N}$.
2. **Outer-Loop Slot Reference & Anti-Swing Shift**: `nominalSlotPos`, `horizVelProj`, saturated
   `antiSwingShift` (vertical vanishing, norm bound `sMax`, global continuity), `dynamicSlotPos`,
   `slotPosError`, `slotVelError`, `outerTrackAccel`, and `outerTargetAccel`.
3. **Single-Step Convex QP**: `qpTiltCeiling`, `qpVerticalMin`, `qpVerticalMax`, `qpObjective`,
   `IsQPFeasible`, `qpClosedFormSol`, `qpObjective_completing_square`,
   `qpClosedFormSol_isUniqueGlobalMin`, and `qpClosedFormSol_interior_eq`.
4. **Tension Feed-Forward, Attitude PD & Causal Locality**: `commandedThrust`, `desiredPitch`,
   `desiredRoll`, $\mathrm{SO}(3)$ `zyxRotationMatrix` (orthogonality and unit determinant),
   `extractedRoll`, `extractedPitch`, `yawProjectedError`, `attitudeTorqueCmd`,
   `baselineCascadeController`, `baselineCascadeController_mem_piLoc`, and
   `baselineCascadeController_hover_formula`.

## Main declarations

* `CascadeGains`, `canonicalCascadeGains`, `qpTrackingWeightRatio`,
  `canonical_qpTrackingWeightRatio_approx`, `nominalPerDroneTension`,
  `canonical_nominalPerDroneTension`.
* `nominalSlotPos`, `horizVelProj`, `horizVelProj_z`, `norm_horizVelProj_le`, `antiSwingShift`,
  `antiSwingShift_z`, `antiSwingShift_eq_linear`, `antiSwingShift_norm_eq_of_gt`,
  `norm_antiSwingShift_le`, `continuous_antiSwingShift`, `dynamicSlotPos`, `slotPosError`,
  `slotVelError`, `outerTrackAccel`, `outerTargetAccel`.
* `qpTiltCeiling`, `qpTiltCeiling_pos`, `qpVerticalMin`, `qpVerticalMax`,
  `qpVerticalMin_le_qpVerticalMax`, `qpVerticalMin_lt_qpVerticalMax`, `qpObjective`,
  `IsQPFeasible`, `qpClosedFormSol`, `qpObjective_completing_square`,
  `qpClosedFormSol_isUniqueGlobalMin`, `qpClosedFormSol_interior_eq`.
* `commandedThrust`, `commandedThrust_mem_Icc`, `commandedThrust_eq_unclamped_of_qpVertical`,
  `desiredPitch`, `desiredRoll`, `zyxRotationMatrix`, `zyxRotationMatrix_transpose_mul`,
  `zyxRotationMatrix_det`, `extractedRoll`, `extractedPitch`, `yawProjectedError`,
  `attitudeTorqueCmd`, `baselineCascadeController`, `baselineCascadeController_mem_piLoc`,
  `baselineCascadeController_hover_formula`.

## Source correspondence

* `Section_III_Proposed_Method.tex` (lines 1--139, Table I) and
  `fig_controller_cascade.tex`.
* `\eqref{eq:slot-pos}`--`\eqref{eq:a-target}`: `nominalSlotPos`, `horizVelProj`, `antiSwingShift`,
  `dynamicSlotPos`, `slotPosError`, `slotVelError`, `outerTrackAccel`, `outerTargetAccel`.
* `\eqref{eq:qp}`--`\eqref{eq:az-bounds}`: `qpTiltCeiling`, `qpVerticalMin`, `qpVerticalMax`,
  `qpObjective`, `IsQPFeasible`, `qpClosedFormSol`, `qpObjective_completing_square`,
  `qpClosedFormSol_isUniqueGlobalMin`, `qpClosedFormSol_interior_eq`.
* `\eqref{eq:Tff}`, `\eqref{eq:thrust}`, Table I: `commandedThrust`, `desiredPitch`,
  `desiredRoll`, `zyxRotationMatrix`, `yawProjectedError`, `attitudeTorqueCmd`,
  `baselineCascadeController`, `baselineCascadeController_mem_piLoc`,
  `baselineCascadeController_hover_formula`, `canonicalCascadeGains`.
-/

@[expose] public section

open Filter Matrix Set Topology

namespace Papers.arxiv_2605_05339

@[simp]
private lemma projIcc_symm_zero {c : ℝ} (hc : 0 ≤ c) :
    (Set.projIcc (-c) c (by linarith) (0 : ℝ) : ℝ) = 0 :=
  Subtype.ext_iff.mp (Set.projIcc_of_mem (by linarith) ⟨by linarith, hc⟩)

/-! ### 1. Cascade Gains Structure and Canonical Parameters -/

section CascadeParameters

/-- Controller gains, weightings, and actuator bounds for the three-layer baseline cascade. -/
@[ext]
structure CascadeGains where
  /-- Horizontal outer-loop proportional gain `K_p^{xy} > 0`. -/ kpXY : ℝ
  /-- Horizontal outer-loop derivative gain `K_d^{xy} > 0`. -/ kdXY : ℝ
  /-- Altitude outer-loop proportional gain `K_p^z > 0`. -/ kpZ : ℝ
  /-- Altitude outer-loop derivative gain `K_d^z > 0`. -/ kdZ : ℝ
  /-- Inner-loop attitude proportional gain `K_p^{\mathrm{att}} > 0`. -/ kpAtt : ℝ
  /-- Inner-loop attitude derivative gain `K_d^{\mathrm{att}} > 0`. -/ kdAtt : ℝ
  /-- Anti-swing horizontal velocity feedback gain `k_{\mathrm{swing}} ≥ 0`. -/ kSwing : ℝ
  /-- Anti-swing feed-forward weight `w_{\mathrm{swing}} ≥ 0` in target acceleration. -/ wSwing : ℝ
  /-- Anti-swing horizontal slot-shift saturation limit `s_{\max} ≥ 0`. -/ sMax : ℝ
  /-- Vertical slot offset `d_{\mathrm{rope}} > 0` above the payload reference point. -/ dRope : ℝ
  /-- Convex QP acceleration-tracking objective weight `w_t > 0`. -/ wt : ℝ
  /-- Convex QP control-effort regularization weight `w_e ≥ 0`. -/ we : ℝ
  /-- Maximum tilt angle ceiling `\theta_{\max} ∈ (0, \pi / 2)`. -/ thetaMax : ℝ
  /-- Lower per-drone thrust bound `f_{\min}`. -/ fMin : ℝ
  /-- Upper per-drone thrust bound `f_{\max} > f_{\min}`. -/ fMax : ℝ
  /-- Symmetric per-axis body torque saturation bound `\tau_{\max} > 0`. -/ tauMax : ℝ
  /-- Positivity of horizontal proportional gain `kpXY`. -/ hKpXY : 0 < kpXY
  /-- Positivity of horizontal derivative gain `kdXY`. -/ hKdXY : 0 < kdXY
  /-- Positivity of altitude proportional gain `kpZ`. -/ hKpZ : 0 < kpZ
  /-- Positivity of altitude derivative gain `kdZ`. -/ hKdZ : 0 < kdZ
  /-- Positivity of attitude proportional gain `kpAtt`. -/ hKpAtt : 0 < kpAtt
  /-- Positivity of attitude derivative gain `kdAtt`. -/ hKdAtt : 0 < kdAtt
  /-- Nonnegativity of anti-swing gain `kSwing`. -/ hKSwing : 0 ≤ kSwing
  /-- Nonnegativity of anti-swing weight `wSwing`. -/ hWSwing : 0 ≤ wSwing
  /-- Nonnegativity of slot-shift saturation `sMax`. -/ hSMax : 0 ≤ sMax
  /-- Positivity of vertical slot elevation `dRope`. -/ hDRope : 0 < dRope
  /-- Positivity of QP tracking weight `wt`. -/ hWt : 0 < wt
  /-- Nonnegativity of QP effort weight `we`. -/ hWe : 0 ≤ we
  /-- Strict acute-angle bounds `0 < \theta_{\max} < \pi / 2`. -/
  hThetaMax : 0 < thetaMax ∧ thetaMax < Real.pi / 2
  /-- Non-degenerate thrust interval `f_{\min} < f_{\max}`. -/ hfBounds : fMin < fMax
  /-- Positivity of symmetric torque limit `\tau_{\max}`. -/ hTauMax : 0 < tauMax
/-- Open-interval membership `thetaMax ∈ (0, π / 2)` for `CascadeGains`. -/
lemma CascadeGains.thetaMax_mem_Ioo (gains : CascadeGains) :
    gains.thetaMax ∈ Set.Ioo 0 (Real.pi / 2) := gains.hThetaMax
/-- Positivity of `wt + we` for `CascadeGains`. -/
lemma CascadeGains.wt_add_we_pos (gains : CascadeGains) : 0 < gains.wt + gains.we :=
  add_pos_of_pos_of_nonneg gains.hWt gains.hWe

/-- Canonical controller parameters used throughout all simulation campaigns. -/
noncomputable def canonicalCascadeGains : CascadeGains :=
  { kpXY := 30, kdXY := 15, kpZ := 100, kdZ := 24, kpAtt := 25, kdAtt := 4,
    kSwing := 0.8, wSwing := 0.3, sMax := 0.3, dRope := 1.25, wt := 1.0, we := 0.02,
    thetaMax := 0.6, fMin := 0, fMax := 150, tauMax := 10,
    hKpXY := by norm_num, hKdXY := by norm_num, hKpZ := by norm_num, hKdZ := by norm_num,
    hKpAtt := by norm_num, hKdAtt := by norm_num, hKSwing := by norm_num, hWSwing := by norm_num,
    hSMax := by norm_num, hDRope := by norm_num, hWt := by norm_num, hWe := by norm_num,
    hThetaMax := ⟨by norm_num, by linarith [Real.pi_gt_three]⟩,
    hfBounds := by norm_num, hTauMax := by norm_num }

@[simp] theorem canonicalCascadeGains_kpXY : canonicalCascadeGains.kpXY = 30 := rfl
@[simp] theorem canonicalCascadeGains_kdXY : canonicalCascadeGains.kdXY = 15 := rfl
@[simp] theorem canonicalCascadeGains_kpZ : canonicalCascadeGains.kpZ = 100 := rfl
@[simp] theorem canonicalCascadeGains_kdZ : canonicalCascadeGains.kdZ = 24 := rfl
@[simp] theorem canonicalCascadeGains_dRope : canonicalCascadeGains.dRope = 1.25 := rfl
@[simp] theorem canonicalCascadeGains_wt : canonicalCascadeGains.wt = 1.0 := rfl
@[simp] theorem canonicalCascadeGains_we : canonicalCascadeGains.we = 0.02 := rfl
@[simp] theorem canonicalCascadeGains_fMin : canonicalCascadeGains.fMin = 0 := rfl
@[simp] theorem canonicalCascadeGains_fMax : canonicalCascadeGains.fMax = 150 := rfl

/-- Convex QP tracking-weight ratio `\kappa_{\mathrm{QP}} = w_t / (w_t + w_e)`. -/
noncomputable def qpTrackingWeightRatio (wt we : ℝ) : ℝ := wt / (wt + we)
lemma qpTrackingWeightRatio_def (wt we : ℝ) :
    qpTrackingWeightRatio wt we = wt / (wt + we) := rfl
@[simp, grind =] lemma qpTrackingWeightRatio_apply (wt we : ℝ) :
    qpTrackingWeightRatio wt we = wt / (wt + we) := rfl
/-- Canonical QP tracking-weight ratio `1.0 / (1.0 + 0.02) = 50 / 51 ≈ 0.98`. -/
theorem canonical_qpTrackingWeightRatio_approx :
    |qpTrackingWeightRatio 1.0 0.02 - 0.98| < 0.001 ∧
      qpTrackingWeightRatio 1.0 0.02 = 50 / 51 := by
  rw [qpTrackingWeightRatio_apply]; norm_num

/-- Nominal equal-share per-drone cable tension `\bar{T} = m_L g / N`. -/
noncomputable def nominalPerDroneTension (mL g : ℝ) (N : ℕ) : ℝ := mL * g / (N : ℝ)
lemma nominalPerDroneTension_def (mL g : ℝ) (N : ℕ) :
    nominalPerDroneTension mL g N = mL * g / (N : ℝ) := rfl
@[simp, grind =] lemma nominalPerDroneTension_apply (mL g : ℝ) (N : ℕ) :
    nominalPerDroneTension mL g N = mL * g / (N : ℝ) := rfl
/-- Canonical nominal per-drone tension `\bar{T} = 10 * 9.81 / 5 = 19.62` N. -/
theorem canonical_nominalPerDroneTension : nominalPerDroneTension 10 9.81 5 = 19.62 := by
  rw [nominalPerDroneTension_apply]; norm_num

end CascadeParameters

/-! ### 2. Outer-Loop Slot Reference, Anti-Swing Slot Shift, and Target Acceleration -/

section OuterLoopReference

/-- Nominal hovering slot position
`p_{\mathrm{slot},i}(t) = p_L^d(t) + \delta_i + d_{\mathrm{rope}} \hat{e}_3`. -/
def nominalSlotPos (pRef deltaI : EuclideanSpace ℝ (Fin 3)) (dRope : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  pRef + deltaI + dRope • unitE3
lemma nominalSlotPos_def (pRef deltaI : EuclideanSpace ℝ (Fin 3)) (dRope : ℝ) :
    nominalSlotPos pRef deltaI dRope = pRef + deltaI + dRope • unitE3 := rfl
@[simp, grind =] lemma nominalSlotPos_apply (pRef deltaI : EuclideanSpace ℝ (Fin 3))
    (dRope : ℝ) (j : Fin 3) :
    nominalSlotPos pRef deltaI dRope j = pRef j + deltaI j + dRope * unitE3 j := by
  simp [nominalSlotPos]

/-- Horizontal projection `v_{L,\perp} = [v_{L,x}, v_{L,y}, 0]^\top` of payload velocity. -/
def horizVelProj (vL : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![vL 0, vL 1, 0]
lemma horizVelProj_def (vL : EuclideanSpace ℝ (Fin 3)) :
    horizVelProj vL = WithLp.toLp 2 ![vL 0, vL 1, 0] := rfl
@[simp, grind =] lemma horizVelProj_apply (vL : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    horizVelProj vL j = (![vL 0, vL 1, 0] : Fin 3 → ℝ) j := rfl
/-- The vertical component of `horizVelProj vL` vanishes identically. -/
theorem horizVelProj_z (vL : EuclideanSpace ℝ (Fin 3)) : horizVelProj vL 2 = 0 := rfl

/-- Horizontal velocity projection does not increase Euclidean norm: `‖v_{L,\perp}‖ ≤ ‖v_L‖`. -/
theorem norm_horizVelProj_le (vL : EuclideanSpace ℝ (Fin 3)) : ‖horizVelProj vL‖ ≤ ‖vL‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  apply Real.sqrt_le_sqrt
  simp only [horizVelProj_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Real.norm_eq_abs, sq_abs, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero]
  linarith [sq_nonneg (vL 2)]

/-- Continuity of `horizVelProj` on `ℝ³`. -/
theorem continuous_horizVelProj : Continuous horizVelProj := by
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.continuous.comp ?_
  rw [continuous_pi_iff]
  intro j
  fin_cases j
  · change Continuous (fun a : EuclideanSpace ℝ (Fin 3) ↦ a 0)
    exact (continuous_apply 0).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).continuous
  · change Continuous (fun a : EuclideanSpace ℝ (Fin 3) ↦ a 1)
    exact (continuous_apply 1).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).continuous
  · change Continuous (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ))
    exact continuous_const

/-- Saturated horizontal anti-swing slot shift `s_i(t)` opposing horizontal payload velocity. -/
noncomputable def antiSwingShift (kSwing sMax : ℝ) (vL : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  let vPerp := horizVelProj vL
  if kSwing * ‖vPerp‖ ≤ sMax then (-kSwing) • vPerp else (-sMax / ‖vPerp‖) • vPerp
lemma antiSwingShift_def (kSwing sMax : ℝ) (vL : EuclideanSpace ℝ (Fin 3)) :
    antiSwingShift kSwing sMax vL = let vPerp := horizVelProj vL
      if kSwing * ‖vPerp‖ ≤ sMax then (-kSwing) • vPerp else (-sMax / ‖vPerp‖) • vPerp := rfl
/-- The vertical component of `antiSwingShift` is identically zero. -/
@[simp] theorem antiSwingShift_z (kSwing sMax : ℝ) (vL : EuclideanSpace ℝ (Fin 3)) :
    antiSwingShift kSwing sMax vL 2 = 0 := by
  dsimp only [antiSwingShift]; split_ifs <;> simp

/-- In the unsaturated regime `k_{\mathrm{swing}} ‖v_{L,\perp}‖ ≤ s_{\max}`,
`antiSwingShift` acts linearly as `-k_{\mathrm{swing}} v_{L,\perp}`. -/
theorem antiSwingShift_eq_linear {kSwing sMax : ℝ} {vL : EuclideanSpace ℝ (Fin 3)}
    (h : kSwing * ‖horizVelProj vL‖ ≤ sMax) :
    antiSwingShift kSwing sMax vL = (-kSwing) • horizVelProj vL := by
  simp only [antiSwingShift, h, ↓reduceIte]

/-- In the saturated regime `s_{\max} < k_{\mathrm{swing}} ‖v_{L,\perp}‖` with `s_{\max} ≥ 0`,
`‖antiSwingShift kSwing sMax vL‖ = s_{\max}`. -/
theorem antiSwingShift_norm_eq_of_gt {kSwing sMax : ℝ} (hs : 0 ≤ sMax)
    {vL : EuclideanSpace ℝ (Fin 3)} (h : sMax < kSwing * ‖horizVelProj vL‖) :
    ‖antiSwingShift kSwing sMax vL‖ = sMax := by
  have hvPos : 0 < ‖horizVelProj vL‖ := by
    by_contra hvLe
    have hv0 : ‖horizVelProj vL‖ = 0 :=
      le_antisymm (le_of_not_gt hvLe) (norm_nonneg (horizVelProj vL))
    rw [hv0, mul_zero] at h; linarith
  dsimp only [antiSwingShift]
  split_ifs with hle
  · exact absurd hle (not_le_of_gt h)
  · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg hs, abs_of_pos hvPos,
      div_mul_cancel₀ sMax hvPos.ne']

/-- Uniform saturation bound `‖antiSwingShift kSwing sMax vL‖ ≤ s_{\max}` for
`k_{\mathrm{swing}} ≥ 0` and `s_{\max} ≥ 0`. -/
theorem norm_antiSwingShift_le {kSwing sMax : ℝ} (hk : 0 ≤ kSwing) (hs : 0 ≤ sMax)
    (vL : EuclideanSpace ℝ (Fin 3)) :
    ‖antiSwingShift kSwing sMax vL‖ ≤ sMax := by
  by_cases h : kSwing * ‖horizVelProj vL‖ ≤ sMax
  · rw [antiSwingShift_eq_linear h, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hk]
    exact h
  · rw [antiSwingShift_norm_eq_of_gt hs (lt_of_not_ge h)]
/-- At zero payload velocity, `antiSwingShift` vanishes for `s_{\max} ≥ 0`. -/
@[simp] theorem antiSwingShift_zero {kSwing sMax : ℝ} (hs : 0 ≤ sMax) :
    antiSwingShift kSwing sMax 0 = 0 := by
  have hvp : horizVelProj 0 = 0 := by ext j; fin_cases j <;> simp
  rw [antiSwingShift_eq_linear (by rw [hvp, norm_zero, mul_zero]; exact hs), hvp, smul_zero]

/-- Global continuity of `antiSwingShift kSwing sMax` for `k_{\mathrm{swing}} ≥ 0` and
`s_{\max} ≥ 0`. -/
theorem continuous_antiSwingShift {kSwing sMax : ℝ} (hk : 0 ≤ kSwing) (hs : 0 ≤ sMax) :
    Continuous (antiSwingShift kSwing sMax) := by
  rcases eq_or_lt_of_le hk with rfl | hkPos
  · have hEq : antiSwingShift 0 sMax = fun _ ↦ 0 := funext fun vL ↦ by
      rw [antiSwingShift_eq_linear (by simpa using hs), neg_zero, zero_smul]
    rw [hEq]; exact continuous_const
  · rcases eq_or_lt_of_le hs with rfl | hsPos
    · have hEq : antiSwingShift kSwing 0 = fun _ ↦ 0 := funext fun vL ↦ by
        dsimp only [antiSwingShift]; split_ifs with h
        · have hv0 : horizVelProj vL = 0 := by
            rw [← norm_eq_zero]; nlinarith [norm_nonneg (horizVelProj vL)]
          rw [hv0, smul_zero]
        · simp
      rw [hEq]; exact continuous_const
    · have hEq : antiSwingShift kSwing sMax = fun vL ↦
          (-(kSwing * sMax) / max sMax (kSwing * ‖horizVelProj vL‖)) • horizVelProj vL := by
        ext vL j; dsimp only [antiSwingShift]; split_ifs with h
        · rw [max_eq_left h]
          have hDiv : -(kSwing * sMax) / sMax = -kSwing := by field_simp [hsPos.ne']
          rw [hDiv]
        · rw [max_eq_right (le_of_not_ge h)]
          have hDiv : -(kSwing * sMax) / (kSwing * ‖horizVelProj vL‖) =
              -sMax / ‖horizVelProj vL‖ := by field_simp [hkPos.ne']
          rw [hDiv]
      rw [hEq]
      have hDenomCont : Continuous (fun vL ↦ max sMax (kSwing * ‖horizVelProj vL‖)) :=
        continuous_const.max (continuous_const.mul (continuous_norm.comp continuous_horizVelProj))
      have hDenomNe : ∀ vL, max sMax (kSwing * ‖horizVelProj vL‖) ≠ 0 :=
        fun vL ↦ (lt_of_lt_of_le hsPos (le_max_left _ _)).ne'
      exact (continuous_const.div hDenomCont hDenomNe).smul continuous_horizVelProj

/-- Dynamic shifted hovering slot position
`p_{\mathrm{slot},i}^{\mathrm{dyn}}(t) = p_{\mathrm{slot},i}(t) + s_i(t)`. -/
noncomputable def dynamicSlotPos (pRef deltaI : EuclideanSpace ℝ (Fin 3))
    (dRope kSwing sMax : ℝ) (vL : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  nominalSlotPos pRef deltaI dRope + antiSwingShift kSwing sMax vL
lemma dynamicSlotPos_def (pRef deltaI : EuclideanSpace ℝ (Fin 3)) (dRope kSwing sMax : ℝ)
    (vL : EuclideanSpace ℝ (Fin 3)) : dynamicSlotPos pRef deltaI dRope kSwing sMax vL =
      nominalSlotPos pRef deltaI dRope + antiSwingShift kSwing sMax vL := rfl
@[simp, grind =] lemma dynamicSlotPos_apply (pRef deltaI : EuclideanSpace ℝ (Fin 3))
    (dRope kSwing sMax : ℝ) (vL : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    dynamicSlotPos pRef deltaI dRope kSwing sMax vL j =
      nominalSlotPos pRef deltaI dRope j + antiSwingShift kSwing sMax vL j := rfl

/-- Outer-loop slot position error `e_p(t) = p_{\mathrm{slot},i}^{\mathrm{dyn}}(t) - p_i(t)`. -/
noncomputable def slotPosError (pRef deltaI : EuclideanSpace ℝ (Fin 3))
    (dRope kSwing sMax : ℝ) (vL pI : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  dynamicSlotPos pRef deltaI dRope kSwing sMax vL - pI
lemma slotPosError_def (pRef deltaI : EuclideanSpace ℝ (Fin 3)) (dRope kSwing sMax : ℝ)
    (vL pI : EuclideanSpace ℝ (Fin 3)) : slotPosError pRef deltaI dRope kSwing sMax vL pI =
      dynamicSlotPos pRef deltaI dRope kSwing sMax vL - pI := rfl
@[simp, grind =] lemma slotPosError_apply (pRef deltaI : EuclideanSpace ℝ (Fin 3))
    (dRope kSwing sMax : ℝ) (vL pI : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    slotPosError pRef deltaI dRope kSwing sMax vL pI j =
      dynamicSlotPos pRef deltaI dRope kSwing sMax vL j - pI j := rfl

/-- Outer-loop slot velocity error `e_v(t) = v_L^d(t) - v_i(t)`. -/
def slotVelError (vRef vI : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := vRef - vI
lemma slotVelError_def (vRef vI : EuclideanSpace ℝ (Fin 3)) :
    slotVelError vRef vI = vRef - vI := rfl
@[simp, grind =] lemma slotVelError_apply (vRef vI : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    slotVelError vRef vI j = vRef j - vI j := rfl

/-- Outer-loop PD slot-tracking acceleration `a_{\mathrm{track}}(t)`. -/
def outerTrackAccel (kpXY kdXY kpZ kdZ : ℝ) (ep ev : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![kpXY * ep 0 + kdXY * ev 0, kpXY * ep 1 + kdXY * ev 1, kpZ * ep 2 + kdZ * ev 2]
lemma outerTrackAccel_def (kpXY kdXY kpZ kdZ : ℝ) (ep ev : EuclideanSpace ℝ (Fin 3)) :
    outerTrackAccel kpXY kdXY kpZ kdZ ep ev = WithLp.toLp 2
      ![kpXY * ep 0 + kdXY * ev 0, kpXY * ep 1 + kdXY * ev 1, kpZ * ep 2 + kdZ * ev 2] := rfl
@[simp, grind =] lemma outerTrackAccel_apply (kpXY kdXY kpZ kdZ : ℝ)
    (ep ev : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) : outerTrackAccel kpXY kdXY kpZ kdZ ep ev j =
      (![kpXY * ep 0 + kdXY * ev 0, kpXY * ep 1 + kdXY * ev 1, kpZ * ep 2 + kdZ * ev 2] :
        Fin 3 → ℝ) j := rfl

/-- Outer-loop target acceleration `a_{\mathrm{target}}(t)` combining `outerTrackAccel`, horizontal
anti-swing velocity damping, and optional additive altitude augmentation `u_{\mathrm{ad}}`. -/
def outerTargetAccel (kpXY kdXY kpZ kdZ wSwing kSwing : ℝ)
    (ep ev vL : EuclideanSpace ℝ (Fin 3)) (uAd : ℝ := 0) : EuclideanSpace ℝ (Fin 3) :=
  outerTrackAccel kpXY kdXY kpZ kdZ ep ev +
    WithLp.toLp 2 ![wSwing * (-kSwing * vL 0), wSwing * (-kSwing * vL 1), uAd]
lemma outerTargetAccel_def (kpXY kdXY kpZ kdZ wSwing kSwing : ℝ)
    (ep ev vL : EuclideanSpace ℝ (Fin 3)) (uAd : ℝ := 0) :
    outerTargetAccel kpXY kdXY kpZ kdZ wSwing kSwing ep ev vL uAd =
      outerTrackAccel kpXY kdXY kpZ kdZ ep ev +
        WithLp.toLp 2 ![wSwing * (-kSwing * vL 0), wSwing * (-kSwing * vL 1), uAd] := rfl
@[simp, grind =] lemma outerTargetAccel_apply (kpXY kdXY kpZ kdZ wSwing kSwing : ℝ)
    (ep ev vL : EuclideanSpace ℝ (Fin 3)) (uAd : ℝ := 0) (j : Fin 3) :
    outerTargetAccel kpXY kdXY kpZ kdZ wSwing kSwing ep ev vL uAd j =
      outerTrackAccel kpXY kdXY kpZ kdZ ep ev j +
        (![wSwing * (-kSwing * vL 0), wSwing * (-kSwing * vL 1), uAd] : Fin 3 → ℝ) j := rfl
/-- At zero tracking errors, zero payload velocity, and zero altitude augmentation,
`outerTargetAccel` vanishes. -/
@[simp] theorem outerTargetAccel_zero (kpXY kdXY kpZ kdZ wSwing kSwing : ℝ) :
    outerTargetAccel kpXY kdXY kpZ kdZ wSwing kSwing 0 0 0 0 = 0 := by
  ext j; fin_cases j <;> simp

end OuterLoopReference

/-! ### 3. Single-Step Convex QP on the Tilt-and-Thrust Envelope -/

section ConvexQP

/-- Horizontal acceleration tilt ceiling `a_{\mathrm{tilt}} = g \tan \theta_{\max}`. -/
noncomputable def qpTiltCeiling (g thetaMax : ℝ) : ℝ := g * Real.tan thetaMax
lemma qpTiltCeiling_def (g thetaMax : ℝ) : qpTiltCeiling g thetaMax = g * Real.tan thetaMax := rfl
@[simp, grind =] lemma qpTiltCeiling_apply (g thetaMax : ℝ) :
    qpTiltCeiling g thetaMax = g * Real.tan thetaMax := rfl

/-- Strict positivity of `qpTiltCeiling` for `g > 0` and `\theta_{\max} ∈ (0, \pi / 2)`. -/
theorem qpTiltCeiling_pos {g thetaMax : ℝ} (hg : 0 < g)
    (htheta : thetaMax ∈ Set.Ioo 0 (Real.pi / 2)) :
    0 < qpTiltCeiling g thetaMax := by
  rw [qpTiltCeiling_apply, Real.tan_eq_sin_div_cos]
  have hSin : 0 < Real.sin thetaMax :=
    Real.sin_pos_of_pos_of_lt_pi htheta.1 (htheta.2.trans (half_lt_self Real.pi_pos))
  have hCos : 0 < Real.cos thetaMax :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, htheta.1], htheta.2⟩
  positivity

/-- Lower vertical acceleration bound `a_{z,\min}(t) = (f_{\min} - T_i^{\mathrm{ff}}(t)) / m_i - g`
incorporating local tension feed-forward. -/
noncomputable def qpVerticalMin (fMin Tff m g : ℝ) : ℝ := (fMin - Tff) / m - g
lemma qpVerticalMin_def (fMin Tff m g : ℝ) :
    qpVerticalMin fMin Tff m g = (fMin - Tff) / m - g := rfl
@[simp, grind =] lemma qpVerticalMin_apply (fMin Tff m g : ℝ) :
    qpVerticalMin fMin Tff m g = (fMin - Tff) / m - g := rfl

/-- Upper vertical acceleration bound `a_{z,\max}(t) = (f_{\max} - T_i^{\mathrm{ff}}(t)) / m_i - g`
incorporating local tension feed-forward. -/
noncomputable def qpVerticalMax (fMax Tff m g : ℝ) : ℝ := (fMax - Tff) / m - g
lemma qpVerticalMax_def (fMax Tff m g : ℝ) :
    qpVerticalMax fMax Tff m g = (fMax - Tff) / m - g := rfl
@[simp, grind =] lemma qpVerticalMax_apply (fMax Tff m g : ℝ) :
    qpVerticalMax fMax Tff m g = (fMax - Tff) / m - g := rfl
/-- Nonemptiness of the vertical QP interval `[a_{z,\min}, a_{z,\max}]` whenever `m > 0` and
`f_{\min} ≤ f_{\max}`. -/
theorem qpVerticalMin_le_qpVerticalMax {fMin fMax Tff m g : ℝ} (hm : 0 < m) (hf : fMin ≤ fMax) :
    qpVerticalMin fMin Tff m g ≤ qpVerticalMax fMax Tff m g := by
  rw [qpVerticalMin_apply, qpVerticalMax_apply]; gcongr
/-- Strict nonemptiness `a_{z,\min} < a_{z,\max}` whenever `m > 0` and `f_{\min} < f_{\max}`. -/
theorem qpVerticalMin_lt_qpVerticalMax {fMin fMax Tff m g : ℝ} (hm : 0 < m) (hf : fMin < fMax) :
    qpVerticalMin fMin Tff m g < qpVerticalMax fMax Tff m g := by
  rw [qpVerticalMin_apply, qpVerticalMax_apply]; gcongr

/-- Strictly convex single-step QP objective
`J(a_d) = w_t ‖a_d - a_{\mathrm{target}}‖^2 + w_e ‖a_d‖^2`. -/
noncomputable def qpObjective (wt we : ℝ) (aTarget ad : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  wt * ‖ad - aTarget‖ ^ 2 + we * ‖ad‖ ^ 2
lemma qpObjective_def (wt we : ℝ) (aTarget ad : EuclideanSpace ℝ (Fin 3)) :
    qpObjective wt we aTarget ad = wt * ‖ad - aTarget‖ ^ 2 + we * ‖ad‖ ^ 2 := rfl
@[simp, grind =] lemma qpObjective_apply (wt we : ℝ) (aTarget ad : EuclideanSpace ℝ (Fin 3)) :
    qpObjective wt we aTarget ad = wt * ‖ad - aTarget‖ ^ 2 + we * ‖ad‖ ^ 2 := rfl

/-- Single-step convex QP box-feasibility constraint `|a_{d,x}|, |a_{d,y}| ≤ a_{\mathrm{tilt}}` and
`a_{z,\min} ≤ a_{d,z} ≤ a_{z,\max}`. -/
def IsQPFeasible (aTilt azMin azMax : ℝ) (ad : EuclideanSpace ℝ (Fin 3)) : Prop :=
  |ad 0| ≤ aTilt ∧ |ad 1| ≤ aTilt ∧ azMin ≤ ad 2 ∧ ad 2 ≤ azMax
theorem isQPFeasible_def (aTilt azMin azMax : ℝ) (ad : EuclideanSpace ℝ (Fin 3)) :
    IsQPFeasible aTilt azMin azMax ad =
      (|ad 0| ≤ aTilt ∧ |ad 1| ≤ aTilt ∧ azMin ≤ ad 2 ∧ ad 2 ≤ azMax) := rfl
@[simp, grind =] theorem isQPFeasible_iff {aTilt azMin azMax : ℝ}
    {ad : EuclideanSpace ℝ (Fin 3)} : IsQPFeasible aTilt azMin azMax ad ↔
      |ad 0| ≤ aTilt ∧ |ad 1| ≤ aTilt ∧ azMin ≤ ad 2 ∧ ad 2 ≤ azMax := Iff.rfl
/-- Interval-membership form of `IsQPFeasible`. -/
theorem isQPFeasible_iff_mem_Icc {aTilt azMin azMax : ℝ} {ad : EuclideanSpace ℝ (Fin 3)} :
    IsQPFeasible aTilt azMin azMax ad ↔ ad 0 ∈ Set.Icc (-aTilt) aTilt ∧
      ad 1 ∈ Set.Icc (-aTilt) aTilt ∧ ad 2 ∈ Set.Icc azMin azMax := by
  rw [isQPFeasible_iff, abs_le, abs_le]; rfl

/-- Closed-form global solution `a_d^\star` of the separable single-step convex QP by coordinatewise
Euclidean projection of `(w_t / (w_t + w_e)) a_{\mathrm{target}}` onto the feasible box. -/
noncomputable def qpClosedFormSol (wt we aTilt azMin azMax : ℝ) (haTilt : 0 ≤ aTilt)
    (haz : azMin ≤ azMax) (aTarget : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let kappa := wt / (wt + we)
  WithLp.toLp 2 ![(Set.projIcc (-aTilt) aTilt (by linarith) (kappa * aTarget 0) : ℝ),
    (Set.projIcc (-aTilt) aTilt (by linarith) (kappa * aTarget 1) : ℝ),
    (Set.projIcc azMin azMax haz (kappa * aTarget 2) : ℝ)]
lemma qpClosedFormSol_def (wt we aTilt azMin azMax : ℝ) (haTilt : 0 ≤ aTilt) (haz : azMin ≤ azMax)
    (aTarget : EuclideanSpace ℝ (Fin 3)) : qpClosedFormSol wt we aTilt azMin azMax haTilt haz
      aTarget = let kappa := wt / (wt + we)
      WithLp.toLp 2 ![(Set.projIcc (-aTilt) aTilt (by linarith) (kappa * aTarget 0) : ℝ),
        (Set.projIcc (-aTilt) aTilt (by linarith) (kappa * aTarget 1) : ℝ),
        (Set.projIcc azMin azMax haz (kappa * aTarget 2) : ℝ)] := rfl
@[simp] lemma qpClosedFormSol_zero (wt we aTilt azMin azMax : ℝ) (haTilt : 0 ≤ aTilt)
    (haz : azMin ≤ azMax) (aTarget : EuclideanSpace ℝ (Fin 3)) : qpClosedFormSol wt we aTilt azMin
      azMax haTilt haz aTarget 0 = (Set.projIcc (-aTilt) aTilt (by linarith)
      ((wt / (wt + we)) * aTarget 0) : ℝ) := rfl
@[simp] lemma qpClosedFormSol_one (wt we aTilt azMin azMax : ℝ) (haTilt : 0 ≤ aTilt)
    (haz : azMin ≤ azMax) (aTarget : EuclideanSpace ℝ (Fin 3)) : qpClosedFormSol wt we aTilt azMin
      azMax haTilt haz aTarget 1 = (Set.projIcc (-aTilt) aTilt (by linarith)
      ((wt / (wt + we)) * aTarget 1) : ℝ) := rfl
@[simp] lemma qpClosedFormSol_two (wt we aTilt azMin azMax : ℝ) (haTilt : 0 ≤ aTilt)
    (haz : azMin ≤ azMax) (aTarget : EuclideanSpace ℝ (Fin 3)) : qpClosedFormSol wt we aTilt azMin
      azMax haTilt haz aTarget 2 = (Set.projIcc azMin azMax haz
      ((wt / (wt + we)) * aTarget 2) : ℝ) := rfl
/-- Box feasibility of the closed-form QP solution `qpClosedFormSol`. -/
theorem qpClosedFormSol_feasible (wt we aTilt azMin azMax : ℝ) (haTilt : 0 ≤ aTilt)
    (haz : azMin ≤ azMax) (aTarget : EuclideanSpace ℝ (Fin 3)) :
    IsQPFeasible aTilt azMin azMax
      (qpClosedFormSol wt we aTilt azMin azMax haTilt haz aTarget) := by
  rw [isQPFeasible_iff_mem_Icc]
  exact ⟨(Set.projIcc (-aTilt) aTilt (by linarith) _).2,
    (Set.projIcc (-aTilt) aTilt (by linarith) _).2, (Set.projIcc azMin azMax haz _).2⟩

private lemma norm_sq_eq_sum_fin3 (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sq_sqrt (by positivity)]
  simp only [Real.norm_eq_abs, sq_abs]

/-- Completing-the-square identity for the single-step convex QP objective whenever
`w_t + w_e ≠ 0`. -/
theorem qpObjective_completing_square {wt we : ℝ} (hsum : wt + we ≠ 0)
    (aTarget ad : EuclideanSpace ℝ (Fin 3)) :
    qpObjective wt we aTarget ad =
      (wt + we) * ‖ad - (wt / (wt + we)) • aTarget‖ ^ 2 +
        (wt * we / (wt + we)) * ‖aTarget‖ ^ 2 := by
  rw [qpObjective_apply]; simp_rw [norm_sq_eq_sum_fin3]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hsum]; ring

private lemma sq_sub_projIcc_add_le {a b : ℝ} (hab : a ≤ b) (x : ℝ) {y : ℝ}
    (hy : y ∈ Set.Icc a b) :
    (y - (Set.projIcc a b hab x : ℝ)) ^ 2 + ((Set.projIcc a b hab x : ℝ) - x) ^ 2 ≤
      (y - x) ^ 2 := by
  rcases le_total x a with hxa | hax
  · rw [Set.projIcc_of_le_left hab hxa]
    have hCross : 0 ≤ (y - a) * (a - x) := mul_nonneg (sub_nonneg.mpr hy.1) (sub_nonneg.mpr hxa)
    nlinarith
  · rcases le_total x b with hxb | hbx
    · rw [Set.projIcc_of_mem hab ⟨hax, hxb⟩]; simp
    · rw [Set.projIcc_of_right_le hab hbx]
      have hCross : 0 ≤ (y - b) * (b - x) :=
        mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hy.2) (sub_nonpos.mpr hbx)
      nlinarith

private lemma qpObjective_sub_opt_sq_le {wt we aTilt azMin azMax : ℝ}
    (hwt : 0 < wt) (hwe : 0 ≤ we) (haTilt : 0 ≤ aTilt) (haz : azMin ≤ azMax)
    (aTarget : EuclideanSpace ℝ (Fin 3)) {ad : EuclideanSpace ℝ (Fin 3)}
    (had : IsQPFeasible aTilt azMin azMax ad) :
    let adStar := qpClosedFormSol wt we aTilt azMin azMax haTilt haz aTarget
    (wt + we) * ‖ad - adStar‖ ^ 2 ≤
      qpObjective wt we aTarget ad - qpObjective wt we aTarget adStar := by
  intro adStar
  have hsum : 0 < wt + we := add_pos_of_pos_of_nonneg hwt hwe
  rw [qpObjective_completing_square hsum.ne', qpObjective_completing_square hsum.ne']
  have hadIcc := isQPFeasible_iff_mem_Icc.mp had
  set u := (wt / (wt + we)) • aTarget
  have h0 : (ad 0 - adStar 0) ^ 2 + (adStar 0 - u 0) ^ 2 ≤ (ad 0 - u 0) ^ 2 :=
    sq_sub_projIcc_add_le (by linarith : -aTilt ≤ aTilt) (u 0) hadIcc.1
  have h1 : (ad 1 - adStar 1) ^ 2 + (adStar 1 - u 1) ^ 2 ≤ (ad 1 - u 1) ^ 2 :=
    sq_sub_projIcc_add_le (by linarith : -aTilt ≤ aTilt) (u 1) hadIcc.2.1
  have h2 : (ad 2 - adStar 2) ^ 2 + (adStar 2 - u 2) ^ 2 ≤ (ad 2 - u 2) ^ 2 :=
    sq_sub_projIcc_add_le haz (u 2) hadIcc.2.2
  have hDist : ‖ad - adStar‖ ^ 2 + ‖adStar - u‖ ^ 2 ≤ ‖ad - u‖ ^ 2 := by
    simp_rw [norm_sq_eq_sum_fin3, PiLp.sub_apply]
    change ((ad 0 - adStar 0) ^ 2 + (ad 1 - adStar 1) ^ 2 + (ad 2 - adStar 2) ^ 2) +
      ((adStar 0 - u 0) ^ 2 + (adStar 1 - u 1) ^ 2 + (adStar 2 - u 2) ^ 2) ≤
      (ad 0 - u 0) ^ 2 + (ad 1 - u 1) ^ 2 + (ad 2 - u 2) ^ 2
    linarith
  nlinarith

/-- Global optimality and strict uniqueness of `qpClosedFormSol` over `IsQPFeasible` for
`w_t > 0` and `w_e ≥ 0`. -/
theorem qpClosedFormSol_isUniqueGlobalMin {wt we aTilt azMin azMax : ℝ}
    (hwt : 0 < wt) (hwe : 0 ≤ we) (haTilt : 0 ≤ aTilt) (haz : azMin ≤ azMax)
    (aTarget : EuclideanSpace ℝ (Fin 3)) :
    let adStar := qpClosedFormSol wt we aTilt azMin azMax haTilt haz aTarget
    IsQPFeasible aTilt azMin azMax adStar ∧
      (∀ ad, IsQPFeasible aTilt azMin azMax ad →
        qpObjective wt we aTarget adStar ≤ qpObjective wt we aTarget ad) ∧
      (∀ ad, IsQPFeasible aTilt azMin azMax ad →
        qpObjective wt we aTarget ad = qpObjective wt we aTarget adStar → ad = adStar) := by
  intro adStar
  refine ⟨qpClosedFormSol_feasible wt we aTilt azMin azMax haTilt haz aTarget, ?_, ?_⟩
  · intro ad had
    have hGap : (wt + we) * ‖ad - adStar‖ ^ 2 ≤
        qpObjective wt we aTarget ad - qpObjective wt we aTarget adStar :=
      qpObjective_sub_opt_sq_le hwt hwe haTilt haz aTarget had
    have hPos : 0 ≤ (wt + we) * ‖ad - adStar‖ ^ 2 :=
      mul_nonneg (add_pos_of_pos_of_nonneg hwt hwe).le (sq_nonneg _)
    linarith
  · intro ad had hEq
    have hGap : (wt + we) * ‖ad - adStar‖ ^ 2 ≤
        qpObjective wt we aTarget ad - qpObjective wt we aTarget adStar :=
      qpObjective_sub_opt_sq_le hwt hwe haTilt haz aTarget had
    rw [hEq, sub_self] at hGap
    have hsum : 0 < wt + we := add_pos_of_pos_of_nonneg hwt hwe
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (nonpos_of_mul_nonpos_right hGap hsum) (sq_nonneg _))))

/-- Under interior feasibility of `(w_t / (w_t + w_e)) a_{\mathrm{target}}`, the closed-form QP
solution equals `(w_t / (w_t + w_e)) • a_{\mathrm{target}}` without saturation. -/
theorem qpClosedFormSol_interior_eq {wt we aTilt azMin azMax : ℝ} (haTilt : 0 ≤ aTilt)
    (haz : azMin ≤ azMax) {aTarget : EuclideanSpace ℝ (Fin 3)}
    (hx : |(wt / (wt + we)) * aTarget 0| ≤ aTilt)
    (hy : |(wt / (wt + we)) * aTarget 1| ≤ aTilt)
    (hzMin : azMin ≤ (wt / (wt + we)) * aTarget 2)
    (hzMax : (wt / (wt + we)) * aTarget 2 ≤ azMax) :
    qpClosedFormSol wt we aTilt azMin azMax haTilt haz aTarget = (wt / (wt + we)) • aTarget := by
  ext j; fin_cases j
  · simp [Set.projIcc_of_mem (by linarith : -aTilt ≤ aTilt) (abs_le.mp hx)]
  · simp [Set.projIcc_of_mem (by linarith : -aTilt ≤ aTilt) (abs_le.mp hy)]
  · simp [Set.projIcc_of_mem haz ⟨hzMin, hzMax⟩]

end ConvexQP

/-! ### 4. Tension Feed-Forward, ZYX Attitude PD, and Closed-Loop Controller -/

section ThrustAndAttitudeControl

/-- Clamped altitude thrust command
`f_i = \mathrm{clamp}(m_i (g + a_{d,z}^\star) + T_i^{\mathrm{ff}}, f_{\min}, f_{\max})`. -/
noncomputable def commandedThrust (m g adz Tff fMin fMax : ℝ) (hf : fMin ≤ fMax) : ℝ :=
  Set.projIcc fMin fMax hf (m * (g + adz) + Tff)
lemma commandedThrust_def (m g adz Tff fMin fMax : ℝ) (hf : fMin ≤ fMax) : commandedThrust m g adz
    Tff fMin fMax hf = Set.projIcc fMin fMax hf (m * (g + adz) + Tff) := rfl
@[simp, grind =] lemma commandedThrust_apply (m g adz Tff fMin fMax : ℝ) (hf : fMin ≤ fMax) :
    commandedThrust m g adz Tff fMin fMax hf = Set.projIcc fMin fMax hf (m * (g + adz) + Tff) := rfl
/-- `commandedThrust` always lies in `[f_{\min}, f_{\max}]`. -/
theorem commandedThrust_mem_Icc (m g adz Tff fMin fMax : ℝ) (hf : fMin ≤ fMax) :
    commandedThrust m g adz Tff fMin fMax hf ∈ Set.Icc fMin fMax :=
  (Set.projIcc fMin fMax hf _).2

/-- Whenever `a_{d,z}` satisfies the QP vertical bounds `[a_{z,\min}, a_{z,\max}]` with `m > 0`,
`commandedThrust` equals the exact unclamped affine law `m (g + a_{d,z}) + T_{\mathrm{ff}}`. -/
theorem commandedThrust_eq_unclamped_of_qpVertical {m g adz Tff fMin fMax : ℝ}
    (hm : 0 < m) (hf : fMin ≤ fMax)
    (hmin : qpVerticalMin fMin Tff m g ≤ adz)
    (hmax : adz ≤ qpVerticalMax fMax Tff m g) :
    commandedThrust m g adz Tff fMin fMax hf = m * (g + adz) + Tff := by
  rw [qpVerticalMin_apply] at hmin; rw [qpVerticalMax_apply] at hmax
  have hLow : fMin ≤ m * (g + adz) + Tff := by
    have h2 : fMin - Tff ≤ (g + adz) * m := (div_le_iff₀ hm).mp (by linarith)
    linarith
  have hHigh : m * (g + adz) + Tff ≤ fMax := by
    have h2 : (g + adz) * m ≤ fMax - Tff := (le_div_iff₀ hm).mp (by linarith)
    linarith
  rw [commandedThrust_apply, Set.projIcc_of_mem hf ⟨hLow, hHigh⟩]

/-- Desired pitch angle
`\theta^d_{\mathrm{pitch}} = \mathrm{sat}(a_{d,x}^\star / g, \pm \theta_{\max})`. -/
noncomputable def desiredPitch (adx g thetaMax : ℝ) (htheta : 0 ≤ thetaMax) : ℝ :=
  Set.projIcc (-thetaMax) thetaMax (by linarith) (adx / g)
lemma desiredPitch_def (adx g thetaMax : ℝ) (htheta : 0 ≤ thetaMax) : desiredPitch adx g thetaMax
    htheta = Set.projIcc (-thetaMax) thetaMax (by linarith) (adx / g) := rfl
@[simp, grind =] lemma desiredPitch_apply (adx g thetaMax : ℝ) (htheta : 0 ≤ thetaMax) :
    desiredPitch adx g thetaMax htheta =
      Set.projIcc (-thetaMax) thetaMax (by linarith) (adx / g) := rfl
/-- `desiredPitch` always lies in `[-\theta_{\max}, \theta_{\max}]`. -/
theorem desiredPitch_mem_Icc (adx g thetaMax : ℝ) (htheta : 0 ≤ thetaMax) :
    desiredPitch adx g thetaMax htheta ∈ Set.Icc (-thetaMax) thetaMax :=
  (Set.projIcc (-thetaMax) thetaMax (by linarith) (adx / g)).2
/-- Uniform magnitude bound `|\theta^d_{\mathrm{pitch}}| ≤ \theta_{\max}`. -/
theorem abs_desiredPitch_le (adx g thetaMax : ℝ) (htheta : 0 ≤ thetaMax) :
    |desiredPitch adx g thetaMax htheta| ≤ thetaMax :=
  abs_le.mpr (desiredPitch_mem_Icc adx g thetaMax htheta)
/-- In the small-tilt regime `|a_{d,x} / g| ≤ \theta_{\max}`, `desiredPitch` is `a_{d,x} / g`. -/
theorem desiredPitch_eq_unclamped {adx g thetaMax : ℝ} (htheta : 0 ≤ thetaMax)
    (h : |adx / g| ≤ thetaMax) : desiredPitch adx g thetaMax htheta = adx / g :=
  Subtype.ext_iff.mp (Set.projIcc_of_mem (by linarith) (abs_le.mp h))
/-- `desiredPitch` vanishes at zero horizontal acceleration `a_{d,x} = 0`. -/
theorem desiredPitch_zero (g thetaMax : ℝ) (htheta : 0 ≤ thetaMax) :
    desiredPitch 0 g thetaMax htheta = 0 := by
  rw [desiredPitch_apply, zero_div, projIcc_symm_zero htheta]

/-- Desired roll angle
`\theta^d_{\mathrm{roll}} = \mathrm{sat}(-a_{d,y}^\star / g, \pm \theta_{\max})`. -/
noncomputable def desiredRoll (ady g thetaMax : ℝ) (htheta : 0 ≤ thetaMax) : ℝ :=
  Set.projIcc (-thetaMax) thetaMax (by linarith) (-ady / g)
lemma desiredRoll_def (ady g thetaMax : ℝ) (htheta : 0 ≤ thetaMax) : desiredRoll ady g thetaMax
    htheta = Set.projIcc (-thetaMax) thetaMax (by linarith) (-ady / g) := rfl
@[simp, grind =] lemma desiredRoll_apply (ady g thetaMax : ℝ) (htheta : 0 ≤ thetaMax) :
    desiredRoll ady g thetaMax htheta =
      Set.projIcc (-thetaMax) thetaMax (by linarith) (-ady / g) := rfl
/-- `desiredRoll` always lies in `[-\theta_{\max}, \theta_{\max}]`. -/
theorem desiredRoll_mem_Icc (ady g thetaMax : ℝ) (htheta : 0 ≤ thetaMax) :
    desiredRoll ady g thetaMax htheta ∈ Set.Icc (-thetaMax) thetaMax :=
  (Set.projIcc (-thetaMax) thetaMax (by linarith) (-ady / g)).2
/-- Uniform magnitude bound `|\theta^d_{\mathrm{roll}}| ≤ \theta_{\max}`. -/
theorem abs_desiredRoll_le (ady g thetaMax : ℝ) (htheta : 0 ≤ thetaMax) :
    |desiredRoll ady g thetaMax htheta| ≤ thetaMax :=
  abs_le.mpr (desiredRoll_mem_Icc ady g thetaMax htheta)
/-- In the small-tilt regime `|-a_{d,y} / g| ≤ \theta_{\max}`, `desiredRoll` is `-a_{d,y} / g`. -/
theorem desiredRoll_eq_unclamped {ady g thetaMax : ℝ} (htheta : 0 ≤ thetaMax)
    (h : |-ady / g| ≤ thetaMax) : desiredRoll ady g thetaMax htheta = -ady / g :=
  Subtype.ext_iff.mp (Set.projIcc_of_mem (by linarith) (abs_le.mp h))
/-- `desiredRoll` vanishes at zero horizontal acceleration `a_{d,y} = 0`. -/
theorem desiredRoll_zero (g thetaMax : ℝ) (htheta : 0 ≤ thetaMax) :
    desiredRoll 0 g thetaMax htheta = 0 := by
  rw [desiredRoll_apply, neg_zero, zero_div, projIcc_symm_zero htheta]

/-- Body-to-world ZYX Euler rotation matrix
`R(\phi, \theta, \psi) = R_z(\psi) R_y(\theta) R_x(\phi) ∈ \mathrm{SO}(3)` built from
`Dynamics.rotMatZ`, `Dynamics.rotMatY`, and `Dynamics.rotMatX`. -/
noncomputable def zyxRotationMatrix (roll pitch yaw : ℝ) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨Dynamics.rotMatZ yaw, Dynamics.rotMatZ_mem_specialOrthogonalGroup yaw⟩ *
    ⟨Dynamics.rotMatY pitch, Dynamics.rotMatY_mem_specialOrthogonalGroup pitch⟩ *
    ⟨Dynamics.rotMatX roll, Dynamics.rotMatX_mem_specialOrthogonalGroup roll⟩
lemma zyxRotationMatrix_def (roll pitch yaw : ℝ) :
    (zyxRotationMatrix roll pitch yaw : Matrix (Fin 3) (Fin 3) ℝ) =
      Dynamics.rotMatZ yaw * Dynamics.rotMatY pitch * Dynamics.rotMatX roll := rfl
/-- Orthogonality identity `R^\top R = I` for `zyxRotationMatrix roll pitch yaw`. -/
theorem zyxRotationMatrix_transpose_mul (roll pitch yaw : ℝ) :
    (zyxRotationMatrix roll pitch yaw : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
      (zyxRotationMatrix roll pitch yaw : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using
    Matrix.mem_unitaryGroup_iff'.mp
      (Matrix.mem_specialOrthogonalGroup_iff.mp (zyxRotationMatrix roll pitch yaw).prop).1
/-- Unit-determinant identity `\det R = 1` for `zyxRotationMatrix roll pitch yaw`. -/
theorem zyxRotationMatrix_det (roll pitch yaw : ℝ) :
    (zyxRotationMatrix roll pitch yaw : Matrix (Fin 3) (Fin 3) ℝ).det = 1 :=
  (Matrix.mem_specialOrthogonalGroup_iff.mp (zyxRotationMatrix roll pitch yaw).prop).2
/-- At zero Euler angles, `zyxRotationMatrix 0 0 0` is the identity matrix. -/
@[simp] theorem zyxRotationMatrix_zero : zyxRotationMatrix 0 0 0 = 1 := by
  ext i j; simp [zyxRotationMatrix_def]
/-- Explicit `(2, 0)` entry `- \sin(\mathrm{pitch})` of `zyxRotationMatrix roll pitch yaw`. -/
theorem zyxRotationMatrix_apply_20 (roll pitch yaw : ℝ) :
    (zyxRotationMatrix roll pitch yaw : Matrix (Fin 3) (Fin 3) ℝ) 2 0 = -Real.sin pitch := by
  simp [zyxRotationMatrix_def, Matrix.mul_apply, Fin.sum_univ_three]
/-- Explicit `(2, 1)` entry `\cos(\mathrm{pitch}) \sin(\mathrm{roll})` of
`zyxRotationMatrix roll pitch yaw`. -/
theorem zyxRotationMatrix_apply_21 (roll pitch yaw : ℝ) : (zyxRotationMatrix roll pitch yaw :
    Matrix (Fin 3) (Fin 3) ℝ) 2 1 = Real.cos pitch * Real.sin roll := by
  simp [zyxRotationMatrix_def, Matrix.mul_apply, Fin.sum_univ_three]
/-- Explicit `(2, 2)` entry `\cos(\mathrm{pitch}) \cos(\mathrm{roll})` of
`zyxRotationMatrix roll pitch yaw`. -/
theorem zyxRotationMatrix_apply_22 (roll pitch yaw : ℝ) : (zyxRotationMatrix roll pitch yaw :
    Matrix (Fin 3) (Fin 3) ℝ) 2 2 = Real.cos pitch * Real.cos roll := by
  simp [zyxRotationMatrix_def, Matrix.mul_apply, Fin.sum_univ_three]
/-- World-frame thrust direction `R \hat{e}_3` produced by `zyxRotationMatrix roll pitch yaw`. -/
theorem zyxRotationMatrix_mulVec_unitE3 (roll pitch yaw : ℝ) :
    rotMatMulVec (zyxRotationMatrix roll pitch yaw) unitE3 = WithLp.toLp 2
      ![Real.cos yaw * Real.sin pitch * Real.cos roll + Real.sin yaw * Real.sin roll,
        Real.sin yaw * Real.sin pitch * Real.cos roll - Real.cos yaw * Real.sin roll,
        Real.cos pitch * Real.cos roll] := by
  ext j; fin_cases j <;>
    simp [rotMatMulVec_apply, zyxRotationMatrix_def, Matrix.mulVec, Matrix.mul_apply,
      dotProduct, Fin.sum_univ_three] <;> ring

/-- Extracted ZYX roll angle `\mathrm{atan}(R_{2,1} / R_{2,2})` from `R ∈ \mathrm{SO}(3)`. -/
noncomputable def extractedRoll (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : ℝ :=
  Real.arctan ((R : Matrix (Fin 3) (Fin 3) ℝ) 2 1 / (R : Matrix (Fin 3) (Fin 3) ℝ) 2 2)
lemma extractedRoll_def (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : extractedRoll R =
    Real.arctan ((R : Matrix (Fin 3) (Fin 3) ℝ) 2 1 / (R : Matrix (Fin 3) (Fin 3) ℝ) 2 2) := rfl
/-- At the identity attitude `R = 1`, `extractedRoll 1 = 0`. -/
@[simp] theorem extractedRoll_one : extractedRoll 1 = 0 := by simp [extractedRoll]

/-- `extractedRoll` recovers `roll` on `zyxRotationMatrix roll pitch yaw` whenever
`roll, pitch ∈ (-\pi / 2, \pi / 2)`. -/
theorem extractedRoll_zyxRotationMatrix {roll pitch yaw : ℝ}
    (hroll : roll ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hpitch : pitch ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    extractedRoll (zyxRotationMatrix roll pitch yaw) = roll := by
  rw [extractedRoll_def, zyxRotationMatrix_apply_21, zyxRotationMatrix_apply_22]
  have hCosPitch : Real.cos pitch ≠ 0 := (Real.cos_pos_of_mem_Ioo hpitch).ne'
  rw [mul_div_mul_left _ _ hCosPitch, ← Real.tan_eq_sin_div_cos]
  exact Real.arctan_tan hroll.1 hroll.2

/-- Extracted ZYX pitch angle `\mathrm{atan}(-R_{2,0} / \sqrt{R_{2,1}^2 + R_{2,2}^2})` from
`R ∈ \mathrm{SO}(3)`. -/
noncomputable def extractedPitch (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : ℝ :=
  Real.arctan (-(R : Matrix (Fin 3) (Fin 3) ℝ) 2 0 /
    Real.sqrt ((R : Matrix (Fin 3) (Fin 3) ℝ) 2 1 ^ 2 + (R : Matrix (Fin 3) (Fin 3) ℝ) 2 2 ^ 2))
lemma extractedPitch_def (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : extractedPitch R =
    Real.arctan (-(R : Matrix (Fin 3) (Fin 3) ℝ) 2 0 / Real.sqrt
      ((R : Matrix (Fin 3) (Fin 3) ℝ) 2 1 ^ 2 + (R : Matrix (Fin 3) (Fin 3) ℝ) 2 2 ^ 2)) := rfl
/-- At the identity attitude `R = 1`, `extractedPitch 1 = 0`. -/
@[simp] theorem extractedPitch_one : extractedPitch 1 = 0 := by simp [extractedPitch]

/-- `extractedPitch` recovers `pitch` on `zyxRotationMatrix roll pitch yaw` whenever
`pitch ∈ (-\pi / 2, \pi / 2)`. -/
theorem extractedPitch_zyxRotationMatrix {roll pitch yaw : ℝ}
    (hpitch : pitch ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    extractedPitch (zyxRotationMatrix roll pitch yaw) = pitch := by
  rw [extractedPitch_def, zyxRotationMatrix_apply_20, zyxRotationMatrix_apply_21,
    zyxRotationMatrix_apply_22, neg_neg]
  have hSumSq : (Real.cos pitch * Real.sin roll) ^ 2 + (Real.cos pitch * Real.cos roll) ^ 2 =
      Real.cos pitch ^ 2 := by
    calc (Real.cos pitch * Real.sin roll) ^ 2 + (Real.cos pitch * Real.cos roll) ^ 2
        = Real.cos pitch ^ 2 * (Real.sin roll ^ 2 + Real.cos roll ^ 2) := by ring
      _ = Real.cos pitch ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  rw [hSumSq, Real.sqrt_sq (Real.cos_pos_of_mem_Ioo hpitch).le, ← Real.tan_eq_sin_div_cos]
  exact Real.arctan_tan hpitch.1 hpitch.2

/-- `\mathrm{SO}(3)`-projected yaw error `-(R_{21} - R_{12}) / 2` (in 0-based `Fin 3` coordinates,
`-((R 1 0 - R 0 1) / 2)`). -/
noncomputable def yawProjectedError (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : ℝ :=
  -((R : Matrix (Fin 3) (Fin 3) ℝ) 1 0 - (R : Matrix (Fin 3) (Fin 3) ℝ) 0 1) / 2
lemma yawProjectedError_def (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : yawProjectedError R =
    -((R : Matrix (Fin 3) (Fin 3) ℝ) 1 0 - (R : Matrix (Fin 3) (Fin 3) ℝ) 0 1) / 2 := rfl
@[simp, grind =] lemma yawProjectedError_apply (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    yawProjectedError R = -((R : Matrix (Fin 3) (Fin 3) ℝ) 1 0 -
      (R : Matrix (Fin 3) (Fin 3) ℝ) 0 1) / 2 := rfl
/-- At the identity attitude `R = 1`, `yawProjectedError 1 = 0`. -/
theorem yawProjectedError_one : yawProjectedError 1 = 0 := by simp [yawProjectedError]

/-- On a pure yaw rotation `zyxRotationMatrix 0 0 yaw`, `yawProjectedError` evaluates to
`-Real.sin yaw`. -/
theorem yawProjectedError_zyxRotationMatrix_pureYaw (yaw : ℝ) :
    yawProjectedError (zyxRotationMatrix 0 0 yaw) = -Real.sin yaw := by
  rw [yawProjectedError_apply, zyxRotationMatrix_def]
  simp [Dynamics.rotMatX_zero, Dynamics.rotMatY_zero, Dynamics.rotMatZ_apply]

/-- Uniform bound `|yawProjectedError R| ≤ 1` for every `R ∈ \mathrm{SO}(3)`. -/
theorem abs_yawProjectedError_le_one (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    |yawProjectedError R| ≤ 1 := by
  have hOrth1 : (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (R : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp R.2.1
  have hOrth2 : (R : Matrix (Fin 3) (Fin 3) ℝ) * (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp R.2.1
  have hCol0 : ((R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (R : Matrix (Fin 3) (Fin 3) ℝ)) 0 0 = 1 := by
    rw [hOrth1]; rfl
  have hRow0 : ((R : Matrix (Fin 3) (Fin 3) ℝ) * (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) 0 0 = 1 := by
    rw [hOrth2]; rfl
  rw [Matrix.mul_apply, Fin.sum_univ_three] at hCol0 hRow0
  simp only [Matrix.transpose_apply] at hCol0 hRow0
  have hR10 : |(R : Matrix (Fin 3) (Fin 3) ℝ) 1 0| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    nlinarith [sq_nonneg ((R : Matrix (Fin 3) (Fin 3) ℝ) 0 0),
      sq_nonneg ((R : Matrix (Fin 3) (Fin 3) ℝ) 2 0)]
  have hR01 : |(R : Matrix (Fin 3) (Fin 3) ℝ) 0 1| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    nlinarith [sq_nonneg ((R : Matrix (Fin 3) (Fin 3) ℝ) 0 0),
      sq_nonneg ((R : Matrix (Fin 3) (Fin 3) ℝ) 0 2)]
  rw [yawProjectedError_apply, abs_div, abs_neg, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  linarith [abs_sub ((R : Matrix (Fin 3) (Fin 3) ℝ) 1 0) ((R : Matrix (Fin 3) (Fin 3) ℝ) 0 1)]

/-- Inner-loop per-axis attitude PD torque command saturated coordinatewise to
`[-\tau_{\max}, \tau_{\max}]^3`. -/
noncomputable def attitudeTorqueCmd (kpAtt kdAtt thetaMax tauMax g : ℝ)
    (htheta : 0 ≤ thetaMax) (htau : 0 ≤ tauMax) (ad : EuclideanSpace ℝ (Fin 3))
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (omega : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  let tauRoll := kpAtt * (desiredRoll (ad 1) g thetaMax htheta - extractedRoll R) - kdAtt * omega 0
  let tauPitch :=
    kpAtt * (desiredPitch (ad 0) g thetaMax htheta - extractedPitch R) - kdAtt * omega 1
  let tauYaw := kpAtt * yawProjectedError R - kdAtt * omega 2
  WithLp.toLp 2 ![(Set.projIcc (-tauMax) tauMax (by linarith) tauRoll : ℝ),
    (Set.projIcc (-tauMax) tauMax (by linarith) tauPitch : ℝ),
    (Set.projIcc (-tauMax) tauMax (by linarith) tauYaw : ℝ)]
lemma attitudeTorqueCmd_def (kpAtt kdAtt thetaMax tauMax g : ℝ)
    (htheta : 0 ≤ thetaMax) (htau : 0 ≤ tauMax) (ad : EuclideanSpace ℝ (Fin 3))
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (omega : EuclideanSpace ℝ (Fin 3)) :
    attitudeTorqueCmd kpAtt kdAtt thetaMax tauMax g htheta htau ad R omega =
      let tauRoll :=
        kpAtt * (desiredRoll (ad 1) g thetaMax htheta - extractedRoll R) - kdAtt * omega 0
      let tauPitch :=
        kpAtt * (desiredPitch (ad 0) g thetaMax htheta - extractedPitch R) - kdAtt * omega 1
      WithLp.toLp 2 ![(Set.projIcc (-tauMax) tauMax (by linarith) tauRoll : ℝ),
        (Set.projIcc (-tauMax) tauMax (by linarith) tauPitch : ℝ),
        (Set.projIcc (-tauMax) tauMax (by linarith)
          (kpAtt * yawProjectedError R - kdAtt * omega 2) : ℝ)] := rfl
/-- Every axis of `attitudeTorqueCmd` lies in `[-\tau_{\max}, \tau_{\max}]`. -/
theorem attitudeTorqueCmd_mem_Icc (kpAtt kdAtt thetaMax tauMax g : ℝ)
    (htheta : 0 ≤ thetaMax) (htau : 0 ≤ tauMax)
    (ad : EuclideanSpace ℝ (Fin 3)) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (omega : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    attitudeTorqueCmd kpAtt kdAtt thetaMax tauMax g htheta htau ad R omega j ∈
      Set.Icc (-tauMax) tauMax := by
  fin_cases j <;> exact (Set.projIcc (-tauMax) tauMax (by linarith) _).2
/-- At zero desired acceleration `a_d = 0`, identity attitude `R = 1`, and zero angular rate
`\omega = 0`, `attitudeTorqueCmd` vanishes. -/
@[simp] theorem attitudeTorqueCmd_zero (kpAtt kdAtt thetaMax tauMax g : ℝ)
    (htheta : 0 ≤ thetaMax) (htau : 0 ≤ tauMax) :
    attitudeTorqueCmd kpAtt kdAtt thetaMax tauMax g htheta htau 0 1 0 = 0 := by
  ext j; fin_cases j <;> simp [attitudeTorqueCmd, htheta, htau]

/-- Decentralized baseline three-layer cascade controller `\pi_i` with local tension feed-forward
`T_i^{\mathrm{ff}}(t) = T_i(t)`. -/
noncomputable def baselineCascadeController (gains : CascadeGains)
    (deltaI : EuclideanSpace ℝ (Fin 3)) (m g : ℝ) (hm : 0 < m) (hg : 0 < g) :
    (ℝ → LocalObservation) → ℝ → ℝ × EuclideanSpace ℝ (Fin 3) :=
  fun obs t ↦
    let ob := obs t
    let ep := slotPosError (ob.refPos t) deltaI gains.dRope gains.kSwing gains.sMax
      ob.payloadVel ob.drone.pos
    let aTarget := outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing
      gains.kSwing ep (slotVelError (ob.refVel t) ob.drone.vel) ob.payloadVel 0
    let aTilt := qpTiltCeiling g gains.thetaMax
    let haTilt : 0 ≤ aTilt := (qpTiltCeiling_pos hg gains.thetaMax_mem_Ioo).le
    let azMin := qpVerticalMin gains.fMin ob.tension m g
    let azMax := qpVerticalMax gains.fMax ob.tension m g
    let adStar := qpClosedFormSol gains.wt gains.we aTilt azMin azMax haTilt
      (qpVerticalMin_le_qpVerticalMax hm gains.hfBounds.le) aTarget
    (commandedThrust m g (adStar 2) ob.tension gains.fMin gains.fMax gains.hfBounds.le,
      attitudeTorqueCmd gains.kpAtt gains.kdAtt gains.thetaMax gains.tauMax g
        gains.hThetaMax.1.le gains.hTauMax.le adStar ob.drone.att ob.drone.omega)
lemma baselineCascadeController_def (gains : CascadeGains) (deltaI : EuclideanSpace ℝ (Fin 3))
    (m g : ℝ) (hm : 0 < m) (hg : 0 < g) (obs : ℝ → LocalObservation) (t : ℝ) :
    baselineCascadeController gains deltaI m g hm hg obs t =
      let ob := obs t
      let ep := slotPosError (ob.refPos t) deltaI gains.dRope gains.kSwing gains.sMax
        ob.payloadVel ob.drone.pos
      let aTarget := outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing
        gains.kSwing ep (slotVelError (ob.refVel t) ob.drone.vel) ob.payloadVel 0
      let aTilt := qpTiltCeiling g gains.thetaMax
      let haTilt : 0 ≤ aTilt := (qpTiltCeiling_pos hg gains.thetaMax_mem_Ioo).le
      let azMin := qpVerticalMin gains.fMin ob.tension m g
      let azMax := qpVerticalMax gains.fMax ob.tension m g
      let adStar := qpClosedFormSol gains.wt gains.we aTilt azMin azMax haTilt
        (qpVerticalMin_le_qpVerticalMax hm gains.hfBounds.le) aTarget
      (commandedThrust m g (adStar 2) ob.tension gains.fMin gains.fMax gains.hfBounds.le,
        attitudeTorqueCmd gains.kpAtt gains.kdAtt gains.thetaMax gains.tauMax g
          gains.hThetaMax.1.le gains.hTauMax.le adStar ob.drone.att ob.drone.omega) := rfl

/-- `baselineCascadeController` belongs to the admissible causal local controller class
`\Pi_{\mathrm{loc}}` for all positive vehicle mass `m` and gravity `g`. -/
theorem baselineCascadeController_mem_piLoc (gains : CascadeGains)
    (deltaI : EuclideanSpace ℝ (Fin 3)) (m g : ℝ) (hm : 0 < m) (hg : 0 < g) :
    IsCausalLocalController gains.fMin gains.fMax gains.tauMax
      (baselineCascadeController gains deltaI m g hm hg) := by
  rw [isCausalLocalController_iff]
  refine ⟨fun t ht obs₁ obs₂ hObs ↦ ?_, fun obs t _ ↦ ?_⟩
  · have hEq : obs₁ t = obs₂ t := hObs t ⟨ht, le_rfl⟩
    simp only [baselineCascadeController_def, hEq]
  · rw [isInActuatorSet_iff]
    exact ⟨commandedThrust_mem_Icc _ _ _ _ _ _ gains.hfBounds.le, fun j ↦
      attitudeTorqueCmd_mem_Icc _ _ _ _ _ gains.hThetaMax.1.le gains.hTauMax.le _ _ _ j⟩

/-- General static hover evaluation of `baselineCascadeController` at `v_i = 0`, `v_L = 0`,
`R_i = 1`, `\omega_i = 0`, `p_i = p_L^d(t) + \delta_i + d_{\mathrm{rope}} \hat{e}_3`, and
`T_i = T_0`. -/
theorem baselineCascadeController_hover_general
    (gains : CascadeGains) (deltaI : EuclideanSpace ℝ (Fin 3)) (m g T0 : ℝ)
    (hm : 0 < m) (hg : 0 < g) (obs : ℝ → LocalObservation) (t : ℝ)
    (hPos : (obs t).drone.pos = (obs t).refPos t + deltaI + gains.dRope • unitE3)
    (hVel : (obs t).drone.vel = 0) (hAtt : (obs t).drone.att = 1)
    (hOmega : (obs t).drone.omega = 0) (hPayloadVel : (obs t).payloadVel = 0)
    (hRefVel : (obs t).refVel t = 0) (hTension : (obs t).tension = T0) :
    let azMin := qpVerticalMin gains.fMin T0 m g
    let azMax := qpVerticalMax gains.fMax T0 m g
    let haz : azMin ≤ azMax := qpVerticalMin_le_qpVerticalMax hm gains.hfBounds.le
    baselineCascadeController gains deltaI m g hm hg obs t =
      (commandedThrust m g (Set.projIcc azMin azMax haz 0 : ℝ) T0 gains.fMin gains.fMax
        gains.hfBounds.le, 0) := by
  have hep : slotPosError ((obs t).refPos t) deltaI gains.dRope gains.kSwing gains.sMax
      (obs t).payloadVel (obs t).drone.pos = 0 := by
    rw [slotPosError_def, dynamicSlotPos_def, hPayloadVel, antiSwingShift_zero gains.hSMax,
      add_zero, nominalSlotPos_def, hPos, sub_self]
  have hev : slotVelError ((obs t).refVel t) (obs t).drone.vel = 0 := by
    rw [slotVelError_def, hRefVel, hVel, sub_zero]
  set aTilt := qpTiltCeiling g gains.thetaMax
  have haTilt : 0 ≤ aTilt := (qpTiltCeiling_pos hg gains.thetaMax_mem_Ioo).le
  set azMin := qpVerticalMin gains.fMin T0 m g
  set azMax := qpVerticalMax gains.fMax T0 m g
  have haz : azMin ≤ azMax := qpVerticalMin_le_qpVerticalMax hm gains.hfBounds.le
  set adStar := qpClosedFormSol gains.wt gains.we aTilt azMin azMax haTilt haz 0
  have hadStar0 : adStar 0 = 0 := by
    rw [qpClosedFormSol_zero, PiLp.zero_apply, mul_zero]; exact projIcc_symm_zero haTilt
  have hadStar1 : adStar 1 = 0 := by
    rw [qpClosedFormSol_one, PiLp.zero_apply, mul_zero]; exact projIcc_symm_zero haTilt
  have hadStar2 : adStar 2 = (Set.projIcc azMin azMax haz 0 : ℝ) := by
    rw [qpClosedFormSol_two, PiLp.zero_apply, mul_zero]
  have hTau : attitudeTorqueCmd gains.kpAtt gains.kdAtt gains.thetaMax gains.tauMax g
      gains.hThetaMax.1.le gains.hTauMax.le adStar (obs t).drone.att (obs t).drone.omega = 0 := by
    ext j; fin_cases j <;> simp [attitudeTorqueCmd, hadStar0, hadStar1, hAtt, hOmega,
      gains.hThetaMax.1.le, gains.hTauMax.le]
  rw [baselineCascadeController_def]; dsimp only
  rw [hep, hev, hPayloadVel, outerTargetAccel_zero, hTension]
  exact Prod.ext (congrArg (fun z ↦ commandedThrust m g z T0 gains.fMin gains.fMax
    gains.hfBounds.le) hadStar2) hTau

/-- Closed-form interior static hover formula for `baselineCascadeController`: when the hover
thrust `m g + T_0` lies inside `[f_{\min}, f_{\max}]`, the controller outputs `(m g + T_0, 0)`. -/
theorem baselineCascadeController_hover_formula
    (gains : CascadeGains) (deltaI : EuclideanSpace ℝ (Fin 3)) (m g T0 : ℝ)
    (hm : 0 < m) (hg : 0 < g) (obs : ℝ → LocalObservation) (t : ℝ)
    (hPos : (obs t).drone.pos = (obs t).refPos t + deltaI + gains.dRope • unitE3)
    (hVel : (obs t).drone.vel = 0) (hAtt : (obs t).drone.att = 1)
    (hOmega : (obs t).drone.omega = 0) (hPayloadVel : (obs t).payloadVel = 0)
    (hRefVel : (obs t).refVel t = 0) (hTension : (obs t).tension = T0)
    (hfMin : gains.fMin ≤ m * g + T0) (hfMax : m * g + T0 ≤ gains.fMax) :
    baselineCascadeController gains deltaI m g hm hg obs t = (m * g + T0, 0) := by
  rw [baselineCascadeController_hover_general gains deltaI m g T0 hm hg obs t
    hPos hVel hAtt hOmega hPayloadVel hRefVel hTension]
  have hadz0 : (Set.projIcc (qpVerticalMin gains.fMin T0 m g) (qpVerticalMax gains.fMax T0 m g)
      (qpVerticalMin_le_qpVerticalMax hm gains.hfBounds.le) 0 : ℝ) = 0 := by
    refine Subtype.ext_iff.mp (Set.projIcc_of_mem _ ⟨?_, ?_⟩)
    · rw [qpVerticalMin_apply, sub_nonpos, div_le_iff₀ hm]; linarith
    · rw [qpVerticalMax_apply, sub_nonneg, le_div_iff₀ hm]; linarith
  rw [hadz0, commandedThrust_apply, add_zero,
    Subtype.ext_iff.mp (Set.projIcc_of_mem gains.hfBounds.le ⟨hfMin, hfMax⟩)]

/-- Canonical static hover verification: for `canonicalTransportPlant` (`m = 1.5`, `g = 9.81`,
`N = 5`, `m_L = 10`) and `canonicalCascadeGains`, at nominal tension `T_0 = 19.62` N the controller
outputs `(34.335, 0)` N. -/
theorem canonical_hover_thrust_witness
    (deltaI : EuclideanSpace ℝ (Fin 3)) (obs : ℝ → LocalObservation) (t : ℝ)
    (hPos : (obs t).drone.pos =
      (obs t).refPos t + deltaI + canonicalCascadeGains.dRope • unitE3)
    (hVel : (obs t).drone.vel = 0) (hAtt : (obs t).drone.att = 1)
    (hOmega : (obs t).drone.omega = 0) (hPayloadVel : (obs t).payloadVel = 0)
    (hRefVel : (obs t).refVel t = 0)
    (hTension : (obs t).tension = nominalPerDroneTension 10 9.81 5) :
    baselineCascadeController canonicalCascadeGains deltaI 1.5 9.81
        (by norm_num) (by norm_num) obs t = (34.335, 0) := by
  have hHover := baselineCascadeController_hover_formula canonicalCascadeGains deltaI
    1.5 9.81 (nominalPerDroneTension 10 9.81 5) (by norm_num) (by norm_num) obs t
    hPos hVel hAtt hOmega hPayloadVel hRefVel hTension
    (by simp [canonicalCascadeGains]; norm_num) (by simp [canonicalCascadeGains]; norm_num)
  rw [hHover, canonical_nominalPerDroneTension]; norm_num

end ThrustAndAttitudeControl

end Papers.arxiv_2605_05339
