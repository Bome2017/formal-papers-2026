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
public import Papers.arxiv_2605_05339.HybridISSTheorem
public import Papers.arxiv_2605_05339.HybridLyapunovBridge
public import Papers.arxiv_2605_05339.PlantAndReduction
public import Papers.arxiv_2605_05339.StabilityLemmas

import Mathlib.Analysis.Calculus.Deriv.MeanValue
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
# Robustness Corollaries, Steady-State Tracking, and Multi-Fault Feasibility

Formalization of Remark 3, Corollary 1,
Corollary 2, multi-fault feasibility induction, and the canonical 5-UAV
10 kg dual-fault benchmark witness from Section IV.C of `arXiv:2605.05339v1` (Hajieghrary and
Schmitt, 2026), proved under standard Lean axioms.

## Main declarations

* `unrejectedLoadJumpIncrement`, `ff_off_unrejected_load_jump_comparison`: unrejected load-share
  step when `T_i^{\mathrm{ff}} = T_i` is disabled (`rem:jump-vs-rate`).
* `preFaultSteadyStateBound`, `preFaultSteadyStateBound_pos`, `preFaultSteadyStateBound_sum_le`,
  `preFaultSteadyStateBound_of_equilibrium`, `lemniscateRef_horiz_accel_bound`,
  `canonical_steadyStateBound_approx`: Corollary 1 (`cor:steady-state`, Eq. `ss-bound`) and global
  acceleration bound for the canonical 3D lemniscate reference.
* `robustness_mass_mismatch_invariant`, `robustness_stiffness_drag_absorbed`,
  `robustness_wind_steady_state_gain`: Corollary 2 (`cor:robustness`) along mass, stiffness/drag,
  and wind axes.
* `multiFault_feasibility_induction`, `canonical_fiveDrone_dualFault_witness`: multi-fault
  feasibility by induction and canonical 5-drone 10 kg dual-fault witness.

## Source correspondence

* `Section_IV_Stability_Analysis.tex` (Remark 3, Corollaries 1--2,
  and multi-fault feasibility, lines 314--364).
-/

@[expose] public section

open Filter Matrix Set Topology

namespace Papers.arxiv_2605_05339

/-! ### 1. Feed-Forward Jump-Bound vs. Contraction-Rate Comparison (Remark 3) -/

section JumpVsRate

/-- Post-fault unrejected per-survivor static vertical load step when `T_i^{\mathrm{ff}} = T_i`
is disabled: `m_L g / (N - k) - m_L g / N = (k / (N * (N - k))) * m_L g`. -/
noncomputable def unrejectedLoadJumpIncrement (mL g : ℝ) (N k : ℕ) : ℝ :=
  postFaultLoad mL g N k - nominalPerDroneTension mL g N

@[simp, grind =]
theorem unrejectedLoadJumpIncrement_def (mL g : ℝ) (N k : ℕ) :
    unrejectedLoadJumpIncrement mL g N k = postFaultLoad mL g N k - nominalPerDroneTension mL g N :=
  rfl

/-- Exact algebraic step and positivity comparison: disabling `T_i^{\mathrm{ff}} = T_i` on a drone
of mass `mDrone > 0` carrying payload mass `mL > 0` leaves an unrejected static vertical load step
`(k * mL * g) / (N * (N - k)) > 0` after `1 ≤ k < N` faults, whereas enabling
`T_i^{\mathrm{ff}} = T_i` in the drone translational EOM `mDrone * accZ = f - mDrone * g - T cos 0
+ fwz` leaves zero algebraic tension-cancellation residual `accZ = fwz / mDrone` independently of
`k` and `(N, mL)`. -/
theorem ff_off_unrejected_load_jump_comparison {mDrone mL g : ℝ}
    (hmD : 0 < mDrone) (hmL : 0 < mL) (hg : 0 < g)
    {N k : ℕ} (hk0 : 0 < k) (hkN : k < N) :
    unrejectedLoadJumpIncrement mL g N k =
      ((k : ℝ) * mL * g) / ((N : ℝ) * ((N - k : ℕ) : ℝ)) ∧
    0 < unrejectedLoadJumpIncrement mL g N k ∧
    ∀ (f T accZ fwz : ℝ), f = mDrone * (g + 0) + T →
      mDrone * accZ = f - mDrone * g - T * Real.cos 0 + fwz →
      accZ = fwz / mDrone := by
  have hNPos : 0 < N := lt_trans hk0 hkN
  have hSubPos : 0 < N - k := Nat.sub_pos_of_lt hkN
  have hCastSub : ((N - k : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) := Nat.cast_sub hkN.le
  have hEq : unrejectedLoadJumpIncrement mL g N k =
      ((k : ℝ) * mL * g) / ((N : ℝ) * ((N - k : ℕ) : ℝ)) := by
    rw [unrejectedLoadJumpIncrement_def, postFaultLoad_apply, nominalPerDroneTension_apply]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNPos.ne'
    have hS0 : ((N - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hSubPos.ne'
    rw [hCastSub] at hS0 ⊢
    field_simp [hN0, hS0]
    ring
  have hPos : 0 < unrejectedLoadJumpIncrement mL g N k := by
    rw [hEq]
    positivity
  refine ⟨hEq, hPos, fun f T accZ fwz hf hDyn ↦ ?_⟩
  have hCancel := tension_cancellation_identity (m := mDrone) (g := g) (adz := 0) (f := f)
    (Tff := T) (T := T) (theta := 0) (accZ := accZ) (fwz := fwz) rfl hf hDyn
  have hMulEq : mDrone * accZ = fwz := by simpa [Real.cos_zero] using hCancel
  exact (eq_div_iff hmD.ne').mpr (by simpa [mul_comm] using hMulEq)

end JumpVsRate

/-! ### 2. Pre-Fault Steady-State Tracking Bound (Corollary 1) -/

section SteadyStateTracking

/-- Pre-fault horizontal steady-state tracking bound from Eq. `(ss-bound)`:
`eBar_{p,xy} = (L * A_{xy,max} / g) * (1 - 1 / (2 * zeta^2)) + A_{xy,max} / (kappaQP * kpXY) +
  deltaRem`. -/
noncomputable def preFaultSteadyStateBound
    (L g AxyMax zeta kappaQP kpXY deltaRem : ℝ) : ℝ :=
  (L * AxyMax / g) * (1 - 1 / (2 * zeta ^ 2)) + AxyMax / (kappaQP * kpXY) + deltaRem

@[simp, grind =]
theorem preFaultSteadyStateBound_def
    (L g AxyMax zeta kappaQP kpXY deltaRem : ℝ) :
    preFaultSteadyStateBound L g AxyMax zeta kappaQP kpXY deltaRem =
      (L * AxyMax / g) * (1 - 1 / (2 * zeta ^ 2)) + AxyMax / (kappaQP * kpXY) + deltaRem := rfl

/-- Nonnegativity of `preFaultSteadyStateBound` for physical parameters and `1 ≤ zeta`. -/
theorem preFaultSteadyStateBound_pos
    {L g AxyMax zeta kappaQP kpXY deltaRem : ℝ}
    (hL : 0 < L) (hg : 0 < g) (hA : 0 < AxyMax) (hZeta : 1 ≤ zeta)
    (hKappa : 0 < kappaQP) (hKp : 0 < kpXY) (hDelta : 0 ≤ deltaRem) :
    0 < preFaultSteadyStateBound L g AxyMax zeta kappaQP kpXY deltaRem := by
  rw [preFaultSteadyStateBound_def]
  have hZetaSq : 2 ≤ 2 * zeta ^ 2 := by nlinarith
  have hOneSub : 0 ≤ 1 - 1 / (2 * zeta ^ 2) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  have h1 : 0 ≤ (L * AxyMax / g) * (1 - 1 / (2 * zeta ^ 2)) :=
    mul_nonneg (by positivity) hOneSub
  have h2 : 0 < AxyMax / (kappaQP * kpXY) := by positivity
  linarith

/-- Triangle-inequality composition: if the quasi-static pendulum swing offset is bounded by
`(L * AxyMax / g) * (1 - 1 / (2 * zeta^2))`, the outer-loop PD residual by
`AxyMax / (kappaQP * kpXY)`, and higher-order dynamics by `deltaRem`, their total horizontal
tracking error is bounded by `preFaultSteadyStateBound`. -/
theorem preFaultSteadyStateBound_sum_le
    {eTotal ePend ePD eRem L g AxyMax zeta kappaQP kpXY deltaRem : ℝ}
    (hTri : eTotal ≤ ePend + ePD + eRem)
    (hPend : ePend ≤ (L * AxyMax / g) * (1 - 1 / (2 * zeta ^ 2)))
    (hPD : ePD ≤ AxyMax / (kappaQP * kpXY))
    (hRem : eRem ≤ deltaRem) :
    eTotal ≤ preFaultSteadyStateBound L g AxyMax zeta kappaQP kpXY deltaRem := by
  rw [preFaultSteadyStateBound_def]
  linarith

/-- Equilibrium derivation of `preFaultSteadyStateBound`: at steady horizontal reference
acceleration `aRef`, if the pendulum lag equilibrium `ePendVec` satisfies
`mL * g / L * ePendVec = mL * (1 - 1 / (2 * zeta^2)) • aRef`, the QP-scaled PD slot equilibrium
satisfies `(kappaQP * kpXY) • ePDVec = aRef`, and higher-order residuals satisfy
`‖eRemVec‖ ≤ deltaRem`, then
`‖ePendVec + ePDVec + eRemVec‖ ≤ preFaultSteadyStateBound L g AxyMax zeta kappaQP kpXY deltaRem`.
-/
theorem preFaultSteadyStateBound_of_equilibrium
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L g mL AxyMax zeta kappaQP kpXY deltaRem : ℝ}
    (hL : 0 < L) (hg : 0 < g) (hmL : 0 < mL) (hZeta : 1 ≤ zeta)
    (hKappa : 0 < kappaQP) (hKp : 0 < kpXY)
    {aRef ePendVec ePDVec eRemVec : E}
    (hRef : ‖aRef‖ ≤ AxyMax)
    (hPendEq : (mL * g / L) • ePendVec = (mL * (1 - 1 / (2 * zeta ^ 2))) • aRef)
    (hPDEq : (kappaQP * kpXY) • ePDVec = aRef)
    (hRem : ‖eRemVec‖ ≤ deltaRem) :
    ‖ePendVec + ePDVec + eRemVec‖ ≤
      preFaultSteadyStateBound L g AxyMax zeta kappaQP kpXY deltaRem := by
  have hcPend : mL * g / L ≠ 0 := (by positivity : 0 < mL * g / L).ne'
  have hePendVec : ePendVec = ((L / g) * (1 - 1 / (2 * zeta ^ 2))) • aRef := by
    calc ePendVec = (L / (mL * g)) • ((mL * g / L) • ePendVec) := by
          rw [smul_smul]; field_simp [hmL.ne', hg.ne', hL.ne']; simp
      _ = (L / (mL * g)) • ((mL * (1 - 1 / (2 * zeta ^ 2))) • aRef) := by rw [hPendEq]
      _ = ((L / g) * (1 - 1 / (2 * zeta ^ 2))) • aRef := by
          rw [smul_smul]; congr 1; field_simp [hmL.ne', hg.ne']
  have hcPD : kappaQP * kpXY ≠ 0 := (mul_pos hKappa hKp).ne'
  have hePDVec : ePDVec = (1 / (kappaQP * kpXY)) • aRef := by
    calc ePDVec = (1 / (kappaQP * kpXY)) • ((kappaQP * kpXY) • ePDVec) := by
          rw [smul_smul, one_div_mul_cancel hcPD, one_smul]
      _ = (1 / (kappaQP * kpXY)) • aRef := by rw [hPDEq]
  have hOneSub : 0 ≤ 1 - 1 / (2 * zeta ^ 2) := by
    rw [sub_nonneg, div_le_one (by nlinarith)]; nlinarith
  have hNormPend : ‖ePendVec‖ ≤ (L * AxyMax / g) * (1 - 1 / (2 * zeta ^ 2)) := by
    rw [hePendVec, norm_smul, Real.norm_of_nonneg (mul_nonneg (div_pos hL hg).le hOneSub)]
    calc (L / g) * (1 - 1 / (2 * zeta ^ 2)) * ‖aRef‖
        ≤ (L / g) * (1 - 1 / (2 * zeta ^ 2)) * AxyMax :=
          mul_le_mul_of_nonneg_left hRef (mul_nonneg (div_pos hL hg).le hOneSub)
      _ = (L * AxyMax / g) * (1 - 1 / (2 * zeta ^ 2)) := by ring
  have hNormPD : ‖ePDVec‖ ≤ AxyMax / (kappaQP * kpXY) := by
    rw [hePDVec, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr (mul_pos hKappa hKp).le)]
    calc (1 / (kappaQP * kpXY)) * ‖aRef‖ ≤ (1 / (kappaQP * kpXY)) * AxyMax :=
          mul_le_mul_of_nonneg_left hRef (one_div_nonneg.mpr (mul_pos hKappa hKp).le)
      _ = AxyMax / (kappaQP * kpXY) := by ring
  have hTri : ‖ePendVec + ePDVec + eRemVec‖ ≤ ‖ePendVec‖ + ‖ePDVec‖ + ‖eRemVec‖ :=
    (norm_add_le (ePendVec + ePDVec) eRemVec).trans
      (by linarith [norm_add_le ePendVec ePDVec])
  exact preFaultSteadyStateBound_sum_le hTri hNormPend hNormPD hRem

/-- Explicit first and second time derivatives of the horizontal components `(x(t), y(t))` of
`lemniscateRef`, exact global horizontal acceleration bound
`√(x''(t)^2 + y''(t)^2) ≤ 3 * |a| * (2π / Tref)^2`, and canonical `(a = 3, Tref = 12)` value
`3 * |3| * (2π / 12)^2 = π^2 / 4 ∈ (2.46, 2.475)` explaining `A_{xy,max} ≈ 2.47 m/s^2`. -/
theorem lemniscateRef_horiz_accel_bound {a Tref z0 hz t0 t : ℝ} (hT : Tref ≠ 0) :
    let x1 : ℝ → ℝ := fun u ↦ lemniscateRef a Tref z0 hz t0 u 0
    let y1 : ℝ → ℝ := fun u ↦ lemniscateRef a Tref z0 hz t0 u 1
    let ω := 2 * Real.pi / Tref
    let vx : ℝ → ℝ := fun u ↦
      let φ := lemniscatePhase Tref t0 u
      ω * a * Real.sin φ * (Real.sin φ ^ 2 - 3) / (1 + Real.sin φ ^ 2) ^ 2
    let vy : ℝ → ℝ := fun u ↦
      let φ := lemniscatePhase Tref t0 u
      ω * a * (1 - 3 * Real.sin φ ^ 2) / (1 + Real.sin φ ^ 2) ^ 2
    let ax :=
      let φ := lemniscatePhase Tref t0 t
      ω ^ 2 * a * (-Real.cos φ * (Real.sin φ ^ 4 - 12 * Real.sin φ ^ 2 + 3)) /
        (1 + Real.sin φ ^ 2) ^ 3
    let ay :=
      let φ := lemniscatePhase Tref t0 t
      ω ^ 2 * a * (2 * Real.cos φ * Real.sin φ * (3 * Real.sin φ ^ 2 - 5)) /
        (1 + Real.sin φ ^ 2) ^ 3
    x1 t ^ 2 + y1 t ^ 2 ≤ a ^ 2 ∧
    HasDerivAt x1 (vx t) t ∧
    HasDerivAt y1 (vy t) t ∧
    HasDerivAt vx ax t ∧
    HasDerivAt vy ay t ∧
    Real.sqrt (ax ^ 2 + ay ^ 2) ≤ 3 * |a| * (2 * Real.pi / Tref) ^ 2 ∧
    (3 * |(3 : ℝ)| * (2 * Real.pi / 12) ^ 2 = Real.pi ^ 2 / 4 ∧
      (2.46 : ℝ) < Real.pi ^ 2 / 4 ∧ Real.pi ^ 2 / 4 < 2.475) := by
  intro x1 y1 ω vx vy ax ay
  have hPhiDeriv : ∀ u : ℝ, HasDerivAt (lemniscatePhase Tref t0) ω u := fun u ↦ by
    have h1 : HasDerivAt (fun r ↦ (r - t0) * (2 * Real.pi / Tref)) (1 * (2 * Real.pi / Tref)) u :=
      ((hasDerivAt_id u).sub_const t0).mul_const ω
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)).congr_deriv (one_mul _)
    rw [lemniscatePhase_apply]
    field_simp [hT]
  have hSinDeriv : ∀ u : ℝ,
      HasDerivAt (fun r ↦ Real.sin (lemniscatePhase Tref t0 r))
        (ω * Real.cos (lemniscatePhase Tref t0 u)) u := fun u ↦ by
    have h1 := (Real.hasDerivAt_sin (lemniscatePhase Tref t0 u)).comp u (hPhiDeriv u)
    exact h1.congr_deriv (mul_comm _ _)
  have hCosDeriv : ∀ u : ℝ,
      HasDerivAt (fun r ↦ Real.cos (lemniscatePhase Tref t0 r))
        (-ω * Real.sin (lemniscatePhase Tref t0 u)) u := fun u ↦ by
    have h1 := (Real.hasDerivAt_cos (lemniscatePhase Tref t0 u)).comp u (hPhiDeriv u)
    refine h1.congr_deriv ?_
    ring
  have hDenPos : ∀ u : ℝ, 0 < 1 + Real.sin (lemniscatePhase Tref t0 u) ^ 2 := fun u ↦ by positivity
  have hDenDeriv : ∀ u : ℝ,
      HasDerivAt (fun r ↦ 1 + Real.sin (lemniscatePhase Tref t0 r) ^ 2)
        (2 * ω * Real.sin (lemniscatePhase Tref t0 u) * Real.cos (lemniscatePhase Tref t0 u)) u :=
    fun u ↦ by
      have hSq : HasDerivAt (fun r ↦ Real.sin (lemniscatePhase Tref t0 r) ^ 2)
          (2 * Real.sin (lemniscatePhase Tref t0 u) ^ 1 *
            (ω * Real.cos (lemniscatePhase Tref t0 u))) u :=
        (hSinDeriv u).pow 2
      have h1 := (hasDerivAt_const u (1 : ℝ)).add hSq
      refine h1.congr_deriv ?_
      ring
  have hX1Eq : x1 = fun u ↦ a * Real.cos (lemniscatePhase Tref t0 u) /
      (1 + Real.sin (lemniscatePhase Tref t0 u) ^ 2) := by
    ext u; simp [x1, lemniscateRef_apply]
  have hY1Eq : y1 = fun u ↦
      a * Real.sin (lemniscatePhase Tref t0 u) * Real.cos (lemniscatePhase Tref t0 u) /
        (1 + Real.sin (lemniscatePhase Tref t0 u) ^ 2) := by
    ext u; simp [y1, lemniscateRef_apply]
  have hxDeriv : HasDerivAt x1 (vx t) t := by
    rw [hX1Eq]
    have hNum : HasDerivAt (fun r ↦ a * Real.cos (lemniscatePhase Tref t0 r))
        (a * (-ω * Real.sin (lemniscatePhase Tref t0 t))) t :=
      (hCosDeriv t).const_mul a
    have hQ := hNum.div (hDenDeriv t) (hDenPos t).ne'
    refine hQ.congr_deriv ?_
    dsimp only [vx]
    set φ := lemniscatePhase Tref t0 t
    have hc2 : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := by linarith [Real.sin_sq_add_cos_sq φ]
    have hDNe : 1 + Real.sin φ ^ 2 ≠ 0 := (hDenPos t).ne'
    rw [div_eq_div_iff (pow_ne_zero 2 hDNe) (pow_ne_zero 2 hDNe)]
    have hAlg : (a * (-ω * Real.sin φ) * (1 + Real.sin φ ^ 2) -
          a * Real.cos φ * (2 * ω * Real.sin φ * Real.cos φ)) * (1 + Real.sin φ ^ 2) ^ 2 =
        (a * (-ω * Real.sin φ) * (1 + Real.sin φ ^ 2) -
          2 * ω * a * Real.sin φ * Real.cos φ ^ 2) * (1 + Real.sin φ ^ 2) ^ 2 := by ring
    rw [hAlg, hc2]
    ring
  have hyDeriv : HasDerivAt y1 (vy t) t := by
    rw [hY1Eq]
    have hNum : HasDerivAt
        (fun r ↦ a * Real.sin (lemniscatePhase Tref t0 r) * Real.cos (lemniscatePhase Tref t0 r))
        (a * (ω * Real.cos (lemniscatePhase Tref t0 t)) * Real.cos (lemniscatePhase Tref t0 t) +
          a * Real.sin (lemniscatePhase Tref t0 t) *
            (-ω * Real.sin (lemniscatePhase Tref t0 t))) t :=
      ((hSinDeriv t).const_mul a).mul (hCosDeriv t)
    have hQ := hNum.div (hDenDeriv t) (hDenPos t).ne'
    refine hQ.congr_deriv ?_
    dsimp only [vy]
    set φ := lemniscatePhase Tref t0 t
    have hc2 : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := by linarith [Real.sin_sq_add_cos_sq φ]
    have hDNe : 1 + Real.sin φ ^ 2 ≠ 0 := (hDenPos t).ne'
    rw [div_eq_div_iff (pow_ne_zero 2 hDNe) (pow_ne_zero 2 hDNe)]
    have hAlg : ((a * (ω * Real.cos φ) * Real.cos φ + a * Real.sin φ * (-ω * Real.sin φ)) *
            (1 + Real.sin φ ^ 2) -
          a * Real.sin φ * Real.cos φ * (2 * ω * Real.sin φ * Real.cos φ)) *
            (1 + Real.sin φ ^ 2) ^ 2 =
        ((a * ω * Real.cos φ ^ 2 - a * ω * Real.sin φ ^ 2) * (1 + Real.sin φ ^ 2) -
          2 * a * ω * Real.sin φ ^ 2 * Real.cos φ ^ 2) * (1 + Real.sin φ ^ 2) ^ 2 := by ring
    rw [hAlg, hc2]
    ring
  have haxDeriv : HasDerivAt vx ax t := by
    have hNum : HasDerivAt
        (fun r ↦ ω * a * Real.sin (lemniscatePhase Tref t0 r) *
          (Real.sin (lemniscatePhase Tref t0 r) ^ 2 - 3))
        (ω * a * (ω * Real.cos (lemniscatePhase Tref t0 t)) *
            (Real.sin (lemniscatePhase Tref t0 t) ^ 2 - 3) +
          ω * a * Real.sin (lemniscatePhase Tref t0 t) *
            (2 * Real.sin (lemniscatePhase Tref t0 t) ^ 1 *
              (ω * Real.cos (lemniscatePhase Tref t0 t)))) t := by
      have hS1 := (hSinDeriv t).const_mul (ω * a)
      have hS2 := ((hSinDeriv t).pow 2).sub_const 3
      exact hS1.mul hS2
    have hDen2 : HasDerivAt (fun r ↦ (1 + Real.sin (lemniscatePhase Tref t0 r) ^ 2) ^ 2)
        (2 * (1 + Real.sin (lemniscatePhase Tref t0 t) ^ 2) ^ 1 *
          (2 * ω * Real.sin (lemniscatePhase Tref t0 t) *
            Real.cos (lemniscatePhase Tref t0 t))) t :=
      (hDenDeriv t).pow 2
    have hQ := hNum.div hDen2 (pow_ne_zero 2 (hDenPos t).ne')
    refine hQ.congr_deriv ?_
    dsimp only [ax]
    set φ := lemniscatePhase Tref t0 t
    have hDNe : 1 + Real.sin φ ^ 2 ≠ 0 := (hDenPos t).ne'
    field_simp [hDNe]
    ring
  have hayDeriv : HasDerivAt vy ay t := by
    have hNum : HasDerivAt
        (fun r ↦ ω * a * (1 - 3 * Real.sin (lemniscatePhase Tref t0 r) ^ 2))
        (ω * a * (-(3 * (2 * Real.sin (lemniscatePhase Tref t0 t) ^ 1 *
          (ω * Real.cos (lemniscatePhase Tref t0 t)))))) t := by
      have hSq := ((hSinDeriv t).pow 2).const_mul 3
      have hSub := (hasDerivAt_const t (1 : ℝ)).sub hSq
      refine (hSub.const_mul (ω * a)).congr_deriv ?_
      ring
    have hDen2 : HasDerivAt (fun r ↦ (1 + Real.sin (lemniscatePhase Tref t0 r) ^ 2) ^ 2)
        (2 * (1 + Real.sin (lemniscatePhase Tref t0 t) ^ 2) ^ 1 *
          (2 * ω * Real.sin (lemniscatePhase Tref t0 t) *
            Real.cos (lemniscatePhase Tref t0 t))) t :=
      (hDenDeriv t).pow 2
    have hQ := hNum.div hDen2 (pow_ne_zero 2 (hDenPos t).ne')
    refine hQ.congr_deriv ?_
    dsimp only [ay]
    set φ := lemniscatePhase Tref t0 t
    have hDNe : 1 + Real.sin φ ^ 2 ≠ 0 := (hDenPos t).ne'
    field_simp [hDNe]
    ring
  have hBound : Real.sqrt (ax ^ 2 + ay ^ 2) ≤ 3 * |a| * (2 * Real.pi / Tref) ^ 2 := by
    set φ := lemniscatePhase Tref t0 t
    set u := Real.sin φ ^ 2
    have hu0 : 0 ≤ u := sq_nonneg _
    have hu1 : u ≤ 1 := by
      have h1 := Real.sin_sq_le_one φ
      dsimp only [u]; linarith
    have hc2 : Real.cos φ ^ 2 = 1 - u := by
      dsimp only [u]; linarith [Real.sin_sq_add_cos_sq φ]
    have hDPos : 0 < 1 + u := by linarith
    have hIdNum :
        9 * (1 + u) ^ 6 - (1 - u) * ((u ^ 2 - 12 * u + 3) ^ 2 + 4 * u * (3 * u - 5) ^ 2) =
          u * (u + 1) ^ 3 * (9 * u ^ 2 + 28 * u + 35) := by ring
    have hIdNonneg : 0 ≤ u * (u + 1) ^ 3 * (9 * u ^ 2 + 28 * u + 35) := by positivity
    have hRatioLe :
        (1 - u) * ((u ^ 2 - 12 * u + 3) ^ 2 + 4 * u * (3 * u - 5) ^ 2) ≤ 9 * (1 + u) ^ 6 := by
      linarith
    have hAccelSq : ax ^ 2 + ay ^ 2 ≤ (3 * |a| * ω ^ 2) ^ 2 := by
      have hEq : ax ^ 2 + ay ^ 2 =
          ω ^ 4 * a ^ 2 *
            ((1 - u) * ((u ^ 2 - 12 * u + 3) ^ 2 + 4 * u * (3 * u - 5) ^ 2)) / (1 + u) ^ 6 := by
        have hAxSq : ax ^ 2 =
            ω ^ 4 * a ^ 2 * (Real.cos φ ^ 2 * (u ^ 2 - 12 * u + 3) ^ 2) / (1 + u) ^ 6 := by
          dsimp only [ax, φ, u]
          rw [div_pow, ← pow_mul]
          ring
        have hAySq : ay ^ 2 =
            ω ^ 4 * a ^ 2 * (Real.cos φ ^ 2 * (4 * u * (3 * u - 5) ^ 2)) / (1 + u) ^ 6 := by
          dsimp only [ay, φ, u]
          rw [div_pow, ← pow_mul]
          ring
        rw [hAxSq, hAySq, hc2]
        ring
      have hSqRhs : (3 * |a| * ω ^ 2) ^ 2 = ω ^ 4 * a ^ 2 * 9 := by
        rw [mul_pow, mul_pow, sq_abs]
        ring
      rw [hEq, hSqRhs, div_le_iff₀ (pow_pos hDPos 6)]
      have hMul := mul_le_mul_of_nonneg_left hRatioLe (by positivity : 0 ≤ ω ^ 4 * a ^ 2)
      linarith
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    simpa only [ω] using hAccelSq
  have hCanEq : 3 * |(3 : ℝ)| * (2 * Real.pi / 12) ^ 2 = Real.pi ^ 2 / 4 := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    ring
  have hCanLow : (2.46 : ℝ) < Real.pi ^ 2 / 4 := by
    have hPi := Real.pi_gt_d4
    have hPi0 := Real.pi_pos
    nlinarith
  have hCanUp : Real.pi ^ 2 / 4 < 2.475 := by
    have hPi := Real.pi_lt_d4
    have hPi0 := Real.pi_pos
    nlinarith
  exact ⟨lemniscateRef_horiz_sq_le a Tref z0 hz t0 t, hxDeriv, hyDeriv, haxDeriv, hayDeriv,
    hBound, hCanEq, hCanLow, hCanUp⟩

/-- Canonical evaluation of Corollary 1 (`\eqref{eq:ss-bound}`): at
`L = 1.25`, `g = 9.81`, `A_{xy,max} = 2.47`, `zeta = 1.12`, `kappaQP = 50 / 51`, `kpXY = 30`,
and `deltaRem = 0`, `preFaultSteadyStateBound` evaluates within `0.006` of `0.27` m. -/
theorem canonical_steadyStateBound_approx :
    |preFaultSteadyStateBound 1.25 9.81 2.47 1.12 (50 / 51) 30 0 - 0.27| < 0.006 := by
  rw [preFaultSteadyStateBound_def, abs_sub_lt_iff]
  constructor <;> norm_num

end SteadyStateTracking

/-! ### 3. Four-Axis Robustness (Corollary 2) and Multi-Fault Feasibility -/

section RobustnessAndFeasibility

/-- Corollary 2 (i) — Payload mass mismatch invariance: given two transport plants `P1` and `P2`
sharing `(N, mDrone, g)` while carrying arbitrary positive payload masses `P1.mPayload` and
`P2.mPayload`, `baselineCascadeController` commands identical thrust and torque `(f_i, τ_i)` on
any local observation `obs` (since `T_i^{\mathrm{ff}} = T_i` uses measured rope tension rather
than `m_L`), and on the interior QP domain both plants induce the exact same QP-scaled closed-loop
altitude error ODE `ζ_z' = companionMatrix2 (κ_QP * kpZ) (κ_QP * kdZ) *ᵥ ζ_z + ![0, d_z]` with
`m_L`-independent spectral decay rate. -/
theorem robustness_mass_mismatch_invariant
    (P1 P2 : TransportPlant)
    (hN : P1.N = P2.N)
    (hmDrone : ∀ i : Fin P1.N, P1.mDrone i = P2.mDrone (i.cast hN))
    (hg : P1.g = P2.g)
    (gains : CascadeGains)
    (deltaI : Fin P1.N → EuclideanSpace ℝ (Fin 3))
    (i : Fin P1.N) :
    let i2 : Fin P2.N := i.cast hN
    let pi1 := baselineCascadeController gains (deltaI i) (P1.mDrone i) P1.g (P1.hmDrone i) P1.hg
    let pi2 := baselineCascadeController gains (deltaI i) (P2.mDrone i2) P2.g (P2.hmDrone i2) P2.hg
    (∀ (obs : ℝ → LocalObservation) (t : ℝ), pi1 obs t = pi2 obs t) ∧
    (∀ (pRef vRef pDrone vDrone vL Tvec wDrone : ℝ → EuclideanSpace ℝ (Fin 3))
      (att : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (omega : ℝ → EuclideanSpace ℝ (Fin 3))
      (t : ℝ) (aRef vDot : EuclideanSpace ℝ (Fin 3)) (theta : ℝ)
      (obs : ℝ → LocalObservation),
      HasDerivAt pRef (vRef t) t →
      HasDerivAt vRef aRef t →
      HasDerivAt pDrone (vDrone t) t →
      HasDerivAt vDrone vDot t →
      (∀ s, obs s = ⟨⟨pDrone s, vDrone s, att s, omega s⟩, cableTension (Tvec s),
        vL s, pRef, vRef⟩) →
      IsDroneTranslationalEOM (P2.mDrone i2) P2.g vDot (pi2 obs t).1 (att t) (Tvec t) (wDrone t) →
      Tvec t 2 = cableTension (Tvec t) * Real.cos theta →
      (let ep := slotPosError (pRef t) (deltaI i) gains.dRope gains.kSwing gains.sMax
          (vL t) (pDrone t)
       let ev := slotVelError (vRef t) (vDrone t)
       let aTarget := outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing
          gains.kSwing ep ev (vL t) 0
       let kappaQP := qpTrackingWeightRatio gains.wt gains.we
       |kappaQP * aTarget 0| ≤ qpTiltCeiling P1.g gains.thetaMax ∧
       |kappaQP * aTarget 1| ≤ qpTiltCeiling P1.g gains.thetaMax ∧
       qpVerticalMin gains.fMin (cableTension (Tvec t)) (P1.mDrone i) P1.g ≤
          kappaQP * aTarget 2 ∧
       kappaQP * aTarget 2 ≤
          qpVerticalMax gains.fMax (cableTension (Tvec t)) (P1.mDrone i) P1.g) →
      let ep : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦
        slotPosError (pRef s) (deltaI i) gains.dRope gains.kSwing gains.sMax (vL s) (pDrone s)
      let ev : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ slotVelError (vRef s) (vDrone s)
      let kappaQP := qpTrackingWeightRatio gains.wt gains.we
      let dZ : ℝ := aRef 2 - (cableTension (Tvec t) * (1 - Real.cos theta) -
        (pi1 obs t).1 * (1 - (att t : Matrix (Fin 3) (Fin 3) ℝ) 2 2) + wDrone t 2) / (P1.mDrone i)
      HasDerivAt (fun s ↦ ![ep s 2, ev s 2])
        (companionMatrix2 (kappaQP * gains.kpZ) (kappaQP * gains.kdZ) *ᵥ
          ![ep t 2, ev t 2] + ![0, dZ]) t) := by
  intro i2 pi1 pi2
  have hmEq : P1.mDrone i = P2.mDrone i2 := hmDrone i
  have hPiEq : ∀ (obs : ℝ → LocalObservation) (t : ℝ), pi1 obs t = pi2 obs t := fun obs t ↦ by
    dsimp only [pi1, pi2]
    rw [baselineCascadeController_def, baselineCascadeController_def]
    simp only [hmEq, hg]
  refine ⟨hPiEq, fun pRef vRef pDrone vDrone vL Tvec wDrone att omega t aRef vDot theta obs
    hPRef hVRef hPDrone hVDrone hObs hEOM2 hTensZ hQPInt ↦ ?_⟩
  have hEOM1 : IsDroneTranslationalEOM (P1.mDrone i) P1.g vDot (pi1 obs t).1
      (att t) (Tvec t) (wDrone t) := by
    rw [isDroneTranslationalEOM_iff] at hEOM2 ⊢
    rwa [hmEq, hg, hPiEq obs t]
  exact closedLoop_altitude_error_ode_qpScaled gains (deltaI i) (P1.mDrone i) P1.g
    (P1.hmDrone i) P1.hg pRef vRef pDrone vDrone vL Tvec wDrone att omega t aRef vDot theta
    hPRef hVRef hPDrone hVDrone obs hObs hEOM1 hTensZ hQPInt

/-- Corollary 2 (ii) — Stiffness and drag mismatches absorbed into the practical/slack envelope of
`IsHybridPracticalISSConclusion` without degrading the dwell-cycle contraction factor
`ρ = dwellContraction α_min τ_pend ∈ (0, 1)` or exponential decay rate `λ = α_min / 2`: for any
`0 ≤ eta ≤ etaMax` (including `eta = 0` and `etaMax = 0`), the reduction error increment
`reductionC1 mBead cs ks Nb wMax * δ + reductionC2 ks Nb wMax tauSlackMax * eta` splits cleanly
into the timescale floor `C1 * δ ≥ 0` and the class-$\mathcal{K}$ slack term `γ_η(eta) + C2 * eta`,
yielding a valid `IsHybridPracticalISSConclusion` at the exact same `(β, γW, γQ, λ, ρ)` for both
`xiNorm` and full bead-chain tension `Ttrue`. -/
theorem robustness_stiffness_drag_absorbed
    {N F : ℕ} {tStar : Fin F → ℝ} {iStar : Fin F → Fin N}
    {tPickup T wBound qBound eta etaMax alphaMin L g : ℝ}
    {ep ev : Fin N → ℝ → EuclideanSpace ℝ (Fin 3)} {epsT : Fin N → ℝ → ℝ}
    {Vpre : ℕ → ℝ}
    {Tvec Ttrue : Fin N → ℝ → EuclideanSpace ℝ (Fin 3)} {Tqs : Fin N → ℝ → ℝ}
    {β : ℝ → ℝ → ℝ} {γW γQ γEta : ℝ → ℝ} {eFloor Γf cDwell TOvershoot TFloor : ℝ}
    {mBead cs ks tauSlackMax : ℝ} {Nb : ℕ}
    (hL : 0 < L) (hg : 0 < g) (hAlpha : 0 < alphaMin)
    (hm : 0 < mBead) (hcs : 0 < cs) (hks : 0 < ks)
    (hw : 0 ≤ wBound) (htau : 0 ≤ tauSlackMax)
    (hEta0 : 0 ≤ eta) (hEtaLe : eta ≤ etaMax)
    (hRedDiff : ∀ i t, t ∈ Set.Icc tPickup T →
      |cableTension (Ttrue i t) - cableTension (Tvec i t)| ≤
        reductionC1 mBead cs ks Nb wBound *
          timescaleRatio (ropeTimescale mBead ks) (pendulumPeriod L g) +
        reductionC2 ks Nb wBound tauSlackMax * eta)
    (hISS : IsHybridPracticalISSConclusion N F tStar iStar tPickup T wBound qBound eta
      (alphaMin / 2) (dwellContraction alphaMin (pendulumPeriod L g))
      (trajectoryErrorNorm N F tStar iStar ep ev epsT) Vpre Tvec Tqs
      β γW γQ γEta eFloor Γf cDwell TOvershoot TFloor) :
    let xiNorm := trajectoryErrorNorm N F tStar iStar ep ev epsT
    let delta := timescaleRatio (ropeTimescale mBead ks) (pendulumPeriod L g)
    let C1 := reductionC1 mBead cs ks Nb wBound
    let C2 := reductionC2 ks Nb wBound tauSlackMax
    let rho := dwellContraction alphaMin (pendulumPeriod L g)
    0 < rho ∧ rho < 1 ∧ 0 < C1 ∧ 0 < C2 ∧ 0 ≤ C1 * delta ∧
    C1 * delta + C2 * eta ≤ C1 * delta + C2 * etaMax ∧
    IsHybridPracticalISSConclusion N F tStar iStar tPickup T wBound qBound eta
      (alphaMin / 2) rho
      (fun t ↦ xiNorm t + C1 * delta + C2 * eta) Vpre Ttrue Tqs
      β γW γQ (fun r ↦ γEta r + C2 * r) (eFloor + C1 * delta) Γf cDwell
      TOvershoot (TFloor + C1 * delta + C2 * eta) := by
  intro xiNorm delta C1 C2 rho
  obtain ⟨hRho0, hRho1⟩ := dwellContraction_mem_Ioo hAlpha (pendulumPeriod_pos hL hg)
  have hC1Pos : 0 < C1 := reductionC1_pos hm hcs hks hw Nb
  have hC2Pos : 0 < C2 := reductionC2_pos hks hw htau Nb
  have hDeltaPos : 0 < delta :=
    timescaleRatio_pos (ropeTimescale_pos hm hks) (pendulumPeriod_pos hL hg)
  have hC1DeltaNn : 0 ≤ C1 * delta := mul_nonneg hC1Pos.le hDeltaPos.le
  have hC2EtaNn : 0 ≤ C2 * eta := mul_nonneg hC2Pos.le hEta0
  have hEtaMono : C1 * delta + C2 * eta ≤ C1 * delta + C2 * etaMax :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hEtaLe hC2Pos.le)
  obtain ⟨⟨hKL, hRKL, hKW, hKQ, hKEta, heFloor, hΓf, hLam, hEnv⟩,
    hDwell, hTOv, hTFl, hTens⟩ := hISS
  let γEtaAug : ℝ → ℝ := fun r ↦ γEta r + C2 * r
  have hKEtaAug : ODE.IsClassK γEtaAug := hKEta.add (ODE.isClassK_mul_left hC2Pos)
  refine ⟨hRho0, hRho1, hC1Pos, hC2Pos, hC1DeltaNn, hEtaMono, ⟨⟨hKL, hRKL, hKW, hKQ, hKEtaAug,
    add_nonneg heFloor hC1DeltaNn, hΓf, hLam, fun t ht ↦ ?_⟩, hDwell,
    hTOv, add_nonneg (add_nonneg hTFl hC1DeltaNn) hC2EtaNn, fun t ht i hi ↦ ?_⟩⟩
  · obtain ⟨ht0, hXi⟩ := hEnv t ht
    refine ⟨ht0, ?_⟩
    have hXi0Nn : 0 ≤ xiNorm tPickup := stackedErrorNorm_nonneg _ _ _
    have hBetaMono : β (xiNorm tPickup) (t - tPickup) ≤
        β (xiNorm tPickup + C1 * delta + C2 * eta) (t - tPickup) :=
      (hKL.isClassK_left (sub_nonneg.mpr ht.1)).monotoneOn hXi0Nn
        (add_nonneg (add_nonneg hXi0Nn hC1DeltaNn) hC2EtaNn) (by linarith)
    dsimp only [γEtaAug]
    linarith
  · have hTri : |cableTension (Ttrue i t) - Tqs i t| ≤
        |cableTension (Ttrue i t) - cableTension (Tvec i t)| +
          |cableTension (Tvec i t) - Tqs i t| := by
      have hEq : cableTension (Ttrue i t) - Tqs i t =
          (cableTension (Ttrue i t) - cableTension (Tvec i t)) +
            (cableTension (Tvec i t) - Tqs i t) := by ring
      rw [hEq]
      exact abs_add_le _ _
    have h1 := hRedDiff i t ht
    have h2 := hTens t ht i hi
    dsimp only [C1, delta, C2] at h1 hTri h2 ⊢
    linarith

/-- Corollary 2 (iii) — Steady-state wind disturbance rejection gain `1 / K_p^{xy}`: at the
horizontal outer-loop equilibrium `K_p^{xy} e_p + w / m_i = 0`, normalized by `1`, the steady-state
tracking offset due to wind `‖w‖ ≤ wBound` is bounded by `wBound / (m_i * K_p^{xy})`. -/
theorem robustness_wind_steady_state_gain
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m kpXY wBound : ℝ} (hm : 0 < m) (hKp : 0 < kpXY)
    {ep w : E} (hw : ‖w‖ ≤ wBound) (hEq : (m * kpXY) • ep + w = 0) :
    ‖ep‖ ≤ wBound / (m * kpXY) := by
  have hmKpPos : 0 < m * kpXY := mul_pos hm hKp
  have hEpEq : ep = (-(1 / (m * kpXY))) • w := by
    have h1 : (m * kpXY) • ep = -w := eq_neg_of_add_eq_zero_left hEq
    calc ep = (1 / (m * kpXY)) • ((m * kpXY) • ep) := by
          rw [smul_smul, one_div_mul_cancel hmKpPos.ne', one_smul]
      _ = (1 / (m * kpXY)) • (-w) := by rw [h1]
      _ = (-(1 / (m * kpXY))) • w := by rw [smul_neg, neg_smul]
  rw [hEpEq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (one_div_nonneg.mpr hmKpPos.le)]
  calc (1 / (m * kpXY)) * ‖w‖ ≤ (1 / (m * kpXY)) * wBound :=
        mul_le_mul_of_nonneg_left hw (one_div_nonneg.mpr hmKpPos.le)
    _ = wBound / (m * kpXY) := by ring

/-- Multi-fault inductive feasibility: whenever `F ≤ N - 2`, the cumulative actuator-margin
condition `HasActuatorMargin mL g kappaAct fMax N F` propagates monotonically to all intermediate
stages `k ≤ F`, and `Vpre k ≤ Vpre 0 + cDwell / (1 - ρ)` holds for every fault cycle `k < F`. -/
theorem multiFault_feasibility_induction
    {mL g kappaAct fMax : ℝ} (hmL : 0 ≤ mL) (hg : 0 ≤ g)
    {N F : ℕ} (hF : F ≤ N - 2) (hN : 2 ≤ N)
    (hMarginTop : HasActuatorMargin mL g kappaAct fMax N F)
    {rho cDwell : ℝ} (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) (hc : 0 ≤ cDwell)
    (Vpre : ℕ → ℝ) (hV0 : 0 ≤ Vpre 0)
    (hStep : ∀ k, k + 1 < F → Vpre (k + 1) ≤ rho * Vpre k + cDwell) :
    (∀ k, k ≤ F → HasActuatorMargin mL g kappaAct fMax N k) ∧
      (∀ k, k < F → Vpre k ≤ Vpre 0 + cDwell / (1 - rho)) := by
  have hFN : F < N := by omega
  refine ⟨fun k hk ↦ HasActuatorMargin.mono_faults hmL hg hk hFN hMarginTop, fun k hk ↦ ?_⟩
  exact (multiFault_lyapunov_uniform_bound F Vpre hrho0 hrho1 hV0 hc hStep k hk).2

/-- Canonical 5-UAV 10 kg dual-fault (`V4`: `F = 2`, `t1 = 12 s`, `t2 = 17 s`) feasibility and
contraction witness combining `canonicalTransportPlant`, `canonicalDualFaultSchedule`,
`canonical_hasActuatorMargin`, `canonical_pendulum_overdamped`, and
`canonical_dwellContraction_approx`. -/
theorem canonical_fiveDrone_dualFault_witness :
    let P := canonicalTransportPlant
    let σ := canonicalDualFaultSchedule
    σ.tStar 0 = 12 ∧ σ.tStar 1 = 17 ∧
    (∀ k : ℕ, k ≤ 2 → HasActuatorMargin P.mPayload P.g P.kappaAct P.fMax P.N k) ∧
    (∀ t : ℝ, 2 ≤ (survivorSetAt P.N 2 σ.tStar σ.iStar t).card) ∧
    dwellContraction (modalDecayRate 30 15) (pendulumPeriod P.L P.g) < 0.006 ∧
    (1.12 : ℝ) <
      pendulumDampingRatio (antiSwingDamping P.mPayload P.g 0.8 P.L) P.mPayload
        (pendulumNatFreq P.g P.L) := by
  intro P σ
  have hTop : HasActuatorMargin P.mPayload P.g P.kappaAct P.fMax P.N 2 := by
    simpa [P] using canonical_hasActuatorMargin
  have hMono : ∀ k : ℕ, k ≤ 2 → HasActuatorMargin P.mPayload P.g P.kappaAct P.fMax P.N k :=
    fun k hk ↦ HasActuatorMargin.mono_faults P.hmPayload.le P.hg.le hk (by decide) hTop
  have hDamp := (canonical_pendulum_overdamped (Ns := 3) (by decide)).2.2.2.1
  have hRho := canonical_dwellContraction_approx.2.1
  refine ⟨rfl, rfl, hMono, fun t ↦ σ.two_le_card_survivorSetAt P.hN t, ?_, ?_⟩
  · simpa [P] using hRho
  · simpa [P] using hDamp

end RobustnessAndFeasibility

end Papers.arxiv_2605_05339
