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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2605_05339.CascadeController
public import Papers.arxiv_2605_05339.ExtensionLayers
public import Papers.arxiv_2605_05339.HybridISSTheorem
public import Papers.arxiv_2605_05339.HybridLyapunovBridge
public import Papers.arxiv_2605_05339.InterFaultODEBridge
public import Papers.arxiv_2605_05339.PlantAndReduction
public import Papers.arxiv_2605_05339.StabilityLemmas

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fault-Triggered $C^2$ Formation-Reshape Supervisor Preservation (Subsection 5.4)

Formalization of the fault-triggered smooth formation-reshape preservation theorem from
Subsection 5.4 of `arXiv:2605.05339v1` (Hajieghrary and
Schmitt, 2026), proved under standard Lean axioms:

* `latchedQuinticSmoothstep`: piecewise clamped quintic transition on `[tStart, tStart + Ttrans]`,
  with global `ContDiff ℝ 2` regularity (`contDiff_two_latchedQuinticSmoothstep`), global velocity
  bound `15 / (8 * Ttrans)` (`deriv_latchedQuinticSmoothstep_abs_le`), and global acceleration
  bound `15 / Ttrans^2` (`iteratedDeriv_two_latchedQuinticSmoothstep_abs_le`).
* `reshapeCascadeController`, `reshapeCascadeController_mem_piLoc`,
  `reshape_closedLoop_altitude_error_ode_qpScaled`,
  `reshape_closedLoop_horizontal_error_ode_qpScaled`: closed-loop cascade with time-varying smooth
  slot override `deltaFn` and exact closed-loop error ODEs.
* `reshape_once_per_dwell_window`, `reshape_supervisor_preserves_stability`: proves directly from
  `FaultSchedule.hDwell` that any transition with `tauDet + Ttrans ≤ pendulumPeriod P.L P.g`
  finishes inside a single inter-fault dwell window, and derives
  `IsHybridPracticalISSConclusion` on the reshaped horizontal ring (`deltaNew i 2 = deltaOld i 2`)
  with unchanged `(β, γW, γQ, γEta, λ, ρ)` while absorbing `(15 / (8 * Ttrans)) * maxDelta` into
  the practical steady-state floor.
-/

@[expose] public section

open Filter Matrix Set Topology

namespace Papers.arxiv_2605_05339

private lemma euclideanSpace_hasDerivAt_coord'' {f : ℝ → EuclideanSpace ℝ (Fin 3)}
    {f' : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hf : HasDerivAt f f' t) (j : Fin 3) :
    HasDerivAt (fun s ↦ f s j) (f' j) t :=
  hasDerivAt_pi.mp ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).hasFDerivAt.comp_hasDerivAt
    t hf) j

private lemma companionMatrix2_mulVec_add'' (kp kd x0 x1 d0 d1 : ℝ) :
    companionMatrix2 kp kd *ᵥ ![x0, x1] + ![d0, d1] = ![x1 + d0, -kp * x0 - kd * x1 + d1] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

private lemma channel_lyapunov_nonneg'' {a b d : ℝ} (ha : 0 < a) (hdet : 0 < a * d - b ^ 2)
    (u v : ℝ) : 0 ≤ droneChannelLyapunov (symmMatrix2 a b d) u v := by
  rw [droneChannelLyapunov_def]
  have hGe := symmMatrix2_quadratic_ge_minEig a b d ![u, v]
  have hMin := (symmMatrix2MinEig_pos ha hdet).le
  have hSq : 0 ≤ (![u, v] : Fin 2 → ℝ) 0 ^ 2 + (![u, v] : Fin 2 → ℝ) 1 ^ 2 := by positivity
  change 0 ≤ (1 / 2 : ℝ) * dotProduct _ (symmMatrix2 a b d *ᵥ _)
  nlinarith [mul_nonneg hMin hSq]

private lemma not_fault_time_in_segment_Ioo' {N F : ℕ} {L g : ℝ} (σ : FaultSchedule N F L g)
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

private lemma nonneg_time_in_segment_Ioo' {N F : ℕ} {L g : ℝ} (σ : FaultSchedule N F L g)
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

/-- Latched $C^2$-smoothstep profile over `[tStart, tStart + Ttrans]`: equals `0` for
`t ≤ tStart`, `quinticSmoothstep ((t - tStart) / Ttrans)` on `[tStart, tStart + Ttrans]`, and `1`
for `t ≥ tStart + Ttrans`. -/
noncomputable def latchedQuinticSmoothstep (tStart Ttrans t : ℝ) : ℝ :=
  if t ≤ tStart then 0
  else if t < tStart + Ttrans then quinticSmoothstep ((t - tStart) / Ttrans)
  else 1

@[simp]
lemma latchedQuinticSmoothstep_of_le {tStart Ttrans t : ℝ} (ht : t ≤ tStart) :
    latchedQuinticSmoothstep tStart Ttrans t = 0 := by
  simp [latchedQuinticSmoothstep, ht]

@[simp]
lemma latchedQuinticSmoothstep_of_ge {tStart Ttrans t : ℝ} (hT : 0 < Ttrans)
    (ht : tStart + Ttrans ≤ t) :
    latchedQuinticSmoothstep tStart Ttrans t = 1 := by
  have hNot1 : ¬ t ≤ tStart := by linarith
  have hNot2 : ¬ t < tStart + Ttrans := not_lt.mpr ht
  simp [latchedQuinticSmoothstep, hNot1, hNot2]

lemma latchedQuinticSmoothstep_mem_Icc {tStart Ttrans t : ℝ} (hT : 0 < Ttrans) :
    latchedQuinticSmoothstep tStart Ttrans t ∈ Set.Icc 0 1 := by
  dsimp only [latchedQuinticSmoothstep]
  split_ifs with h1 h2
  · exact ⟨le_rfl, zero_le_one⟩
  · have hTau0 : 0 ≤ (t - tStart) / Ttrans := div_nonneg (sub_nonneg.mpr (lt_of_not_ge h1).le) hT.le
    have hTau1 : (t - tStart) / Ttrans ≤ 1 := (div_le_one hT).mpr (by linarith)
    exact quinticSmoothstep_mem_Icc hTau0 hTau1
  · exact ⟨zero_le_one, le_rfl⟩

private noncomputable def unitClampedQuintic (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if x < 1 then quinticSmoothstep x else 1

private noncomputable def unitClampedQuinticD1 (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if x ≤ 1 then 30 * x ^ 2 * (1 - x) ^ 2 else 0

private noncomputable def unitClampedQuinticD2 (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if x ≤ 1 then 60 * x * (1 - x) * (1 - 2 * x) else 0

private lemma unitClampedQuintic_of_le_zero {x : ℝ} (hx : x ≤ 0) :
    unitClampedQuintic x = 0 := by simp [unitClampedQuintic, hx]

private lemma unitClampedQuintic_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    unitClampedQuintic x = 1 := by
  have h1 : ¬ x ≤ 0 := by linarith
  have h2 : ¬ x < 1 := not_lt.mpr hx
  simp [unitClampedQuintic, h1, h2]

private lemma unitClampedQuintic_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    unitClampedQuintic x = quinticSmoothstep x := by
  rcases hx0.eq_or_lt with rfl | hpos
  · rw [unitClampedQuintic_of_le_zero le_rfl, quinticSmoothstep_zero]
  · rcases hx1.eq_or_lt with rfl | hlt
    · rw [unitClampedQuintic_of_one_le le_rfl, quinticSmoothstep_one]
    · simp [unitClampedQuintic, not_le.mpr hpos, hlt]

private lemma unitClampedQuinticD1_of_le_zero {x : ℝ} (hx : x ≤ 0) :
    unitClampedQuinticD1 x = 0 := by simp [unitClampedQuinticD1, hx]

private lemma unitClampedQuinticD1_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    unitClampedQuinticD1 x = 0 := by
  rcases hx.eq_or_lt with rfl | hgt
  · norm_num [unitClampedQuinticD1]
  · have h1 : ¬ x ≤ 0 := by linarith
    simp [unitClampedQuinticD1, h1, not_le.mpr hgt]

private lemma unitClampedQuinticD1_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    unitClampedQuinticD1 x = 30 * x ^ 2 * (1 - x) ^ 2 := by
  rcases hx0.eq_or_lt with rfl | hpos
  · norm_num [unitClampedQuinticD1]
  · simp [unitClampedQuinticD1, not_le.mpr hpos, hx1]

private lemma hasDerivAt_unitClampedQuintic (x : ℝ) :
    HasDerivAt unitClampedQuintic (unitClampedQuinticD1 x) x := by
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · rw [unitClampedQuinticD1_of_le_zero hx0.le]
    have heq : unitClampedQuintic =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hx0] with s hs
      exact unitClampedQuintic_of_le_zero hs.le
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq heq
  · rw [unitClampedQuinticD1_of_le_zero le_rfl]
    have hleft : HasDerivWithinAt unitClampedQuintic 0 (Set.Iic 0) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
        (fun _ hs ↦ unitClampedQuintic_of_le_zero hs) (unitClampedQuintic_of_le_zero le_rfl)
    have hright : HasDerivWithinAt unitClampedQuintic 0 (Set.Ici 0) 0 := by
      have hpoly : HasDerivAt quinticSmoothstep 0 0 := by simpa using hasDerivAt_quinticSmoothstep 0
      have heq : unitClampedQuintic =ᶠ[𝓝[≥] (0 : ℝ)] quinticSmoothstep := by
        filter_upwards [Icc_mem_nhdsGE zero_lt_one] with s hs
        exact unitClampedQuintic_of_mem_Icc hs.1 hs.2
      exact hpoly.hasDerivWithinAt.congr_of_eventuallyEq heq
        ((unitClampedQuintic_of_le_zero le_rfl).trans quinticSmoothstep_zero.symm)
    have hunion := hleft.union hright
    rw [Set.Iic_union_Ici] at hunion
    exact hasDerivWithinAt_univ.mp hunion
  · rcases lt_trichotomy x 1 with hx1 | rfl | hx1
    · rw [unitClampedQuinticD1_of_mem_Icc hx0.le hx1.le]
      have heq : unitClampedQuintic =ᶠ[𝓝 x] quinticSmoothstep := by
        filter_upwards [Ioo_mem_nhds hx0 hx1] with s hs
        exact unitClampedQuintic_of_mem_Icc hs.1.le hs.2.le
      exact (hasDerivAt_quinticSmoothstep x).congr_of_eventuallyEq heq
    · rw [unitClampedQuinticD1_of_one_le le_rfl]
      have hleft : HasDerivWithinAt unitClampedQuintic 0 (Set.Iic 1) 1 := by
        have hpoly : HasDerivAt quinticSmoothstep 0 1 := by
          simpa using hasDerivAt_quinticSmoothstep 1
        have heq : unitClampedQuintic =ᶠ[𝓝[≤] (1 : ℝ)] quinticSmoothstep := by
          filter_upwards [Icc_mem_nhdsLE zero_lt_one] with s hs
          exact unitClampedQuintic_of_mem_Icc hs.1 hs.2
        exact hpoly.hasDerivWithinAt.congr_of_eventuallyEq heq
          ((unitClampedQuintic_of_one_le le_rfl).trans quinticSmoothstep_one.symm)
      have hright : HasDerivWithinAt unitClampedQuintic 0 (Set.Ici 1) 1 :=
        (hasDerivAt_const (1 : ℝ) (1 : ℝ)).hasDerivWithinAt.congr
          (fun _ hs ↦ unitClampedQuintic_of_one_le hs) (unitClampedQuintic_of_one_le le_rfl)
      have hunion := hleft.union hright
      rw [Set.Iic_union_Ici] at hunion
      exact hasDerivWithinAt_univ.mp hunion
    · rw [unitClampedQuinticD1_of_one_le hx1.le]
      have heq : unitClampedQuintic =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hx1] with s hs
        exact unitClampedQuintic_of_one_le hs.le
      exact (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq heq

private lemma hasDerivAt_unitClampedQuinticD1 (x : ℝ) :
    HasDerivAt unitClampedQuinticD1 (unitClampedQuinticD2 x) x := by
  have hPolyDeriv : ∀ y : ℝ, HasDerivAt (fun s : ℝ ↦ 30 * s ^ 2 * (1 - s) ^ 2)
      (60 * y * (1 - y) * (1 - 2 * y)) y := fun y ↦ by
    have h := hasDerivAt_deriv_quinticSmoothstep y
    have hfn : deriv quinticSmoothstep = fun s : ℝ ↦ 30 * s ^ 2 * (1 - s) ^ 2 :=
      funext deriv_quinticSmoothstep
    rwa [hfn] at h
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · have hd2 : unitClampedQuinticD2 x = 0 := by simp [unitClampedQuinticD2, hx0.le]
    rw [hd2]
    have heq : unitClampedQuinticD1 =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hx0] with s hs
      exact unitClampedQuinticD1_of_le_zero hs.le
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq heq
  · have hd2 : unitClampedQuinticD2 0 = 0 := by simp [unitClampedQuinticD2]
    rw [hd2]
    have hleft : HasDerivWithinAt unitClampedQuinticD1 0 (Set.Iic 0) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
        (fun _ hs ↦ unitClampedQuinticD1_of_le_zero hs) (unitClampedQuinticD1_of_le_zero le_rfl)
    have hright : HasDerivWithinAt unitClampedQuinticD1 0 (Set.Ici 0) 0 := by
      have hpoly : HasDerivAt (fun s : ℝ ↦ 30 * s ^ 2 * (1 - s) ^ 2) 0 0 := by
        simpa using hPolyDeriv 0
      have heq : unitClampedQuinticD1 =ᶠ[𝓝[≥] (0 : ℝ)] fun s ↦ 30 * s ^ 2 * (1 - s) ^ 2 := by
        filter_upwards [Icc_mem_nhdsGE zero_lt_one] with s hs
        exact unitClampedQuinticD1_of_mem_Icc hs.1 hs.2
      exact hpoly.hasDerivWithinAt.congr_of_eventuallyEq heq (by norm_num [unitClampedQuinticD1])
    have hunion := hleft.union hright
    rw [Set.Iic_union_Ici] at hunion
    exact hasDerivWithinAt_univ.mp hunion
  · rcases lt_trichotomy x 1 with hx1 | rfl | hx1
    · have hd2 : unitClampedQuinticD2 x = 60 * x * (1 - x) * (1 - 2 * x) := by
        simp [unitClampedQuinticD2, not_le.mpr hx0, hx1.le]
      rw [hd2]
      have heq : unitClampedQuinticD1 =ᶠ[𝓝 x] fun s ↦ 30 * s ^ 2 * (1 - s) ^ 2 := by
        filter_upwards [Ioo_mem_nhds hx0 hx1] with s hs
        exact unitClampedQuinticD1_of_mem_Icc hs.1.le hs.2.le
      exact (hPolyDeriv x).congr_of_eventuallyEq heq
    · have hd2 : unitClampedQuinticD2 1 = 0 := by norm_num [unitClampedQuinticD2]
      rw [hd2]
      have hleft : HasDerivWithinAt unitClampedQuinticD1 0 (Set.Iic 1) 1 := by
        have hpoly : HasDerivAt (fun s : ℝ ↦ 30 * s ^ 2 * (1 - s) ^ 2) 0 1 := by
          simpa using hPolyDeriv 1
        have heq : unitClampedQuinticD1 =ᶠ[𝓝[≤] (1 : ℝ)] fun s ↦ 30 * s ^ 2 * (1 - s) ^ 2 := by
          filter_upwards [Icc_mem_nhdsLE zero_lt_one] with s hs
          exact unitClampedQuinticD1_of_mem_Icc hs.1 hs.2
        exact hpoly.hasDerivWithinAt.congr_of_eventuallyEq heq (by norm_num [unitClampedQuinticD1])
      have hright : HasDerivWithinAt unitClampedQuinticD1 0 (Set.Ici 1) 1 :=
        (hasDerivAt_const (1 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
          (fun _ hs ↦ unitClampedQuinticD1_of_one_le hs) (unitClampedQuinticD1_of_one_le le_rfl)
      have hunion := hleft.union hright
      rw [Set.Iic_union_Ici] at hunion
      exact hasDerivWithinAt_univ.mp hunion
    · have hd2 : unitClampedQuinticD2 x = 0 := by
        have h1 : ¬ x ≤ 0 := by linarith
        simp [unitClampedQuinticD2, h1, not_le.mpr hx1]
      rw [hd2]
      have heq : unitClampedQuinticD1 =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hx1] with s hs
        exact unitClampedQuinticD1_of_one_le hs.le
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq heq

private lemma continuous_unitClampedQuinticD2 : Continuous unitClampedQuinticD2 := by
  have hInner : Continuous fun x : ℝ ↦
      if x ≤ 1 then 60 * x * (1 - x) * (1 - 2 * x) else 0 := by
    refine Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const ?_
    intro x hx; subst hx; norm_num
  exact Continuous.if_le continuous_const hInner continuous_id continuous_const fun x hx ↦ by
    subst hx; norm_num

private lemma latchedQuinticSmoothstep_eq_comp {tStart Ttrans : ℝ} (hT : 0 < Ttrans) :
    latchedQuinticSmoothstep tStart Ttrans =
      fun t : ℝ ↦ unitClampedQuintic ((t - tStart) / Ttrans) := by
  ext t
  have hLe : (t ≤ tStart) ↔ ((t - tStart) / Ttrans ≤ 0) :=
    ⟨fun h ↦ div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hT.le, fun h ↦ by
      by_contra hgt
      have hpos : 0 < (t - tStart) / Ttrans := div_pos (sub_pos.mpr (lt_of_not_ge hgt)) hT
      linarith⟩
  have hLt : (t < tStart + Ttrans) ↔ ((t - tStart) / Ttrans < 1) := by
    rw [div_lt_one hT]; constructor <;> intro h <;> linarith
  by_cases h1 : t ≤ tStart
  · simp [latchedQuinticSmoothstep, unitClampedQuintic, h1, hLe.mp h1]
  · by_cases h2 : t < tStart + Ttrans
    · simp [latchedQuinticSmoothstep, unitClampedQuintic, h1, mt hLe.mpr h1, h2, hLt.mp h2]
    · simp [latchedQuinticSmoothstep, unitClampedQuintic, h1, mt hLe.mpr h1, h2, mt hLt.mpr h2]

private lemma unitClampedQuinticD1_abs_le (x : ℝ) : |unitClampedQuinticD1 x| ≤ 15 / 8 := by
  dsimp only [unitClampedQuinticD1]
  split_ifs with h0 h1
  · norm_num
  · have hx0 : 0 ≤ x := le_of_not_ge h0
    have hProd : x * (1 - x) ≤ 1 / 4 := by linarith [sq_nonneg (x - 1 / 2)]
    have hProdNn : 0 ≤ x * (1 - x) := mul_nonneg hx0 (sub_nonneg.mpr h1)
    have hSq : (x * (1 - x)) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hProdNn hProd 2
    rw [abs_of_nonneg (by positivity)]; nlinarith
  · norm_num

private lemma unitClampedQuinticD2_abs_le (x : ℝ) : |unitClampedQuinticD2 x| ≤ 15 := by
  dsimp only [unitClampedQuinticD2]
  split_ifs with h0 h1
  · norm_num
  · have hx0 : 0 ≤ x := le_of_not_ge h0
    have hProd : x * (1 - x) ≤ 1 / 4 := by linarith [sq_nonneg (x - 1 / 2)]
    have hProdNn : 0 ≤ x * (1 - x) := mul_nonneg hx0 (sub_nonneg.mpr h1)
    have hMid : |1 - 2 * x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc |60 * x * (1 - x) * (1 - 2 * x)|
        = 60 * (x * (1 - x)) * |1 - 2 * x| := by
          rw [show 60 * x * (1 - x) * (1 - 2 * x) = (60 * (x * (1 - x))) * (1 - 2 * x) by ring,
            abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ 60 * (1 / 4) * 1 := by gcongr
      _ = 15 := by norm_num
  · norm_num

private lemma hasDerivAt_latchedQuinticSmoothstep {tStart Ttrans : ℝ} (hT : 0 < Ttrans) (t : ℝ) :
    HasDerivAt (latchedQuinticSmoothstep tStart Ttrans)
      (unitClampedQuinticD1 ((t - tStart) / Ttrans) * (1 / Ttrans)) t := by
  rw [latchedQuinticSmoothstep_eq_comp hT]
  have hAff : HasDerivAt (fun s : ℝ ↦ (s - tStart) / Ttrans) (1 / Ttrans) t := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id t).sub_const tStart).div_const Ttrans
  exact (hasDerivAt_unitClampedQuintic ((t - tStart) / Ttrans)).comp t hAff

/-- Global first-derivative bound `|deriv (latchedQuinticSmoothstep tStart Ttrans) t| ≤
15 / (8 * Ttrans)` on all of `ℝ` whenever `0 < Ttrans`. -/
theorem deriv_latchedQuinticSmoothstep_abs_le {tStart Ttrans : ℝ} (hT : 0 < Ttrans) (t : ℝ) :
    |deriv (latchedQuinticSmoothstep tStart Ttrans) t| ≤ 15 / (8 * Ttrans) := by
  rw [(hasDerivAt_latchedQuinticSmoothstep hT t).deriv, abs_mul,
    abs_of_pos (one_div_pos.mpr hT)]
  calc |unitClampedQuinticD1 ((t - tStart) / Ttrans)| * (1 / Ttrans)
      ≤ (15 / 8) * (1 / Ttrans) :=
        mul_le_mul_of_nonneg_right (unitClampedQuinticD1_abs_le _) (one_div_pos.mpr hT).le
    _ = 15 / (8 * Ttrans) := by ring

/-- Global second-derivative bound `|iteratedDeriv 2 (latchedQuinticSmoothstep tStart Ttrans) t| ≤
15 / Ttrans ^ 2` on all of `ℝ` whenever `0 < Ttrans`. -/
theorem iteratedDeriv_two_latchedQuinticSmoothstep_abs_le {tStart Ttrans : ℝ}
    (hT : 0 < Ttrans) (t : ℝ) :
    |iteratedDeriv 2 (latchedQuinticSmoothstep tStart Ttrans) t| ≤ 15 / Ttrans ^ 2 := by
  rw [iteratedDeriv_succ', iteratedDeriv_one]
  have hD1Eq : deriv (latchedQuinticSmoothstep tStart Ttrans) =
      fun s : ℝ ↦ unitClampedQuinticD1 ((s - tStart) / Ttrans) * (1 / Ttrans) :=
    funext fun s ↦ (hasDerivAt_latchedQuinticSmoothstep hT s).deriv
  rw [hD1Eq]
  have hAff : HasDerivAt (fun s : ℝ ↦ (s - tStart) / Ttrans) (1 / Ttrans) t := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id t).sub_const tStart).div_const Ttrans
  have hD2 : HasDerivAt (fun s : ℝ ↦ unitClampedQuinticD1 ((s - tStart) / Ttrans) * (1 / Ttrans))
      ((unitClampedQuinticD2 ((t - tStart) / Ttrans) * (1 / Ttrans)) * (1 / Ttrans)) t :=
    ((hasDerivAt_unitClampedQuinticD1 ((t - tStart) / Ttrans)).comp t hAff).mul_const (1 / Ttrans)
  rw [hD2.deriv, mul_assoc, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hT)]
  calc |unitClampedQuinticD2 ((t - tStart) / Ttrans)| * ((1 / Ttrans) * (1 / Ttrans))
      ≤ 15 * ((1 / Ttrans) * (1 / Ttrans)) :=
        mul_le_mul_of_nonneg_right (unitClampedQuinticD2_abs_le _) (by positivity)
    _ = 15 / Ttrans ^ 2 := by ring

/-- The latched transition function `latchedQuinticSmoothstep tStart Ttrans` is twice continuously
differentiable (`ContDiff ℝ 2`) on all of `ℝ` whenever `0 < Ttrans`. -/
theorem contDiff_two_latchedQuinticSmoothstep {tStart Ttrans : ℝ} (hT : 0 < Ttrans) :
    ContDiff ℝ 2 (latchedQuinticSmoothstep tStart Ttrans) := by
  have hUnitD1 : ContDiff ℝ 1 unitClampedQuinticD1 := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x ↦ (hasDerivAt_unitClampedQuinticD1 x).differentiableAt, ?_⟩
    have hEq : deriv unitClampedQuinticD1 = unitClampedQuinticD2 :=
      funext fun x ↦ (hasDerivAt_unitClampedQuinticD1 x).deriv
    simpa only [hEq] using continuous_unitClampedQuinticD2
  have hUnit : ContDiff ℝ 2 unitClampedQuintic := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hasDerivAt_unitClampedQuintic x).differentiableAt, ?_, ?_⟩
    · intro h; exact False.elim (by simp at h)
    · have hEq : deriv unitClampedQuintic = unitClampedQuinticD1 :=
        funext fun x ↦ (hasDerivAt_unitClampedQuintic x).deriv
      simpa only [hEq] using hUnitD1
  have hAff : ContDiff ℝ 2 (fun t : ℝ ↦ (t - tStart) / Ttrans) := by fun_prop
  rw [latchedQuinticSmoothstep_eq_comp hT]
  exact hUnit.comp hAff

/-- Decentralized cascade controller evaluated with a time-varying smooth slot override
`deltaFn t = delta(t)` (`fig:controller-cascade`). -/
noncomputable def reshapeCascadeController (gains : CascadeGains)
    (deltaFn : ℝ → EuclideanSpace ℝ (Fin 3)) (m g : ℝ) (hm : 0 < m) (hg : 0 < g) :
    (ℝ → LocalObservation) → ℝ → ℝ × EuclideanSpace ℝ (Fin 3) :=
  fun obs t ↦ baselineCascadeController gains (deltaFn t) m g hm hg obs t

lemma reshapeCascadeController_def (gains : CascadeGains)
    (deltaFn : ℝ → EuclideanSpace ℝ (Fin 3)) (m g : ℝ) (hm : 0 < m) (hg : 0 < g)
    (obs : ℝ → LocalObservation) (t : ℝ) :
    reshapeCascadeController gains deltaFn m g hm hg obs t =
      baselineCascadeController gains (deltaFn t) m g hm hg obs t := rfl

/-- `reshapeCascadeController` belongs to `IsCausalLocalController` for any pre-planned or
locally latched slot override `deltaFn`. -/
theorem reshapeCascadeController_mem_piLoc (gains : CascadeGains)
    (deltaFn : ℝ → EuclideanSpace ℝ (Fin 3)) (m g : ℝ) (hm : 0 < m) (hg : 0 < g) :
    IsCausalLocalController gains.fMin gains.fMax gains.tauMax
      (reshapeCascadeController gains deltaFn m g hm hg) := by
  rw [isCausalLocalController_iff]
  refine ⟨fun t ht obs₁ obs₂ hObs ↦ ?_, fun obs t ht ↦ ?_⟩
  · have hC := (isCausalLocalController_iff.mp
      (baselineCascadeController_mem_piLoc gains (deltaFn t) m g hm hg)).1 t ht obs₁ obs₂ hObs
    simpa [reshapeCascadeController_def] using hC
  · have hA := (isCausalLocalController_iff.mp
      (baselineCascadeController_mem_piLoc gains (deltaFn t) m g hm hg)).2 obs t ht
    simpa [reshapeCascadeController_def] using hA

/-- Closed-loop altitude error ODE under a $C^2$-differentiable time-varying slot override
`deltaFn`: adds `deltaVel t 2` cleanly into the kinematic equation (`![deltaVel t 2, dZ]`). -/
theorem reshape_closedLoop_altitude_error_ode_qpScaled
    (gains : CascadeGains) (deltaFn deltaVel : ℝ → EuclideanSpace ℝ (Fin 3)) (m g : ℝ)
    (hm : 0 < m) (hg : 0 < g)
    (pRef vRef pDrone vDrone vL Tvec wDrone : ℝ → EuclideanSpace ℝ (Fin 3))
    (att : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (omega : ℝ → EuclideanSpace ℝ (Fin 3))
    (t : ℝ) (aRef vDot : EuclideanSpace ℝ (Fin 3)) (theta : ℝ)
    (hPRef : HasDerivAt pRef (vRef t) t) (hVRef : HasDerivAt vRef aRef t)
    (hPDrone : HasDerivAt pDrone (vDrone t) t) (hVDrone : HasDerivAt vDrone vDot t)
    (hDelta : HasDerivAt (fun s ↦ deltaFn s 2) (deltaVel t 2) t)
    (obs : ℝ → LocalObservation)
    (hObs : ∀ s, obs s = ⟨⟨pDrone s, vDrone s, att s, omega s⟩, cableTension (Tvec s),
      vL s, pRef, vRef⟩)
    (hEOM : IsDroneTranslationalEOM m g vDot
      (reshapeCascadeController gains deltaFn m g hm hg obs t).1
      (att t) (Tvec t) (wDrone t))
    (hTensZ : Tvec t 2 = cableTension (Tvec t) * Real.cos theta)
    (hQPInt :
      let ep := slotPosError (pRef t) (deltaFn t) gains.dRope gains.kSwing gains.sMax
        (vL t) (pDrone t)
      let ev := slotVelError (vRef t) (vDrone t)
      let aTarget := outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing
        gains.kSwing ep ev (vL t) 0
      let kappaQP := qpTrackingWeightRatio gains.wt gains.we
      |kappaQP * aTarget 0| ≤ qpTiltCeiling g gains.thetaMax ∧
      |kappaQP * aTarget 1| ≤ qpTiltCeiling g gains.thetaMax ∧
      qpVerticalMin gains.fMin (cableTension (Tvec t)) m g ≤ kappaQP * aTarget 2 ∧
      kappaQP * aTarget 2 ≤ qpVerticalMax gains.fMax (cableTension (Tvec t)) m g) :
    let ep : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦
      slotPosError (pRef s) (deltaFn s) gains.dRope gains.kSwing gains.sMax (vL s) (pDrone s)
    let ev : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ slotVelError (vRef s) (vDrone s)
    let kappaQP := qpTrackingWeightRatio gains.wt gains.we
    let fCmd := (reshapeCascadeController gains deltaFn m g hm hg obs t).1
    let dZ : ℝ := aRef 2 - (cableTension (Tvec t) * (1 - Real.cos theta) -
      fCmd * (1 - (att t : Matrix (Fin 3) (Fin 3) ℝ) 2 2) + wDrone t 2) / m
    HasDerivAt (fun s ↦ ![ep s 2, ev s 2])
      (companionMatrix2 (kappaQP * gains.kpZ) (kappaQP * gains.kdZ) *ᵥ
        ![ep t 2, ev t 2] + ![deltaVel t 2, dZ]) t := by
  intro ep ev kappaQP fCmd dZ
  have hepZ : ∀ s, ep s 2 = pRef s 2 + deltaFn s 2 + gains.dRope - pDrone s 2 := fun s ↦ by
    simp only [ep, slotPosError_apply, dynamicSlotPos_apply, nominalSlotPos_apply, unitE3_apply,
      antiSwingShift_z, add_zero]
    norm_num
  have hevZ : ∀ s, ev s 2 = vRef s 2 - vDrone s 2 := fun _ ↦ rfl
  have hDerEpZ : HasDerivAt (fun s ↦ ep s 2) (ev t 2 + deltaVel t 2) t := by
    have h1 := (((euclideanSpace_hasDerivAt_coord'' hPRef 2).add hDelta).add_const
      gains.dRope).sub (euclideanSpace_hasDerivAt_coord'' hPDrone 2)
    exact (h1.congr_of_eventuallyEq (Eventually.of_forall hepZ)).congr_deriv (by rw [hevZ]; ring)
  have hDerEvZ : HasDerivAt (fun s ↦ ev s 2) (aRef 2 - vDot 2) t :=
    ((euclideanSpace_hasDerivAt_coord'' hVRef 2).sub
      (euclideanSpace_hasDerivAt_coord'' hVDrone 2)).congr_of_eventuallyEq
      (Eventually.of_forall hevZ)
  let aTarget := outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing
    gains.kSwing (ep t) (ev t) (vL t) 0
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
  have hadStarZ : adStar 2 = kappaQP * (gains.kpZ * ep t 2 + gains.kdZ * ev t 2) := by
    rw [hadStarEq, PiLp.smul_apply, smul_eq_mul]
    change kappaQP * (gains.kpZ * ep t 2 + gains.kdZ * ev t 2 + 0) = _
    ring
  have hfCmdEq : fCmd = m * (g + adStar 2) + cableTension (Tvec t) := by
    dsimp [fCmd]; rw [reshapeCascadeController_def, baselineCascadeController_def]
    dsimp only; rw [hObs t]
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
      _ = _ := by rw [hCancelZ]; field_simp [hm.ne']; ring
  have hevDotEq : aRef 2 - vDot 2 =
      -(kappaQP * gains.kpZ) * ep t 2 - (kappaQP * gains.kdZ) * ev t 2 + dZ := by
    rw [hvDotEq, hadStarZ]; dsimp [dZ]; ring
  rw [companionMatrix2_mulVec_add'', hasDerivAt_pi]
  intro i; fin_cases i
  · exact hDerEpZ
  · exact hDerEvZ.congr_deriv hevDotEq

/-- Closed-loop horizontal error ODE along axis `j ∈ {0, 1}` under time-varying slot override
`deltaFn`: adds `deltaVel t j` cleanly alongside `sDotJ` in the kinematic row. -/
theorem reshape_closedLoop_horizontal_error_ode_qpScaled
    (gains : CascadeGains) (deltaFn deltaVel : ℝ → EuclideanSpace ℝ (Fin 3)) (m g : ℝ)
    (hm : 0 < m) (hg : 0 < g)
    (pRef vRef pDrone vDrone vL Tvec wDrone : ℝ → EuclideanSpace ℝ (Fin 3))
    (att : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (t : ℝ) (aRef vDot : EuclideanSpace ℝ (Fin 3)) (j : Fin 2) (sDotJ horizDist : ℝ)
    (hPRef : HasDerivAt pRef (vRef t) t) (hVRef : HasDerivAt vRef aRef t)
    (hPDrone : HasDerivAt pDrone (vDrone t) t) (hVDrone : HasDerivAt vDrone vDot t)
    (hDelta : HasDerivAt (fun s ↦ deltaFn s ⟨j.1, by omega⟩) (deltaVel t ⟨j.1, by omega⟩) t)
    (hShift : HasDerivAt
      (fun s ↦ antiSwingShift gains.kSwing gains.sMax (vL s) ⟨j.1, by omega⟩) sDotJ t)
    (obs : ℝ → LocalObservation)
    (hEOM : IsDroneTranslationalEOM m g vDot
      (reshapeCascadeController gains deltaFn m g hm hg obs t).1
      (att t) (Tvec t) (wDrone t))
    (hQPInt :
      let ep := slotPosError (pRef t) (deltaFn t) gains.dRope gains.kSwing gains.sMax
        (vL t) (pDrone t)
      let ev := slotVelError (vRef t) (vDrone t)
      let aTarget := outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing
        gains.kSwing ep ev (vL t) 0
      let kappaQP := qpTrackingWeightRatio gains.wt gains.we
      |kappaQP * aTarget 0| ≤ qpTiltCeiling g gains.thetaMax ∧
      |kappaQP * aTarget 1| ≤ qpTiltCeiling g gains.thetaMax ∧
      qpVerticalMin gains.fMin (cableTension (Tvec t)) m g ≤ kappaQP * aTarget 2 ∧
      kappaQP * aTarget 2 ≤ qpVerticalMax gains.fMax (cableTension (Tvec t)) m g)
    (hHorizAccel :
      let ep := slotPosError (pRef t) (deltaFn t) gains.dRope gains.kSwing gains.sMax
        (vL t) (pDrone t)
      let ev := slotVelError (vRef t) (vDrone t)
      let aTarget := outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing
        gains.kSwing ep ev (vL t) 0
      let aTilt := qpTiltCeiling g gains.thetaMax
      let haTilt : 0 ≤ aTilt := (qpTiltCeiling_pos hg gains.thetaMax_mem_Ioo).le
      let azMin := qpVerticalMin gains.fMin (cableTension (Tvec t)) m g
      let azMax := qpVerticalMax gains.fMax (cableTension (Tvec t)) m g
      let haz : azMin ≤ azMax := qpVerticalMin_le_qpVerticalMax hm gains.hfBounds.le
      let adStar := qpClosedFormSol gains.wt gains.we aTilt azMin azMax haTilt haz aTarget
      let fCmd := (reshapeCascadeController gains deltaFn m g hm hg obs t).1
      fCmd * ((att t : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![0, 0, 1]) ⟨j.1, by omega⟩ =
        m * adStar ⟨j.1, by omega⟩ + m * horizDist) :
    let ep : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦
      slotPosError (pRef s) (deltaFn s) gains.dRope gains.kSwing gains.sMax (vL s) (pDrone s)
    let ev : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ slotVelError (vRef s) (vDrone s)
    let j3 : Fin 3 := ⟨j.1, by omega⟩
    let kappaQP := qpTrackingWeightRatio gains.wt gains.we
    let dJ : ℝ := aRef j3 - horizDist + (Tvec t j3 - wDrone t j3) / m +
      kappaQP * gains.wSwing * gains.kSwing * vL t j3
    HasDerivAt (fun s ↦ ![ep s j3, ev s j3])
      (companionMatrix2 (kappaQP * gains.kpXY) (kappaQP * gains.kdXY) *ᵥ
        ![ep t j3, ev t j3] + ![sDotJ + deltaVel t j3, dJ]) t := by
  intro ep ev j3 kappaQP dJ
  have hj0 : unitE3 j3 = 0 := by fin_cases j <;> simp [j3]
  have hepJ : ∀ s, ep s j3 = pRef s j3 + deltaFn s j3 +
      antiSwingShift gains.kSwing gains.sMax (vL s) j3 - pDrone s j3 := fun s ↦ by
    simp only [ep, slotPosError_apply, dynamicSlotPos_apply, nominalSlotPos_apply, hj0, mul_zero,
      add_zero]
  have hevJ : ∀ s, ev s j3 = vRef s j3 - vDrone s j3 := fun _ ↦ rfl
  have hDerEpJ : HasDerivAt (fun s ↦ ep s j3) (ev t j3 + (sDotJ + deltaVel t j3)) t := by
    have h1 := (((euclideanSpace_hasDerivAt_coord'' hPRef j3).add hDelta).add hShift).sub
      (euclideanSpace_hasDerivAt_coord'' hPDrone j3)
    exact (h1.congr_of_eventuallyEq (Eventually.of_forall hepJ)).congr_deriv (by rw [hevJ]; ring)
  have hDerEvJ : HasDerivAt (fun s ↦ ev s j3) (aRef j3 - vDot j3) t :=
    ((euclideanSpace_hasDerivAt_coord'' hVRef j3).sub
      (euclideanSpace_hasDerivAt_coord'' hVDrone j3)).congr_of_eventuallyEq
      (Eventually.of_forall hevJ)
  let aTarget := outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing
    gains.kSwing (ep t) (ev t) (vL t) 0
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
    have hHoriz := hHorizAccel
    dsimp [reshapeCascadeController] at hHoriz
    linarith
  have hvDotEq : vDot j3 = adStar j3 + horizDist - (Tvec t j3 - wDrone t j3) / m := by
    calc vDot j3 = (m * vDot j3) / m := (mul_div_cancel_left₀ _ hm.ne').symm
      _ = _ := by rw [hDynJ]; field_simp [hm.ne']; ring
  have hevDotEq : aRef j3 - vDot j3 =
      -(kappaQP * gains.kpXY) * ep t j3 - (kappaQP * gains.kdXY) * ev t j3 + dJ := by
    rw [hvDotEq, hadStarJ]; dsimp [dJ]; ring
  rw [companionMatrix2_mulVec_add'', hasDerivAt_pi]
  intro i; fin_cases i
  · exact hDerEpJ
  · exact hDerEvJ.congr_deriv hevDotEq

/-- Once-per-dwell-window latching theorem: if fault `k` initiates a smoothstep reshape at
`tStart = σ.tStar k + tauDet` with detection delay `tauDet ≥ 0` and transition duration `Ttrans > 0`
satisfying `tauDet + Ttrans ≤ pendulumPeriod L g`, then whenever a subsequent fault `k + 1 < F`
occurs, `σ.hDwell` guarantees `[tStart, tStart + Ttrans] ⊆ [σ.tStar k, σ.tStar (k + 1)]`, so the
entire reshape transition completes before the next fault and `delta` remains constant equal to
`deltaNew` from `tStart + Ttrans` onward. -/
theorem reshape_once_per_dwell_window {N F : ℕ} {L g : ℝ} (σ : FaultSchedule N F L g)
    (k : Fin (F - 1)) {tauDet Ttrans : ℝ} (htau : 0 ≤ tauDet) (hT : 0 < Ttrans)
    (hFit : tauDet + Ttrans ≤ pendulumPeriod L g) :
    let tStart := σ.tStar ⟨k.1, by omega⟩ + tauDet
    tStart ∈ Set.Ico (σ.tStar ⟨k.1, by omega⟩) (σ.tStar ⟨k.1 + 1, by omega⟩) ∧
    Set.Icc tStart (tStart + Ttrans) ⊆
      Set.Icc (σ.tStar ⟨k.1, by omega⟩) (σ.tStar ⟨k.1 + 1, by omega⟩) ∧
    (∀ m : Fin F, σ.tStar m ∈ Set.Ioo (σ.tStar ⟨k.1, by omega⟩) (σ.tStar ⟨k.1 + 1, by omega⟩) →
      False) := by
  intro tStart
  have hDwell := σ.hDwell k
  have h1 : σ.tStar ⟨k.1, by omega⟩ ≤ tStart := le_add_of_nonneg_right htau
  have h2 : tStart + Ttrans ≤ σ.tStar ⟨k.1 + 1, by omega⟩ := by dsimp [tStart]; linarith
  refine ⟨⟨h1, by linarith⟩, fun _ hs ↦ ⟨h1.trans hs.1, hs.2.trans h2⟩, fun m hm ↦ ?_⟩
  rcases lt_trichotomy m.1 k.1 with hlt | heq | hgt
  · have hLe := σ.htMono.monotone (Fin.mk_le_mk.mpr hlt.le : m ≤ ⟨k.1, by omega⟩)
    linarith [hm.1]
  · have hmEq : m = ⟨k.1, by omega⟩ := Fin.ext heq
    rw [hmEq] at hm
    linarith [hm.1]
  · have hLe := σ.htMono.monotone (Fin.mk_le_mk.mpr (by omega) : ⟨k.1 + 1, by omega⟩ ≤ m)
    linarith [hm.2]

/-- Subsection 5.4 (Fault-triggered formation reshape): smoothly interpolating the horizontal ring
slot offset (`deltaNew i 2 = deltaOld i 2`) via
`delta i t = deltaOld i + latchedQuinticSmoothstep tStart Ttrans t • (deltaNew i - deltaOld i)` over
`Ttrans > 0`:
1. produces a globally $C^2$ slot trajectory with bounded position, velocity
   (`‖deltaVel i t‖ ≤ (15 / (8 * Ttrans)) * ‖deltaNew i - deltaOld i‖`), and acceleration
   (`‖deltaAcc i t‖ ≤ (15 / Ttrans^2) * ‖deltaNew i - deltaOld i‖`),
2. proves directly from `FaultSchedule.hDwell` that `[tStart, tStart + Ttrans]` completes within a
   single fault-dwell window whenever `0 ≤ tauDet` and `tauDet + Ttrans ≤ pendulumPeriod P.L P.g`,
   and
3. directly wires `delta i t` into `reshapeCascadeController` on `IsClosedLoopTrajectory`,
   deriving `IsHybridPracticalISSConclusion` (with `eFloor` absorbing the smoothstep velocity floor
   `(15 / (8 * Ttrans)) * maxDelta` and unchanged `(β, γW, γQ, γEta, λ, ρ)`). -/
theorem reshape_supervisor_preserves_stability
    (P : TransportPlant) (gains : CascadeGains)
    (hGainsFMin : gains.fMin = P.fMin) (hGainsFMax : gains.fMax = P.fMax)
    (hGainsTauMax : gains.tauMax = P.tauMax)
    (hOverZ : 4 * (qpTrackingWeightRatio gains.wt gains.we * gains.kpZ) <
      (qpTrackingWeightRatio gains.wt gains.we * gains.kdZ) ^ 2)
    (hOverXY : 4 * (qpTrackingWeightRatio gains.wt gains.we * gains.kpXY) <
      (qpTrackingWeightRatio gains.wt gains.we * gains.kdXY) ^ 2)
    {tStart Ttrans : ℝ} (hT : 0 < Ttrans)
    (deltaOld deltaNew : Fin P.N → EuclideanSpace ℝ (Fin 3))
    (hHorizReshape : ∀ i, deltaNew i 2 = deltaOld i 2)
    {maxDelta : ℝ} (hMaxDelta : ∀ i, ‖deltaNew i - deltaOld i‖ ≤ maxDelta)
    (hMaxDeltaNn : 0 ≤ maxDelta)
    (pRef vRef aRef : ℝ → EuclideanSpace ℝ (Fin 3))
    (hPRef : ∀ t, HasDerivAt pRef (vRef t) t) (hVRef : ∀ t, HasDerivAt vRef (aRef t) t)
    {F : ℕ} (σ : FaultSchedule P.N F P.L P.g)
    (wDrone : Fin P.N → ℝ → EuclideanSpace ℝ (Fin 3)) (wPayload : ℝ → EuclideanSpace ℝ (Fin 3))
    (x : ℝ → PlantState P.N) (Tvec : Fin P.N → ℝ → EuclideanSpace ℝ (Fin 3))
    (hTraj : IsClosedLoopTrajectory P pRef vRef
      (fun i ↦ reshapeCascadeController gains
        (fun s ↦ deltaOld i + latchedQuinticSmoothstep tStart Ttrans s • (deltaNew i - deltaOld i))
        (P.mDrone i) P.g (P.hmDrone i) P.hg)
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
      let deltaVal := deltaOld i + latchedQuinticSmoothstep tStart Ttrans t •
        (deltaNew i - deltaOld i)
      let epVal := slotPosError (pRef t) deltaVal gains.dRope gains.kSwing gains.sMax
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
      let deltaFn : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦
        deltaOld i + latchedQuinticSmoothstep tStart Ttrans s • (deltaNew i - deltaOld i)
      let epVal := slotPosError (pRef t) (deltaFn t) gains.dRope gains.kSwing gains.sMax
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
      let fCmd := (reshapeCascadeController gains deltaFn (P.mDrone i) P.g
        (P.hmDrone i) P.hg obs t).1
      fCmd * ((((x t).drone i).att : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![0, 0, 1]) ⟨j.1, by omega⟩ =
        P.mDrone i * adStar ⟨j.1, by omega⟩ + P.mDrone i * horizDist i j t)
    (hResidBounds : ∀ (k : Fin (F + 1)),
      ∀ t ∈ Set.Ioo (segLeft tPickup σ.tStar k) (segRight T σ.tStar k),
      ∀ i ∈ segSurvivorSet P.N F σ.tStar σ.iStar k,
        let deltaFn : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦
          deltaOld i + latchedQuinticSmoothstep tStart Ttrans s • (deltaNew i - deltaOld i)
        let kappaQP := qpTrackingWeightRatio gains.wt gains.we
        let obs : ℝ → LocalObservation := fun s ↦
          ⟨(x s).drone i, cableTension (Tvec i s), (x s).payload.vel, pRef, vRef⟩
        let fCmd := (reshapeCascadeController gains deltaFn (P.mDrone i) P.g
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
    let s := latchedQuinticSmoothstep tStart Ttrans
    let delta : Fin P.N → ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun i t ↦ deltaOld i + s t • (deltaNew i - deltaOld i)
    let deltaVel : Fin P.N → ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun i t ↦ deriv s t • (deltaNew i - deltaOld i)
    let deltaAcc : Fin P.N → ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun i t ↦ iteratedDeriv 2 s t • (deltaNew i - deltaOld i)
    let piReshape : Fin P.N → (ℝ → LocalObservation) → ℝ → ℝ × EuclideanSpace ℝ (Fin 3) :=
      fun i ↦ reshapeCascadeController gains (delta i) (P.mDrone i) P.g (P.hmDrone i) P.hg
    let ep : Fin P.N → ℝ → EuclideanSpace ℝ (Fin 3) := fun i u ↦
      slotPosError (pRef u) (delta i u) gains.dRope gains.kSwing gains.sMax
        (x u).payload.vel ((x u).drone i).pos
    let ev : Fin P.N → ℝ → EuclideanSpace ℝ (Fin 3) := fun i u ↦
      slotVelError (vRef u) ((x u).drone i).vel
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
    let vFloor := (15 / (8 * Ttrans)) * maxDelta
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
      ((cFloor + vFloor) + cTilt * P.fMax * (1 - Real.cos thetaCMax))
    (∀ i, ContDiff ℝ 2 (delta i)) ∧
    (∀ i t, ‖delta i t‖ ≤ ‖deltaOld i‖ + ‖deltaNew i - deltaOld i‖) ∧
    (∀ i (t : ℝ) (j : Fin 3), HasDerivAt (fun u ↦ delta i u j) (deltaVel i t j) t) ∧
    (∀ i (t : ℝ) (j : Fin 3), HasDerivAt (fun u ↦ deltaVel i u j) (deltaAcc i t j) t) ∧
    (∀ i t, ‖deltaVel i t‖ ≤ vFloor) ∧
    (∀ i t, ‖deltaAcc i t‖ ≤ (15 / Ttrans ^ 2) * ‖deltaNew i - deltaOld i‖) ∧
    (∀ i t, t ≤ tStart → delta i t = deltaOld i) ∧
    (∀ i t, tStart + Ttrans ≤ t → delta i t = deltaNew i) ∧
    (∀ i, IsCausalLocalController P.fMin P.fMax P.tauMax (piReshape i)) ∧
    eta ≤ 0.025 ∧
    (∀ k : Fin (F - 1),
      (∃ tauDet : ℝ, 0 ≤ tauDet ∧ tauDet + Ttrans ≤ pendulumPeriod P.L P.g ∧
        tStart = σ.tStar ⟨k.1, by omega⟩ + tauDet) →
      Set.Icc tStart (tStart + Ttrans) ⊆
        Set.Icc (σ.tStar ⟨k.1, by omega⟩) (σ.tStar ⟨k.1 + 1, by omega⟩)) ∧
    ∃ (Γf cDwell TOvershoot TFloor : ℝ),
      IsHybridPracticalISSConclusion P.N F σ.tStar σ.iStar tPickup T wBound qBound eta lam ρ
        xiNorm Vpre Tvec Tqs β γW γQ γEta eFloor Γf cDwell TOvershoot TFloor := by
  intro s delta deltaVel deltaAcc piReshape ep ev epsT xiNorm kappaQP kpZ kdZ kpXY kdXY
    alphaMin Vpre ρ lam vFloor aZ dZMat aXY dXYMat gZ gXY cLow cCommon β γW γQ γEta eFloor
  have hCD : ∀ i, ContDiff ℝ 2 (delta i) := fun i ↦
    contDiff_const.add ((contDiff_two_latchedQuinticSmoothstep hT).smul contDiff_const)
  have hS1 : ∀ t, HasDerivAt s (deriv s t) t :=
    fun t ↦ (hasDerivAt_latchedQuinticSmoothstep hT t).congr_deriv
      (hasDerivAt_latchedQuinticSmoothstep hT t).deriv.symm
  have hS2 : ∀ t, HasDerivAt (deriv s) (iteratedDeriv 2 s t) t := fun t ↦ by
    have hD1Eq : deriv s =
        fun u : ℝ ↦ unitClampedQuinticD1 ((u - tStart) / Ttrans) * (1 / Ttrans) :=
      funext fun u ↦ (hasDerivAt_latchedQuinticSmoothstep hT u).deriv
    have hAff : HasDerivAt (fun u : ℝ ↦ (u - tStart) / Ttrans) (1 / Ttrans) t := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id t).sub_const tStart).div_const Ttrans
    have hD2 : HasDerivAt (deriv s)
        ((unitClampedQuinticD2 ((t - tStart) / Ttrans) * (1 / Ttrans)) * (1 / Ttrans)) t := by
      rw [hD1Eq]
      exact ((hasDerivAt_unitClampedQuinticD1 ((t - tStart) / Ttrans)).comp t hAff).mul_const
        (1 / Ttrans)
    refine hD2.congr_deriv ?_
    rw [iteratedDeriv_succ', iteratedDeriv_one, hD2.deriv]
  have hPosBound : ∀ i t, ‖delta i t‖ ≤ ‖deltaOld i‖ + ‖deltaNew i - deltaOld i‖ := fun i t ↦ by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    have hSMem := latchedQuinticSmoothstep_mem_Icc (tStart := tStart) hT (t := t)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hSMem.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hSMem.2
  have hDeltaDeriv : ∀ i (t : ℝ) (j : Fin 3),
      HasDerivAt (fun u ↦ delta i u j) (deltaVel i t j) t := fun i t j ↦ by
    dsimp only [delta, deltaVel, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    simpa using ((hS1 t).mul_const (deltaNew i j - deltaOld i j)).const_add (deltaOld i j)
  have hDeltaVelDeriv : ∀ i (t : ℝ) (j : Fin 3),
      HasDerivAt (fun u ↦ deltaVel i u j) (deltaAcc i t j) t := fun i t j ↦ by
    dsimp only [deltaVel, deltaAcc, PiLp.smul_apply, smul_eq_mul]
    exact (hS2 t).mul_const (deltaNew i j - deltaOld i j)
  have hDeltaVelBound : ∀ i t, ‖deltaVel i t‖ ≤ vFloor := fun i t ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    calc |deriv s t| * ‖deltaNew i - deltaOld i‖
        ≤ (15 / (8 * Ttrans)) * ‖deltaNew i - deltaOld i‖ :=
          mul_le_mul_of_nonneg_right (deriv_latchedQuinticSmoothstep_abs_le hT t) (norm_nonneg _)
      _ ≤ (15 / (8 * Ttrans)) * maxDelta :=
          mul_le_mul_of_nonneg_left (hMaxDelta i) (by positivity)
  have hDeltaAccBound : ∀ i t, ‖deltaAcc i t‖ ≤ (15 / Ttrans ^ 2) * ‖deltaNew i - deltaOld i‖ :=
    fun i t ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (iteratedDeriv_two_latchedQuinticSmoothstep_abs_le hT t) (norm_nonneg _)
  have hDeltaBefore : ∀ i t, t ≤ tStart → delta i t = deltaOld i := fun i t ht ↦ by
    simp [delta, s, latchedQuinticSmoothstep_of_le ht]
  have hDeltaAfter : ∀ i t, tStart + Ttrans ≤ t → delta i t = deltaNew i := fun i t ht ↦ by
    simp [delta, s, latchedQuinticSmoothstep_of_ge hT ht]
  have hVFloorNn : 0 ≤ vFloor := mul_nonneg (by positivity) hMaxDeltaNn
  have hDeltaCompBound : ∀ i t (j : Fin 3), |deltaVel i t j| ≤ vFloor := fun i t j ↦ by
    have hCoord : |deltaVel i t j| ≤ ‖deltaVel i t‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (deltaVel i t) j
    exact hCoord.trans (hDeltaVelBound i t)
  have hCausal : ∀ i, IsCausalLocalController P.fMin P.fMax P.tauMax (piReshape i) := fun i ↦ by
    rw [← hGainsFMin, ← hGainsFMax, ← hGainsTauMax]
    exact reshapeCascadeController_mem_piLoc gains (delta i) (P.mDrone i) P.g
      (P.hmDrone i) P.hg
  have hDwellLatch : ∀ k : Fin (F - 1),
      (∃ tauDet : ℝ, 0 ≤ tauDet ∧ tauDet + Ttrans ≤ pendulumPeriod P.L P.g ∧
        tStart = σ.tStar ⟨k.1, by omega⟩ + tauDet) →
      Set.Icc tStart (tStart + Ttrans) ⊆
        Set.Icc (σ.tStar ⟨k.1, by omega⟩) (σ.tStar ⟨k.1 + 1, by omega⟩) := by
    rintro k ⟨tauDet, htau, hFit, rfl⟩
    exact (reshape_once_per_dwell_window σ k htau hT hFit).2.1
  have hi0 : Fin P.N := ⟨0, by have := P.hN; omega⟩
  have hEtaDom := mem_slackExcursionDomain_iff.mp (hSlackDom hi0)
  have hEta0 : 0 ≤ eta := hEtaDom.2.2.1
  have hEtaMax : eta ≤ 0.025 := hEtaDom.2.2.2.1.trans (slackExcursionBudget_iff.mp hH1).2.2.2
  have hKappaPos : 0 < kappaQP := div_pos gains.hWt gains.wt_add_we_pos
  have hkpZ : 0 < kpZ := mul_pos hKappaPos gains.hKpZ
  have hkdZ : 0 < kdZ := mul_pos hKappaPos gains.hKdZ
  have hkpXY : 0 < kpXY := mul_pos hKappaPos gains.hKpXY
  have hkdXY : 0 < kdXY := mul_pos hKappaPos gains.hKdXY
  obtain ⟨_, _, hAlphaZPos⟩ := modalLyapunovP_posDef_and_rate_pos hkpZ hkdZ hOverZ
  obtain ⟨_, _, hAlphaXYPos⟩ := modalLyapunovP_posDef_and_rate_pos hkpXY hkdXY hOverXY
  have hDetZ : 0 < (kdZ ^ 2 - 2 * kpZ) * 2 - kdZ ^ 2 := by linarith
  have hDetXY : 0 < (kdXY ^ 2 - 2 * kpXY) * 2 - kdXY ^ 2 := by linarith
  have haZ0 : 0 < kdZ ^ 2 - 2 * kpZ := by linarith
  have haXY0 : 0 < kdXY ^ 2 - 2 * kpXY := by linarith
  have hAlphaMinPos : 0 < alphaMin := lt_min hAlphaZPos hAlphaXYPos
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
        channel_lyapunov_nonneg'' haZ0 hDetZ (ζ t 0) (ζ t 1)
      have hRateMul : -modalDecayRate kpZ kdZ *
            droneChannelLyapunov (symmMatrix2 (kdZ ^ 2 - 2 * kpZ) kdZ 2) (ζ t 0) (ζ t 1) ≤
          -alphaMin * droneChannelLyapunov (symmMatrix2 (kdZ ^ 2 - 2 * kpZ) kdZ 2)
            (ζ t 0) (ζ t 1) :=
        mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hVnn
      exact hM.trans (add_le_add hRateMul le_rfl)
    · have hM := modal_channel_iss_2d_aux hkpXY hkdXY hOverXY hζ hV
      have hVnn : 0 ≤ droneChannelLyapunov (modalLyapunovP kpXY kdXY) (ζ t 0) (ζ t 1) :=
        channel_lyapunov_nonneg'' haXY0 hDetXY (ζ t 0) (ζ t 1)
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
    rw [missionSchedule_eq_segLeft tPickup T σ.tStar ⟨k, hk'⟩,
      missionSchedule_succ_eq_segRight tPickup T σ.tStar ⟨k, hk'⟩] at ht
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    funext i
    have hIntU := hQPInt ⟨k, hk'⟩ u i hu
    have hIntT := hQPInt ⟨k, hk'⟩ t i ht
    exact (qpActiveRegime_eq_interior hIntU.1 hIntU.2.1 hIntU.2.2.1 hIntU.2.2.2).trans
      (qpActiveRegime_eq_interior hIntT.1 hIntT.2.1 hIntT.2.2.1 hIntT.2.2.2).symm
  have hSub : Set.Icc tPickup T ⊆ Set.Ici 0 := fun _ ht ↦ htPickup.trans ht.1
  have hEpCont : ∀ i, ContinuousOn (ep i) (Set.Icc tPickup T) := fun i ↦ by
    have hpRefCont : ContinuousOn pRef (Set.Icc tPickup T) :=
      (continuous_iff_continuousAt.mpr fun t ↦ (hPRef t).continuousAt).continuousOn
    have hDeltaCont : ContinuousOn (delta i) (Set.Icc tPickup T) :=
      ((hCD i).continuous).continuousOn
    have hShiftCont : ContinuousOn
        (fun u ↦ antiSwingShift gains.kSwing gains.sMax (x u).payload.vel) (Set.Icc tPickup T) :=
      (continuous_antiSwingShift gains.hKSwing gains.hSMax).comp_continuousOn (hTraj.2.1.mono hSub)
    have hEqEp : ep i = fun u ↦ (pRef u + delta i u + gains.dRope • unitE3) +
        antiSwingShift gains.kSwing gains.sMax (x u).payload.vel - ((x u).drone i).pos := by
      ext u j; simp [ep, slotPosError_apply, dynamicSlotPos_apply, nominalSlotPos_apply]
    rw [hEqEp]
    exact (((hpRefCont.add hDeltaCont).add continuousOn_const).add hShiftCont).sub
      ((hTraj.2.2.1 i).1.mono hSub)
  have hEvCont : ∀ i, ContinuousOn (ev i) (Set.Icc tPickup T) := fun i ↦
    ((continuous_iff_continuousAt.mpr fun t ↦ (hVRef t).continuousAt).continuousOn).sub
      ((hTraj.2.2.1 i).2.1.mono hSub)
  let sDotX : Fin (F + 1) → Fin P.N → ℝ → ℝ := fun _ i t ↦ sDot i 0 t + deltaVel i t 0
  let sDotY : Fin (F + 1) → Fin P.N → ℝ → ℝ := fun _ i t ↦ sDot i 1 t + deltaVel i t 1
  let dZ : Fin (F + 1) → Fin P.N → ℝ → ℝ := fun _ i t ↦
    let obs : ℝ → LocalObservation := fun u ↦
      ⟨(x u).drone i, cableTension (Tvec i u), (x u).payload.vel, pRef, vRef⟩
    aRef t 2 - (cableTension (Tvec i t) * (1 - Real.cos (theta i t)) -
      (piReshape i obs t).1 * (1 - (((x t).drone i).att : Matrix (Fin 3) (Fin 3) ℝ) 2 2) +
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
        HasDerivAt (fun u ↦ ![ep i u 2, ev i u 2])
          (companionMatrix2 kpZ kdZ *ᵥ ![ep i t 2, ev i t 2] + ![0, dZ k i t]) t ∧
        HasDerivAt (fun u ↦ ![ep i u 0, ev i u 0])
          (companionMatrix2 kpXY kdXY *ᵥ ![ep i t 0, ev i t 0] + ![sDotX k i t, dX k i t]) t ∧
        HasDerivAt (fun u ↦ ![ep i u 1, ev i u 1])
          (companionMatrix2 kpXY kdXY *ᵥ ![ep i t 1, ev i t 1] + ![sDotY k i t, dY k i t]) t ∧
        HasDerivAt (fun u ↦ epsT_seg k i u) (-alphaT * epsT_seg k i t + dT k i t) t ∧
        |sDotX k i t| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qBound + cEta * eta +
          (cFloor + vFloor) ∧
        |sDotY k i t| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qBound + cEta * eta +
          (cFloor + vFloor) ∧
        |dZ k i t| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qBound + cEta * eta +
          (cFloor + vFloor) + cTilt * (cableTension (Tvec i t) * (1 - Real.cos (theta i t))) ∧
        |dX k i t| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qBound + cEta * eta +
          (cFloor + vFloor) ∧
        |dY k i t| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qBound + cEta * eta +
          (cFloor + vFloor) ∧
        |dT k i t| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qBound + cEta * eta +
          (cFloor + vFloor) := by
    intro k _ _ t ht i hik
    have htGe0 := nonneg_time_in_segment_Ioo' σ htPickup hHorizPos k ht
    have hNoFault := not_fault_time_in_segment_Ioo' σ k ht
    obtain ⟨_, _, hDrones⟩ := hTraj.2.2.2.1 t htGe0 hNoFault
    obtain ⟨hPDrone, vDot, _, _, hVDrone, _, _, hEOM, _⟩ := hDrones i
    let obs : ℝ → LocalObservation := fun u ↦
      ⟨(x u).drone i, cableTension (Tvec i u), (x u).payload.vel, pRef, vRef⟩
    have hAltZero : deltaVel i t 2 = 0 := by
      dsimp only [deltaVel, PiLp.smul_apply, smul_eq_mul]
      rw [PiLp.sub_apply, hHorizReshape i, sub_self, mul_zero]
    have hAltBase := reshape_closedLoop_altitude_error_ode_qpScaled gains (delta i) (deltaVel i)
      (P.mDrone i) P.g (P.hmDrone i) P.hg pRef vRef (fun u ↦ ((x u).drone i).pos)
      (fun u ↦ ((x u).drone i).vel) (fun u ↦ (x u).payload.vel) (Tvec i) (wDrone i)
      (fun u ↦ ((x u).drone i).att) (fun u ↦ ((x u).drone i).omega) t (aRef t) vDot (theta i t)
      (hPRef t) (hVRef t) hPDrone hVDrone (hDeltaDeriv i t 2) obs (fun _ ↦ rfl) hEOM
      (hTensZ i t) (hQPInt k t i ht)
    rw [hAltZero] at hAltBase
    have hXODE := reshape_closedLoop_horizontal_error_ode_qpScaled gains (delta i) (deltaVel i)
      (P.mDrone i) P.g (P.hmDrone i) P.hg pRef vRef (fun u ↦ ((x u).drone i).pos)
      (fun u ↦ ((x u).drone i).vel) (fun u ↦ (x u).payload.vel) (Tvec i) (wDrone i)
      (fun u ↦ ((x u).drone i).att) t (aRef t) vDot 0 (sDot i 0 t) (horizDist i 0 t)
      (hPRef t) (hVRef t) hPDrone hVDrone (hDeltaDeriv i t 0) (hShiftDeriv i t 0) obs hEOM
      (hQPInt k t i ht) (hHorizAccel k t i 0 ht hik)
    have hYODE := reshape_closedLoop_horizontal_error_ode_qpScaled gains (delta i) (deltaVel i)
      (P.mDrone i) P.g (P.hmDrone i) P.hg pRef vRef (fun u ↦ ((x u).drone i).pos)
      (fun u ↦ ((x u).drone i).vel) (fun u ↦ (x u).payload.vel) (Tvec i) (wDrone i)
      (fun u ↦ ((x u).drone i).att) t (aRef t) vDot 1 (sDot i 1 t) (horizDist i 1 t)
      (hPRef t) (hVRef t) hPDrone hVDrone (hDeltaDeriv i t 1) (hShiftDeriv i t 1) obs hEOM
      (hQPInt k t i ht) (hHorizAccel k t i 1 ht hik)
    obtain ⟨hdEpsT, hs0Bd, hs1Bd, hdZBd, hdXBd, hdYBd, hdTBd⟩ := hResidBounds k t ht i hik
    have hs0' : |sDotX k i t| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qBound + cEta * eta +
        (cFloor + vFloor) := by
      have h1 := (abs_add_le (sDot i 0 t) (deltaVel i t 0)).trans
        (add_le_add hs0Bd (hDeltaCompBound i t 0))
      dsimp only [sDotX]; linarith
    have hs1' : |sDotY k i t| ≤ cW * (‖wDrone i t‖ + ‖wPayload t‖) + cQ * qBound + cEta * eta +
        (cFloor + vFloor) := by
      have h1 := (abs_add_le (sDot i 1 t) (deltaVel i t 1)).trans
        (add_le_add hs1Bd (hDeltaCompBound i t 1))
      dsimp only [sDotY]; linarith
    refine ⟨hAltBase, hXODE, hYODE, hdEpsT, hs0', hs1', ?_, ?_, ?_, ?_⟩
    · exact hdZBd.trans (by linarith)
    · exact hdXBd.trans (by linarith)
    · exact hdYBd.trans (by linarith)
    · exact hdTBd.trans (by linarith)
  obtain ⟨Γf, cDwell, TOvershoot, TFloor, _, hGen⟩ := hybridPracticalISS_general P σ htPickup
    hHoriz0 hHorizPos activeSet hH3 theta hThetaMax hMargin wDrone wPayload hwBound.1 hqBound hEta0
    hDist hTilt (kpZ := kpZ) (kdZ := kdZ) (kpXY := kpXY) (kdXY := kdXY)
    haZ0 hDetZ haXY0 hDetXY hAlphaMinPos hAT hwZ hwXY hKappa
    hcW hcTilt (add_nonneg hcFloor hVFloorNn) hcRedist hgZPos hgXYPos hChan ep ev Tvec Tqs
    epsT_seg sDotX sDotY dZ dX dY dT bf hEpCont hEvCont hTvecBound hEpsTCont hEpsTEq hEpsTJump
    hBfBound hClosedLoopODE
  have hGen' : IsHybridPracticalISSConclusion P.N F σ.tStar σ.iStar tPickup T wBound qBound eta
      lam ρ xiNorm Vpre Tvec Tqs β γW γQ γEta eFloor Γf cDwell TOvershoot TFloor := by
    simpa only [← modalLyapunovP_def] using hGen
  exact ⟨hCD, hPosBound, hDeltaDeriv, hDeltaVelDeriv, hDeltaVelBound, hDeltaAccBound,
    hDeltaBefore, hDeltaAfter, hCausal, hEtaMax, hDwellLatch, Γf, cDwell, TOvershoot, TFloor,
    hGen'⟩

end Papers.arxiv_2605_05339
