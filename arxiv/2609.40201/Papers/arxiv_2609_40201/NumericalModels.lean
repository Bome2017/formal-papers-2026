module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minsen Yuan, Amanuel Adane, James Humann,
   Yue Yu, "Nonlinear Trajectory Optimization Models for Uncrewed Aerial Vehicles with Mobile
   Charging Support", arXiv:2609.40201 (v1), https://arxiv.org/abs/2609.40201v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_40201.Defs
public import Papers.arxiv_2609_40201.MINLP
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Circular Charging Regions, CC–CV Battery Dynamics, MINLP Reformulations, and Numerical Setup

Circular mobile charging regions (`\eqref{eq: defChargingCondition}`), nonlinear CC–CV charging
and linear discharging dynamics (`\eqref{eqn:charging_dynamic}`,
`\eqref{eqn: discharging_dynamics}`), global $C^1$ smoothness, Appendix B.2 piecewise CC–CV
binary reformulation (`\eqref{eqn:charging_branch}`), Appendix B.3 elimination of redundant
circular speed constraints (`\eqref{eq: lessRedundantCharging}`), and Section IV-A numerical setup
and planar non-vacuity witness from Yuan, Adane, Humann, and Yu (`arXiv:2609.40201v1`).

## Source correspondence

Anchored to `numerical/numerical.tex` (lines 1–60) and
`Appendix/proof.tex` (lines 81–126).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2609_40201

/-! ### Circular mobile charging regions -/

/-- Circular mobile charging region constraint map `g_j(r_k, r_{k+1}, s_k) ∈ ℝ^3` requiring both
endpoints to lie in `B̄(center j, radius j)` and `‖r_k - r_{k+1}‖ ≤ vc * s_k`. -/
def circularChargeConstr {d J : ℕ} (center : Fin J → EuclideanSpace ℝ (Fin d))
    (radius : Fin J → ℝ) (vc : ℝ) (j : Fin J)
    (rCurr rNext : EuclideanSpace ℝ (Fin d)) (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![‖rCurr - center j‖ - radius j, ‖rNext - center j‖ - radius j,
    ‖rCurr - rNext‖ - vc * s]

/-- Defining formula for `circularChargeConstr`. -/
theorem circularChargeConstr_def {d J : ℕ} (center : Fin J → EuclideanSpace ℝ (Fin d))
    (radius : Fin J → ℝ) (vc : ℝ) (j : Fin J)
    (rCurr rNext : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    circularChargeConstr center radius vc j rCurr rNext s =
      WithLp.toLp 2 ![‖rCurr - center j‖ - radius j, ‖rNext - center j‖ - radius j,
        ‖rCurr - rNext‖ - vc * s] := by rfl

@[simp, grind =]
theorem circularChargeConstr_apply {d J : ℕ} (center : Fin J → EuclideanSpace ℝ (Fin d))
    (radius : Fin J → ℝ) (vc : ℝ) (j : Fin J)
    (rCurr rNext : EuclideanSpace ℝ (Fin d)) (s : ℝ) (m : Fin 3) :
    circularChargeConstr center radius vc j rCurr rNext s m =
      ![‖rCurr - center j‖ - radius j, ‖rNext - center j‖ - radius j,
        ‖rCurr - rNext‖ - vc * s] m := by rfl

private lemma circularChargeConstr_zero {d J : ℕ} (center : Fin J → EuclideanSpace ℝ (Fin d))
    (radius : Fin J → ℝ) (vc : ℝ) (j : Fin J)
    (rCurr rNext : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    circularChargeConstr center radius vc j rCurr rNext s 0 = ‖rCurr - center j‖ - radius j := by
  rfl

private lemma circularChargeConstr_one {d J : ℕ} (center : Fin J → EuclideanSpace ℝ (Fin d))
    (radius : Fin J → ℝ) (vc : ℝ) (j : Fin J)
    (rCurr rNext : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    circularChargeConstr center radius vc j rCurr rNext s 1 = ‖rNext - center j‖ - radius j := by
  rfl

private lemma circularChargeConstr_two {d J : ℕ} (center : Fin J → EuclideanSpace ℝ (Fin d))
    (radius : Fin J → ℝ) (vc : ℝ) (j : Fin J)
    (rCurr rNext : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    circularChargeConstr center radius vc j rCurr rNext s 2 = ‖rCurr - rNext‖ - vc * s := by
  rfl

/-- Componentwise nonpositivity of `circularChargeConstr` characterizes closed-ball membership of
both endpoints together with `dist rCurr rNext ≤ vc * s`. -/
theorem circularChargeConstr_nonpos_iff {d J : ℕ}
    (center : Fin J → EuclideanSpace ℝ (Fin d)) (radius : Fin J → ℝ) (vc : ℝ) (j : Fin J)
    (rCurr rNext : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    (∀ m : Fin 3, circularChargeConstr center radius vc j rCurr rNext s m ≤ 0) ↔
      rCurr ∈ Metric.closedBall (center j) (radius j) ∧
        rNext ∈ Metric.closedBall (center j) (radius j) ∧ dist rCurr rNext ≤ vc * s := by
  simp only [Fin.forall_fin_succ, Fin.isValue, circularChargeConstr_apply,
    Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.forall_iff, and_true,
    sub_nonpos, Metric.mem_closedBall, dist_eq_norm]

/-- By convexity of closed balls in `EuclideanSpace ℝ (Fin d)`, componentwise nonpositivity of
`circularChargeConstr` forces the whole segment `[rCurr, rNext]ℝ` inside `closedBall`. -/
theorem segment_subset_closedBall_of_circularChargeConstr {d J : ℕ}
    (center : Fin J → EuclideanSpace ℝ (Fin d)) (radius : Fin J → ℝ) (vc : ℝ) (j : Fin J)
    {rCurr rNext : EuclideanSpace ℝ (Fin d)} {s : ℝ}
    (h : ∀ m : Fin 3, circularChargeConstr center radius vc j rCurr rNext s m ≤ 0) :
    segment ℝ rCurr rNext ⊆ Metric.closedBall (center j) (radius j) := by
  obtain ⟨h1, h2, _⟩ := (circularChargeConstr_nonpos_iff center radius vc j rCurr rNext s).mp h
  exact (convex_closedBall (center j) (radius j)).segment_subset h1 h2

/-- Joint continuity of `circularChargeConstr` in `(rCurr, rNext, s)`. -/
theorem continuous_circularChargeConstr {d J : ℕ}
    (center : Fin J → EuclideanSpace ℝ (Fin d)) (radius : Fin J → ℝ) (vc : ℝ) (j : Fin J) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ ↦
      circularChargeConstr center radius vc j p.1 p.2.1 p.2.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun m ↦ ?_)
  fin_cases m
  · exact (continuous_norm.comp (continuous_fst.sub continuous_const)).sub continuous_const
  · exact (continuous_norm.comp
      ((continuous_fst.comp continuous_snd).sub continuous_const)).sub continuous_const
  · exact (continuous_norm.comp (continuous_fst.sub (continuous_fst.comp continuous_snd))).sub
      (continuous_const.mul (continuous_snd.comp continuous_snd))

/-! ### Nonlinear CC–CV charging and linear discharging dynamics -/

/-- Charging time constant `σ = (e_max - e_th) / κ`. -/
def cccvTimeConst (eMax eTh kappa : ℝ) : ℝ := (eMax - eTh) / kappa
/-- Defining formula for `cccvTimeConst`. -/
theorem cccvTimeConst_def (eMax eTh kappa : ℝ) :
    cccvTimeConst eMax eTh kappa = (eMax - eTh) / kappa := by rfl

/-- Positivity of `cccvTimeConst` when `eTh < eMax` and `0 < kappa`. -/
theorem cccvTimeConst_pos {eMax eTh kappa : ℝ} (he : eTh < eMax) (hk : 0 < kappa) :
    0 < cccvTimeConst eMax eTh kappa := div_pos (sub_pos.mpr he) hk

/-- Constant-voltage (CV) exponential charging map `γ(e, t) = e_max - (e_max - e) exp(-t / σ)`. -/
def cvChargeMap (eMax eTh kappa e t : ℝ) : ℝ :=
  eMax - (eMax - e) * Real.exp (-t / cccvTimeConst eMax eTh kappa)
/-- Defining formula for `cvChargeMap`. -/
theorem cvChargeMap_def (eMax eTh kappa : ℝ) :
    cvChargeMap eMax eTh kappa =
      fun e t ↦ eMax - (eMax - e) * Real.exp (-t / cccvTimeConst eMax eTh kappa) := by rfl
@[simp, grind =]
theorem cvChargeMap_apply (eMax eTh kappa e t : ℝ) :
    cvChargeMap eMax eTh kappa e t =
      eMax - (eMax - e) * Real.exp (-t / cccvTimeConst eMax eTh kappa) := by rfl

/-- CC–CV transition time `τ(e) = (e_th - e) / κ`. -/
def cccvTransitionTime (eTh kappa e : ℝ) : ℝ := (eTh - e) / kappa
/-- Defining formula for `cccvTransitionTime`. -/
theorem cccvTransitionTime_def (eTh kappa : ℝ) :
    cccvTransitionTime eTh kappa = fun e ↦ (eTh - e) / kappa := by rfl
@[simp, grind =]
theorem cccvTransitionTime_apply (eTh kappa e : ℝ) :
    cccvTransitionTime eTh kappa e = (eTh - e) / kappa := by rfl

/-- Piecewise CC–CV charging dynamics `f_c(e, c)`. -/
def cccvChargeMap (eMax eTh kappa e c : ℝ) : ℝ :=
  if e < eTh then
    if c ≤ cccvTransitionTime eTh kappa e then e + kappa * c
    else cvChargeMap eMax eTh kappa eTh (c - cccvTransitionTime eTh kappa e)
  else cvChargeMap eMax eTh kappa e c
/-- Defining formula for `cccvChargeMap`. -/
theorem cccvChargeMap_def (eMax eTh kappa : ℝ) :
    cccvChargeMap eMax eTh kappa = fun e c ↦
      if e < eTh then
        if c ≤ cccvTransitionTime eTh kappa e then e + kappa * c
        else cvChargeMap eMax eTh kappa eTh (c - cccvTransitionTime eTh kappa e)
      else cvChargeMap eMax eTh kappa e c := by rfl
@[simp, grind =]
theorem cccvChargeMap_apply (eMax eTh kappa e c : ℝ) :
    cccvChargeMap eMax eTh kappa e c =
      if e < eTh then
        if c ≤ cccvTransitionTime eTh kappa e then e + kappa * c
        else cvChargeMap eMax eTh kappa eTh (c - cccvTransitionTime eTh kappa e)
      else cvChargeMap eMax eTh kappa e c := by rfl

/-- Linear discharging dynamics `f_d(e, t) = e - ζ * t`. -/
def linearDischargeMap (zeta e t : ℝ) : ℝ := e - zeta * t
/-- Defining formula for `linearDischargeMap`. -/
theorem linearDischargeMap_def (zeta : ℝ) :
    linearDischargeMap zeta = fun e t ↦ e - zeta * t := by rfl
@[simp, grind =]
theorem linearDischargeMap_apply (zeta e t : ℝ) :
    linearDischargeMap zeta e t = e - zeta * t := by rfl

/-- Zero-duration identity for CC–CV charging and linear discharging whenever `0 < kappa`. -/
theorem hasZeroDurationIdentity_cccvChargeMap_linearDischargeMap {eMax eTh kappa zeta : ℝ}
    (hk : 0 < kappa) :
    HasZeroDurationIdentity (cccvChargeMap eMax eTh kappa) (linearDischargeMap zeta) := by
  refine ⟨fun e ↦ ?_, fun e ↦ by simp⟩
  rw [cccvChargeMap_apply]
  split_ifs with he hc
  · ring
  · exact False.elim (hc (div_nonneg (sub_nonneg.mpr he.le) hk.le))
  · simp

/-- Transition-point value matching at `c = τ(e)` (`e < e_th`, `0 < κ`). -/
theorem cccvChargeMap_at_transition {eMax eTh kappa e : ℝ} (hk : 0 < kappa) (he : e < eTh) :
    cccvChargeMap eMax eTh kappa e (cccvTransitionTime eTh kappa e) = eTh ∧
      cvChargeMap eMax eTh kappa eTh (cccvTransitionTime eTh kappa e -
        cccvTransitionTime eTh kappa e) = eTh := by
  have h1 : e + kappa * ((eTh - e) / kappa) = eTh := by field_simp [hk.ne']; ring
  simp [cccvChargeMap_apply, he, h1]

/-- Threshold-line value matching at `e = e_th`. -/
theorem cccvChargeMap_at_threshold (eMax eTh kappa c : ℝ) :
    cccvChargeMap eMax eTh kappa eTh c = cvChargeMap eMax eTh kappa eTh c ∧
      cvChargeMap eMax eTh kappa eTh (c - cccvTransitionTime eTh kappa eTh) =
        cvChargeMap eMax eTh kappa eTh c := by
  simp

/-- Explicit partial derivative `∂f_c/∂e` of `cccvChargeMap`. -/
def cccvChargeDerivE (eMax eTh kappa e c : ℝ) : ℝ :=
  if e < eTh then
    if c ≤ cccvTransitionTime eTh kappa e then 1
    else Real.exp (-(c - cccvTransitionTime eTh kappa e) / cccvTimeConst eMax eTh kappa)
  else Real.exp (-c / cccvTimeConst eMax eTh kappa)
/-- Defining formula for `cccvChargeDerivE`. -/
theorem cccvChargeDerivE_def (eMax eTh kappa : ℝ) :
    cccvChargeDerivE eMax eTh kappa = fun e c ↦
      if e < eTh then
        if c ≤ cccvTransitionTime eTh kappa e then 1
        else Real.exp (-(c - cccvTransitionTime eTh kappa e) / cccvTimeConst eMax eTh kappa)
      else Real.exp (-c / cccvTimeConst eMax eTh kappa) := by rfl
@[simp, grind =]
theorem cccvChargeDerivE_apply (eMax eTh kappa e c : ℝ) :
    cccvChargeDerivE eMax eTh kappa e c =
      if e < eTh then
        if c ≤ cccvTransitionTime eTh kappa e then 1
        else Real.exp (-(c - cccvTransitionTime eTh kappa e) / cccvTimeConst eMax eTh kappa)
      else Real.exp (-c / cccvTimeConst eMax eTh kappa) := by rfl

/-- Explicit partial derivative `∂f_c/∂c` of `cccvChargeMap`. -/
def cccvChargeDerivC (eMax eTh kappa e c : ℝ) : ℝ :=
  if e < eTh then
    if c ≤ cccvTransitionTime eTh kappa e then kappa
    else kappa * Real.exp (-(c - cccvTransitionTime eTh kappa e) / cccvTimeConst eMax eTh kappa)
  else
    ((eMax - e) / cccvTimeConst eMax eTh kappa) * Real.exp (-c / cccvTimeConst eMax eTh kappa)
/-- Defining formula for `cccvChargeDerivC`. -/
theorem cccvChargeDerivC_def (eMax eTh kappa : ℝ) :
    cccvChargeDerivC eMax eTh kappa = fun e c ↦
      if e < eTh then
        if c ≤ cccvTransitionTime eTh kappa e then kappa
        else kappa * Real.exp (-(c - cccvTransitionTime eTh kappa e) / cccvTimeConst eMax eTh kappa)
      else ((eMax - e) / cccvTimeConst eMax eTh kappa) *
        Real.exp (-c / cccvTimeConst eMax eTh kappa) := by rfl
@[simp, grind =]
theorem cccvChargeDerivC_apply (eMax eTh kappa e c : ℝ) :
    cccvChargeDerivC eMax eTh kappa e c =
      if e < eTh then
        if c ≤ cccvTransitionTime eTh kappa e then kappa
        else kappa * Real.exp (-(c - cccvTransitionTime eTh kappa e) / cccvTimeConst eMax eTh kappa)
      else ((eMax - e) / cccvTimeConst eMax eTh kappa) *
        Real.exp (-c / cccvTimeConst eMax eTh kappa) := by rfl

/-- Continuous linear Fréchet derivative candidate `Df_c(e, c) : ℝ × ℝ →L[ℝ] ℝ`. -/
def cccvChargeFDeriv (eMax eTh kappa : ℝ) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (cccvChargeDerivE eMax eTh kappa p.1 p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (cccvChargeDerivC eMax eTh kappa p.1 p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ
/-- Defining formula for `cccvChargeFDeriv`. -/
theorem cccvChargeFDeriv_def (eMax eTh kappa : ℝ) :
    cccvChargeFDeriv eMax eTh kappa = fun p ↦
      (cccvChargeDerivE eMax eTh kappa p.1 p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (cccvChargeDerivC eMax eTh kappa p.1 p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ := by rfl
@[simp, grind =]
theorem cccvChargeFDeriv_apply (eMax eTh kappa : ℝ) (p v : ℝ × ℝ) :
    cccvChargeFDeriv eMax eTh kappa p v =
      cccvChargeDerivE eMax eTh kappa p.1 p.2 * v.1 +
        cccvChargeDerivC eMax eTh kappa p.1 p.2 * v.2 := by
  rw [cccvChargeFDeriv_def]; rfl

/-- Partial derivative matching at `e = e_th` (`e_th < e_max`, `0 < κ`). -/
theorem cccvChargeDeriv_at_threshold {eMax eTh kappa c : ℝ} (he : eTh < eMax) (hk : 0 < kappa) :
    cccvChargeDerivE eMax eTh kappa eTh c = Real.exp (-c / cccvTimeConst eMax eTh kappa) ∧
      cccvChargeDerivC eMax eTh kappa eTh c =
        kappa * Real.exp (-c / cccvTimeConst eMax eTh kappa) := by
  have hne : eMax - eTh ≠ 0 := (sub_pos.mpr he).ne'
  refine ⟨by simp, ?_⟩
  simp only [cccvChargeDerivC_apply, lt_self_iff_false, ↓reduceIte, cccvTimeConst_def]
  field_simp [hne, hk.ne']

/-! #### Private analytic gluing helpers for CC–CV smoothness -/

private def cccvScalarProfile (eMax eTh kappa u : ℝ) : ℝ :=
  if u ≤ eTh then u else cvChargeMap eMax eTh kappa eTh ((u - eTh) / kappa)

private def cccvScalarProfileDeriv (eMax eTh u : ℝ) : ℝ :=
  if u ≤ eTh then 1 else Real.exp (-(u - eTh) / (eMax - eTh))

private lemma cccv_exp_arg_eq {eMax eTh kappa e c : ℝ} (he : eMax - eTh ≠ 0) (hk : kappa ≠ 0) :
    -(c - cccvTransitionTime eTh kappa e) / cccvTimeConst eMax eTh kappa =
      -(e + kappa * c - eTh) / (eMax - eTh) := by
  rw [cccvTransitionTime_apply, cccvTimeConst_def]; field_simp [he, hk]; ring

private lemma hasDerivAt_cccvScalarProfile {eMax eTh kappa : ℝ} (he : eTh < eMax)
    (hk : 0 < kappa) (u : ℝ) :
    HasDerivAt (cccvScalarProfile eMax eTh kappa) (cccvScalarProfileDeriv eMax eTh u) u := by
  have hne : eMax - eTh ≠ 0 := (sub_pos.mpr he).ne'
  let g : ℝ → ℝ := fun x ↦ eMax - (eMax - eTh) * Real.exp (-(x - eTh) / (eMax - eTh))
  have hg : ∀ x : ℝ, HasDerivAt g (Real.exp (-(x - eTh) / (eMax - eTh))) x := fun x ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ -(y - eTh) / (eMax - eTh)) ((-1) / (eMax - eTh)) x :=
      ((hasDerivAt_id x).sub_const eTh).neg.div_const (eMax - eTh)
    have hsub := (hasDerivAt_const x eMax).sub (((Real.hasDerivAt_exp _).comp x hlin).const_mul
      (eMax - eTh))
    have hder : 0 - (eMax - eTh) * (Real.exp (-(x - eTh) / (eMax - eTh)) *
        ((-1) / (eMax - eTh))) = Real.exp (-(x - eTh) / (eMax - eTh)) := by
      field_simp [hne]; ring
    exact hder ▸ hsub.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hEqIci : ∀ x ∈ Set.Ici eTh, cccvScalarProfile eMax eTh kappa x = g x := fun x hx ↦ by
    rw [cccvScalarProfile]; split_ifs with hle
    · rw [le_antisymm hle hx]; dsimp [g]; simp
    · rw [cvChargeMap_apply, cccvTimeConst_def]; congr 2; field_simp [hne, hk.ne']
  rcases lt_trichotomy u eTh with hlt | heq | hgt
  · have hev : cccvScalarProfile eMax eTh kappa =ᶠ[𝓝 u] id := by
      filter_upwards [Iio_mem_nhds hlt] with x hx; simp [cccvScalarProfile, le_of_lt hx]
    rw [cccvScalarProfileDeriv, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt.le))]
    exact (hasDerivAt_id u).congr_of_eventuallyEq hev
  · rw [heq, cccvScalarProfileDeriv, ite_eq_left_iff.mpr (fun h ↦ False.elim (h le_rfl))]
    have hleft : HasDerivWithinAt (cccvScalarProfile eMax eTh kappa) 1 (Set.Iic eTh) eTh :=
      (hasDerivWithinAt_id eTh (Set.Iic eTh)).congr
        (fun x (hx : x ≤ eTh) ↦ by simp [cccvScalarProfile, hx])
        (by simp [cccvScalarProfile])
    have hright : HasDerivWithinAt (cccvScalarProfile eMax eTh kappa) 1 (Set.Ici eTh) eTh :=
      (by simpa [g] using (hg eTh).hasDerivWithinAt :
        HasDerivWithinAt g 1 (Set.Ici eTh) eTh).congr hEqIci (hEqIci eTh le_rfl)
    rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := eTh)]
    exact hleft.union hright
  · have hev : cccvScalarProfile eMax eTh kappa =ᶠ[𝓝 u] g := by
      filter_upwards [Ioi_mem_nhds hgt] with x hx; exact hEqIci x (le_of_lt hx)
    rw [cccvScalarProfileDeriv, ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_le.mpr hgt) h))]
    exact (hg u).congr_of_eventuallyEq hev

private lemma hasFDerivAt_cccvScalarProfile_comp {eMax eTh kappa : ℝ} (he : eTh < eMax)
    (hk : 0 < kappa) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ cccvScalarProfile eMax eTh kappa (q.1 + kappa * q.2))
      ((cccvScalarProfileDeriv eMax eTh (p.1 + kappa * p.2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (kappa * cccvScalarProfileDeriv eMax eTh (p.1 + kappa * p.2)) •
        ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hsnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have hlin := hfst.add (hsnd.const_smul kappa)
  have hcomp := (hasDerivAt_cccvScalarProfile he hk (p.1 + kappa * p.2)).comp_hasFDerivAt p hlin
  refine hcomp.congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨de, dc⟩; simp; ring

private lemma hasFDerivAt_cvChargeMap (eMax eTh kappa : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ cvChargeMap eMax eTh kappa q.1 q.2)
      (Real.exp (-p.2 / cccvTimeConst eMax eTh kappa) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (((eMax - p.1) / cccvTimeConst eMax eTh kappa) *
          Real.exp (-p.2 / cccvTimeConst eMax eTh kappa)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  set σ := cccvTimeConst eMax eTh kappa
  have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hsnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ eMax - q.1) (-ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    ((hasFDerivAt_const eMax p).sub hfst).congr_fderiv
      (by apply ContinuousLinearMap.ext; rintro ⟨de, dc⟩; simp)
  have harg : HasFDerivAt (fun q : ℝ × ℝ ↦ -q.2 / σ)
      ((-1 / σ) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (hsnd.const_smul (-1 / σ)).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
  have h2 := (Real.hasDerivAt_exp (-p.2 / σ)).comp_hasFDerivAt p harg
  refine ((hasFDerivAt_const eMax p).sub (h1.mul h2)).congr_fderiv ?_
    |>.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by simp [σ])
  apply ContinuousLinearMap.ext; rintro ⟨de, dc⟩; simp [smul_eq_mul]; ring

private lemma cccvChargeMap_eq_scalarProfile_of_le {eMax eTh kappa : ℝ} (hk : 0 < kappa)
    {q : ℝ × ℝ} (hq1 : q.1 ≤ eTh) (hq2 : 0 ≤ q.2) :
    cccvChargeMap eMax eTh kappa q.1 q.2 =
      cccvScalarProfile eMax eTh kappa (q.1 + kappa * q.2) := by
  rw [cccvChargeMap_apply, cccvScalarProfile]
  rcases lt_or_eq_of_le hq1 with hlt | heq
  · simp only [hlt, ↓reduceIte]
    have hiff : q.2 ≤ cccvTransitionTime eTh kappa q.1 ↔ q.1 + kappa * q.2 ≤ eTh := by
      rw [cccvTransitionTime_apply, le_div_iff₀ hk]; constructor <;> intro h <;> linarith
    split_ifs with h1 h2 h2
    · rfl
    · exact False.elim (h2 (hiff.mp h1))
    · exact False.elim (h1 (hiff.mpr h2))
    · congr 2; rw [cccvTransitionTime_apply]; field_simp [hk.ne']; ring
  · rw [heq, ite_eq_right_iff.mpr (fun h ↦ False.elim (lt_irrefl _ h))]
    rcases eq_or_lt_of_le hq2 with h0 | hpos
    · simp [← h0]
    · have hgt : ¬ (eTh + kappa * q.2 ≤ eTh) := by nlinarith
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hgt h))]
      congr 2; field_simp [hk.ne']; ring

private lemma cccvChargeFDeriv_eq_scalarProfile_of_le {eMax eTh kappa : ℝ} (he : eTh < eMax)
    (hk : 0 < kappa) {q : ℝ × ℝ} (hq1 : q.1 ≤ eTh) (hq2 : 0 ≤ q.2) :
    cccvChargeFDeriv eMax eTh kappa q =
      (cccvScalarProfileDeriv eMax eTh (q.1 + kappa * q.2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (kappa * cccvScalarProfileDeriv eMax eTh (q.1 + kappa * q.2)) •
        ContinuousLinearMap.snd ℝ ℝ ℝ := by
  have hne : eMax - eTh ≠ 0 := (sub_pos.mpr he).ne'
  rw [cccvChargeFDeriv_def]; dsimp only
  rcases lt_or_eq_of_le hq1 with hlt | heq
  · rw [cccvChargeDerivE_apply, cccvChargeDerivC_apply, cccvScalarProfileDeriv]
    simp only [hlt, ↓reduceIte]
    have hiff : q.2 ≤ cccvTransitionTime eTh kappa q.1 ↔ q.1 + kappa * q.2 ≤ eTh := by
      rw [cccvTransitionTime_apply, le_div_iff₀ hk]; constructor <;> intro h <;> linarith
    split_ifs with h1 h2 h2
    · simp
    · exact False.elim (h2 (hiff.mp h1))
    · exact False.elim (h1 (hiff.mpr h2))
    · rw [cccv_exp_arg_eq hne hk.ne']
  · have hT := cccvChargeDeriv_at_threshold (c := q.2) he hk
    rw [heq, hT.1, hT.2, cccvScalarProfileDeriv]
    rcases eq_or_lt_of_le hq2 with h0 | hpos
    · simp [← h0]
    · have hgt : ¬ (eTh + kappa * q.2 ≤ eTh) := by nlinarith
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hgt h))]
      have harg : -q.2 / cccvTimeConst eMax eTh kappa =
          -(eTh + kappa * q.2 - eTh) / (eMax - eTh) := by
        rw [cccvTimeConst_def]; field_simp [hne, hk.ne']; ring
      rw [harg]

/-- On `ℝ × [0, ∞)`, `cccvChargeMap` admits `cccvChargeFDeriv` as its Fréchet derivative within
`Set.univ ×ˢ Set.Ici 0`. -/
theorem hasFDerivWithinAt_cccvChargeMap_Ici {eMax eTh kappa : ℝ} (he : eTh < eMax)
    (hk : 0 < kappa) {p : ℝ × ℝ} (hp : p ∈ (Set.univ : Set ℝ) ×ˢ Set.Ici (0 : ℝ)) :
    HasFDerivWithinAt (Function.uncurry (cccvChargeMap eMax eTh kappa))
      (cccvChargeFDeriv eMax eTh kappa p) ((Set.univ : Set ℝ) ×ˢ Set.Ici (0 : ℝ)) p := by
  let S : Set (ℝ × ℝ) := (Set.univ : Set ℝ) ×ˢ Set.Ici (0 : ℝ)
  let S₁ : Set (ℝ × ℝ) := S ∩ {q : ℝ × ℝ | q.1 ≤ eTh}
  let S₂ : Set (ℝ × ℝ) := S ∩ {q : ℝ × ℝ | eTh ≤ q.1}
  have hS : S = S₁ ∪ S₂ := by
    ext q; simp only [S₁, S₂, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun hq ↦ (le_total q.1 eTh).elim (fun h ↦ Or.inl ⟨hq, h⟩) (fun h ↦ Or.inr ⟨hq, h⟩),
      by rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq⟩
  have hLeft : p.1 ≤ eTh → HasFDerivWithinAt (Function.uncurry (cccvChargeMap eMax eTh kappa))
      (cccvChargeFDeriv eMax eTh kappa p) S₁ p := fun hp1 ↦ by
    have hBase := (hasFDerivAt_cccvScalarProfile_comp he hk p).hasFDerivWithinAt (s := S₁)
    rw [← cccvChargeFDeriv_eq_scalarProfile_of_le he hk hp1 hp.2] at hBase
    exact hBase.congr (fun q hq ↦ cccvChargeMap_eq_scalarProfile_of_le hk hq.2 hq.1.2)
      (cccvChargeMap_eq_scalarProfile_of_le hk hp1 hp.2)
  have hRight : eTh ≤ p.1 → HasFDerivWithinAt (Function.uncurry (cccvChargeMap eMax eTh kappa))
      (cccvChargeFDeriv eMax eTh kappa p) S₂ p := fun hp1 ↦ by
    have hBase := (hasFDerivAt_cvChargeMap eMax eTh kappa p).hasFDerivWithinAt (s := S₂)
    have hfd : cccvChargeFDeriv eMax eTh kappa p =
        Real.exp (-p.2 / cccvTimeConst eMax eTh kappa) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (((eMax - p.1) / cccvTimeConst eMax eTh kappa) *
            Real.exp (-p.2 / cccvTimeConst eMax eTh kappa)) •
            ContinuousLinearMap.snd ℝ ℝ ℝ := by
      rw [cccvChargeFDeriv_def]; dsimp only
      rw [cccvChargeDerivE_apply, cccvChargeDerivC_apply,
        ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_lt.mpr hp1) h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_lt.mpr hp1) h))]
    rw [← hfd] at hBase
    exact hBase.congr (fun q hq ↦ by
        rw [Function.uncurry_apply_pair, cccvChargeMap_apply,
          ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_lt.mpr hq.2) h))])
      (by rw [Function.uncurry_apply_pair, cccvChargeMap_apply,
        ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_lt.mpr hp1) h))])
  rcases lt_trichotomy p.1 eTh with hlt | heq | hgt
  · have hev : S₁ =ᶠ[𝓝 p] S := by
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hlt] with q hq
      simp only [S₁, Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_left_iff_imp]
      exact fun _ ↦ hq.le
    rw [← hasFDerivWithinAt_congr_set hev]; exact hLeft hlt.le
  · change HasFDerivWithinAt _ _ S p; rw [hS]; exact (hLeft heq.le).union (hRight heq.ge)
  · have hev : S₂ =ᶠ[𝓝 p] S := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hgt] with q hq
      simp only [S₂, Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_left_iff_imp]
      exact fun _ ↦ hq.le
    rw [← hasFDerivWithinAt_congr_set hev]; exact hRight hgt.le

/-- Exact Fréchet differentiability of `cccvChargeMap` at every `(e, c)` with `0 < c`, `0 < κ`,
and `e_th < e_max`. -/
theorem hasFDerivAt_cccvChargeMap_of_pos {eMax eTh kappa : ℝ} (he : eTh < eMax) (hk : 0 < kappa)
    {p : ℝ × ℝ} (hp : 0 < p.2) :
    HasFDerivAt (Function.uncurry (cccvChargeMap eMax eTh kappa))
      (cccvChargeFDeriv eMax eTh kappa p) p :=
  ((hasFDerivWithinAt_cccvChargeMap_Ici he hk ⟨Set.mem_univ _, hp.le⟩).mono
    (Set.prod_mono_right Set.Ioi_subset_Ici_self)).hasFDerivAt
    ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨Set.mem_univ _, hp⟩)

private lemma continuousOn_Ici_of_split (eTh : ℝ) {f : ℝ × ℝ → ℝ} (g₁ g₂ : ℝ × ℝ → ℝ)
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (heq₁ : Set.EqOn f g₁ (((Set.univ : Set ℝ) ×ˢ Set.Ici (0 : ℝ)) ∩ {q | q.1 ≤ eTh}))
    (heq₂ : Set.EqOn f g₂ (((Set.univ : Set ℝ) ×ˢ Set.Ici (0 : ℝ)) ∩ {q | eTh ≤ q.1})) :
    ContinuousOn f ((Set.univ : Set ℝ) ×ˢ Set.Ici (0 : ℝ)) := by
  let S : Set (ℝ × ℝ) := (Set.univ : Set ℝ) ×ˢ Set.Ici (0 : ℝ)
  have hS : S = (S ∩ {q | q.1 ≤ eTh}) ∪ (S ∩ {q | eTh ≤ q.1}) := by
    ext q; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun hq ↦ (le_total q.1 eTh).elim (fun h ↦ Or.inl ⟨hq, h⟩) (fun h ↦ Or.inr ⟨hq, h⟩),
      by rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq⟩
  change ContinuousOn f S; rw [hS]
  exact (hg₁.continuousOn.congr heq₁).union_of_isClosed (hg₂.continuousOn.congr heq₂)
    ((isClosed_univ.prod isClosed_Ici).inter (isClosed_le continuous_fst continuous_const))
    ((isClosed_univ.prod isClosed_Ici).inter (isClosed_le continuous_const continuous_fst))

private lemma cccvChargeDeriv_left_eq {eMax eTh kappa : ℝ} (he : eTh < eMax) (hk : 0 < kappa)
    {q : ℝ × ℝ} (hq : q ∈ ((Set.univ : Set ℝ) ×ˢ Set.Ici (0 : ℝ)) ∩ {q | q.1 ≤ eTh}) :
    cccvChargeDerivE eMax eTh kappa q.1 q.2 =
        Real.exp (-max 0 (q.1 + kappa * q.2 - eTh) / (eMax - eTh)) ∧
      cccvChargeDerivC eMax eTh kappa q.1 q.2 =
        kappa * Real.exp (-max 0 (q.1 + kappa * q.2 - eTh) / (eMax - eTh)) := by
  have hne : eMax - eTh ≠ 0 := (sub_pos.mpr he).ne'
  have hq2 : q.1 ≤ eTh := hq.2
  rcases lt_or_eq_of_le hq2 with hlt | heq
  · simp only [cccvChargeDerivE_apply, cccvChargeDerivC_apply, hlt, ↓reduceIte]
    have hiff : q.2 ≤ cccvTransitionTime eTh kappa q.1 ↔ q.1 + kappa * q.2 ≤ eTh := by
      rw [cccvTransitionTime_apply, le_div_iff₀ hk]; constructor <;> intro h <;> linarith
    split_ifs with h1
    · simp [max_eq_left (by linarith [hiff.mp h1] : q.1 + kappa * q.2 - eTh ≤ 0)]
    · have hgt : eTh < q.1 + kappa * q.2 := lt_of_not_ge (mt hiff.mpr h1)
      rw [max_eq_right (by linarith), cccv_exp_arg_eq hne hk.ne']; exact ⟨rfl, rfl⟩
  · have hT := cccvChargeDeriv_at_threshold (c := q.2) he hk
    rw [heq, hT.1, hT.2, add_sub_cancel_left, max_eq_right (mul_nonneg hk.le hq.1.2)]
    have harg : -q.2 / cccvTimeConst eMax eTh kappa = -(kappa * q.2) / (eMax - eTh) := by
      rw [cccvTimeConst_def]; field_simp [hne, hk.ne']
    rw [harg]; exact ⟨rfl, rfl⟩

/-- Continuity of `∂f_c/∂e` on `ℝ × [0, ∞)` when `e_th < e_max` and `0 < κ`. -/
theorem continuousOn_cccvChargeDerivE_Ici {eMax eTh kappa : ℝ} (he : eTh < eMax)
    (hk : 0 < kappa) :
    ContinuousOn (Function.uncurry (cccvChargeDerivE eMax eTh kappa))
      ((Set.univ : Set ℝ) ×ˢ Set.Ici (0 : ℝ)) :=
  continuousOn_Ici_of_split eTh
    (fun q : ℝ × ℝ ↦ Real.exp (-max 0 (q.1 + kappa * q.2 - eTh) / (eMax - eTh)))
    (fun q : ℝ × ℝ ↦ Real.exp (-q.2 / cccvTimeConst eMax eTh kappa))
    (Real.continuous_exp.comp (((continuous_const.max
      ((continuous_fst.add (continuous_const.mul continuous_snd)).sub
        continuous_const)).neg).div_const (eMax - eTh)))
    (Real.continuous_exp.comp (continuous_snd.neg.div_const (cccvTimeConst eMax eTh kappa)))
    (fun _ hq ↦ (cccvChargeDeriv_left_eq he hk hq).1)
    (fun q hq ↦ by
      have hle : eTh ≤ q.1 := hq.2
      dsimp only [Function.uncurry]; simp [not_lt.mpr hle])

/-- Continuity of `∂f_c/∂c` on `ℝ × [0, ∞)` when `e_th < e_max` and `0 < κ`. -/
theorem continuousOn_cccvChargeDerivC_Ici {eMax eTh kappa : ℝ} (he : eTh < eMax)
    (hk : 0 < kappa) :
    ContinuousOn (Function.uncurry (cccvChargeDerivC eMax eTh kappa))
      ((Set.univ : Set ℝ) ×ˢ Set.Ici (0 : ℝ)) :=
  continuousOn_Ici_of_split eTh
    (fun q : ℝ × ℝ ↦ kappa * Real.exp (-max 0 (q.1 + kappa * q.2 - eTh) / (eMax - eTh)))
    (fun q : ℝ × ℝ ↦ ((eMax - q.1) / cccvTimeConst eMax eTh kappa) *
      Real.exp (-q.2 / cccvTimeConst eMax eTh kappa))
    (continuous_const.mul (Real.continuous_exp.comp (((continuous_const.max
      ((continuous_fst.add (continuous_const.mul continuous_snd)).sub
        continuous_const)).neg).div_const (eMax - eTh))))
    (((continuous_const.sub continuous_fst).div_const (cccvTimeConst eMax eTh kappa)).mul
      (Real.continuous_exp.comp (continuous_snd.neg.div_const (cccvTimeConst eMax eTh kappa))))
    (fun _ hq ↦ (cccvChargeDeriv_left_eq he hk hq).2)
    (fun q hq ↦ by
      have hle : eTh ≤ q.1 := hq.2
      dsimp only [Function.uncurry]; simp [not_lt.mpr hle])

/-- Continuity of `cccvChargeFDeriv` on `ℝ × [0, ∞)` when `e_th < e_max` and `0 < κ`. -/
theorem continuousOn_cccvChargeFDeriv_Ici {eMax eTh kappa : ℝ} (he : eTh < eMax)
    (hk : 0 < kappa) :
    ContinuousOn (cccvChargeFDeriv eMax eTh kappa) ((Set.univ : Set ℝ) ×ˢ Set.Ici (0 : ℝ)) :=
  ((continuousOn_cccvChargeDerivE_Ici he hk).smul
    (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ ↦ ContinuousLinearMap.fst ℝ ℝ ℝ) _)).add
    ((continuousOn_cccvChargeDerivC_Ici he hk).smul
      (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ ↦ ContinuousLinearMap.snd ℝ ℝ ℝ) _))

/-- Continuous differentiability (`C^1`) of `cccvChargeMap` on `ℝ × [0, ∞)` (`e_th < e_max`,
`0 < κ`). -/
theorem contDiffOn_one_cccvChargeMap_Ici {eMax eTh kappa : ℝ} (he : eTh < eMax)
    (hk : 0 < kappa) :
    ContDiffOn ℝ 1 (Function.uncurry (cccvChargeMap eMax eTh kappa))
      ((Set.univ : Set ℝ) ×ˢ Set.Ici (0 : ℝ)) := by
  have huniq : UniqueDiffOn ℝ ((Set.univ : Set ℝ) ×ˢ Set.Ici (0 : ℝ)) :=
    UniqueDiffOn.prod uniqueDiffOn_univ (uniqueDiffOn_Ici 0)
  change ContDiffOn ℝ ((0 : ℕ∞) + 1) (Function.uncurry (cccvChargeMap eMax eTh kappa))
    ((Set.univ : Set ℝ) ×ˢ Set.Ici (0 : ℝ))
  rw [contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn huniq]
  refine ⟨by simp, cccvChargeFDeriv eMax eTh kappa, ?_, fun _ hp ↦
    hasFDerivWithinAt_cccvChargeMap_Ici he hk hp⟩
  rw [WithTop.coe_zero, contDiffOn_zero]; exact continuousOn_cccvChargeFDeriv_Ici he hk

/-- Global `C^1` smoothness of `cccvChargeMap` on `ℝ × (0, ∞)` (`e_th < e_max`, `0 < κ`). -/
theorem contDiffOn_one_cccvChargeMap {eMax eTh kappa : ℝ} (he : eTh < eMax) (hk : 0 < kappa) :
    ContDiffOn ℝ 1 (Function.uncurry (cccvChargeMap eMax eTh kappa))
      ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
  (contDiffOn_one_cccvChargeMap_Ici he hk).mono (Set.prod_mono_right Set.Ioi_subset_Ici_self)

/-- Continuity of `cccvChargeMap` on `ℝ × [0, ∞)` (`e_th < e_max`, `0 < κ`). -/
theorem continuousOn_cccvChargeMap_Ici {eMax eTh kappa : ℝ} (he : eTh < eMax) (hk : 0 < kappa) :
    ContinuousOn (Function.uncurry (cccvChargeMap eMax eTh kappa))
      ((Set.univ : Set ℝ) ×ˢ Set.Ici (0 : ℝ)) :=
  (contDiffOn_one_cccvChargeMap_Ici he hk).continuousOn

/-- Smoothness (`C^∞`) of the linear discharging map `linearDischargeMap zeta`. -/
theorem contDiff_linearDischargeMap (zeta : ℝ) :
    ContDiff ℝ ⊤ (Function.uncurry (linearDischargeMap zeta)) :=
  contDiff_fst.sub (contDiff_const.mul contDiff_snd)

/-- Capacity upper bound: `cccvChargeMap eMax eTh kappa e c ≤ eMax` for `e ≤ eMax`. -/
theorem cccvChargeMap_le_eMax {eMax eTh kappa e c : ℝ} (he : eTh < eMax) (hk : 0 < kappa)
    (hle : e ≤ eMax) :
    cccvChargeMap eMax eTh kappa e c ≤ eMax := by
  rw [cccvChargeMap_apply]
  split_ifs with h1 h2
  · have hmul : c * kappa ≤ eTh - e := (le_div_iff₀ hk).mp h2
    linarith [mul_comm c kappa]
  · rw [cvChargeMap_apply]
    linarith [mul_nonneg (sub_nonneg.mpr he.le)
      (Real.exp_pos (-(c - cccvTransitionTime eTh kappa e) / cccvTimeConst eMax eTh kappa)).le]
  · rw [cvChargeMap_apply]
    linarith [mul_nonneg (sub_nonneg.mpr hle)
      (Real.exp_pos (-c / cccvTimeConst eMax eTh kappa)).le]

/-- Monotonicity of `cccvChargeMap eMax eTh kappa e` in `c` (`e_th < e_max`, `0 < κ`,
`e ≤ e_max`). -/
theorem monotone_cccvChargeMap_time {eMax eTh kappa e : ℝ} (he : eTh < eMax) (hk : 0 < kappa)
    (hle : e ≤ eMax) :
    Monotone (cccvChargeMap eMax eTh kappa e) := by
  intro c₁ c₂ hc
  have hσ : 0 < cccvTimeConst eMax eTh kappa := cccvTimeConst_pos he hk
  rw [cccvChargeMap_apply, cccvChargeMap_apply]
  split_ifs with hlt h1 h2 h2
  · nlinarith
  · have hcc1 : e + kappa * c₁ ≤ eTh := by
      have : c₁ * kappa ≤ eTh - e := (le_div_iff₀ hk).mp h1; linarith [mul_comm c₁ kappa]
    have hexp2 : Real.exp
        (-(c₂ - cccvTransitionTime eTh kappa e) / cccvTimeConst eMax eTh kappa) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr (le_of_not_ge h2))) hσ.le)
    rw [cvChargeMap_apply]; nlinarith [sub_pos.mpr he]
  · exact False.elim (h1 (hc.trans h2))
  · rw [cvChargeMap_apply, cvChargeMap_apply]
    have hexp := Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right
        (neg_le_neg (sub_le_sub_right hc (cccvTransitionTime eTh kappa e))) hσ.le)
    nlinarith [sub_pos.mpr he]
  · rw [cvChargeMap_apply, cvChargeMap_apply]
    have hexp := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hc) hσ.le)
    nlinarith [sub_nonneg.mpr hle]

/-- Antitonicity of `linearDischargeMap zeta e` in discharging duration `t` when `0 ≤ ζ`. -/
theorem linearDischargeMap_antitone {zeta : ℝ} (hzeta : 0 ≤ zeta) (e : ℝ) :
    Antitone (linearDischargeMap zeta e) := fun _ _ ht ↦ by
  simp only [linearDischargeMap_apply]; nlinarith

/-! ### Appendix B.2: Big-M reformulation of piecewise CC–CV battery dynamics -/

/-- The `p`-th piecewise branch `g_c^p(e, c)` (`p ∈ Fin 3`) of the CC–CV charging map. -/
def cccvBranchMap (eMax eTh kappa : ℝ) (p : Fin 3) (e c : ℝ) : ℝ :=
  match p with
  | 0 => e + kappa * c
  | 1 => cvChargeMap eMax eTh kappa eTh (c - cccvTransitionTime eTh kappa e)
  | 2 => cvChargeMap eMax eTh kappa e c
/-- Defining formula for `cccvBranchMap`. -/
theorem cccvBranchMap_def (eMax eTh kappa : ℝ) (p : Fin 3) (e c : ℝ) :
    cccvBranchMap eMax eTh kappa p e c = match p with
      | 0 => e + kappa * c
      | 1 => cvChargeMap eMax eTh kappa eTh (c - cccvTransitionTime eTh kappa e)
      | 2 => cvChargeMap eMax eTh kappa e c := by rfl
@[simp, grind =]
theorem cccvBranchMap_zero (eMax eTh kappa e c : ℝ) :
    cccvBranchMap eMax eTh kappa 0 e c = e + kappa * c := by rfl
@[simp, grind =]
theorem cccvBranchMap_one (eMax eTh kappa e c : ℝ) :
    cccvBranchMap eMax eTh kappa 1 e c =
      cvChargeMap eMax eTh kappa eTh (c - cccvTransitionTime eTh kappa e) := by rfl
@[simp, grind =]
theorem cccvBranchMap_two (eMax eTh kappa e c : ℝ) :
    cccvBranchMap eMax eTh kappa 2 e c = cvChargeMap eMax eTh kappa e c := by rfl

/-- Binary branch-selection schedule `P_{kp}` (`k ∈ Fin (N - 1)`, `p ∈ Fin 3`). -/
abbrev CCCVBatterySchedule (N : ℕ) : Type := Fin (N - 1) → Fin 3 → ℝ

/-- Big-M binary constraints coupling trajectory `x`, `b.modeBin`, and `Pmat`. -/
def IsCCCVBatteryBinaryFeasible {N d τ J : ℕ} (eMax eTh kappa zeta μ : ℝ)
    (x : UAVTrajectory N d) (b : MINLPSchedule N τ J) (Pmat : CCCVBatterySchedule N) : Prop :=
  (∀ k : Fin (N - 1), ∑ p : Fin 3, Pmat k p = 1 - b.modeBin k (Fin.last J)) ∧
    (∀ k : Fin (N - 1), ∀ p : Fin 3, Pmat k p = 0 ∨ Pmat k p = 1) ∧
    (∀ k, x.energy (stepStart k) + kappa * x.chargeDur k - eTh ≤ μ * (1 - Pmat k 0)) ∧
    (∀ k, x.energy (stepStart k) - eTh ≤ μ * (1 - Pmat k 1) ∧
      eTh - x.energy (stepStart k) - kappa * x.chargeDur k ≤ μ * (1 - Pmat k 1)) ∧
    (∀ k, eTh - x.energy (stepStart k) ≤ μ * (1 - Pmat k 2)) ∧
    (∀ k p, |x.energy (stepEnd k) - cccvBranchMap eMax eTh kappa p (x.energy (stepStart k))
      (x.chargeDur k)| ≤ μ * (1 - Pmat k p)) ∧
    ∀ k, |x.energy (stepEnd k) - linearDischargeMap zeta (x.energy (stepStart k)) (x.stepDur k)| ≤
      μ * (1 - b.modeBin k (Fin.last J))

/-- Defining condition for `IsCCCVBatteryBinaryFeasible`. -/
theorem isCCCVBatteryBinaryFeasible_def {N d τ J : ℕ} (eMax eTh kappa zeta μ : ℝ)
    (x : UAVTrajectory N d) (b : MINLPSchedule N τ J) (Pmat : CCCVBatterySchedule N) :
    IsCCCVBatteryBinaryFeasible eMax eTh kappa zeta μ x b Pmat =
      ((∀ k, ∑ p : Fin 3, Pmat k p = 1 - b.modeBin k (Fin.last J)) ∧
        (∀ k p, Pmat k p = 0 ∨ Pmat k p = 1) ∧
        (∀ k, x.energy (stepStart k) + kappa * x.chargeDur k - eTh ≤ μ * (1 - Pmat k 0)) ∧
        (∀ k, x.energy (stepStart k) - eTh ≤ μ * (1 - Pmat k 1) ∧
          eTh - x.energy (stepStart k) - kappa * x.chargeDur k ≤ μ * (1 - Pmat k 1)) ∧
        (∀ k, eTh - x.energy (stepStart k) ≤ μ * (1 - Pmat k 2)) ∧
        (∀ k p, |x.energy (stepEnd k) - cccvBranchMap eMax eTh kappa p (x.energy (stepStart k))
          (x.chargeDur k)| ≤ μ * (1 - Pmat k p)) ∧
        ∀ k, |x.energy (stepEnd k) - linearDischargeMap zeta (x.energy (stepStart k))
          (x.stepDur k)| ≤ μ * (1 - b.modeBin k (Fin.last J))) := by rfl

@[simp, grind =]
theorem isCCCVBatteryBinaryFeasible_iff {N d τ J : ℕ} {eMax eTh kappa zeta μ : ℝ}
    {x : UAVTrajectory N d} {b : MINLPSchedule N τ J} {Pmat : CCCVBatterySchedule N} :
    IsCCCVBatteryBinaryFeasible eMax eTh kappa zeta μ x b Pmat ↔
      (∀ k, ∑ p : Fin 3, Pmat k p = 1 - b.modeBin k (Fin.last J)) ∧
        (∀ k p, Pmat k p = 0 ∨ Pmat k p = 1) ∧
        (∀ k, x.energy (stepStart k) + kappa * x.chargeDur k - eTh ≤ μ * (1 - Pmat k 0)) ∧
        (∀ k, x.energy (stepStart k) - eTh ≤ μ * (1 - Pmat k 1) ∧
          eTh - x.energy (stepStart k) - kappa * x.chargeDur k ≤ μ * (1 - Pmat k 1)) ∧
        (∀ k, eTh - x.energy (stepStart k) ≤ μ * (1 - Pmat k 2)) ∧
        (∀ k p, |x.energy (stepEnd k) - cccvBranchMap eMax eTh kappa p (x.energy (stepStart k))
          (x.chargeDur k)| ≤ μ * (1 - Pmat k p)) ∧
        ∀ k, |x.energy (stepEnd k) - linearDischargeMap zeta (x.energy (stepStart k))
          (x.stepDur k)| ≤ μ * (1 - b.modeBin k (Fin.last J)) := by rfl

/-- Sufficient Big-M bound condition for `IsCCCVBatteryBinaryFeasible` on `x`. -/
def IsBoundedByCCCVBigM {N d : ℕ} (eMax eTh kappa zeta μ : ℝ) (x : UAVTrajectory N d) : Prop :=
  0 ≤ μ ∧ ∀ k : Fin (N - 1),
    x.energy (stepStart k) + kappa * x.chargeDur k - eTh ≤ μ ∧
      x.energy (stepStart k) - eTh ≤ μ ∧
      eTh - x.energy (stepStart k) - kappa * x.chargeDur k ≤ μ ∧
      eTh - x.energy (stepStart k) ≤ μ ∧
      (∀ p : Fin 3, |x.energy (stepEnd k) -
        cccvBranchMap eMax eTh kappa p (x.energy (stepStart k)) (x.chargeDur k)| ≤ μ) ∧
      |x.energy (stepEnd k) - linearDischargeMap zeta (x.energy (stepStart k)) (x.stepDur k)| ≤ μ

/-- Defining condition for `IsBoundedByCCCVBigM`. -/
theorem isBoundedByCCCVBigM_def {N d : ℕ} (eMax eTh kappa zeta μ : ℝ)
    (x : UAVTrajectory N d) :
    IsBoundedByCCCVBigM eMax eTh kappa zeta μ x =
      (0 ≤ μ ∧ ∀ k : Fin (N - 1),
        x.energy (stepStart k) + kappa * x.chargeDur k - eTh ≤ μ ∧
          x.energy (stepStart k) - eTh ≤ μ ∧
          eTh - x.energy (stepStart k) - kappa * x.chargeDur k ≤ μ ∧
          eTh - x.energy (stepStart k) ≤ μ ∧
          (∀ p : Fin 3, |x.energy (stepEnd k) - cccvBranchMap eMax eTh kappa p
            (x.energy (stepStart k)) (x.chargeDur k)| ≤ μ) ∧
          |x.energy (stepEnd k) - linearDischargeMap zeta (x.energy (stepStart k))
            (x.stepDur k)| ≤ μ) := by rfl

@[simp, grind =]
theorem isBoundedByCCCVBigM_iff {N d : ℕ} {eMax eTh kappa zeta μ : ℝ}
    {x : UAVTrajectory N d} :
    IsBoundedByCCCVBigM eMax eTh kappa zeta μ x ↔
      0 ≤ μ ∧ ∀ k : Fin (N - 1),
        x.energy (stepStart k) + kappa * x.chargeDur k - eTh ≤ μ ∧
          x.energy (stepStart k) - eTh ≤ μ ∧
          eTh - x.energy (stepStart k) - kappa * x.chargeDur k ≤ μ ∧
          eTh - x.energy (stepStart k) ≤ μ ∧
          (∀ p : Fin 3, |x.energy (stepEnd k) - cccvBranchMap eMax eTh kappa p
            (x.energy (stepStart k)) (x.chargeDur k)| ≤ μ) ∧
          |x.energy (stepEnd k) - linearDischargeMap zeta (x.energy (stepStart k))
            (x.stepDur k)| ≤ μ := by rfl

/-- Monotonicity of `IsBoundedByCCCVBigM` in `μ`. -/
theorem IsBoundedByCCCVBigM.mono {N d : ℕ} {eMax eTh kappa zeta μ μ' : ℝ}
    {x : UAVTrajectory N d} (h : IsBoundedByCCCVBigM eMax eTh kappa zeta μ x) (hμ : μ ≤ μ') :
    IsBoundedByCCCVBigM eMax eTh kappa zeta μ' x := by
  refine ⟨h.1.trans hμ, fun k ↦ ?_⟩
  rcases h.2 k with ⟨h1, h2, h3, h4, h5, h6⟩
  exact ⟨h1.trans hμ, h2.trans hμ, h3.trans hμ, h4.trans hμ, fun p ↦ (h5 p).trans hμ,
    h6.trans hμ⟩

private lemma exists_eq_one_of_sum_eq_one' {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hsum : ∑ i : ι, w i = 1) (hbin : ∀ i : ι, w i = 0 ∨ w i = 1) : ∃ i : ι, w i = 1 := by
  by_contra! hne
  have h0 : ∑ i : ι, w i = 0 := Finset.sum_eq_zero fun i _ ↦ (hbin i).resolve_right (hne i)
  linarith

private lemma cccvChargeMap_eq_branch0 {eMax eTh kappa e c : ℝ} (hk : 0 < kappa) (hc : 0 ≤ c)
    (hle : e + kappa * c - eTh ≤ 0) :
    cccvChargeMap eMax eTh kappa e c = cccvBranchMap eMax eTh kappa 0 e c := by
  have he : e ≤ eTh := by nlinarith
  rw [cccvBranchMap_zero, cccvChargeMap_apply]
  rcases lt_or_eq_of_le he with hlt | rfl
  · have hcτ : c ≤ cccvTransitionTime eTh kappa e := by
      rw [cccvTransitionTime_apply, le_div_iff₀ hk]; linarith [mul_comm c kappa]
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hcτ))]
  · have hc0 : c = 0 := by nlinarith
    simp [hc0]

private lemma cccvChargeMap_eq_branch1 {eMax eTh kappa e c : ℝ} (hk : 0 < kappa)
    (he : e - eTh ≤ 0) (hc : eTh - e - kappa * c ≤ 0) :
    cccvChargeMap eMax eTh kappa e c = cccvBranchMap eMax eTh kappa 1 e c := by
  rw [cccvBranchMap_one, cccvChargeMap_apply]
  rcases lt_or_eq_of_le (sub_nonpos.mp he) with hlt | rfl
  · simp only [hlt, ↓reduceIte]
    have hτle : cccvTransitionTime eTh kappa e ≤ c := by
      rw [cccvTransitionTime_apply, div_le_iff₀ hk]; linarith [mul_comm c kappa]
    split_ifs with hle
    · rw [le_antisymm hle hτle, sub_self, cccvTransitionTime_apply]
      have hlin : e + kappa * ((eTh - e) / kappa) = eTh := by field_simp [hk.ne']; ring
      simp [hlin]
    · rfl
  · simp

private lemma cccvChargeMap_eq_branch2 {eMax eTh kappa e c : ℝ} (he : eTh - e ≤ 0) :
    cccvChargeMap eMax eTh kappa e c = cccvBranchMap eMax eTh kappa 2 e c := by
  rw [cccvBranchMap_two, cccvChargeMap_apply,
    ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_lt.mpr (sub_nonpos.mp he)) h))]

/-- Soundness of the Appendix B.2 Big-M CC–CV reformulation. -/
theorem unifiedBatteryStep_cccv_of_isCCCVBatteryBinaryFeasible {N d τ J l : ℕ}
    {P : TrajectoryProblem N d τ J l} {eMax eTh kappa zeta μ : ℝ}
    {x : UAVTrajectory N d} {b : MINLPSchedule N τ J} {Pmat : CCCVBatterySchedule N}
    (hk : 0 < kappa) (hBinary : P.IsBinaryFeasible μ x b)
    (hcNonneg : ∀ k : Fin (N - 1), 0 ≤ x.chargeDur k)
    (hCCCV : IsCCCVBatteryBinaryFeasible eMax eTh kappa zeta μ x b Pmat) (k : Fin (N - 1)) :
    x.energy (stepEnd k) =
      unifiedBatteryStep (cccvChargeMap eMax eTh kappa) (linearDischargeMap zeta)
        (x.energy (stepStart k)) (x.stepDur k) (x.chargeDur k) := by
  have hZero := hasZeroDurationIdentity_cccvChargeMap_linearDischargeMap
    (eMax := eMax) (eTh := eTh) (zeta := zeta) hk
  rw [TrajectoryProblem.isBinaryFeasible_iff] at hBinary
  rw [isCCCVBatteryBinaryFeasible_iff] at hCCCV
  rcases hBinary with ⟨_, _, _, hZSum, hZBin, hZDur, _, hZDis⟩
  rcases hCCCV with ⟨hPSum, hPBin, hP0, hP1, hP2, hPEq, hDEq⟩
  rcases hZBin k (Fin.last J) with hZ0 | hZ1
  · obtain ⟨p, hp1⟩ := exists_eq_one_of_sum_eq_one' (by rw [hPSum k, hZ0, sub_zero]) (hPBin k)
    obtain ⟨j₀, hj0⟩ := exists_eq_one_of_sum_eq_one' (hZSum k) (hZBin k)
    have ⟨j, hj1⟩ : ∃ j : Fin J, b.modeBin k j.castSucc = 1 :=
      Fin.lastCases (fun hlast ↦ by exfalso; linarith) (fun j h ↦ ⟨j, h⟩) j₀ hj0
    have hcs : x.chargeDur k = x.stepDur k := by
      have hle := hZDur k j; rw [hj1, sub_self, mul_zero] at hle
      exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
    have hEndEq : x.energy (stepEnd k) =
        cccvBranchMap eMax eTh kappa p (x.energy (stepStart k)) (x.chargeDur k) := by
      have hle := hPEq k p; rw [hp1, sub_self, mul_zero] at hle
      exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
    have hp012 : p = 0 ∨ p = 1 ∨ p = 2 := by fin_cases p <;> simp
    have hBranch : cccvChargeMap eMax eTh kappa (x.energy (stepStart k)) (x.chargeDur k) =
        cccvBranchMap eMax eTh kappa p (x.energy (stepStart k)) (x.chargeDur k) := by
      rcases hp012 with rfl | rfl | rfl
      · have hle := hP0 k; rw [hp1, sub_self, mul_zero] at hle
        exact cccvChargeMap_eq_branch0 hk (hcNonneg k) hle
      · obtain ⟨ha, hb⟩ := hP1 k; rw [hp1, sub_self, mul_zero] at ha hb
        exact cccvChargeMap_eq_branch1 hk ha hb
      · have hle := hP2 k; rw [hp1, sub_self, mul_zero] at hle
        exact cccvChargeMap_eq_branch2 hle
    rw [hEndEq, ← hBranch, hcs, unifiedBatteryStep_full_charge hZero]
  · have hc0 : x.chargeDur k = 0 := by
      have hle := hZDis k; rw [hZ1, sub_self, mul_zero] at hle; exact abs_nonpos_iff.mp hle
    have hEndEq : x.energy (stepEnd k) =
        linearDischargeMap zeta (x.energy (stepStart k)) (x.stepDur k) := by
      have hle := hDEq k; rw [hZ1, sub_self, mul_zero] at hle
      exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
    rw [hEndEq, hc0, unifiedBatteryStep_zero_charge hZero]

/-- Soundness corollary deriving `0 ≤ x.chargeDur k` from `0 ≤ x.stepDur k`. -/
theorem unifiedBatteryStep_cccv_of_isCCCVBatteryBinaryFeasible_of_stepDur_nonneg {N d τ J l : ℕ}
    {P : TrajectoryProblem N d τ J l} {eMax eTh kappa zeta μ : ℝ}
    {x : UAVTrajectory N d} {b : MINLPSchedule N τ J} {Pmat : CCCVBatterySchedule N}
    (hk : 0 < kappa) (hBinary : P.IsBinaryFeasible μ x b)
    (hsNonneg : ∀ k : Fin (N - 1), 0 ≤ x.stepDur k)
    (hCCCV : IsCCCVBatteryBinaryFeasible eMax eTh kappa zeta μ x b Pmat) (k : Fin (N - 1)) :
    x.energy (stepEnd k) =
      unifiedBatteryStep (cccvChargeMap eMax eTh kappa) (linearDischargeMap zeta)
        (x.energy (stepStart k)) (x.stepDur k) (x.chargeDur k) := by
  refine unifiedBatteryStep_cccv_of_isCCCVBatteryBinaryFeasible hk hBinary (fun i ↦ ?_) hCCCV k
  rcases hBinary.isDisjunctiveFeasible.2 i with ⟨_, hj⟩ | hc0
  · rw [hj.1]; exact hsNonneg i
  · rw [hc0]

/-- Completeness of the Appendix B.2 Big-M CC–CV reformulation. -/
theorem exists_cccvBatterySchedule_of_unifiedBatteryStep {N d τ J l : ℕ}
    {P : TrajectoryProblem N d τ J l} {eMax eTh kappa zeta μ : ℝ}
    {x : UAVTrajectory N d} {b : MINLPSchedule N τ J}
    (hk : 0 < kappa) (hBinary : P.IsBinaryFeasible μ x b)
    (hBigM : IsBoundedByCCCVBigM eMax eTh kappa zeta μ x)
    (hStep : ∀ k : Fin (N - 1),
      x.energy (stepEnd k) =
        unifiedBatteryStep (cccvChargeMap eMax eTh kappa) (linearDischargeMap zeta)
          (x.energy (stepStart k)) (x.stepDur k) (x.chargeDur k)) :
    ∃ Pmat : CCCVBatterySchedule N,
      IsCCCVBatteryBinaryFeasible eMax eTh kappa zeta μ x b Pmat := by
  classical
  have hZero := hasZeroDurationIdentity_cccvChargeMap_linearDischargeMap
    (eMax := eMax) (eTh := eTh) (zeta := zeta) hk
  rw [TrajectoryProblem.isBinaryFeasible_iff] at hBinary
  rcases hBinary with ⟨_, _, _, hZSum, hZBin, hZDur, _, hZDis⟩
  let pStar : Fin (N - 1) → Fin 3 := fun k ↦
    if x.energy (stepStart k) < eTh then
      if x.chargeDur k ≤ cccvTransitionTime eTh kappa (x.energy (stepStart k)) then 0 else 1
    else 2
  let Pmat : CCCVBatterySchedule N := fun k p ↦
    if b.modeBin k (Fin.last J) = 1 then 0 else if p = pStar k then 1 else 0
  have hP0_eq : ∀ k, b.modeBin k (Fin.last J) = 0 → ∀ p, Pmat k p = if p = pStar k then 1 else 0 :=
    fun k hZ p ↦ by simp [Pmat, hZ]
  have hP1_eq : ∀ k, b.modeBin k (Fin.last J) = 1 → ∀ p, Pmat k p = 0 :=
    fun k hZ p ↦ by simp [Pmat, hZ]
  refine ⟨Pmat, isCCCVBatteryBinaryFeasible_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro k; rcases hZBin k (Fin.last J) with hZ | hZ
    · simp [hP0_eq k hZ, hZ]
    · simp [hP1_eq k hZ, hZ]
  · intro k p; dsimp only [Pmat]; split_ifs <;> simp
  · intro k; rcases hZBin k (Fin.last J) with hZ0 | hZ1
    · by_cases hp : (0 : Fin 3) = pStar k
      · rw [hP0_eq k hZ0 0, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hp)), sub_self, mul_zero]
        dsimp only [pStar] at hp; split_ifs at hp with he hc
        · rw [cccvTransitionTime_apply, le_div_iff₀ hk] at hc
          linarith [mul_comm (x.chargeDur k) kappa]
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
      · simpa [hP0_eq k hZ0 0, hp] using (hBigM.2 k).1
    · simpa [hP1_eq k hZ1 0] using (hBigM.2 k).1
  · intro k; rcases hZBin k (Fin.last J) with hZ0 | hZ1
    · by_cases hp : (1 : Fin 3) = pStar k
      · rw [hP0_eq k hZ0 1, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hp)), sub_self, mul_zero]
        dsimp only [pStar] at hp; split_ifs at hp with he hc
        · exact absurd hp (by decide)
        · rw [cccvTransitionTime_apply, not_le, div_lt_iff₀ hk] at hc
          exact ⟨by linarith, by linarith [mul_comm (x.chargeDur k) kappa]⟩
        · exact absurd hp (by decide)
      · simpa [hP0_eq k hZ0 1, hp] using And.intro (hBigM.2 k).2.1 (hBigM.2 k).2.2.1
    · simpa [hP1_eq k hZ1 1] using And.intro (hBigM.2 k).2.1 (hBigM.2 k).2.2.1
  · intro k; rcases hZBin k (Fin.last J) with hZ0 | hZ1
    · by_cases hp : (2 : Fin 3) = pStar k
      · rw [hP0_eq k hZ0 2, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hp)), sub_self, mul_zero]
        dsimp only [pStar] at hp
        split_ifs at hp with he hc <;> first | exact absurd hp (by decide) | linarith
      · simpa [hP0_eq k hZ0 2, hp] using (hBigM.2 k).2.2.2.1
    · simpa [hP1_eq k hZ1 2] using (hBigM.2 k).2.2.2.1
  · intro k p; rcases hZBin k (Fin.last J) with hZ0 | hZ1
    · obtain ⟨j₀, hj0⟩ := exists_eq_one_of_sum_eq_one' (hZSum k) (hZBin k)
      have ⟨j, hj1⟩ : ∃ j : Fin J, b.modeBin k j.castSucc = 1 :=
        Fin.lastCases (fun hlast ↦ by exfalso; linarith) (fun j h ↦ ⟨j, h⟩) j₀ hj0
      have hcs : x.chargeDur k = x.stepDur k := by
        have hle := hZDur k j; rw [hj1, sub_self, mul_zero] at hle
        exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
      by_cases hp : p = pStar k
      · rw [hP0_eq k hZ0 p, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hp)), sub_self, mul_zero]
        have hEnd : x.energy (stepEnd k) =
            cccvChargeMap eMax eTh kappa (x.energy (stepStart k)) (x.chargeDur k) := by
          rw [hStep k, hcs, unifiedBatteryStep_full_charge hZero]
        have hmatch : cccvChargeMap eMax eTh kappa (x.energy (stepStart k)) (x.chargeDur k) =
            cccvBranchMap eMax eTh kappa p (x.energy (stepStart k)) (x.chargeDur k) := by
          rw [hp]; dsimp only [pStar]; rw [cccvChargeMap_apply]; split_ifs <;> simp
        rw [hEnd, hmatch, sub_self, abs_zero]
      · simpa [hP0_eq k hZ0 p, hp] using (hBigM.2 k).2.2.2.2.1 p
    · simpa [hP1_eq k hZ1 p] using (hBigM.2 k).2.2.2.2.1 p
  · intro k; rcases hZBin k (Fin.last J) with hZ0 | hZ1
    · simpa [hZ0] using (hBigM.2 k).2.2.2.2.2
    · have hc0 : x.chargeDur k = 0 := by
        have hle := hZDis k; rw [hZ1, sub_self, mul_zero] at hle; exact abs_nonpos_iff.mp hle
      have hEnd : x.energy (stepEnd k) =
          linearDischargeMap zeta (x.energy (stepStart k)) (x.stepDur k) := by
        rw [hStep k, hc0, unifiedBatteryStep_zero_charge hZero]
      simp [hZ1, hEnd]

/-- Exact equivalence between the Appendix B.2 piecewise Big-M CC–CV constraints and the unified
CC–CV battery dynamics under `0 < kappa`, `P.IsBinaryFeasible μ x b`, `∀ k, 0 ≤ x.chargeDur k`,
and `IsBoundedByCCCVBigM eMax eTh kappa zeta μ x`. -/
theorem exists_isCCCVBatteryBinaryFeasible_iff_unifiedBatteryStep {N d τ J l : ℕ}
    {P : TrajectoryProblem N d τ J l} {eMax eTh kappa zeta μ : ℝ}
    {x : UAVTrajectory N d} {b : MINLPSchedule N τ J}
    (hk : 0 < kappa) (hBinary : P.IsBinaryFeasible μ x b)
    (hcNonneg : ∀ k : Fin (N - 1), 0 ≤ x.chargeDur k)
    (hBigM : IsBoundedByCCCVBigM eMax eTh kappa zeta μ x) :
    (∃ Pmat : CCCVBatterySchedule N,
        IsCCCVBatteryBinaryFeasible eMax eTh kappa zeta μ x b Pmat) ↔
      ∀ k : Fin (N - 1),
        x.energy (stepEnd k) =
          unifiedBatteryStep (cccvChargeMap eMax eTh kappa) (linearDischargeMap zeta)
            (x.energy (stepStart k)) (x.stepDur k) (x.chargeDur k) :=
  ⟨fun ⟨_, hCCCV⟩ ↦ unifiedBatteryStep_cccv_of_isCCCVBatteryBinaryFeasible hk hBinary hcNonneg
      hCCCV,
    exists_cccvBatterySchedule_of_unifiedBatteryStep hk hBinary hBigM⟩

private def cccvStepBound {N d : ℕ} (eMax eTh kappa zeta : ℝ) (x : UAVTrajectory N d)
    (k : Fin (N - 1)) : ℝ :=
  (x.energy (stepStart k) + kappa * x.chargeDur k - eTh) ⊔
    (x.energy (stepStart k) - eTh) ⊔ (eTh - x.energy (stepStart k) - kappa * x.chargeDur k) ⊔
    (eTh - x.energy (stepStart k)) ⊔
    (|x.energy (stepEnd k) -
      cccvBranchMap eMax eTh kappa 0 (x.energy (stepStart k)) (x.chargeDur k)|) ⊔
    (|x.energy (stepEnd k) -
      cccvBranchMap eMax eTh kappa 1 (x.energy (stepStart k)) (x.chargeDur k)|) ⊔
    (|x.energy (stepEnd k) -
      cccvBranchMap eMax eTh kappa 2 (x.energy (stepStart k)) (x.chargeDur k)|) ⊔
    |x.energy (stepEnd k) - linearDischargeMap zeta (x.energy (stepStart k)) (x.stepDur k)|

/-- Trajectory-wise existence of a strictly positive Big-M threshold for `IsBoundedByCCCVBigM`. -/
theorem exists_pos_cccvBigM_of_trajectory {N d : ℕ} (eMax eTh kappa zeta : ℝ)
    (x : UAVTrajectory N d) :
    ∃ μ > 0, ∀ μ' ≥ μ, IsBoundedByCCCVBigM eMax eTh kappa zeta μ' x := by
  let μ₀ : ℝ := 1 + ∑ k : Fin (N - 1), max (cccvStepBound eMax eTh kappa zeta x k) 0
  have hsum : 0 ≤ ∑ k : Fin (N - 1), max (cccvStepBound eMax eTh kappa zeta x k) 0 :=
    Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hpos : 0 < μ₀ := by dsimp [μ₀]; linarith
  have hBase : IsBoundedByCCCVBigM eMax eTh kappa zeta μ₀ x := by
    refine ⟨hpos.le, fun k ↦ ?_⟩
    have hs := Finset.single_le_sum
      (f := fun k' ↦ max (cccvStepBound eMax eTh kappa zeta x k') 0)
      (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ k)
    have hk : cccvStepBound eMax eTh kappa zeta x k ≤ μ₀ := by
      have hm := le_max_left (cccvStepBound eMax eTh kappa zeta x k) 0; dsimp [μ₀]; linarith
    rw [cccvStepBound] at hk
    refine ⟨?_, ?_, ?_, ?_, fun p ↦ ?_, ?_⟩ <;>
      [skip; skip; skip; skip;
        rcases (by fin_cases p <;> simp : p = 0 ∨ p = 1 ∨ p = 2) with rfl | rfl | rfl; skip] <;>
      exact le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hk
  exact ⟨μ₀, hpos, fun _ hμ ↦ hBase.mono hμ⟩

/-! ### Appendix B.3: Elimination of redundant circular speed constraints -/

/-- Reduced Big-M binary constraints for circular mobile charging regions
(`\eqref{eq: lessRedundantCharging}`). -/
def IsReducedCircularBinaryFeasible {N d τ J l : ℕ} (P : TrajectoryProblem N d τ J l)
    (center : Fin J → EuclideanSpace ℝ (Fin d)) (radius : Fin J → ℝ) (vc μ : ℝ)
    (x : UAVTrajectory N d) (b : MINLPSchedule N τ J) : Prop :=
  (∀ i : Fin τ, ∑ k : Fin N, b.taskBin k i = 1) ∧
    (∀ k : Fin N, ∀ i : Fin τ, b.taskBin k i = 0 ∨ b.taskBin k i = 1) ∧
    (∀ k : Fin N, ∀ i : Fin τ, ‖(x.pos k - P.taskLoc i).ofLp‖ ≤ μ * (1 - b.taskBin k i)) ∧
    (∀ k : Fin (N - 1), ∑ j : Fin (J + 1), b.modeBin k j = 1) ∧
    (∀ k : Fin (N - 1), ∀ j : Fin (J + 1), b.modeBin k j = 0 ∨ b.modeBin k j = 1) ∧
    (∀ k j, |x.chargeDur k - x.stepDur k| ≤ μ * (1 - b.modeBin k (Fin.castSucc j))) ∧
    (∀ k j, ‖x.pos (stepStart k) - center j‖ - radius j ≤ μ * (1 - b.modeBin k j.castSucc) ∧
      ‖x.pos (stepEnd k) - center j‖ - radius j ≤ μ * (1 - b.modeBin k j.castSucc)) ∧
    (∀ k, ‖x.pos (stepEnd k) - x.pos (stepStart k)‖ ≤
      vc * x.stepDur k + μ * b.modeBin k (Fin.last J)) ∧
    ∀ k, |x.chargeDur k| ≤ μ * (1 - b.modeBin k (Fin.last J))

/-- Defining condition for `IsReducedCircularBinaryFeasible`. -/
theorem isReducedCircularBinaryFeasible_def {N d τ J l : ℕ} (P : TrajectoryProblem N d τ J l)
    (center : Fin J → EuclideanSpace ℝ (Fin d)) (radius : Fin J → ℝ) (vc μ : ℝ)
    (x : UAVTrajectory N d) (b : MINLPSchedule N τ J) :
    IsReducedCircularBinaryFeasible P center radius vc μ x b =
      ((∀ i, ∑ k, b.taskBin k i = 1) ∧ (∀ k i, b.taskBin k i = 0 ∨ b.taskBin k i = 1) ∧
        (∀ k i, ‖(x.pos k - P.taskLoc i).ofLp‖ ≤ μ * (1 - b.taskBin k i)) ∧
        (∀ k, ∑ j, b.modeBin k j = 1) ∧ (∀ k j, b.modeBin k j = 0 ∨ b.modeBin k j = 1) ∧
        (∀ (k : Fin (N - 1)) (j : Fin J),
          |x.chargeDur k - x.stepDur k| ≤ μ * (1 - b.modeBin k j.castSucc)) ∧
        (∀ (k : Fin (N - 1)) (j : Fin J),
          ‖x.pos (stepStart k) - center j‖ - radius j ≤ μ * (1 - b.modeBin k j.castSucc) ∧
          ‖x.pos (stepEnd k) - center j‖ - radius j ≤ μ * (1 - b.modeBin k j.castSucc)) ∧
        (∀ k, ‖x.pos (stepEnd k) - x.pos (stepStart k)‖ ≤
          vc * x.stepDur k + μ * b.modeBin k (Fin.last J)) ∧
        ∀ k, |x.chargeDur k| ≤ μ * (1 - b.modeBin k (Fin.last J))) := by rfl

@[simp, grind =]
theorem isReducedCircularBinaryFeasible_iff {N d τ J l : ℕ} {P : TrajectoryProblem N d τ J l}
    {center : Fin J → EuclideanSpace ℝ (Fin d)} {radius : Fin J → ℝ} {vc μ : ℝ}
    {x : UAVTrajectory N d} {b : MINLPSchedule N τ J} :
    IsReducedCircularBinaryFeasible P center radius vc μ x b ↔
      (∀ i, ∑ k, b.taskBin k i = 1) ∧ (∀ k i, b.taskBin k i = 0 ∨ b.taskBin k i = 1) ∧
        (∀ k i, ‖(x.pos k - P.taskLoc i).ofLp‖ ≤ μ * (1 - b.taskBin k i)) ∧
        (∀ k, ∑ j, b.modeBin k j = 1) ∧ (∀ k j, b.modeBin k j = 0 ∨ b.modeBin k j = 1) ∧
        (∀ (k : Fin (N - 1)) (j : Fin J),
          |x.chargeDur k - x.stepDur k| ≤ μ * (1 - b.modeBin k j.castSucc)) ∧
        (∀ (k : Fin (N - 1)) (j : Fin J),
          ‖x.pos (stepStart k) - center j‖ - radius j ≤ μ * (1 - b.modeBin k j.castSucc) ∧
          ‖x.pos (stepEnd k) - center j‖ - radius j ≤ μ * (1 - b.modeBin k j.castSucc)) ∧
        (∀ k, ‖x.pos (stepEnd k) - x.pos (stepStart k)‖ ≤
          vc * x.stepDur k + μ * b.modeBin k (Fin.last J)) ∧
        ∀ k, |x.chargeDur k| ≤ μ * (1 - b.modeBin k (Fin.last J)) := by rfl

private lemma modeBin_castSucc_eq_zero_of_last_eq_one {J : ℕ} {w : Fin (J + 1) → ℝ}
    (hsum : ∑ j : Fin (J + 1), w j = 1) (hbin : ∀ j : Fin (J + 1), w j = 0 ∨ w j = 1)
    (hlast : w (Fin.last J) = 1) (j : Fin J) : w j.castSucc = 0 := by
  have hsplit := Finset.add_sum_erase Finset.univ w (Finset.mem_univ (Fin.last J))
  have hle' := Finset.single_le_sum (fun i _ ↦ (hbin i).elim (fun h ↦ h.ge) (fun h ↦ by linarith))
    (Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last j, Finset.mem_univ _⟩)
  rcases hbin j.castSucc with h0 | h1
  · exact h0
  · exfalso; linarith

/-- Forward implication of Appendix B.3 (`0 < J`). -/
theorem isReducedCircularBinaryFeasible_of_isBinaryFeasible {N d τ J : ℕ}
    {P : TrajectoryProblem N d τ J 3} {center : Fin J → EuclideanSpace ℝ (Fin d)}
    {radius : Fin J → ℝ} {vc μ : ℝ} {x : UAVTrajectory N d} {b : MINLPSchedule N τ J}
    (hConstr : P.chargeConstr = circularChargeConstr center radius vc) (hJ : 0 < J)
    (hb : P.IsBinaryFeasible μ x b) :
    IsReducedCircularBinaryFeasible P center radius vc μ x b := by
  rw [TrajectoryProblem.isBinaryFeasible_iff] at hb
  rw [isReducedCircularBinaryFeasible_iff]
  rcases hb with ⟨hUSum, hUBin, hUPos, hZSum, hZBin, hZDur, hZReg, hZDis⟩
  refine ⟨hUSum, hUBin, hUPos, hZSum, hZBin, hZDur, ?_, ?_, hZDis⟩
  · intro k j
    have h0 := hZReg k j 0; have h1 := hZReg k j 1
    rw [hConstr, circularChargeConstr_zero] at h0
    rw [hConstr, circularChargeConstr_one] at h1
    exact ⟨h0, h1⟩
  · intro k
    rcases hZBin k (Fin.last J) with hZ0 | hZ1
    · obtain ⟨j₀, hj0⟩ := exists_eq_one_of_sum_eq_one' (hZSum k) (hZBin k)
      have ⟨j, hj1⟩ : ∃ j : Fin J, b.modeBin k j.castSucc = 1 :=
        Fin.lastCases (fun hlast ↦ by exfalso; linarith) (fun j h ↦ ⟨j, h⟩) j₀ hj0
      have h2 := hZReg k j 2
      rw [hConstr, circularChargeConstr_two, hj1, sub_self, mul_zero] at h2
      rw [norm_sub_rev, hZ0, mul_zero, add_zero]; linarith
    · let j0 : Fin J := ⟨0, hJ⟩
      have h2 := hZReg k j0 2
      rw [hConstr, circularChargeConstr_two,
        modeBin_castSucc_eq_zero_of_last_eq_one (hZSum k) (hZBin k) hZ1 j0,
        sub_zero, mul_one] at h2
      rw [norm_sub_rev, hZ1, mul_one]; linarith

/-- Backward implication of Appendix B.3 (`0 ≤ μ`). -/
theorem isBinaryFeasible_of_isReducedCircularBinaryFeasible {N d τ J : ℕ}
    {P : TrajectoryProblem N d τ J 3} {center : Fin J → EuclideanSpace ℝ (Fin d)}
    {radius : Fin J → ℝ} {vc μ : ℝ} {x : UAVTrajectory N d} {b : MINLPSchedule N τ J}
    (hConstr : P.chargeConstr = circularChargeConstr center radius vc) (hμ : 0 ≤ μ)
    (hb : IsReducedCircularBinaryFeasible P center radius vc μ x b) :
    P.IsBinaryFeasible μ x b := by
  rw [isReducedCircularBinaryFeasible_iff] at hb
  rw [TrajectoryProblem.isBinaryFeasible_iff]
  rcases hb with ⟨hUSum, hUBin, hUPos, hZSum, hZBin, hZDur, hZBall, hZSpd, hZDis⟩
  refine ⟨hUSum, hUBin, hUPos, hZSum, hZBin, hZDur, ?_, hZDis⟩
  intro k j m; rw [hConstr]
  rcases (by fin_cases m <;> simp : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
  · rw [circularChargeConstr_zero]; exact (hZBall k j).1
  · rw [circularChargeConstr_one]; exact (hZBall k j).2
  · rw [circularChargeConstr_two]
    rcases hZBin k (Fin.last J) with hZ0 | hZ1
    · have hspd : ‖x.pos (stepStart k) - x.pos (stepEnd k)‖ - vc * x.stepDur k ≤ 0 := by
        have h := hZSpd k; rw [hZ0, mul_zero, add_zero, norm_sub_rev] at h; linarith
      rcases hZBin k j.castSucc with hj0 | hj1
      · rw [hj0, sub_zero, mul_one]; exact hspd.trans hμ
      · rw [hj1, sub_self, mul_zero]; exact hspd
    · rw [modeBin_castSucc_eq_zero_of_last_eq_one (hZSum k) (hZBin k) hZ1 j, sub_zero, mul_one]
      have h := hZSpd k; rw [hZ1, mul_one, norm_sub_rev] at h; linarith

/-- Exact equivalence of the Appendix B.3 reduced circular Big-M formulation and `IsBinaryFeasible`
whenever `P.chargeConstr = circularChargeConstr center radius vc`, `0 < J`, and `0 ≤ μ`. -/
theorem isBinaryFeasible_circular_iff_isReducedCircularBinaryFeasible {N d τ J : ℕ}
    {P : TrajectoryProblem N d τ J 3} {center : Fin J → EuclideanSpace ℝ (Fin d)}
    {radius : Fin J → ℝ} {vc μ : ℝ} {x : UAVTrajectory N d} {b : MINLPSchedule N τ J}
    (hConstr : P.chargeConstr = circularChargeConstr center radius vc)
    (hJ : 0 < J) (hμ : 0 ≤ μ) :
    P.IsBinaryFeasible μ x b ↔ IsReducedCircularBinaryFeasible P center radius vc μ x b :=
  ⟨isReducedCircularBinaryFeasible_of_isBinaryFeasible hConstr hJ,
    isBinaryFeasible_of_isReducedCircularBinaryFeasible hConstr hμ⟩

/-! ### Section IV-A numerical setup constants and concrete planar CC–CV benchmark -/

/-- Section IV-A maximum normalized battery capacity `e_max = 1`. -/
def numericalEMax : ℝ := 1
/-- Defining formula for `numericalEMax`. -/
theorem numericalEMax_def : numericalEMax = 1 := by rfl
/-- Section IV-A CC–CV threshold battery level `e_th = 0.7`. -/
def numericalETh : ℝ := 7 / 10
/-- Defining formula for `numericalETh`. -/
theorem numericalETh_def : numericalETh = 7 / 10 := by rfl
/-- Section IV-A maximum UAV flight speed `v_d = 36` km/h. -/
def numericalMaxSpeed : ℝ := 36
/-- Defining formula for `numericalMaxSpeed`. -/
theorem numericalMaxSpeed_def : numericalMaxSpeed = 36 := by rfl
/-- Section IV-A maximum mobile charging station speed `v_c = 10.8` km/h. -/
def numericalChargeSpeed : ℝ := 54 / 5
/-- Defining formula for `numericalChargeSpeed`. -/
theorem numericalChargeSpeed_def : numericalChargeSpeed = 54 / 5 := by rfl
/-- Section IV-A CC charging rate `κ = 4.625`. -/
def numericalKappa : ℝ := 37 / 8
/-- Defining formula for `numericalKappa`. -/
theorem numericalKappa_def : numericalKappa = 37 / 8 := by rfl
/-- Section IV-A linear discharging rate `ζ = 2.5`. -/
def numericalZeta : ℝ := 5 / 2
/-- Defining formula for `numericalZeta`. -/
theorem numericalZeta_def : numericalZeta = 5 / 2 := by rfl
/-- Section IV-A minimum allowable battery level `e_min = 0`. -/
def numericalEMin : ℝ := 0
/-- Defining formula for `numericalEMin`. -/
theorem numericalEMin_def : numericalEMin = 0 := by rfl
/-- Section IV-A minimum segment duration `s_min = 30 s = 1/120 h`. -/
def numericalSMin : ℝ := 1 / 120
/-- Defining formula for `numericalSMin`. -/
theorem numericalSMin_def : numericalSMin = 1 / 120 := by rfl
/-- Section IV-A maximum segment duration `s_max = 1 h`. -/
def numericalSMax : ℝ := 1
/-- Defining formula for `numericalSMax`. -/
theorem numericalSMax_def : numericalSMax = 1 := by rfl
/-- Section IV-A initial smoothing parameter `ε⁰ = 0.2`. -/
def numericalEpsZero : ℝ := 1 / 5
/-- Defining formula for `numericalEpsZero`. -/
theorem numericalEpsZero_def : numericalEpsZero = 1 / 5 := by rfl
/-- Section IV-A initial power-softmin exponent `p⁰ = 2`. -/
def numericalPZero : ℝ := 2
/-- Defining formula for `numericalPZero`. -/
theorem numericalPZero_def : numericalPZero = 2 := by rfl
/-- Section IV-A homotopy exponent growth factor `α = 1.2`. -/
def numericalAlpha : ℝ := 6 / 5
/-- Defining formula for `numericalAlpha`. -/
theorem numericalAlpha_def : numericalAlpha = 6 / 5 := by rfl
/-- Section IV-A homotopy smoothing decay factor `β = 0.6`. -/
def numericalBeta : ℝ := 3 / 5
/-- Defining formula for `numericalBeta`. -/
theorem numericalBeta_def : numericalBeta = 3 / 5 := by rfl
/-- Section IV-A minimum smoothing threshold `ε_min = 5 × 10^{-4}`. -/
def numericalEpsMin : ℝ := 1 / 2000
/-- Defining formula for `numericalEpsMin`. -/
theorem numericalEpsMin_def : numericalEpsMin = 1 / 2000 := by rfl
/-- Section IV-A maximum power-softmin exponent `p_max = 12`. -/
def numericalPMax : ℝ := 12
/-- Defining formula for `numericalPMax`. -/
theorem numericalPMax_def : numericalPMax = 12 := by rfl

/-- Problem constructor using the Section IV-A planar (`d = 2`) parameters, circular mobile
charging regions, CC–CV charging dynamics, and linear discharging dynamics. -/
def numericalSetupProblem {N τ J : ℕ} (initPos finalPos : EuclideanSpace ℝ (Fin 2))
    (taskLoc : Fin τ → EuclideanSpace ℝ (Fin 2))
    (center : Fin J → EuclideanSpace ℝ (Fin 2)) (radius : Fin J → ℝ) :
    TrajectoryProblem N 2 τ J 3 where
  initPos := initPos
  finalPos := finalPos
  maxSpeed := numericalMaxSpeed
  eMin := numericalEMin
  eMax := numericalEMax
  sMin := numericalSMin
  sMax := numericalSMax
  chargeMap := cccvChargeMap numericalEMax numericalETh numericalKappa
  dischargeMap := linearDischargeMap numericalZeta
  taskLoc := taskLoc
  chargeConstr := circularChargeConstr center radius numericalChargeSpeed

/-- Defining formula for `numericalSetupProblem`. -/
theorem numericalSetupProblem_def {N τ J : ℕ} (initPos finalPos : EuclideanSpace ℝ (Fin 2))
    (taskLoc : Fin τ → EuclideanSpace ℝ (Fin 2))
    (center : Fin J → EuclideanSpace ℝ (Fin 2)) (radius : Fin J → ℝ) :
    (numericalSetupProblem initPos finalPos taskLoc center radius : TrajectoryProblem N 2 τ J 3) =
      { initPos := initPos
        finalPos := finalPos
        maxSpeed := numericalMaxSpeed
        eMin := numericalEMin
        eMax := numericalEMax
        sMin := numericalSMin
        sMax := numericalSMax
        chargeMap := cccvChargeMap numericalEMax numericalETh numericalKappa
        dischargeMap := linearDischargeMap numericalZeta
        taskLoc := taskLoc
        chargeConstr := circularChargeConstr center radius numericalChargeSpeed } := by rfl

/-- Validity inequalities and exact time constant for the Section IV-A numerical setup. -/
theorem numericalSetup_constants_valid :
    0 ≤ numericalEMin ∧ numericalEMin < numericalETh ∧ numericalETh < numericalEMax ∧
      0 < numericalKappa ∧ 0 < numericalZeta ∧
      0 < numericalChargeSpeed ∧ numericalChargeSpeed < numericalMaxSpeed ∧
      0 < numericalSMin ∧ numericalSMin ≤ numericalSMax ∧
      0 < numericalEpsMin ∧ numericalEpsMin ≤ numericalEpsZero ∧
      0 < numericalBeta ∧ numericalBeta < 1 ∧
      0 < numericalPZero ∧ numericalPZero ≤ numericalPMax ∧ 1 < numericalAlpha ∧
      cccvTimeConst numericalEMax numericalETh numericalKappa = 12 / 185 := by
  norm_num [numericalEMin_def, numericalETh_def, numericalEMax_def, numericalKappa_def,
    numericalZeta_def, numericalChargeSpeed_def, numericalMaxSpeed_def, numericalSMin_def,
    numericalSMax_def, numericalEpsMin_def, numericalEpsZero_def, numericalBeta_def,
    numericalPZero_def, numericalPMax_def, numericalAlpha_def, cccvTimeConst_def]

/-- Zero-duration identity for the Section IV-A CC–CV charging and linear discharging dynamics. -/
theorem hasZeroDurationIdentity_numericalSetup :
    HasZeroDurationIdentity (cccvChargeMap numericalEMax numericalETh numericalKappa)
      (linearDischargeMap numericalZeta) :=
  hasZeroDurationIdentity_cccvChargeMap_linearDischargeMap (by norm_num [numericalKappa_def])

/-- Concrete 5-timestamp (`N = 5`, `d = 2`, `τ = 2`, `J = 1`, `l = 3`) planar problem instance with
Section IV-A parameters, tasks at `(1, 0)` and `(3/2, 0)`, and charging disk `B̄((1, 0), 1)`. -/
def numericalBenchmarkProblem : TrajectoryProblem 5 2 2 1 3 :=
  numericalSetupProblem (planarPt 0 0) (planarPt (3 / 2) 0)
    ![planarPt 1 0, planarPt (3 / 2) 0] ![planarPt 1 0] ![1]

/-- Defining formula for `numericalBenchmarkProblem`. -/
theorem numericalBenchmarkProblem_def :
    numericalBenchmarkProblem =
      numericalSetupProblem (planarPt 0 0) (planarPt (3 / 2) 0)
        ![planarPt 1 0, planarPt (3 / 2) 0] ![planarPt 1 0] ![1] := by rfl

/-- Concrete 4-step trajectory exercising discharging (`k = 0`), pure CC (`k = 1`), CC→CV
transition (`k = 2`), and pure CV while moving inside the charging station (`k = 3`). -/
def numericalBenchmarkTrajectory : UAVTrajectory 5 2 where
  pos := ![planarPt 0 0, planarPt 1 0, planarPt 1 0, planarPt 1 0, planarPt (3 / 2) 0]
  energy := ![1, 1 / 2, 5 / 8, 1 - (3 / 10) * Real.exp (-1), 1 - (3 / 10) * Real.exp (-2)]
  stepDur := ![1 / 5, 1 / 37, 3 / 37, 12 / 185]
  chargeDur := ![0, 1 / 37, 3 / 37, 12 / 185]

/-- Defining formula for `numericalBenchmarkTrajectory`. -/
theorem numericalBenchmarkTrajectory_def :
    numericalBenchmarkTrajectory =
      { pos := ![planarPt 0 0, planarPt 1 0, planarPt 1 0, planarPt 1 0, planarPt (3 / 2) 0]
        energy := ![1, 1 / 2, 5 / 8, 1 - (3 / 10) * Real.exp (-1), 1 - (3 / 10) * Real.exp (-2)]
        stepDur := ![1 / 5, 1 / 37, 3 / 37, 12 / 185]
        chargeDur := ![0, 1 / 37, 3 / 37, 12 / 185] } := by rfl

private lemma exp_neg_one_lt_half : Real.exp (-1) < 1 / 2 := by
  have hexp : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  rw [Real.exp_neg]; exact inv_lt_of_inv_lt₀ (by norm_num) (by norm_num; exact hexp)

private lemma exp_neg_two_lt_one_fourth : Real.exp (-2) < 1 / 4 := by
  have h1 := exp_neg_one_lt_half
  have h2 : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (-1 : ℝ)]

private lemma norm_planarPt_sub (x₁ y₁ x₂ y₂ : ℝ) :
    ‖planarPt x₁ y₁ - planarPt x₂ y₂‖ = Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [EuclideanSpace.norm_eq]; simp [planarPt_def, Fin.sum_univ_two]

/-- Mode classification along `numericalBenchmarkTrajectory`: discharging (`k = 0`), pure CC
(`k = 1`), CC→CV transition (`k = 2`), and pure CV (`k = 3`). -/
theorem numericalBenchmarkTrajectory_modes :
    numericalBenchmarkTrajectory.chargeDur 0 = 0 ∧
      (numericalBenchmarkTrajectory.energy (stepStart 1) < numericalETh ∧
        numericalBenchmarkTrajectory.chargeDur 1 ≤
          cccvTransitionTime numericalETh numericalKappa
            (numericalBenchmarkTrajectory.energy (stepStart 1))) ∧
      (numericalBenchmarkTrajectory.energy (stepStart 2) < numericalETh ∧
        cccvTransitionTime numericalETh numericalKappa
          (numericalBenchmarkTrajectory.energy (stepStart 2)) <
          numericalBenchmarkTrajectory.chargeDur 2) ∧
      numericalETh ≤ numericalBenchmarkTrajectory.energy (stepStart 3) := by
  have h1 := exp_neg_one_lt_half
  simp only [numericalBenchmarkTrajectory_def, stepStart_def, cccvTransitionTime_apply,
    numericalETh_def, numericalKappa_def]
  norm_num; linarith

/-- Non-vacuity witness: `numericalBenchmarkTrajectory` is feasible for the general disjunctive OCP
`numericalBenchmarkProblem`. -/
theorem isGeneralOCPFeasible_numericalBenchmarkTrajectory :
    numericalBenchmarkProblem.IsGeneralOCPFeasible numericalBenchmarkTrajectory := by
  have hexp1_pos := Real.exp_pos (-1 : ℝ); have hexp2_pos := Real.exp_pos (-2 : ℝ)
  have hexp1_lt := exp_neg_one_lt_half; have hexp2_lt := exp_neg_two_lt_one_fourth
  rw [TrajectoryProblem.isGeneralOCPFeasible_iff]
  refine ⟨?_, ?_⟩
  · rw [TrajectoryProblem.isSmoothFeasible_iff]
    refine ⟨by simp [numericalBenchmarkTrajectory_def, numericalBenchmarkProblem_def,
      numericalSetupProblem_def], by simp [numericalBenchmarkTrajectory_def,
      numericalBenchmarkProblem_def, numericalSetupProblem_def, lastTimestamp_def],
      by simp [numericalBenchmarkTrajectory_def, numericalBenchmarkProblem_def,
      numericalSetupProblem_def, numericalEMax_def], ?_, ?_, ?_, ?_⟩
    · intro k; fin_cases k
      · change ‖planarPt 1 0 - planarPt 0 0‖ ≤ 36 * (1 / 5)
        rw [norm_planarPt_sub]; norm_num
      · change ‖planarPt 1 0 - planarPt 1 0‖ ≤ 36 * (1 / 37)
        rw [sub_self, norm_zero]; norm_num
      · change ‖planarPt 1 0 - planarPt 1 0‖ ≤ 36 * (3 / 37)
        rw [sub_self, norm_zero]; norm_num
      · change ‖planarPt (3 / 2) 0 - planarPt 1 0‖ ≤ 36 * (12 / 185)
        rw [norm_planarPt_sub, show ((3 : ℝ) / 2 - 1) ^ 2 + (0 - 0) ^ 2 = (1 / 2) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
        norm_num
    · intro k; fin_cases k
      · change (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1; norm_num
      · change (0 : ℝ) ≤ 5 / 8 ∧ (5 / 8 : ℝ) ≤ 1; norm_num
      · change (0 : ℝ) ≤ 1 - 3 / 10 * Real.exp (-1) ∧ 1 - 3 / 10 * Real.exp (-1) ≤ 1
        constructor <;> linarith
      · change (0 : ℝ) ≤ 1 - 3 / 10 * Real.exp (-2) ∧ 1 - 3 / 10 * Real.exp (-2) ≤ 1
        constructor <;> linarith
    · intro k; fin_cases k <;>
        norm_num [numericalBenchmarkTrajectory_def, numericalBenchmarkProblem_def,
          numericalSetupProblem_def, numericalSMin_def, numericalSMax_def]
    · intro k; fin_cases k
      · norm_num [numericalBenchmarkTrajectory_def, numericalBenchmarkProblem_def,
          numericalSetupProblem_def, stepStart_def, stepEnd_def, unifiedBatteryStep_def,
          numericalEMax_def, numericalETh_def, numericalKappa_def, numericalZeta_def]
      · norm_num [numericalBenchmarkTrajectory_def, numericalBenchmarkProblem_def,
          numericalSetupProblem_def, stepStart_def, stepEnd_def, unifiedBatteryStep_def,
          numericalEMax_def, numericalETh_def, numericalKappa_def]
      · change 1 - 3 / 10 * Real.exp (-1) = unifiedBatteryStep
          (cccvChargeMap numericalEMax numericalETh numericalKappa)
          (linearDischargeMap numericalZeta) (5 / 8) (3 / 37) (3 / 37)
        rw [unifiedBatteryStep_full_charge hasZeroDurationIdentity_numericalSetup,
          cccvChargeMap_apply, numericalEMax_def, numericalETh_def, numericalKappa_def,
          cccvTransitionTime_apply,
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by norm_num))),
          ite_eq_right_iff.mpr (fun h ↦ False.elim ((by norm_num :
            ¬ ((3 : ℝ) / 37 ≤ (7 / 10 - 5 / 8) / (37 / 8))) h)),
          cvChargeMap_apply, cccvTimeConst_def]
        have hexp : Real.exp
            (-((3 : ℝ) / 37 - (7 / 10 - 5 / 8) / (37 / 8)) / ((1 - 7 / 10) / (37 / 8))) =
            Real.exp (-1) := by congr 1; norm_num
        rw [hexp]; norm_num
      · change 1 - 3 / 10 * Real.exp (-2) = unifiedBatteryStep
          (cccvChargeMap numericalEMax numericalETh numericalKappa)
          (linearDischargeMap numericalZeta) (1 - 3 / 10 * Real.exp (-1)) (12 / 185) (12 / 185)
        rw [unifiedBatteryStep_full_charge hasZeroDurationIdentity_numericalSetup,
          cccvChargeMap_apply, numericalEMax_def, numericalETh_def, numericalKappa_def,
          ite_eq_right_iff.mpr (fun h ↦ False.elim ((by linarith :
            ¬ (1 - 3 / 10 * Real.exp (-1) < 7 / 10)) h)),
          cvChargeMap_apply, cccvTimeConst_def]
        have hexp : Real.exp (-(12 / 185) / ((1 - 7 / 10) / (37 / 8))) = Real.exp (-1) := by
          congr 1; norm_num
        have h2 : Real.exp (-1) * Real.exp (-1) = Real.exp (-2) := by
          rw [← Real.exp_add]; norm_num
        rw [hexp]; linarith
  · rw [TrajectoryProblem.isDisjunctiveFeasible_iff]
    refine ⟨?_, ?_⟩
    · rw [TrajectoryProblem.visitsAllTasks_iff]
      intro i; fin_cases i
      · exact ⟨1, by simp [numericalBenchmarkTrajectory_def, numericalBenchmarkProblem_def,
          numericalSetupProblem_def]⟩
      · exact ⟨4, by simp [numericalBenchmarkTrajectory_def, numericalBenchmarkProblem_def,
          numericalSetupProblem_def]⟩
    · intro k; rw [TrajectoryProblem.isModeDisjunctionStep_iff]; fin_cases k
      · right; simp [numericalBenchmarkTrajectory_def]
      · left; refine ⟨0, rfl, fun m ↦ ?_⟩; fin_cases m <;>
          · simp only [numericalBenchmarkTrajectory_def, numericalBenchmarkProblem_def,
              numericalSetupProblem_def, stepStart_def, stepEnd_def, numericalChargeSpeed_def,
              circularChargeConstr_apply]
            norm_num [planarPt_def]
      · left; refine ⟨0, rfl, fun m ↦ ?_⟩; fin_cases m <;>
          · simp only [numericalBenchmarkTrajectory_def, numericalBenchmarkProblem_def,
              numericalSetupProblem_def, stepStart_def, stepEnd_def, numericalChargeSpeed_def,
              circularChargeConstr_apply]
            norm_num [planarPt_def]
      · left; refine ⟨0, rfl, fun m ↦ ?_⟩
        rcases (by fin_cases m <;> simp : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
        · change ‖planarPt 1 0 - planarPt 1 0‖ - 1 ≤ 0; rw [sub_self, norm_zero]; norm_num
        · change ‖planarPt (3 / 2) 0 - planarPt 1 0‖ - 1 ≤ 0
          rw [norm_planarPt_sub, show ((3 : ℝ) / 2 - 1) ^ 2 + (0 - 0) ^ 2 = (1 / 2) ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
          norm_num
        · change ‖planarPt 1 0 - planarPt (3 / 2) 0‖ - numericalChargeSpeed * (12 / 185) ≤ 0
          rw [norm_planarPt_sub, numericalChargeSpeed_def,
            show ((1 : ℝ) - 3 / 2) ^ 2 + (0 - 0) ^ 2 = (1 / 2) ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
          norm_num

/-- Simultaneous Big-M MINLP, reduced circular Big-M, and piecewise CC–CV binary feasibility
witness for `numericalBenchmarkTrajectory`. -/
theorem exists_binary_and_cccv_witness_numericalBenchmark :
    ∃ (μ : ℝ) (_ : 0 < μ) (b : MINLPSchedule 5 2 1) (Pmat : CCCVBatterySchedule 5),
      numericalBenchmarkProblem.IsMINLPFeasible μ numericalBenchmarkTrajectory b ∧
        IsReducedCircularBinaryFeasible numericalBenchmarkProblem ![planarPt 1 0] ![1]
          numericalChargeSpeed μ numericalBenchmarkTrajectory b ∧
        IsCCCVBatteryBinaryFeasible numericalEMax numericalETh numericalKappa numericalZeta μ
          numericalBenchmarkTrajectory b Pmat := by
  obtain ⟨μ₁, hμ₁_pos, hμ₁⟩ := numericalBenchmarkProblem.exists_pos_bigM_of_trajectory
    numericalBenchmarkTrajectory
  obtain ⟨μ₂, hμ₂_pos, hμ₂⟩ := exists_pos_cccvBigM_of_trajectory numericalEMax numericalETh
    numericalKappa numericalZeta numericalBenchmarkTrajectory
  let μ := max μ₁ μ₂
  have hμ_pos : 0 < μ := lt_max_of_lt_left hμ₁_pos
  obtain ⟨b, hb⟩ := (numericalBenchmarkProblem.exists_isMINLPFeasible_iff_isGeneralOCPFeasible
    (hμ₁ μ (le_max_left _ _))).mpr isGeneralOCPFeasible_numericalBenchmarkTrajectory
  have hRed := isReducedCircularBinaryFeasible_of_isBinaryFeasible
    (center := ![planarPt 1 0]) (radius := ![1]) (vc := numericalChargeSpeed)
    (by simp [numericalBenchmarkProblem_def, numericalSetupProblem_def]) (by decide) hb.2
  have hStep : ∀ k : Fin 4, numericalBenchmarkTrajectory.energy (stepEnd k) =
      unifiedBatteryStep (cccvChargeMap numericalEMax numericalETh numericalKappa)
        (linearDischargeMap numericalZeta) (numericalBenchmarkTrajectory.energy (stepStart k))
        (numericalBenchmarkTrajectory.stepDur k) (numericalBenchmarkTrajectory.chargeDur k) :=
    fun k ↦ by
      have h := (TrajectoryProblem.isSmoothFeasible_iff.mp hb.1).2.2.2.2.2.2 k
      simpa [numericalBenchmarkProblem_def, numericalSetupProblem_def] using h
  obtain ⟨Pmat, hPmat⟩ := exists_cccvBatterySchedule_of_unifiedBatteryStep
    (P := numericalBenchmarkProblem) (by norm_num [numericalKappa_def]) hb.2
    (hμ₂ μ (le_max_right _ _)) hStep
  exact ⟨μ, hμ_pos, b, Pmat, hb, hRed, hPmat⟩

end Papers.arxiv_2609_40201
