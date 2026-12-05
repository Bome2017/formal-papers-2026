module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hooman Fatoorehchi, Majid Roohi, Rasmus
   Kold, Matthias Ehrhardt, Andreas Basse-O'Connor, Sebastian Nis Bay Villadsen, Philip L.
   Fosbøl, "Graph-Convolutional Reinforcement Learning for Finite-Time Stabilization of a
   Chaotic Chua Circuit via Unified Flexible Terminal Sliding-Mode Control", arXiv:2610.35613
   (v1), https://arxiv.org/abs/2610.35613. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_35613.SlidingSurface

import PaperLib.Analysis.ODE.SqrtDissipation
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Closed-Loop UFT-SMC Stabilization and Global Filippov Trajectories

This module formalizes the Unified Flexible Terminal Sliding-Mode Control (UFT-SMC) law, its
Filippov regularization, closed-loop finite-time stabilization of the uncertain input-saturated
Chua circuit, and global closed-loop Filippov trajectory existence from
`paper.tex` (arXiv:2610.35613v1, Sections 3.2 and 6.1) under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_35613.UftSmcParams.reachingRateMag`,
  `Papers.arxiv_2610_35613.UftSmcParams.uftSmcControl`,
  `Papers.arxiv_2610_35613.UftSmcParams.uftSmcFilippovControl`,
  `Papers.arxiv_2610_35613.UftSmcParams.convex_uftSmcFilippovControl`,
  `Papers.arxiv_2610_35613.UftSmcParams.sub_mem_uftSmcFilippovControl_zero`,
  `Papers.arxiv_2610_35613.slidingLyapunovV2`
- `Papers.arxiv_2610_35613.UftSmcParams.scalarSgn_mul_add_lt_zero_of_mem_uftSmcFilippovControl`,
  `Papers.arxiv_2610_35613.UftSmcParams.scalarSgn_mul_add_uftSmcControl_zero_lt_zero`,
  `Papers.arxiv_2610_35613.closed_loop_chua_finite_time_zero`,
  `Papers.arxiv_2610_35613.closed_loop_saturated_chua_finite_time_zero`,
  `Papers.arxiv_2610_35613.closed_loop_chua_finite_time_zero_of_ode`,
  `Papers.arxiv_2610_35613.closed_loop_saturated_chua_finite_time_zero_of_ode`
- `Papers.arxiv_2610_35613.exists_saturated_closed_loop_chua_trajectory`,
  `Papers.arxiv_2610_35613.exists_nominal_sectionSix_closed_loop_trajectory`

## Source correspondence

- Section 3.2 (`\eqref{controller}`, second theorem of Section 3.2, `\eqref{lya2}`, `\eqref{27}`,
  `\eqref{52}`, `\eqref{V2_finite}`, reaching-time bound, Remark 1): `reachingRateMag`,
  `uftSmcControl`, `uftSmcFilippovControl`, `slidingLyapunovV2`,
  `closed_loop_chua_finite_time_zero`, `closed_loop_saturated_chua_finite_time_zero`,
  `closed_loop_chua_finite_time_zero_of_ode`,
  `closed_loop_saturated_chua_finite_time_zero_of_ode`.
- Section 6.1 (`nominalChuaCircuit`, `sectionSixParams`, $x(0) = (0.1, 0.05, 0)$):
  `exists_saturated_closed_loop_chua_trajectory`,
  `exists_nominal_sectionSix_closed_loop_trajectory`.

## Formalization Notes

- **Section 3.2, second theorem (`paper.tex` lines 587–654, arXiv:2610.35613v1)**: For the
  single-valued ODE with `ODE.scalarSgn 0 = 0`, finite-time stabilization holds unconditionally
  (`closed_loop_chua_finite_time_zero_of_ode` and
  `closed_loop_saturated_chua_finite_time_zero_of_ode`). Under Filippov regularization
  (`uftSmcFilippovControl` with $\mathrm{Sgn}(0) = [-1, 1]$), requiring $\gamma_3 \le \gamma_6$
  rules out zero velocity at $x_i = 0$ off $\{s = 0\}$ (`closed_loop_chua_finite_time_zero`); see
  `Papers.arxiv_2610_35613.ClosedLoopCounterexample` for the sharpness counterexample when
  $\gamma_6 < \gamma_3$.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2610_35613

/-! ## 1. Reaching Rate, UFT-SMC Controller, Filippov Control Set, and Sliding Lyapunov $V_2$ -/

private theorem convex_of_isPreconnected_real' {s : Set ℝ} (hs : IsPreconnected s) :
    Convex ℝ s := by
  have haux : ∀ {x y a b : ℝ}, x ≤ y → 0 ≤ a → 0 ≤ b → a + b = 1 → a * x + b * y ∈ Icc x y :=
    fun {x y a b} hxy ha hb hab ↦
      ⟨by calc x = a * x + b * x := by rw [← add_mul, hab, one_mul]
            _ ≤ a * x + b * y := by gcongr,
       by calc a * x + b * y ≤ a * y + b * y := by gcongr
            _ = y := by rw [← add_mul, hab, one_mul]⟩
  intro x hx y hy a b ha hb hab; rcases le_total x y with hxy | hyx
  · exact hs.ordConnected.out hx hy (haux hxy ha hb hab)
  · simpa [add_comm] using hs.ordConnected.out hy hx (haux hyx hb ha (add_comm a b ▸ hab))
private theorem isPreconnected_setValuedSgn' (y : ℝ) : IsPreconnected (ODE.setValuedSgn y) := by
  rcases lt_trichotomy y 0 with h | rfl | h
  · rw [ODE.setValuedSgn_of_neg h]; exact isPreconnected_singleton
  · rw [ODE.setValuedSgn_zero]; exact isPreconnected_Icc
  · rw [ODE.setValuedSgn_of_pos h]; exact isPreconnected_singleton
private theorem scalarSgn_mul_self_of_ne_zero {y : ℝ} (hy : y ≠ 0) :
    ODE.scalarSgn y * ODE.scalarSgn y = 1 := by
  rcases lt_or_gt_of_ne hy with h | h <;> simp [ODE.scalarSgn_of_neg, ODE.scalarSgn_of_pos, h]

namespace UftSmcParams

/-- Positive nonlinear reaching-rate magnitude
$\gamma_4 |s_i|^\beta + \gamma_5 |s_i|^{q + \mathrm{sgn}(s_i)} + \gamma_6$ in UFT-SMC. -/
noncomputable def reachingRateMag (P : UftSmcParams) (si : ℝ) : ℝ :=
  P.gamma4 * |si| ^ P.beta + P.gamma5 * |si| ^ (P.q + ODE.scalarSgn si) + P.gamma6
/-- Definitional formula for `reachingRateMag`. -/
theorem reachingRateMag_def (P : UftSmcParams) (si : ℝ) : P.reachingRateMag si =
    P.gamma4 * |si| ^ P.beta + P.gamma5 * |si| ^ (P.q + ODE.scalarSgn si) + P.gamma6 := by rfl
/-- Representation of `reachingRateMag` via `statePower P.q`. -/
theorem reachingRateMag_eq_statePower (P : UftSmcParams) (si : ℝ) :
    P.reachingRateMag si = P.gamma4 * |si| ^ P.beta + P.gamma5 * statePower P.q si + P.gamma6 := by
  rw [reachingRateMag_def, statePower_eq_abs_rpow_add_scalarSgn P.q_pos]
/-- Evaluation of `reachingRateMag` at zero equals `P.gamma6`. -/
@[simp, grind =]
theorem reachingRateMag_zero (P : UftSmcParams) : P.reachingRateMag 0 = P.gamma6 := by
  rw [reachingRateMag_eq_statePower, abs_zero, Real.zero_rpow P.beta_pos.ne', statePower_zero]; ring
/-- Global continuity of `P.reachingRateMag` on `ℝ`. -/
theorem continuous_reachingRateMag (P : UftSmcParams) : Continuous P.reachingRateMag := by
  rw [funext P.reachingRateMag_eq_statePower]
  exact ((continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr P.beta_pos.le)).add
    (continuous_const.mul (continuous_statePower P.one_lt_q))).add continuous_const
/-- Lower bound `P.gamma6 ≤ P.reachingRateMag si` for all `si : ℝ`. -/
theorem gamma6_le_reachingRateMag (P : UftSmcParams) (si : ℝ) :
    P.gamma6 ≤ P.reachingRateMag si := by
  rw [reachingRateMag_def]
  linarith [mul_nonneg P.gamma4_pos.le (Real.rpow_nonneg (abs_nonneg si) P.beta),
    mul_nonneg P.gamma5_pos.le (Real.rpow_nonneg (abs_nonneg si) (P.q + ODE.scalarSgn si))]
/-- Strict lower bound `P.gamma6 < P.reachingRateMag si` whenever `si ≠ 0`. -/
theorem gamma6_lt_reachingRateMag_of_ne_zero (P : UftSmcParams) {si : ℝ} (hsi : si ≠ 0) :
    P.gamma6 < P.reachingRateMag si := by
  rw [reachingRateMag_eq_statePower]
  linarith [mul_pos P.gamma4_pos (Real.rpow_pos_of_pos (abs_pos.mpr hsi) P.beta),
    mul_nonneg P.gamma5_pos.le (statePower_nonneg P.q si)]
/-- Lower fractional-power bound `P.gamma4 * |si| ^ P.beta ≤ P.reachingRateMag si`. -/
theorem gamma4_mul_rpow_le_reachingRateMag (P : UftSmcParams) (si : ℝ) :
    P.gamma4 * |si| ^ P.beta ≤ P.reachingRateMag si := by
  rw [reachingRateMag_def]; linarith [P.gamma6_pos,
    mul_nonneg P.gamma5_pos.le (Real.rpow_nonneg (abs_nonneg si) (P.q + ODE.scalarSgn si))]
/-- Strict positivity `0 < P.reachingRateMag si` for all `si : ℝ`. -/
theorem reachingRateMag_pos (P : UftSmcParams) (si : ℝ) : 0 < P.reachingRateMag si :=
  P.gamma6_pos.trans_le (P.gamma6_le_reachingRateMag si)
/-- Explicit upper bound on `P.reachingRateMag si` over `|si| ≤ R`. -/
theorem reachingRateMag_le_of_abs_le (P : UftSmcParams) {si R : ℝ} (hsi : |si| ≤ R) :
    P.reachingRateMag si ≤
      P.gamma4 * R ^ P.beta + P.gamma5 * (R ^ (P.q + 1) + R ^ (P.q - 1)) + P.gamma6 := by
  rw [reachingRateMag_eq_statePower]
  nlinarith [P.gamma4_pos, P.gamma5_pos, Real.rpow_le_rpow (abs_nonneg si) hsi P.beta_pos.le,
    statePower_le_of_abs_le P.one_lt_q.le hsi]
/-- Single-valued UFT-SMC control signal for channel `i`. -/
noncomputable def uftSmcControl (P : UftSmcParams) (sigma lam : Fin 3 → ℝ)
    (i : Fin 3) (xi si : ℝ) : ℝ :=
  -((sigma i + lam i) * ODE.scalarSgn si +
    (P.slidingRateMag xi * ODE.scalarSgn xi + P.reachingRateMag si * ODE.scalarSgn si) /
      (ODE.scalarSgn xi + P.mu i))
/-- Definitional formula for `uftSmcControl`. -/
theorem uftSmcControl_def (P : UftSmcParams) (sigma lam : Fin 3 → ℝ) (i : Fin 3) (xi si : ℝ) :
    P.uftSmcControl sigma lam i xi si = -((sigma i + lam i) * ODE.scalarSgn si +
      (P.slidingRateMag xi * ODE.scalarSgn xi + P.reachingRateMag si * ODE.scalarSgn si) /
        (ODE.scalarSgn xi + P.mu i)) := by rfl
/-- The single-valued UFT-SMC control vanishes at `(xi, si) = (0, 0)`. -/
@[simp, grind =]
theorem uftSmcControl_zero_zero (P : UftSmcParams) (sigma lam : Fin 3 → ℝ) (i : Fin 3) :
    P.uftSmcControl sigma lam i 0 0 = 0 := by simp [uftSmcControl_def]
/-- Filippov set-valued regularization of the UFT-SMC control law for channel `i`. -/
noncomputable def uftSmcFilippovControl (P : UftSmcParams) (sigma lam : Fin 3 → ℝ)
    (i : Fin 3) (xi si : ℝ) : Set ℝ :=
  {u | ∃ νx ∈ ODE.setValuedSgn xi, ∃ νs ∈ ODE.setValuedSgn si,
    u = -((sigma i + lam i) * νs +
      (P.slidingRateMag xi * νx + P.reachingRateMag si * νs) / (νx + P.mu i))}
/-- Definitional formula for `uftSmcFilippovControl`. -/
theorem uftSmcFilippovControl_def (P : UftSmcParams) (sigma lam : Fin 3 → ℝ)
    (i : Fin 3) (xi si : ℝ) : P.uftSmcFilippovControl sigma lam i xi si =
    {u | ∃ νx ∈ ODE.setValuedSgn xi, ∃ νs ∈ ODE.setValuedSgn si, u = -((sigma i + lam i) * νs +
      (P.slidingRateMag xi * νx + P.reachingRateMag si * νs) / (νx + P.mu i))} := by rfl
/-- Membership characterization for `uftSmcFilippovControl`. -/
@[simp, grind =]
theorem mem_uftSmcFilippovControl_iff {P : UftSmcParams} {sigma lam : Fin 3 → ℝ}
    {i : Fin 3} {xi si u : ℝ} : u ∈ P.uftSmcFilippovControl sigma lam i xi si ↔
    ∃ νx ∈ ODE.setValuedSgn xi, ∃ νs ∈ ODE.setValuedSgn si, u = -((sigma i + lam i) * νs +
      (P.slidingRateMag xi * νx + P.reachingRateMag si * νs) / (νx + P.mu i)) := Iff.rfl
/-- `P.uftSmcControl sigma lam i xi si` belongs to `P.uftSmcFilippovControl sigma lam i xi si`. -/
theorem uftSmcControl_mem_uftSmcFilippovControl (P : UftSmcParams) (sigma lam : Fin 3 → ℝ)
    (i : Fin 3) (xi si : ℝ) :
    P.uftSmcControl sigma lam i xi si ∈ P.uftSmcFilippovControl sigma lam i xi si :=
  ⟨ODE.scalarSgn xi, ODE.scalarSgn_mem_setValuedSgn xi,
    ODE.scalarSgn si, ODE.scalarSgn_mem_setValuedSgn si, rfl⟩
/-- When `xi ≠ 0` and `si ≠ 0`, `P.uftSmcFilippovControl` collapses to `{P.uftSmcControl}`. -/
theorem uftSmcFilippovControl_of_ne_zero (P : UftSmcParams) (sigma lam : Fin 3 → ℝ)
    (i : Fin 3) {xi si : ℝ} (hxi : xi ≠ 0) (hsi : si ≠ 0) :
    P.uftSmcFilippovControl sigma lam i xi si = {P.uftSmcControl sigma lam i xi si} := by
  have hsgn : ∀ {y : ℝ}, y ≠ 0 → ODE.setValuedSgn y = {ODE.scalarSgn y} := fun hy ↦ by
    rcases lt_or_gt_of_ne hy with h | h <;> simp [ODE.setValuedSgn_of_neg, ODE.setValuedSgn_of_pos,
      ODE.scalarSgn_of_neg, ODE.scalarSgn_of_pos, h]
  ext u; simp [uftSmcFilippovControl_def, uftSmcControl_def, hsgn hxi, hsgn hsi]
/-- Uniform magnitude bound on `u ∈ P.uftSmcFilippovControl` over `|xi| ≤ Rx` and `|si| ≤ Ms`. -/
theorem abs_mem_uftSmcFilippovControl_le_of_abs_le (P : UftSmcParams) (sigma lam : Fin 3 → ℝ)
    (i : Fin 3) {xi si Rx Ms u : ℝ} (hxi : |xi| ≤ Rx) (hsi : |si| ≤ Ms)
    (hu : u ∈ P.uftSmcFilippovControl sigma lam i xi si) :
    |u| ≤ |sigma i + lam i| +
      ((P.gamma1 * Rx ^ P.omega + P.gamma2 * (Rx ^ (P.p + 1) + Rx ^ (P.p - 1)) + P.gamma3) +
        (P.gamma4 * Ms ^ P.beta + P.gamma5 * (Ms ^ (P.q + 1) + Ms ^ (P.q - 1)) + P.gamma6)) /
        (P.mu i - 1) := by
  obtain ⟨νx, hνx, νs, hνs, rfl⟩ := hu
  have hden_pos := P.add_mu_pos_of_mem_setValuedSgn i hνx
  have hterm1 : |(sigma i + lam i) * νs| ≤ |sigma i + lam i| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (ODE.mem_setValuedSgn_iff.mp hνs).1
  have hx_le : |P.slidingRateMag xi * νx| ≤ P.slidingRateMag xi := by
    rw [abs_mul, abs_of_pos (P.slidingRateMag_pos xi)]
    exact mul_le_of_le_one_right (P.slidingRateMag_pos xi).le (ODE.mem_setValuedSgn_iff.mp hνx).1
  have hs_le : |P.reachingRateMag si * νs| ≤ P.reachingRateMag si := by
    rw [abs_mul, abs_of_pos (P.reachingRateMag_pos si)]
    exact mul_le_of_le_one_right (P.reachingRateMag_pos si).le (ODE.mem_setValuedSgn_iff.mp hνs).1
  have hnum_le := (abs_add_le _ _).trans (add_le_add
    (hx_le.trans (P.slidingRateMag_le_of_abs_le hxi))
    (hs_le.trans (P.reachingRateMag_le_of_abs_le hsi)))
  have hterm2 := (div_le_div_of_nonneg_right hnum_le hden_pos.le).trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans hnum_le) (P.mu_sub_one_pos i)
      (P.mu_sub_one_le_add_of_mem_setValuedSgn i hνx))
  rw [abs_neg]
  exact (abs_add_le _ _).trans (add_le_add hterm1 (by rwa [abs_div, abs_of_pos hden_pos]))
/-- Uniform magnitude bound on `P.uftSmcControl` over `|xi| ≤ Rx` and `|si| ≤ Ms`. -/
theorem abs_uftSmcControl_le_of_abs_le (P : UftSmcParams) (sigma lam : Fin 3 → ℝ)
    (i : Fin 3) {xi si Rx Ms : ℝ} (hxi : |xi| ≤ Rx) (hsi : |si| ≤ Ms) :
    |P.uftSmcControl sigma lam i xi si| ≤ |sigma i + lam i| +
      ((P.gamma1 * Rx ^ P.omega + P.gamma2 * (Rx ^ (P.p + 1) + Rx ^ (P.p - 1)) + P.gamma3) +
        (P.gamma4 * Ms ^ P.beta + P.gamma5 * (Ms ^ (P.q + 1) + Ms ^ (P.q - 1)) + P.gamma6)) /
        (P.mu i - 1) :=
  P.abs_mem_uftSmcFilippovControl_le_of_abs_le sigma lam i hxi hsi
    (P.uftSmcControl_mem_uftSmcFilippovControl sigma lam i xi si)
/-- Convexity of `P.uftSmcFilippovControl sigma lam i xi si` for all `xi, si : ℝ`. -/
theorem convex_uftSmcFilippovControl (P : UftSmcParams) (sigma lam : Fin 3 → ℝ)
    (i : Fin 3) (xi si : ℝ) : Convex ℝ (P.uftSmcFilippovControl sigma lam i xi si) := by
  let f : ℝ × ℝ → ℝ := fun p ↦ -((sigma i + lam i) * p.2 +
    (P.slidingRateMag xi * p.1 + P.reachingRateMag si * p.2) / (p.1 + P.mu i))
  have himg : P.uftSmcFilippovControl sigma lam i xi si =
      f '' ((ODE.setValuedSgn xi) ×ˢ (ODE.setValuedSgn si)) := by
    ext u; exact ⟨fun ⟨νx, hνx, νs, hνs, h⟩ ↦ ⟨(νx, νs), ⟨hνx, hνs⟩, h.symm⟩,
      fun ⟨⟨νx, νs⟩, ⟨hνx, hνs⟩, h⟩ ↦ ⟨νx, hνx, νs, hνs, h.symm⟩⟩
  rw [himg]; let S : Set (ℝ × ℝ) := (ODE.setValuedSgn xi) ×ˢ (ODE.setValuedSgn si)
  have hnum : ContinuousOn (fun p : ℝ × ℝ ↦ P.slidingRateMag xi * p.1 + P.reachingRateMag si * p.2)
      S := (continuousOn_const.mul continuousOn_fst).add (continuousOn_const.mul continuousOn_snd)
  exact convex_of_isPreconnected_real'
    (((isPreconnected_setValuedSgn' xi).prod (isPreconnected_setValuedSgn' si)).image f
      ((continuousOn_const.mul continuousOn_snd).add (hnum.div
        (continuousOn_fst.add continuousOn_const)
        fun p hp ↦ (P.add_mu_pos_of_mem_setValuedSgn i hp.1).ne')).neg)
/-- **Sliding-manifold disturbance compensation**: on `si = 0`, whenever `0 ≤ sigma i + lam i` and
`|dVal| ≤ sigma i + lam i`, `P.equivSlidingField i xi - dVal` belongs to
`P.uftSmcFilippovControl sigma lam i xi 0`. -/
theorem sub_mem_uftSmcFilippovControl_zero (P : UftSmcParams) (sigma lam : Fin 3 → ℝ)
    (i : Fin 3) (xi : ℝ) {dVal : ℝ} (hgain : 0 ≤ sigma i + lam i) (hd : |dVal| ≤ sigma i + lam i) :
    P.equivSlidingField i xi - dVal ∈ P.uftSmcFilippovControl sigma lam i xi 0 := by
  let den : ℝ := ODE.scalarSgn xi + P.mu i; have hden_pos : 0 < den := P.scalarSgn_add_mu_pos i xi
  let K : ℝ := (sigma i + lam i) + P.gamma6 / den
  have hK_gt : sigma i + lam i < K := by dsimp [K]; linarith [div_pos P.gamma6_pos hden_pos]
  have hK_pos : 0 < K := hgain.trans_lt hK_gt
  have hνs_mem : dVal / K ∈ ODE.setValuedSgn 0 := by
    rw [ODE.setValuedSgn_zero, mem_Icc, ← abs_le, abs_div, abs_of_pos hK_pos, div_le_one hK_pos]
    exact hd.trans hK_gt.le
  refine ⟨ODE.scalarSgn xi, ODE.scalarSgn_mem_setValuedSgn xi, dVal / K, hνs_mem, ?_⟩
  rw [P.reachingRateMag_zero, P.equivSlidingField_def, P.slidingIntegrand_def]
  calc -(P.slidingRateMag xi * ODE.scalarSgn xi) / den - dVal
      = -(P.slidingRateMag xi * ODE.scalarSgn xi) / den -
          ((sigma i + lam i) + P.gamma6 / den) * (dVal / K) := by
          rw [mul_div_cancel₀ dVal hK_pos.ne']
    _ = -((sigma i + lam i) * (dVal / K) +
          (P.slidingRateMag xi * ODE.scalarSgn xi + P.gamma6 * (dVal / K)) / den) := by ring

end UftSmcParams

/-- $\ell^1$ sliding-surface Lyapunov candidate $V_2(s) = \sum_{i = 1}^3 |s_i|$. -/
noncomputable def slidingLyapunovV2 (s : Fin 3 → ℝ) : ℝ := ∑ i : Fin 3, |s i|
/-- Definitional formula for `slidingLyapunovV2`. -/
theorem slidingLyapunovV2_def (s : Fin 3 → ℝ) : slidingLyapunovV2 s = ∑ i : Fin 3, |s i| := by rfl
/-- `slidingLyapunovV2` vanishes at `0`. -/
@[simp, grind =]
theorem slidingLyapunovV2_zero : slidingLyapunovV2 0 = 0 := by simp [slidingLyapunovV2_def]
/-- `slidingLyapunovV2` is nonnegative everywhere. -/
theorem slidingLyapunovV2_nonneg (s : Fin 3 → ℝ) : 0 ≤ slidingLyapunovV2 s :=
  Finset.sum_nonneg fun i _ ↦ abs_nonneg (s i)
/-- Coordinate bound `|s i| ≤ slidingLyapunovV2 s`. -/
theorem abs_apply_le_slidingLyapunovV2 (s : Fin 3 → ℝ) (i : Fin 3) :
    |s i| ≤ slidingLyapunovV2 s :=
  Finset.single_le_sum (fun j _ ↦ abs_nonneg (s j)) (Finset.mem_univ i)
/-- Positive definiteness: `slidingLyapunovV2 s = 0` if and only if `s = 0`. -/
@[simp, grind =]
theorem slidingLyapunovV2_eq_zero_iff (s : Fin 3 → ℝ) : slidingLyapunovV2 s = 0 ↔ s = 0 := by
  rw [slidingLyapunovV2_def, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ abs_nonneg (s i)]
  exact ⟨fun h ↦ funext fun i ↦ abs_eq_zero.mp (h i (Finset.mem_univ i)), by rintro rfl _ _; simp⟩
/-- Strict positivity characterization `0 < slidingLyapunovV2 s ↔ s ≠ 0`. -/
theorem slidingLyapunovV2_pos_iff (s : Fin 3 → ℝ) : 0 < slidingLyapunovV2 s ↔ s ≠ 0 := by
  rw [lt_iff_le_and_ne]
  exact ⟨fun ⟨_, hne⟩ h0 ↦ hne (h0 ▸ slidingLyapunovV2_zero).symm,
    fun hne ↦ ⟨slidingLyapunovV2_nonneg s,
      fun h0 ↦ hne ((slidingLyapunovV2_eq_zero_iff s).mp h0.symm)⟩⟩
/-- If every `s i` is absolutely continuous on `[a, b]` (`a ≤ b`), so is `slidingLyapunovV2`. -/
theorem isAbsolutelyContinuousOn_slidingLyapunovV2 {s : Fin 3 → ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hs : ∀ i, ODE.IsAbsolutelyContinuousOn (s i) a b) :
    ODE.IsAbsolutelyContinuousOn (fun t ↦ slidingLyapunovV2 (fun i ↦ s i t)) a b := by
  rw [show (fun t ↦ slidingLyapunovV2 (fun i ↦ s i t)) =
    fun t ↦ (|s 0 t| + |s 1 t|) + |s 2 t| from funext fun _ ↦ by
      simp [slidingLyapunovV2_def, Fin.sum_univ_three, add_assoc]]
  exact ODE.isAbsolutelyContinuousOn_add
    (ODE.isAbsolutelyContinuousOn_add (isAbsolutelyContinuousOn_abs hab (hs 0))
      (isAbsolutelyContinuousOn_abs hab (hs 1))) (isAbsolutelyContinuousOn_abs hab (hs 2))

/-! ## 2. Zero-State Crossing Dominance and Closed-Loop Finite-Time Stabilization -/

namespace UftSmcParams

/-- **Zero-state crossing lemma**: under the gain dominance condition `P.gamma3 ≤ P.gamma6`, at
`xi = 0` and any nonzero sliding state `si ≠ 0`, every Filippov control selection
`u ∈ P.uftSmcFilippovControl sigma lam i 0 si` strictly dominates any matched perturbation `dVal`
with `|dVal| ≤ sigma i + lam i` in the direction `-ODE.scalarSgn si`:
`ODE.scalarSgn si * (dVal + u) < 0` (in particular `dVal + u ≠ 0`). -/
theorem scalarSgn_mul_add_lt_zero_of_mem_uftSmcFilippovControl (P : UftSmcParams)
    (hγ : P.gamma3 ≤ P.gamma6) {sigma lam : Fin 3 → ℝ} {i : Fin 3} {si dVal u : ℝ}
    (hsi : si ≠ 0) (hd : |dVal| ≤ sigma i + lam i)
    (hu : u ∈ P.uftSmcFilippovControl sigma lam i 0 si) :
    ODE.scalarSgn si * (dVal + u) < 0 := by
  obtain ⟨νx, hνx, νs, hνs, rfl⟩ := hu
  have hνs_eq : νs = ODE.scalarSgn si := by
    rcases lt_or_gt_of_ne hsi with h | h
    · rw [ODE.setValuedSgn_of_neg h, Set.mem_singleton_iff] at hνs; rw [hνs, ODE.scalarSgn_of_neg h]
    · rw [ODE.setValuedSgn_of_pos h, Set.mem_singleton_iff] at hνs; rw [hνs, ODE.scalarSgn_of_pos h]
  subst hνs_eq; have hsq := scalarSgn_mul_self_of_ne_zero hsi
  have hprod_ge : -1 ≤ ODE.scalarSgn si * νx := (abs_le.mp <| by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _)
      (ODE.mem_setValuedSgn_iff.mp hνx).1).trans (ODE.abs_scalarSgn_le_one si)).1
  have hnum_pos : 0 < P.gamma3 * (ODE.scalarSgn si * νx) + P.reachingRateMag si := by
    nlinarith [P.gamma3_pos, P.gamma6_lt_reachingRateMag_of_ne_zero hsi]
  have hdiv_pos := div_pos hnum_pos (P.add_mu_pos_of_mem_setValuedSgn i hνx)
  have hd_prod : ODE.scalarSgn si * dVal ≤ sigma i + lam i := (le_abs_self _).trans <| by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ODE.abs_scalarSgn_le_one si)).trans hd
  rw [P.slidingRateMag_zero]
  have hrew : ODE.scalarSgn si * (dVal + -((sigma i + lam i) * ODE.scalarSgn si +
      (P.gamma3 * νx + P.reachingRateMag si * ODE.scalarSgn si) / (νx + P.mu i))) =
      (ODE.scalarSgn si * dVal - (sigma i + lam i) * (ODE.scalarSgn si * ODE.scalarSgn si)) -
        (P.gamma3 * (ODE.scalarSgn si * νx) +
          P.reachingRateMag si * (ODE.scalarSgn si * ODE.scalarSgn si)) / (νx + P.mu i) := by ring
  rw [hrew, hsq, mul_one, mul_one]; linarith

/-- **Zero-state crossing lemma (single-valued UFT-SMC control)**: for the single-valued controller
`P.uftSmcControl` (where `ODE.scalarSgn 0 = 0`), at `xi = 0` and any `si ≠ 0`,
`ODE.scalarSgn si * (dVal + P.uftSmcControl sigma lam i 0 si) < 0` unconditionally whenever
`|dVal| ≤ sigma i + lam i` (without requiring `P.gamma3 ≤ P.gamma6`). -/
theorem scalarSgn_mul_add_uftSmcControl_zero_lt_zero (P : UftSmcParams)
    {sigma lam : Fin 3 → ℝ} {i : Fin 3} {si dVal : ℝ}
    (hsi : si ≠ 0) (hd : |dVal| ≤ sigma i + lam i) :
    ODE.scalarSgn si * (dVal + P.uftSmcControl sigma lam i 0 si) < 0 := by
  have hsq := scalarSgn_mul_self_of_ne_zero hsi
  have hdiv_pos := div_pos (P.reachingRateMag_pos si) (P.mu_pos i)
  have hd_prod : ODE.scalarSgn si * dVal ≤ sigma i + lam i := (le_abs_self _).trans <| by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ODE.abs_scalarSgn_le_one si)).trans hd
  rw [P.uftSmcControl_def, ODE.scalarSgn_zero, mul_zero, zero_add, zero_add]
  have hrew : ODE.scalarSgn si * (dVal + -((sigma i + lam i) * ODE.scalarSgn si +
      (P.reachingRateMag si * ODE.scalarSgn si) / P.mu i)) =
      (ODE.scalarSgn si * dVal - (sigma i + lam i) * (ODE.scalarSgn si * ODE.scalarSgn si)) -
        (P.reachingRateMag si * (ODE.scalarSgn si * ODE.scalarSgn si)) / P.mu i := by ring
  rw [hrew, hsq, mul_one, mul_one]; linarith

private theorem ae_hasDerivAt_abs_surfaceAux_le (P : UftSmcParams)
    {sigma lam : Fin 3 → ℝ} {i : Fin 3} {xi zi cx cs : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hcx0 : ∀ y, cx y = 0 ↔ y = 0) (hcs0 : ∀ y, cs y = 0 ↔ y = 0)
    (hcxsgn : ∀ y, ODE.scalarSgn (cx y) = ODE.scalarSgn y)
    (hcssgn : ∀ y, ODE.scalarSgn (cs y) = ODE.scalarSgn y)
    (hxi_ac : ODE.IsAbsolutelyContinuousOn xi 0 T) (hzi_ac : ODE.IsAbsolutelyContinuousOn zi 0 T)
    (hinc : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), let si := |xi t| + P.mu i * xi t + zi t
      (∃ dVal u : ℝ, |dVal| ≤ sigma i + lam i ∧
        u ∈ P.uftSmcFilippovControl sigma lam i (cx (xi t)) (cs si) ∧ deriv xi t = dVal + u ∧
        (xi t = 0 → cs si ≠ 0 → dVal + u ≠ 0)) ∧
      (xi t ≠ 0 → deriv zi t = P.slidingRateMag (cx (xi t)) * ODE.scalarSgn (xi t))) :
    let sAux : ℝ → ℝ := fun τ ↦ |xi τ| + P.mu i * xi τ + zi τ
    ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      HasDerivAt (fun τ ↦ |sAux τ|) (ODE.scalarSgn (sAux t) * deriv sAux t) t ∧
      (sAux t ≠ 0 → ODE.scalarSgn (sAux t) * deriv sAux t ≤ -P.reachingRateMag (cs (sAux t))) ∧
      ODE.scalarSgn (sAux t) * deriv sAux t ≤ -P.gamma4 * |cs (sAux t)| ^ P.beta := by
  intro sAux
  have hs_ac : ODE.IsAbsolutelyContinuousOn sAux 0 T := ODE.isAbsolutelyContinuousOn_add
    (ODE.isAbsolutelyContinuousOn_add (isAbsolutelyContinuousOn_abs hT.le hxi_ac)
      (ODE.isAbsolutelyContinuousOn_smul (P.mu i) hxi_ac)) hzi_ac
  filter_upwards [hxi_ac.ae_hasDerivAt_deriv hT.le, hzi_ac.ae_hasDerivAt_deriv hT.le,
    ae_deriv_abs_eq_scalarSgn_mul hT.le hxi_ac, ae_deriv_abs_eq_scalarSgn_mul hT.le hs_ac, hinc]
    with t hdx_at hdz_at ⟨hx_zero, hd_abs_x, _⟩ ⟨_, hd_abs_s, _⟩
      ⟨⟨dVal, u, hd, hu, hdx, hcross⟩, hdz_ne⟩
  have hds : deriv sAux t = (ODE.scalarSgn (xi t) + P.mu i) * deriv xi t + deriv zi t :=
    (((hd_abs_x.add (hdx_at.const_mul (P.mu i))).add hdz_at).congr_deriv (by ring)).deriv
  have hmain : sAux t ≠ 0 →
      ODE.scalarSgn (sAux t) * deriv sAux t ≤ -P.reachingRateMag (cs (sAux t)) := fun hsi_ne ↦ by
    have hcs_ne : cs (sAux t) ≠ 0 := (hcs0 _).not.mpr hsi_ne
    have hxi_ne : xi t ≠ 0 := fun hxi0 ↦ by
      rw [(hx_zero hxi0).1] at hdx
      exact absurd hdx.symm (hcross hxi0 hcs_ne)
    have hu_eq : u = P.uftSmcControl sigma lam i (cx (xi t)) (cs (sAux t)) := by
      rwa [P.uftSmcFilippovControl_of_ne_zero sigma lam i ((hcx0 _).not.mpr hxi_ne) hcs_ne,
        Set.mem_singleton_iff] at hu
    have hden_pos : 0 < ODE.scalarSgn (xi t) + P.mu i := P.scalarSgn_add_mu_pos i (xi t)
    have hds_eq : deriv sAux t = (ODE.scalarSgn (xi t) + P.mu i) *
        (dVal - (sigma i + lam i) * ODE.scalarSgn (sAux t)) -
        P.reachingRateMag (cs (sAux t)) * ODE.scalarSgn (sAux t) := by
      rw [hds, hdx, hu_eq, P.uftSmcControl_def, hcxsgn, hcssgn, hdz_ne hxi_ne]
      field_simp [hden_pos.ne']; ring
    have hsq := scalarSgn_mul_self_of_ne_zero hsi_ne
    have hd_prod : ODE.scalarSgn (sAux t) * dVal ≤ sigma i + lam i := (le_abs_self _).trans <| by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (ODE.abs_scalarSgn_le_one _)).trans hd
    rw [show ODE.scalarSgn (sAux t) * deriv sAux t =
      (ODE.scalarSgn (xi t) + P.mu i) * (ODE.scalarSgn (sAux t) * dVal - (sigma i + lam i)) -
        P.reachingRateMag (cs (sAux t)) by
      rw [hds_eq]; linear_combination
        -((ODE.scalarSgn (xi t) + P.mu i) * (sigma i + lam i) + P.reachingRateMag (cs (sAux t))) *
          hsq]
    nlinarith
  refine ⟨hd_abs_s, hmain, ?_⟩; by_cases hsi0 : sAux t = 0
  · simp [hsi0, (hcs0 0).mpr rfl, Real.zero_rpow P.beta_pos.ne']
  · linarith [hmain hsi0, P.gamma4_mul_rpow_le_reachingRateMag (cs (sAux t))]

/-- Trajectory-level sliding-surface Lyapunov function $V_2(t) = \sum_{i = 1}^3 |s_i(t)|$. -/
noncomputable def slidingTrajectoryV2 (P : UftSmcParams)
    (x : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  slidingLyapunovV2 (fun i ↦ P.slidingSurface x i t)
/-- Definitional formula for `slidingTrajectoryV2`. -/
theorem slidingTrajectoryV2_def (P : UftSmcParams)
    (x : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    P.slidingTrajectoryV2 x t = slidingLyapunovV2 (fun i ↦ P.slidingSurface x i t) := by rfl
/-- First hitting instant `hittingTimeZero 0 (P.slidingTrajectoryV2 x)` of `{s = 0}`. -/
noncomputable def slidingReachingTime (P : UftSmcParams)
    (x : ℝ → EuclideanSpace ℝ (Fin 3)) : ℝ := hittingTimeZero 0 (P.slidingTrajectoryV2 x)
/-- Definitional formula for `slidingReachingTime`. -/
theorem slidingReachingTime_def (P : UftSmcParams) (x : ℝ → EuclideanSpace ℝ (Fin 3)) :
    P.slidingReachingTime x = hittingTimeZero 0 (P.slidingTrajectoryV2 x) := by rfl

end UftSmcParams

private theorem closed_loop_finite_time_zero_core (P : UftSmcParams)
    {sigma lam : Fin 3 → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx_ac : ∀ i, ∀ T > 0, ODE.IsAbsolutelyContinuousOn (fun τ ↦ x τ i) 0 T)
    (hinc : ∀ i, ∀ T > 0, ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), ∃ dVal u : ℝ,
      |dVal| ≤ sigma i + lam i ∧
        u ∈ P.uftSmcFilippovControl sigma lam i (x t i) (P.slidingSurface x i t) ∧
        deriv (fun τ ↦ x τ i) t = dVal + u ∧
        (x t i = 0 → P.slidingSurface x i t ≠ 0 → dVal + u ≠ 0)) :
    (∀ T > 0, ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), (∀ i, P.slidingSurface x i t ≠ 0) →
        deriv (P.slidingTrajectoryV2 x) t ≤
          -∑ i : Fin 3, P.reachingRateMag (P.slidingSurface x i t)) ∧
      (∀ T > 0, ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
        deriv (P.slidingTrajectoryV2 x) t ≤ -P.gamma4 * (P.slidingTrajectoryV2 x t) ^ P.beta) ∧
      {t : ℝ | 0 ≤ t ∧ ∀ i, P.slidingSurface x i t = 0}.Nonempty ∧ 0 ≤ P.slidingReachingTime x ∧
      P.slidingReachingTime x ≤
        (P.slidingTrajectoryV2 x 0) ^ (1 - P.beta) / (P.gamma4 * (1 - P.beta)) ∧
      (∀ i, ∀ t ≥ P.slidingReachingTime x, P.slidingSurface x i t = 0) ∧
      {t : ℝ | 0 ≤ t ∧ x t = 0}.Nonempty ∧
      (∀ t ≥ P.slidingReachingTime x +
          P.muBar * (stateLyapunovV1 (x (P.slidingReachingTime x))) ^ (1 - P.omega) /
            (P.gamma1 * (1 - P.omega)), x t = 0) := by
  let V2 : ℝ → ℝ := P.slidingTrajectoryV2 x; let ts : ℝ := P.slidingReachingTime x
  have hchan : ∀ i, ∀ T > 0, ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      HasDerivAt (fun τ ↦ |P.slidingSurface x i τ|)
        (ODE.scalarSgn (P.slidingSurface x i t) * deriv (P.slidingSurface x i) t) t ∧
      (P.slidingSurface x i t ≠ 0 →
        ODE.scalarSgn (P.slidingSurface x i t) * deriv (P.slidingSurface x i) t ≤
          -P.reachingRateMag (P.slidingSurface x i t)) ∧
      ODE.scalarSgn (P.slidingSurface x i t) * deriv (P.slidingSurface x i) t ≤
        -P.gamma4 * |P.slidingSurface x i t| ^ P.beta := fun i T hT ↦ by
    have hcont : ContinuousOn (fun τ ↦ x τ i) (Set.uIcc 0 T) := by
      rw [uIcc_of_le hT.le]; exact (hx_ac i T hT).continuousOn hT.le
    have hint := P.intervalIntegrable_slidingIntegrand_comp hcont
    let zi : ℝ → ℝ := fun τ ↦ ∫ r in (0 : ℝ)..τ, P.slidingIntegrand (x r i)
    have hsurf_eq : (fun τ ↦ |x τ i| + P.mu i * x τ i + zi τ) = P.slidingSurface x i :=
      funext fun _ ↦ (P.slidingSurface_def _ _ _).symm
    rw [← hsurf_eq]
    refine P.ae_hasDerivAt_abs_surfaceAux_le (sigma := sigma) (lam := lam) (i := i)
      (xi := fun τ ↦ x τ i) (zi := zi) (cx := id) (cs := id) hT (fun _ ↦ Iff.rfl)
      (fun _ ↦ Iff.rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (hx_ac i T hT)
      ⟨fun r ↦ P.slidingIntegrand (x r i), hint, fun _ _ ↦ by simp [zi]⟩ ?_
    filter_upwards [hinc i T hT, ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hint
      (γ := zi) (fun _ _ ↦ by simp [zi])] with t hinc_t hdz
    exact ⟨by dsimp only [id]; rwa [congr_fun hsurf_eq t],
      fun _ ↦ by rw [hdz.deriv, P.slidingIntegrand_def]; rfl⟩
  have hV2_ac : ∀ T > 0, ODE.IsAbsolutelyContinuousOn V2 0 T := fun T hT ↦
    isAbsolutelyContinuousOn_slidingLyapunovV2 hT.le fun i ↦
      P.isAbsolutelyContinuousOn_slidingSurface le_rfl hT.le (hx_ac i T hT)
  have hV2_both : ∀ T > 0, ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      ((∀ i, P.slidingSurface x i t ≠ 0) →
        deriv V2 t ≤ -∑ i : Fin 3, P.reachingRateMag (P.slidingSurface x i t)) ∧
      deriv V2 t ≤ -P.gamma4 * (V2 t) ^ P.beta := fun T hT ↦ by
    filter_upwards [hchan 0 T hT, hchan 1 T hT, hchan 2 T hT] with t ht0 ht1 ht2
    have hV2_eq : V2 = fun τ ↦
        (|P.slidingSurface x 0 τ| + |P.slidingSurface x 1 τ|) + |P.slidingSurface x 2 τ| :=
      funext fun _ ↦ by simp [V2, UftSmcParams.slidingTrajectoryV2_def, slidingLyapunovV2_def,
        Fin.sum_univ_three, add_assoc]
    have hd_sum : HasDerivAt V2 (∑ i : Fin 3,
        ODE.scalarSgn (P.slidingSurface x i t) * deriv (P.slidingSurface x i) t) t := by
      rw [hV2_eq, Fin.sum_univ_three]; exact ((ht0.1.add ht1.1).add ht2.1).congr_deriv (by ring)
    rw [hd_sum.deriv]; refine ⟨fun hall_ne ↦ ?_, ?_⟩
    · rw [Fin.sum_univ_three, Fin.sum_univ_three]
      linarith [ht0.2.1 (hall_ne 0), ht1.2.1 (hall_ne 1), ht2.2.1 (hall_ne 2)]
    · have hsum_le : ∑ i : Fin 3,
          ODE.scalarSgn (P.slidingSurface x i t) * deriv (P.slidingSurface x i) t ≤
          -P.gamma4 * ∑ i : Fin 3, |P.slidingSurface x i t| ^ P.beta := by
        rw [Fin.sum_univ_three, Fin.sum_univ_three]; linarith [ht0.2.2, ht1.2.2, ht2.2.2]
      have hrpow_sub : (V2 t) ^ P.beta ≤ ∑ i : Fin 3, |P.slidingSurface x i t| ^ P.beta :=
        rpow_sum_le_sum_rpow (fun i ↦ abs_nonneg (P.slidingSurface x i t))
          P.beta_pos P.beta_lt_one.le
      linarith [mul_le_mul_of_nonpos_left hrpow_sub (neg_nonpos.mpr P.gamma4_pos.le)]
  obtain ⟨_, _, ⟨τs, hτs_ge, hτs_V2⟩, hts_ge, hts_le_raw, _, hV2_stay, _⟩ :=
    finite_time_zero_of_ac_deriv_le (V := V2) P.gamma4_pos P.beta_pos P.beta_lt_one
      (fun t _ ↦ slidingLyapunovV2_nonneg _) hV2_ac
      (fun T hT ↦ (hV2_both T hT).mono fun _ h _ ↦ h.2)
  have hsurf_zero : ∀ i, ∀ t ≥ ts, P.slidingSurface x i t = 0 := fun i t ht ↦
    congr_fun ((slidingLyapunovV2_eq_zero_iff _).mp (hV2_stay t ht)) i
  obtain ⟨_, ⟨τx, hτx_ge, hτx0⟩, _, _, _, hx_stay⟩ :=
    P.finite_time_origin_of_slidingSurface_eq_zero hts_ge hx_ac hsurf_zero
  exact ⟨fun T hT ↦ (hV2_both T hT).mono fun _ h ↦ h.1,
    fun T hT ↦ (hV2_both T hT).mono fun _ h ↦ h.2,
    ⟨τs, hτs_ge, fun i ↦ congr_fun ((slidingLyapunovV2_eq_zero_iff _).mp hτs_V2) i⟩,
    hts_ge, by simpa [ts, UftSmcParams.slidingReachingTime_def, finiteTimeSettlingBound_def] using
      hts_le_raw, hsurf_zero, ⟨τx, hts_ge.trans hτx_ge, hτx0⟩, hx_stay⟩

/-- **Closed-loop finite-time stabilization of the uncertain Chua circuit (Filippov mismatch
form)**: if `P.gamma3 ≤ P.gamma6`, `|c.chuaDrift (x t) i| + |eta i t| ≤ sigma i`,
`|deltaU i t| ≤ lam i`, and `x` solves the closed-loop Filippov differential inclusion on `[0, ∞)`,
then `{s = 0}` is reached at `P.slidingReachingTime x` and `x t` reaches `0` in finite time. -/
theorem closed_loop_chua_finite_time_zero (c : ChuaCircuit) (P : UftSmcParams)
    (hγ : P.gamma3 ≤ P.gamma6) {sigma lam : Fin 3 → ℝ} {eta deltaU : Fin 3 → ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsys_bdd : ∀ i, ∀ t ≥ 0, |c.chuaDrift (x t) i| + |eta i t| ≤ sigma i)
    (hsat_bdd : ∀ i, ∀ t ≥ 0, |deltaU i t| ≤ lam i)
    (hx_ac : ∀ i, ∀ T > 0, ODE.IsAbsolutelyContinuousOn (fun τ ↦ x τ i) 0 T)
    (hx_inc : ∀ i, ∀ T > 0, ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      deriv (fun τ ↦ x τ i) t ∈
        {v | ∃ u ∈ P.uftSmcFilippovControl sigma lam i (x t i) (P.slidingSurface x i t),
          v = c.chuaDrift (x t) i + eta i t + u + deltaU i t}) :
    (∀ T > 0, ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
        (∀ i, P.slidingSurface x i t ≠ 0) →
          deriv (P.slidingTrajectoryV2 x) t ≤
            -∑ i : Fin 3, P.reachingRateMag (P.slidingSurface x i t)) ∧
      (∀ T > 0, ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
        deriv (P.slidingTrajectoryV2 x) t ≤ -P.gamma4 * (P.slidingTrajectoryV2 x t) ^ P.beta) ∧
      {t : ℝ | 0 ≤ t ∧ ∀ i, P.slidingSurface x i t = 0}.Nonempty ∧ 0 ≤ P.slidingReachingTime x ∧
      P.slidingReachingTime x ≤
        (P.slidingTrajectoryV2 x 0) ^ (1 - P.beta) / (P.gamma4 * (1 - P.beta)) ∧
      (∀ i, ∀ t ≥ P.slidingReachingTime x, P.slidingSurface x i t = 0) ∧
      {t : ℝ | 0 ≤ t ∧ x t = 0}.Nonempty ∧
      (∀ t ≥ P.slidingReachingTime x +
          P.muBar * (stateLyapunovV1 (x (P.slidingReachingTime x))) ^ (1 - P.omega) /
            (P.gamma1 * (1 - P.omega)), x t = 0) := by
  refine closed_loop_finite_time_zero_core (sigma := sigma) (lam := lam) P hx_ac fun i T hT ↦ ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, hx_inc i T hT] with t ht ⟨u, hu, hv⟩
  have hd : |c.chuaDrift (x t) i + eta i t + deltaU i t| ≤ sigma i + lam i :=
    (abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (hsys_bdd i t ht.1)) (hsat_bdd i t ht.1))
  refine ⟨c.chuaDrift (x t) i + eta i t + deltaU i t, u, hd, hu, by linarith,
    fun hxi0 hsi_ne hsum0 ↦ ?_⟩
  rw [hxi0] at hu
  have hlt := P.scalarSgn_mul_add_lt_zero_of_mem_uftSmcFilippovControl hγ hsi_ne hd hu
  rw [hsum0, mul_zero] at hlt; exact lt_irrefl 0 hlt

/-- **Closed-loop finite-time stabilization of the saturated-input Chua circuit**: directly for the
saturated actuator plant `v = c.chuaDrift (x t) i + eta i t + satSignal (uL i) (uR i) u`, both the
sliding variables and circuit state converge to zero in finite time under `P.gamma3 ≤ P.gamma6`. -/
theorem closed_loop_saturated_chua_finite_time_zero (c : ChuaCircuit) (P : UftSmcParams)
    (hγ : P.gamma3 ≤ P.gamma6) {sigma lam uL uR : Fin 3 → ℝ} {eta : Fin 3 → ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsys_bdd : ∀ i, ∀ t ≥ 0, |c.chuaDrift (x t) i| + |eta i t| ≤ sigma i)
    (hsat_bdd : ∀ i, ∀ t ≥ 0,
      ∀ u ∈ P.uftSmcFilippovControl sigma lam i (x t i) (P.slidingSurface x i t),
        |satMismatch (uL i) (uR i) u| ≤ lam i)
    (hx_ac : ∀ i, ∀ T > 0, ODE.IsAbsolutelyContinuousOn (fun τ ↦ x τ i) 0 T)
    (hx_inc : ∀ i, ∀ T > 0, ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      deriv (fun τ ↦ x τ i) t ∈
        {v | ∃ u ∈ P.uftSmcFilippovControl sigma lam i (x t i) (P.slidingSurface x i t),
          v = c.chuaDrift (x t) i + eta i t + satSignal (uL i) (uR i) u}) :
    (∀ T > 0, ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
        (∀ i, P.slidingSurface x i t ≠ 0) →
          deriv (P.slidingTrajectoryV2 x) t ≤
            -∑ i : Fin 3, P.reachingRateMag (P.slidingSurface x i t)) ∧
      (∀ T > 0, ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
        deriv (P.slidingTrajectoryV2 x) t ≤ -P.gamma4 * (P.slidingTrajectoryV2 x t) ^ P.beta) ∧
      {t : ℝ | 0 ≤ t ∧ ∀ i, P.slidingSurface x i t = 0}.Nonempty ∧ 0 ≤ P.slidingReachingTime x ∧
      P.slidingReachingTime x ≤
        (P.slidingTrajectoryV2 x 0) ^ (1 - P.beta) / (P.gamma4 * (1 - P.beta)) ∧
      (∀ i, ∀ t ≥ P.slidingReachingTime x, P.slidingSurface x i t = 0) ∧
      {t : ℝ | 0 ≤ t ∧ x t = 0}.Nonempty ∧
      (∀ t ≥ P.slidingReachingTime x +
          P.muBar * (stateLyapunovV1 (x (P.slidingReachingTime x))) ^ (1 - P.omega) /
            (P.gamma1 * (1 - P.omega)), x t = 0) := by
  refine closed_loop_finite_time_zero_core (sigma := sigma) (lam := lam) P hx_ac fun i T hT ↦ ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, hx_inc i T hT] with t ht ⟨u, hu, hv⟩
  rw [satSignal_eq_add_satMismatch] at hv
  have hd : |c.chuaDrift (x t) i + eta i t + satMismatch (uL i) (uR i) u| ≤ sigma i + lam i :=
    (abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (hsys_bdd i t ht.1)) (hsat_bdd i t ht.1 u hu))
  refine ⟨c.chuaDrift (x t) i + eta i t + satMismatch (uL i) (uR i) u, u, hd, hu, by linarith,
    fun hxi0 hsi_ne hsum0 ↦ ?_⟩
  rw [hxi0] at hu
  have hlt := P.scalarSgn_mul_add_lt_zero_of_mem_uftSmcFilippovControl hγ hsi_ne hd hu
  rw [hsum0, mul_zero] at hlt; exact lt_irrefl 0 hlt

/-- **Single-valued ODE closed-loop finite-time stabilization**: any locally absolutely continuous
solution of the single-valued closed-loop ODE with `P.uftSmcControl` converges unconditionally
(without requiring `P.gamma3 ≤ P.gamma6`) to `{s = 0}` and `0` in finite time. -/
theorem closed_loop_chua_finite_time_zero_of_ode (c : ChuaCircuit) (P : UftSmcParams)
    {sigma lam : Fin 3 → ℝ} {eta deltaU : Fin 3 → ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsys_bdd : ∀ i, ∀ t ≥ 0, |c.chuaDrift (x t) i| + |eta i t| ≤ sigma i)
    (hsat_bdd : ∀ i, ∀ t ≥ 0, |deltaU i t| ≤ lam i)
    (hx_ac : ∀ i, ∀ T > 0, ODE.IsAbsolutelyContinuousOn (fun τ ↦ x τ i) 0 T)
    (hx_ode : ∀ i, ∀ T > 0, ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      deriv (fun τ ↦ x τ i) t = c.chuaDrift (x t) i + eta i t +
        P.uftSmcControl sigma lam i (x t i) (P.slidingSurface x i t) + deltaU i t) :
    (∀ T > 0, ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
        (∀ i, P.slidingSurface x i t ≠ 0) →
          deriv (P.slidingTrajectoryV2 x) t ≤
            -∑ i : Fin 3, P.reachingRateMag (P.slidingSurface x i t)) ∧
      (∀ T > 0, ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
        deriv (P.slidingTrajectoryV2 x) t ≤ -P.gamma4 * (P.slidingTrajectoryV2 x t) ^ P.beta) ∧
      {t : ℝ | 0 ≤ t ∧ ∀ i, P.slidingSurface x i t = 0}.Nonempty ∧ 0 ≤ P.slidingReachingTime x ∧
      P.slidingReachingTime x ≤
        (P.slidingTrajectoryV2 x 0) ^ (1 - P.beta) / (P.gamma4 * (1 - P.beta)) ∧
      (∀ i, ∀ t ≥ P.slidingReachingTime x, P.slidingSurface x i t = 0) ∧
      {t : ℝ | 0 ≤ t ∧ x t = 0}.Nonempty ∧
      (∀ t ≥ P.slidingReachingTime x +
          P.muBar * (stateLyapunovV1 (x (P.slidingReachingTime x))) ^ (1 - P.omega) /
            (P.gamma1 * (1 - P.omega)), x t = 0) := by
  refine closed_loop_finite_time_zero_core (sigma := sigma) (lam := lam) P hx_ac fun i T hT ↦ ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, hx_ode i T hT] with t ht hv
  have hd : |c.chuaDrift (x t) i + eta i t + deltaU i t| ≤ sigma i + lam i :=
    (abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (hsys_bdd i t ht.1)) (hsat_bdd i t ht.1))
  refine ⟨c.chuaDrift (x t) i + eta i t + deltaU i t,
    P.uftSmcControl sigma lam i (x t i) (P.slidingSurface x i t), hd,
    P.uftSmcControl_mem_uftSmcFilippovControl sigma lam i _ _, by linarith,
    fun hxi0 hsi_ne hsum0 ↦ ?_⟩
  rw [hxi0] at hsum0
  have hlt := P.scalarSgn_mul_add_uftSmcControl_zero_lt_zero hsi_ne hd
  rw [hsum0, mul_zero] at hlt; exact lt_irrefl 0 hlt

/-- **Single-valued saturated closed-loop finite-time stabilization**: any locally absolutely
continuous solution of the single-valued closed-loop ODE with saturated actuator input
`satSignal (uL i) (uR i) (P.uftSmcControl ...)` converges unconditionally (without requiring
`P.gamma3 ≤ P.gamma6`) to `{s = 0}` and `0` in finite time whenever `|satMismatch ...| ≤ lam i`.
-/
theorem closed_loop_saturated_chua_finite_time_zero_of_ode (c : ChuaCircuit) (P : UftSmcParams)
    {sigma lam uL uR : Fin 3 → ℝ} {eta : Fin 3 → ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsys_bdd : ∀ i, ∀ t ≥ 0, |c.chuaDrift (x t) i| + |eta i t| ≤ sigma i)
    (hsat_bdd : ∀ i, ∀ t ≥ 0,
      |satMismatch (uL i) (uR i)
        (P.uftSmcControl sigma lam i (x t i) (P.slidingSurface x i t))| ≤ lam i)
    (hx_ac : ∀ i, ∀ T > 0, ODE.IsAbsolutelyContinuousOn (fun τ ↦ x τ i) 0 T)
    (hx_ode : ∀ i, ∀ T > 0, ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      deriv (fun τ ↦ x τ i) t = c.chuaDrift (x t) i + eta i t +
        satSignal (uL i) (uR i) (P.uftSmcControl sigma lam i (x t i) (P.slidingSurface x i t))) :
    (∀ T > 0, ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
        (∀ i, P.slidingSurface x i t ≠ 0) →
          deriv (P.slidingTrajectoryV2 x) t ≤
            -∑ i : Fin 3, P.reachingRateMag (P.slidingSurface x i t)) ∧
      (∀ T > 0, ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
        deriv (P.slidingTrajectoryV2 x) t ≤ -P.gamma4 * (P.slidingTrajectoryV2 x t) ^ P.beta) ∧
      {t : ℝ | 0 ≤ t ∧ ∀ i, P.slidingSurface x i t = 0}.Nonempty ∧ 0 ≤ P.slidingReachingTime x ∧
      P.slidingReachingTime x ≤
        (P.slidingTrajectoryV2 x 0) ^ (1 - P.beta) / (P.gamma4 * (1 - P.beta)) ∧
      (∀ i, ∀ t ≥ P.slidingReachingTime x, P.slidingSurface x i t = 0) ∧
      {t : ℝ | 0 ≤ t ∧ x t = 0}.Nonempty ∧
      (∀ t ≥ P.slidingReachingTime x +
          P.muBar * (stateLyapunovV1 (x (P.slidingReachingTime x))) ^ (1 - P.omega) /
            (P.gamma1 * (1 - P.omega)), x t = 0) :=
  closed_loop_chua_finite_time_zero_of_ode c P hsys_bdd hsat_bdd hx_ac fun i T hT ↦
    (hx_ode i T hT).mono fun _ ht ↦ by rw [satSignal_eq_add_satMismatch] at ht; linarith

/-! ## 3. Global Closed-Loop Trajectory Existence and Benchmark Instantiation -/

private def symmClamp (R y : ℝ) : ℝ := max (-R) (min y R)
private theorem continuous_symmClamp (R : ℝ) : Continuous (symmClamp R) :=
  continuous_const.max (continuous_id.min continuous_const)
private theorem abs_symmClamp_le {R : ℝ} (hR : 0 ≤ R) (y : ℝ) : |symmClamp R y| ≤ R :=
  abs_le.mpr ⟨le_max_left (-R) (min y R), max_le (by linarith) (min_le_right y R)⟩
private theorem symmClamp_eq_self {R y : ℝ} (hy : |y| ≤ R) : symmClamp R y = y := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hy; simp [symmClamp, min_eq_left hhi, max_eq_right hlo]
private theorem symmClamp_pos_iff {R y : ℝ} (hR : 0 < R) : 0 < symmClamp R y ↔ 0 < y := by
  dsimp [symmClamp]; refine ⟨fun h ↦ ?_, fun hy ↦ (lt_min hy hR).trans_le (le_max_right _ _)⟩
  rcases max_cases (-R) (min y R) with ⟨heq, _⟩ | ⟨heq, _⟩
  · linarith
  · rw [heq] at h; exact (lt_min_iff.mp h).1
private theorem symmClamp_neg_iff {R y : ℝ} (hR : 0 < R) : symmClamp R y < 0 ↔ y < 0 := by
  dsimp [symmClamp]; refine ⟨fun h ↦ ?_, fun hy ↦ max_lt (by linarith) (min_lt_of_left_lt hy)⟩
  have hmin : min y R < 0 := (le_max_right (-R) (min y R)).trans_lt h
  rcases min_cases y R with ⟨heq, _⟩ | ⟨heq, _⟩ <;> linarith
private theorem scalarSgn_symmClamp {R y : ℝ} (hR : 0 < R) :
    ODE.scalarSgn (symmClamp R y) = ODE.scalarSgn y := by
  simp only [ODE.scalarSgn_def, symmClamp_pos_iff hR, symmClamp_neg_iff hR]
private theorem setValuedSgn_symmClamp {R y : ℝ} (hR : 0 < R) :
    ODE.setValuedSgn (symmClamp R y) = ODE.setValuedSgn y := by
  simp only [ODE.setValuedSgn_def, symmClamp_pos_iff hR, symmClamp_neg_iff hR]
private theorem symmClamp_eq_zero_iff {R y : ℝ} (hR : 0 < R) : symmClamp R y = 0 ↔ y = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hy ↦ by subst hy; exact symmClamp_eq_self (by simpa using hR.le)⟩
  rcases lt_trichotomy y 0 with h | rfl | h
  · exact absurd h0 ((symmClamp_neg_iff hR).mpr h).ne
  · rfl
  · exact absurd h0 ((symmClamp_pos_iff hR).mpr h).ne'
private theorem isAbsolutelyContinuousOn_proj_fin6 {w : ℝ → EuclideanSpace ℝ (Fin 6)} {T : ℝ}
    (hT : 0 ≤ T) (hw : ODE.IsAbsolutelyContinuousOn w 0 T) (k : Fin 6) :
    ODE.IsAbsolutelyContinuousOn (fun t ↦ w t k) 0 T ∧
      ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), deriv (fun τ ↦ w τ k) t = deriv w t k := by
  obtain ⟨v, hv, hrep⟩ := hw; let L : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ := EuclideanSpace.proj k
  refine ⟨⟨fun t ↦ v t k, ⟨L.integrable_comp hv.1, L.integrable_comp hv.2⟩, fun t ht ↦ ?_⟩, ?_⟩
  · have h1 : w t k = w 0 k + L (∫ s in (0 : ℝ)..t, v s) := congrArg L (hrep t ht)
    have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 T := by
      rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Set.Icc_subset_Icc_right ht.2
    rwa [← L.intervalIntegral_comp_comm (hv.mono_set hsub)] at h1
  · filter_upwards [ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT hv hrep] with t hdt
    have hdk : HasDerivAt (fun τ ↦ w τ k) (v t k) t := L.hasFDerivAt.comp_hasDerivAt t hdt
    rw [hdk.deriv, hdt.deriv]

/-- **Global closed-loop Filippov trajectory existence for the saturated Chua circuit**: for every
`c : ChuaCircuit`, `P : UftSmcParams` satisfying `P.gamma3 ≤ P.gamma6`, and initial state `x0`,
there exist positive uncertainty and saturation-mismatch bounds `xiBdd kBdd sigma lam`,
saturation rails `uL i < 0 < uR i`, and a global locally absolutely continuous trajectory `x`
starting at `x 0 = x0` solving the saturated closed-loop Filippov inclusion (`eta = 0`) and
reaching `{s = 0}` and `0` in finite time. -/
theorem exists_saturated_closed_loop_chua_trajectory (c : ChuaCircuit) (P : UftSmcParams)
    (hγ : P.gamma3 ≤ P.gamma6) (x0 : EuclideanSpace ℝ (Fin 3)) :
    ∃ (xiBdd kBdd sigma lam uL uR : Fin 3 → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 3)),
      (∀ i, 0 < xiBdd i) ∧ (∀ i, 0 < kBdd i) ∧ (∀ i, 0 < sigma i) ∧ (∀ i, 0 < lam i) ∧
      (∀ i, uL i < 0) ∧ (∀ i, 0 < uR i) ∧ x 0 = x0 ∧
      (∀ T > 0, ODE.IsAbsolutelyContinuousOn x 0 T) ∧
      (∀ i, ∀ T > 0, ODE.IsAbsolutelyContinuousOn (fun τ ↦ x τ i) 0 T) ∧
      (∀ i, ∀ t ≥ 0, |c.chuaDrift (x t) i| ≤ xiBdd i) ∧
      (∀ i, ∀ t ≥ 0, |c.chuaDrift (x t) i| ≤ sigma i) ∧
      (∀ i, ∀ t ≥ 0, ∀ u ∈ P.uftSmcFilippovControl sigma lam i (x t i) (P.slidingSurface x i t),
        |satMismatch (uL i) (uR i) u| ≤ lam i) ∧
      (∀ i, ∀ T > 0, ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
        deriv (fun τ ↦ x τ i) t ∈
          {v | ∃ u ∈ P.uftSmcFilippovControl sigma lam i (x t i) (P.slidingSurface x i t),
            v = c.chuaDrift (x t) i + satSignal (uL i) (uR i) u}) ∧
      {t : ℝ | 0 ≤ t ∧ ∀ i, P.slidingSurface x i t = 0}.Nonempty ∧
      {t : ℝ | 0 ≤ t ∧ x t = 0}.Nonempty ∧
      (∀ t ≥ P.slidingReachingTime x +
          P.muBar * (stateLyapunovV1 (x (P.slidingReachingTime x))) ^ (1 - P.omega) /
            (P.gamma1 * (1 - P.omega)), x t = 0) := by
  let s0 : Fin 3 → ℝ := fun i ↦ |x0 i| + P.mu i * x0 i; let Ms : ℝ := (∑ i : Fin 3, |s0 i|) + 1
  have hMs_pos : 0 < Ms := by
    dsimp [Ms]; linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (s0 i)]
  have hs0_lt_Ms : ∀ i, |s0 i| < Ms := fun i ↦ by
    dsimp [Ms]; linarith [Finset.single_le_sum (fun j _ ↦ abs_nonneg (s0 j)) (Finset.mem_univ i)]
  let Rx : ℝ := (Finset.univ.sup' Finset.univ_nonempty fun i : Fin 3 ↦ 2 * Ms / (P.mu i - 1)) + 1
  have hRx_gt : ∀ i : Fin 3, 2 * Ms / (P.mu i - 1) < Rx := fun i ↦ by
    dsimp [Rx]
    linarith [Finset.le_sup' (fun j : Fin 3 ↦ 2 * Ms / (P.mu j - 1)) (Finset.mem_univ i)]
  have hRx_pos : 0 < Rx := (div_pos (by linarith) (P.mu_sub_one_pos 0)).trans (hRx_gt 0)
  let xiBdd : Fin 3 → ℝ := c.chuaCoordBound Rx
  have hxiBdd_pos : ∀ i, 0 < xiBdd i := fun i ↦ c.chuaCoordBound_pos hRx_pos i
  let kBdd : Fin 3 → ℝ := fun _ ↦ 1; let sigma : Fin 3 → ℝ := fun i ↦ xiBdd i + 1
  let lam : Fin 3 → ℝ := fun _ ↦ 1
  have hsigma_pos : ∀ i, 0 < sigma i := fun i ↦ by dsimp [sigma]; linarith [hxiBdd_pos i]
  let Mx : ℝ := P.gamma1 * Rx ^ P.omega + P.gamma2 * (Rx ^ (P.p + 1) + Rx ^ (P.p - 1)) + P.gamma3
  let Mr : ℝ := P.gamma4 * Ms ^ P.beta + P.gamma5 * (Ms ^ (P.q + 1) + Ms ^ (P.q - 1)) + P.gamma6
  have hMx_pos : 0 < Mx :=
    (P.slidingRateMag_pos 0).trans_le (P.slidingRateMag_le_of_abs_le (by simpa using hRx_pos.le))
  let Umax : Fin 3 → ℝ := fun i ↦ |sigma i + lam i| + (Mx + Mr) / (P.mu i - 1) + 1
  have hUmax_pos : ∀ i, 0 < Umax i := fun i ↦ by
    have hMr_pos : 0 < Mr := (P.reachingRateMag_pos 0).trans_le
      (P.reachingRateMag_le_of_abs_le (by simpa using hMs_pos.le))
    dsimp [Umax]; linarith [abs_nonneg (sigma i + lam i),
      div_nonneg (by linarith : 0 ≤ Mx + Mr) (P.mu_sub_one_pos i).le]
  let uL : Fin 3 → ℝ := fun i ↦ -Umax i; let uR : Fin 3 → ℝ := fun i ↦ Umax i
  let xClamp : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 3) := fun w ↦
    WithLp.toLp 2 (fun j ↦ symmClamp Rx (w (Fin.castAdd 3 j)))
  have hxClamp_cont : Continuous xClamp :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp <| continuous_pi fun j ↦
      (continuous_symmClamp Rx).comp (EuclideanSpace.proj (Fin.castAdd 3 j)).continuous
  have hxClamp_abs : ∀ w j, |xClamp w j| ≤ Rx := fun w j ↦ abs_symmClamp_le hRx_pos.le _
  let σRaw : Fin 3 → EuclideanSpace ℝ (Fin 6) → ℝ := fun i w ↦
    |w (Fin.castAdd 3 i)| + P.mu i * w (Fin.castAdd 3 i) + w (Fin.natAdd 3 i)
  have hσRaw_cont : ∀ i, Continuous (σRaw i) := fun i ↦
    ((continuous_abs.comp (EuclideanSpace.proj (Fin.castAdd 3 i)).continuous).add
      (continuous_const.mul (EuclideanSpace.proj (Fin.castAdd 3 i)).continuous)).add
      (EuclideanSpace.proj (Fin.natAdd 3 i)).continuous
  let Kx : Fin 3 → EuclideanSpace ℝ (Fin 6) → Set ℝ := fun i w ↦
    {vx | ∃ u ∈ P.uftSmcFilippovControl sigma lam i
        (symmClamp Rx (w (Fin.castAdd 3 i))) (symmClamp Ms (σRaw i w)),
      vx = c.chuaDrift (xClamp w) i + u}
  let Kz : Fin 3 → EuclideanSpace ℝ (Fin 6) → Set ℝ := fun i w ↦
    (fun νx ↦ P.slidingRateMag (symmClamp Rx (w (Fin.castAdd 3 i))) * νx) ''
      ODE.setValuedSgn (w (Fin.castAdd 3 i))
  let K : EuclideanSpace ℝ (Fin 6) → Set (EuclideanSpace ℝ (Fin 6)) := fun w ↦
    {v | (∀ i : Fin 3, v (Fin.castAdd 3 i) ∈ Kx i w) ∧ (∀ i : Fin 3, v (Fin.natAdd 3 i) ∈ Kz i w)}
  let B1 : ℝ := (Finset.univ.sup' Finset.univ_nonempty fun i : Fin 3 ↦ xiBdd i + Umax i) + Mx
  have hB1_pos : 0 < B1 := by
    have h0 := Finset.le_sup' (fun i : Fin 3 ↦ xiBdd i + Umax i) (Finset.mem_univ 0)
    dsimp [B1]; linarith [hxiBdd_pos 0, hUmax_pos 0, hMx_pos]
  have hcoord_bdd : ∀ w : EuclideanSpace ℝ (Fin 6), ∀ v ∈ K w, ∀ k : Fin 6, |v k| ≤ B1 :=
    fun w v ⟨hkx, hkz⟩ k ↦ Fin.addCases (m := 3) (n := 3) (motive := fun k ↦ |v k| ≤ B1)
      (fun i ↦ by
        obtain ⟨u, hu, hveq⟩ := hkx i
        have h1 := P.abs_mem_uftSmcFilippovControl_le_of_abs_le sigma lam i
          (abs_symmClamp_le hRx_pos.le _) (abs_symmClamp_le hMs_pos.le _) hu
        have hg_le := c.abs_chuaDrift_apply_le_of_abs_le (hxClamp_abs w) i
        have hsup := Finset.le_sup' (fun j : Fin 3 ↦ xiBdd j + Umax j) (Finset.mem_univ i)
        rw [hveq]; exact (abs_add_le _ _).trans (by dsimp [B1, Umax, Mx, Mr]; linarith))
      (fun i ↦ by
        obtain ⟨νx, hνx, hveq⟩ := hkz i
        have hm_le : P.slidingRateMag (symmClamp Rx (w (Fin.castAdd 3 i))) ≤ Mx :=
          P.slidingRateMag_le_of_abs_le (abs_symmClamp_le hRx_pos.le _)
        have hm_pos := P.slidingRateMag_pos (symmClamp Rx (w (Fin.castAdd 3 i)))
        have hsup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun j : Fin 3 ↦ xiBdd j + Umax j :=
          (by linarith [hxiBdd_pos 0, hUmax_pos 0] : 0 ≤ xiBdd 0 + Umax 0).trans
            (Finset.le_sup' (fun j : Fin 3 ↦ xiBdd j + Umax j) (Finset.mem_univ 0))
        rw [← hveq, abs_mul, abs_of_pos hm_pos]
        have hp :=
          (mul_le_of_le_one_right hm_pos.le (ODE.mem_setValuedSgn_iff.mp hνx).1).trans hm_le
        dsimp [B1]; linarith) k
  let B6 : ℝ := 6 * B1; have hB6_nn : 0 ≤ B6 := by dsimp [B6]; positivity
  have hK_bdd : ∀ w : EuclideanSpace ℝ (Fin 6), ∀ v ∈ K w, ‖v‖ ≤ B6 := fun w v hv ↦ by
    rw [← Real.sqrt_sq hB6_nn, EuclideanSpace.norm_eq]; refine Real.sqrt_le_sqrt ?_
    have hsum : ∑ k : Fin 6, ‖v k‖ ^ 2 ≤ ∑ _k : Fin 6, B1 ^ 2 := Finset.sum_le_sum fun k _ ↦ by
      rw [Real.norm_eq_abs, sq_le_sq, abs_abs, abs_of_pos hB1_pos]; exact hcoord_bdd w v hv k
    simpa [B6] using hsum.trans (by norm_num; nlinarith [sq_nonneg B1])
  have hK_marchaud : ODE.IsMarchaudMap K := by
    rw [ODE.isMarchaudMap_iff]; refine ⟨fun w ↦ ⟨WithLp.toLp 2 (Fin.append
        (fun i ↦ c.chuaDrift (xClamp w) i + P.uftSmcControl sigma lam i
          (symmClamp Rx (w (Fin.castAdd 3 i))) (symmClamp Ms (σRaw i w)))
        (fun i ↦ P.slidingRateMag (symmClamp Rx (w (Fin.castAdd 3 i))) *
          ODE.scalarSgn (w (Fin.castAdd 3 i)))),
        ⟨fun i ↦ by simp only [Fin.append_left]; exact
          ⟨_, P.uftSmcControl_mem_uftSmcFilippovControl sigma lam i _ _, rfl⟩,
         fun i ↦ by simp only [Fin.append_right]; exact
          ⟨ODE.scalarSgn _, ODE.scalarSgn_mem_setValuedSgn _, rfl⟩⟩⟩,
      fun w v1 hv1 v2 hv2 a b ha hb hab ↦ ⟨fun i ↦ ?_, fun i ↦
        (convex_of_isPreconnected_real' ((isPreconnected_setValuedSgn' _).image _
          (continuous_const.mul continuous_id).continuousOn)) (hv1.2 i) (hv2.2 i) ha hb hab⟩,
      ?_, ODE.isLocallyBoundedSetValued_iff.mpr fun _ ↦
        ⟨Set.univ, univ_mem, B6, fun w _ ↦ hK_bdd w⟩⟩
    · obtain ⟨u1, hu1, hv1_eq⟩ := hv1.1 i; obtain ⟨u2, hu2, hv2_eq⟩ := hv2.1 i
      refine ⟨a * u1 + b * u2, P.convex_uftSmcFilippovControl sigma lam i _ _ hu1 hu2 ha hb hab, ?_⟩
      change a * v1 (Fin.castAdd 3 i) + b * v2 (Fin.castAdd 3 i) =
        c.chuaDrift (xClamp w) i + (a * u1 + b * u2)
      rw [hv1_eq, hv2_eq]; linear_combination c.chuaDrift (xClamp w) i * hab
    · rw [ODE.hasClosedGraphSetValued_iff, ← isSeqClosed_iff_isClosed]; rintro p q hp hlim
      have hw_lim := continuous_fst.continuousAt.tendsto.comp hlim
      have hv_lim := continuous_snd.continuousAt.tendsto.comp hlim
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · choose u hν_mem hv_eq using fun n ↦ (hp n).1 i
        choose νx hνx νs hνs hu_eq using hν_mem
        have hball : ∀ n, (νx n, νs n) ∈ closedBall (0 : ℝ × ℝ) 1 := fun n ↦ by
          rw [mem_closedBall, Prod.dist_eq]
          exact max_le (by simpa [Real.dist_eq] using (ODE.mem_setValuedSgn_iff.mp (hνx n)).1)
            (by simpa [Real.dist_eq] using (ODE.mem_setValuedSgn_iff.mp (hνs n)).1)
        obtain ⟨⟨νx0, νs0⟩, _, φ, hφ_mono, hν_lim⟩ :=
          (isCompact_closedBall (0 : ℝ × ℝ) 1).tendsto_subseq hball
        have hνx_lim := continuous_fst.continuousAt.tendsto.comp hν_lim
        have hνs_lim := continuous_snd.continuousAt.tendsto.comp hν_lim
        have hw_sub := hw_lim.comp hφ_mono.tendsto_atTop
        have hxi_lim :=
          (EuclideanSpace.proj (Fin.castAdd 3 i)).continuous.continuousAt.tendsto.comp hw_sub
        have hsi_lim := (hσRaw_cont i).continuousAt.tendsto.comp hw_sub
        have hνx0_mem : νx0 ∈ ODE.setValuedSgn (symmClamp Rx (q.1 (Fin.castAdd 3 i))) :=
          (setValuedSgn_symmClamp hRx_pos).symm ▸
            ODE.isMarchaudMap_setValuedSgn.hasClosedGraph.mem_of_tendsto hxi_lim hνx_lim
              fun k ↦ (setValuedSgn_symmClamp hRx_pos) ▸ hνx (φ k)
        have hνs0_mem : νs0 ∈ ODE.setValuedSgn (symmClamp Ms (σRaw i q.1)) :=
          (setValuedSgn_symmClamp hMs_pos).symm ▸
            ODE.isMarchaudMap_setValuedSgn.hasClosedGraph.mem_of_tendsto hsi_lim hνs_lim
              fun k ↦ (setValuedSgn_symmClamp hMs_pos) ▸ hνs (φ k)
        have hdrift_lim := ((EuclideanSpace.proj i).continuous.comp
          (c.lipschitzWith_chuaDrift.continuous.comp hxClamp_cont)).continuousAt.tendsto.comp hw_sub
        have hmx_lim := (P.continuous_slidingRateMag.comp
          (continuous_symmClamp Rx)).continuousAt.tendsto.comp hxi_lim
        have hmr_lim := (P.continuous_reachingRateMag.comp
          (continuous_symmClamp Ms)).continuousAt.tendsto.comp hsi_lim
        have hdiv := ((hmx_lim.mul hνx_lim).add (hmr_lim.mul hνs_lim)).div
          (hνx_lim.add tendsto_const_nhds) (P.add_mu_pos_of_mem_setValuedSgn i hνx0_mem).ne'
        have hrhs_lim := (hdrift_lim.add (((hνs_lim.const_mul (sigma i + lam i)).add hdiv).neg)
          ).congr fun k ↦ ((hv_eq (φ k)).trans (congrArg _ (hu_eq (φ k)))).symm
        have hlhs_lim :=
          (EuclideanSpace.proj (Fin.castAdd 3 i)).continuous.continuousAt.tendsto.comp
            (hv_lim.comp hφ_mono.tendsto_atTop)
        exact ⟨_, ⟨νx0, hνx0_mem, νs0, hνs0_mem, rfl⟩, tendsto_nhds_unique hlhs_lim hrhs_lim⟩
      · choose νx hνx hveq using fun n ↦ (hp n).2 i
        have hball : ∀ n, νx n ∈ closedBall (0 : ℝ) 1 := fun n ↦ by
          simpa [mem_closedBall, dist_zero_right, Real.norm_eq_abs] using
            (ODE.mem_setValuedSgn_iff.mp (hνx n)).1
        obtain ⟨νx0, _, φ, hφ_mono, hνx_lim⟩ :=
          (isCompact_closedBall (0 : ℝ) 1).tendsto_subseq hball
        have hxi_lim := (EuclideanSpace.proj (Fin.castAdd 3 i)).continuous.continuousAt.tendsto.comp
          (hw_lim.comp hφ_mono.tendsto_atTop)
        have hνx0_mem := ODE.isMarchaudMap_setValuedSgn.hasClosedGraph.mem_of_tendsto
          hxi_lim hνx_lim fun k ↦ hνx (φ k)
        have hmx_lim := (P.continuous_slidingRateMag.comp
          (continuous_symmClamp Rx)).continuousAt.tendsto.comp hxi_lim
        have hrhs_lim := (hmx_lim.mul hνx_lim).congr fun k ↦ hveq (φ k)
        have hlhs_lim := (EuclideanSpace.proj (Fin.natAdd 3 i)).continuous.continuousAt.tendsto.comp
          (hv_lim.comp hφ_mono.tendsto_atTop)
        exact ⟨νx0, hνx0_mem, (tendsto_nhds_unique hlhs_lim hrhs_lim).symm⟩
  obtain ⟨w, hw_init, hsol⟩ := ODE.exists_isNonautDiffInclusionSolFrom_affine_marchaud
    (0 : EuclideanSpace ℝ (Fin 6) →L[ℝ] EuclideanSpace ℝ (Fin 6)) hK_marchaud hB6_nn hK_bdd
    (t₀ := 0) (g := fun _ ↦ (0 : EuclideanSpace ℝ (Fin 6))) (fun _ _ ↦ aestronglyMeasurable_const)
    (fun _ _ ↦ ⟨0, le_rfl, Eventually.of_forall fun _ ↦ by simp⟩)
    (WithLp.toLp 2 (Fin.append (fun i : Fin 3 ↦ x0 i) (fun _ : Fin 3 ↦ (0 : ℝ))))
  let x : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ WithLp.toLp 2 (fun i ↦ w t (Fin.castAdd 3 i))
  let z : Fin 3 → ℝ → ℝ := fun i t ↦ w t (Fin.natAdd 3 i)
  have hx0 : x 0 = x0 := by
    ext i; change w 0 (Fin.castAdd 3 i) = x0 i; rw [hw_init]; fin_cases i <;> rfl
  have hz0 : ∀ i, z i 0 = 0 := fun i ↦ by
    change w 0 (Fin.natAdd 3 i) = 0; rw [hw_init]; fin_cases i <;> rfl
  have hx_ac : ∀ i, ∀ T > 0, ODE.IsAbsolutelyContinuousOn (fun τ ↦ x τ i) 0 T := fun i T hT ↦
    (isAbsolutelyContinuousOn_proj_fin6 hT.le (hsol.isAbsolutelyContinuousOn hT.le)
      (Fin.castAdd 3 i)).1
  have hz_ac : ∀ i, ∀ T > 0, ODE.IsAbsolutelyContinuousOn (z i) 0 T := fun i T hT ↦
    (isAbsolutelyContinuousOn_proj_fin6 hT.le (hsol.isAbsolutelyContinuousOn hT.le)
      (Fin.natAdd 3 i)).1
  have hw_K : ∀ T > 0, ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      (∀ i, deriv (fun τ ↦ x τ i) t ∈ Kx i (w t)) ∧ (∀ i, deriv (z i) t ∈ Kz i (w t)) :=
    fun T hT ↦ by
      have hall := ae_all_iff.mpr fun k : Fin 6 ↦
        (isAbsolutelyContinuousOn_proj_fin6 hT.le (hsol.isAbsolutelyContinuousOn hT.le) k).2
      filter_upwards [hsol.ae_hasDerivAt_mem hT.le, hall] with t ⟨_, vk, hvk, hveq⟩ hk
      simp only [zero_apply, add_zero, zero_add] at hveq
      exact ⟨fun i ↦ by rw [show deriv (fun τ ↦ x τ i) t = deriv w t (Fin.castAdd 3 i) from
        hk (Fin.castAdd 3 i), hveq]; exact hvk.1 i,
        fun i ↦ by rw [show deriv (z i) t = deriv w t (Fin.natAdd 3 i) from
          hk (Fin.natAdd 3 i), hveq]; exact hvk.2 i⟩
  have hkz_ne : ∀ i τ {v : ℝ}, x τ i ≠ 0 → v ∈ Kz i (w τ) →
      v = P.slidingRateMag (symmClamp Rx (x τ i)) * ODE.scalarSgn (x τ i) :=
    fun i τ _ hne ⟨νx, hνx, hvz⟩ ↦ by
      rcases lt_or_gt_of_ne hne with h | h
      · rw [ODE.setValuedSgn_of_neg h, Set.mem_singleton_iff] at hνx
        rw [← hvz, hνx, ODE.scalarSgn_of_neg h]
      · rw [ODE.setValuedSgn_of_pos h, Set.mem_singleton_iff] at hνx
        rw [← hvz, hνx, ODE.scalarSgn_of_pos h]
  have hσ_lt_Ms : ∀ i, ∀ t ≥ 0, |σRaw i (w t)| < Ms := fun i t ht ↦ by
    let T : ℝ := t + 1; have hT : 0 < T := by dsimp [T]; linarith
    let sRaw : ℝ → ℝ := fun τ ↦ |x τ i| + P.mu i * x τ i + z i τ
    have habs_s_ac : ODE.IsAbsolutelyContinuousOn (fun τ ↦ |sRaw τ|) 0 T :=
      isAbsolutelyContinuousOn_abs hT.le (ODE.isAbsolutelyContinuousOn_add
        (ODE.isAbsolutelyContinuousOn_add (isAbsolutelyContinuousOn_abs hT.le (hx_ac i T hT))
          (ODE.isAbsolutelyContinuousOn_smul (P.mu i) (hx_ac i T hT))) (hz_ac i T hT))
    have hd_sRaw := P.ae_hasDerivAt_abs_surfaceAux_le (sigma := sigma) (lam := lam) (i := i)
      (xi := fun τ ↦ x τ i) (zi := z i) (cx := symmClamp Rx) (cs := symmClamp Ms) hT
      (fun _ ↦ symmClamp_eq_zero_iff hRx_pos) (fun _ ↦ symmClamp_eq_zero_iff hMs_pos)
      (fun _ ↦ scalarSgn_symmClamp hRx_pos) (fun _ ↦ scalarSgn_symmClamp hMs_pos)
      (hx_ac i T hT) (hz_ac i T hT) ?_
    · have habs_nonpos : ∀ᵐ τ ∂volume.restrict (Set.Icc 0 T), deriv (fun r ↦ |sRaw r|) τ ≤ 0 := by
        filter_upwards [hd_sRaw] with τ ⟨hd_at, _, hle⟩; rw [hd_at.deriv]
        exact hle.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr P.gamma4_pos.le)
          (Real.rpow_nonneg (abs_nonneg _) _))
      have hmono := ODE.antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos ht
        (habs_s_ac.mono le_rfl ht (by dsimp [T]; linarith))
        (ae_restrict_of_ae_restrict_of_subset
          (Set.Icc_subset_Icc_right (by dsimp [T]; linarith)) habs_nonpos)
      have hs0_eq : sRaw 0 = s0 i := by dsimp [sRaw, s0]; rw [hx0, hz0 i, add_zero]
      exact hmono.trans_lt (hs0_eq ▸ hs0_lt_Ms i)
    · filter_upwards [hw_K T hT] with τ ⟨hkx, hkz⟩; obtain ⟨u, hu, hvx⟩ := hkx i
      have hg := c.abs_chuaDrift_apply_le_of_abs_le (hxClamp_abs (w τ)) i
      have hd : |c.chuaDrift (xClamp (w τ)) i| ≤ sigma i + lam i := by
        dsimp [sigma, lam]; linarith
      refine ⟨⟨c.chuaDrift (xClamp (w τ)) i, u, hd, hu, hvx, fun hx0 hs_ne hsum0 ↦ ?_⟩,
        fun hne ↦ hkz_ne i τ hne (hkz i)⟩
      rw [(symmClamp_eq_zero_iff hRx_pos).mpr hx0] at hu
      have hlt := P.scalarSgn_mul_add_lt_zero_of_mem_uftSmcFilippovControl hγ hs_ne hd hu
      rw [hsum0, mul_zero] at hlt; exact lt_irrefl 0 hlt
  have hdz_ode : ∀ i, ∀ T > 0, ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      deriv (z i) t = P.slidingRateMag (symmClamp Rx (x t i)) * ODE.scalarSgn (x t i) :=
    fun i T hT ↦ by
      filter_upwards [ae_deriv_abs_eq_scalarSgn_mul hT.le (hx_ac i T hT),
        ae_deriv_abs_eq_scalarSgn_mul hT.le (hz_ac i T hT), hw_K T hT]
        with t ⟨hx_z, _, _⟩ ⟨hz_z, _, _⟩ ⟨hkx, hkz⟩
      by_cases hxi0 : x t i = 0
      · by_cases hs0_eq : σRaw i (w t) = 0
        · have hzt0 : z i t = 0 := by
            dsimp [σRaw] at hs0_eq; change |x t i| + P.mu i * x t i + z i t = 0 at hs0_eq
            rw [hxi0, abs_zero, mul_zero, add_zero, zero_add] at hs0_eq; exact hs0_eq
          rw [(hz_z hzt0).1, hxi0, ODE.scalarSgn_zero, mul_zero]
        · obtain ⟨u, hu, hvx⟩ := hkx i
          rw [(hx_z hxi0).1] at hvx; rw [(symmClamp_eq_zero_iff hRx_pos).mpr hxi0] at hu
          have hg := c.abs_chuaDrift_apply_le_of_abs_le (hxClamp_abs (w t)) i
          have hlt := P.scalarSgn_mul_add_lt_zero_of_mem_uftSmcFilippovControl hγ
            ((symmClamp_eq_zero_iff hMs_pos).not.mpr hs0_eq) (by dsimp [sigma, lam]; linarith) hu
          rw [← hvx, mul_zero] at hlt; exact False.elim (lt_irrefl 0 hlt)
      · exact hkz_ne i t hxi0 (hkz i)
  have hz_le_Ms : ∀ i, ∀ t ≥ 0, |z i t| ≤ Ms := fun i t ht ↦ by
    let T : ℝ := t + 1; have hT : 0 < T := by dsimp [T]; linarith
    have hpos_lip : LipschitzWith 1 (fun y : ℝ ↦ max 0 y) := by
      simpa using (LipschitzWith.const (0 : ℝ)).max LipschitzWith.id
    let φ : ℝ → ℝ := fun τ ↦ max 0 (|z i τ| - Ms)
    have hφ_ac : ODE.IsAbsolutelyContinuousOn φ 0 T :=
      ODE.isAbsolutelyContinuousOn_comp_lipschitz hT.le hpos_lip.lipschitzOnWith (mapsTo_univ _ _)
        (ODE.isAbsolutelyContinuousOn_add (isAbsolutelyContinuousOn_abs hT.le (hz_ac i T hT))
          ⟨0, intervalIntegrable_const, fun _ _ ↦ by simp⟩)
    have hφ_nonpos : ∀ᵐ τ ∂volume.restrict (Set.Icc 0 T), deriv φ τ ≤ 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, (hz_ac i T hT).ae_hasDerivAt_deriv hT.le,
        ae_deriv_abs_eq_scalarSgn_mul hT.le hφ_ac,
        ae_deriv_abs_eq_scalarSgn_mul hT.le (hz_ac i T hT), hdz_ode i T hT]
        with τ hτ hdz_at ⟨hφ_z, _, _⟩ ⟨_, hd_abs_z, _⟩ hdz_eq
      by_cases hle : |z i τ| ≤ Ms
      · exact (hφ_z (max_eq_left (by linarith))).1.le
      · push Not at hle
        have hev : φ =ᶠ[𝓝 τ] fun r ↦ |z i r| - Ms := by
          filter_upwards [(continuous_abs.continuousAt.comp hdz_at.continuousAt).eventually
            (Ioi_mem_nhds hle)] with r (hr : Ms < |z i r|); exact max_eq_right (by linarith)
        rw [((hd_abs_z.sub_const Ms).congr_of_eventuallyEq hev).deriv, hdz_eq]
        have hσ_bd := abs_lt.mp (hσ_lt_Ms i τ hτ.1)
        have hraw : σRaw i (w τ) = |x τ i| + P.mu i * x τ i + z i τ := rfl
        have hm_pos := P.slidingRateMag_pos (symmClamp Rx (x τ i))
        rcases lt_abs.mp hle with hz_pos | hz_neg
        · have hx_neg : x τ i < 0 := by_contra fun hx_nn ↦ by
            push Not at hx_nn; linarith [hσ_bd.2, hraw,
              add_nonneg (abs_nonneg (x τ i)) (mul_nonneg (P.mu_pos i).le hx_nn)]
          rw [ODE.scalarSgn_of_pos (hMs_pos.trans hz_pos), ODE.scalarSgn_of_neg hx_neg]; linarith
        · have hz_lt : z i τ < -Ms := by linarith
          have hx_pos : 0 < x τ i := by_contra fun hx_np ↦ by
            push Not at hx_np
            have h1 : |x τ i| + P.mu i * x τ i ≤ 0 := by
              rw [abs_of_nonpos hx_np]; nlinarith [P.one_lt_mu i]
            linarith [hσ_bd.1, hraw]
          rw [ODE.scalarSgn_of_neg (hz_lt.trans (by linarith)), ODE.scalarSgn_of_pos hx_pos]
          linarith
    have hmono := ODE.antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos ht
      (hφ_ac.mono le_rfl ht (by dsimp [T]; linarith))
      (ae_restrict_of_ae_restrict_of_subset
        (Set.Icc_subset_Icc_right (by dsimp [T]; linarith)) hφ_nonpos)
    have hφ0 : φ 0 = 0 := by dsimp [φ]; rw [hz0 i, abs_zero]; exact max_eq_left (by linarith)
    have hle0 : max 0 (|z i t| - Ms) ≤ 0 := by simpa [φ, hφ0] using hmono
    linarith [le_max_right 0 (|z i t| - Ms)]
  have hx_le_Rx : ∀ i, ∀ t ≥ 0, |x t i| ≤ Rx := fun i t ht ↦ by
    have hσ_le := (hσ_lt_Ms i t ht).le; have hz_le := hz_le_Ms i t ht
    have hsum_le : |(|x t i| + P.mu i * x t i)| ≤ 2 * Ms := by
      have heq : |x t i| + P.mu i * x t i = σRaw i (w t) - z i t := by
        dsimp [σRaw]; change _ = |x t i| + P.mu i * x t i + z i t - z i t; ring
      rw [heq]; exact (abs_sub _ _).trans (by linarith)
    have hmu_lb : (P.mu i - 1) * |x t i| ≤ |(|x t i| + P.mu i * x t i)| := by
      rcases le_or_gt 0 (x t i) with hx_nn | hx_neg
      · rw [abs_of_nonneg hx_nn, abs_of_nonneg (by nlinarith [P.one_lt_mu i])]; nlinarith
      · rw [show |x t i| + P.mu i * x t i = (P.mu i - 1) * x t i by
          rw [abs_of_neg hx_neg]; ring, abs_mul, abs_of_pos (P.mu_sub_one_pos i)]
    exact ((le_div_iff₀ (P.mu_sub_one_pos i)).mpr (by linarith)).trans (hRx_gt i).le
  have hz_eq_int : ∀ i, ∀ t ≥ 0, z i t = ∫ τ in (0 : ℝ)..t, P.slidingIntegrand (x τ i) := by
    intro i t ht; rcases ht.eq_or_lt with rfl | hlt
    · simp [hz0 i]
    · have hae : ∀ᵐ τ ∂volume.restrict (Set.Icc 0 t),
          deriv (z i) τ = P.slidingIntegrand (x τ i) := by
        filter_upwards [ae_restrict_mem measurableSet_Icc, hdz_ode i t hlt] with τ hτ hdz
        rw [hdz, symmClamp_eq_self (hx_le_Rx i τ hτ.1), P.slidingIntegrand_def]
      rw [ae_restrict_iff' measurableSet_Icc] at hae
      have hftc := (hz_ac i t hlt).integral_deriv_eq_sub hlt.le; rw [hz0 i, sub_zero] at hftc
      exact hftc.symm.trans (intervalIntegral.integral_congr_ae
        (hae.mono fun τ hτ hm ↦ hτ (Set.Ioc_subset_Icc_self (Set.uIoc_of_le hlt.le ▸ hm))))
  have hσ_eq_surf : ∀ i, ∀ t ≥ 0, σRaw i (w t) = P.slidingSurface x i t := fun i t ht ↦ by
    rw [P.slidingSurface_def, ← hz_eq_int i t ht]
  have hxClamp_eq : ∀ t ≥ 0, xClamp (w t) = x t := fun t ht ↦ by
    ext j; exact symmClamp_eq_self (hx_le_Rx j t ht)
  have hg_bdd : ∀ i, ∀ t ≥ 0, |c.chuaDrift (x t) i| ≤ xiBdd i := fun i t ht ↦
    c.abs_chuaDrift_apply_le_of_abs_le (fun j ↦ hx_le_Rx j t ht) i
  have hsys_bdd : ∀ i, ∀ t ≥ 0, |c.chuaDrift (x t) i| ≤ sigma i := fun i t ht ↦
    (hg_bdd i t ht).trans (by dsimp [sigma]; linarith)
  have hu_le_Umax : ∀ i, ∀ t ≥ 0,
      ∀ u ∈ P.uftSmcFilippovControl sigma lam i (x t i) (P.slidingSurface x i t),
        |u| ≤ Umax i := fun i t ht u hu ↦ by
    have h1 := P.abs_mem_uftSmcFilippovControl_le_of_abs_le sigma lam i (hx_le_Rx i t ht)
      ((hσ_eq_surf i t ht) ▸ (hσ_lt_Ms i t ht).le) hu
    dsimp [Umax, Mx, Mr]; linarith
  have hsat_bdd : ∀ i, ∀ t ≥ 0,
      ∀ u ∈ P.uftSmcFilippovControl sigma lam i (x t i) (P.slidingSurface x i t),
        |satMismatch (uL i) (uR i) u| ≤ lam i := fun i t ht u hu ↦ by
    have hu_le := hu_le_Umax i t ht u hu
    rw [satMismatch_of_mem_Icc (by dsimp [uL]; linarith [(abs_le.mp hu_le).1])
      (by dsimp [uR]; exact (abs_le.mp hu_le).2), abs_zero]; norm_num [lam]
  have hx_inc : ∀ i, ∀ T > 0, ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      deriv (fun τ ↦ x τ i) t ∈
        {v | ∃ u ∈ P.uftSmcFilippovControl sigma lam i (x t i) (P.slidingSurface x i t),
          v = c.chuaDrift (x t) i + satSignal (uL i) (uR i) u} := fun i T hT ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hw_K T hT] with t ht ⟨hkx, _⟩
    obtain ⟨u, hu, hvx⟩ := hkx i
    rw [symmClamp_eq_self (hx_le_Rx i t ht.1), hσ_eq_surf i t ht.1,
      symmClamp_eq_self ((hσ_eq_surf i t ht.1) ▸ (hσ_lt_Ms i t ht.1).le)] at hu
    have hu_le := hu_le_Umax i t ht.1 u hu
    have h0 := satMismatch_of_mem_Icc (uL := uL i) (uR := uR i) (u := u)
      (by dsimp [uL]; linarith [(abs_le.mp hu_le).1]) (by dsimp [uR]; exact (abs_le.mp hu_le).2)
    refine ⟨u, hu, ?_⟩; rw [satSignal_eq_add_satMismatch, h0, add_zero, ← hxClamp_eq t ht.1, hvx]
  obtain ⟨_, _, hs_ne, _, _, _, hx_ne, hx_stay⟩ :=
    closed_loop_saturated_chua_finite_time_zero c P hγ (eta := fun _ _ ↦ 0)
      (fun i t ht ↦ by simpa using hsys_bdd i t ht) hsat_bdd hx_ac
      (fun i T hT ↦ (hx_inc i T hT).mono fun t ⟨u, hu, hv⟩ ↦ ⟨u, hu, by simpa using hv⟩)
  exact ⟨xiBdd, kBdd, sigma, lam, uL, uR, x, hxiBdd_pos, fun _ ↦ zero_lt_one, hsigma_pos,
    fun _ ↦ zero_lt_one, fun i ↦ neg_lt_zero.mpr (hUmax_pos i), hUmax_pos, hx0,
    fun T hT ↦ isAbsolutelyContinuousOn_euclidean_iff.mpr fun i ↦ hx_ac i T hT,
    hx_ac, hg_bdd, hsys_bdd, hsat_bdd, hx_inc, hs_ne, hx_ne, hx_stay⟩

/-- **Benchmark instantiation on `nominalChuaCircuit` and `sectionSixParams`**: from the nominal
initial state `x0 = (1/10, 1/20, 0)`, there exists a global locally absolutely continuous trajectory
of the saturated closed-loop Chua circuit reaching `{s = 0}` and `0` in finite time. -/
theorem exists_nominal_sectionSix_closed_loop_trajectory :
    ∃ (xiBdd kBdd sigma lam uL uR : Fin 3 → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 3)),
      (∀ i, 0 < xiBdd i) ∧ (∀ i, 0 < kBdd i) ∧ (∀ i, 0 < sigma i) ∧ (∀ i, 0 < lam i) ∧
      (∀ i, uL i < 0) ∧ (∀ i, 0 < uR i) ∧ x 0 = WithLp.toLp 2 ![1 / 10, 1 / 20, 0] ∧
      (∀ T > 0, ODE.IsAbsolutelyContinuousOn x 0 T) ∧
      (∀ i, ∀ T > 0, ODE.IsAbsolutelyContinuousOn (fun τ ↦ x τ i) 0 T) ∧
      (∀ i, ∀ t ≥ 0, |nominalChuaCircuit.chuaDrift (x t) i| ≤ xiBdd i) ∧
      (∀ i, ∀ t ≥ 0, |nominalChuaCircuit.chuaDrift (x t) i| ≤ sigma i) ∧
      (∀ i, ∀ t ≥ 0, ∀ u ∈ sectionSixParams.uftSmcFilippovControl sigma lam i
          (x t i) (sectionSixParams.slidingSurface x i t),
        |satMismatch (uL i) (uR i) u| ≤ lam i) ∧
      (∀ i, ∀ T > 0, ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
        deriv (fun τ ↦ x τ i) t ∈
          {v | ∃ u ∈ sectionSixParams.uftSmcFilippovControl sigma lam i
              (x t i) (sectionSixParams.slidingSurface x i t),
            v = nominalChuaCircuit.chuaDrift (x t) i + satSignal (uL i) (uR i) u}) ∧
      {t : ℝ | 0 ≤ t ∧ ∀ i, sectionSixParams.slidingSurface x i t = 0}.Nonempty ∧
      {t : ℝ | 0 ≤ t ∧ x t = 0}.Nonempty := by
  obtain ⟨xiBdd, kBdd, sigma, lam, uL, uR, x,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, _⟩ :=
    exists_saturated_closed_loop_chua_trajectory nominalChuaCircuit sectionSixParams
      sectionSixParams_gamma3_le_gamma6 (WithLp.toLp 2 ![1 / 10, 1 / 20, 0])
  exact ⟨xiBdd, kBdd, sigma, lam, uL, uR, x,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

export UftSmcParams
  (reachingRateMag reachingRateMag_def reachingRateMag_eq_statePower reachingRateMag_zero
   continuous_reachingRateMag gamma6_le_reachingRateMag gamma6_lt_reachingRateMag_of_ne_zero
   gamma4_mul_rpow_le_reachingRateMag reachingRateMag_pos reachingRateMag_le_of_abs_le
   uftSmcControl uftSmcControl_def uftSmcControl_zero_zero
   uftSmcFilippovControl uftSmcFilippovControl_def mem_uftSmcFilippovControl_iff
   uftSmcControl_mem_uftSmcFilippovControl uftSmcFilippovControl_of_ne_zero
   abs_mem_uftSmcFilippovControl_le_of_abs_le abs_uftSmcControl_le_of_abs_le
   convex_uftSmcFilippovControl sub_mem_uftSmcFilippovControl_zero
   scalarSgn_mul_add_lt_zero_of_mem_uftSmcFilippovControl
   scalarSgn_mul_add_uftSmcControl_zero_lt_zero
   slidingTrajectoryV2 slidingTrajectoryV2_def slidingReachingTime slidingReachingTime_def)

end Papers.arxiv_2610_35613
