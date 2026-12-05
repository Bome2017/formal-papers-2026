module

/- Source paper attribution (adapted work):
   Authors: Ram Massas, Michael Margaliot.
   Title: "Gain of Entrainment in Nonlinear Cascades", arXiv:2608.15214 (v1),
   https://arxiv.org/abs/2608.15214.
   Copyright (c) 2026 Ram Massas, Michael Margaliot, retained under Creative Commons Attribution
   4.0 International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ and
   https://creativecommons.org/licenses/by/4.0/legalcode (provided without warranties per Section 5
   / disclaimer of warranties).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2608_15214.SmallAmplitude

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Periodic Substrate Feeding in an Enzymatic Michaelis–Menten Cascade

This module formalizes Section III (`\label{sec:enzymatic-cascade}`, lines 1506–1960) of Ram Massas
and Michael Margaliot, *Gain of Entrainment in Nonlinear Cascades* (`arXiv:2608.15214v1`):

1. **Michaelis–Menten kinetics, cooperativity, forward invariance, and entrainment on `[0, ∞)^n`**:
   - Stage nonlinearity `φᵢ(z) = Vᵢ * z / (Kᵢ + z)` (`mmNonlinearity`) for `aᵢ, Vᵢ, Kᵢ > 0`.
   - Smoothness on `(-Kᵢ, ∞)`, exact first and second derivatives `Vᵢ Kᵢ / (Kᵢ + z)² > 0` and
     `-2 Vᵢ Kᵢ / (Kᵢ + z)³ < 0`, strict monotonicity, and strict concavity on `[0, ∞)`.
   - Forward well-posedness, forward invariance of `{x : Fin n → ℝ | ∀ i, 0 ≤ x i}`, cooperative
     order preservation (`mmCascade_cooperative`), and global asymptotic entrainment on
     `[0, ∞)^n` (`mmCascade_tendsto_periodicOrbit`) without modifying `φᵢ` outside `[0, ∞)`.
2. **Enzymatic fluctuation penalty (Corollary 10)**:
   - Exact pointwise Bregman divergence, exact secant gains `Lⱼ(v) > 0`, exact fluctuation-penalty
     representation `\eqref{eq:mm-exact-goe}`, `GOE(v) ≤ 0`, and strict stagewise/terminal loss
     `Δᵢ(v) < 0` and `GOE(v) < 0` (`\eqref{eq:mm-goe-strict}`) for every nonconstant nonnegative
     continuous `T`-periodic substrate schedule `v`.
3. **Three-stage enzymatic benchmark (Example 11) and second-order small-amplitude penalty
   (Corollary 12 & Example 13)**:
   - Exact equilibrium `![4 / 3, 8 / 7, 48 / 37]`, convergence from `x(0) = 0`, and strict
     stagewise inequalities `⟨γᵢ^u⟩ < eᵢ^{⟨u⟩}` (`GOE(u) < 0`) for `u(t) = 1 + 0.9 sin t`.
   - General second-order asymptotic formula (`mmCascade_goe_secondOrder_isBigO`, Corollary 12)
     and exact rational differential gains `ρₖ`, curvatures `dₖ`, strict quadratic-coefficient
     negativity, and `GOE(v_ε) < 0` across `ε ∈ [0.01, 1]` in Example 13.

## Main declarations

- `mmNonlinearity`, `contDiffOn_mmNonlinearity_Ioi`, `deriv_mmNonlinearity`,
  `deriv_deriv_mmNonlinearity`, `strictMonoOn_mmNonlinearity_Ici`,
  `strictConcaveOn_mmNonlinearity_Ici`
- `mmCascade_forward_invariant`, `mmCascade_cooperative`,
  `mmCascade_tendsto_periodicOrbit`
- `bregmanDivergence_mmNonlinearity`, `mmCascade_secantGain_eq`,
  `mmCascade_secantGain_pos`, `mmCascade_goe_eq_fluctuation_penalty`,
  `mmCascade_goe_nonpos`, `mmCascade_displacement_neg_of_nonconstant`,
  `mmCascade_goe_neg_of_nonconstant`
- `mmExampleRates`, `mmExampleV`, `mmExampleK`, `mmExampleInput`,
  `mmExample_equilibrium`, `mmExample_tendsto_from_zero`,
  `mmExample_stage_averages_lt_and_goe_neg`
- `mmCurvature`, `mmCascade_diffGain_eq`, `mmCascade_goe_secondOrder_isBigO`,
  `mmExample_diffGains_and_curvatures`, `mmExample_secondOrder_expansion_and_neg`

## Source correspondence

- `main.tex` (`arXiv:2608.15214v1`), Section III
  (`\label{sec:enzymatic-cascade}`, lines 1506–1960):
  - `\eqref{eq:mm-cascade-internal}`, `\eqref{eq:enzi+phis}`, cooperativity, forward invariance,
    and derivatives (lines 1526–1580): `mmNonlinearity`, `deriv_mmNonlinearity`,
    `deriv_deriv_mmNonlinearity`, `strictMonoOn_mmNonlinearity_Ici`,
    `strictConcaveOn_mmNonlinearity_Ici`, `mmCascade_forward_invariant`,
    `mmCascade_cooperative`, `mmCascade_tendsto_periodicOrbit`.
  - Corollary 10 (`\label{prop:mm-fluctuation-penalty}`, `\eqref{eq:mm-exact-goe}`,
    `\eqref{eq:mm-goe-strict}`, lines 1585–1681):
    `bregmanDivergence_mmNonlinearity`, `mmCascade_secantGain_eq`,
    `mmCascade_secantGain_pos`, `mmCascade_goe_eq_fluctuation_penalty`,
    `mmCascade_goe_nonpos`, `mmCascade_goe_neg_of_nonconstant`.
  - Example 11 (`\label{exa:enzi1}`, `\eqref{eq:eqa1}`, lines 1785–1863):
    `mmExampleInput_bounds`, `mmExampleInput_periodicAverage`,
    `mmExample_equilibrium`, `mmExample_tendsto_from_zero`,
    `mmExample_stage_averages_lt_and_goe_neg`.
  - Corollary 12 (`\eqref{eq:rhoke}`, lines 1871–1895): `mmCurvature`,
    `mmCascade_diffGain_eq`, `mmCascade_goe_secondOrder_isBigO`.
  - Example 13 (`\eqref{eq:numcomp1}`, `\eqref{eq:numcomp2}`, lines 1898–1960):
    `mmExample_diffGains_and_curvatures`, `mmExample_secondOrder_expansion_and_neg`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_15214

open Asymptotics Filter Function MeasureTheory ODE PaperLib.ODE Set
open scoped Topology BigOperators

/-! ### 1. Michaelis–Menten kinetics, derivatives, monotonicity, and strict concavity -/

/-- Stage `i` Michaelis–Menten enzymatic rate map `φᵢ(z) = Vᵢ * z / (Kᵢ + z)`. -/
noncomputable def mmNonlinearity {n : ℕ} (V K : Fin n → ℝ) (i : Fin n) (z : ℝ) : ℝ :=
  V i * z / (K i + z)

@[simp]
theorem mmNonlinearity_apply {n : ℕ} (V K : Fin n → ℝ) (i : Fin n) (z : ℝ) :
    mmNonlinearity V K i z = V i * z / (K i + z) := rfl

/-- At zero substrate concentration, `mmNonlinearity V K i 0 = 0`. -/
theorem mmNonlinearity_zero {n : ℕ} (V K : Fin n → ℝ) (i : Fin n) :
    mmNonlinearity V K i 0 = 0 := by
  simp

/-- Nonnegativity of `mmNonlinearity V K i z` on `z ≥ 0` for `Vᵢ ≥ 0`, `Kᵢ > 0`. -/
theorem mmNonlinearity_nonneg {n : ℕ} {V K : Fin n → ℝ} {i : Fin n} {z : ℝ}
    (hV : 0 ≤ V i) (hK : 0 < K i) (hz : 0 ≤ z) :
    0 ≤ mmNonlinearity V K i z :=
  div_nonneg (mul_nonneg hV hz) (by linarith)

/-- Smoothness (`$C^\infty$`) of `mmNonlinearity V K i` on `(-Kᵢ, ∞)`. -/
theorem contDiffOn_mmNonlinearity_Ioi {n : ℕ} (V K : Fin n → ℝ) (i : Fin n) :
    ContDiffOn ℝ ⊤ (mmNonlinearity V K i) (Ioi (-K i)) :=
  (contDiffOn_const.mul contDiffOn_id).div (contDiffOn_const.add contDiffOn_id)
    fun _ hx ↦ by linarith [mem_Ioi.mp hx]

/-- Local `$C^m$` regularity of `mmNonlinearity V K i` at any `z > -Kᵢ`. -/
theorem contDiffAt_mmNonlinearity {n : ℕ} (V K : Fin n → ℝ) (i : Fin n)
    (m : WithTop ℕ∞) {z : ℝ} (hz : -K i < z) :
    ContDiffAt ℝ m (mmNonlinearity V K i) z :=
  ((contDiffOn_mmNonlinearity_Ioi V K i).of_le le_top).contDiffAt (isOpen_Ioi.mem_nhds hz)

/-- Continuity of `mmNonlinearity V K i` on `[0, ∞)` when `Kᵢ > 0`. -/
theorem continuousOn_mmNonlinearity_Ici {n : ℕ} (V : Fin n → ℝ) {K : Fin n → ℝ}
    {i : Fin n} (hK : 0 < K i) :
    ContinuousOn (mmNonlinearity V K i) (Ici 0) :=
  (contDiffOn_mmNonlinearity_Ioi V K i).continuousOn.mono fun _ hz ↦
    mem_Ioi.mpr (by linarith [mem_Ici.mp hz])

/-- Exact first derivative `HasDerivAt` of `mmNonlinearity V K i` on `z > -Kᵢ`. -/
theorem hasDerivAt_mmNonlinearity {n : ℕ} (V K : Fin n → ℝ) (i : Fin n)
    {z : ℝ} (hz : -K i < z) :
    HasDerivAt (mmNonlinearity V K i) (V i * K i / (K i + z) ^ 2) z := by
  have hKz : K i + z ≠ 0 := by linarith
  have hnum : HasDerivAt (fun x ↦ V i * x) (V i * 1) z := (hasDerivAt_id z).const_mul (V i)
  have hden : HasDerivAt (fun x ↦ K i + x) (0 + 1) z :=
    (hasDerivAt_const z (K i)).fun_add (hasDerivAt_id z)
  refine (hnum.div hden hKz).congr_deriv ?_
  field_simp [hKz]
  ring

/-- First derivative formula `φᵢ'(z) = Vᵢ * Kᵢ / (Kᵢ + z)²` for `z > -Kᵢ`. -/
theorem deriv_mmNonlinearity {n : ℕ} (V K : Fin n → ℝ) (i : Fin n) {z : ℝ} (hz : -K i < z) :
    deriv (mmNonlinearity V K i) z = V i * K i / (K i + z) ^ 2 :=
  (hasDerivAt_mmNonlinearity V K i hz).deriv

/-- Exact second derivative `HasDerivAt` of `mmNonlinearity V K i` on `z > -Kᵢ`. -/
theorem hasDerivAt_deriv_mmNonlinearity {n : ℕ} (V K : Fin n → ℝ) (i : Fin n)
    {z : ℝ} (hz : -K i < z) :
    HasDerivAt (deriv (mmNonlinearity V K i)) (-(2 * V i * K i / (K i + z) ^ 3)) z := by
  have hKz : K i + z ≠ 0 := by linarith
  have heq : deriv (mmNonlinearity V K i) =ᶠ[𝓝 z]
      fun x ↦ V i * K i * ((K i + x) ^ 2)⁻¹ := by
    filter_upwards [isOpen_Ioi.mem_nhds hz] with x hx
    rw [deriv_mmNonlinearity V K i hx, div_eq_mul_inv]
  have hden2 : HasDerivAt (fun x ↦ (K i + x) ^ 2) (2 * (K i + z)) z := by
    have hlin : HasDerivAt (fun x ↦ K i + x) 1 z :=
      ((hasDerivAt_const z (K i)).fun_add (hasDerivAt_id z)).congr_deriv (zero_add 1)
    have hmul : HasDerivAt (fun x ↦ (K i + x) * (K i + x)) (1 * (K i + z) + (K i + z) * 1) z :=
      hlin.mul hlin
    have hsq_eq : (fun x ↦ (K i + x) * (K i + x)) = fun x ↦ (K i + x) ^ 2 :=
      funext fun x ↦ (sq (K i + x)).symm
    rw [hsq_eq] at hmul
    exact hmul.congr_deriv (by ring)
  have hinv : HasDerivAt (fun x ↦ ((K i + x) ^ 2)⁻¹)
      (-(2 * (K i + z)) / ((K i + z) ^ 2) ^ 2) z := hden2.inv (pow_ne_zero 2 hKz)
  refine ((hinv.const_mul (V i * K i)).congr_of_eventuallyEq heq).congr_deriv ?_
  field_simp [hKz]

/-- Second derivative formula `φᵢ''(z) = -2 * Vᵢ * Kᵢ / (Kᵢ + z)³` for `z > -Kᵢ`. -/
theorem deriv_deriv_mmNonlinearity {n : ℕ} (V K : Fin n → ℝ) (i : Fin n)
    {z : ℝ} (hz : -K i < z) :
    deriv (deriv (mmNonlinearity V K i)) z = -(2 * V i * K i / (K i + z) ^ 3) :=
  (hasDerivAt_deriv_mmNonlinearity V K i hz).deriv

/-- Every Michaelis–Menten nonlinearity `φᵢ` (`Vᵢ > 0`, `Kᵢ > 0`) is strictly increasing on
`[0, ∞)`. -/
theorem strictMonoOn_mmNonlinearity_Ici {n : ℕ} {V K : Fin n → ℝ} {i : Fin n}
    (hV : 0 < V i) (hK : 0 < K i) :
    StrictMonoOn (mmNonlinearity V K i) (Ici 0) := by
  intro x hx y hy hxy
  have hKx : 0 < K i + x := by linarith [mem_Ici.mp hx]
  have hKy : 0 < K i + y := by linarith [mem_Ici.mp hy]
  rw [← sub_pos, mmNonlinearity_apply, mmNonlinearity_apply]
  have hid : V i * y / (K i + y) - V i * x / (K i + x) =
      V i * K i * (y - x) / ((K i + x) * (K i + y)) := by
    field_simp [hKx.ne', hKy.ne']
    ring
  rw [hid]
  have hsub : 0 < y - x := sub_pos.mpr hxy
  positivity

/-- Every Michaelis–Menten nonlinearity `φᵢ` (`Vᵢ > 0`, `Kᵢ > 0`) is strictly concave on
`[0, ∞)`. -/
theorem strictConcaveOn_mmNonlinearity_Ici {n : ℕ} {V K : Fin n → ℝ} {i : Fin n}
    (hV : 0 < V i) (hK : 0 < K i) :
    StrictConcaveOn ℝ (Ici 0) (mmNonlinearity V K i) := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy α β hα hβ hαβ ↦ ?_⟩
  simp only [smul_eq_mul, mmNonlinearity_apply]
  have hx0 : 0 ≤ x := mem_Ici.mp hx
  have hy0 : 0 ≤ y := mem_Ici.mp hy
  have hKx : 0 < K i + x := by linarith
  have hKy : 0 < K i + y := by linarith
  have hKz : 0 < K i + (α * x + β * y) := by positivity
  rw [← sub_pos]
  have hid : V i * (α * x + β * y) / (K i + (α * x + β * y)) -
      (α * (V i * x / (K i + x)) + β * (V i * y / (K i + y))) =
      V i * K i * α * β * (x - y) ^ 2 /
        ((K i + (α * x + β * y)) * (K i + x) * (K i + y)) := by
    have hβ_eq : β = 1 - α := by linarith
    field_simp [hKx.ne', hKy.ne', hKz.ne']
    subst hβ_eq
    ring
  rw [hid]
  have hsq : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
  positivity

/-! ### 2. Forward invariance, cooperativity, and global entrainment on `[0, ∞)^n` -/

/-- Auxiliary globally continuous extension `z ↦ mmNonlinearity V K i (max z 0)` agreeing with
`mmNonlinearity V K i` on `[0, ∞)`. -/
private noncomputable def mmClamped {n : ℕ} (V K : Fin n → ℝ) (i : Fin n) (z : ℝ) : ℝ :=
  mmNonlinearity V K i (max z 0)

private lemma continuous_mmClamped {n : ℕ} (V : Fin n → ℝ) {K : Fin n → ℝ}
    (hK : ∀ i, 0 < K i) (i : Fin n) :
    Continuous (mmClamped V K i) :=
  (continuousOn_mmNonlinearity_Ici V (hK i)).comp_continuous
    (continuous_id.max continuous_const) fun z ↦ le_max_right z 0

private lemma mmClamped_eq_of_nonneg {n : ℕ} (V K : Fin n → ℝ) (i : Fin n)
    {z : ℝ} (hz : 0 ≤ z) :
    mmClamped V K i z = mmNonlinearity V K i z := by
  simp [mmClamped, max_eq_left hz]

/-- **Forward invariance and uniqueness on `[0, ∞)^n`**: for `Vᵢ ≥ 0`, `Kᵢ > 0`, and nonnegative
continuous input `v` on `[t₀, ∞)`, any forward solution `x` with `x(t₀) ≥ 0` satisfies
`x(t) = cascadeTrajectory a (mmNonlinearity V K) v t₀ (x t₀) t` and `0 ≤ x(t)` for all `t ≥ t₀`,
and `cascadeTrajectory` itself solves the cascade on `[t₀, ∞)`. -/
theorem mmCascade_forward_invariant {n : ℕ} (a : Fin n → ℝ) {V K : Fin n → ℝ}
    (hV : ∀ i, 0 ≤ V i) (hK : ∀ i, 0 < K i) {v : ℝ → ℝ} {t₀ : ℝ}
    (hv_cont : ContinuousOn v (Ici t₀)) (hv_nn : ∀ t ∈ Ici t₀, 0 ≤ v t) :
    (∀ x₀ : Fin n → ℝ, (∀ i, 0 ≤ x₀ i) →
      IsCascadeSolOn a (mmNonlinearity V K) v
        (cascadeTrajectory a (mmNonlinearity V K) v t₀ x₀) (Ici t₀) ∧
      ∀ t ∈ Ici t₀, ∀ i, 0 ≤ cascadeTrajectory a (mmNonlinearity V K) v t₀ x₀ t i) ∧
    (∀ {x : ℝ → Fin n → ℝ}, (∀ i, 0 ≤ x t₀ i) →
      IsCascadeSolOn a (mmNonlinearity V K) v x (Ici t₀) →
      EqOn x (cascadeTrajectory a (mmNonlinearity V K) v t₀ (x t₀)) (Ici t₀) ∧
      ∀ t ∈ Ici t₀, ∀ i, 0 ≤ x t i) := by
  have htraj_ext : ∀ (x₀ : Fin n → ℝ), (∀ i, 0 ≤ x₀ i) → ∀ k : Fin (n + 1),
      ContinuousOn (cascadeTrajectoryExt a (mmNonlinearity V K) v t₀ x₀ k) (Ici t₀) ∧
      ∀ t ∈ Ici t₀, 0 ≤ cascadeTrajectoryExt a (mmNonlinearity V K) v t₀ x₀ k t := by
    intro x₀ hx₀ k
    induction k using Fin.induction with
    | zero => simpa using ⟨hv_cont, hv_nn⟩
    | succ i ih =>
      rw [cascadeTrajectoryExt_succ]
      have hp_c : ContinuousOn
          (fun s ↦ mmNonlinearity V K i
            (cascadeTrajectoryExt a (mmNonlinearity V K) v t₀ x₀ i.castSucc s)) (Ici t₀) :=
        (continuousOn_mmNonlinearity_Ici V (hK i)).comp ih.1 ih.2
      have hp_nn : ∀ s ∈ Ici t₀, 0 ≤ mmNonlinearity V K i
          (cascadeTrajectoryExt a (mmNonlinearity V K) v t₀ x₀ i.castSucc s) :=
        fun s hs ↦ mmNonlinearity_nonneg (hV i) (hK i) (ih.2 s hs)
      refine ⟨fun t ht ↦ (hasDerivWithinAt_scalarFilterIVP_Ici (a i) t₀ (x₀ i) hp_c
        ht).continuousWithinAt,
        fun t ht ↦ scalarFilterIVP_nonneg (hx₀ i) hp_nn ht⟩
  refine ⟨fun x₀ hx₀ ↦ ⟨?_, fun t ht i ↦ (htraj_ext x₀ hx₀ i.succ).2 t ht⟩, ?_⟩
  · intro i t ht
    rw [cascadePredecessorSignal_cascadeTrajectory]
    have hprev := htraj_ext x₀ hx₀ i.castSucc
    have hp_c : ContinuousOn
        (fun s ↦ mmNonlinearity V K i
          (cascadeTrajectoryExt a (mmNonlinearity V K) v t₀ x₀ i.castSucc s)) (Ici t₀) :=
      (continuousOn_mmNonlinearity_Ici V (hK i)).comp hprev.1 hprev.2
    exact hasDerivWithinAt_scalarFilterIVP_Ici (a i) t₀ (x₀ i) hp_c ht
  · intro x hx0 hx_sol
    have hstage : ∀ (m : ℕ) (hm : m < n), ∀ t ∈ Ici t₀,
        x t ⟨m, hm⟩ = cascadeTrajectory a (mmNonlinearity V K) v t₀ (x t₀) t ⟨m, hm⟩ := by
      intro m
      induction m with
      | zero =>
        intro hm t ht
        have hz := hx_sol ⟨0, hm⟩
        simp only [cascadePredecessorSignal_zero _ _ hm] at hz
        have hp_c : ContinuousOn (fun s ↦ mmNonlinearity V K ⟨0, hm⟩ (v s)) (Ici t₀) :=
          (continuousOn_mmNonlinearity_Ici V (hK _)).comp hv_cont hv_nn
        rw [eq_scalarFilterIVP_of_hasDerivWithinAt hp_c hz ht, cascadeTrajectory_def]
        simp
      | succ k ih =>
        intro hm t ht
        have hk : k < n := Nat.lt_of_succ_lt hm
        let ik : Fin n := ⟨k, hk⟩
        let isucc : Fin n := ⟨k + 1, hm⟩
        have hcast : isucc.castSucc = ik.succ := by ext; simp [isucc, ik]
        have hprev := htraj_ext (x t₀) hx0 isucc.castSucc
        have hpred_eq : EqOn (fun s ↦ mmNonlinearity V K isucc (x s ik))
            (fun s ↦ mmNonlinearity V K isucc
              (cascadeTrajectoryExt a (mmNonlinearity V K) v t₀ (x t₀) isucc.castSucc s))
            (Ici t₀) := fun s hs ↦ by
          dsimp only
          rw [hcast, ih hk s hs]; rfl
        have hp_c : ContinuousOn (fun s ↦ mmNonlinearity V K isucc (x s ik)) (Ici t₀) :=
          ((continuousOn_mmNonlinearity_Ici V (hK isucc)).comp hprev.1 hprev.2).congr hpred_eq
        have hz := hx_sol isucc
        simp only [isucc, cascadePredecessorSignal_succ _ _ hm] at hz
        rw [eq_scalarFilterIVP_of_hasDerivWithinAt hp_c hz ht, cascadeTrajectory_def,
          scalarFilterIVP_def, scalarFilterIVP_def]
        congr 1
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht] at hs
        exact congrArg _ (hpred_eq hs.1)
    have heq : EqOn x (cascadeTrajectory a (mmNonlinearity V K) v t₀ (x t₀)) (Ici t₀) := by
      intro t ht; ext ⟨m, hm⟩; exact hstage m hm t ht
    exact ⟨heq, fun t ht i ↦ by rw [heq ht]; exact (htraj_ext (x t₀) hx0 i.succ).2 t ht⟩

/-- **Cooperativity (monotone control system property) of the Michaelis–Menten cascade**: if
`0 ≤ x(t₀) ≤ y(t₀)` coordinatewise and `0 ≤ v(t) ≤ w(t)` on `[t₀, ∞)`, then `0 ≤ x(t) ≤ y(t)`
coordinatewise for all `t ≥ t₀`. -/
theorem mmCascade_cooperative {n : ℕ} (a : Fin n → ℝ) {V K : Fin n → ℝ}
    (hV : ∀ i, 0 < V i) (hK : ∀ i, 0 < K i) {v w : ℝ → ℝ} {t₀ : ℝ}
    (hv_cont : ContinuousOn v (Ici t₀)) (hw_cont : ContinuousOn w (Ici t₀))
    (hv_nn : ∀ t ∈ Ici t₀, 0 ≤ v t) (hvw : ∀ t ∈ Ici t₀, v t ≤ w t)
    {x y : ℝ → Fin n → ℝ} (hx0 : ∀ i, 0 ≤ x t₀ i) (hxy0 : ∀ i, x t₀ i ≤ y t₀ i)
    (hx_sol : IsCascadeSolOn a (mmNonlinearity V K) v x (Ici t₀))
    (hy_sol : IsCascadeSolOn a (mmNonlinearity V K) w y (Ici t₀)) :
    ∀ t ∈ Ici t₀, ∀ i, 0 ≤ x t i ∧ x t i ≤ y t i := by
  have hV_nn : ∀ i, 0 ≤ V i := fun i ↦ (hV i).le
  have hw_nn : ∀ t ∈ Ici t₀, 0 ≤ w t := fun t ht ↦ (hv_nn t ht).trans (hvw t ht)
  have hy0 : ∀ i, 0 ≤ y t₀ i := fun i ↦ (hx0 i).trans (hxy0 i)
  have hx_inv := (mmCascade_forward_invariant a hV_nn hK hv_cont hv_nn).2 hx0 hx_sol
  have hy_inv := (mmCascade_forward_invariant a hV_nn hK hw_cont hw_nn).2 hy0 hy_sol
  have hmono_ext : ∀ k : Fin (n + 1), ∀ t ∈ Ici t₀,
      cascadeTrajectoryExt a (mmNonlinearity V K) v t₀ (x t₀) k t ≤
        cascadeTrajectoryExt a (mmNonlinearity V K) w t₀ (y t₀) k t := by
    intro k
    induction k using Fin.induction with
    | zero => simpa using hvw
    | succ i ih =>
      intro t ht
      rw [cascadeTrajectoryExt_succ, cascadeTrajectoryExt_succ]
      have hmono_φ := (strictMonoOn_mmNonlinearity_Ici (hV i) (hK i)).monotoneOn
      have hxv_nn : ∀ s ∈ Ici t₀,
          0 ≤ cascadeTrajectoryExt a (mmNonlinearity V K) v t₀ (x t₀) i.castSucc s := by
        rcases i with ⟨m, hm⟩
        cases m with
        | zero => simpa using hv_nn
        | succ r =>
          intro s hs
          have hcast : (⟨r + 1, hm⟩ : Fin n).castSucc =
              (⟨r, Nat.lt_of_succ_lt hm⟩ : Fin n).succ := by ext; simp
          rw [hcast]
          exact ((mmCascade_forward_invariant a hV_nn hK hv_cont hv_nn).1 (x t₀) hx0).2 s hs _
      have hyw_nn : ∀ s ∈ Ici t₀,
          0 ≤ cascadeTrajectoryExt a (mmNonlinearity V K) w t₀ (y t₀) i.castSucc s :=
        fun s hs ↦ (hxv_nn s hs).trans (ih s hs)
      have hp1 : ContinuousOn
          (fun s ↦ mmNonlinearity V K i
            (cascadeTrajectoryExt a (mmNonlinearity V K) v t₀ (x t₀) i.castSucc s)) (Ici t₀) := by
        rcases i with ⟨m, hm⟩
        cases m with
        | zero =>
          exact (continuousOn_mmNonlinearity_Ici V (hK _)).comp hv_cont hv_nn
        | succ r =>
          have hcast : (⟨r + 1, hm⟩ : Fin n).castSucc =
              (⟨r, Nat.lt_of_succ_lt hm⟩ : Fin n).succ := by ext; simp
          rw [hcast]
          have hc : ContinuousOn (fun s ↦ x s ⟨r, Nat.lt_of_succ_lt hm⟩) (Ici t₀) :=
            fun s hs ↦ (hx_sol _ s hs).continuousWithinAt
          have hc' : ContinuousOn
              (cascadeTrajectory a (mmNonlinearity V K) v t₀ (x t₀) · ⟨r, _⟩) (Ici t₀) :=
            hc.congr fun s hs ↦ (congrFun (hx_inv.1 hs) _).symm
          exact (continuousOn_mmNonlinearity_Ici V (hK _)).comp hc' fun s hs ↦ by
            have h := hxv_nn s hs
            rw [hcast] at h
            exact h
      have hp2 : ContinuousOn
          (fun s ↦ mmNonlinearity V K i
            (cascadeTrajectoryExt a (mmNonlinearity V K) w t₀ (y t₀) i.castSucc s)) (Ici t₀) := by
        rcases i with ⟨m, hm⟩
        cases m with
        | zero =>
          exact (continuousOn_mmNonlinearity_Ici V (hK _)).comp hw_cont hw_nn
        | succ r =>
          have hcast : (⟨r + 1, hm⟩ : Fin n).castSucc =
              (⟨r, Nat.lt_of_succ_lt hm⟩ : Fin n).succ := by ext; simp
          rw [hcast]
          have hc : ContinuousOn (fun s ↦ y s ⟨r, Nat.lt_of_succ_lt hm⟩) (Ici t₀) :=
            fun s hs ↦ (hy_sol _ s hs).continuousWithinAt
          have hc' : ContinuousOn
              (cascadeTrajectory a (mmNonlinearity V K) w t₀ (y t₀) · ⟨r, _⟩) (Ici t₀) :=
            hc.congr fun s hs ↦ (congrFun (hy_inv.1 hs) _).symm
          exact (continuousOn_mmNonlinearity_Ici V (hK _)).comp hc' fun s hs ↦ by
            have h := hyw_nn s hs
            rw [hcast] at h
            exact h
      exact scalarFilterIVP_mono hp1 hp2 (hxy0 i)
        (fun s hs ↦ hmono_φ (hxv_nn s hs) (hyw_nn s hs) (ih s hs)) ht
  intro t ht i
  refine ⟨hx_inv.2 t ht i, ?_⟩
  rw [hx_inv.1 ht, hy_inv.1 ht]
  exact hmono_ext i.succ t ht

/-- Nonnegativity and continuity of `cascadePeriodicOrbitExt` and nonnegativity of
`cascadeEquilibriumExt` for the Michaelis–Menten cascade under nonnegative `T`-periodic `v`. -/
theorem mmCascade_periodicOrbitExt_nonneg {n : ℕ} {T : ℝ} (hT : 0 < T)
    {a V K : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hV : ∀ i, 0 ≤ V i) (hK : ∀ i, 0 < K i)
    {v : ℝ → ℝ} (hv_cont : Continuous v) (hv_per : Function.Periodic v T)
    (hv_nn : ∀ t, 0 ≤ v t) (k : Fin (n + 1)) :
    Continuous (cascadePeriodicOrbitExt T a (mmNonlinearity V K) v k) ∧
      (∀ t, 0 ≤ cascadePeriodicOrbitExt T a (mmNonlinearity V K) v k t) :=
  cascadePeriodicOrbitExt_mem_of_invariant hT ha (convex_Ici 0)
    (fun i ↦ continuousOn_mmNonlinearity_Ici V (hK i))
    (fun i x hx ↦ mul_nonneg (inv_nonneg.mpr (ha i).le)
      (mmNonlinearity_nonneg (z := x) (hV i) (hK i) hx))
    hv_cont hv_per hv_nn k

/-- Nonnegativity of `cascadeEquilibriumExt` for `c ≥ 0` in the Michaelis–Menten cascade. -/
theorem mmCascade_equilibriumExt_nonneg {n : ℕ} {a V K : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hV : ∀ i, 0 ≤ V i) (hK : ∀ i, 0 < K i)
    {c : ℝ} (hc : 0 ≤ c) (k : Fin (n + 1)) :
    0 ≤ cascadeEquilibriumExt a (mmNonlinearity V K) c k := by
  induction k using Fin.induction with
  | zero => simpa using hc
  | succ i ih =>
    rw [cascadeEquilibriumExt_succ]
    exact mul_nonneg (inv_nonneg.mpr (ha i).le) (mmNonlinearity_nonneg (hV i) (hK i) ih)

/-- **Global asymptotic entrainment of the Michaelis–Menten cascade on `[0, ∞)^n`**: for every
continuous `T`-periodic substrate input `v ≥ 0` (`0 < T`, `aᵢ, Kᵢ > 0`, `Vᵢ ≥ 0`) and every
forward trajectory `x` on `[t₀, ∞)` with `x(t₀) ≥ 0`, `x(t) - γ^v(t) → 0` as `t → ∞`. -/
theorem mmCascade_tendsto_periodicOrbit {n : ℕ} {T t₀ : ℝ} (hT : 0 < T)
    {a V K : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hV : ∀ i, 0 ≤ V i) (hK : ∀ i, 0 < K i)
    {v : ℝ → ℝ} (hv_cont : Continuous v) (hv_per : Function.Periodic v T)
    (hv_nn : ∀ t, 0 ≤ v t) {x : ℝ → Fin n → ℝ} (hx0 : ∀ i, 0 ≤ x t₀ i)
    (hx_sol : IsCascadeSolOn a (mmNonlinearity V K) v x (Ici t₀)) :
    Tendsto (fun t ↦ x t - fun i ↦ cascadePeriodicOrbit T a (mmNonlinearity V K) v i t)
      atTop (𝓝 0) := by
  have hx_nn := ((mmCascade_forward_invariant a hV hK hv_cont.continuousOn
    (fun t _ ↦ hv_nn t)).2 hx0 hx_sol).2
  have hx_clamped : IsCascadeSolOn a (mmClamped V K) v x (Ici t₀) := by
    intro i t ht
    have hpred_nn : 0 ≤ cascadePredecessorSignal v x i t := by
      rcases i with ⟨k, hk⟩
      cases k with
      | zero => simpa using hv_nn t
      | succ r => simpa using hx_nn t ht ⟨r, Nat.lt_of_succ_lt hk⟩
    rw [mmClamped_eq_of_nonneg V K i hpred_nn]
    exact hx_sol i t ht
  have horb_eq : ∀ k : Fin (n + 1),
      cascadePeriodicOrbitExt T a (mmClamped V K) v k =
        cascadePeriodicOrbitExt T a (mmNonlinearity V K) v k := by
    intro k
    induction k using Fin.induction with
    | zero => rfl
    | succ i ih =>
      rw [cascadePeriodicOrbitExt_succ, cascadePeriodicOrbitExt_succ, ih]
      congr 1; ext s
      exact mmClamped_eq_of_nonneg V K i
        ((mmCascade_periodicOrbitExt_nonneg hT ha hV hK hv_cont hv_per hv_nn i.castSucc).2 s)
  have hlim := tendsto_sub_cascadePeriodicOrbit_nhds_zero hT ha (continuous_mmClamped V hK)
    hv_cont hv_per hx_clamped
  refine hlim.congr fun t ↦ ?_
  ext i
  change x t i - cascadePeriodicOrbitExt T a (mmClamped V K) v i.succ t =
    x t i - cascadePeriodicOrbitExt T a (mmNonlinearity V K) v i.succ t
  rw [horb_eq i.succ]

/-! ### 3. Corollary 10: Enzymatic fluctuation penalty -/

/-- Exact pointwise Bregman divergence of `mmNonlinearity V K i` on `(-Kᵢ, ∞)`:
`D_{φᵢ}(x, z) = -(Vᵢ * Kᵢ * (x - z)² / ((Kᵢ + x) * (Kᵢ + z)²))`. -/
theorem bregmanDivergence_mmNonlinearity {n : ℕ} (V K : Fin n → ℝ) (i : Fin n)
    {x z : ℝ} (hx : -K i < x) (hz : -K i < z) :
    bregmanDivergence (mmNonlinearity V K i) x z =
      -(V i * K i * (x - z) ^ 2 / ((K i + x) * (K i + z) ^ 2)) := by
  have hKx : K i + x ≠ 0 := by linarith
  have hKz : K i + z ≠ 0 := by linarith
  rw [bregmanDivergence_def, (hasDerivAt_mmNonlinearity V K i hz).hasFDerivAt.fderiv]
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mmNonlinearity_apply]
  field_simp [hKx, hKz]
  ring

/-- Exact secant gain `Lⱼ(v) = Vⱼ Kⱼ / ((Kⱼ + ⟨γⱼ₋₁^v⟩_T) * (Kⱼ + eⱼ₋₁^{⟨v⟩_T}))`
(`\label{eq:mm-secant-gain}` in Corollary 10) for every nonnegative continuous `T`-periodic `v`. -/
theorem mmCascade_secantGain_eq {n : ℕ} {T : ℝ} (hT : 0 < T)
    {a V K : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hV : ∀ i, 0 ≤ V i) (hK : ∀ i, 0 < K i)
    {v : ℝ → ℝ} (hv_cont : Continuous v) (hv_per : Function.Periodic v T)
    (hv_nn : ∀ t, 0 ≤ v t) (j : Fin n) :
    cascadeSecantGain T a (mmNonlinearity V K) v j =
      V j * K j /
        ((K j + periodicAverage T
            (cascadePeriodicOrbitExt T a (mmNonlinearity V K) v j.castSucc)) *
          (K j + cascadeEquilibriumExt a (mmNonlinearity V K)
            (periodicAverage T v) j.castSucc)) := by
  have horb := mmCascade_periodicOrbitExt_nonneg hT ha hV hK hv_cont hv_per hv_nn j.castSucc
  have hp_nn : 0 ≤ periodicAverage T
      (cascadePeriodicOrbitExt T a (mmNonlinearity V K) v j.castSucc) :=
    periodicAverage_mem_convex hT (convex_Ici 0) horb.1.continuousOn fun t _ ↦ horb.2 t
  have hv_avg_nn : 0 ≤ periodicAverage T v :=
    periodicAverage_mem_convex hT (convex_Ici 0) hv_cont.continuousOn fun t _ ↦ hv_nn t
  have hq_nn : 0 ≤ cascadeEquilibriumExt a (mmNonlinearity V K)
      (periodicAverage T v) j.castSucc :=
    mmCascade_equilibriumExt_nonneg ha hV hK hv_avg_nn j.castSucc
  set p := periodicAverage T (cascadePeriodicOrbitExt T a (mmNonlinearity V K) v j.castSucc)
  set q := cascadeEquilibriumExt a (mmNonlinearity V K) (periodicAverage T v) j.castSucc
  have hKp : 0 < K j + p := by linarith [hK j]
  have hKq : 0 < K j + q := by linarith [hK j]
  rw [cascadeSecantGain_def]
  change dslope (mmNonlinearity V K j) q p = V j * K j / ((K j + p) * (K j + q))
  rcases eq_or_ne p q with hpq | hne
  · rw [hpq, dslope_same, deriv_mmNonlinearity V K j (by linarith [hK j] : -K j < q), sq]
  · rw [dslope_of_ne _ hne, slope_def_field, mmNonlinearity_apply, mmNonlinearity_apply]
    have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
    field_simp [hKp.ne', hKq.ne', hsub]
    ring

/-- Strict positivity `Lⱼ(v) > 0` when `Vᵢ > 0`, `Kᵢ > 0`. -/
theorem mmCascade_secantGain_pos {n : ℕ} {T : ℝ} (hT : 0 < T)
    {a V K : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hV : ∀ i, 0 < V i) (hK : ∀ i, 0 < K i)
    {v : ℝ → ℝ} (hv_cont : Continuous v) (hv_per : Function.Periodic v T)
    (hv_nn : ∀ t, 0 ≤ v t) (j : Fin n) :
    0 < cascadeSecantGain T a (mmNonlinearity V K) v j := by
  have hV_nn : ∀ i, 0 ≤ V i := fun i ↦ (hV i).le
  rw [mmCascade_secantGain_eq hT ha hV_nn hK hv_cont hv_per hv_nn j]
  have horb := mmCascade_periodicOrbitExt_nonneg hT ha hV_nn hK hv_cont hv_per hv_nn j.castSucc
  have hp_nn : 0 ≤ periodicAverage T
      (cascadePeriodicOrbitExt T a (mmNonlinearity V K) v j.castSucc) :=
    periodicAverage_mem_convex hT (convex_Ici 0) horb.1.continuousOn fun t _ ↦ horb.2 t
  have hv_avg_nn : 0 ≤ periodicAverage T v :=
    periodicAverage_mem_convex hT (convex_Ici 0) hv_cont.continuousOn fun t _ ↦ hv_nn t
  have hq_nn : 0 ≤ cascadeEquilibriumExt a (mmNonlinearity V K)
      (periodicAverage T v) j.castSucc :=
    mmCascade_equilibriumExt_nonneg ha hV_nn hK hv_avg_nn j.castSucc
  have hKp : 0 < K j + periodicAverage T
      (cascadePeriodicOrbitExt T a (mmNonlinearity V K) v j.castSucc) := by linarith [hK j]
  have hKq : 0 < K j + cascadeEquilibriumExt a (mmNonlinearity V K)
      (periodicAverage T v) j.castSucc := by linarith [hK j]
  have hVj : 0 < V j := hV j
  have hKj : 0 < K j := hK j
  positivity

/-- Stagewise local Jensen gap identity in Corollary 10:
`Jₖ(v) = -(Vₖ Kₖ / (Kₖ + ⟨γₖ₋₁^v⟩_T)²) * ⟨(γₖ₋₁^v - ⟨γₖ₋₁^v⟩_T)² / (Kₖ + γₖ₋₁^v)⟩_T ≤ 0`. -/
theorem mmCascade_jensenGap_eq {n : ℕ} {T : ℝ} (hT : 0 < T)
    {a V K : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hV : ∀ i, 0 ≤ V i) (hK : ∀ i, 0 < K i)
    {v : ℝ → ℝ} (hv_cont : Continuous v) (hv_per : Function.Periodic v T)
    (hv_nn : ∀ t, 0 ≤ v t) (k : Fin n) :
    cascadeJensenGap T a (mmNonlinearity V K) v k =
      -(V k * K k /
          (K k + periodicAverage T
            (cascadePeriodicOrbitExt T a (mmNonlinearity V K) v k.castSucc)) ^ 2) *
        periodicAverage T (fun t ↦
          (cascadePeriodicOrbitExt T a (mmNonlinearity V K) v k.castSucc t -
            periodicAverage T
              (cascadePeriodicOrbitExt T a (mmNonlinearity V K) v k.castSucc)) ^ 2 /
          (K k + cascadePeriodicOrbitExt T a (mmNonlinearity V K) v k.castSucc t)) ∧
    cascadeJensenGap T a (mmNonlinearity V K) v k ≤ 0 := by
  set u := cascadePeriodicOrbitExt T a (mmNonlinearity V K) v k.castSucc
  have hu := mmCascade_periodicOrbitExt_nonneg hT ha hV hK hv_cont hv_per hv_nn k.castSucc
  have hm_nn : 0 ≤ periodicAverage T u :=
    periodicAverage_mem_convex hT (convex_Ici 0) hu.1.continuousOn fun t _ ↦ hu.2 t
  have hφu_c : Continuous (fun t ↦ mmNonlinearity V K k (u t)) :=
    (continuousOn_mmNonlinearity_Ici V (hK k)).comp_continuous hu.1 hu.2
  have hbreg := cascadeBregmanTerm_eq_jensenGap_of_continuousOn hT a (mmNonlinearity V K) v k
    hu.1.continuousOn (hφu_c.intervalIntegrable 0 T)
  have hfun : (fun t ↦ bregmanDivergence (mmNonlinearity V K k) (u t) (periodicAverage T u)) =
      fun t ↦ (-(V k * K k / (K k + periodicAverage T u) ^ 2)) *
        ((u t - periodicAverage T u) ^ 2 / (K k + u t)) := by
    ext t
    have hKu : K k + u t ≠ 0 := by linarith [hK k, hu.2 t]
    have hKm : K k + periodicAverage T u ≠ 0 := by linarith [hK k]
    rw [bregmanDivergence_mmNonlinearity V K k (by linarith [hK k, hu.2 t])
      (by linarith [hK k])]
    field_simp [hKu, hKm]
  have heq : cascadeJensenGap T a (mmNonlinearity V K) v k =
      -(V k * K k / (K k + periodicAverage T u) ^ 2) *
        periodicAverage T (fun t ↦ (u t - periodicAverage T u) ^ 2 / (K k + u t)) := by
    rw [← hbreg, cascadeBregmanTerm_def]
    change periodicAverage T
      (fun t ↦ bregmanDivergence (mmNonlinearity V K k) (u t) (periodicAverage T u)) = _
    rw [hfun, periodicAverage_const_mul]
  refine ⟨heq, ?_⟩
  rw [heq]
  have hquot_c : Continuous (fun t ↦ (u t - periodicAverage T u) ^ 2 / (K k + u t)) :=
    ((hu.1.sub continuous_const).pow 2).div (continuous_const.add hu.1)
      fun t ↦ by linarith [hK k, hu.2 t]
  have havg_nn : 0 ≤ periodicAverage T
      (fun t ↦ (u t - periodicAverage T u) ^ 2 / (K k + u t)) := by
    have h0 := periodicAverage_mono hT.le intervalIntegrable_const
      (hquot_c.intervalIntegrable 0 T) fun t _ ↦
        div_nonneg (sq_nonneg _) (by linarith [hK k, hu.2 t])
    rwa [periodicAverage_const hT.ne'] at h0
  have hcoef_np : -(V k * K k / (K k + periodicAverage T u) ^ 2) ≤ 0 :=
    neg_nonpos.mpr (div_nonneg (mul_nonneg (hV k) (hK k).le) (sq_nonneg _))
  exact mul_nonpos_of_nonpos_of_nonneg hcoef_np havg_nn

/-- **Exact enzymatic fluctuation-penalty formula** (`\eqref{eq:mm-exact-goe}` in Corollary 10). -/
theorem mmCascade_goe_eq_fluctuation_penalty {n : ℕ} [NeZero n] {T : ℝ} (hT : 0 < T)
    {a V K : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hV : ∀ i, 0 ≤ V i) (hK : ∀ i, 0 < K i)
    {v : ℝ → ℝ} (hv_cont : Continuous v) (hv_per : Function.Periodic v T)
    (hv_nn : ∀ t, 0 ≤ v t) :
    cascadeGOE T a (mmNonlinearity V K) v =
      -∑ k : Fin n, cascadeWeight T a (mmNonlinearity V K) v k *
        (V k * K k /
          (K k + periodicAverage T
            (cascadePeriodicOrbitExt T a (mmNonlinearity V K) v k.castSucc)) ^ 2) *
        periodicAverage T (fun t ↦
          (cascadePeriodicOrbitExt T a (mmNonlinearity V K) v k.castSucc t -
            periodicAverage T
              (cascadePeriodicOrbitExt T a (mmNonlinearity V K) v k.castSucc)) ^ 2 /
          (K k + cascadePeriodicOrbitExt T a (mmNonlinearity V K) v k.castSucc t)) := by
  rw [cascadeGOE_eq_sum_weight_mul_jensenGap_of_continuousOn hT ha (convex_Ici 0)
      (fun i ↦ continuousOn_mmNonlinearity_Ici V (hK i))
      (fun i x hx ↦ mul_nonneg (inv_nonneg.mpr (ha i).le)
        (mmNonlinearity_nonneg (z := x) (hV i) (hK i) hx))
      hv_cont hv_per hv_nn,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [(mmCascade_jensenGap_eq hT ha hV hK hv_cont hv_per hv_nn k).1]
  ring

/-- **Nonpositivity of GOE in the Michaelis–Menten cascade** (`GOE(v) ≤ 0` in Corollary 10). -/
theorem mmCascade_goe_nonpos {n : ℕ} [NeZero n] {T : ℝ} (hT : 0 < T)
    {a V K : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hV : ∀ i, 0 < V i) (hK : ∀ i, 0 < K i)
    {v : ℝ → ℝ} (hv_cont : Continuous v) (hv_per : Function.Periodic v T)
    (hv_nn : ∀ t, 0 ≤ v t) :
    cascadeGOE T a (mmNonlinearity V K) v ≤ 0 := by
  have hV_nn : ∀ i, 0 ≤ V i := fun i ↦ (hV i).le
  rw [cascadeGOE_eq_sum_weight_mul_jensenGap_of_continuousOn hT ha (convex_Ici 0)
    (fun i ↦ continuousOn_mmNonlinearity_Ici V (hK i))
    (fun i x hx ↦ mul_nonneg (inv_nonneg.mpr (ha i).le)
      (mmNonlinearity_nonneg (z := x) (hV_nn i) (hK i) hx))
    hv_cont hv_per hv_nn]
  refine Finset.sum_nonpos fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos ?_
    (mmCascade_jensenGap_eq hT ha hV_nn hK hv_cont hv_per hv_nn k).2
  rw [cascadeWeight_def]
  exact mul_nonneg (inv_nonneg.mpr (ha k).le) (Finset.prod_nonneg fun j _ ↦
    mul_nonneg (inv_nonneg.mpr (ha j).le)
      (mmCascade_secantGain_pos hT ha hV hK hv_cont hv_per hv_nn j).le)

/-- **Strict stagewise mean loss** (`Δₘ(v) < 0` for every stage `m : Fin n`) for any nonconstant
nonnegative continuous `T`-periodic substrate input `v`. -/
theorem mmCascade_displacement_neg_of_nonconstant {n : ℕ} {T : ℝ} (hT : 0 < T)
    {a V K : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hV : ∀ i, 0 < V i) (hK : ∀ i, 0 < K i)
    {v : ℝ → ℝ} (hv_cont : Continuous v) (hv_per : Function.Periodic v T)
    (hv_nn : ∀ t, 0 ≤ v t) (hnc : ∃ t₁ t₂ : ℝ, v t₁ ≠ v t₂) (m : Fin n) :
    cascadeDisplacement T a (mmNonlinearity V K) v m < 0 := by
  have hV_nn : ∀ i, 0 ≤ V i := fun i ↦ (hV i).le
  have horb := mmCascade_periodicOrbitExt_nonneg hT ha hV_nn hK hv_cont hv_per hv_nn
  have hcont : ∀ i : Fin n, Continuous (fun t ↦
      mmNonlinearity V K i
        (cascadePeriodicOrbitExt T a (mmNonlinearity V K) v i.castSucc t)) :=
    fun i ↦ (continuousOn_mmNonlinearity_Ici V (hK i)).comp_continuous
      (horb i.castSucc).1 (horb i.castSucc).2
  rw [cascadeDisplacement_eq_sum_weight_mul_jensenGap_of_continuous hT ha hv_per hcont m]
  have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le m) m.isLt
  let i₀ : Fin n := ⟨0, hn_pos⟩
  have hi₀_mem : i₀ ∈ Finset.Iic m := Finset.mem_Iic.mpr (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
  have hcast0 : i₀.castSucc = 0 := by ext; simp [i₀]
  have hJ0 : cascadeJensenGap T a (mmNonlinearity V K) v i₀ < 0 := by
    refine cascadeJensenGap_neg_of_strictConcaveOn hT a hv_per
      (strictConcaveOn_mmNonlinearity_Ici (hV i₀) (hK i₀))
      (by simpa [hcast0] using hv_cont) (hcont i₀) (by simpa [hcast0] using hv_nn) ?_
    simpa [hcast0] using hnc
  have hW0 : 0 < (a i₀)⁻¹ * ∏ j ∈ Finset.Ioc i₀ m,
      (a j)⁻¹ * cascadeSecantGain T a (mmNonlinearity V K) v j :=
    mul_pos (inv_pos.mpr (ha i₀)) (Finset.prod_pos fun j _ ↦
      mul_pos (inv_pos.mpr (ha j))
        (mmCascade_secantGain_pos hT ha hV hK hv_cont hv_per hv_nn j))
  refine Finset.sum_neg' (fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos ?_
      (mmCascade_jensenGap_eq hT ha hV_nn hK hv_cont hv_per hv_nn k).2)
    ⟨i₀, hi₀_mem, mul_neg_of_pos_of_neg hW0 hJ0⟩
  exact mul_nonneg (inv_nonneg.mpr (ha k).le) (Finset.prod_nonneg fun j _ ↦
    mul_nonneg (inv_nonneg.mpr (ha j).le)
      (mmCascade_secantGain_pos hT ha hV hK hv_cont hv_per hv_nn j).le)

/-- **Strict enzymatic fluctuation penalty** (`\eqref{eq:mm-goe-strict}` in Corollary 10): if `v` is
nonconstant, continuous, nonnegative, and `T`-periodic (`0 < T`), then `GOE(v) < 0`. -/
theorem mmCascade_goe_neg_of_nonconstant {n : ℕ} [NeZero n] {T : ℝ} (hT : 0 < T)
    {a V K : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hV : ∀ i, 0 < V i) (hK : ∀ i, 0 < K i)
    {v : ℝ → ℝ} (hv_cont : Continuous v) (hv_per : Function.Periodic v T)
    (hv_nn : ∀ t, 0 ≤ v t) (hnc : ∃ t₁ t₂ : ℝ, v t₁ ≠ v t₂) :
    cascadeGOE T a (mmNonlinearity V K) v < 0 :=
  mmCascade_displacement_neg_of_nonconstant hT ha hV hK hv_cont hv_per hv_nn hnc
    ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩

/-! ### 4. Example 11, Corollary 12, and Example 13 -/

/-- Decay rates `a = ![1, 1, 1]` of the 3-stage enzymatic cascade in Examples 11 and 13. -/
def mmExampleRates : Fin 3 → ℝ := ![1, 1, 1]

/-- Limiting enzymatic rates `V = ![4, 2, 3]` in Examples 11 and 13. -/
def mmExampleV : Fin 3 → ℝ := ![4, 2, 3]

/-- Michaelis constants `K = ![2, 1, 3 / 2]` in Examples 11 and 13. -/
noncomputable def mmExampleK : Fin 3 → ℝ := ![2, 1, 3 / 2]

/-- Periodic substrate input `u(t) = 1 + (9 / 10) * sin t` (`T = 2 * π`) in Example 11. -/
noncomputable def mmExampleInput (t : ℝ) : ℝ := 1 + (9 / 10 : ℝ) * Real.sin t

private lemma mmExampleRates_pos : ∀ i : Fin 3, 0 < mmExampleRates i := by
  intro i; fin_cases i <;> norm_num [mmExampleRates]

private lemma mmExampleV_pos : ∀ i : Fin 3, 0 < mmExampleV i := by
  intro i; fin_cases i <;> norm_num [mmExampleV]

private lemma mmExampleK_pos : ∀ i : Fin 3, 0 < mmExampleK i := by
  intro i; fin_cases i <;> norm_num [mmExampleK]

/-- Pointwise bounds `0.1 ≤ u(t) ≤ 1.9` for `mmExampleInput` in Example 11. -/
theorem mmExampleInput_bounds (t : ℝ) :
    (1 / 10 : ℝ) ≤ mmExampleInput t ∧ mmExampleInput t ≤ 19 / 10 := by
  dsimp [mmExampleInput]
  exact ⟨by linarith [Real.neg_one_le_sin t], by linarith [Real.sin_le_one t]⟩

/-- Mean substrate concentration `⟨u⟩_{2π} = 1` in Example 11. -/
theorem mmExampleInput_periodicAverage :
    periodicAverage (2 * Real.pi) mmExampleInput = 1 := by
  have hsin_avg : periodicAverage (2 * Real.pi) Real.sin = 0 := by
    simpa using periodicAverage_sin_two_pi_div (ω := 1) one_ne_zero
  have heq : mmExampleInput = cascadePerturbedInput 1 Real.sin (9 / 10) := by
    ext t; simp [mmExampleInput]
  rw [heq]
  exact periodicAverage_cascadePerturbedInput Real.two_pi_pos.ne' 1
    (Real.continuous_sin.intervalIntegrable 0 (2 * Real.pi)) hsin_avg (9 / 10)

/-- Exact constant-feeding equilibrium `e¹ = ![4 / 3, 8 / 7, 48 / 37]` (`\eqref{eq:eqa1}` in
Example 11). -/
theorem mmExample_equilibrium :
    cascadeEquilibrium mmExampleRates (mmNonlinearity mmExampleV mmExampleK) 1 =
      ![(4 / 3 : ℝ), 8 / 7, 48 / 37] := by
  have he0 : cascadeEquilibrium mmExampleRates (mmNonlinearity mmExampleV mmExampleK) 1 0 =
      4 / 3 := by
    rw [cascadeEquilibrium_def]
    norm_num [mmExampleRates, mmExampleV, mmExampleK, mmNonlinearity]
  have he1 : cascadeEquilibrium mmExampleRates (mmNonlinearity mmExampleV mmExampleK) 1 1 =
      8 / 7 := by
    have h := cascadeEquilibrium_succ mmExampleRates (mmNonlinearity mmExampleV mmExampleK)
      (k := 0) (by decide) 1
    change cascadeEquilibrium mmExampleRates (mmNonlinearity mmExampleV mmExampleK) 1 1 =
      (mmExampleRates 1)⁻¹ * mmNonlinearity mmExampleV mmExampleK 1
        (cascadeEquilibrium mmExampleRates (mmNonlinearity mmExampleV mmExampleK) 1 0) at h
    rw [h, he0]
    norm_num [mmExampleRates, mmExampleV, mmExampleK, mmNonlinearity]
  have he2 : cascadeEquilibrium mmExampleRates (mmNonlinearity mmExampleV mmExampleK) 1 2 =
      48 / 37 := by
    have h := cascadeEquilibrium_succ mmExampleRates (mmNonlinearity mmExampleV mmExampleK)
      (k := 1) (by decide) 1
    change cascadeEquilibrium mmExampleRates (mmNonlinearity mmExampleV mmExampleK) 1 2 =
      (mmExampleRates 2)⁻¹ * mmNonlinearity mmExampleV mmExampleK 2
        (cascadeEquilibrium mmExampleRates (mmNonlinearity mmExampleV mmExampleK) 1 1) at h
    rw [h, he1]
    norm_num [mmExampleRates, mmExampleV, mmExampleK, mmNonlinearity]
  ext i
  fin_cases i
  · exact he0
  · exact he1
  · exact he2

/-- Convergence from `x(0) = 0` to the `2π`-periodic limit cycle `γ^u` in Example 11 (Fig. 1). -/
theorem mmExample_tendsto_from_zero :
    let x := cascadeTrajectory mmExampleRates (mmNonlinearity mmExampleV mmExampleK)
      mmExampleInput 0 0
    IsCascadeSolOn mmExampleRates (mmNonlinearity mmExampleV mmExampleK) mmExampleInput x (Ici 0) ∧
    (∀ t ∈ Ici (0 : ℝ), ∀ i : Fin 3, 0 ≤ x t i) ∧
    Tendsto (fun t ↦ x t - fun i ↦
      cascadePeriodicOrbit (2 * Real.pi) mmExampleRates
        (mmNonlinearity mmExampleV mmExampleK) mmExampleInput i t) atTop (𝓝 0) := by
  intro x
  have hu_cont : Continuous mmExampleInput :=
    continuous_const.add (continuous_const.mul Real.continuous_sin)
  have hu_per : Function.Periodic mmExampleInput (2 * Real.pi) :=
    fun t ↦ by simp [mmExampleInput, Real.sin_periodic t]
  have hu_nn : ∀ t, 0 ≤ mmExampleInput t := fun t ↦ by linarith [(mmExampleInput_bounds t).1]
  have hinv := (mmCascade_forward_invariant (t₀ := (0 : ℝ)) mmExampleRates
    (fun i ↦ (mmExampleV_pos i).le) mmExampleK_pos hu_cont.continuousOn
    (fun t _ ↦ hu_nn t)).1 0 (fun i ↦ by simp)
  have hx0 : ∀ i : Fin 3, 0 ≤ x 0 i := by simp [x]
  exact ⟨hinv.1, hinv.2, mmCascade_tendsto_periodicOrbit Real.two_pi_pos mmExampleRates_pos
    (fun i ↦ (mmExampleV_pos i).le) mmExampleK_pos hu_cont hu_per hu_nn hx0 hinv.1⟩

/-- Stagewise strict inequalities `⟨γᵢ^u⟩_{2π} < eᵢ^{⟨u⟩}` for `i = 1, 2, 3` and `GOE(u) < 0` in
Example 11. -/
theorem mmExample_stage_averages_lt_and_goe_neg :
    (∀ i : Fin 3,
      periodicAverage (2 * Real.pi)
        (cascadePeriodicOrbit (2 * Real.pi) mmExampleRates
          (mmNonlinearity mmExampleV mmExampleK) mmExampleInput i) <
      cascadeEquilibrium mmExampleRates (mmNonlinearity mmExampleV mmExampleK) 1 i) ∧
    cascadeGOE (2 * Real.pi) mmExampleRates (mmNonlinearity mmExampleV mmExampleK)
      mmExampleInput < 0 := by
  have hu_cont : Continuous mmExampleInput :=
    continuous_const.add (continuous_const.mul Real.continuous_sin)
  have hu_per : Function.Periodic mmExampleInput (2 * Real.pi) :=
    fun t ↦ by simp [mmExampleInput, Real.sin_periodic t]
  have hu_nn : ∀ t, 0 ≤ mmExampleInput t := fun t ↦ by linarith [(mmExampleInput_bounds t).1]
  have hnc : ∃ t₁ t₂ : ℝ, mmExampleInput t₁ ≠ mmExampleInput t₂ := by
    refine ⟨0, Real.pi / 2, ?_⟩
    norm_num [mmExampleInput]
  have hdisp := mmCascade_displacement_neg_of_nonconstant Real.two_pi_pos mmExampleRates_pos
    mmExampleV_pos mmExampleK_pos hu_cont hu_per hu_nn hnc
  refine ⟨fun i ↦ ?_, mmCascade_goe_neg_of_nonconstant Real.two_pi_pos mmExampleRates_pos
    mmExampleV_pos mmExampleK_pos hu_cont hu_per hu_nn hnc⟩
  have hi := hdisp i
  rw [cascadeDisplacement_def, mmExampleInput_periodicAverage, sub_neg] at hi
  exact hi

/-- Second-derivative curvature coefficient
`dₖ = -2 Vₖ Kₖ / (Kₖ + eₖ₋₁^{a₀})³` in `\eqref{eq:rhoke}` (Corollary 12). -/
noncomputable def mmCurvature {n : ℕ} (a V K : Fin n → ℝ) (a₀ : ℝ) (k : Fin n) : ℝ :=
  -(2 * V k * K k / (K k + cascadeEquilibriumExt a (mmNonlinearity V K) a₀ k.castSucc) ^ 3)

/-- Explicit formula `\eqref{eq:rhoke}` for `cascadeDiffGain` in the Michaelis–Menten cascade
around any nonnegative mean input `a₀ ≥ 0`. -/
theorem mmCascade_diffGain_eq {n : ℕ} {a V K : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hV : ∀ i, 0 ≤ V i) (hK : ∀ i, 0 < K i)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (k : Fin n) :
    cascadeDiffGain a (mmNonlinearity V K) a₀ k =
      (a k)⁻¹ * ∏ j ∈ Finset.Ioi k,
        (a j)⁻¹ * (V j * K j /
          (K j + cascadeEquilibriumExt a (mmNonlinearity V K) a₀ j.castSucc) ^ 2) := by
  rw [cascadeDiffGain_def]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have he_nn := mmCascade_equilibriumExt_nonneg ha hV hK ha₀ j.castSucc
  rw [deriv_mmNonlinearity V K j (by linarith [hK j])]

/-- Identification of `φₖ''(eₖ₋₁^{a₀})` with `mmCurvature a V K a₀ k` for `a₀ ≥ 0`. -/
theorem mmCascade_deriv_deriv_eq_mmCurvature {n : ℕ} {a V K : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hV : ∀ i, 0 ≤ V i) (hK : ∀ i, 0 < K i)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (k : Fin n) :
    deriv (deriv (mmNonlinearity V K k))
      (cascadeEquilibriumExt a (mmNonlinearity V K) a₀ k.castSucc) =
      mmCurvature a V K a₀ k := by
  have he_nn := mmCascade_equilibriumExt_nonneg ha hV hK ha₀ k.castSucc
  exact deriv_deriv_mmNonlinearity V K k (by linarith [hK k])

/-- **Second-order asymptotic formula for GOE in the Michaelis–Menten cascade** (Corollary 12):
for `v_ε(t) = a₀ + ε w(t)` (`a₀ ≥ 0`, `w` continuous, `T`-periodic, `⟨w⟩_T = 0`),
`GOE(v_ε) - (ε² / 2) * ∑ k, ρₖ * dₖ * cₖ₋₁ = O(ε³)` as `ε → 0`. -/
theorem mmCascade_goe_secondOrder_isBigO {n : ℕ} [NeZero n] {T : ℝ} (hT : 0 < T)
    {a V K : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hV : ∀ i, 0 ≤ V i) (hK : ∀ i, 0 < K i)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀) {w : ℝ → ℝ} (hw_cont : Continuous w)
    (hw_per : Function.Periodic w T) (hw_avg : periodicAverage T w = 0) :
    (fun ε ↦ cascadeGOE T a (mmNonlinearity V K) (cascadePerturbedInput a₀ w ε) -
      (ε ^ 2 / 2) * ∑ k : Fin n,
        cascadeDiffGain a (mmNonlinearity V K) a₀ k * mmCurvature a V K a₀ k *
          cascadeFluctuationEnergy T a (mmNonlinearity V K) a₀ w k.castSucc) =O[𝓝 0]
      fun ε ↦ ε ^ 3 := by
  have hφ_cd : ∀ i : Fin n, ContDiffAt ℝ 3 (mmNonlinearity V K i)
      (cascadeEquilibriumExt a (mmNonlinearity V K) a₀ i.castSucc) := fun i ↦ by
    have he_nn := mmCascade_equilibriumExt_nonneg ha hV hK ha₀ i.castSucc
    exact contDiffAt_mmNonlinearity V K i 3 (by linarith [hK i])
  have hbigO := cascadeGOE_secondOrder_isBigO_of_contDiffAt hT ha hφ_cd hw_cont hw_per hw_avg
  refine hbigO.congr_left fun ε ↦ ?_
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mmCascade_deriv_deriv_eq_mmCurvature ha hV hK ha₀ k]

/-- Exact rational differential gains `ρ₁, ρ₂, ρ₃` and curvatures `d₁, d₂, d₃` in Example 13
(lines 1906–1921). -/
theorem mmExample_diffGains_and_curvatures :
    cascadeDiffGain mmExampleRates (mmNonlinearity mmExampleV mmExampleK) 1 0 = (18 / 37 : ℝ) ^ 2 ∧
    cascadeDiffGain mmExampleRates (mmNonlinearity mmExampleV mmExampleK) 1 1 =
      (9 / 2 : ℝ) * (14 / 37) ^ 2 ∧
    cascadeDiffGain mmExampleRates (mmNonlinearity mmExampleV mmExampleK) 1 2 = 1 ∧
    mmCurvature mmExampleRates mmExampleV mmExampleK 1 0 = -(16 / 27 : ℝ) ∧
    mmCurvature mmExampleRates mmExampleV mmExampleK 1 1 = -4 * (3 / 7 : ℝ) ^ 3 ∧
    mmCurvature mmExampleRates mmExampleV mmExampleK 1 2 = -9 * (14 / 37 : ℝ) ^ 3 := by
  have hV_nn : ∀ i, 0 ≤ mmExampleV i := fun i ↦ (mmExampleV_pos i).le
  have he_vec := mmExample_equilibrium
  have he0 : cascadeEquilibriumExt mmExampleRates (mmNonlinearity mmExampleV mmExampleK) 1 0 =
      1 := rfl
  have he1 : cascadeEquilibriumExt mmExampleRates (mmNonlinearity mmExampleV mmExampleK) 1 1 =
      4 / 3 := congrFun he_vec 0
  have he2 : cascadeEquilibriumExt mmExampleRates (mmNonlinearity mmExampleV mmExampleK) 1 2 =
      8 / 7 := congrFun he_vec 1
  have hρ0 : cascadeDiffGain mmExampleRates (mmNonlinearity mmExampleV mmExampleK) 1 0 =
      (18 / 37 : ℝ) ^ 2 := by
    rw [mmCascade_diffGain_eq mmExampleRates_pos hV_nn mmExampleK_pos zero_le_one 0]
    have hIoi : Finset.Ioi (0 : Fin 3) = {1, 2} := by ext j; fin_cases j <;> simp
    rw [hIoi, Finset.prod_pair (by decide)]
    change (mmExampleRates 0)⁻¹ *
      (((mmExampleRates 1)⁻¹ * (mmExampleV 1 * mmExampleK 1 /
          (mmExampleK 1 + cascadeEquilibriumExt mmExampleRates
            (mmNonlinearity mmExampleV mmExampleK) 1 1) ^ 2)) *
        ((mmExampleRates 2)⁻¹ * (mmExampleV 2 * mmExampleK 2 /
          (mmExampleK 2 + cascadeEquilibriumExt mmExampleRates
            (mmNonlinearity mmExampleV mmExampleK) 1 2) ^ 2))) = _
    rw [he1, he2]
    norm_num [mmExampleRates, mmExampleV, mmExampleK]
  have hρ1 : cascadeDiffGain mmExampleRates (mmNonlinearity mmExampleV mmExampleK) 1 1 =
      (9 / 2 : ℝ) * (14 / 37) ^ 2 := by
    rw [mmCascade_diffGain_eq mmExampleRates_pos hV_nn mmExampleK_pos zero_le_one 1]
    have hIoi : Finset.Ioi (1 : Fin 3) = {2} := by ext j; fin_cases j <;> simp
    rw [hIoi, Finset.prod_singleton]
    change (mmExampleRates 1)⁻¹ * ((mmExampleRates 2)⁻¹ * (mmExampleV 2 * mmExampleK 2 /
      (mmExampleK 2 + cascadeEquilibriumExt mmExampleRates
        (mmNonlinearity mmExampleV mmExampleK) 1 2) ^ 2)) = _
    rw [he2]
    norm_num [mmExampleRates, mmExampleV, mmExampleK]
  have hρ2 : cascadeDiffGain mmExampleRates (mmNonlinearity mmExampleV mmExampleK) 1 2 = 1 := by
    rw [mmCascade_diffGain_eq mmExampleRates_pos hV_nn mmExampleK_pos zero_le_one 2]
    have hIoi : Finset.Ioi (2 : Fin 3) = ∅ := by ext j; fin_cases j <;> simp
    rw [hIoi, Finset.prod_empty]
    norm_num [mmExampleRates]
  have hd0 : mmCurvature mmExampleRates mmExampleV mmExampleK 1 0 = -(16 / 27 : ℝ) := by
    dsimp [mmCurvature]
    change -(2 * mmExampleV 0 * mmExampleK 0 /
      (mmExampleK 0 + cascadeEquilibriumExt mmExampleRates
        (mmNonlinearity mmExampleV mmExampleK) 1 0) ^ 3) = _
    rw [he0]
    norm_num [mmExampleV, mmExampleK]
  have hd1 : mmCurvature mmExampleRates mmExampleV mmExampleK 1 1 = -4 * (3 / 7 : ℝ) ^ 3 := by
    dsimp [mmCurvature]
    change -(2 * mmExampleV 1 * mmExampleK 1 /
      (mmExampleK 1 + cascadeEquilibriumExt mmExampleRates
        (mmNonlinearity mmExampleV mmExampleK) 1 1) ^ 3) = _
    rw [he1]
    norm_num [mmExampleV, mmExampleK]
  have hd2 : mmCurvature mmExampleRates mmExampleV mmExampleK 1 2 = -9 * (14 / 37 : ℝ) ^ 3 := by
    dsimp [mmCurvature]
    change -(2 * mmExampleV 2 * mmExampleK 2 /
      (mmExampleK 2 + cascadeEquilibriumExt mmExampleRates
        (mmNonlinearity mmExampleV mmExampleK) 1 2) ^ 3) = _
    rw [he2]
    norm_num [mmExampleV, mmExampleK]
  exact ⟨hρ0, hρ1, hρ2, hd0, hd1, hd2⟩

/-- Second-order `O(ε³)` expansion, strict negativity of the quadratic coefficient, and strict
negativity `GOE(v_ε) < 0` across `ε ∈ [0.01, 1]` for `v_ε(t) = 1 + ε sin t` in Example 13. -/
theorem mmExample_secondOrder_expansion_and_neg :
    let φ := mmNonlinearity mmExampleV mmExampleK
    ((fun ε ↦ cascadeGOE (2 * Real.pi) mmExampleRates φ (cascadePerturbedInput 1 Real.sin ε) -
      (ε ^ 2 / 2) * ∑ k : Fin 3,
        cascadeDiffGain mmExampleRates φ 1 k *
          mmCurvature mmExampleRates mmExampleV mmExampleK 1 k *
          cascadeFluctuationEnergy (2 * Real.pi) mmExampleRates φ 1 Real.sin k.castSucc) =O[𝓝 0]
      fun ε ↦ ε ^ 3) ∧
    (1 / 2 : ℝ) * ∑ k : Fin 3,
      cascadeDiffGain mmExampleRates φ 1 k *
        mmCurvature mmExampleRates mmExampleV mmExampleK 1 k *
        cascadeFluctuationEnergy (2 * Real.pi) mmExampleRates φ 1 Real.sin k.castSucc < 0 ∧
    ∀ ε ∈ Icc (1 / 100 : ℝ) 1,
      cascadeGOE (2 * Real.pi) mmExampleRates φ (cascadePerturbedInput 1 Real.sin ε) < 0 := by
  intro φ
  have hV_nn : ∀ i, 0 ≤ mmExampleV i := fun i ↦ (mmExampleV_pos i).le
  have hsin_avg : periodicAverage (2 * Real.pi) Real.sin = 0 := by
    simpa using periodicAverage_sin_two_pi_div (ω := 1) one_ne_zero
  have hbigO := mmCascade_goe_secondOrder_isBigO Real.two_pi_pos mmExampleRates_pos hV_nn
    mmExampleK_pos zero_le_one Real.continuous_sin Real.sin_periodic hsin_avg
  obtain ⟨hρ0, hρ1, hρ2, hd0, hd1, hd2⟩ := mmExample_diffGains_and_curvatures
  have hc0 : cascadeFluctuationEnergy (2 * Real.pi) mmExampleRates φ 1 Real.sin 0 = 1 / 2 := by
    rw [cascadeFluctuationEnergy_zero]
    simpa using periodicAverage_sin_sq_two_pi_div (ω := 1) one_ne_zero
  refine ⟨hbigO, ?_, ?_⟩
  · have hφ_cd : ∀ j : Fin 3, ContDiffAt ℝ 3 (φ j)
        (cascadeEquilibriumExt mmExampleRates φ 1 j.castSucc) := fun j ↦ by
      have he_nn := mmCascade_equilibriumExt_nonneg mmExampleRates_pos hV_nn mmExampleK_pos
        zero_le_one j.castSucc
      exact contDiffAt_mmNonlinearity mmExampleV mmExampleK j 3 (by linarith [mmExampleK_pos j])
    have hr0_c : Continuous (cascadeFirstSensitivity (2 * Real.pi) mmExampleRates φ 1 Real.sin 0) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (hasDerivAt_cascadeFirstSensitivity_zero Real.two_pi_pos mmExampleRates_pos hφ_cd
          Real.continuous_sin Real.sin_periodic (by decide) t).continuousAt
    have hr1_c : Continuous (cascadeFirstSensitivity (2 * Real.pi) mmExampleRates φ 1 Real.sin 1) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (hasDerivAt_cascadeFirstSensitivity_succ Real.two_pi_pos mmExampleRates_pos hφ_cd
          Real.continuous_sin Real.sin_periodic (k := 0) (by decide) t).continuousAt
    have hc1_nn : 0 ≤ cascadeFluctuationEnergy (2 * Real.pi) mmExampleRates φ 1 Real.sin 1 := by
      change 0 ≤ cascadeFluctuationEnergy (2 * Real.pi) mmExampleRates φ 1 Real.sin
        (0 : Fin 3).succ
      rw [cascadeFluctuationEnergy_succ]
      have h0 := periodicAverage_mono Real.two_pi_pos.le intervalIntegrable_const
        ((hr0_c.pow 2).intervalIntegrable 0 (2 * Real.pi)) fun t _ ↦ sq_nonneg _
      rwa [periodicAverage_const Real.two_pi_pos.ne'] at h0
    have hc2_nn : 0 ≤ cascadeFluctuationEnergy (2 * Real.pi) mmExampleRates φ 1 Real.sin 2 := by
      change 0 ≤ cascadeFluctuationEnergy (2 * Real.pi) mmExampleRates φ 1 Real.sin
        (1 : Fin 3).succ
      rw [cascadeFluctuationEnergy_succ]
      have h0 := periodicAverage_mono Real.two_pi_pos.le intervalIntegrable_const
        ((hr1_c.pow 2).intervalIntegrable 0 (2 * Real.pi)) fun t _ ↦ sq_nonneg _
      rwa [periodicAverage_const Real.two_pi_pos.ne'] at h0
    rw [Fin.sum_univ_three]
    have h0_cast : (0 : Fin 3).castSucc = 0 := rfl
    have h1_cast : (1 : Fin 3).castSucc = 1 := rfl
    have h2_cast : (2 : Fin 3).castSucc = 2 := rfl
    rw [h0_cast, h1_cast, h2_cast, hρ0, hρ1, hρ2, hd0, hd1, hd2, hc0]
    nlinarith [hc1_nn, hc2_nn]
  · intro ε hε
    have hε_pos : 0 < ε := lt_of_lt_of_le (by norm_num) hε.1
    have hε_le1 : ε ≤ 1 := hε.2
    have hv_cont : Continuous (cascadePerturbedInput 1 Real.sin ε) :=
      continuous_const.add (continuous_const.mul Real.continuous_sin)
    have hv_per : Function.Periodic (cascadePerturbedInput 1 Real.sin ε) (2 * Real.pi) :=
      periodic_cascadePerturbedInput 1 Real.sin_periodic ε
    have hv_nn : ∀ t, 0 ≤ cascadePerturbedInput 1 Real.sin ε t := fun t ↦ by
      rw [cascadePerturbedInput_apply]
      nlinarith [Real.neg_one_le_sin t]
    have hnc : ∃ t₁ t₂ : ℝ, cascadePerturbedInput 1 Real.sin ε t₁ ≠
        cascadePerturbedInput 1 Real.sin ε t₂ := by
      refine ⟨0, Real.pi / 2, ?_⟩
      simp [hε_pos.ne']
    exact mmCascade_goe_neg_of_nonconstant Real.two_pi_pos mmExampleRates_pos mmExampleV_pos
      mmExampleK_pos hv_cont hv_per hv_nn hnc

end Papers.arxiv_2608_15214
