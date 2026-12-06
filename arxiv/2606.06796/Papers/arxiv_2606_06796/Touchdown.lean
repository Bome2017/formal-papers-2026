module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Ichida, Kyoichi Kakuno, Daisuke Yamane,
   "Dynamics and structure of pull-in and touchdown behavior in parallel-plate electrostatic
   MEMS actuators via geometric approaches", arXiv:2606.06796, https://arxiv.org/abs/2606.06796.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2606_06796.Equilibria
public import Papers.arxiv_2606_06796.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Time Touchdown and Blow-Up Asymptotics for Electrostatic MEMS Actuators

This file proves finite-time touchdown (quench), strict positivity of the velocity on `(0, t_+)`,
uniform upper bounds on existence times, velocity blow-up, and the exact `(t_+ - t)^(2/3)`
asymptotic near touchdown for the parallel-plate electrostatic MEMS actuator model under
standard Lean axioms.

## Main declarations

* `touchdownLeadingCoeff`: explicit leading coefficient
  `A = (9 ε₀ S V^2 / (4 m))^(1/3)` in the asymptotic `g - x(t) ~ A (t_+ - t)^(2/3)`.
* `criticalPhi`: unified critical gap value (`2g/3` for `b = 0`, `hardCriticalPhi` for `b > 0`,
  `softCriticalPhi` for `b < 0`).
* `IsMemsPhaseSolution.vel_pos_of_pullbackPolyF_pos`,
  `IsMemsPhaseSolution.momentum_lower_bound`, `IsMemsPhaseSolution.time_le_of_pullbackPolyF_ge`:
  nullcline invariance (`v > 0`, equivalently `ψ < 0` on `(0, T)`), the differential inequality
  `m v(t) + c x(t) ≥ (m_F / g^2) t`, and the resulting uniform upper bound on `T`.
* `IsMemsSolution.tendsto_deriv_atTop_of_tendsto_gap`,
  `IsMemsSolution.touchdown_asymptotic_of_tendsto_gap`:
  dissipation-bounded energy lower bound via `∫ v^2 ds < ∞`, velocity blow-up `x'(t) → +∞`, and
  the exact `(t_+ - t)^(2/3)` asymptotic for any solution approaching `g` in finite time.
* `theorem_2_1_i`, `theorem_2_1_i_of_pullInVoltage_lt`:
  linear-spring (`b = 0`, `K > 0` / `V > V*`) finite-time touchdown and asymptotic.
* `theorem_2_2_i_hard`, `theorem_2_2_i_soft`, `theorem_2_2_i`, `theorem_touchdown_unified`:
  nonlinear-spring (`b > 0`, `b < 0`, `b ≠ 0`, and unified `b : ℝ`) finite-time touchdown and
  asymptotic under positivity of `F(φ*)`.

## Source correspondence

* Section 2 (Theorem 2.2(i) `thm:IKYsh-mr1`, `(2.1)`, Theorem 2.3(i) `thm:IKYsh-mr2`):
  `touchdownLeadingCoeff`, `theorem_2_1_i`, `theorem_2_2_i_hard`, `theorem_2_2_i_soft`,
  `theorem_2_2_i`, `theorem_touchdown_unified`.
* Subsections 4.5 and 5.3 (`sub:IKYsh-d5`, `sub:IKYsh-dib3`): nullcline velocity positivity and
  finite-time approach `x(t) → g`.
* Subsections 6.1 and 6.2 (`sub:IKYsh-pro1`, `sub:IKYsh-pro2`): finite touchdown time `t_+ < ∞`,
  velocity blow-up, and `(t_+ - t)^(2/3)` asymptotic.

## Formalization Notes

* As formalized in `Papers/arxiv_2606_06796/Equilibria.lean`, Section 2 claims uniqueness of the
  root `φ*` of `G(φ) = 0` on `(0, g)` for all `b ≠ 0`; for `b = -β < 0`, uniqueness holds
  unconditionally on `(2g/3, g)` (and on `(0, g)` when `β g^2 ≤ k`). Accordingly, `theorem_2_2_i`
  and `theorem_2_2_i_soft` specify the root on `(2g/3, g)` when `b < 0`.
-/

namespace Papers.arxiv_2606_06796

public section

open Filter Set Asymptotics
open scoped Topology

/-! ### 1. Leading asymptotic coefficient, critical gap value, and polynomial lower bounds -/

/-- Explicit leading coefficient `A = (9 ε₀ S V^2 / (4 m))^(1/3)` in the asymptotic
`g - x(t) ~ A (t_+ - t)^(2/3)` as `t → t_+^-`. -/
@[nolint defsWithUnderscore]
noncomputable def touchdownLeadingCoeff (m ε₀ S V : ℝ) : ℝ :=
  (9 * ε₀ * S * V ^ 2 / (4 * m)) ^ (1 / 3 : ℝ)

/-- Definitional unfolding for `touchdownLeadingCoeff`. -/
theorem touchdownLeadingCoeff_def (m ε₀ S V : ℝ) :
    touchdownLeadingCoeff m ε₀ S V = (9 * ε₀ * S * V ^ 2 / (4 * m)) ^ (1 / 3 : ℝ) := by rfl

/-- Positivity of `touchdownLeadingCoeff` under positive parameters. -/
theorem touchdownLeadingCoeff_pos {m ε₀ S V : ℝ}
    (hm : 0 < m) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V) :
    0 < touchdownLeadingCoeff m ε₀ S V := by
  rw [touchdownLeadingCoeff_def]
  exact Real.rpow_pos_of_pos (by positivity) _

/-- Cube of `touchdownLeadingCoeff`. -/
theorem touchdownLeadingCoeff_pow_three {m ε₀ S V : ℝ}
    (hm : 0 ≤ m) (hε₀ : 0 ≤ ε₀) (hS : 0 ≤ S) :
    touchdownLeadingCoeff m ε₀ S V ^ 3 = 9 * ε₀ * S * V ^ 2 / (4 * m) := by
  rw [touchdownLeadingCoeff_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

/-- Equivalence between `touchdownLeadingCoeff` and `((3/2) * sqrt(ε₀ S V^2 / m))^(2/3)`. -/
theorem touchdownLeadingCoeff_eq_rpow_two_thirds {m ε₀ S V : ℝ}
    (hm : 0 ≤ m) (hε₀ : 0 ≤ ε₀) (hS : 0 ≤ S) :
    touchdownLeadingCoeff m ε₀ S V =
      ((3 / 2 : ℝ) * Real.sqrt (ε₀ * S * V ^ 2 / m)) ^ (2 / 3 : ℝ) := by
  have hnonneg : 0 ≤ (3 / 2 : ℝ) * Real.sqrt (ε₀ * S * V ^ 2 / m) := by positivity
  have hsq : ((3 / 2 : ℝ) * Real.sqrt (ε₀ * S * V ^ 2 / m)) ^ (2 : ℝ) =
      9 * ε₀ * S * V ^ 2 / (4 * m) := by
    rw [Real.rpow_two, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [touchdownLeadingCoeff_def, ← hsq, ← Real.rpow_mul hnonneg]
  norm_num

/-- Unified critical gap value `φ*`: `2g/3` for `b = 0`, `hardCriticalPhi` for `b > 0`, and
`softCriticalPhi` for `b < 0`. -/
@[nolint defsWithUnderscore]
noncomputable def criticalPhi (b k g : ℝ) : ℝ :=
  if b = 0 then 2 * g / 3
  else if 0 < b then hardCriticalPhi b k g
  else softCriticalPhi (-b) k g

/-- Definitional unfolding for `criticalPhi`. -/
theorem criticalPhi_def (b k g : ℝ) :
    criticalPhi b k g =
      if b = 0 then 2 * g / 3
      else if 0 < b then hardCriticalPhi b k g
      else softCriticalPhi (-b) k g := by rfl

@[simp]
theorem criticalPhi_zero (k g : ℝ) : criticalPhi 0 k g = 2 * g / 3 := by
  simp [criticalPhi_def]

theorem criticalPhi_pos {b k g : ℝ} (hb : 0 < b) :
    criticalPhi b k g = hardCriticalPhi b k g := by
  simp [criticalPhi_def, hb.ne', hb]

theorem criticalPhi_neg {b k g : ℝ} (hb : b < 0) :
    criticalPhi b k g = softCriticalPhi (-b) k g := by
  simp [criticalPhi_def, hb.ne, hb.not_gt]

/-- The unified critical gap value lies in `(0, g)` for all `b : ℝ` when `k, g > 0`. -/
theorem criticalPhi_mem_Ioo {b k g : ℝ} (hk : 0 < k) (hg : 0 < g) :
    criticalPhi b k g ∈ Ioo 0 g := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [criticalPhi_neg hb]
    have hmem := softCriticalPhi_mem_Ioo (neg_pos.mpr hb) hk hg
    exact ⟨by linarith [hmem.1], hmem.2⟩
  · rw [criticalPhi_zero]; exact ⟨by linarith, by linarith⟩
  · rw [criticalPhi_pos hb]; exact hardCriticalPhi_mem_Ioo hb hk hg

/-- The unified critical gap value is a root of `pullbackPolyG b k g`. -/
theorem pullbackPolyG_criticalPhi {b k g : ℝ} (hk : 0 < k) (hg : 0 < g) :
    pullbackPolyG b k g (criticalPhi b k g) = 0 := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [criticalPhi_neg hb]
    simpa only [neg_neg] using pullbackPolyG_softCriticalPhi (neg_pos.mpr hb) hk hg
  · rw [criticalPhi_zero, pullbackPolyG_two_thirds]; ring
  · rw [criticalPhi_pos hb]; exact pullbackPolyG_hardCriticalPhi hb hk hg

/-- For `b = 0`, `pullbackPolyF 0 k g ε₀ S V (2g/3) = m * linearPullInConst m k g ε₀ S V`. -/
theorem pullbackPolyF_two_thirds_eq_mul_linearPullInConst {m : ℝ} (hm : m ≠ 0)
    (k g ε₀ S V : ℝ) :
    pullbackPolyF 0 k g ε₀ S V (2 * g / 3) = m * linearPullInConst m k g ε₀ S V := by
  rw [pullbackPolyF_two_thirds_linear, linearPullInConst_def]
  field_simp [hm]

/-- Continuity of `pullbackPolyF b k g ε₀ S V` on `ℝ`. -/
theorem continuous_pullbackPolyF (b k g ε₀ S V : ℝ) :
    Continuous (fun φ ↦ pullbackPolyF b k g ε₀ S V φ) :=
  continuous_iff_continuousAt.mpr fun φ ↦
    (hasDerivAt_pullbackPolyF b k g ε₀ S V φ).continuousAt

/-- A strictly positive continuous polynomial `pullbackPolyF` on `[0, g]` admits a strictly
positive uniform lower bound `m_F > 0`. -/
theorem exists_pos_le_pullbackPolyF_Icc {b k g ε₀ S V : ℝ} (hg : 0 ≤ g)
    (hF : ∀ φ ∈ Icc 0 g, 0 < pullbackPolyF b k g ε₀ S V φ) :
    ∃ mF > 0, ∀ φ ∈ Icc 0 g, mF ≤ pullbackPolyF b k g ε₀ S V φ := by
  obtain ⟨φ₀, hφ₀_mem, hφ₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hg⟩
    (continuous_pullbackPolyF b k g ε₀ S V).continuousOn
  exact ⟨pullbackPolyF b k g ε₀ S V φ₀, hF φ₀ hφ₀_mem, fun φ hφ ↦ hφ₀_min hφ⟩

/-- Positivity of `pullbackPolyF` at the unified critical value implies positivity on all of
`[0, g]`. -/
theorem pullbackPolyF_pos_of_criticalPhi_pos {b k g ε₀ S V : ℝ}
    (hk : 0 < k) (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hF : 0 < pullbackPolyF b k g ε₀ S V (criticalPhi b k g)) :
    ∀ φ ∈ Icc 0 g, 0 < pullbackPolyF b k g ε₀ S V φ := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [criticalPhi_neg hb] at hF
    have hF' : 0 < pullbackPolyF (-(-b)) k g ε₀ S V (softCriticalPhi (-b) k g) := by
      simpa only [neg_neg] using hF
    simpa only [neg_neg] using
      softEquil_no_roots (neg_pos.mpr hb) hk hg hε₀ hS hV hF'
  · rw [criticalPhi_zero] at hF
    exact linearEquil_no_roots hk hg hF
  · rw [criticalPhi_pos hb] at hF
    exact hardEquil_no_roots hb hk hg hF

/-! ### 2. Nullcline invariance, velocity positivity, and finite maximal time -/

namespace IsMemsPhaseSolution

/-- Identity relating `m * x'' + c * x'` to `pullbackPolyF(g - x) / (g - x)^2`. -/
theorem mul_accel_add_damping_eq {m c k b g ε₀ S V T : ℝ} {x v : ℝ → ℝ}
    (h : IsMemsPhaseSolution m c k b g ε₀ S V T x v) (hm : m ≠ 0)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    m * memsAccel m c k b g ε₀ S V (x t) (v t) + c * v t =
      pullbackPolyF b k g ε₀ S V (g - x t) / (g - x t) ^ 2 := by
  rw [memsAccel_eq_sub_div hm (h.lt_gap ht).ne, pullbackPolyF_def]

/-- Lower bound `m_F / g^2 ≤ m * x'' + c * x'` along any solution when `m_F ≤ F(φ)` on
`[0, g]`. -/
theorem mul_accel_add_damping_ge {m c k b g ε₀ S V T mF : ℝ} {x v : ℝ → ℝ}
    (h : IsMemsPhaseSolution m c k b g ε₀ S V T x v)
    (hm : 0 < m) (hc : 0 ≤ c) (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hmF : 0 ≤ mF) (hF : ∀ φ ∈ Icc 0 g, mF ≤ pullbackPolyF b k g ε₀ S V φ)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    mF / g ^ 2 ≤ m * memsAccel m c k b g ε₀ S V (x t) (v t) + c * v t := by
  have hx0 : 0 ≤ x t := h.nonneg hm hc hg hε₀ hS hV ht
  have hxg : x t < g := h.lt_gap ht
  have hφ_mem : g - x t ∈ Icc 0 g := ⟨by linarith, by linarith⟩
  have hφ_pos : 0 < g - x t := sub_pos.mpr hxg
  have hφ_sq_pos : 0 < (g - x t) ^ 2 := sq_pos_of_pos hφ_pos
  have hφ_sq_le : (g - x t) ^ 2 ≤ g ^ 2 := by nlinarith
  rw [h.mul_accel_add_damping_eq hm.ne' ht]
  calc mF / g ^ 2
      ≤ mF / (g - x t) ^ 2 := div_le_div_of_nonneg_left hmF hφ_sq_pos hφ_sq_le
    _ ≤ pullbackPolyF b k g ε₀ S V (g - x t) / (g - x t) ^ 2 :=
        div_le_div_of_nonneg_right (hF _ hφ_mem) hφ_sq_pos.le

end IsMemsPhaseSolution

/-- Integrating-factor positivity lemma: if `m * x'' + c * v > 0` on `[t₀, T)` and `0 ≤ v(t₀)`,
then `e^{(c/m)t} v(t)` is strictly increasing on `[t₀, T)` so `v(t) > 0` on `(t₀, T)`. -/
private theorem vel_strictMono_exp_mul_of_pos {m c k b g ε₀ S V T t₀ : ℝ} {x v : ℝ → ℝ}
    (h : IsMemsPhaseSolution m c k b g ε₀ S V T x v) (hm : 0 < m)
    (ht₀ : 0 ≤ t₀)
    (hpos : ∀ t ∈ Ico t₀ T, 0 < m * memsAccel m c k b g ε₀ S V (x t) (v t) + c * v t) :
    StrictMonoOn (fun t ↦ Real.exp ((c / m) * t) * v t) (Ico t₀ T) := by
  let y : ℝ → ℝ := fun t ↦ Real.exp ((c / m) * t) * v t
  let y' : ℝ → ℝ := fun t ↦
    Real.exp ((c / m) * t) / m * (m * memsAccel m c k b g ε₀ S V (x t) (v t) + c * v t)
  have hsub : Ico t₀ T ⊆ Ici 0 := fun _ ht ↦ ht₀.trans ht.1
  have hy_deriv : ∀ t ∈ Ico t₀ T, HasDerivWithinAt y (y' t) (Ico t₀ T) t := by
    intro t ht
    have hIco0 : t ∈ Ico 0 T := ⟨ht₀.trans ht.1, ht.2⟩
    have hexp : HasDerivAt (fun s ↦ Real.exp ((c / m) * s))
        (Real.exp ((c / m) * t) * (c / m)) t := by
      have hid := (hasDerivAt_id' t).const_mul (c / m)
      simpa only [mul_one] using hid.exp
    have hv := (h.hasDerivWithinAt_vel hIco0).mono hsub
    have hmul := hexp.hasDerivWithinAt.mul hv
    refine hmul.congr_deriv ?_
    dsimp only [y']
    field_simp [hm.ne']
    ring
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ico t₀ T)
    (fun t ht ↦ (hy_deriv t ht).continuousWithinAt)
    (fun t ht ↦ (hy_deriv t (interior_subset ht)).mono interior_subset)
    (fun t ht ↦ ?_)
  dsimp only [y']
  exact mul_pos (div_pos (Real.exp_pos _) hm) (hpos t (interior_subset ht))

namespace IsMemsPhaseSolution

/-- Under `∀ φ ∈ [0, g], 0 < F(φ)`, velocity is strictly positive on `(0, T)` (and nonnegative on
`[0, T)`), and displacement `x` is strictly increasing on `[0, T)`. -/
theorem vel_pos_of_pullbackPolyF_pos {m c k b g ε₀ S V T : ℝ} {x v : ℝ → ℝ}
    (h : IsMemsPhaseSolution m c k b g ε₀ S V T x v)
    (hm : 0 < m) (hc : 0 ≤ c) (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hF : ∀ φ ∈ Icc 0 g, 0 < pullbackPolyF b k g ε₀ S V φ) :
    (∀ t ∈ Ioo 0 T, 0 < v t) ∧ (∀ t ∈ Ico 0 T, 0 ≤ v t) ∧ StrictMonoOn x (Ico 0 T) := by
  have hpos : ∀ t ∈ Ico 0 T, 0 < m * memsAccel m c k b g ε₀ S V (x t) (v t) + c * v t := by
    intro t ht
    rw [h.mul_accel_add_damping_eq hm.ne' ht]
    have hx0 : 0 ≤ x t := h.nonneg hm hc hg hε₀ hS hV ht
    have hxg : x t < g := h.lt_gap ht
    exact div_pos (hF (g - x t) ⟨by linarith, by linarith⟩) (sq_pos_of_pos (sub_pos.mpr hxg))
  have hy_mono := vel_strictMono_exp_mul_of_pos h hm le_rfl hpos
  have hv_pos : ∀ t ∈ Ioo 0 T, 0 < v t := by
    intro t ht
    have h0 : Real.exp ((c / m) * 0) * v 0 = 0 := by simp [h.zero_snd]
    have hlt := hy_mono ⟨le_rfl, h.pos⟩ ⟨ht.1.le, ht.2⟩ ht.1
    dsimp only at hlt
    rw [h0] at hlt
    exact pos_of_mul_pos_right hlt (Real.exp_pos _).le
  have hv_nonneg : ∀ t ∈ Ico 0 T, 0 ≤ v t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp [h.zero_snd]
    · exact (hv_pos t ⟨ht0, ht.2⟩).le
  have hx_mono : StrictMonoOn x (Ico 0 T) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ico 0 T)
      h.continuousOn_pos
      (fun t ht ↦ (h.hasDerivWithinAt_pos (interior_subset ht)).mono
        (interior_subset.trans (Ico_subset_Ici_self : Ico 0 T ⊆ Ici 0)))
      (fun t ht ↦ ?_)
    rw [interior_Ico] at ht
    exact hv_pos t ht
  exact ⟨hv_pos, hv_nonneg, hx_mono⟩

/-- Nullcline invariance in gap coordinates: along any solution with `F > 0` on `[0, g]`, the
gap orbit `(φ, ψ) = (g - x, -v)` stays strictly inside `{φ > 0, ψ < 0}` on `(0, T)`. -/
theorem gap_vel_neg_of_pullbackPolyF_pos {m c k b g ε₀ S V T : ℝ} {x v : ℝ → ℝ}
    (h : IsMemsPhaseSolution m c k b g ε₀ S V T x v)
    (hm : 0 < m) (hc : 0 ≤ c) (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hF : ∀ φ ∈ Icc 0 g, 0 < pullbackPolyF b k g ε₀ S V φ) :
    ∀ t ∈ Ioo 0 T, 0 < g - x t ∧ -v t < 0 := fun t ht ↦
  ⟨sub_pos.mpr (h.lt_gap ⟨ht.1.le, ht.2⟩),
    neg_lt_zero.mpr ((h.vel_pos_of_pullbackPolyF_pos hm hc hg hε₀ hS hV hF).1 t ht)⟩

/-- Linear-in-time momentum lower bound: `(m_F / g^2) * t ≤ m * v(t) + c * x(t)` on `[0, T)`. -/
theorem momentum_lower_bound {m c k b g ε₀ S V T mF : ℝ} {x v : ℝ → ℝ}
    (h : IsMemsPhaseSolution m c k b g ε₀ S V T x v)
    (hm : 0 < m) (hc : 0 ≤ c) (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hmF : 0 ≤ mF) (hF : ∀ φ ∈ Icc 0 g, mF ≤ pullbackPolyF b k g ε₀ S V φ)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    (mF / g ^ 2) * t ≤ m * v t + c * x t := by
  let q : ℝ → ℝ := fun s ↦ m * v s + c * x s - (mF / g ^ 2) * s
  have hq_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt q
      (m * memsAccel m c k b g ε₀ S V (x s) (v s) + c * v s - mF / g ^ 2) (Ico 0 T) s := by
    intro s hs
    have hx := (h.hasDerivWithinAt_pos hs).mono (Ico_subset_Ici_self : Ico 0 T ⊆ Ici 0)
    have hv := (h.hasDerivWithinAt_vel hs).mono (Ico_subset_Ici_self : Ico 0 T ⊆ Ici 0)
    have ht' := ((hasDerivAt_id' s).const_mul (mF / g ^ 2)).hasDerivWithinAt (s := Ico 0 T)
    exact (((hv.const_mul m).fun_add (hx.const_mul c)).fun_sub ht').congr_deriv (by simp)
  have hq_mono : MonotoneOn q (Ico 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 T)
      (fun s hs ↦ (hq_deriv s hs).continuousWithinAt)
      (fun s hs ↦ (hq_deriv s (interior_subset hs)).mono interior_subset)
      (fun s hs ↦ sub_nonneg.mpr
        (h.mul_accel_add_damping_ge hm hc hg hε₀ hS hV hmF hF (interior_subset hs)))
  have hq0 : q 0 = 0 := by simp [q, h.zero_fst, h.zero_snd]
  have hle := hq_mono ⟨le_rfl, h.pos⟩ ht ht.1
  rw [hq0] at hle
  dsimp only [q] at hle
  linarith

/-- Quadratic-in-time upper bound `(m_F / (2 g^2)) * t^2 ≤ m * g + c * g * t` on `[0, T)`. -/
theorem quadratic_time_bound {m c k b g ε₀ S V T mF : ℝ} {x v : ℝ → ℝ}
    (h : IsMemsPhaseSolution m c k b g ε₀ S V T x v)
    (hm : 0 < m) (hc : 0 ≤ c) (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hmF : 0 ≤ mF) (hF : ∀ φ ∈ Icc 0 g, mF ≤ pullbackPolyF b k g ε₀ S V φ)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    (mF / (2 * g ^ 2)) * t ^ 2 ≤ m * g + c * g * t := by
  let p : ℝ → ℝ := fun s ↦ m * x s + c * g * s - (mF / (2 * g ^ 2)) * s ^ 2
  have hp_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt p
      (m * v s + c * g - (mF / g ^ 2) * s) (Ico 0 T) s := by
    intro s hs
    have hx := ((h.hasDerivWithinAt_pos hs).mono
      (Ico_subset_Ici_self : Ico 0 T ⊆ Ici 0)).const_mul m
    have hcg := ((hasDerivAt_id' s).const_mul (c * g)).hasDerivWithinAt (s := Ico 0 T)
    have hsq := ((hasDerivAt_pow 2 s).const_mul (mF / (2 * g ^ 2))).hasDerivWithinAt
      (s := Ico 0 T)
    exact ((hx.fun_add hcg).fun_sub hsq).congr_deriv (by simp; ring)
  have hp_mono : MonotoneOn p (Ico 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 T)
      (fun s hs ↦ (hp_deriv s hs).continuousWithinAt)
      (fun s hs ↦ (hp_deriv s (interior_subset hs)).mono interior_subset)
      (fun s hs ↦ by
        have hs_mem := interior_subset hs
        have hmom := h.momentum_lower_bound hm hc hg hε₀ hS hV hmF hF hs_mem
        have hxs : c * x s ≤ c * g := mul_le_mul_of_nonneg_left (h.lt_gap hs_mem).le hc
        linarith)
  have hp0 : p 0 = 0 := by simp [p, h.zero_fst]
  have hle := hp_mono ⟨le_rfl, h.pos⟩ ht ht.1
  rw [hp0] at hle
  dsimp only [p] at hle
  have hxg : m * x t ≤ m * g := mul_le_mul_of_nonneg_left (h.lt_gap ht).le hm.le
  linarith

/-- Uniform finite upper bound on the existence horizon `T` whenever `0 < m_F ≤ F` on `[0, g]`. -/
theorem time_le_of_pullbackPolyF_ge {m c k b g ε₀ S V T mF : ℝ} {x v : ℝ → ℝ}
    (h : IsMemsPhaseSolution m c k b g ε₀ S V T x v)
    (hm : 0 < m) (hc : 0 ≤ c) (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hmF : 0 < mF) (hF : ∀ φ ∈ Icc 0 g, mF ≤ pullbackPolyF b k g ε₀ S V φ) :
    T ≤ max 1 (4 * (m + c) * g ^ 3 / mF) := by
  let B : ℝ := max 1 (4 * (m + c) * g ^ 3 / mF)
  by_contra hgt
  push Not at hgt
  let t : ℝ := (B + T) / 2
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB2 : 4 * (m + c) * g ^ 3 / mF ≤ B := le_max_right _ _
  have ht_gt_B : B < t := by dsimp only [t]; linarith
  have ht_mem : t ∈ Ico 0 T := ⟨by linarith, by dsimp only [t]; linarith⟩
  have hquad := h.quadratic_time_bound hm hc hg hε₀ hS hV hmF.le hF ht_mem
  have hg2 : 0 < g ^ 2 := sq_pos_of_pos hg
  have hquad' : mF * t ^ 2 ≤ 2 * m * g ^ 3 + 2 * c * g ^ 3 * t := by
    have hmul := mul_le_mul_of_nonneg_right hquad (by positivity : 0 ≤ 2 * g ^ 2)
    have h1 : mF / (2 * g ^ 2) * t ^ 2 * (2 * g ^ 2) = mF * t ^ 2 := by
      field_simp [hg2.ne']
    have h2 : (m * g + c * g * t) * (2 * g ^ 2) = 2 * m * g ^ 3 + 2 * c * g ^ 3 * t := by ring
    linarith
  have hmF_t : 4 * (m + c) * g ^ 3 < mF * t := by
    have hlt : 4 * (m + c) * g ^ 3 / mF < t := lt_of_le_of_lt hB2 ht_gt_B
    exact mul_comm t mF ▸ (div_lt_iff₀ hmF).mp hlt
  have h1 : 1 < t := lt_of_le_of_lt hB1 ht_gt_B
  have ht_pos : 0 < t := by linarith
  have hc_le : 4 * c * g ^ 3 ≤ mF * t := by
    have : 4 * c * g ^ 3 ≤ 4 * (m + c) * g ^ 3 := by nlinarith [pow_pos hg 3]
    linarith
  have hm_le : 4 * m * g ^ 3 ≤ mF * t := by
    have : 4 * m * g ^ 3 ≤ 4 * (m + c) * g ^ 3 := by nlinarith [pow_pos hg 3]
    linarith
  have hpart1 : 2 * c * g ^ 3 * t ≤ (1 / 2) * (mF * t ^ 2) := by nlinarith
  have hpart2 : 2 * m * g ^ 3 < (1 / 2) * (mF * t ^ 2) := by
    have hlt_sq : t < t ^ 2 := by nlinarith
    have hlt2 : 2 * m * g ^ 3 ≤ (1 / 2) * (mF * t) := by linarith
    nlinarith
  linarith

end IsMemsPhaseSolution

/-- Strict velocity positivity and strict monotonicity for scalar `IsMemsSolution` when `F > 0`
on `[0, g]`. -/
theorem IsMemsSolution.deriv_pos_of_pullbackPolyF_pos {m c k b g ε₀ S V T : ℝ} {x : ℝ → ℝ}
    (h : IsMemsSolution m c k b g ε₀ S V T x)
    (hm : 0 < m) (hc : 0 ≤ c) (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hF : ∀ φ ∈ Icc 0 g, 0 < pullbackPolyF b k g ε₀ S V φ) :
    (∀ t ∈ Ioo 0 T, 0 < deriv x t) ∧ StrictMonoOn x (Ico 0 T) := by
  have hp := (isMemsSolution_def m c k b g ε₀ S V T x).mp h
  obtain ⟨hv_pos, _, hx_mono⟩ := hp.vel_pos_of_pullbackPolyF_pos hm hc hg hε₀ hS hV hF
  refine ⟨fun t ht ↦ ?_, hx_mono⟩
  rw [← h.derivWithin_eq_deriv ht]
  exact hv_pos t ht

/-- Nonexistence of any global MEMS solution when `0 < F(φ)` on `[0, g]`. -/
theorem not_isGlobalMemsSolution_of_pullbackPolyF_pos {m c k b g ε₀ S V : ℝ}
    (hm : 0 < m) (hc : 0 ≤ c) (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hF : ∀ φ ∈ Icc 0 g, 0 < pullbackPolyF b k g ε₀ S V φ)
    {x : ℝ → ℝ} (hglob : IsGlobalMemsSolution m c k b g ε₀ S V x) : False := by
  obtain ⟨mF, hmF, hF_ge⟩ := exists_pos_le_pullbackPolyF_Icc hg.le hF
  let B : ℝ := max 1 (4 * (m + c) * g ^ 3 / mF)
  have hB_pos : 0 < B + 1 := by positivity
  have hsol := (isGlobalMemsSolution_def m c k b g ε₀ S V x).mp hglob (B + 1) hB_pos
  have hle := IsMemsPhaseSolution.time_le_of_pullbackPolyF_ge
    ((isMemsSolution_def m c k b g ε₀ S V (B + 1) x).mp hsol)
    hm hc hg hε₀ hS hV hmF hF_ge
  linarith

/-- If `x` solves the MEMS ODE on `[0, tPlus)` and approaches `g` as `t → tPlus⁻`, then every
forward solution `y` on `[0, T)` has `T ≤ tPlus` and agrees with `x` on `[0, T)`. -/
theorem IsMemsSolution.le_of_tendsto_gap {m c k b g ε₀ S V tPlus T : ℝ} {x y : ℝ → ℝ}
    (hx : IsMemsSolution m c k b g ε₀ S V tPlus x) (hlim : Tendsto x (𝓝[<] tPlus) (𝓝 g))
    (hy : IsMemsSolution m c k b g ε₀ S V T y) :
    T ≤ tPlus ∧ EqOn y x (Ico 0 T) := by
  have hle : T ≤ tPlus := by
    by_contra hlt
    push Not at hlt
    have hx' := (isMemsSolution_def m c k b g ε₀ S V tPlus x).mp hx
    have htPlus_mem : tPlus ∈ Ioo 0 T := ⟨hx'.pos, hlt⟩
    have hcont : ContinuousWithinAt y (Iio tPlus) tPlus :=
      ((isMemsSolution_def m c k b g ε₀ S V T y).mp hy).hasDerivAt_pos
        htPlus_mem |>.continuousAt.continuousWithinAt
    have heq : EqOn y x (Ico 0 tPlus) := fun t ht ↦
      hy.eqOn hx ⟨ht.1, lt_min (ht.2.trans hlt) ht.2⟩
    have hIco : Ico 0 tPlus ∈ 𝓝[<] tPlus := by
      rw [← Ici_inter_Iio]
      exact Filter.inter_mem (eventually_nhdsWithin_of_eventually_nhds (Ici_mem_nhds hx'.pos))
        self_mem_nhdsWithin
    have hy_lim : Tendsto y (𝓝[<] tPlus) (𝓝 g) :=
      hlim.congr' (eventually_nhdsWithin_iff.mpr
        (eventually_nhdsWithin_iff.mp (eventually_mem_set.mpr hIco) |>.mono fun _ ht hlt ↦
          (heq (ht hlt)).symm))
    have heq_g : y tPlus = g := tendsto_nhds_unique hcont.tendsto hy_lim
    have hlt_g := ((isMemsSolution_def m c k b g ε₀ S V T y).mp hy).lt_gap ⟨hx'.pos.le, hlt⟩
    linarith
  exact ⟨hle, fun t ht ↦ hy.eqOn hx ⟨ht.1, lt_min ht.2 (ht.2.trans_le hle)⟩⟩

/-- Existence of a finite maximal time `tPlus > 0` and solution `x` approaching `g` whenever
`0 < F(φ)` on `[0, g]`. -/
theorem exists_touchdownApproach_of_pullbackPolyF_pos {m c k b g ε₀ S V : ℝ}
    (hm : 0 < m) (hc : 0 ≤ c) (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hF : ∀ φ ∈ Icc 0 g, 0 < pullbackPolyF b k g ε₀ S V φ) :
    ∃ x : ℝ → ℝ, ∃ tPlus : ℝ,
      0 < tPlus ∧ IsMemsSolution m c k b g ε₀ S V tPlus x ∧
        Tendsto x (𝓝[<] tPlus) (𝓝 g) ∧
        (∀ T y, IsMemsSolution m c k b g ε₀ S V T y → T ≤ tPlus ∧ EqOn y x (Ico 0 T)) := by
  obtain ⟨x, hglob | ⟨tPlus, htPlus, hx_sol, hx_lim⟩⟩ :=
    exists_global_or_touchdownApproach (k := k) (b := b) hm hc hg hε₀ hS hV
  · exact absurd hglob (not_isGlobalMemsSolution_of_pullbackPolyF_pos hm hc hg hε₀ hS hV hF)
  · exact ⟨x, tPlus, htPlus, hx_sol, hx_lim, fun _ _ hy ↦ hx_sol.le_of_tendsto_gap hx_lim hy⟩

/-! ### 3. Energy lower bound, velocity blow-up, and `(t_+ - t)^(2/3)` asymptotic -/

/-- Eventual positivity of `derivWithin x (Ici 0)` near `tPlus` for any `IsMemsSolution`
approaching `g` as `t → tPlus⁻`. -/
theorem IsMemsSolution.eventually_derivWithin_pos_of_tendsto_gap
    {m c k b g ε₀ S V tPlus : ℝ} {x : ℝ → ℝ}
    (hsol : IsMemsSolution m c k b g ε₀ S V tPlus x)
    (hm : 0 < m) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hlim : Tendsto x (𝓝[<] tPlus) (𝓝 g)) :
    ∃ t₀ ∈ Ioo 0 tPlus, ∀ t ∈ Ico t₀ tPlus, 0 < derivWithin x (Ici 0) t := by
  have hsolP : IsMemsPhaseSolution m c k b g ε₀ S V tPlus x (derivWithin x (Ici 0)) :=
    (isMemsSolution_def m c k b g ε₀ S V tPlus x).mp hsol
  have hF0 : 0 < pullbackPolyF b k g ε₀ S V 0 := by rw [pullbackPolyF_zero]; positivity
  have hF_lim : Tendsto (fun t ↦ pullbackPolyF b k g ε₀ S V (g - x t)) (𝓝[<] tPlus)
      (𝓝 (pullbackPolyF b k g ε₀ S V 0)) :=
    (continuous_pullbackPolyF b k g ε₀ S V).continuousAt.tendsto.comp
      (by simpa using (tendsto_const_nhds (x := g)).sub hlim)
  have hIoo_lt : Ioo 0 tPlus ∈ 𝓝[<] tPlus := by
    rw [← Ioi_inter_Iio]
    exact Filter.inter_mem (eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds hsolP.pos))
      self_mem_nhdsWithin
  have hev : ∀ᶠ t in 𝓝[<] tPlus, t ∈ Ioo 0 tPlus ∧ 0 < pullbackPolyF b k g ε₀ S V (g - x t) :=
    (eventually_mem_set.mpr hIoo_lt).and (hF_lim.eventually (Ioi_mem_nhds hF0))
  obtain ⟨a, ha_lt, ha_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hev
  let tₐ : ℝ := (max 0 a + tPlus) / 2
  have htₐ_gt_max : max 0 a < tₐ := by dsimp only [tₐ]; linarith [max_lt hsolP.pos ha_lt]
  have htₐ_lt : tₐ < tPlus := by dsimp only [tₐ]; linarith [max_lt hsolP.pos ha_lt]
  have htₐ_pos : 0 < tₐ := lt_of_le_of_lt (le_max_left _ _) htₐ_gt_max
  have htₐ_mem_Ico : tₐ ∈ Ico 0 tPlus := ⟨htₐ_pos.le, htₐ_lt⟩
  have hx_tₐ_lt : x tₐ < g := hsolP.lt_gap htₐ_mem_Ico
  have hev2 : ∀ᶠ t in 𝓝[<] tPlus, t ∈ Ioo tₐ tPlus ∧ x tₐ < x t := by
    have hIoo2 : Ioo tₐ tPlus ∈ 𝓝[<] tPlus := by
      rw [← Ioi_inter_Iio]
      exact Filter.inter_mem (eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds htₐ_lt))
        self_mem_nhdsWithin
    exact (eventually_mem_set.mpr hIoo2).and (hlim.eventually (Ioi_mem_nhds hx_tₐ_lt))
  obtain ⟨t₂, ht₂_mem, hx_lt⟩ := hev2.exists
  have hcont : ContinuousOn x (Icc tₐ t₂) :=
    hsolP.continuousOn_pos.mono fun s hs ↦ ⟨htₐ_pos.le.trans hs.1, hs.2.trans_lt ht₂_mem.2⟩
  have hderiv : ∀ s ∈ Ioo tₐ t₂, HasDerivAt x (derivWithin x (Ici 0) s) s := fun s hs ↦
    hsolP.hasDerivAt_pos ⟨htₐ_pos.trans hs.1, hs.2.trans ht₂_mem.2⟩
  obtain ⟨t₀, ht₀_mem, ht₀_slope⟩ := exists_hasDerivAt_eq_slope x (derivWithin x (Ici 0))
    ht₂_mem.1 hcont hderiv
  have hv_t₀ : 0 < derivWithin x (Ici 0) t₀ := by
    rw [ht₀_slope]
    exact div_pos (sub_pos.mpr hx_lt) (sub_pos.mpr ht₂_mem.1)
  have ht₀_pos : 0 < t₀ := htₐ_pos.trans ht₀_mem.1
  have ht₀_lt : t₀ < tPlus := ht₀_mem.2.trans ht₂_mem.2
  have hpos_on : ∀ t ∈ Ico t₀ tPlus,
      0 < m * memsAccel m c k b g ε₀ S V (x t) (derivWithin x (Ici 0) t) +
        c * derivWithin x (Ici 0) t := by
    intro t ht
    have ht_Ioo : t ∈ Ioo a tPlus :=
      ⟨lt_of_le_of_lt (le_max_right 0 a) (htₐ_gt_max.trans (ht₀_mem.1.trans_le ht.1)), ht.2⟩
    have ht_Ico : t ∈ Ico 0 tPlus := ⟨ht₀_pos.le.trans ht.1, ht.2⟩
    rw [hsolP.mul_accel_add_damping_eq hm.ne' ht_Ico]
    exact div_pos (ha_sub ht_Ioo).2 (sq_pos_of_pos (sub_pos.mpr (hsolP.lt_gap ht_Ico)))
  have hy_mono := vel_strictMono_exp_mul_of_pos hsolP hm ht₀_pos.le hpos_on
  refine ⟨t₀, ⟨ht₀_pos, ht₀_lt⟩, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | hlt
  · exact hv_t₀
  · have hlt_y := hy_mono ⟨le_rfl, ht₀_lt⟩ ht hlt
    have h0_pos : 0 < Real.exp ((c / m) * t₀) * derivWithin x (Ici 0) t₀ :=
      mul_pos (Real.exp_pos _) hv_t₀
    exact pos_of_mul_pos_right (h0_pos.trans hlt_y) (Real.exp_pos _).le

namespace IsMemsPhaseSolution

/-- Upper bound `|v(t)| ≤ M₁ / sqrt(g - x(t)) + M₂` along any forward solution on `[0, T)`,
derived from `E(t) ≤ E(0)`. -/
theorem vel_abs_le_inv_sqrt {m c k b g ε₀ S V T : ℝ} {x v : ℝ → ℝ}
    (h : IsMemsPhaseSolution m c k b g ε₀ S V T x v)
    (hm : 0 < m) (hc : 0 ≤ c) (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    |v t| ≤ Real.sqrt (ε₀ * S * V ^ 2 / m) / Real.sqrt (g - x t) +
      Real.sqrt (max (2 * (memsEnergy m k b g ε₀ S V 0 0 +
        ((1 / 2) * |k| * g ^ 2 + (1 / 4) * |b| * g ^ 4)) / m) 0) := by
  let Kpot : ℝ := (1 / 2) * |k| * g ^ 2 + (1 / 4) * |b| * g ^ 4
  let K₁ : ℝ := max (2 * (memsEnergy m k b g ε₀ S V 0 0 + Kpot) / m) 0
  let M₁ : ℝ := Real.sqrt (ε₀ * S * V ^ 2 / m)
  let M₂ : ℝ := Real.sqrt K₁
  have hx0 : 0 ≤ x t := h.nonneg hm hc hg hε₀ hS hV ht
  have hxg : x t < g := h.lt_gap ht
  have hx_sq : x t ^ 2 ≤ g ^ 2 := by nlinarith
  have hx_four : x t ^ 4 ≤ g ^ 4 := by
    calc x t ^ 4 = (x t ^ 2) ^ 2 := by ring
      _ ≤ (g ^ 2) ^ 2 := by nlinarith [sq_nonneg (x t), sq_nonneg g]
      _ = g ^ 4 := by ring
  have h1 : -((1 / 2) * |k| * g ^ 2) ≤ (1 / 2) * k * x t ^ 2 := by
    have : -|k| * x t ^ 2 ≤ k * x t ^ 2 :=
      mul_le_mul_of_nonneg_right (neg_abs_le k) (sq_nonneg _)
    have : |k| * x t ^ 2 ≤ |k| * g ^ 2 := mul_le_mul_of_nonneg_left hx_sq (abs_nonneg k)
    linarith
  have h2 : -((1 / 4) * |b| * g ^ 4) ≤ (1 / 4) * b * x t ^ 4 := by
    have : -|b| * x t ^ 4 ≤ b * x t ^ 4 :=
      mul_le_mul_of_nonneg_right (neg_abs_le b) (by positivity)
    have : |b| * x t ^ 4 ≤ |b| * g ^ 4 := mul_le_mul_of_nonneg_left hx_four (abs_nonneg b)
    linarith
  have hE := h.energy_le_zero hm hc ht
  rw [memsEnergy_def, memsPotential_def] at hE
  have hkin : (1 / 2) * m * v t ^ 2 ≤
      (1 / 2) * ε₀ * S * V ^ 2 / (g - x t) + (memsEnergy m k b g ε₀ S V 0 0 + Kpot) := by
    dsimp only [Kpot]; linarith
  have hv_sq : v t ^ 2 ≤ (ε₀ * S * V ^ 2 / m) / (g - x t) + K₁ := by
    have hmul := mul_le_mul_of_nonneg_left hkin (div_pos two_pos hm).le
    have hdiv1 : 2 / m * ((1 / 2) * m * v t ^ 2) = v t ^ 2 := by field_simp [hm.ne']
    have hdiv2 : 2 / m * ((1 / 2) * ε₀ * S * V ^ 2 / (g - x t) +
        (memsEnergy m k b g ε₀ S V 0 0 + Kpot)) =
        (ε₀ * S * V ^ 2 / m) / (g - x t) + 2 * (memsEnergy m k b g ε₀ S V 0 0 + Kpot) / m := by
      field_simp [hm.ne']
    rw [hdiv1, hdiv2] at hmul
    exact hmul.trans (add_le_add_right (le_max_left _ _) _)
  have hgx_pos : 0 < g - x t := sub_pos.mpr hxg
  have hsqrt_div : Real.sqrt ((ε₀ * S * V ^ 2 / m) / (g - x t)) = M₁ / Real.sqrt (g - x t) :=
    Real.sqrt_div (by positivity) (g - x t)
  have hsq1 : (M₁ / Real.sqrt (g - x t)) ^ 2 = (ε₀ * S * V ^ 2 / m) / (g - x t) := by
    rw [← hsqrt_div, Real.sq_sqrt (by positivity)]
  have hsq2 : M₂ ^ 2 = K₁ := Real.sq_sqrt (le_max_right _ _)
  have hsq_sum : v t ^ 2 ≤ (M₁ / Real.sqrt (g - x t) + M₂) ^ 2 := by
    have ha : 0 ≤ M₁ / Real.sqrt (g - x t) := by positivity
    have hb : 0 ≤ M₂ := Real.sqrt_nonneg _
    nlinarith [mul_nonneg ha hb]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_sum (by positivity))

/-- Uniform energy lower bound on `[t₀, T)` whenever `0 ≤ v` on `[t₀, T)`, obtained from the
monotonicity of `E(s) + c * (2 M₁ (sqrt g - sqrt(g - x s)) + M₂ x s)`. -/
theorem energy_ge_of_vel_nonneg_from {m c k b g ε₀ S V T t₀ : ℝ} {x v : ℝ → ℝ}
    (h : IsMemsPhaseSolution m c k b g ε₀ S V T x v)
    (hm : 0 < m) (hc : 0 ≤ c) (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (ht₀ : t₀ ∈ Ico 0 T) (hv_nonneg : ∀ t ∈ Ico t₀ T, 0 ≤ v t) :
    ∃ E_lo : ℝ, ∀ t ∈ Ico t₀ T, E_lo ≤ memsEnergy m k b g ε₀ S V (x t) (v t) := by
  let Kpot : ℝ := (1 / 2) * |k| * g ^ 2 + (1 / 4) * |b| * g ^ 4
  let K₁ : ℝ := max (2 * (memsEnergy m k b g ε₀ S V 0 0 + Kpot) / m) 0
  let M₁ : ℝ := Real.sqrt (ε₀ * S * V ^ 2 / m)
  let M₂ : ℝ := Real.sqrt K₁
  let B : ℝ → ℝ := fun s ↦ 2 * M₁ * (Real.sqrt g - Real.sqrt (g - x s)) + M₂ * x s
  let W : ℝ → ℝ := fun s ↦ memsEnergy m k b g ε₀ S V (x s) (v s) + c * B s
  have hsub : Ico t₀ T ⊆ Ici 0 := fun _ hs ↦ ht₀.1.trans hs.1
  have hW_deriv : ∀ s ∈ Ico t₀ T, HasDerivWithinAt W
      (c * v s * (M₁ / Real.sqrt (g - x s) + M₂ - v s)) (Ico t₀ T) s := by
    intro s hs
    have hs0 : s ∈ Ico 0 T := ⟨ht₀.1.trans hs.1, hs.2⟩
    have hgx_pos : 0 < g - x s := sub_pos.mpr (h.lt_gap hs0)
    have hE_deriv := (h.hasDerivWithinAt_energy hm.ne' hs0).mono hsub
    have hx_deriv := (h.hasDerivWithinAt_pos hs0).mono hsub
    have hsub_deriv : HasDerivWithinAt (fun u ↦ g - x u) (-v s) (Ico t₀ T) s := by
      simpa using (hasDerivWithinAt_const s (Ico t₀ T) g).fun_sub hx_deriv
    have hrpow_deriv : HasDerivWithinAt (fun u ↦ (g - x u) ^ (1 / 2 : ℝ))
        ((-v s) * (1 / 2 : ℝ) * (g - x s) ^ ((1 / 2 : ℝ) - 1)) (Ico t₀ T) s :=
      hsub_deriv.rpow_const (Or.inl hgx_pos.ne')
    have hsqrt_deriv : HasDerivWithinAt (fun u ↦ Real.sqrt (g - x u))
        (-(v s / (2 * Real.sqrt (g - x s)))) (Ico t₀ T) s := by
      have h_eq : (fun u ↦ Real.sqrt (g - x u)) = (fun u ↦ (g - x u) ^ (1 / 2 : ℝ)) := by
        ext u; exact Real.sqrt_eq_rpow (g - x u)
      rw [h_eq]
      refine hrpow_deriv.congr_deriv ?_
      have hpow_neg : (g - x s) ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt (g - x s))⁻¹ := by
        rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hgx_pos.le,
          ← Real.sqrt_eq_rpow]
      rw [hpow_neg]
      ring
    have hB_deriv : HasDerivWithinAt B
        ((M₁ / Real.sqrt (g - x s) + M₂) * v s) (Ico t₀ T) s := by
      have h1 := ((hasDerivWithinAt_const s (Ico t₀ T) (Real.sqrt g)).fun_sub
        hsqrt_deriv).const_mul (2 * M₁)
      have h2 := hx_deriv.const_mul M₂
      convert h1.fun_add h2 using 1
      ring
    convert hE_deriv.fun_add (hB_deriv.const_mul c) using 1
    ring
  have hW_mono : MonotoneOn W (Ico t₀ T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico t₀ T)
      (fun s hs ↦ (hW_deriv s hs).continuousWithinAt)
      (fun s hs ↦ (hW_deriv s (interior_subset hs)).mono interior_subset)
      (fun s hs ↦ by
        have hs_mem := interior_subset hs
        have hs0 : s ∈ Ico 0 T := ⟨ht₀.1.trans hs_mem.1, hs_mem.2⟩
        have hv_le := (le_abs_self (v s)).trans (h.vel_abs_le_inv_sqrt hm hc hg hε₀ hS hV hs0)
        exact mul_nonneg (mul_nonneg hc (hv_nonneg s hs_mem)) (sub_nonneg.mpr hv_le))
  refine ⟨W t₀ - c * (2 * M₁ * Real.sqrt g + M₂ * g), fun t ht ↦ ?_⟩
  have ht0 : t ∈ Ico 0 T := ⟨ht₀.1.trans ht.1, ht.2⟩
  have hW_le : W t₀ ≤ W t := hW_mono ⟨le_rfl, ht₀.2⟩ ht ht.1
  have hB_le : B t ≤ 2 * M₁ * Real.sqrt g + M₂ * g := by
    have hM₁ : 0 ≤ M₁ := Real.sqrt_nonneg _
    have hM₂ : 0 ≤ M₂ := Real.sqrt_nonneg _
    have hs1 : 0 ≤ Real.sqrt (g - x t) := Real.sqrt_nonneg _
    have hs2 : x t ≤ g := (h.lt_gap ht0).le
    have hpart1 : 2 * M₁ * (Real.sqrt g - Real.sqrt (g - x t)) ≤ 2 * M₁ * Real.sqrt g :=
      mul_le_mul_of_nonneg_left (sub_le_self _ hs1) (by positivity)
    have hpart2 : M₂ * x t ≤ M₂ * g := mul_le_mul_of_nonneg_left hs2 hM₂
    dsimp only [B]; linarith
  have hcB : c * B t ≤ c * (2 * M₁ * Real.sqrt g + M₂ * g) :=
    mul_le_mul_of_nonneg_left hB_le hc
  dsimp only [W] at hW_le
  linarith

end IsMemsPhaseSolution

/-- Convergence of `(deriv x t)^2 * (g - x t)` to `ε₀ * S * V^2 / m` as `t → tPlus⁻`. -/
theorem IsMemsSolution.vel_sq_mul_gap_tendsto_of_tendsto_gap
    {m c k b g ε₀ S V tPlus : ℝ} {x : ℝ → ℝ}
    (hsol : IsMemsSolution m c k b g ε₀ S V tPlus x)
    (hm : 0 < m) (hc : 0 ≤ c) (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hlim : Tendsto x (𝓝[<] tPlus) (𝓝 g)) :
    Tendsto (fun t ↦ deriv x t ^ 2 * (g - x t)) (𝓝[<] tPlus) (𝓝 (ε₀ * S * V ^ 2 / m)) := by
  have hsolP : IsMemsPhaseSolution m c k b g ε₀ S V tPlus x (derivWithin x (Ici 0)) :=
    (isMemsSolution_def m c k b g ε₀ S V tPlus x).mp hsol
  obtain ⟨t₀, ht₀_mem, hv_pos⟩ :=
    hsol.eventually_derivWithin_pos_of_tendsto_gap hm hε₀ hS hV hlim
  obtain ⟨E_lo, hE_lo⟩ := hsolP.energy_ge_of_vel_nonneg_from hm hc hg hε₀ hS hV
    ⟨ht₀_mem.1.le, ht₀_mem.2⟩ fun t ht ↦ (hv_pos t ht).le
  let Kpot : ℝ := (1 / 2) * |k| * g ^ 2 + (1 / 4) * |b| * g ^ 4
  let E₀ : ℝ := memsEnergy m k b g ε₀ S V 0 0
  have hIoo_t₀ : Ioo t₀ tPlus ∈ 𝓝[<] tPlus := by
    rw [← Ioi_inter_Iio]
    exact Filter.inter_mem (eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds ht₀_mem.2))
      self_mem_nhdsWithin
  have hbounds : ∀ᶠ t in 𝓝[<] tPlus,
      ε₀ * S * V ^ 2 / m + (2 * (E_lo - Kpot) / m) * (g - x t) ≤
        deriv x t ^ 2 * (g - x t) ∧
      deriv x t ^ 2 * (g - x t) ≤
        ε₀ * S * V ^ 2 / m + (2 * (E₀ + Kpot) / m) * (g - x t) := by
    refine (eventually_mem_set.mpr hIoo_t₀).mono fun t ht ↦ ?_
    have ht_Ioo : t ∈ Ioo 0 tPlus := ⟨ht₀_mem.1.trans ht.1, ht.2⟩
    have ht_Ico0 : t ∈ Ico 0 tPlus := ⟨ht_Ioo.1.le, ht_Ioo.2⟩
    have ht_Icot₀ : t ∈ Ico t₀ tPlus := ⟨ht.1.le, ht.2⟩
    have hv_eq : derivWithin x (Ici 0) t = deriv x t := hsol.derivWithin_eq_deriv ht_Ioo
    have hx0 : 0 ≤ x t := hsolP.nonneg hm hc hg hε₀ hS hV ht_Ico0
    have hxg : x t < g := hsolP.lt_gap ht_Ico0
    have hgx_pos : 0 < g - x t := sub_pos.mpr hxg
    have hx_sq : x t ^ 2 ≤ g ^ 2 := by nlinarith
    have hx_four : x t ^ 4 ≤ g ^ 4 := by
      calc x t ^ 4 = (x t ^ 2) ^ 2 := by ring
        _ ≤ (g ^ 2) ^ 2 := by nlinarith [sq_nonneg (x t), sq_nonneg g]
        _ = g ^ 4 := by ring
    have hpot_upper : (1 / 2) * k * x t ^ 2 + (1 / 4) * b * x t ^ 4 ≤ Kpot := by
      have h1 : k * x t ^ 2 ≤ |k| * g ^ 2 :=
        (mul_le_mul_of_nonneg_right (le_abs_self k) (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hx_sq (abs_nonneg k))
      have h2 : b * x t ^ 4 ≤ |b| * g ^ 4 :=
        (mul_le_mul_of_nonneg_right (le_abs_self b) (by positivity)).trans
          (mul_le_mul_of_nonneg_left hx_four (abs_nonneg b))
      dsimp only [Kpot]; linarith
    have hpot_lower : -Kpot ≤ (1 / 2) * k * x t ^ 2 + (1 / 4) * b * x t ^ 4 := by
      have h1 : -(|k| * g ^ 2) ≤ k * x t ^ 2 := by
        have h1a : -(|k| * g ^ 2) ≤ -(|k| * x t ^ 2) :=
          neg_le_neg (mul_le_mul_of_nonneg_left hx_sq (abs_nonneg k))
        have h1b : -(|k| * x t ^ 2) ≤ k * x t ^ 2 := by
          rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_abs_le k) (sq_nonneg _)
        exact h1a.trans h1b
      have h2 : -(|b| * g ^ 4) ≤ b * x t ^ 4 := by
        have h2a : -(|b| * g ^ 4) ≤ -(|b| * x t ^ 4) :=
          neg_le_neg (mul_le_mul_of_nonneg_left hx_four (abs_nonneg b))
        have h2b : -(|b| * x t ^ 4) ≤ b * x t ^ 4 := by
          rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_abs_le b) (by positivity)
        exact h2a.trans h2b
      dsimp only [Kpot]; linarith
    have hE_hi := hsolP.energy_le_zero hm hc ht_Ico0
    have hE_lo' := hE_lo t ht_Icot₀
    rw [memsEnergy_def, memsPotential_def, hv_eq] at hE_hi hE_lo'
    have hkin_lo : (1 / 2) * ε₀ * S * V ^ 2 / (g - x t) + (E_lo - Kpot) ≤
        (1 / 2) * m * deriv x t ^ 2 := by linarith
    have hkin_hi : (1 / 2) * m * deriv x t ^ 2 ≤
        (1 / 2) * ε₀ * S * V ^ 2 / (g - x t) + (E₀ + Kpot) := by
      dsimp only [E₀]; linarith
    have hmul_lo := mul_le_mul_of_nonneg_right hkin_lo (div_pos (mul_pos two_pos hgx_pos) hm).le
    have hmul_hi := mul_le_mul_of_nonneg_right hkin_hi (div_pos (mul_pos two_pos hgx_pos) hm).le
    have hmid : (1 / 2) * m * deriv x t ^ 2 * (2 * (g - x t) / m) =
        deriv x t ^ 2 * (g - x t) := by field_simp [hm.ne']
    have hlo_eq : ((1 / 2) * ε₀ * S * V ^ 2 / (g - x t) + (E_lo - Kpot)) * (2 * (g - x t) / m) =
        ε₀ * S * V ^ 2 / m + (2 * (E_lo - Kpot) / m) * (g - x t) := by
      field_simp [hm.ne', hgx_pos.ne']
    have hhi_eq : ((1 / 2) * ε₀ * S * V ^ 2 / (g - x t) + (E₀ + Kpot)) * (2 * (g - x t) / m) =
        ε₀ * S * V ^ 2 / m + (2 * (E₀ + Kpot) / m) * (g - x t) := by
      field_simp [hm.ne', hgx_pos.ne']
    rw [hmid, hlo_eq] at hmul_lo
    rw [hmid, hhi_eq] at hmul_hi
    exact ⟨hmul_lo, hmul_hi⟩
  have hgap0 : Tendsto (fun t ↦ g - x t) (𝓝[<] tPlus) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := g)).sub hlim
  have hlim_lo : Tendsto (fun t ↦ ε₀ * S * V ^ 2 / m + (2 * (E_lo - Kpot) / m) * (g - x t))
      (𝓝[<] tPlus) (𝓝 (ε₀ * S * V ^ 2 / m)) := by
    simpa using tendsto_const_nhds.add (hgap0.const_mul (2 * (E_lo - Kpot) / m))
  have hlim_hi : Tendsto (fun t ↦ ε₀ * S * V ^ 2 / m + (2 * (E₀ + Kpot) / m) * (g - x t))
      (𝓝[<] tPlus) (𝓝 (ε₀ * S * V ^ 2 / m)) := by
    simpa using tendsto_const_nhds.add (hgap0.const_mul (2 * (E₀ + Kpot) / m))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi
    (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)

/-- Velocity blow-up `deriv x(t) → +∞` and full `IsTouchdownSolution` whenever `x` solves the
MEMS ODE on `[0, tPlus)` and approaches `g` as `t → tPlus⁻`. -/
theorem IsMemsSolution.tendsto_deriv_atTop_of_tendsto_gap
    {m c k b g ε₀ S V tPlus : ℝ} {x : ℝ → ℝ}
    (hsol : IsMemsSolution m c k b g ε₀ S V tPlus x)
    (hm : 0 < m) (hc : 0 ≤ c) (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hlim : Tendsto x (𝓝[<] tPlus) (𝓝 g)) :
    Tendsto (deriv x) (𝓝[<] tPlus) atTop ∧ IsTouchdownSolution m c k b g ε₀ S V x := by
  have hsolP : IsMemsPhaseSolution m c k b g ε₀ S V tPlus x (derivWithin x (Ici 0)) :=
    (isMemsSolution_def m c k b g ε₀ S V tPlus x).mp hsol
  have hsq_mul := hsol.vel_sq_mul_gap_tendsto_of_tendsto_gap hm hc hg hε₀ hS hV hlim
  obtain ⟨t₀, ht₀_mem, hv_pos⟩ :=
    hsol.eventually_derivWithin_pos_of_tendsto_gap hm hε₀ hS hV hlim
  have hIoo_t₀ : Ioo t₀ tPlus ∈ 𝓝[<] tPlus := by
    rw [← Ioi_inter_Iio]
    exact Filter.inter_mem (eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds ht₀_mem.2))
      self_mem_nhdsWithin
  have hgap_gt : Tendsto (fun t ↦ g - x t) (𝓝[<] tPlus) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using (tendsto_const_nhds (x := g)).sub hlim,
      (eventually_mem_set.mpr hIoo_t₀).mono fun t ht ↦
        sub_pos.mpr (hsolP.lt_gap ⟨(ht₀_mem.1.le.trans ht.1.le), ht.2⟩)⟩
  have hinv_atTop : Tendsto (fun t ↦ (g - x t)⁻¹) (𝓝[<] tPlus) atTop :=
    tendsto_inv_nhdsGT_zero.comp hgap_gt
  have hvsq_atTop : Tendsto (fun t ↦ deriv x t ^ 2) (𝓝[<] tPlus) atTop := by
    have hmul : Tendsto (fun t ↦ (deriv x t ^ 2 * (g - x t)) * (g - x t)⁻¹)
        (𝓝[<] tPlus) atTop :=
      Filter.Tendsto.pos_mul_atTop (by positivity : 0 < ε₀ * S * V ^ 2 / m) hsq_mul hinv_atTop
    refine hmul.congr' ((eventually_mem_set.mpr hIoo_t₀).mono fun t ht ↦ ?_)
    have hgx_ne : g - x t ≠ 0 :=
      (sub_pos.mpr (hsolP.lt_gap ⟨(ht₀_mem.1.le.trans ht.1.le), ht.2⟩)).ne'
    dsimp only; rw [mul_inv_cancel_right₀ hgx_ne]
  have hv_atTop : Tendsto (deriv x) (𝓝[<] tPlus) atTop := by
    have hsqrt := Real.tendsto_sqrt_atTop.comp hvsq_atTop
    refine hsqrt.congr' ((eventually_mem_set.mpr hIoo_t₀).mono fun t ht ↦ ?_)
    have ht_Ioo : t ∈ Ioo 0 tPlus := ⟨ht₀_mem.1.trans ht.1, ht.2⟩
    have hv_nonneg : 0 ≤ deriv x t := by
      rw [← hsol.derivWithin_eq_deriv ht_Ioo]
      exact (hv_pos t ⟨ht.1.le, ht.2⟩).le
    exact Real.sqrt_sq hv_nonneg
  refine ⟨hv_atTop, (isTouchdownSolution_def m c k b g ε₀ S V x).mpr
    ⟨tPlus, hsolP.pos, hsol, hlim, hv_atTop⟩⟩

/-- Convergence of `deriv x t * sqrt(g - x t)` to `sqrt(ε₀ S V^2 / m)` as `t → tPlus⁻`. -/
theorem IsMemsSolution.vel_mul_sqrt_gap_tendsto_of_tendsto_gap
    {m c k b g ε₀ S V tPlus : ℝ} {x : ℝ → ℝ}
    (hsol : IsMemsSolution m c k b g ε₀ S V tPlus x)
    (hm : 0 < m) (hc : 0 ≤ c) (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hlim : Tendsto x (𝓝[<] tPlus) (𝓝 g)) :
    Tendsto (fun t ↦ deriv x t * Real.sqrt (g - x t)) (𝓝[<] tPlus)
      (𝓝 (Real.sqrt (ε₀ * S * V ^ 2 / m))) := by
  have hsolP : IsMemsPhaseSolution m c k b g ε₀ S V tPlus x (derivWithin x (Ici 0)) :=
    (isMemsSolution_def m c k b g ε₀ S V tPlus x).mp hsol
  obtain ⟨t₀, ht₀_mem, hv_pos⟩ :=
    hsol.eventually_derivWithin_pos_of_tendsto_gap hm hε₀ hS hV hlim
  have hIoo_t₀ : Ioo t₀ tPlus ∈ 𝓝[<] tPlus := by
    rw [← Ioi_inter_Iio]
    exact Filter.inter_mem (eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds ht₀_mem.2))
      self_mem_nhdsWithin
  have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto).comp
    (hsol.vel_sq_mul_gap_tendsto_of_tendsto_gap hm hc hg hε₀ hS hV hlim)
  refine hsqrt.congr' ((eventually_mem_set.mpr hIoo_t₀).mono fun t ht ↦ ?_)
  have ht_Ioo : t ∈ Ioo 0 tPlus := ⟨ht₀_mem.1.trans ht.1, ht.2⟩
  have hv_nonneg : 0 ≤ deriv x t := by
    rw [← hsol.derivWithin_eq_deriv ht_Ioo]
    exact (hv_pos t ⟨ht.1.le, ht.2⟩).le
  have hgx_nonneg : 0 ≤ g - x t :=
    (sub_pos.mpr (hsolP.lt_gap ⟨ht_Ioo.1.le, ht_Ioo.2⟩)).le
  dsimp only [Function.comp_def]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hv_nonneg]

/-- Exact linear limit `(g - x t)^(3/2) / (tPlus - t) → (3/2) * sqrt(ε₀ S V^2 / m)` as
`t → tPlus⁻`. -/
theorem IsMemsSolution.gap_rpow_three_halves_div_tendsto
    {m c k b g ε₀ S V tPlus : ℝ} {x : ℝ → ℝ}
    (hsol : IsMemsSolution m c k b g ε₀ S V tPlus x)
    (hm : 0 < m) (hc : 0 ≤ c) (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hlim : Tendsto x (𝓝[<] tPlus) (𝓝 g)) :
    Tendsto (fun t ↦ (g - x t) ^ (3 / 2 : ℝ) / (tPlus - t)) (𝓝[<] tPlus)
      (𝓝 ((3 / 2 : ℝ) * Real.sqrt (ε₀ * S * V ^ 2 / m))) := by
  have hsolP : IsMemsPhaseSolution m c k b g ε₀ S V tPlus x (derivWithin x (Ici 0)) :=
    (isMemsSolution_def m c k b g ε₀ S V tPlus x).mp hsol
  let z : ℝ → ℝ := fun t ↦ (g - x t) ^ (3 / 2 : ℝ)
  let z' : ℝ → ℝ := fun t ↦ -(3 / 2 : ℝ) * (deriv x t * Real.sqrt (g - x t))
  let L : ℝ := (3 / 2 : ℝ) * Real.sqrt (ε₀ * S * V ^ 2 / m)
  have hz_deriv : ∀ t ∈ Ioo 0 tPlus, HasDerivAt z (z' t) t := by
    intro t ht
    have hx := (hsol.secondOrderODE ht).1
    have hgx_pos : 0 < g - x t := sub_pos.mpr (hsolP.lt_gap ⟨ht.1.le, ht.2⟩)
    have hsub : HasDerivAt (fun s ↦ g - x s) (-deriv x t) t := by
      simpa using (hasDerivAt_const t g).fun_sub hx
    have hrpow : HasDerivAt (fun s ↦ (g - x s) ^ (3 / 2 : ℝ))
        ((-deriv x t) * (3 / 2 : ℝ) * (g - x t) ^ ((3 / 2 : ℝ) - 1)) t :=
      hsub.rpow_const (Or.inl hgx_pos.ne')
    refine hrpow.congr_deriv ?_
    dsimp only [z']
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    ring
  have hz_lim : Tendsto z (𝓝[<] tPlus) (𝓝 0) := by
    have hgap0 : Tendsto (fun t ↦ g - x t) (𝓝[<] tPlus) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := g)).sub hlim
    have hprod : Tendsto (fun t ↦ (g - x t) * Real.sqrt (g - x t)) (𝓝[<] tPlus) (𝓝 0) := by
      simpa using hgap0.mul (Real.continuous_sqrt.continuousAt.tendsto.comp hgap0)
    have hIoo : Ioo 0 tPlus ∈ 𝓝[<] tPlus := by
      rw [← Ioi_inter_Iio]
      exact Filter.inter_mem (eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds hsolP.pos))
        self_mem_nhdsWithin
    refine hprod.congr' ((eventually_mem_set.mpr hIoo).mono fun t ht ↦ ?_)
    have hgx_pos : 0 < g - x t := sub_pos.mpr (hsolP.lt_gap ⟨ht.1.le, ht.2⟩)
    dsimp only [z]
    rw [show (3 / 2 : ℝ) = (1 : ℝ) + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add hgx_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hz'_lim : Tendsto z' (𝓝[<] tPlus) (𝓝 (-L)) := by
    simpa only [z', L, neg_mul] using
      (hsol.vel_mul_sqrt_gap_tendsto_of_tendsto_gap hm hc hg hε₀ hS hV hlim).const_mul
        (-(3 / 2 : ℝ))
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have h_ev : ∀ᶠ s in 𝓝[<] tPlus, s ∈ Ioo 0 tPlus ∧ |z' s - (-L)| ≤ ε / 2 := by
    have hIoo : Ioo 0 tPlus ∈ 𝓝[<] tPlus := by
      rw [← Ioi_inter_Iio]
      exact Filter.inter_mem (eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds hsolP.pos))
        self_mem_nhdsWithin
    exact (eventually_mem_set.mpr hIoo).and
      (hz'_lim.eventually (Metric.closedBall_mem_nhds (-L) (half_pos hε)))
  obtain ⟨a, ha_lt, ha_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h_ev
  let a' : ℝ := max 0 a
  have ha'_lt : a' < tPlus := max_lt hsolP.pos ha_lt
  refine ⟨tPlus - a', sub_pos.mpr ha'_lt, fun t ht_lt ht_dist ↦ ?_⟩
  rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr ht_lt)] at ht_dist
  have ht_gt_a' : a' < t := by linarith
  have ht_gt_a : a < t := (le_max_right 0 a).trans_lt ht_gt_a'
  have ht_pos : 0 < t := (le_max_left 0 a).trans_lt ht_gt_a'
  have hIoo_t : Ioo t tPlus ∈ 𝓝[<] tPlus := by
    rw [← Ioi_inter_Iio]
    exact Filter.inter_mem (eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds ht_lt))
      self_mem_nhdsWithin
  have hmvt_ev : ∀ᶠ t' in 𝓝[<] tPlus,
      (L - ε / 2) * (t' - t) ≤ z t - z t' ∧ z t - z t' ≤ (L + ε / 2) * (t' - t) := by
    refine (eventually_mem_set.mpr hIoo_t).mono fun t' ht' ↦ ?_
    have hsub_Ioo : Icc t t' ⊆ Ioo 0 tPlus := fun s hs ↦
      ⟨ht_pos.trans_le hs.1, hs.2.trans_lt ht'.2⟩
    have hcont : ContinuousOn z (Icc t t') := fun s hs ↦
      (hz_deriv s (hsub_Ioo hs)).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ z (interior (Icc t t')) := fun s hs ↦
      (hz_deriv s (hsub_Ioo (interior_subset hs))).differentiableAt.differentiableWithinAt
    have hderiv_bounds : ∀ s ∈ interior (Icc t t'),
        -(L + ε / 2) ≤ deriv z s ∧ deriv z s ≤ -(L - ε / 2) := by
      intro s hs
      rw [interior_Icc] at hs
      have hs_Ioo : s ∈ Ioo a tPlus := ⟨ht_gt_a.trans hs.1, hs.2.trans ht'.2⟩
      have hderiv_eq : deriv z s = z' s := (hz_deriv s (ha_sub hs_Ioo).1).deriv
      have hbd := abs_le.mp (ha_sub hs_Ioo).2
      rw [hderiv_eq]
      exact ⟨by linarith [hbd.1], by linarith [hbd.2]⟩
    have h1 := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc t t') hcont hdiff
      (fun s hs ↦ (hderiv_bounds s hs).1) t (left_mem_Icc.mpr ht'.1.le)
      t' (right_mem_Icc.mpr ht'.1.le) ht'.1.le
    have h2 := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc t t') hcont hdiff
      (fun s hs ↦ (hderiv_bounds s hs).2) t (left_mem_Icc.mpr ht'.1.le)
      t' (right_mem_Icc.mpr ht'.1.le) ht'.1.le
    exact ⟨by linarith, by linarith⟩
  have hlim_left : Tendsto (fun t' ↦ (L - ε / 2) * (t' - t)) (𝓝[<] tPlus)
      (𝓝 ((L - ε / 2) * (tPlus - t))) :=
    ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).sub tendsto_const_nhds).const_mul _
  have hlim_mid : Tendsto (fun t' ↦ z t - z t') (𝓝[<] tPlus) (𝓝 (z t)) := by
    simpa using tendsto_const_nhds.sub hz_lim
  have hlim_right : Tendsto (fun t' ↦ (L + ε / 2) * (t' - t)) (𝓝[<] tPlus)
      (𝓝 ((L + ε / 2) * (tPlus - t))) :=
    ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).sub tendsto_const_nhds).const_mul _
  have h_le1 : (L - ε / 2) * (tPlus - t) ≤ z t :=
    le_of_tendsto_of_tendsto hlim_left hlim_mid (hmvt_ev.mono fun _ h ↦ h.1)
  have h_le2 : z t ≤ (L + ε / 2) * (tPlus - t) :=
    le_of_tendsto_of_tendsto hlim_mid hlim_right (hmvt_ev.mono fun _ h ↦ h.2)
  have ht_gap : 0 < tPlus - t := sub_pos.mpr ht_lt
  rw [Real.dist_eq, abs_lt]
  have hd1 : L - ε / 2 ≤ z t / (tPlus - t) := (le_div_iff₀ ht_gap).mpr h_le1
  have hd2 : z t / (tPlus - t) ≤ L + ε / 2 := (div_le_iff₀ ht_gap).mpr h_le2
  dsimp only [z, L] at hd1 hd2
  exact ⟨by linarith, by linarith⟩

/-- Exact `(t_+ - t)^(2/3)` asymptotic behavior at touchdown:
`(g - x t) / (tPlus - t)^(2/3) → A`, `g - x(t) ~ A (tPlus - t)^(2/3)`, and
`x(t) - (g - A (tPlus - t)^(2/3)) = o((tPlus - t)^(2/3))` as `t → tPlus⁻`. -/
theorem IsMemsSolution.touchdown_asymptotic_of_tendsto_gap
    {m c k b g ε₀ S V tPlus : ℝ} {x : ℝ → ℝ}
    (hsol : IsMemsSolution m c k b g ε₀ S V tPlus x)
    (hm : 0 < m) (hc : 0 ≤ c) (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hlim : Tendsto x (𝓝[<] tPlus) (𝓝 g)) :
    Tendsto (fun t ↦ (g - x t) / (tPlus - t) ^ (2 / 3 : ℝ)) (𝓝[<] tPlus)
        (𝓝 (touchdownLeadingCoeff m ε₀ S V)) ∧
      ((fun t ↦ g - x t) ~[𝓝[<] tPlus]
        fun t ↦ touchdownLeadingCoeff m ε₀ S V * (tPlus - t) ^ (2 / 3 : ℝ)) ∧
      ((fun t ↦ x t - (g - touchdownLeadingCoeff m ε₀ S V * (tPlus - t) ^ (2 / 3 : ℝ)))
        =o[𝓝[<] tPlus] fun t ↦ (tPlus - t) ^ (2 / 3 : ℝ)) := by
  have hsolP : IsMemsPhaseSolution m c k b g ε₀ S V tPlus x (derivWithin x (Ici 0)) :=
    (isMemsSolution_def m c k b g ε₀ S V tPlus x).mp hsol
  let L : ℝ := (3 / 2 : ℝ) * Real.sqrt (ε₀ * S * V ^ 2 / m)
  have hL_pos : 0 < L := by positivity
  have hpow := (Real.continuousAt_rpow_const L (2 / 3 : ℝ) (Or.inl hL_pos.ne')).tendsto.comp
    (hsol.gap_rpow_three_halves_div_tendsto hm hc hg hε₀ hS hV hlim)
  have hIoo : Ioo 0 tPlus ∈ 𝓝[<] tPlus := by
    rw [← Ioi_inter_Iio]
    exact Filter.inter_mem (eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds hsolP.pos))
      self_mem_nhdsWithin
  have hA_eq : L ^ (2 / 3 : ℝ) = touchdownLeadingCoeff m ε₀ S V :=
    (touchdownLeadingCoeff_eq_rpow_two_thirds hm.le hε₀.le hS.le).symm
  have hdiv_lim : Tendsto (fun t ↦ (g - x t) / (tPlus - t) ^ (2 / 3 : ℝ)) (𝓝[<] tPlus)
      (𝓝 (touchdownLeadingCoeff m ε₀ S V)) := by
    rw [← hA_eq]
    refine hpow.congr' ((eventually_mem_set.mpr hIoo).mono fun t ht ↦ ?_)
    have hgx_nonneg : 0 ≤ g - x t := (sub_pos.mpr (hsolP.lt_gap ⟨ht.1.le, ht.2⟩)).le
    have hgap_nonneg : 0 ≤ tPlus - t := (sub_pos.mpr ht.2).le
    dsimp only [Function.comp_def]
    rw [Real.div_rpow (Real.rpow_nonneg hgx_nonneg _) hgap_nonneg,
      ← Real.rpow_mul hgx_nonneg, show (3 / 2 : ℝ) * (2 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]
  have hA_pos : 0 < touchdownLeadingCoeff m ε₀ S V :=
    touchdownLeadingCoeff_pos hm hε₀ hS hV
  have hratio_one : Tendsto
      ((fun t ↦ g - x t) / fun t ↦ touchdownLeadingCoeff m ε₀ S V * (tPlus - t) ^ (2 / 3 : ℝ))
      (𝓝[<] tPlus) (𝓝 1) := by
    have h1 : Tendsto
        (fun t ↦ ((g - x t) / (tPlus - t) ^ (2 / 3 : ℝ)) / touchdownLeadingCoeff m ε₀ S V)
        (𝓝[<] tPlus) (𝓝 (touchdownLeadingCoeff m ε₀ S V / touchdownLeadingCoeff m ε₀ S V)) :=
      hdiv_lim.div_const _
    rw [div_self hA_pos.ne'] at h1
    refine h1.congr fun t ↦ ?_
    dsimp only [Pi.div_apply]
    ring
  have hequiv : (fun t ↦ g - x t) ~[𝓝[<] tPlus]
      fun t ↦ touchdownLeadingCoeff m ε₀ S V * (tPlus - t) ^ (2 / 3 : ℝ) :=
    Asymptotics.isEquivalent_of_tendsto_one hratio_one
  have ho : (fun t ↦ x t - (g - touchdownLeadingCoeff m ε₀ S V * (tPlus - t) ^ (2 / 3 : ℝ)))
      =o[𝓝[<] tPlus] fun t ↦ (tPlus - t) ^ (2 / 3 : ℝ) := by
    have hlo : (fun t ↦ (g - x t) - touchdownLeadingCoeff m ε₀ S V * (tPlus - t) ^ (2 / 3 : ℝ))
        =o[𝓝[<] tPlus] fun t ↦ touchdownLeadingCoeff m ε₀ S V * (tPlus - t) ^ (2 / 3 : ℝ) :=
      hequiv.isLittleO
    have hlo_neg := hlo.neg_left.of_const_mul_right (c := touchdownLeadingCoeff m ε₀ S V)
    refine hlo_neg.congr' (EventuallyEq.of_eq (funext fun t ↦ by ring)) EventuallyEq.rfl
  exact ⟨hdiv_lim, hequiv, ho⟩

/-! ### 4. Headline touchdown theorems (Linear, Hard, Soft, Unified) -/

/-- General finite-time touchdown and asymptotic theorem whenever `pullbackPolyF > 0` on
`[0, g]`. -/
theorem exists_touchdown_of_pullbackPolyF_pos {m c k b g ε₀ S V : ℝ}
    (hm : 0 < m) (hc : 0 ≤ c) (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hF : ∀ φ ∈ Icc 0 g, 0 < pullbackPolyF b k g ε₀ S V φ) :
    ∃ x : ℝ → ℝ, ∃ tPlus : ℝ,
      0 < tPlus ∧
      IsMemsSolution m c k b g ε₀ S V tPlus x ∧
      (∀ T y, IsMemsSolution m c k b g ε₀ S V T y → T ≤ tPlus ∧ EqOn y x (Ico 0 T)) ∧
      (∀ t ∈ Ioo 0 tPlus, 0 < deriv x t) ∧
      StrictMonoOn x (Ico 0 tPlus) ∧
      Tendsto x (𝓝[<] tPlus) (𝓝 g) ∧
      Tendsto (deriv x) (𝓝[<] tPlus) atTop ∧
      IsTouchdownSolution m c k b g ε₀ S V x ∧
      Tendsto (fun t ↦ (g - x t) / (tPlus - t) ^ (2 / 3 : ℝ)) (𝓝[<] tPlus)
        (𝓝 (touchdownLeadingCoeff m ε₀ S V)) ∧
      ((fun t ↦ g - x t) ~[𝓝[<] tPlus]
        fun t ↦ touchdownLeadingCoeff m ε₀ S V * (tPlus - t) ^ (2 / 3 : ℝ)) ∧
      ((fun t ↦ x t - (g - touchdownLeadingCoeff m ε₀ S V * (tPlus - t) ^ (2 / 3 : ℝ)))
        =o[𝓝[<] tPlus] fun t ↦ (tPlus - t) ^ (2 / 3 : ℝ)) := by
  obtain ⟨x, tPlus, htPlus, hsol, hlim, huniq⟩ :=
    exists_touchdownApproach_of_pullbackPolyF_pos hm hc hg hε₀ hS hV hF
  obtain ⟨hderiv_pos, hmono⟩ := hsol.deriv_pos_of_pullbackPolyF_pos hm hc hg hε₀ hS hV hF
  obtain ⟨hv_atTop, htd⟩ := hsol.tendsto_deriv_atTop_of_tendsto_gap hm hc hg hε₀ hS hV hlim
  obtain ⟨hdiv_lim, hequiv, ho⟩ :=
    hsol.touchdown_asymptotic_of_tendsto_gap hm hc hg hε₀ hS hV hlim
  exact ⟨x, tPlus, htPlus, hsol, huniq, hderiv_pos, hmono, hlim, hv_atTop, htd, hdiv_lim,
    hequiv, ho⟩

/-- Linear-spring (`b = 0`) touchdown theorem when `K = linearPullInConst m k g ε₀ S V > 0`:
the solution touches down in finite time `t_+ > 0` with strictly positive velocity on `(0, t_+)`
and satisfies `g - x(t) ~ A (t_+ - t)^(2/3)` as `t → t_+^-`. -/
theorem theorem_2_1_i {m c k g ε₀ S V : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hk : 0 < k) (hg : 0 < g)
    (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hK : 0 < linearPullInConst m k g ε₀ S V) :
    ∃ x : ℝ → ℝ, ∃ tPlus : ℝ,
      0 < tPlus ∧
      IsMemsSolution m c k 0 g ε₀ S V tPlus x ∧
      (∀ T y, IsMemsSolution m c k 0 g ε₀ S V T y → T ≤ tPlus ∧ EqOn y x (Ico 0 T)) ∧
      (∀ t ∈ Ioo 0 tPlus, 0 < deriv x t) ∧
      StrictMonoOn x (Ico 0 tPlus) ∧
      Tendsto x (𝓝[<] tPlus) (𝓝 g) ∧
      Tendsto (deriv x) (𝓝[<] tPlus) atTop ∧
      IsTouchdownSolution m c k 0 g ε₀ S V x ∧
      Tendsto (fun t ↦ (g - x t) / (tPlus - t) ^ (2 / 3 : ℝ)) (𝓝[<] tPlus)
        (𝓝 (touchdownLeadingCoeff m ε₀ S V)) ∧
      ((fun t ↦ g - x t) ~[𝓝[<] tPlus]
        fun t ↦ touchdownLeadingCoeff m ε₀ S V * (tPlus - t) ^ (2 / 3 : ℝ)) := by
  have hF23 : 0 < pullbackPolyF 0 k g ε₀ S V (2 * g / 3) := by
    rw [pullbackPolyF_two_thirds_eq_mul_linearPullInConst hm.ne']
    exact mul_pos hm hK
  have hF := linearEquil_no_roots hk hg hF23
  obtain ⟨x, tPlus, htPlus, hsol, huniq, hdp, hmono, hlim, hv, htd, hdiv, heq, _⟩ :=
    exists_touchdown_of_pullbackPolyF_pos hm hc.le hg hε₀ hS hV hF
  exact ⟨x, tPlus, htPlus, hsol, huniq, hdp, hmono, hlim, hv, htd, hdiv, heq⟩

/-- Voltage formulation of the linear-spring (`b = 0`) touchdown result for `V* < V`. -/
theorem theorem_2_1_i_of_pullInVoltage_lt {m c k g ε₀ S V : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hk : 0 < k) (hg : 0 < g)
    (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : pullInVoltage k g ε₀ S < V) :
    ∃ x : ℝ → ℝ, ∃ tPlus : ℝ,
      0 < tPlus ∧
      IsMemsSolution m c k 0 g ε₀ S V tPlus x ∧
      (∀ T y, IsMemsSolution m c k 0 g ε₀ S V T y → T ≤ tPlus ∧ EqOn y x (Ico 0 T)) ∧
      (∀ t ∈ Ioo 0 tPlus, 0 < deriv x t) ∧
      StrictMonoOn x (Ico 0 tPlus) ∧
      Tendsto x (𝓝[<] tPlus) (𝓝 g) ∧
      Tendsto (deriv x) (𝓝[<] tPlus) atTop ∧
      IsTouchdownSolution m c k 0 g ε₀ S V x ∧
      Tendsto (fun t ↦ (g - x t) / (tPlus - t) ^ (2 / 3 : ℝ)) (𝓝[<] tPlus)
        (𝓝 (touchdownLeadingCoeff m ε₀ S V)) ∧
      ((fun t ↦ g - x t) ~[𝓝[<] tPlus]
        fun t ↦ touchdownLeadingCoeff m ε₀ S V * (tPlus - t) ^ (2 / 3 : ℝ)) := by
  have hVpos : 0 < V := (pullInVoltage_pos hk hg hε₀ hS).trans hV
  exact theorem_2_1_i hm hc hk hg hε₀ hS hVpos
    ((linearPullInConst_pos_iff hm hk hg hε₀ hS hVpos).mpr hV)

/-- Hard-spring (`b > 0`) touchdown theorem when `F(hardCriticalPhi b k g) > 0`. -/
theorem theorem_2_2_i_hard {m c k b g ε₀ S V : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hb : 0 < b) (hk : 0 < k) (hg : 0 < g)
    (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hF : 0 < pullbackPolyF b k g ε₀ S V (hardCriticalPhi b k g)) :
    ∃ x : ℝ → ℝ, ∃ tPlus : ℝ,
      0 < tPlus ∧
      IsMemsSolution m c k b g ε₀ S V tPlus x ∧
      (∀ T y, IsMemsSolution m c k b g ε₀ S V T y → T ≤ tPlus ∧ EqOn y x (Ico 0 T)) ∧
      (∀ t ∈ Ioo 0 tPlus, 0 < deriv x t) ∧
      StrictMonoOn x (Ico 0 tPlus) ∧
      Tendsto x (𝓝[<] tPlus) (𝓝 g) ∧
      Tendsto (deriv x) (𝓝[<] tPlus) atTop ∧
      IsTouchdownSolution m c k b g ε₀ S V x ∧
      Tendsto (fun t ↦ (g - x t) / (tPlus - t) ^ (2 / 3 : ℝ)) (𝓝[<] tPlus)
        (𝓝 (touchdownLeadingCoeff m ε₀ S V)) ∧
      ((fun t ↦ g - x t) ~[𝓝[<] tPlus]
        fun t ↦ touchdownLeadingCoeff m ε₀ S V * (tPlus - t) ^ (2 / 3 : ℝ)) := by
  obtain ⟨x, tPlus, htPlus, hsol, huniq, hdp, hmono, hlim, hv, htd, hdiv, heq, _⟩ :=
    exists_touchdown_of_pullbackPolyF_pos hm hc.le hg hε₀ hS hV
      (hardEquil_no_roots hb hk hg hF)
  exact ⟨x, tPlus, htPlus, hsol, huniq, hdp, hmono, hlim, hv, htd, hdiv, heq⟩

/-- Soft-spring (`b = -β < 0`) touchdown theorem when `F(softCriticalPhi β k g) > 0`. -/
theorem theorem_2_2_i_soft {m c k β g ε₀ S V : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hβ : 0 < β) (hk : 0 < k) (hg : 0 < g)
    (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hF : 0 < pullbackPolyF (-β) k g ε₀ S V (softCriticalPhi β k g)) :
    ∃ x : ℝ → ℝ, ∃ tPlus : ℝ,
      0 < tPlus ∧
      IsMemsSolution m c k (-β) g ε₀ S V tPlus x ∧
      (∀ T y, IsMemsSolution m c k (-β) g ε₀ S V T y → T ≤ tPlus ∧ EqOn y x (Ico 0 T)) ∧
      (∀ t ∈ Ioo 0 tPlus, 0 < deriv x t) ∧
      StrictMonoOn x (Ico 0 tPlus) ∧
      Tendsto x (𝓝[<] tPlus) (𝓝 g) ∧
      Tendsto (deriv x) (𝓝[<] tPlus) atTop ∧
      IsTouchdownSolution m c k (-β) g ε₀ S V x ∧
      Tendsto (fun t ↦ (g - x t) / (tPlus - t) ^ (2 / 3 : ℝ)) (𝓝[<] tPlus)
        (𝓝 (touchdownLeadingCoeff m ε₀ S V)) ∧
      ((fun t ↦ g - x t) ~[𝓝[<] tPlus]
        fun t ↦ touchdownLeadingCoeff m ε₀ S V * (tPlus - t) ^ (2 / 3 : ℝ)) := by
  obtain ⟨x, tPlus, htPlus, hsol, huniq, hdp, hmono, hlim, hv, htd, hdiv, heq, _⟩ :=
    exists_touchdown_of_pullbackPolyF_pos hm hc.le hg hε₀ hS hV
      (softEquil_no_roots hβ hk hg hε₀ hS hV hF)
  exact ⟨x, tPlus, htPlus, hsol, huniq, hdp, hmono, hlim, hv, htd, hdiv, heq⟩

/-- Nonlinear-spring (`b ≠ 0`) touchdown theorem combining the hard-spring (`b > 0`, unique
root of `G` in `(0, g)`) and soft-spring (`b < 0`, unique root of `G` in `(2g/3, g)`) regimes. -/
theorem theorem_2_2_i {m c k b g ε₀ S V : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hb : b ≠ 0) (hk : 0 < k) (hg : 0 < g)
    (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hF : 0 < if 0 < b then pullbackPolyF b k g ε₀ S V (hardCriticalPhi b k g)
      else pullbackPolyF b k g ε₀ S V (softCriticalPhi (-b) k g)) :
    let φStar := if 0 < b then hardCriticalPhi b k g else softCriticalPhi (-b) k g
    φStar ∈ Ioo 0 g ∧
      pullbackPolyG b k g φStar = 0 ∧
      (0 < b → ∃! φ ∈ Ioo 0 g, pullbackPolyG b k g φ = 0) ∧
      (b < 0 → ∃! φ ∈ Ioo (2 * g / 3) g, pullbackPolyG b k g φ = 0) ∧
      ∃ x : ℝ → ℝ, ∃ tPlus : ℝ,
        0 < tPlus ∧
        IsMemsSolution m c k b g ε₀ S V tPlus x ∧
        (∀ T y, IsMemsSolution m c k b g ε₀ S V T y → T ≤ tPlus ∧ EqOn y x (Ico 0 T)) ∧
        (∀ t ∈ Ioo 0 tPlus, 0 < deriv x t) ∧
        StrictMonoOn x (Ico 0 tPlus) ∧
        Tendsto x (𝓝[<] tPlus) (𝓝 g) ∧
        Tendsto (deriv x) (𝓝[<] tPlus) atTop ∧
        IsTouchdownSolution m c k b g ε₀ S V x ∧
        Tendsto (fun t ↦ (g - x t) / (tPlus - t) ^ (2 / 3 : ℝ)) (𝓝[<] tPlus)
          (𝓝 (touchdownLeadingCoeff m ε₀ S V)) ∧
        ((fun t ↦ g - x t) ~[𝓝[<] tPlus]
          fun t ↦ touchdownLeadingCoeff m ε₀ S V * (tPlus - t) ^ (2 / 3 : ℝ)) := by
  have hF_crit : 0 < pullbackPolyF b k g ε₀ S V (criticalPhi b k g) := by
    rcases lt_or_gt_of_ne hb with hb_neg | hb_pos
    · rw [criticalPhi_neg hb_neg]
      simpa only [hb_neg.not_gt, ite_false] using hF
    · rw [criticalPhi_pos hb_pos]
      simpa only [hb_pos, ite_true] using hF
  have hφ_eq : (if 0 < b then hardCriticalPhi b k g else softCriticalPhi (-b) k g) =
      criticalPhi b k g := by
    rw [criticalPhi_def, ite_eq_right hb]
  have hsoft_uniq : b < 0 → ∃! φ ∈ Ioo (2 * g / 3) g, pullbackPolyG b k g φ = 0 := by
    intro hb_neg
    obtain ⟨φ, ⟨hφ_mem, hφ_eq⟩, huniq⟩ :=
      existsUnique_root_pullbackPolyGTilde_Ioo_two_thirds (neg_pos.mpr hb_neg) hk hg
    refine ⟨φ, ⟨hφ_mem, ?_⟩, fun y ⟨hy_mem, hy_eq⟩ ↦ huniq y ⟨hy_mem, ?_⟩⟩
    · have h1 : -pullbackPolyG b k g φ = 0 := by
        simpa only [pullbackPolyGTilde_eq_neg_pullbackPolyG, neg_neg] using hφ_eq
      linarith
    · simpa only [pullbackPolyGTilde_eq_neg_pullbackPolyG, neg_neg, neg_eq_zero] using hy_eq
  obtain ⟨x, tPlus, htPlus, hsol, huniq, hdp, hmono, hlim, hv, htd, hdiv, heq, _⟩ :=
    exists_touchdown_of_pullbackPolyF_pos hm hc.le hg hε₀ hS hV
      (pullbackPolyF_pos_of_criticalPhi_pos hk hg hε₀ hS hV hF_crit)
  refine ⟨hφ_eq ▸ criticalPhi_mem_Ioo hk hg, hφ_eq ▸ pullbackPolyG_criticalPhi hk hg,
    fun hb_pos ↦ existsUnique_root_pullbackPolyG hb_pos hk hg, hsoft_uniq,
    x, tPlus, htPlus, hsol, huniq, hdp, hmono, hlim, hv, htd, hdiv, heq⟩

/-- Unified finite-time touchdown theorem valid for all `b : ℝ` (including `b = 0`, `b > 0`, and
`b < 0`) whenever `0 < pullbackPolyF b k g ε₀ S V (criticalPhi b k g)`. -/
theorem theorem_touchdown_unified {m c k b g ε₀ S V : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hk : 0 < k) (hg : 0 < g)
    (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hF : 0 < pullbackPolyF b k g ε₀ S V (criticalPhi b k g)) :
    ∃ x : ℝ → ℝ, ∃ tPlus : ℝ,
      0 < tPlus ∧
      IsMemsSolution m c k b g ε₀ S V tPlus x ∧
      (∀ T y, IsMemsSolution m c k b g ε₀ S V T y → T ≤ tPlus ∧ EqOn y x (Ico 0 T)) ∧
      (∀ t ∈ Ioo 0 tPlus, 0 < deriv x t) ∧
      StrictMonoOn x (Ico 0 tPlus) ∧
      Tendsto x (𝓝[<] tPlus) (𝓝 g) ∧
      Tendsto (deriv x) (𝓝[<] tPlus) atTop ∧
      IsTouchdownSolution m c k b g ε₀ S V x ∧
      Tendsto (fun t ↦ (g - x t) / (tPlus - t) ^ (2 / 3 : ℝ)) (𝓝[<] tPlus)
        (𝓝 (touchdownLeadingCoeff m ε₀ S V)) ∧
      ((fun t ↦ g - x t) ~[𝓝[<] tPlus]
        fun t ↦ touchdownLeadingCoeff m ε₀ S V * (tPlus - t) ^ (2 / 3 : ℝ)) := by
  obtain ⟨x, tPlus, htPlus, hsol, huniq, hdp, hmono, hlim, hv, htd, hdiv, heq, _⟩ :=
    exists_touchdown_of_pullbackPolyF_pos hm hc.le hg hε₀ hS hV
      (pullbackPolyF_pos_of_criticalPhi_pos hk hg hε₀ hS hV hF)
  exact ⟨x, tPlus, htPlus, hsol, huniq, hdp, hmono, hlim, hv, htd, hdiv, heq⟩

end

end Papers.arxiv_2606_06796
