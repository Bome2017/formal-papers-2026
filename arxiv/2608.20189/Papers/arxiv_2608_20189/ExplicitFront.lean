module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Diego Guevara, Sabrina Roscani, Piotr Rybka, and Vaughan Voller, "On the closed solution of a
problem coupling fluid infiltration with a hydration reaction", arXiv:2608.20189,
https://arxiv.org/abs/2608.20189. Original paper copyright (c) 2026 Diego Guevara, Sabrina
Roscani, Piotr Rybka, and Vaughan Voller, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2608_20189/README.md. -/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Explicit Free Boundary and Auxiliary Function for Infiltration–Hydration

Explicit closed-form auxiliary function `J` and moving free boundary `s` for the dimensionless
one-dimensional fluid infiltration problem coupled with a first-order hydration reaction, valid
uniformly for all positive porosities `φ > 0` and all hydration consumption parameters `Y : ℝ`
(including `Y = 0`, `-φ < Y < 0`, `φ + Y = 0`, and `Y < -φ`).

## Main declarations

- **Auxiliary function `J`**: `Papers.arxiv_2608_20189.explicitJ`,
  `Papers.arxiv_2608_20189.explicitJ_def`,
  `Papers.arxiv_2608_20189.explicitJ_zero`,
  `Papers.arxiv_2608_20189.explicitJ_of_sum_eq_zero`,
  `Papers.arxiv_2608_20189.explicitJ_of_sum_ne_zero`,
  `Papers.arxiv_2608_20189.explicitJ_pos`,
  `Papers.arxiv_2608_20189.continuous_explicitJ`,
  `Papers.arxiv_2608_20189.hasDerivAt_explicitJ`,
  `Papers.arxiv_2608_20189.deriv_explicitJ_pos`,
  `Papers.arxiv_2608_20189.explicitJ_ode`,
  `Papers.arxiv_2608_20189.eq_explicitJ_of_ode`.
- **Squared free boundary `s²`**: `Papers.arxiv_2608_20189.explicitFrontSq`,
  `Papers.arxiv_2608_20189.explicitFrontSq_def`,
  `Papers.arxiv_2608_20189.explicitFrontSq_zero`,
  `Papers.arxiv_2608_20189.explicitFrontSq_of_hydration_zero`,
  `Papers.arxiv_2608_20189.explicitFrontSq_of_sum_eq_zero`,
  `Papers.arxiv_2608_20189.explicitFrontSq_of_sum_ne_zero`,
  `Papers.arxiv_2608_20189.hasDerivAt_explicitFrontSq`,
  `Papers.arxiv_2608_20189.hasDerivAt_explicitFrontSq_eq_two_mul_add`,
  `Papers.arxiv_2608_20189.explicitFrontSq_pos`,
  `Papers.arxiv_2608_20189.explicitFrontSq_nonneg`,
  `Papers.arxiv_2608_20189.continuous_explicitFrontSq`,
  `Papers.arxiv_2608_20189.strictMonoOn_explicitFrontSq`,
  `Papers.arxiv_2608_20189.tendsto_explicitFrontSq_atTop`,
  `Papers.arxiv_2608_20189.eq_explicitFrontSq_of_ode`.
- **Free boundary `s`**: `Papers.arxiv_2608_20189.explicitFront`,
  `Papers.arxiv_2608_20189.explicitFront_def`,
  `Papers.arxiv_2608_20189.explicitFront_zero`,
  `Papers.arxiv_2608_20189.explicitFront_sq`,
  `Papers.arxiv_2608_20189.explicitFront_of_hydration_zero`,
  `Papers.arxiv_2608_20189.explicitFront_of_sum_eq_zero`,
  `Papers.arxiv_2608_20189.explicitFront_of_sum_ne_zero`,
  `Papers.arxiv_2608_20189.explicitFront_pos`,
  `Papers.arxiv_2608_20189.explicitFront_nonneg`,
  `Papers.arxiv_2608_20189.continuousOn_explicitFront`,
  `Papers.arxiv_2608_20189.contDiffOn_explicitFront`,
  `Papers.arxiv_2608_20189.hasDerivAt_explicitFront`,
  `Papers.arxiv_2608_20189.hasDerivAt_explicitFront_eq_add_div`,
  `Papers.arxiv_2608_20189.deriv_explicitFront_pos`,
  `Papers.arxiv_2608_20189.mul_deriv_explicitFront_eq`,
  `Papers.arxiv_2608_20189.mul_deriv_explicitFront_eq_deriv_add`,
  `Papers.arxiv_2608_20189.strictMonoOn_explicitFront`,
  `Papers.arxiv_2608_20189.tendsto_explicitFront_atTop`.

## Source correspondence

Corresponds to Section 3 (lines 242–335) of `main__1_.tex`
(`arXiv:2608.20189`):
- Explicit auxiliary function:
  `Papers.arxiv_2608_20189.explicitJ`,
  `Papers.arxiv_2608_20189.explicitJ_ode`,
  `Papers.arxiv_2608_20189.eq_explicitJ_of_ode`.
- Explicit squared free boundary: `Papers.arxiv_2608_20189.explicitFrontSq`,
  `Papers.arxiv_2608_20189.explicitFrontSq_of_hydration_zero`,
  `Papers.arxiv_2608_20189.explicitFrontSq_of_sum_eq_zero`,
  `Papers.arxiv_2608_20189.hasDerivAt_explicitFrontSq`,
  `Papers.arxiv_2608_20189.hasDerivAt_explicitFrontSq_eq_two_mul_add`,
  `Papers.arxiv_2608_20189.eq_explicitFrontSq_of_ode`.
- Explicit free boundary: `Papers.arxiv_2608_20189.explicitFront`,
  `Papers.arxiv_2608_20189.explicitFront_pos`,
  `Papers.arxiv_2608_20189.strictMonoOn_explicitFront`,
  `Papers.arxiv_2608_20189.tendsto_explicitFront_atTop`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology

noncomputable section

namespace Papers.arxiv_2608_20189

/-! ### Auxiliary function `J` -/

/-- Explicit solution `J(t)` to the linear auxiliary ODE `J'(t) + (1 + Y / φ) * J(t) = 1 / (2 * φ)`
with initial condition `J(0) = 0`, extended continuously across the resonant case `φ + Y = 0`. -/
def explicitJ (φ Y t : ℝ) : ℝ :=
  if φ + Y = 0 then t / (2 * φ) else (1 - Real.exp (-(1 + Y / φ) * t)) / (2 * φ + 2 * Y)

/-- Definitional unfolding lemma for `explicitJ`. -/
lemma explicitJ_def (φ Y t : ℝ) :
    explicitJ φ Y t =
      if φ + Y = 0 then t / (2 * φ) else (1 - Real.exp (-(1 + Y / φ) * t)) / (2 * φ + 2 * Y) :=
  rfl

/-- Initial value `explicitJ φ Y 0 = 0`. -/
@[simp, grind =]
lemma explicitJ_zero (φ Y : ℝ) : explicitJ φ Y 0 = 0 := by
  by_cases h : φ + Y = 0 <;> simp [explicitJ_def, h]

/-- Evaluation of `explicitJ` in the resonant case `φ + Y = 0`. -/
lemma explicitJ_of_sum_eq_zero {φ Y : ℝ} (h : φ + Y = 0) (t : ℝ) :
    explicitJ φ Y t = t / (2 * φ) :=
  ite_eq_left h

/-- Evaluation of `explicitJ` in the non-resonant case `φ + Y ≠ 0`. -/
lemma explicitJ_of_sum_ne_zero {φ Y : ℝ} (h : φ + Y ≠ 0) (t : ℝ) :
    explicitJ φ Y t = (1 - Real.exp (-(1 + Y / φ) * t)) / (2 * φ + 2 * Y) :=
  ite_eq_right h

/-- For `0 < φ` and any `Y : ℝ`, `explicitJ φ Y t` is strictly positive for all `t > 0`. -/
lemma explicitJ_pos {φ : ℝ} (hφ : 0 < φ) (Y : ℝ) {t : ℝ} (ht : 0 < t) :
    0 < explicitJ φ Y t := by
  rcases lt_trichotomy (φ + Y) 0 with hlt | heq | hgt
  · rw [explicitJ_of_sum_ne_zero hlt.ne]
    have hrate : 1 + Y / φ < 0 := by
      have h1 : 1 + Y / φ = (φ + Y) / φ := by field_simp [hφ.ne']
      rw [h1]
      exact div_neg_of_neg_of_pos hlt hφ
    have hexp : 1 < Real.exp (-(1 + Y / φ) * t) := by
      rw [Real.one_lt_exp_iff]
      exact mul_pos (neg_pos.mpr hrate) ht
    exact div_pos_of_neg_of_neg (sub_neg.mpr hexp) (by linarith)
  · rw [explicitJ_of_sum_eq_zero heq]
    exact div_pos ht (by positivity)
  · rw [explicitJ_of_sum_ne_zero hgt.ne']
    have hrate : 0 < 1 + Y / φ := by
      have h1 : 1 + Y / φ = (φ + Y) / φ := by field_simp [hφ.ne']
      rw [h1]
      exact div_pos hgt hφ
    have hexp : Real.exp (-(1 + Y / φ) * t) < 1 := by
      rw [Real.exp_lt_one_iff]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos hrate) ht
    exact div_pos (sub_pos.mpr hexp) (by linarith)

/-- For all `φ, Y : ℝ`, `t ↦ explicitJ φ Y t` is continuous on `ℝ`. -/
lemma continuous_explicitJ (φ Y : ℝ) : Continuous (explicitJ φ Y) := by
  by_cases h : φ + Y = 0
  · have hfun : explicitJ φ Y = fun t ↦ t / (2 * φ) := funext (explicitJ_of_sum_eq_zero h)
    rw [hfun]
    fun_prop
  · have hfun : explicitJ φ Y = fun t ↦ (1 - Real.exp (-(1 + Y / φ) * t)) / (2 * φ + 2 * Y) :=
      funext (explicitJ_of_sum_ne_zero h)
    rw [hfun]
    fun_prop

/-- For `0 < φ` and all `Y, t : ℝ`, `explicitJ φ Y` has derivative
`exp (-(1 + Y / φ) * t) / (2 * φ)` at `t`. -/
lemma hasDerivAt_explicitJ {φ : ℝ} (hφ : 0 < φ) (Y t : ℝ) :
    HasDerivAt (explicitJ φ Y) (Real.exp (-(1 + Y / φ) * t) / (2 * φ)) t := by
  by_cases hsum : φ + Y = 0
  · have hfun : explicitJ φ Y = fun s ↦ s / (2 * φ) := funext (explicitJ_of_sum_eq_zero hsum)
    have hrate : 1 + Y / φ = 0 := by
      have hφ0 : φ ≠ 0 := hφ.ne'
      field_simp
      linarith
    rw [hfun]
    simpa [hrate] using (hasDerivAt_id t).div_const (2 * φ)
  · have hfun : explicitJ φ Y = fun s ↦ (1 - Real.exp (-(1 + Y / φ) * s)) / (2 * φ + 2 * Y) :=
      funext (explicitJ_of_sum_ne_zero hsum)
    rw [hfun]
    have hlin : HasDerivAt (fun s : ℝ ↦ -(1 + Y / φ) * s) (-(1 + Y / φ)) t := by
      simpa using (hasDerivAt_id t).const_mul (-(1 + Y / φ))
    have hexp := hlin.exp
    have hfull := ((hasDerivAt_const t 1).fun_sub hexp).div_const (2 * φ + 2 * Y)
    convert hfull using 1
    have hφ0 : φ ≠ 0 := hφ.ne'
    field_simp
    ring

/-- For `0 < φ` and all `Y, t : ℝ`, the derivative of `explicitJ φ Y` at `t` is strictly
positive. -/
lemma deriv_explicitJ_pos {φ : ℝ} (hφ : 0 < φ) (Y t : ℝ) :
    0 < deriv (explicitJ φ Y) t := by
  rw [(hasDerivAt_explicitJ hφ Y t).deriv]
  positivity

/-- For `0 < φ` and all `Y, t : ℝ`, `explicitJ φ Y` satisfies the linear ODE
`J'(t) + (1 + Y / φ) * J(t) = 1 / (2 * φ)`. -/
theorem explicitJ_ode {φ : ℝ} (hφ : 0 < φ) (Y t : ℝ) :
    deriv (explicitJ φ Y) t + (1 + Y / φ) * explicitJ φ Y t = 1 / (2 * φ) := by
  rw [(hasDerivAt_explicitJ hφ Y t).deriv]
  by_cases hsum : φ + Y = 0
  · rw [explicitJ_of_sum_eq_zero hsum]
    have hrate : 1 + Y / φ = 0 := by
      have hφ0 : φ ≠ 0 := hφ.ne'
      field_simp
      linarith
    simp [hrate]
  · rw [explicitJ_of_sum_ne_zero hsum]
    have hφ0 : φ ≠ 0 := hφ.ne'
    field_simp
    ring

/-- Uniqueness for the auxiliary ODE: for `0 < φ`, any function `J` with `J(t) → 0` as `t → 0⁺`
satisfying `J'(t) = 1 / (2 * φ) - (1 + Y / φ) * J(t)` on `(0, ∞)` agrees with `explicitJ φ Y`
on `(0, ∞)`. -/
theorem eq_explicitJ_of_ode {φ Y : ℝ} (hφ : 0 < φ) {J : ℝ → ℝ}
    (hJ0 : Filter.Tendsto J (𝓝[>] 0) (𝓝 0))
    (hJ : ∀ t > 0, HasDerivAt J (1 / (2 * φ) - (1 + Y / φ) * J t) t) :
    ∀ t > 0, J t = explicitJ φ Y t := by
  let k : ℝ := 1 + Y / φ
  let u : ℝ → ℝ := fun s ↦ Real.exp (k * s) * (J s - explicitJ φ Y s)
  have hu_deriv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt u 0 s := by
    intro s hs
    have hJexp : HasDerivAt (explicitJ φ Y) (1 / (2 * φ) - k * explicitJ φ Y s) s := by
      have hode := explicitJ_ode hφ Y s
      have hd := hasDerivAt_explicitJ hφ Y s
      rw [hd.deriv] at hode
      convert hd using 1
      dsimp only [k]
      linarith
    have hdiff : HasDerivAt (fun r ↦ J r - explicitJ φ Y r) (-k * (J s - explicitJ φ Y s)) s := by
      convert (hJ s hs).fun_sub hJexp using 1
      dsimp only [k]
      ring
    have hexp : HasDerivAt (fun r ↦ Real.exp (k * r)) (k * Real.exp (k * s)) s := by
      have hl : HasDerivAt (fun r : ℝ ↦ k * r) k s := by simpa using (hasDerivAt_id s).const_mul k
      simpa [mul_comm] using hl.exp
    convert hexp.fun_mul hdiff using 1
    ring
  have hu_diff : DifferentiableOn ℝ u (Ioi 0) :=
    fun s hs ↦ (hu_deriv s hs).differentiableAt.differentiableWithinAt
  have hu_zero : (Ioi (0 : ℝ)).EqOn (deriv u) 0 :=
    fun s hs ↦ (hu_deriv s hs).deriv
  have hu_const : ∀ ⦃x y : ℝ⦄, x ∈ Ioi (0 : ℝ) → y ∈ Ioi (0 : ℝ) → u x = u y :=
    fun x y hx hy ↦ isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hu_diff hu_zero hx hy
  have hu_tendsto : Filter.Tendsto u (𝓝[>] 0) (𝓝 0) := by
    have hexp0 : Filter.Tendsto (fun s : ℝ ↦ Real.exp (k * s)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun s : ℝ ↦ Real.exp (k * s)) := by fun_prop
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hJexp0 : Filter.Tendsto (explicitJ φ Y) (𝓝[>] 0) (𝓝 0) := by
      simpa using
        ((continuous_explicitJ φ Y).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    simpa using hexp0.mul (hJ0.sub hJexp0)
  intro t ht
  have hu_t : Filter.Tendsto u (𝓝[>] 0) (𝓝 (u t)) :=
    tendsto_const_nhds.congr'
      (eventually_mem_nhdsWithin.mono fun s hs ↦ hu_const (mem_Ioi.mpr ht) hs)
  have hut_zero : u t = 0 := tendsto_nhds_unique hu_t hu_tendsto
  have hexp_ne : Real.exp (k * t) ≠ 0 := Real.exp_ne_zero _
  have hsub : J t - explicitJ φ Y t = 0 := (mul_eq_zero.mp hut_zero).resolve_left hexp_ne
  exact sub_eq_zero.mp hsub

/-! ### Squared free boundary `s²` -/

/-- Explicit closed form for the squared free boundary `s(t)^2`, extended continuously across the
resonant case `φ + Y = 0`. -/
def explicitFrontSq (φ Y t : ℝ) : ℝ :=
  if φ + Y = 0 then t / φ + t ^ 2 / (2 * φ)
  else t / (φ + Y) + Y / (φ + Y) ^ 2 * (1 - Real.exp (-(1 + Y / φ) * t))

/-- Definitional unfolding lemma for `explicitFrontSq`. -/
lemma explicitFrontSq_def (φ Y t : ℝ) :
    explicitFrontSq φ Y t =
      if φ + Y = 0 then t / φ + t ^ 2 / (2 * φ)
      else t / (φ + Y) + Y / (φ + Y) ^ 2 * (1 - Real.exp (-(1 + Y / φ) * t)) :=
  rfl

/-- Initial condition `explicitFrontSq φ Y 0 = 0`. -/
@[simp, grind =]
lemma explicitFrontSq_zero (φ Y : ℝ) : explicitFrontSq φ Y 0 = 0 := by
  by_cases h : φ + Y = 0 <;> simp [explicitFrontSq_def, h]

/-- Evaluation of `explicitFrontSq` in the resonant case `φ + Y = 0`. -/
lemma explicitFrontSq_of_sum_eq_zero {φ Y : ℝ} (h : φ + Y = 0) (t : ℝ) :
    explicitFrontSq φ Y t = t / φ + t ^ 2 / (2 * φ) :=
  ite_eq_left h

/-- Evaluation of `explicitFrontSq` in the non-resonant case `φ + Y ≠ 0`. -/
lemma explicitFrontSq_of_sum_ne_zero {φ Y : ℝ} (h : φ + Y ≠ 0) (t : ℝ) :
    explicitFrontSq φ Y t =
      t / (φ + Y) + Y / (φ + Y) ^ 2 * (1 - Real.exp (-(1 + Y / φ) * t)) :=
  ite_eq_right h

/-- In the absence of hydration (`Y = 0`) and for `0 < φ`, `explicitFrontSq φ 0 t = t / φ`. -/
lemma explicitFrontSq_of_hydration_zero {φ : ℝ} (hφ : 0 < φ) (t : ℝ) :
    explicitFrontSq φ 0 t = t / φ := by
  have hsum : φ + (0 : ℝ) ≠ 0 := by simpa using hφ.ne'
  rw [explicitFrontSq_of_sum_ne_zero hsum]
  simp

/-- For `0 < φ` and all `Y, t : ℝ`, `explicitFrontSq φ Y` has derivative
`(1 - 2 * Y * explicitJ φ Y t) / φ` at `t`. -/
lemma hasDerivAt_explicitFrontSq {φ : ℝ} (hφ : 0 < φ) (Y t : ℝ) :
    HasDerivAt (explicitFrontSq φ Y) ((1 - 2 * Y * explicitJ φ Y t) / φ) t := by
  have hφ0 : φ ≠ 0 := hφ.ne'
  by_cases hsum : φ + Y = 0
  · have hfun : explicitFrontSq φ Y = fun s ↦ s / φ + s ^ 2 / (2 * φ) :=
      funext (explicitFrontSq_of_sum_eq_zero hsum)
    rw [hfun, explicitJ_of_sum_eq_zero hsum]
    have h1 : HasDerivAt (fun s : ℝ ↦ s / φ) (1 / φ) t := by
      simpa using (hasDerivAt_id t).div_const φ
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / (2 * φ)) ((2 * t) / (2 * φ)) t := by
      simpa using (hasDerivAt_pow 2 t).div_const (2 * φ)
    convert h1.fun_add h2 using 1
    have hY : Y = -φ := eq_neg_of_add_eq_zero_right hsum
    rw [hY]
    field_simp
    ring
  · have hfun : explicitFrontSq φ Y =
        fun s ↦ s / (φ + Y) + Y / (φ + Y) ^ 2 * (1 - Real.exp (-(1 + Y / φ) * s)) :=
      funext (explicitFrontSq_of_sum_ne_zero hsum)
    rw [hfun, explicitJ_of_sum_ne_zero hsum]
    have hlin : HasDerivAt (fun s : ℝ ↦ -(1 + Y / φ) * s) (-(1 + Y / φ)) t := by
      simpa using (hasDerivAt_id t).const_mul (-(1 + Y / φ))
    have h1 : HasDerivAt (fun s : ℝ ↦ s / (φ + Y)) (1 / (φ + Y)) t := by
      simpa using (hasDerivAt_id t).div_const (φ + Y)
    have h2 := ((hasDerivAt_const t 1).fun_sub hlin.exp).const_mul (Y / (φ + Y) ^ 2)
    convert h1.fun_add h2 using 1
    field_simp
    ring

/-- Alternative form of the derivative of `explicitFrontSq φ Y`: for `0 < φ`, its derivative at `t`
equals `2 * (deriv (explicitJ φ Y) t + explicitJ φ Y t)`. -/
lemma hasDerivAt_explicitFrontSq_eq_two_mul_add {φ : ℝ} (hφ : 0 < φ) (Y t : ℝ) :
    HasDerivAt (explicitFrontSq φ Y) (2 * (deriv (explicitJ φ Y) t + explicitJ φ Y t)) t := by
  convert hasDerivAt_explicitFrontSq hφ Y t using 1
  have hode := explicitJ_ode hφ Y t
  field_simp [hφ.ne'] at hode ⊢
  linarith

/-- For all `φ, Y : ℝ`, `t ↦ explicitFrontSq φ Y t` is continuous on `ℝ`. -/
lemma continuous_explicitFrontSq (φ Y : ℝ) : Continuous (explicitFrontSq φ Y) := by
  by_cases hsum : φ + Y = 0
  · have hfun : explicitFrontSq φ Y = fun t ↦ t / φ + t ^ 2 / (2 * φ) :=
      funext (explicitFrontSq_of_sum_eq_zero hsum)
    rw [hfun]
    fun_prop
  · have hfun : explicitFrontSq φ Y =
        fun t ↦ t / (φ + Y) + Y / (φ + Y) ^ 2 * (1 - Real.exp (-(1 + Y / φ) * t)) :=
      funext (explicitFrontSq_of_sum_ne_zero hsum)
    rw [hfun]
    fun_prop

/-- For `0 < φ` and any `Y : ℝ`, `explicitFrontSq φ Y` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_explicitFrontSq {φ : ℝ} (hφ : 0 < φ) (Y : ℝ) :
    StrictMonoOn (explicitFrontSq φ Y) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (continuous_explicitFrontSq φ Y).continuousOn fun t ht ↦ ?_
  rw [interior_Ici] at ht
  rw [(hasDerivAt_explicitFrontSq_eq_two_mul_add hφ Y t).deriv]
  exact mul_pos zero_lt_two (add_pos (deriv_explicitJ_pos hφ Y t) (explicitJ_pos hφ Y ht))

/-- For `0 < φ` and any `Y : ℝ`, `explicitFrontSq φ Y t` is strictly positive for all `t > 0`. -/
lemma explicitFrontSq_pos {φ : ℝ} (hφ : 0 < φ) (Y : ℝ) {t : ℝ} (ht : 0 < t) :
    0 < explicitFrontSq φ Y t := by
  simpa using strictMonoOn_explicitFrontSq hφ Y (Set.mem_Ici.mpr le_rfl) ht.le ht

/-- For `0 < φ` and any `Y : ℝ`, `explicitFrontSq φ Y t` is nonnegative for all `t ≥ 0`. -/
lemma explicitFrontSq_nonneg {φ : ℝ} (hφ : 0 < φ) (Y : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ explicitFrontSq φ Y t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp
  · exact (explicitFrontSq_pos hφ Y hpos).le

/-- For `0 < φ` and any `Y : ℝ`, `explicitFrontSq φ Y t → +∞` as `t → +∞`. -/
theorem tendsto_explicitFrontSq_atTop {φ : ℝ} (hφ : 0 < φ) (Y : ℝ) :
    Filter.Tendsto (explicitFrontSq φ Y) Filter.atTop Filter.atTop := by
  rcases le_or_gt 0 Y with hY | hY
  · have hsum_pos : 0 < φ + Y := by linarith
    have hbound : ∀ᶠ t in Filter.atTop, t / (φ + Y) ≤ explicitFrontSq φ Y t := by
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      rw [explicitFrontSq_of_sum_ne_zero hsum_pos.ne']
      have hrate : 0 ≤ 1 + Y / φ := by positivity
      have hexp : Real.exp (-(1 + Y / φ) * t) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        nlinarith
      have hterm : 0 ≤ Y / (φ + Y) ^ 2 * (1 - Real.exp (-(1 + Y / φ) * t)) :=
        mul_nonneg (div_nonneg hY (sq_nonneg _)) (sub_nonneg.mpr hexp)
      linarith
    exact tendsto_atTop_mono' Filter.atTop hbound (Filter.tendsto_id.atTop_div_const hsum_pos)
  · have hbound : ∀ᶠ t in Filter.atTop, t / φ ≤ explicitFrontSq φ Y t := by
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      by_cases hsum : φ + Y = 0
      · rw [explicitFrontSq_of_sum_eq_zero hsum]
        have hsq : 0 ≤ t ^ 2 / (2 * φ) := div_nonneg (sq_nonneg t) (by positivity)
        linarith
      · rw [explicitFrontSq_of_sum_ne_zero hsum]
        have hexp : -(1 + Y / φ) * t + 1 ≤ Real.exp (-(1 + Y / φ) * t) :=
          Real.add_one_le_exp _
        have hsub : 1 - Real.exp (-(1 + Y / φ) * t) ≤ (1 + Y / φ) * t := by linarith
        have hcoeff : Y / (φ + Y) ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hY.le (sq_nonneg _)
        have hmul :
            Y / (φ + Y) ^ 2 * ((1 + Y / φ) * t) ≤
              Y / (φ + Y) ^ 2 * (1 - Real.exp (-(1 + Y / φ) * t)) :=
          mul_le_mul_of_nonpos_left hsub hcoeff
        have hid : t / φ = t / (φ + Y) + Y / (φ + Y) ^ 2 * ((1 + Y / φ) * t) := by
          have hφ0 : φ ≠ 0 := hφ.ne'
          field_simp
        linarith
    exact tendsto_atTop_mono' Filter.atTop hbound (Filter.tendsto_id.atTop_div_const hφ)

/-- Uniqueness for the squared free boundary ODE: for `0 < φ`, any function `g` continuous from
the right at `0` with `g 0 = 0` and derivative `(1 - 2 * Y * explicitJ φ Y t) / φ` on `(0, ∞)`
agrees with `explicitFrontSq φ Y` on `[0, ∞)`. -/
theorem eq_explicitFrontSq_of_ode {φ Y : ℝ} (hφ : 0 < φ) {g : ℝ → ℝ}
    (hg0_cont : ContinuousWithinAt g (Set.Ici 0) 0) (hg0 : g 0 = 0)
    (hg : ∀ t > 0, HasDerivAt g ((1 - 2 * Y * explicitJ φ Y t) / φ) t) :
    ∀ t ≥ 0, g t = explicitFrontSq φ Y t := by
  let h : ℝ → ℝ := fun t ↦ g t - explicitFrontSq φ Y t
  have hh_deriv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt h 0 s := fun s hs ↦ by
    simpa [h] using (hg s hs).fun_sub (hasDerivAt_explicitFrontSq hφ Y s)
  have hh_diff : DifferentiableOn ℝ h (Ioi 0) :=
    fun s hs ↦ (hh_deriv s hs).differentiableAt.differentiableWithinAt
  have hh_zero : (Ioi (0 : ℝ)).EqOn (deriv h) 0 :=
    fun s hs ↦ (hh_deriv s hs).deriv
  have hh_const : ∀ ⦃x y : ℝ⦄, x ∈ Ioi (0 : ℝ) → y ∈ Ioi (0 : ℝ) → h x = h y :=
    fun x y hx hy ↦ isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hh_diff hh_zero hx hy
  have hh_tendsto : Filter.Tendsto h (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousWithinAt h (Set.Ici 0) 0 :=
      hg0_cont.sub (continuous_explicitFrontSq φ Y).continuousAt.continuousWithinAt
    have hh0 : h 0 = 0 := by simp [h, hg0]
    have hlim := hcont.tendsto.mono_left (nhdsWithin_mono (0 : ℝ) Ioi_subset_Ici_self)
    simpa [hh0] using hlim
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp [hg0]
  · have hht : Filter.Tendsto h (𝓝[>] 0) (𝓝 (h t)) :=
      tendsto_const_nhds.congr'
        (eventually_mem_nhdsWithin.mono fun s hs ↦ hh_const (mem_Ioi.mpr hpos) hs)
    have hzero : h t = 0 := tendsto_nhds_unique hht hh_tendsto
    exact sub_eq_zero.mp hzero

/-! ### Explicit free boundary `s` -/

/-- Explicit moving free boundary `s(t) = √(explicitFrontSq φ Y t)`. -/
def explicitFront (φ Y t : ℝ) : ℝ :=
  Real.sqrt (explicitFrontSq φ Y t)

/-- Definitional unfolding lemma for `explicitFront`. -/
lemma explicitFront_def (φ Y t : ℝ) :
    explicitFront φ Y t = Real.sqrt (explicitFrontSq φ Y t) :=
  rfl

/-- Initial position of the free boundary: `explicitFront φ Y 0 = 0`. -/
@[simp, grind =]
lemma explicitFront_zero (φ Y : ℝ) : explicitFront φ Y 0 = 0 := by
  simp [explicitFront_def]

/-- Squaring `explicitFront` recovers `explicitFrontSq` on `[0, ∞)` when `0 < φ`. -/
lemma explicitFront_sq {φ : ℝ} (hφ : 0 < φ) (Y : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    explicitFront φ Y t ^ 2 = explicitFrontSq φ Y t :=
  Real.sq_sqrt (explicitFrontSq_nonneg hφ Y ht)

/-- Classical square-root-in-time free boundary `√(t / φ)` when `Y = 0` and `0 < φ`. -/
lemma explicitFront_of_hydration_zero {φ : ℝ} (hφ : 0 < φ) (t : ℝ) :
    explicitFront φ 0 t = Real.sqrt (t / φ) := by
  rw [explicitFront_def, explicitFrontSq_of_hydration_zero hφ]

/-- Evaluation of `explicitFront` in the resonant case `φ + Y = 0`. -/
lemma explicitFront_of_sum_eq_zero {φ Y : ℝ} (h : φ + Y = 0) (t : ℝ) :
    explicitFront φ Y t = Real.sqrt (t / φ + t ^ 2 / (2 * φ)) := by
  rw [explicitFront_def, explicitFrontSq_of_sum_eq_zero h]

/-- Evaluation of `explicitFront` in the non-resonant case `φ + Y ≠ 0`. -/
lemma explicitFront_of_sum_ne_zero {φ Y : ℝ} (h : φ + Y ≠ 0) (t : ℝ) :
    explicitFront φ Y t =
      Real.sqrt (t / (φ + Y) + Y / (φ + Y) ^ 2 * (1 - Real.exp (-(1 + Y / φ) * t))) := by
  rw [explicitFront_def, explicitFrontSq_of_sum_ne_zero h]

/-- For `0 < φ` and any `Y : ℝ`, `explicitFront φ Y t` is strictly positive for all `t > 0`. -/
lemma explicitFront_pos {φ : ℝ} (hφ : 0 < φ) (Y : ℝ) {t : ℝ} (ht : 0 < t) :
    0 < explicitFront φ Y t :=
  Real.sqrt_pos.mpr (explicitFrontSq_pos hφ Y ht)

/-- For all `φ, Y, t : ℝ`, `explicitFront φ Y t` is nonnegative. -/
lemma explicitFront_nonneg (φ Y t : ℝ) : 0 ≤ explicitFront φ Y t :=
  Real.sqrt_nonneg _

/-- For all `φ, Y : ℝ`, `explicitFront φ Y` is continuous on `[0, ∞)`. -/
lemma continuousOn_explicitFront (φ Y : ℝ) :
    ContinuousOn (explicitFront φ Y) (Set.Ici 0) :=
  (continuous_explicitFrontSq φ Y).sqrt.continuousOn

/-- For `0 < φ` and any `Y : ℝ`, `explicitFront φ Y` is real analytic (`C^ω`, hence `C^n` for every
`n`) on `(0, ∞)`. -/
theorem contDiffOn_explicitFront {φ : ℝ} (hφ : 0 < φ) (Y : ℝ) :
    ContDiffOn ℝ ⊤ (explicitFront φ Y) (Set.Ioi 0) := by
  have hsq : ContDiff ℝ ⊤ (explicitFrontSq φ Y) := by
    by_cases hsum : φ + Y = 0
    · have hfun : explicitFrontSq φ Y = fun t ↦ t / φ + t ^ 2 / (2 * φ) :=
        funext (explicitFrontSq_of_sum_eq_zero hsum)
      rw [hfun]
      fun_prop
    · have hfun : explicitFrontSq φ Y =
          fun t ↦ t / (φ + Y) + Y / (φ + Y) ^ 2 * (1 - Real.exp (-(1 + Y / φ) * t)) :=
        funext (explicitFrontSq_of_sum_ne_zero hsum)
      rw [hfun]
      fun_prop
  exact hsq.contDiffOn.sqrt fun t ht ↦ (explicitFrontSq_pos hφ Y ht).ne'

/-- For `0 < φ`, `Y : ℝ`, and `t > 0`, `explicitFront φ Y` has derivative
`(1 - 2 * Y * explicitJ φ Y t) / (2 * φ * explicitFront φ Y t)` at `t`. -/
lemma hasDerivAt_explicitFront {φ : ℝ} (hφ : 0 < φ) (Y : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (explicitFront φ Y)
      ((1 - 2 * Y * explicitJ φ Y t) / (2 * φ * explicitFront φ Y t)) t := by
  have hne : explicitFrontSq φ Y t ≠ 0 := (explicitFrontSq_pos hφ Y ht).ne'
  have hfun : explicitFront φ Y = fun s ↦ Real.sqrt (explicitFrontSq φ Y s) :=
    funext (explicitFront_def φ Y)
  rw [hfun]
  convert (hasDerivAt_explicitFrontSq hφ Y t).sqrt hne using 1
  dsimp only
  rw [div_div]
  ring

/-- Alternative form of the derivative of `explicitFront φ Y`: for `0 < φ`, `Y : ℝ`, and `t > 0`,
its derivative at `t` equals `(deriv (explicitJ φ Y) t + explicitJ φ Y t) / explicitFront φ Y t`. -/
lemma hasDerivAt_explicitFront_eq_add_div {φ : ℝ} (hφ : 0 < φ) (Y : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (explicitFront φ Y)
      ((deriv (explicitJ φ Y) t + explicitJ φ Y t) / explicitFront φ Y t) t := by
  have hne : explicitFrontSq φ Y t ≠ 0 := (explicitFrontSq_pos hφ Y ht).ne'
  have hfun : explicitFront φ Y = fun s ↦ Real.sqrt (explicitFrontSq φ Y s) :=
    funext (explicitFront_def φ Y)
  rw [hfun]
  convert (hasDerivAt_explicitFrontSq_eq_two_mul_add hφ Y t).sqrt hne using 1
  dsimp only
  ring

/-- For `0 < φ`, `Y : ℝ`, and `t > 0`, the derivative of `explicitFront φ Y` at `t` is strictly
positive. -/
lemma deriv_explicitFront_pos {φ : ℝ} (hφ : 0 < φ) (Y : ℝ) {t : ℝ} (ht : 0 < t) :
    0 < deriv (explicitFront φ Y) t := by
  rw [(hasDerivAt_explicitFront_eq_add_div hφ Y ht).deriv]
  exact div_pos (add_pos (deriv_explicitJ_pos hφ Y t) (explicitJ_pos hφ Y ht))
    (explicitFront_pos hφ Y ht)

/-- Flux–velocity identity for `explicitFront`: for `0 < φ`, `Y : ℝ`, and `t > 0`,
`s(t) * s'(t) = (1 - 2 * Y * J(t)) / (2 * φ)`. -/
theorem mul_deriv_explicitFront_eq {φ : ℝ} (hφ : 0 < φ) (Y : ℝ) {t : ℝ} (ht : 0 < t) :
    explicitFront φ Y t * deriv (explicitFront φ Y) t =
      (1 - 2 * Y * explicitJ φ Y t) / (2 * φ) := by
  rw [(hasDerivAt_explicitFront hφ Y ht).deriv]
  have hs : explicitFront φ Y t ≠ 0 := (explicitFront_pos hφ Y ht).ne'
  field_simp

/-- Coupled ODE identity `s(t) * s'(t) = J'(t) + J(t)` for `0 < φ`, `Y : ℝ`, and `t > 0`. -/
theorem mul_deriv_explicitFront_eq_deriv_add {φ : ℝ} (hφ : 0 < φ) (Y : ℝ) {t : ℝ} (ht : 0 < t) :
    explicitFront φ Y t * deriv (explicitFront φ Y) t =
      deriv (explicitJ φ Y) t + explicitJ φ Y t := by
  rw [(hasDerivAt_explicitFront_eq_add_div hφ Y ht).deriv]
  have hs : explicitFront φ Y t ≠ 0 := (explicitFront_pos hφ Y ht).ne'
  field_simp

/-- For `0 < φ` and any `Y : ℝ`, `explicitFront φ Y` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_explicitFront {φ : ℝ} (hφ : 0 < φ) (Y : ℝ) :
    StrictMonoOn (explicitFront φ Y) (Set.Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  exact Real.sqrt_lt_sqrt (explicitFrontSq_nonneg hφ Y ht₁)
    (strictMonoOn_explicitFrontSq hφ Y ht₁ ht₂ hlt)

/-- For `0 < φ` and any `Y : ℝ`, `explicitFront φ Y t → +∞` as `t → +∞`. -/
theorem tendsto_explicitFront_atTop {φ : ℝ} (hφ : 0 < φ) (Y : ℝ) :
    Filter.Tendsto (explicitFront φ Y) Filter.atTop Filter.atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_explicitFrontSq_atTop hφ Y)

end Papers.arxiv_2608_20189
