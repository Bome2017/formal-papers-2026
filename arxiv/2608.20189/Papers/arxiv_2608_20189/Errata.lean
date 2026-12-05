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

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2608_20189.ExplicitFront
public import Papers.arxiv_2608_20189.Model

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Source Discrepancies and Counterexamples for Infiltration–Hydration

Formalized counterexamples and edge-case witnesses on genuine mathematical carriers documenting
four discrepancies between the compiled LaTeX source (`main__1_.tex`,
`arXiv:2608.20189`, lines 212–335) and the repaired dimensionless formulation:

1. **Sign inversion in `\eqref{G-sol}` and `\eqref{p-sol}`** (lines 324, 329): the printed formulas
   use `exp (t - h(x))` instead of `exp (h(x) - t)`. For `φ = 1`, `Y = 1`, `literalHydration`
   satisfies `∂_t Γ = -(1 - Γ)` rather than `∂_t Γ = 1 - Γ`, is unbounded on the saturated
   region `Q`, and `literalPressure` is strictly negative at the moving front `x = s(1)`.
2. **Boundary differentiability of `s` at `t = 0`** (line 213): the problem statement writes
   `\overline{s} \in C^1(\mathbb{R}_0^+)`, whereas for every `φ > 0` and `Y : ℝ`,
   `explicitFront φ Y` fails to be differentiable within `[0, ∞)` at `t = 0` (`s(t) ~ √(t / φ)`).
3. **Continuity of `\overline{\Gamma}` up to the moving front** (lines 214, 220): without joint
   continuity of `\overline{\Gamma}` on `Q`, `discontinuousFront t = √t`,
   `discontinuousPressure x t = 1 - x / √t`, and `discontinuousHydration x t = 1_{x < √t}` satisfy
   all equations, boundary conditions, `L^∞(Q)` boundedness (`MemLp _ ⊤`), and
   `C^1(h(x), ∞)` time regularity while `discontinuousFront 1 ≠ explicitFront 1 1 1`.
4. **Vanishing denominator `φ + Y = 0` in `\eqref{s-sol}`** (lines 244, 308): the theorem
   statement cites `\eqref{s-sol}` uniformly for all `φ > 0` and `Y : ℝ`, whose denominators
   `φ + Y` and `(φ + Y)^2` vanish at `(φ, Y) = (1, -1)` whereas Case 2 (`\eqref{Y-PHI=0}`) gives
   `explicitFront 1 (-1) 1 = √(3 / 2)`.

## Main declarations (in `Papers.arxiv_2608_20189`)

- `literalHydration`, `literalPressure`, `literalHydration_deriv_ne_ode`,
  `literalHydration_unbounded`, `literalPressure_at_front_neg`,
  `not_isDimensionlessSol_literal`
- `not_differentiableWithinAt_explicitFront_zero_of_hydration_zero`,
  `not_differentiableWithinAt_explicitFront_zero`,
  `not_contDiffOn_explicitFront_Ici`
- `IsWeakBoundaryDiscontinuousSol`, `discontinuousFront`,
  `discontinuousPressure`, `discontinuousHydration`,
  `discontinuousSol_satisfies_weak`, `discontinuousFront_ne_explicitFront`,
  `not_isDimensionlessSol_discontinuous`
- `literalFrontFormula`, `literalFrontFormula_eq_explicitFront`,
  `critical_sum_eq_zero_and_explicitFront`

## Source correspondence

Corresponds to `main__1_.tex`, lines 212–335 (`\eqref{dim-prob}`,
`\eqref{Y-PHI=0}`, `\eqref{s-sol}`, `\eqref{G-sol}`, `\eqref{p-sol}`).

## Formalization Notes

All four items documented in this module are formalized with explicit counterexamples on genuine
real-analytic and `L^∞` carriers satisfying all standing hypotheses (`φ > 0`, `Y : ℝ`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_20189

open Filter MeasureTheory Set
open scoped Topology Interval

/-! ### 1. Sign inversion in `\eqref{G-sol}` and `\eqref{p-sol}` -/

/-- Literal hydration formula `\eqref{G-sol}` from `arXiv:2608.20189`, containing `t - h x`
instead of `h x - t` inside the exponential. -/
def literalHydration (φ Y x t : ℝ) : ℝ :=
  1 - Real.exp (t - arrivalTime (explicitFront φ Y) x)

/-- Definitional unfolding lemma for `literalHydration`. -/
lemma literalHydration_def (φ Y x t : ℝ) :
    literalHydration φ Y x t = 1 - Real.exp (t - arrivalTime (explicitFront φ Y) x) :=
  rfl

/-- Literal pressure formula `\eqref{p-sol}` from `arXiv:2608.20189`, integrating `exp (t - h z)`
instead of `exp (h z - t)`. -/
def literalPressure (φ Y x t : ℝ) : ℝ :=
  1 - 2 * φ * deriv (explicitFront φ Y) t * x -
    2 * Y * ∫ y in (0 : ℝ)..x, ∫ z in y..(explicitFront φ Y t),
      Real.exp (t - arrivalTime (explicitFront φ Y) z)

/-- Definitional unfolding lemma for `literalPressure`. -/
lemma literalPressure_def (φ Y x t : ℝ) :
    literalPressure φ Y x t =
      1 - 2 * φ * deriv (explicitFront φ Y) t * x -
        2 * Y * ∫ y in (0 : ℝ)..x, ∫ z in y..(explicitFront φ Y t),
          Real.exp (t - arrivalTime (explicitFront φ Y) z) :=
  rfl

/-- For `φ = 1`, `Y = 1`, and `t = 1`, at the interior midpoint `x = explicitFront 1 1 1 / 2`,
the pair `(x, 1)` belongs to `saturatedRegion (explicitFront 1 1)`, `x ∈ Set.Ioo 0 (s 1)`, and
`t ↦ literalHydration 1 1 x t` has time derivative `-(1 - literalHydration 1 1 x 1) < 0`,
differing from the reaction ODE right-hand side `1 - literalHydration 1 1 x 1 > 0`. -/
theorem literalHydration_deriv_ne_ode :
    (explicitFront 1 1 1 / 2, (1 : ℝ)) ∈ saturatedRegion (explicitFront 1 1) ∧
    explicitFront 1 1 1 / 2 ∈ Set.Ioo 0 (explicitFront 1 1 1) ∧
    HasDerivAt (fun τ ↦ literalHydration 1 1 (explicitFront 1 1 1 / 2) τ)
      (-(1 - literalHydration 1 1 (explicitFront 1 1 1 / 2) 1)) 1 ∧
    deriv (fun τ ↦ literalHydration 1 1 (explicitFront 1 1 1 / 2) τ) 1 < 0 ∧
    0 < 1 - literalHydration 1 1 (explicitFront 1 1 1 / 2) 1 ∧
    deriv (fun τ ↦ literalHydration 1 1 (explicitFront 1 1 1 / 2) τ) 1 ≠
      1 - literalHydration 1 1 (explicitFront 1 1 1 / 2) 1 := by
  set x : ℝ := explicitFront 1 1 1 / 2
  have hs1 : 0 < explicitFront 1 1 1 := explicitFront_pos zero_lt_one 1 zero_lt_one
  have hx_mem : x ∈ Set.Ioo 0 (explicitFront 1 1 1) := ⟨by positivity, half_lt_self hs1⟩
  have hsat : (x, (1 : ℝ)) ∈ saturatedRegion (explicitFront 1 1) :=
    mem_saturatedRegion_iff.mpr ⟨zero_lt_one, hx_mem.1.le, hx_mem.2.le⟩
  have hfun :
      (fun τ ↦ literalHydration 1 1 x τ) =
        fun τ ↦ 1 - Real.exp (τ - arrivalTime (explicitFront 1 1) x) :=
    funext (literalHydration_def 1 1 x)
  have hlin : HasDerivAt (fun τ : ℝ ↦ τ - arrivalTime (explicitFront 1 1) x) 1 1 :=
    (hasDerivAt_id (1 : ℝ)).sub_const _
  have hexp :
      HasDerivAt (fun τ : ℝ ↦ Real.exp (τ - arrivalTime (explicitFront 1 1) x))
        (Real.exp (1 - arrivalTime (explicitFront 1 1) x)) 1 := by
    simpa using hlin.exp
  have hsub :
      HasDerivAt (fun τ ↦ literalHydration 1 1 x τ)
        (-(1 - literalHydration 1 1 x 1)) 1 := by
    rw [hfun]
    have h1 : 1 - literalHydration 1 1 x 1 = Real.exp (1 - arrivalTime (explicitFront 1 1) x) := by
      rw [literalHydration_def]
      ring
    rw [h1]
    simpa using (hasDerivAt_const (1 : ℝ) (1 : ℝ)).fun_sub hexp
  have hrhs_pos : 0 < 1 - literalHydration 1 1 x 1 := by
    rw [literalHydration_def]
    have hexp_pos : 0 < Real.exp (1 - arrivalTime (explicitFront 1 1) x) := Real.exp_pos _
    linarith
  have hderiv_eq :
      deriv (fun τ ↦ literalHydration 1 1 x τ) 1 = -(1 - literalHydration 1 1 x 1) :=
    hsub.deriv
  refine ⟨hsat, hx_mem, hsub, ?_, hrhs_pos, ?_⟩
  · linarith
  · linarith

/-- For `φ = 1` and `Y = 1`, `literalHydration 1 1` is unbounded on
`saturatedRegion (explicitFront 1 1)` (along `x = 0`, `|literalHydration 1 1 0 t| = |1 - exp t|`),
violating the `L^∞(Q)` requirement. -/
theorem literalHydration_unbounded :
    ¬ ∃ M : ℝ, ∀ x t, (x, t) ∈ saturatedRegion (explicitFront 1 1) →
      |literalHydration 1 1 x t| ≤ M := by
  rintro ⟨M, hM⟩
  set t : ℝ := max 1 (M + 1)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left 1 (M + 1))
  have hsat : (0, t) ∈ saturatedRegion (explicitFront 1 1) :=
    mem_saturatedRegion_iff.mpr ⟨ht_pos, le_rfl, explicitFront_nonneg 1 1 t⟩
  have hbd := hM 0 t hsat
  rw [literalHydration_def, arrivalTime_zero, sub_zero] at hbd
  have hlow : -M ≤ 1 - Real.exp t := (abs_le.mp hbd).1
  have hexp : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
  have ht_ge : M + 1 ≤ t := le_max_right 1 (M + 1)
  linarith

/-- For `φ = 1`, `Y = 1`, and `t = 1`, `literalPressure 1 1 (explicitFront 1 1 1) 1 < 0`
(so in particular `literalPressure 1 1 (explicitFront 1 1 1) 1 ≠ 0`), violating the front
Dirichlet condition `p (s t) t = 0`. -/
theorem literalPressure_at_front_neg :
    literalPressure 1 1 (explicitFront 1 1 1) 1 < 0 := by
  let s := explicitFront 1 1
  have hs1_pos : 0 < s 1 := explicitFront_pos zero_lt_one 1 zero_lt_one
  have hs1_nonneg : 0 ≤ s 1 := hs1_pos.le
  have hmul : s 1 * deriv s 1 = (1 - 2 * 1 * explicitJ 1 1 1) / (2 * 1) :=
    mul_deriv_explicitFront_eq zero_lt_one 1 zero_lt_one
  have hlin : 1 - 2 * (1 : ℝ) * deriv s 1 * s 1 = 2 * explicitJ 1 1 1 := by
    linarith
  have hsum : (1 : ℝ) + 1 ≠ 0 := by norm_num
  have hJ : explicitJ 1 1 1 = (1 - Real.exp (-2)) / 4 := by
    rw [explicitJ_of_sum_ne_zero hsum]
    norm_num
  have hs_sq : s 1 ^ 2 = 1 / 2 + (1 - Real.exp (-2)) / 4 := by
    change explicitFront 1 1 1 ^ 2 = 1 / 2 + (1 - Real.exp (-2)) / 4
    rw [explicitFront_sq zero_lt_one 1 zero_le_one, explicitFrontSq_of_sum_ne_zero hsum]
    ring_nf
  let f : ℝ → ℝ := fun z ↦ Real.exp (1 - arrivalTime s z)
  have hcont_arr : Continuous (arrivalTime s) :=
    continuous_arrivalTime (continuousOn_explicitFront 1 1)
      (strictMonoOn_explicitFront zero_lt_one 1) (explicitFront_zero 1 1)
      (tendsto_explicitFront_atTop zero_lt_one 1)
  have hf_cont : Continuous f := Real.continuous_exp.comp (continuous_const.sub hcont_arr)
  have hf_ge_one : ∀ z ∈ Set.Icc 0 (s 1), 1 ≤ f z := by
    intro z hz
    have hz_arr : arrivalTime s z ≤ 1 :=
      (arrivalTime_le_iff (continuousOn_explicitFront 1 1)
        (strictMonoOn_explicitFront zero_lt_one 1) (explicitFront_zero 1 1)
        (tendsto_explicitFront_atTop zero_lt_one 1) zero_le_one).mpr hz.2
    exact Real.one_le_exp (sub_nonneg.mpr hz_arr)
  have hinner : ∀ y ∈ Set.Icc 0 (s 1), s 1 - y ≤ ∫ z in y..(s 1), f z := by
    intro y hy
    have h1 : (∫ z in y..(s 1), (1 : ℝ)) ≤ ∫ z in y..(s 1), f z :=
      intervalIntegral.integral_mono_on hy.2 intervalIntegrable_const
        (hf_cont.intervalIntegrable y (s 1)) fun z hz ↦ hf_ge_one z ⟨hy.1.trans hz.1, hz.2⟩
    simpa [intervalIntegral.integral_const, smul_eq_mul] using h1
  have hF_cont : ContinuousOn (fun y ↦ ∫ z in y..(s 1), f z) (Set.Icc 0 (s 1)) := by
    have hint : IntegrableOn f (Set.uIcc 0 (s 1)) := by
      rw [Set.uIcc_of_le hs1_nonneg]
      exact hf_cont.continuousOn.integrableOn_Icc
    rw [← Set.uIcc_of_le hs1_nonneg]
    exact intervalIntegral.continuousOn_primitive_interval_left hint
  have houter :
      (∫ y in (0 : ℝ)..(s 1), (s 1 - y)) ≤
        ∫ y in (0 : ℝ)..(s 1), ∫ z in y..(s 1), f z := by
    refine intervalIntegral.integral_mono_on hs1_nonneg ?_
      (hF_cont.intervalIntegrable_of_Icc hs1_nonneg) hinner
    exact intervalIntegrable_const.sub (continuous_id.intervalIntegrable 0 (s 1))
  have htri : (∫ y in (0 : ℝ)..(s 1), (s 1 - y)) = s 1 ^ 2 / 2 := by
    have hd : ∀ y ∈ Set.uIcc (0 : ℝ) (s 1),
        HasDerivAt (fun z : ℝ ↦ -(s 1 - z) ^ 2 / 2) (s 1 - y) y := by
      intro y _
      have h1 : HasDerivAt (fun z : ℝ ↦ s 1 - z) (-1) y := by
        simpa using (hasDerivAt_const y (s 1)).fun_sub (hasDerivAt_id y)
      convert (h1.pow 2).neg.div_const 2 using 1
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.sub continuous_id).intervalIntegrable 0 (s 1))
    rw [hftc]
    ring
  have hdbl : s 1 ^ 2 / 2 ≤ ∫ y in (0 : ℝ)..(s 1), ∫ z in y..(s 1), f z := htri ▸ houter
  have hexp_pos : 0 < Real.exp (-2) := Real.exp_pos (-2)
  rw [literalPressure_def]
  change 1 - 2 * 1 * deriv s 1 * s 1 -
    2 * 1 * (∫ y in (0 : ℝ)..(s 1), ∫ z in y..(s 1), f z) < 0
  linarith

/-- As a consequence of `literalHydration_unbounded`, the literal triple
`(explicitFront 1 1, literalPressure 1 1, literalHydration 1 1)` is not a dimensionless
solution for `φ = 1` and `Y = 1`. -/
theorem not_isDimensionlessSol_literal :
    ¬ IsDimensionlessSol 1 1 (explicitFront 1 1) (literalPressure 1 1) (literalHydration 1 1) :=
  fun hsol ↦ literalHydration_unbounded hsol.exists_bound_hydration

/-! ### 2. Boundary non-differentiability of `explicitFront` at `t = 0` -/

/-- For every `φ > 0` and `Y : ℝ`, `explicitFront φ Y` is not differentiable within `[0, ∞)` at
`t = 0`, because `explicitFront φ Y t ^ 2 / t → 1 / φ > 0` as `t → 0⁺`. -/
theorem not_differentiableWithinAt_explicitFront_zero {φ : ℝ} (hφ : 0 < φ) (Y : ℝ) :
    ¬ DifferentiableWithinAt ℝ (explicitFront φ Y) (Set.Ici 0) 0 := by
  intro hd
  set L : ℝ := derivWithin (explicitFront φ Y) (Set.Ici 0) 0
  have hslope_s : Tendsto (slope (explicitFront φ Y) 0) (𝓝[>] 0) (𝓝 L) := by
    have h1 := hasDerivWithinAt_iff_tendsto_slope.mp hd.hasDerivWithinAt
    have hsub : Set.Ioi (0 : ℝ) ⊆ Set.Ici 0 \ {0} := fun t ht ↦ ⟨ht.le, ne_of_gt ht⟩
    exact h1.mono_left (nhdsWithin_mono 0 hsub)
  have hsq_zero : Tendsto (fun t : ℝ ↦ (slope (explicitFront φ Y) 0 t) ^ 2 * t)
      (𝓝[>] 0) (𝓝 (L ^ 2 * 0)) :=
    (hslope_s.pow 2).mul (tendsto_id.mono_left nhdsWithin_le_nhds)
  rw [mul_zero] at hsq_zero
  have hev : (fun t : ℝ ↦ (slope (explicitFront φ Y) 0 t) ^ 2 * t) =ᶠ[𝓝[>] 0]
      slope (explicitFrontSq φ Y) 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := ht
    have ht_ne : t ≠ 0 := ht_pos.ne'
    simp only [slope_def_field, explicitFront_zero, explicitFrontSq_zero, sub_zero]
    rw [div_pow, explicitFront_sq hφ Y ht_pos.le]
    field_simp
  have hslope_sq_zero : Tendsto (slope (explicitFrontSq φ Y) 0) (𝓝[>] 0) (𝓝 0) :=
    hsq_zero.congr' hev
  have hderiv_sq : HasDerivAt (explicitFrontSq φ Y) (1 / φ) 0 := by
    simpa [explicitJ_zero] using hasDerivAt_explicitFrontSq hφ Y 0
  have hslope_sq_pos : Tendsto (slope (explicitFrontSq φ Y) 0) (𝓝[>] 0) (𝓝 (1 / φ)) :=
    (hasDerivAt_iff_tendsto_slope.mp hderiv_sq).mono_left
      (nhdsWithin_mono 0 fun t ht ↦ ne_of_gt ht)
  have h_eq : (0 : ℝ) = 1 / φ := tendsto_nhds_unique hslope_sq_zero hslope_sq_pos
  have hpos : 0 < 1 / φ := one_div_pos.mpr hφ
  linarith

/-- In the hydration-free case `Y = 0`, `explicitFront φ 0` (`t ↦ √(t / φ)`) is not
differentiable within `[0, ∞)` at `t = 0` for any `φ > 0`. -/
theorem not_differentiableWithinAt_explicitFront_zero_of_hydration_zero {φ : ℝ} (hφ : 0 < φ) :
    ¬ DifferentiableWithinAt ℝ (explicitFront φ 0) (Set.Ici 0) 0 :=
  not_differentiableWithinAt_explicitFront_zero hφ 0

/-- For every `φ > 0` and `Y : ℝ`, `explicitFront φ Y` is not `C¹` on `[0, ∞)`. -/
theorem not_contDiffOn_explicitFront_Ici {φ : ℝ} (hφ : 0 < φ) (Y : ℝ) :
    ¬ ContDiffOn ℝ 1 (explicitFront φ Y) (Set.Ici 0) :=
  fun h ↦ not_differentiableWithinAt_explicitFront_zero hφ Y
    (h.differentiableOn one_ne_zero 0 (Set.mem_Ici.mpr le_rfl))

/-! ### 3. Non-uniqueness without continuity of `\overline{\Gamma}` up to `x = \overline{s}(t)` -/

/-- Weak solution predicate matching lines 213–235 of `arXiv:2608.20189`: requires
`s ∈ C([0, ∞)) ∩ C¹((0, ∞))`, `p ∈ C(Q)` with spatial `C²` regularity, `Γ ∈ L^∞(Q)`, and
`Γ(x, ·) ∈ C¹(h(x), ∞)` for `x > 0`, without requiring joint continuity of `Γ` up to the moving
front `x = s(t)`. -/
def IsWeakBoundaryDiscontinuousSol (φ Y : ℝ) (s : ℝ → ℝ) (p Γ : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn s (Set.Ici 0) ∧
  ContDiffOn ℝ 1 s (Set.Ioi 0) ∧
  s 0 = 0 ∧
  (∀ t > 0, 0 ≤ s t) ∧
  ContinuousOn (Function.uncurry p) (saturatedRegion s) ∧
  (∀ t > 0, ContDiffOn ℝ 2 (fun x ↦ p x t) (Set.Ioo 0 (s t))) ∧
  (∃ M : ℝ, ∀ x t, (x, t) ∈ saturatedRegion s → |Γ x t| ≤ M) ∧
  (∀ x > 0, ContDiffOn ℝ 1 (fun t ↦ Γ x t) (Set.Ioi (arrivalTime s x))) ∧
  (∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t),
    iteratedDeriv 2 (fun y ↦ p y t) x = 2 * Y * (1 - Γ x t)) ∧
  (∀ t > 0, HasDerivWithinAt (fun y ↦ p y t) (-2 * φ * deriv s t) (Set.Icc 0 (s t)) (s t)) ∧
  (∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t), HasDerivAt (fun τ ↦ Γ x τ) (1 - Γ x t) t) ∧
  (∀ t > 0, p 0 t = 1 ∧ p (s t) t = 0) ∧
  (∀ t > 0, Γ (s t) t = 0)

/-- Definitional unfolding lemma for `IsWeakBoundaryDiscontinuousSol`. -/
lemma isWeakBoundaryDiscontinuousSol_def (φ Y : ℝ) (s : ℝ → ℝ) (p Γ : ℝ → ℝ → ℝ) :
    IsWeakBoundaryDiscontinuousSol φ Y s p Γ = (
      ContinuousOn s (Set.Ici 0) ∧
      ContDiffOn ℝ 1 s (Set.Ioi 0) ∧
      s 0 = 0 ∧
      (∀ t > 0, 0 ≤ s t) ∧
      ContinuousOn (Function.uncurry p) (saturatedRegion s) ∧
      (∀ t > 0, ContDiffOn ℝ 2 (fun x ↦ p x t) (Set.Ioo 0 (s t))) ∧
      (∃ M : ℝ, ∀ x t, (x, t) ∈ saturatedRegion s → |Γ x t| ≤ M) ∧
      (∀ x > 0, ContDiffOn ℝ 1 (fun t ↦ Γ x t) (Set.Ioi (arrivalTime s x))) ∧
      (∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t),
        iteratedDeriv 2 (fun y ↦ p y t) x = 2 * Y * (1 - Γ x t)) ∧
      (∀ t > 0, HasDerivWithinAt (fun y ↦ p y t) (-2 * φ * deriv s t) (Set.Icc 0 (s t)) (s t)) ∧
      (∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t), HasDerivAt (fun τ ↦ Γ x τ) (1 - Γ x t) t) ∧
      (∀ t > 0, p 0 t = 1 ∧ p (s t) t = 0) ∧
      (∀ t > 0, Γ (s t) t = 0)) :=
  rfl

@[simp, grind =]
lemma isWeakBoundaryDiscontinuousSol_iff (φ Y : ℝ) (s : ℝ → ℝ) (p Γ : ℝ → ℝ → ℝ) :
    IsWeakBoundaryDiscontinuousSol φ Y s p Γ ↔
      ContinuousOn s (Set.Ici 0) ∧
      ContDiffOn ℝ 1 s (Set.Ioi 0) ∧
      s 0 = 0 ∧
      (∀ t > 0, 0 ≤ s t) ∧
      ContinuousOn (Function.uncurry p) (saturatedRegion s) ∧
      (∀ t > 0, ContDiffOn ℝ 2 (fun x ↦ p x t) (Set.Ioo 0 (s t))) ∧
      (∃ M : ℝ, ∀ x t, (x, t) ∈ saturatedRegion s → |Γ x t| ≤ M) ∧
      (∀ x > 0, ContDiffOn ℝ 1 (fun t ↦ Γ x t) (Set.Ioi (arrivalTime s x))) ∧
      (∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t),
        iteratedDeriv 2 (fun y ↦ p y t) x = 2 * Y * (1 - Γ x t)) ∧
      (∀ t > 0, HasDerivWithinAt (fun y ↦ p y t) (-2 * φ * deriv s t) (Set.Icc 0 (s t)) (s t)) ∧
      (∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t), HasDerivAt (fun τ ↦ Γ x τ) (1 - Γ x t) t) ∧
      (∀ t > 0, p 0 t = 1 ∧ p (s t) t = 0) ∧
      (∀ t > 0, Γ (s t) t = 0) :=
  Iff.rfl

/-- Counterexample front `s(t) = √t` solving `IsWeakBoundaryDiscontinuousSol 1 1`. -/
def discontinuousFront (t : ℝ) : ℝ := Real.sqrt t

/-- Definitional unfolding lemma for `discontinuousFront`. -/
lemma discontinuousFront_def (t : ℝ) : discontinuousFront t = Real.sqrt t :=
  rfl

/-- Counterexample pressure field `p(x, t) = 1 - x / √t` solving
`IsWeakBoundaryDiscontinuousSol 1 1`. -/
def discontinuousPressure (x t : ℝ) : ℝ := 1 - x / Real.sqrt t

/-- Definitional unfolding lemma for `discontinuousPressure`. -/
lemma discontinuousPressure_def (x t : ℝ) :
    discontinuousPressure x t = 1 - x / Real.sqrt t :=
  rfl

/-- Counterexample hydration field `Γ(x, t) = 1` for `x < √t` and `0` otherwise, discontinuous
along the moving front `x = √t`. -/
def discontinuousHydration (x t : ℝ) : ℝ :=
  if x < Real.sqrt t then 1 else 0

/-- Definitional unfolding lemma for `discontinuousHydration`. -/
lemma discontinuousHydration_def (x t : ℝ) :
    discontinuousHydration x t = if x < Real.sqrt t then 1 else 0 :=
  rfl

private lemma hasDerivAt_discontinuousPressure (y t : ℝ) :
    HasDerivAt (fun z ↦ discontinuousPressure z t) (-(Real.sqrt t)⁻¹) y := by
  have h1 := (hasDerivAt_const y (1 : ℝ)).fun_sub ((hasDerivAt_id y).div_const (Real.sqrt t))
  refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)).congr_deriv ?_
  · exact (discontinuousPressure_def z t).symm
  · simp [div_eq_mul_inv]

/-- For `φ = 1` and `Y = 1`, `(discontinuousFront, discontinuousPressure, discontinuousHydration)`
satisfies `IsWeakBoundaryDiscontinuousSol` and `MemLp _ ⊤` on
`saturatedRegion discontinuousFront`. -/
theorem discontinuousSol_satisfies_weak :
    IsWeakBoundaryDiscontinuousSol 1 1
      discontinuousFront discontinuousPressure discontinuousHydration ∧
    MeasureTheory.MemLp (Function.uncurry discontinuousHydration) ⊤
      (MeasureTheory.volume.restrict (saturatedRegion discontinuousFront)) := by
  have hs_fun : discontinuousFront = Real.sqrt := funext discontinuousFront_def
  have hs_cont : ContinuousOn discontinuousFront (Set.Ici 0) := by
    rw [hs_fun]
    exact Real.continuous_sqrt.continuousOn
  have hs_c1 : ContDiffOn ℝ 1 discontinuousFront (Set.Ioi 0) := by
    rw [hs_fun]
    exact (contDiffOn_id.sqrt fun t ht ↦ ne_of_gt ht).of_le le_top
  have hs0 : discontinuousFront 0 = 0 := by simp [discontinuousFront_def]
  have hs_nonneg : ∀ t > 0, 0 ≤ discontinuousFront t := fun t _ ↦ Real.sqrt_nonneg t
  have hs_mono : StrictMonoOn discontinuousFront (Set.Ici 0) := by
    intro t₁ ht₁ t₂ _ hlt
    rw [discontinuousFront_def, discontinuousFront_def]
    exact Real.sqrt_lt_sqrt ht₁ hlt
  have hs_top : Tendsto discontinuousFront atTop atTop := by
    rw [hs_fun]
    exact Real.tendsto_sqrt_atTop
  have hp_cont : ContinuousOn (Function.uncurry discontinuousPressure)
      (saturatedRegion discontinuousFront) := by
    intro q hq
    have hq2 : 0 < q.2 := (mem_saturatedRegion_iff.mp hq).1
    have hne : Real.sqrt q.2 ≠ 0 := (Real.sqrt_pos.mpr hq2).ne'
    have hcat : ContinuousAt (fun r : ℝ × ℝ ↦ 1 - r.1 / Real.sqrt r.2) q :=
      continuousAt_const.sub
        (continuousAt_fst.div (Real.continuous_sqrt.continuousAt.comp continuousAt_snd) hne)
    exact (hcat.congr (Eventually.of_forall fun r ↦
      (discontinuousPressure_def r.1 r.2).symm)).continuousWithinAt
  have hp_c2 : ∀ t > 0, ContDiffOn ℝ 2 (fun x ↦ discontinuousPressure x t)
      (Set.Ioo 0 (discontinuousFront t)) := by
    intro t _
    have hfun : (fun x ↦ discontinuousPressure x t) = fun x ↦ 1 - x / Real.sqrt t :=
      funext fun x ↦ discontinuousPressure_def x t
    rw [hfun]
    exact contDiffOn_const.sub (contDiffOn_id.div_const _)
  have hΓ_bd : ∀ x t, |discontinuousHydration x t| ≤ (1 : ℝ) := by
    intro x t
    rw [discontinuousHydration_def]
    split_ifs <;> norm_num
  have hΓ_c1 : ∀ x > 0, ContDiffOn ℝ 1 (fun t ↦ discontinuousHydration x t)
      (Set.Ioi (arrivalTime discontinuousFront x)) := by
    intro x _
    refine (contDiffOn_const (c := (1 : ℝ))).congr fun t ht ↦ ?_
    have ht_pos : 0 < t := lt_of_le_of_lt (arrivalTime_nonneg discontinuousFront x) ht
    have hlt : x < discontinuousFront t :=
      (arrivalTime_lt_iff hs_cont hs_mono hs0 hs_top ht_pos).mp ht
    rw [discontinuousFront_def] at hlt
    rw [discontinuousHydration_def, ite_eq_left hlt]
  have hp_ode : ∀ t > 0, ∀ x ∈ Set.Ioo 0 (discontinuousFront t),
      iteratedDeriv 2 (fun y ↦ discontinuousPressure y t) x =
        2 * (1 : ℝ) * (1 - discontinuousHydration x t) := by
    intro t _ x hx
    have hlt : x < Real.sqrt t := by simpa [discontinuousFront_def] using hx.2
    have hΓ1 : discontinuousHydration x t = 1 := by
      rw [discontinuousHydration_def, ite_eq_left hlt]
    have hd_fun : deriv (fun z ↦ discontinuousPressure z t) = fun _ ↦ -(Real.sqrt t)⁻¹ :=
      funext fun y ↦ (hasDerivAt_discontinuousPressure y t).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd_fun, deriv_const', hΓ1, sub_self, mul_zero]
  have hp_stefan : ∀ t > 0, HasDerivWithinAt (fun y ↦ discontinuousPressure y t)
      (-2 * (1 : ℝ) * deriv discontinuousFront t)
      (Set.Icc 0 (discontinuousFront t)) (discontinuousFront t) := by
    intro t ht
    have hs_deriv : HasDerivAt discontinuousFront (1 / (2 * Real.sqrt t)) t := by
      rw [hs_fun]
      exact (hasDerivAt_id t).sqrt ht.ne'
    have hslope : -2 * (1 : ℝ) * deriv discontinuousFront t = -(Real.sqrt t)⁻¹ := by
      rw [hs_deriv.deriv]
      have hsq : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
      field_simp
    rw [hslope]
    exact (hasDerivAt_discontinuousPressure (discontinuousFront t) t).hasDerivWithinAt
  have hΓ_ode : ∀ t > 0, ∀ x ∈ Set.Ioo 0 (discontinuousFront t),
      HasDerivAt (fun τ ↦ discontinuousHydration x τ) (1 - discontinuousHydration x t) t := by
    intro t _ x hx
    have hlt : x < Real.sqrt t := by simpa [discontinuousFront_def] using hx.2
    have hΓ1 : discontinuousHydration x t = 1 := by
      rw [discontinuousHydration_def, ite_eq_left hlt]
    have hev : (fun τ ↦ discontinuousHydration x τ) =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
      have hopen : IsOpen {τ : ℝ | x < Real.sqrt τ} := isOpen_Ioi.preimage Real.continuous_sqrt
      filter_upwards [hopen.mem_nhds hlt] with τ hτ
      rw [discontinuousHydration_def, ite_eq_left hτ]
    rw [hΓ1, sub_self]
    exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev
  have hp_bc : ∀ t > 0,
      discontinuousPressure 0 t = 1 ∧ discontinuousPressure (discontinuousFront t) t = 0 := by
    intro t ht
    have hsq : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    simp [discontinuousPressure_def, discontinuousFront_def, hsq]
  have hΓ_bc : ∀ t > 0, discontinuousHydration (discontinuousFront t) t = 0 := by
    intro t _
    simp [discontinuousHydration_def, discontinuousFront_def]
  have hweak : IsWeakBoundaryDiscontinuousSol 1 1
      discontinuousFront discontinuousPressure discontinuousHydration := by
    rw [isWeakBoundaryDiscontinuousSol_iff]
    exact ⟨hs_cont, hs_c1, hs0, hs_nonneg, hp_cont, hp_c2, ⟨1, fun x t _ ↦ hΓ_bd x t⟩,
      hΓ_c1, hp_ode, hp_stefan, hΓ_ode, hp_bc, hΓ_bc⟩
  have hmeas : Measurable (Function.uncurry discontinuousHydration) := by
    have hset : MeasurableSet {q : ℝ × ℝ | q.1 < Real.sqrt q.2} :=
      measurableSet_lt measurable_fst (Real.continuous_sqrt.measurable.comp measurable_snd)
    have hfun : Function.uncurry discontinuousHydration =
        fun q : ℝ × ℝ ↦ if q.1 < Real.sqrt q.2 then (1 : ℝ) else 0 := by
      ext ⟨x, t⟩
      exact discontinuousHydration_def x t
    rw [hfun]
    exact Measurable.ite hset measurable_const measurable_const
  have hmemLp : MeasureTheory.MemLp (Function.uncurry discontinuousHydration) ⊤
      (MeasureTheory.volume.restrict (saturatedRegion discontinuousFront)) := by
    refine memLp_top_of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ ?_)
    rintro ⟨x, t⟩
    simpa [Real.norm_eq_abs, Function.uncurry] using hΓ_bd x t
  exact ⟨hweak, hmemLp⟩

/-- At `t = 1`, `discontinuousFront 1 = 1` whereas `explicitFront 1 1 1 < 1`, showing
non-uniqueness of weak solutions when joint continuity of `Γ` up to `x = s(t)` is omitted. -/
theorem discontinuousFront_ne_explicitFront :
    discontinuousFront 1 ≠ explicitFront 1 1 1 := by
  have h1 : discontinuousFront 1 = 1 := by simp [discontinuousFront_def]
  have hsum : (1 : ℝ) + 1 ≠ 0 := by norm_num
  have hsq : explicitFrontSq 1 1 1 < 1 := by
    rw [explicitFrontSq_of_sum_ne_zero hsum]
    have hexp : 0 < Real.exp (-2) := Real.exp_pos (-2)
    norm_num
    linarith
  have hlt : explicitFront 1 1 1 < 1 := by
    rw [explicitFront_def]
    calc Real.sqrt (explicitFrontSq 1 1 1)
      _ < Real.sqrt 1 := Real.sqrt_lt_sqrt (explicitFrontSq_nonneg zero_lt_one 1 zero_le_one) hsq
      _ = 1 := Real.sqrt_one
  rw [h1]
  exact hlt.ne'

/-- The weak counterexample triple fails the full `IsDimensionlessSol` predicate solely because
`discontinuousHydration` is discontinuous at `(1, 1) ∈ saturatedRegion discontinuousFront`. -/
theorem not_isDimensionlessSol_discontinuous :
    ¬ IsDimensionlessSol 1 1
      discontinuousFront discontinuousPressure discontinuousHydration := by
  intro hsol
  have hcont := hsol.continuousOn_hydration
  let u : ℕ → ℝ × ℝ := fun n ↦ (1 - 1 / ((n : ℝ) + 2), 1)
  have hu_mem : ∀ n : ℕ, u n ∈ saturatedRegion discontinuousFront := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hdiv : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one hn).mpr (by linarith)
    refine mem_saturatedRegion_iff.mpr ⟨zero_lt_one, by dsimp only [u]; linarith, ?_⟩
    dsimp only [u]
    simp only [discontinuousFront_def, Real.sqrt_one]
    have hpos : 0 < 1 / ((n : ℝ) + 2) := one_div_pos.mpr hn
    linarith
  have hu_val : ∀ n : ℕ, Function.uncurry discontinuousHydration (u n) = 1 := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hpos : 0 < 1 / ((n : ℝ) + 2) := one_div_pos.mpr hn
    dsimp only [Function.uncurry, u]
    rw [discontinuousHydration_def, Real.sqrt_one, ite_eq_left (by linarith)]
  have hpt : ((1 : ℝ), (1 : ℝ)) ∈ saturatedRegion discontinuousFront :=
    mem_saturatedRegion_iff.mpr ⟨zero_lt_one, zero_le_one, by simp [discontinuousFront_def]⟩
  have hlim_u : Tendsto u atTop (𝓝 ((1 : ℝ), (1 : ℝ))) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub h0
    exact h1.prodMk_nhds (tendsto_const_nhds (x := (1 : ℝ)))
  have hlim_within : Tendsto u atTop (𝓝[saturatedRegion discontinuousFront] ((1 : ℝ), (1 : ℝ))) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hlim_u (Eventually.of_forall hu_mem)
  have hlim_val : Tendsto (fun n ↦ Function.uncurry discontinuousHydration (u n)) atTop
      (𝓝 (discontinuousHydration 1 1)) :=
    (hcont ((1 : ℝ), (1 : ℝ)) hpt).tendsto.comp hlim_within
  have hzero : discontinuousHydration 1 1 = 0 := by
    simp [discontinuousHydration_def]
  rw [hzero] at hlim_val
  have hone : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) :=
    hlim_val.congr hu_val
  exact one_ne_zero (tendsto_const_nhds_iff.mp hone)

/-! ### 4. Vanishing denominator `φ + Y = 0` in `\eqref{s-sol}` -/

/-- Literal non-resonant front formula `\eqref{s-sol}` from `arXiv:2608.20189`, carrying
denominators `φ + Y` and `(φ + Y) ^ 2` that vanish on the critical line `φ + Y = 0`. -/
def literalFrontFormula (φ Y t : ℝ) : ℝ :=
  Real.sqrt (t / (φ + Y) + Y / (φ + Y) ^ 2 * (1 - Real.exp (-(1 + Y / φ) * t)))

/-- Definitional unfolding lemma for `literalFrontFormula`. -/
lemma literalFrontFormula_def (φ Y t : ℝ) :
    literalFrontFormula φ Y t =
      Real.sqrt (t / (φ + Y) + Y / (φ + Y) ^ 2 * (1 - Real.exp (-(1 + Y / φ) * t))) :=
  rfl

/-- Off the resonant line `φ + Y = 0`, `literalFrontFormula` agrees with `explicitFront`. -/
lemma literalFrontFormula_eq_explicitFront {φ Y : ℝ} (h : φ + Y ≠ 0) (t : ℝ) :
    literalFrontFormula φ Y t = explicitFront φ Y t := by
  rw [literalFrontFormula_def, explicitFront_of_sum_ne_zero h]

/-- At the admissible parameters `φ = 1 > 0` and `Y = -1`, the denominators `φ + Y` and
`(φ + Y) ^ 2` in `\eqref{s-sol}` (`literalFrontFormula`) vanish, whereas the continuous resonant
branch `explicitFront 1 (-1) 1` (from `\eqref{Y-PHI=0}`) evaluates to `√(3 / 2) > 0` (so the
literal expression evaluates to `0 ≠ √(3 / 2)`). -/
theorem critical_sum_eq_zero_and_explicitFront :
    (1 : ℝ) + (-1 : ℝ) = 0 ∧
    ((1 : ℝ) + (-1 : ℝ)) ^ 2 = 0 ∧
    explicitFront 1 (-1) 1 = Real.sqrt (3 / 2) ∧
    literalFrontFormula 1 (-1) 1 = 0 ∧
    literalFrontFormula 1 (-1) 1 ≠ explicitFront 1 (-1) 1 := by
  have hsum : (1 : ℝ) + (-1 : ℝ) = 0 := by norm_num
  have hsq : ((1 : ℝ) + (-1 : ℝ)) ^ 2 = 0 := by norm_num
  have hexp : explicitFront 1 (-1) 1 = Real.sqrt (3 / 2) := by
    rw [explicitFront_of_sum_eq_zero hsum]
    norm_num
  have hlit : literalFrontFormula 1 (-1) 1 = 0 := by
    rw [literalFrontFormula_def]
    norm_num
  have hne : literalFrontFormula 1 (-1) 1 ≠ explicitFront 1 (-1) 1 := by
    rw [hlit, hexp]
    exact (Real.sqrt_pos.mpr (by norm_num)).ne
  exact ⟨hsum, hsq, hexp, hlit, hne⟩

end Papers.arxiv_2608_20189
