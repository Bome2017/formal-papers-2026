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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2608_20189.ExplicitFront
public import Papers.arxiv_2608_20189.Model

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2608_20189.CalculusHelpers

/-!
# Closed-Form Solution, Derivation, and Uniqueness for Infiltration–Hydration

Explicit arrival-time inverse, hydration degree, and pressure field solving the dimensionless
one-dimensional fluid infiltration problem coupled with a first-order hydration reaction, together
with the moment-ODE derivation, uniqueness on the saturated region, and the corresponding
existence and uniqueness theorem for the dimensional problem.

## Main declarations

- **Explicit inverse, hydration, and pressure formulas**:
  `Papers.arxiv_2608_20189.explicitArrivalTime`,
  `Papers.arxiv_2608_20189.explicitArrivalTime_def`,
  `Papers.arxiv_2608_20189.explicitArrivalTime_explicitFront`,
  `Papers.arxiv_2608_20189.explicitFront_explicitArrivalTime`,
  `Papers.arxiv_2608_20189.continuous_explicitArrivalTime`,
  `Papers.arxiv_2608_20189.strictMonoOn_explicitArrivalTime`,
  `Papers.arxiv_2608_20189.explicitHydration`,
  `Papers.arxiv_2608_20189.explicitHydration_def`,
  `Papers.arxiv_2608_20189.explicitHydration_at_front`,
  `Papers.arxiv_2608_20189.explicitHydration_nonneg_of_mem`,
  `Papers.arxiv_2608_20189.explicitHydration_lt_one`,
  `Papers.arxiv_2608_20189.continuous_explicitHydration`,
  `Papers.arxiv_2608_20189.hasDerivAt_explicitHydration`,
  `Papers.arxiv_2608_20189.explicitPressure`,
  `Papers.arxiv_2608_20189.explicitPressure_def`,
  `Papers.arxiv_2608_20189.explicitPressure_zero_left`,
  `Papers.arxiv_2608_20189.explicitPressure_at_front`,
  `Papers.arxiv_2608_20189.continuousOn_explicitPressure`,
  `Papers.arxiv_2608_20189.contDiffOn_explicitPressure_slice`,
  `Papers.arxiv_2608_20189.iteratedDeriv_two_explicitPressure`,
  `Papers.arxiv_2608_20189.hasDerivWithinAt_explicitPressure_at_front`.
- **Existence for the dimensionless problem**:
  `Papers.arxiv_2608_20189.isDimensionlessSol_explicit`.
- **Derivation and uniqueness**:
  `Papers.arxiv_2608_20189.hydrationMoment`,
  `Papers.arxiv_2608_20189.hydrationMoment_def`,
  `Papers.arxiv_2608_20189.pressure_eq_integral_of_isDimensionlessSol`,
  `Papers.arxiv_2608_20189.hasDerivWithinAt_pressure_of_isDimensionlessSol`,
  `Papers.arxiv_2608_20189.stefan_moment_eq_of_isDimensionlessSol`,
  `Papers.arxiv_2608_20189.hasDerivAt_hydrationMoment`,
  `Papers.arxiv_2608_20189.hydrationMoment_ode_of_isDimensionlessSol`,
  `Papers.arxiv_2608_20189.hydrationMoment_eq_explicitJ`,
  `Papers.arxiv_2608_20189.front_sq_eq_explicitFrontSq`,
  `Papers.arxiv_2608_20189.front_eq_explicitFront_of_isDimensionlessSol`,
  `Papers.arxiv_2608_20189.hydration_eq_explicitHydration_of_isDimensionlessSol`,
  `Papers.arxiv_2608_20189.pressure_eq_explicitPressure_of_isDimensionlessSol`.
- **Main existence and uniqueness theorems**:
  `Papers.arxiv_2608_20189.existsUnique_isDimensionlessSol`,
  `Papers.arxiv_2608_20189.existsUnique_isDimensionalInfiltrationSol`.

## Source correspondence

Corresponds to Section 3 (lines 242–348) of `main__1_.tex`
(`arXiv:2608.20189`):

- Pressure integral representation and first integral (`\eqref{class-2}`):
  `Papers.arxiv_2608_20189.pressure_eq_integral_of_isDimensionlessSol`,
  `Papers.arxiv_2608_20189.hasDerivWithinAt_pressure_of_isDimensionlessSol`.
- Stefan–moment identity (`\eqref{class-4}`):
  `Papers.arxiv_2608_20189.stefan_moment_eq_of_isDimensionlessSol`.
- Moment ODE derivation (`\eqref{class-5}`, `\eqref{class-6}`, `\eqref{sol-J}`, `\eqref{s^2}`):
  `Papers.arxiv_2608_20189.hasDerivAt_hydrationMoment`,
  `Papers.arxiv_2608_20189.hydrationMoment_ode_of_isDimensionlessSol`,
  `Papers.arxiv_2608_20189.hydrationMoment_eq_explicitJ`,
  `Papers.arxiv_2608_20189.front_sq_eq_explicitFrontSq`.
- Explicit closed-form hydration and pressure (`\eqref{G-sol}`, `\eqref{p-sol}`):
  `Papers.arxiv_2608_20189.explicitHydration`,
  `Papers.arxiv_2608_20189.explicitPressure`,
  `Papers.arxiv_2608_20189.isDimensionlessSol_explicit`.
- Global existence and uniqueness and dimensional corollary:
  `Papers.arxiv_2608_20189.existsUnique_isDimensionlessSol`,
  `Papers.arxiv_2608_20189.existsUnique_isDimensionalInfiltrationSol`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology Interval

noncomputable section

namespace Papers.arxiv_2608_20189

private lemma eq_zero_on_Ici_of_deriv_eq_zero {D : ℝ → ℝ}
    (hD_cont : ContinuousOn D (Set.Ici 0)) (hD0 : D 0 = 0)
    (hD_deriv : ∀ t > 0, HasDerivAt D 0 t) :
    ∀ t ≥ 0, D t = 0 := by
  have hdiff : DifferentiableOn ℝ D (Set.Ioi 0) :=
    fun t ht ↦ (hD_deriv t ht).differentiableAt.differentiableWithinAt
  have hzero : Set.EqOn (deriv D) 0 (Set.Ioi 0) :=
    fun t ht ↦ (hD_deriv t ht).deriv
  have hconst : ∀ ⦃x y : ℝ⦄, x ∈ Set.Ioi (0 : ℝ) → y ∈ Set.Ioi (0 : ℝ) → D x = D y :=
    fun x y hx hy ↦ isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hdiff hzero hx hy
  have htend0 : Filter.Tendsto D (𝓝[>] 0) (𝓝 0) := by
    have hlim := (hD_cont 0 (Set.mem_Ici.mpr le_rfl)).tendsto.mono_left
      (nhdsWithin_mono (0 : ℝ) Set.Ioi_subset_Ici_self)
    simpa [hD0] using hlim
  intro t ht
  rcases ht.eq_or_lt with rfl | ht_pos
  · exact hD0
  · have htend_t : Filter.Tendsto D (𝓝[>] 0) (𝓝 (D t)) :=
      tendsto_const_nhds.congr'
        (eventually_mem_nhdsWithin.mono fun τ hτ ↦ hconst ht_pos hτ)
    exact tendsto_nhds_unique htend_t htend0

/-! ### Explicit arrival time, hydration degree, and pressure field -/

/-- Arrival-time inverse $h(x) = \overline{s}^{-1}(x)$ of the explicit moving front
`explicitFront φ Y`, extended by `0` for `x ≤ 0`. -/
def explicitArrivalTime (φ Y x : ℝ) : ℝ :=
  arrivalTime (explicitFront φ Y) x

/-- Definitional unfolding lemma for `explicitArrivalTime`. -/
lemma explicitArrivalTime_def (φ Y x : ℝ) :
    explicitArrivalTime φ Y x = arrivalTime (explicitFront φ Y) x :=
  rfl

/-- Left inverse identity `explicitArrivalTime φ Y (explicitFront φ Y t) = t` for `t ≥ 0`
when `0 < φ`. -/
@[simp]
lemma explicitArrivalTime_explicitFront {φ : ℝ} (hφ : 0 < φ) (Y : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    explicitArrivalTime φ Y (explicitFront φ Y t) = t :=
  arrivalTime_apply_self (strictMonoOn_explicitFront hφ Y) (explicitFront_zero φ Y) ht

/-- Right inverse identity `explicitFront φ Y (explicitArrivalTime φ Y x) = x` for `x ≥ 0`
when `0 < φ`. -/
lemma explicitFront_explicitArrivalTime {φ : ℝ} (hφ : 0 < φ) (Y : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    explicitFront φ Y (explicitArrivalTime φ Y x) = x :=
  apply_arrivalTime (continuousOn_explicitFront φ Y) (strictMonoOn_explicitFront hφ Y)
    (explicitFront_zero φ Y) (tendsto_explicitFront_atTop hφ Y) hx

/-- Global continuity of `explicitArrivalTime φ Y` on `ℝ` when `0 < φ`. -/
lemma continuous_explicitArrivalTime {φ : ℝ} (hφ : 0 < φ) (Y : ℝ) :
    Continuous (explicitArrivalTime φ Y) :=
  continuous_arrivalTime (continuousOn_explicitFront φ Y) (strictMonoOn_explicitFront hφ Y)
    (explicitFront_zero φ Y) (tendsto_explicitFront_atTop hφ Y)

/-- Strict monotonicity of `explicitArrivalTime φ Y` on `[0, ∞)` when `0 < φ`. -/
lemma strictMonoOn_explicitArrivalTime {φ : ℝ} (hφ : 0 < φ) (Y : ℝ) :
    StrictMonoOn (explicitArrivalTime φ Y) (Set.Ici 0) :=
  strictMonoOn_arrivalTime (continuousOn_explicitFront φ Y) (strictMonoOn_explicitFront hφ Y)
    (explicitFront_zero φ Y) (tendsto_explicitFront_atTop hφ Y)

/-- Explicit closed-form dimensionless hydration degree
$\overline{\Gamma}(x, t) = 1 - \exp(h(x) - t)$. -/
def explicitHydration (φ Y x t : ℝ) : ℝ :=
  1 - Real.exp (explicitArrivalTime φ Y x - t)

/-- Definitional unfolding lemma for `explicitHydration`. -/
lemma explicitHydration_def (φ Y x t : ℝ) :
    explicitHydration φ Y x t = 1 - Real.exp (explicitArrivalTime φ Y x - t) :=
  rfl

/-- Zero hydration degree at the explicit moving front for `t ≥ 0` when `0 < φ`. -/
lemma explicitHydration_at_front {φ : ℝ} (hφ : 0 < φ) (Y : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    explicitHydration φ Y (explicitFront φ Y t) t = 0 := by
  rw [explicitHydration_def, explicitArrivalTime_explicitFront hφ Y ht, sub_self, Real.exp_zero,
    sub_self]

/-- Nonnegativity of `explicitHydration φ Y x t` on the saturated region when `0 < φ`. -/
lemma explicitHydration_nonneg_of_mem {φ : ℝ} (hφ : 0 < φ) {Y x t : ℝ}
    (hq : (x, t) ∈ saturatedRegion (explicitFront φ Y)) :
    0 ≤ explicitHydration φ Y x t := by
  rcases mem_saturatedRegion_iff.mp hq with ⟨ht, _, hxs⟩
  have hle : explicitArrivalTime φ Y x ≤ t :=
    (arrivalTime_le_iff (continuousOn_explicitFront φ Y) (strictMonoOn_explicitFront hφ Y)
      (explicitFront_zero φ Y) (tendsto_explicitFront_atTop hφ Y) ht.le).mpr hxs
  rw [explicitHydration_def]
  have hexp : Real.exp (explicitArrivalTime φ Y x - t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (sub_nonpos.mpr hle)
  linarith

/-- Strict upper bound `explicitHydration φ Y x t < 1` everywhere. -/
lemma explicitHydration_lt_one (φ Y x t : ℝ) : explicitHydration φ Y x t < 1 := by
  rw [explicitHydration_def]
  linarith [Real.exp_pos (explicitArrivalTime φ Y x - t)]

/-- Joint continuity of `Function.uncurry (explicitHydration φ Y)` on `ℝ × ℝ` when `0 < φ`. -/
lemma continuous_explicitHydration {φ : ℝ} (hφ : 0 < φ) (Y : ℝ) :
    Continuous (Function.uncurry (explicitHydration φ Y)) := by
  have harr : Continuous (explicitArrivalTime φ Y) := continuous_explicitArrivalTime hφ Y
  have hfun : Function.uncurry (explicitHydration φ Y) =
      fun q : ℝ × ℝ ↦ 1 - Real.exp (explicitArrivalTime φ Y q.1 - q.2) := by
    ext q
    exact explicitHydration_def φ Y q.1 q.2
  rw [hfun]
  exact continuous_const.sub
    (Real.continuous_exp.comp ((harr.comp continuous_fst).sub continuous_snd))

/-- Time derivative `∂Γ/∂t = 1 - Γ` of `explicitHydration`. -/
lemma hasDerivAt_explicitHydration (φ Y x t : ℝ) :
    HasDerivAt (fun τ ↦ explicitHydration φ Y x τ) (1 - explicitHydration φ Y x t) t := by
  have hfun : (fun τ ↦ explicitHydration φ Y x τ) =
      fun τ ↦ 1 - Real.exp (explicitArrivalTime φ Y x - τ) :=
    funext fun τ ↦ explicitHydration_def φ Y x τ
  rw [hfun, explicitHydration_def]
  have hsub : HasDerivAt (fun τ : ℝ ↦ explicitArrivalTime φ Y x - τ) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (explicitArrivalTime φ Y x)
  have hd := (hasDerivAt_const t (1 : ℝ)).fun_sub hsub.exp
  convert hd using 1
  ring

/-- Explicit closed-form dimensionless pressure field
$\overline{p}(x, t) = 1 - 2\varphi \overline{s}'(t) x - 2 Y \int_0^x \int_y^{\overline{s}(t)}
\exp(h(z) - t)\,dz\,dy$. -/
def explicitPressure (φ Y x t : ℝ) : ℝ :=
  1 - 2 * φ * deriv (explicitFront φ Y) t * x -
    2 * Y * ∫ y in (0 : ℝ)..x, ∫ z in y..(explicitFront φ Y t),
      Real.exp (explicitArrivalTime φ Y z - t)

/-- Definitional unfolding lemma for `explicitPressure`. -/
lemma explicitPressure_def (φ Y x t : ℝ) :
    explicitPressure φ Y x t =
      1 - 2 * φ * deriv (explicitFront φ Y) t * x -
        2 * Y * ∫ y in (0 : ℝ)..x, ∫ z in y..(explicitFront φ Y t),
          Real.exp (explicitArrivalTime φ Y z - t) :=
  rfl

/-- Inlet pressure boundary value `explicitPressure φ Y 0 t = 1`. -/
@[simp]
lemma explicitPressure_zero_left (φ Y t : ℝ) : explicitPressure φ Y 0 t = 1 := by
  simp [explicitPressure_def]

private lemma integral_mul_exp_explicitArrivalTime {φ : ℝ} (hφ : 0 < φ) (Y : ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    (∫ z in (0 : ℝ)..(explicitFront φ Y t), z * Real.exp (explicitArrivalTime φ Y z)) =
      explicitJ φ Y t * Real.exp t := by
  let g : ℝ → ℝ := fun z ↦ z * Real.exp (explicitArrivalTime φ Y z)
  have hg_cont : Continuous g :=
    continuous_id.mul (Real.continuous_exp.comp (continuous_explicitArrivalTime hφ Y))
  let G : ℝ → ℝ := fun b ↦ ∫ z in (0 : ℝ)..b, g z
  have hG_deriv : ∀ b : ℝ, HasDerivAt G (g b) b := fun b ↦
    intervalIntegral.integral_hasDerivAt_right
      (hg_cont.continuousOn.intervalIntegrable)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 b))
      hg_cont.continuousAt
  let D : ℝ → ℝ := fun τ ↦ G (explicitFront φ Y τ) - explicitJ φ Y τ * Real.exp τ
  have hG_cont : Continuous G :=
    intervalIntegral.continuous_primitive (fun a b ↦ hg_cont.continuousOn.intervalIntegrable) 0
  have hD_cont : ContinuousOn D (Set.Ici 0) :=
    (hG_cont.comp_continuousOn (continuousOn_explicitFront φ Y)).sub
      ((continuous_explicitJ φ Y).continuousOn.mul Real.continuous_exp.continuousOn)
  have hD0 : D 0 = 0 := by
    simp [D, G]
  have hD_deriv : ∀ τ > 0, HasDerivAt D 0 τ := by
    intro τ hτ
    have hs_d : HasDerivAt (explicitFront φ Y) (deriv (explicitFront φ Y) τ) τ :=
      (hasDerivAt_explicitFront_eq_add_div hφ Y hτ).differentiableAt.hasDerivAt
    have hK_d : HasDerivAt (fun σ ↦ G (explicitFront φ Y σ))
        (g (explicitFront φ Y τ) * deriv (explicitFront φ Y) τ) τ :=
      (hG_deriv (explicitFront φ Y τ)).comp τ hs_d
    have hK_val : g (explicitFront φ Y τ) * deriv (explicitFront φ Y) τ =
        (deriv (explicitJ φ Y) τ + explicitJ φ Y τ) * Real.exp τ := by
      dsimp only [g]
      rw [explicitArrivalTime_explicitFront hφ Y hτ.le]
      calc explicitFront φ Y τ * Real.exp τ * deriv (explicitFront φ Y) τ
        _ = (explicitFront φ Y τ * deriv (explicitFront φ Y) τ) * Real.exp τ := by ring
        _ = (deriv (explicitJ φ Y) τ + explicitJ φ Y τ) * Real.exp τ := by
          rw [mul_deriv_explicitFront_eq_deriv_add hφ Y hτ]
    have hJ_d : HasDerivAt (explicitJ φ Y) (deriv (explicitJ φ Y) τ) τ :=
      (hasDerivAt_explicitJ hφ Y τ).differentiableAt.hasDerivAt
    have hJE_d : HasDerivAt (fun σ ↦ explicitJ φ Y σ * Real.exp σ)
        (deriv (explicitJ φ Y) τ * Real.exp τ + explicitJ φ Y τ * Real.exp τ) τ :=
      hJ_d.mul (Real.hasDerivAt_exp τ)
    convert hK_d.fun_sub hJE_d using 1
    rw [hK_val]
    ring
  have hDt := eq_zero_on_Ici_of_deriv_eq_zero hD_cont hD0 hD_deriv t ht
  exact sub_eq_zero.mp hDt

/-- Zero pressure boundary value at the explicit moving front for `t > 0` when `0 < φ`. -/
lemma explicitPressure_at_front {φ : ℝ} (hφ : 0 < φ) (Y : ℝ) {t : ℝ} (ht : 0 < t) :
    explicitPressure φ Y (explicitFront φ Y t) t = 0 := by
  have hs_nonneg : 0 ≤ explicitFront φ Y t := explicitFront_nonneg φ Y t
  have hf_cont : Continuous (fun z ↦ Real.exp (explicitArrivalTime φ Y z - t)) :=
    Real.continuous_exp.comp ((continuous_explicitArrivalTime hφ Y).sub continuous_const)
  have htri : (∫ y in (0 : ℝ)..(explicitFront φ Y t),
      ∫ z in y..(explicitFront φ Y t), Real.exp (explicitArrivalTime φ Y z - t)) =
      ∫ z in (0 : ℝ)..(explicitFront φ Y t),
        z * Real.exp (explicitArrivalTime φ Y z - t) :=
    intervalIntegral_triangle_eq_mul hs_nonneg hf_cont.continuousOn
  have hexp_eq : (fun z ↦ z * Real.exp (explicitArrivalTime φ Y z - t)) =
      fun z ↦ Real.exp (-t) * (z * Real.exp (explicitArrivalTime φ Y z)) := by
    ext z
    rw [sub_eq_neg_add, Real.exp_add]
    ring
  have hint_J : (∫ y in (0 : ℝ)..(explicitFront φ Y t),
      ∫ z in y..(explicitFront φ Y t), Real.exp (explicitArrivalTime φ Y z - t)) =
      explicitJ φ Y t := by
    rw [htri, hexp_eq, intervalIntegral.integral_const_mul,
      integral_mul_exp_explicitArrivalTime hφ Y ht.le, Real.exp_neg]
    calc (Real.exp t)⁻¹ * (explicitJ φ Y t * Real.exp t)
      _ = explicitJ φ Y t * ((Real.exp t)⁻¹ * Real.exp t) := by ring
      _ = explicitJ φ Y t := by rw [inv_mul_cancel₀ (Real.exp_ne_zero t), mul_one]
  rw [explicitPressure_def, hint_J]
  have hflux := mul_deriv_explicitFront_eq hφ Y ht
  have hmul : 2 * φ * deriv (explicitFront φ Y) t * explicitFront φ Y t =
      1 - 2 * Y * explicitJ φ Y t := by
    have h2φ : 2 * φ ≠ 0 := by positivity
    calc 2 * φ * deriv (explicitFront φ Y) t * explicitFront φ Y t
      _ = 2 * φ * (explicitFront φ Y t * deriv (explicitFront φ Y) t) := by ring
      _ = 2 * φ * ((1 - 2 * Y * explicitJ φ Y t) / (2 * φ)) := by rw [hflux]
      _ = 1 - 2 * Y * explicitJ φ Y t := mul_div_cancel₀ _ h2φ
  linarith

/-- Joint continuity of `Function.uncurry (explicitPressure φ Y)` on the saturated region
when `0 < φ`. -/
lemma continuousOn_explicitPressure {φ : ℝ} (hφ : 0 < φ) (Y : ℝ) :
    ContinuousOn (Function.uncurry (explicitPressure φ Y))
      (saturatedRegion (explicitFront φ Y)) := by
  let s : ℝ → ℝ := explicitFront φ Y
  let e : ℝ → ℝ := fun z ↦ Real.exp (explicitArrivalTime φ Y z)
  have he_cont : Continuous e := Real.continuous_exp.comp (continuous_explicitArrivalTime hφ Y)
  let E : ℝ → ℝ := fun u ↦ ∫ z in (0 : ℝ)..u, e z
  have hE_cont : Continuous E :=
    intervalIntegral.continuous_primitive (fun a b ↦ he_cont.continuousOn.intervalIntegrable) 0
  let E₂ : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..x, E y
  have hE₂_cont : Continuous E₂ :=
    intervalIntegral.continuous_primitive (fun a b ↦ hE_cont.continuousOn.intervalIntegrable) 0
  have hdouble : ∀ x t : ℝ,
      (∫ y in (0 : ℝ)..x, ∫ z in y..(s t), Real.exp (explicitArrivalTime φ Y z - t)) =
        Real.exp (-t) * (x * E (s t) - E₂ x) := by
    intro x t
    have hinner : ∀ y : ℝ,
        (∫ z in y..(s t), Real.exp (explicitArrivalTime φ Y z - t)) =
          Real.exp (-t) * (E (s t) - E y) := by
      intro y
      have hsub_int : (∫ z in y..(s t), e z) = E (s t) - E y := by
        dsimp only [E]
        exact (intervalIntegral.integral_interval_sub_left
          he_cont.continuousOn.intervalIntegrable
          he_cont.continuousOn.intervalIntegrable).symm
      have heq : (fun z ↦ Real.exp (explicitArrivalTime φ Y z - t)) =
          fun z ↦ Real.exp (-t) * e z := by
        ext z
        dsimp only [e]
        rw [sub_eq_neg_add, Real.exp_add]
      rw [heq, intervalIntegral.integral_const_mul, hsub_int]
    simp_rw [hinner, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const
        hE_cont.continuousOn.intervalIntegrable,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rfl
  let G : ℝ × ℝ → ℝ := fun q ↦
    1 - 2 * φ * ((1 - 2 * Y * explicitJ φ Y q.2) / (2 * φ * s q.2)) * q.1 -
      2 * Y * (Real.exp (-q.2) * (q.1 * E (s q.2) - E₂ q.1))
  have hG_cont : ContinuousOn G (saturatedRegion s) := by
    have hq2_pos : ∀ q ∈ saturatedRegion s, 0 < q.2 := fun q hq ↦ (mem_saturatedRegion_iff.mp hq).1
    have hmaps : Set.MapsTo Prod.snd (saturatedRegion s) (Set.Ici 0) :=
      fun q hq ↦ (hq2_pos q hq).le
    have hs_snd : ContinuousOn (fun q : ℝ × ℝ ↦ s q.2) (saturatedRegion s) :=
      (continuousOn_explicitFront φ Y).comp continuousOn_snd hmaps
    have hJ_snd : ContinuousOn (fun q : ℝ × ℝ ↦ explicitJ φ Y q.2) (saturatedRegion s) :=
      (continuous_explicitJ φ Y).continuousOn.comp continuousOn_snd hmaps
    have hdenom : ∀ q ∈ saturatedRegion s, 2 * φ * s q.2 ≠ 0 := fun q hq ↦
      mul_ne_zero (by positivity) (explicitFront_pos hφ Y (hq2_pos q hq)).ne'
    have hslope : ContinuousOn
        (fun q : ℝ × ℝ ↦ (1 - 2 * Y * explicitJ φ Y q.2) / (2 * φ * s q.2))
        (saturatedRegion s) :=
      (continuousOn_const.sub (continuousOn_const.mul hJ_snd)).div
        (continuousOn_const.mul hs_snd) hdenom
    have hE_snd : ContinuousOn (fun q : ℝ × ℝ ↦ E (s q.2)) (saturatedRegion s) :=
      hE_cont.continuousOn.comp hs_snd (Set.mapsTo_univ _ _)
    have hE₂_fst : ContinuousOn (fun q : ℝ × ℝ ↦ E₂ q.1) (saturatedRegion s) :=
      hE₂_cont.continuousOn.comp continuousOn_fst (Set.mapsTo_univ _ _)
    have hexp_snd : ContinuousOn (fun q : ℝ × ℝ ↦ Real.exp (-q.2)) (saturatedRegion s) :=
      (Real.continuous_exp.comp continuous_neg).continuousOn.comp continuousOn_snd
        (Set.mapsTo_univ _ _)
    refine (continuousOn_const.sub ((continuousOn_const.mul hslope).mul continuousOn_fst)).sub ?_
    exact continuousOn_const.mul (hexp_snd.mul ((continuousOn_fst.mul hE_snd).sub hE₂_fst))
  refine hG_cont.congr fun q hq ↦ ?_
  have ht : 0 < q.2 := (mem_saturatedRegion_iff.mp hq).1
  rw [Function.uncurry_apply_pair, explicitPressure_def]
  change 1 - 2 * φ * deriv s q.2 * q.1 -
      2 * Y * ∫ y in (0 : ℝ)..q.1, ∫ z in y..(s q.2), Real.exp (explicitArrivalTime φ Y z - q.2) =
    G q
  rw [hdouble q.1 q.2, (hasDerivAt_explicitFront hφ Y ht).deriv]

/-- Spatial `C²` regularity of `explicitPressure φ Y · t` on `(0, explicitFront φ Y t)`
for `t > 0` when `0 < φ`. -/
lemma contDiffOn_explicitPressure_slice {φ : ℝ} (hφ : 0 < φ) (Y : ℝ) {t : ℝ} (ht : 0 < t) :
    ContDiffOn ℝ 2 (fun x ↦ explicitPressure φ Y x t) (Set.Ioo 0 (explicitFront φ Y t)) := by
  let b : ℝ := explicitFront φ Y t
  have hb : 0 < b := explicitFront_pos hφ Y ht
  let f : ℝ → ℝ := fun z ↦ Real.exp (explicitArrivalTime φ Y z - t)
  have hf_cont : ContinuousOn f (Set.Icc 0 b) :=
    (Real.continuous_exp.comp
      ((continuous_explicitArrivalTime hφ Y).sub continuous_const)).continuousOn
  have hfun : (fun x ↦ explicitPressure φ Y x t) =
      fun x ↦ (1 - 2 * φ * deriv (explicitFront φ Y) t * x) -
        2 * Y * ∫ y in (0 : ℝ)..x, ∫ z in y..b, f z :=
    funext fun x ↦ explicitPressure_def φ Y x t
  rw [hfun]
  have hlin : ContDiffOn ℝ 2 (fun x : ℝ ↦ 1 - 2 * φ * deriv (explicitFront φ Y) t * x)
      (Set.Ioo 0 b) :=
    contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id)
  have hint : ContDiffOn ℝ 2 (fun x : ℝ ↦ 2 * Y * ∫ y in (0 : ℝ)..x, ∫ z in y..b, f z)
      (Set.Ioo 0 b) :=
    contDiffOn_const.mul (contDiffOn_doubleIntegral_right hb hf_cont)
  exact hlin.sub hint

/-- Second spatial derivative of `explicitPressure φ Y · t` on `(0, explicitFront φ Y t)`. -/
lemma iteratedDeriv_two_explicitPressure {φ : ℝ} (hφ : 0 < φ) (Y : ℝ) {t : ℝ} (ht : 0 < t)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 (explicitFront φ Y t)) :
    iteratedDeriv 2 (fun y ↦ explicitPressure φ Y y t) x =
      2 * Y * (1 - explicitHydration φ Y x t) := by
  let b : ℝ := explicitFront φ Y t
  have hb : 0 < b := explicitFront_pos hφ Y ht
  let f : ℝ → ℝ := fun z ↦ Real.exp (explicitArrivalTime φ Y z - t)
  have hf_cont : ContinuousOn f (Set.Icc 0 b) :=
    (Real.continuous_exp.comp
      ((continuous_explicitArrivalTime hφ Y).sub continuous_const)).continuousOn
  let c : ℝ := 2 * φ * deriv (explicitFront φ Y) t
  let u₁ : ℝ → ℝ := fun y ↦ 1 - c * y
  let F : ℝ → ℝ := fun y ↦ ∫ w in (0 : ℝ)..y, ∫ z in w..b, f z
  let u₂ : ℝ → ℝ := fun y ↦ 2 * Y * F y
  have hfun : (fun y ↦ explicitPressure φ Y y t) = u₁ - u₂ :=
    funext fun y ↦ explicitPressure_def φ Y y t
  have hu₁_at : ContDiffAt ℝ 2 u₁ x :=
    (contDiff_const.sub (contDiff_const.mul contDiff_id)).contDiffAt
  have hF_at : ContDiffAt ℝ 2 F x :=
    (contDiffOn_doubleIntegral_right hb hf_cont).contDiffAt (isOpen_Ioo.mem_nhds hx)
  have hu₂_at : ContDiffAt ℝ 2 u₂ x := contDiffAt_const.mul hF_at
  have hu₁_d2 : iteratedDeriv 2 u₁ x = 0 := by
    have h1 : ∀ y : ℝ, HasDerivAt u₁ (-c) y := fun y ↦ by
      simpa using (hasDerivAt_const y (1 : ℝ)).fun_sub ((hasDerivAt_id y).const_mul c)
    have hderiv : deriv u₁ = fun _ ↦ -c := funext fun y ↦ (h1 y).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv, deriv_const]
  have hu₂_d2 : iteratedDeriv 2 u₂ x = 2 * Y * (-f x) := by
    have hderiv : deriv u₂ = fun y ↦ 2 * Y * deriv F y := funext fun y ↦ deriv_const_mul_field _
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv, deriv_const_mul_field]
    have hFd2 : deriv (deriv F) x = -f x := by
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using
        iteratedDeriv_two_doubleIntegral_right hb hf_cont hx
    rw [hFd2]
  rw [hfun, iteratedDeriv_sub hu₁_at hu₂_at, hu₁_d2, hu₂_d2, zero_sub]
  dsimp only [f]
  rw [explicitHydration_def]
  ring

/-- Stefan derivative condition at the right endpoint `x = explicitFront φ Y t` when `0 < φ`. -/
lemma hasDerivWithinAt_explicitPressure_at_front {φ : ℝ} (hφ : 0 < φ) (Y t : ℝ) :
    HasDerivWithinAt (fun y ↦ explicitPressure φ Y y t)
      (-2 * φ * deriv (explicitFront φ Y) t)
      (Set.Icc 0 (explicitFront φ Y t)) (explicitFront φ Y t) := by
  let b : ℝ := explicitFront φ Y t
  have hb : 0 ≤ b := explicitFront_nonneg φ Y t
  let f : ℝ → ℝ := fun z ↦ Real.exp (explicitArrivalTime φ Y z - t)
  have hf_cont : ContinuousOn f (Set.Icc 0 b) :=
    (Real.continuous_exp.comp
      ((continuous_explicitArrivalTime hφ Y).sub continuous_const)).continuousOn
  have hfun : (fun y ↦ explicitPressure φ Y y t) =
      fun y ↦ (1 - 2 * φ * deriv (explicitFront φ Y) t * y) -
        2 * Y * ∫ w in (0 : ℝ)..y, ∫ z in w..b, f z :=
    funext fun y ↦ explicitPressure_def φ Y y t
  rw [hfun]
  have h1 : HasDerivWithinAt (fun y : ℝ ↦ 1 - 2 * φ * deriv (explicitFront φ Y) t * y)
      (-2 * φ * deriv (explicitFront φ Y) t) (Set.Icc 0 b) b := by
    simpa using ((hasDerivAt_const b (1 : ℝ)).fun_sub
      ((hasDerivAt_id b).const_mul (2 * φ * deriv (explicitFront φ Y) t))).hasDerivWithinAt
  have h2_int : HasDerivWithinAt (fun y : ℝ ↦ ∫ w in (0 : ℝ)..y, ∫ z in w..b, f z)
      (∫ z in b..b, f z) (Set.Icc 0 b) b :=
    hasDerivWithinAt_doubleIntegral_right hb hf_cont (Set.right_mem_Icc.mpr hb)
  rw [intervalIntegral.integral_same] at h2_int
  have h2 := h2_int.const_mul (2 * Y)
  rw [mul_zero] at h2
  simpa only [sub_zero] using h1.fun_sub h2

/-! ### Existence for the dimensionless problem -/

/-- The explicit triple `(explicitFront φ Y, explicitPressure φ Y, explicitHydration φ Y)` is a
solution to the dimensionless infiltration–hydration problem for every `φ > 0` and `Y : ℝ`. -/
theorem isDimensionlessSol_explicit {φ : ℝ} (hφ : 0 < φ) (Y : ℝ) :
    IsDimensionlessSol φ Y (explicitFront φ Y) (explicitPressure φ Y) (explicitHydration φ Y) := by
  rw [isDimensionlessSol_iff]
  refine ⟨continuousOn_explicitFront φ Y, (contDiffOn_explicitFront hφ Y).of_le le_top,
    explicitFront_zero φ Y, fun t _ ↦ explicitFront_nonneg φ Y t,
    continuousOn_explicitPressure hφ Y, fun _ ht ↦ contDiffOn_explicitPressure_slice hφ Y ht,
    (continuous_explicitHydration hφ Y).continuousOn, ?_,
    fun _ ht _ hx ↦ iteratedDeriv_two_explicitPressure hφ Y ht hx,
    fun t _ ↦ hasDerivWithinAt_explicitPressure_at_front hφ Y t,
    fun t _ x _ ↦ hasDerivAt_explicitHydration φ Y x t,
    fun _ ht ↦ ⟨explicitPressure_zero_left φ Y _, explicitPressure_at_front hφ Y ht⟩,
    fun _ ht ↦ explicitHydration_at_front hφ Y ht.le⟩
  refine ⟨1, fun x t hq ↦ ?_⟩
  have h0 : 0 ≤ explicitHydration φ Y x t := explicitHydration_nonneg_of_mem hφ hq
  have h1 : explicitHydration φ Y x t < 1 := explicitHydration_lt_one φ Y x t
  rw [abs_of_nonneg h0]
  exact h1.le

/-! ### Derivation and uniqueness -/

/-- Auxiliary first-moment integral $J(t) = \int_0^{s(t)} y (1 - \Gamma(y, t))\,dy$. -/
def hydrationMoment (s : ℝ → ℝ) (Γ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..(s t), y * (1 - Γ y t)

/-- Definitional unfolding lemma for `hydrationMoment`. -/
lemma hydrationMoment_def (s : ℝ → ℝ) (Γ : ℝ → ℝ → ℝ) (t : ℝ) :
    hydrationMoment s Γ t = ∫ y in (0 : ℝ)..(s t), y * (1 - Γ y t) :=
  rfl

/-- Integral representation of the pressure field on `[0, s t]` for any dimensionless solution
and `t > 0`. -/
theorem pressure_eq_integral_of_isDimensionlessSol {φ Y : ℝ} {s : ℝ → ℝ} {p Γ : ℝ → ℝ → ℝ}
    (h : IsDimensionlessSol φ Y s p Γ) {t : ℝ} (ht : 0 < t) {x : ℝ}
    (hx : x ∈ Set.Icc 0 (s t)) :
    p x t = 2 * φ * deriv s t * (s t - x) +
      2 * Y * ∫ y in x..(s t), ∫ z in y..(s t), (1 - Γ z t) := by
  have hb : 0 < s t := h.front_pos ht
  have hf_cont : ContinuousOn (fun y ↦ 2 * Y * (1 - Γ y t)) (Set.Icc 0 (s t)) :=
    continuousOn_const.mul (continuousOn_const.sub (h.continuousOn_hydration_slice ht))
  have hrep := (eq_integral_of_iteratedDeriv_two_eq_hasDerivWithinAt_right hb hf_cont
    (h.continuousOn_pressure_slice ht) (h.contDiffOn_pressure ht)
    (fun y hy ↦ h.pressure_second_deriv ht hy) (h.stefan_cond ht)).1 x hx
  have hinner : ∀ y : ℝ,
      (∫ z in y..(s t), 2 * Y * (1 - Γ z t)) = 2 * Y * ∫ z in y..(s t), (1 - Γ z t) :=
    fun y ↦ intervalIntegral.integral_const_mul _ _
  simp_rw [hinner, intervalIntegral.integral_const_mul] at hrep
  rw [h.pressure_at_front ht] at hrep
  linarith [hrep]

/-- First-integral derivative formula (`\eqref{class-2}`) for the pressure field on `[0, s t]`
for any dimensionless solution and `t > 0`. -/
theorem hasDerivWithinAt_pressure_of_isDimensionlessSol {φ Y : ℝ} {s : ℝ → ℝ}
    {p Γ : ℝ → ℝ → ℝ} (h : IsDimensionlessSol φ Y s p Γ) {t : ℝ} (ht : 0 < t) {x : ℝ}
    (hx : x ∈ Set.Icc 0 (s t)) :
    HasDerivWithinAt (fun y ↦ p y t)
      (-2 * φ * deriv s t - 2 * Y * ∫ z in x..(s t), (1 - Γ z t)) (Set.Icc 0 (s t)) x := by
  have hb : 0 < s t := h.front_pos ht
  have hf_cont : ContinuousOn (fun z ↦ 1 - Γ z t) (Set.Icc 0 (s t)) :=
    continuousOn_const.sub (h.continuousOn_hydration_slice ht)
  let g : ℝ → ℝ := fun y ↦ ∫ z in y..(s t), (1 - Γ z t)
  have hg_cont : ContinuousOn g (Set.Icc 0 (s t)) := by
    have hint : IntegrableOn (fun z ↦ 1 - Γ z t) (Set.uIcc 0 (s t)) := by
      rw [Set.uIcc_of_le hb.le]
      exact hf_cont.integrableOn_Icc
    rw [← Set.uIcc_of_le hb.le]
    exact intervalIntegral.continuousOn_primitive_interval_left hint
  have hF_deriv : HasDerivWithinAt (fun y ↦ ∫ w in (0 : ℝ)..y, g w) (g x) (Set.Icc 0 (s t)) x :=
    hasDerivWithinAt_doubleIntegral_right hb.le hf_cont hx
  have hrem_eq : ∀ y ∈ Set.Icc 0 (s t),
      (∫ w in y..(s t), g w) = (∫ w in (0 : ℝ)..(s t), g w) - ∫ w in (0 : ℝ)..y, g w := by
    intro y hy
    exact (intervalIntegral.integral_interval_sub_left
      (hg_cont.intervalIntegrable_of_Icc hb.le)
      ((hg_cont.mono (Set.Icc_subset_Icc_right hy.2)).intervalIntegrable_of_Icc hy.1)).symm
  have hrem_deriv : HasDerivWithinAt (fun y ↦ ∫ w in y..(s t), g w) (-g x)
      (Set.Icc 0 (s t)) x := by
    have hsub := (hasDerivWithinAt_const x (Set.Icc 0 (s t))
      (∫ w in (0 : ℝ)..(s t), g w)).fun_sub hF_deriv
    rw [zero_sub] at hsub
    exact hsub.congr hrem_eq (hrem_eq x hx)
  have hlin : HasDerivWithinAt (fun y : ℝ ↦ 2 * φ * deriv s t * (s t - y))
      (-2 * φ * deriv s t) (Set.Icc 0 (s t)) x := by
    have hd := ((hasDerivAt_id x).const_sub (s t)).const_mul (2 * φ * deriv s t)
    simpa [mul_neg, neg_mul] using hd.hasDerivWithinAt
  have hcomb := hlin.fun_add (hrem_deriv.const_mul (2 * Y))
  have hp_eq : ∀ y ∈ Set.Icc 0 (s t),
      p y t = 2 * φ * deriv s t * (s t - y) + 2 * Y * ∫ w in y..(s t), g w :=
    fun y hy ↦ pressure_eq_integral_of_isDimensionlessSol h ht hy
  have hcomb' := hcomb.congr hp_eq (hp_eq x hx)
  convert hcomb' using 1
  ring

/-- Stefan–moment relation $2\varphi s'(t) s(t) = 1 - 2 Y J(t)$ for any dimensionless
solution and `t > 0`. -/
theorem stefan_moment_eq_of_isDimensionlessSol {φ Y : ℝ} {s : ℝ → ℝ} {p Γ : ℝ → ℝ → ℝ}
    (h : IsDimensionlessSol φ Y s p Γ) {t : ℝ} (ht : 0 < t) :
    2 * φ * deriv s t * s t = 1 - 2 * Y * hydrationMoment s Γ t := by
  have hb : 0 < s t := h.front_pos ht
  have hf_cont : ContinuousOn (fun y ↦ 2 * Y * (1 - Γ y t)) (Set.Icc 0 (s t)) :=
    continuousOn_const.mul (continuousOn_const.sub (h.continuousOn_hydration_slice ht))
  have hrel := (eq_integral_of_iteratedDeriv_two_eq_hasDerivWithinAt_right hb hf_cont
    (h.continuousOn_pressure_slice ht) (h.contDiffOn_pressure ht)
    (fun y hy ↦ h.pressure_second_deriv ht hy) (h.stefan_cond ht)).2
  rw [h.pressure_at_front ht, h.pressure_zero_left ht] at hrel
  have heq : (fun z ↦ z * (2 * Y * (1 - Γ z t))) =
      fun z ↦ 2 * Y * (z * (1 - Γ z t)) := by
    ext z
    ring
  rw [heq, intervalIntegral.integral_const_mul, ← hydrationMoment_def] at hrel
  linarith [hrel]

/-- Derivative identity $J'(t) = s(t) s'(t) - J(t)$ for `t > 0`. -/
theorem hasDerivAt_hydrationMoment {φ Y : ℝ} {s : ℝ → ℝ} {p Γ : ℝ → ℝ → ℝ}
    (h : IsDimensionlessSol φ Y s p Γ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (hydrationMoment s Γ) (s t * deriv s t - hydrationMoment s Γ t) t := by
  have hQ : {q : ℝ × ℝ | 0 < q.2 ∧ 0 ≤ q.1 ∧ q.1 ≤ s q.2} = saturatedRegion s := by
    ext q
    exact (mem_saturatedRegion_iff).symm
  have hfun : hydrationMoment s Γ = fun τ ↦ ∫ y in (0 : ℝ)..(s τ), y * (1 - Γ y τ) :=
    funext fun τ ↦ hydrationMoment_def s Γ τ
  rw [hfun]
  exact hasDerivAt_movingMoment ht (h.continuousOn_front.mono Set.Ioi_subset_Ici_self)
    (fun _ hτ ↦ h.front_pos hτ) (h.hasDerivAt_front ht) (hQ ▸ h.continuousOn_hydration)
    (h.hydration_at_front ht) (fun _ hτ _ hx ↦ h.hasDerivAt_hydration hτ hx)

/-- Auxiliary moment ODE $J'(t) = \frac{1}{2\varphi} - \left(1 + \frac{Y}{\varphi}\right) J(t)$
on `(0, ∞)` together with the right-hand limit `J(t) → 0` as `t → 0⁺`. -/
theorem hydrationMoment_ode_of_isDimensionlessSol {φ : ℝ} (hφ : 0 < φ) {Y : ℝ}
    {s : ℝ → ℝ} {p Γ : ℝ → ℝ → ℝ} (h : IsDimensionlessSol φ Y s p Γ) :
    (∀ t > 0, HasDerivAt (hydrationMoment s Γ)
      (1 / (2 * φ) - (1 + Y / φ) * hydrationMoment s Γ t) t) ∧
    Filter.Tendsto (hydrationMoment s Γ) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨?_, ?_⟩
  · intro t ht
    have hderiv := hasDerivAt_hydrationMoment h ht
    have hmom := stefan_moment_eq_of_isDimensionlessSol h ht
    have hss' : s t * deriv s t =
        1 / (2 * φ) - (Y / φ) * hydrationMoment s Γ t := by
      field_simp [hφ.ne']
      linarith [hmom]
    convert hderiv using 1
    rw [hss']
    ring
  · obtain ⟨M, hM⟩ := h.exists_bound_hydration
    let M₀ : ℝ := max M 0
    have hM₀_nonneg : 0 ≤ M₀ := le_max_right _ _
    have hs_tend : Filter.Tendsto s (𝓝[>] 0) (𝓝 0) := by
      have hlim := (h.continuousOn_front 0 (Set.mem_Ici.mpr le_rfl)).tendsto.mono_left
        (nhdsWithin_mono (0 : ℝ) Set.Ioi_subset_Ici_self)
      simpa [h.front_zero] using hlim
    have hbound_tend : Filter.Tendsto (fun t ↦ s t ^ 2 * (1 + M₀)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hs_tend.pow 2).mul_const (1 + M₀)
    have hle : ∀ᶠ t in 𝓝[>] 0, ‖hydrationMoment s Γ t‖ ≤ s t ^ 2 * (1 + M₀) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hpos : 0 < s t := h.front_pos ht
      have hnorm : ‖hydrationMoment s Γ t‖ ≤ s t * (1 + M₀) * |s t - 0| := by
        rw [hydrationMoment_def]
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
        rw [Set.uIoc_of_le hpos.le] at hy
        have hq : (y, t) ∈ saturatedRegion s := mem_saturatedRegion_iff.mpr ⟨ht, hy.1.le, hy.2⟩
        have hΓ_bd : |1 - Γ y t| ≤ 1 + M₀ := by
          calc |1 - Γ y t|
            _ ≤ |1| + |Γ y t| := abs_sub _ _
            _ ≤ 1 + M := by rw [abs_one]; exact add_le_add_right (hM y t hq) 1
            _ ≤ 1 + M₀ := by gcongr; exact le_max_left _ _
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hy.1]
        exact mul_le_mul hy.2 hΓ_bd (abs_nonneg _) hpos.le
      rw [sub_zero, abs_of_pos hpos] at hnorm
      refine hnorm.trans_eq ?_
      ring
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hle hbound_tend)

/-- Identification of the auxiliary moment $J(t)$ with `explicitJ φ Y t` for all `t > 0`. -/
theorem hydrationMoment_eq_explicitJ {φ : ℝ} (hφ : 0 < φ) {Y : ℝ}
    {s : ℝ → ℝ} {p Γ : ℝ → ℝ → ℝ} (h : IsDimensionlessSol φ Y s p Γ) :
    ∀ t > 0, hydrationMoment s Γ t = explicitJ φ Y t :=
  have ⟨hode, htend⟩ := hydrationMoment_ode_of_isDimensionlessSol hφ h
  eq_explicitJ_of_ode hφ htend hode

/-- Identification of the squared front $s(t)^2$ with `explicitFrontSq φ Y t` for all `t ≥ 0`. -/
theorem front_sq_eq_explicitFrontSq {φ : ℝ} (hφ : 0 < φ) {Y : ℝ}
    {s : ℝ → ℝ} {p Γ : ℝ → ℝ → ℝ} (h : IsDimensionlessSol φ Y s p Γ) :
    ∀ t ≥ 0, s t ^ 2 = explicitFrontSq φ Y t := by
  refine eq_explicitFrontSq_of_ode hφ
    ((h.continuousOn_front.pow 2) 0 (Set.mem_Ici.mpr le_rfl)) (by simp [h.front_zero]) ?_
  intro t ht
  have hd : HasDerivAt (fun τ ↦ s τ ^ 2) (deriv s t * s t + s t * deriv s t) t := by
    have hmul := (h.hasDerivAt_front ht).fun_mul (h.hasDerivAt_front ht)
    simpa only [sq] using hmul
  have hmom := stefan_moment_eq_of_isDimensionlessSol h ht
  rw [hydrationMoment_eq_explicitJ hφ h t ht] at hmom
  convert hd using 1
  field_simp [hφ.ne']
  linarith [hmom]

/-- Uniqueness of the moving front: `s t = explicitFront φ Y t` for all `t ≥ 0`. -/
theorem front_eq_explicitFront_of_isDimensionlessSol {φ : ℝ} (hφ : 0 < φ) {Y : ℝ}
    {s : ℝ → ℝ} {p Γ : ℝ → ℝ → ℝ} (h : IsDimensionlessSol φ Y s p Γ) :
    ∀ t ≥ 0, s t = explicitFront φ Y t := by
  intro t ht
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [h.front_zero, explicitFront_zero]
  · have hnonneg : 0 ≤ s t := h.front_nonneg ht_pos
    rw [explicitFront_def, ← front_sq_eq_explicitFrontSq hφ h t ht, Real.sqrt_sq hnonneg]

/-- Uniqueness of the hydration field on `saturatedRegion s`. -/
theorem hydration_eq_explicitHydration_of_isDimensionlessSol {φ : ℝ} (hφ : 0 < φ) {Y : ℝ}
    {s : ℝ → ℝ} {p Γ : ℝ → ℝ → ℝ} (h : IsDimensionlessSol φ Y s p Γ) :
    ∀ x t, (x, t) ∈ saturatedRegion s → Γ x t = explicitHydration φ Y x t := by
  have hfront : ∀ τ ≥ 0, s τ = explicitFront φ Y τ :=
    front_eq_explicitFront_of_isDimensionlessSol hφ h
  have hinterior : ∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t), Γ x t = explicitHydration φ Y x t := by
    intro t ht x hx
    have hx_pos : 0 < x := hx.1
    have hxs : x < explicitFront φ Y t := by
      have hx2 := hx.2
      rwa [hfront t ht.le] at hx2
    let h₀ : ℝ := explicitArrivalTime φ Y x
    have hh₀_pos : 0 < h₀ :=
      arrivalTime_pos (continuousOn_explicitFront φ Y) (strictMonoOn_explicitFront hφ Y)
        (explicitFront_zero φ Y) (tendsto_explicitFront_atTop hφ Y) hx_pos
    have hh₀_lt : h₀ < t :=
      (arrivalTime_lt_iff (continuousOn_explicitFront φ Y) (strictMonoOn_explicitFront hφ Y)
        (explicitFront_zero φ Y) (tendsto_explicitFront_atTop hφ Y) ht).mpr hxs
    have hx_at_h₀ : explicitFront φ Y h₀ = x :=
      explicitFront_explicitArrivalTime hφ Y hx_pos.le
    have hs_at_h₀ : s h₀ = x := by rw [hfront h₀ hh₀_pos.le, hx_at_h₀]
    have hg0 : Γ x h₀ = 0 := by
      simpa [hs_at_h₀] using h.hydration_at_front hh₀_pos
    have hmaps : Set.MapsTo (fun τ ↦ (x, τ)) (Set.Ici h₀) (saturatedRegion s) := by
      intro τ hτ
      have hτ_pos : 0 < τ := hh₀_pos.trans_le hτ
      have hle : x ≤ s τ := by
        rw [hfront τ hτ_pos.le, ← hx_at_h₀]
        exact (strictMonoOn_explicitFront hφ Y).monotoneOn hh₀_pos.le hτ_pos.le hτ
      exact mem_saturatedRegion_iff.mpr ⟨hτ_pos, hx_pos.le, hle⟩
    have hg_cont : ContinuousWithinAt (fun τ ↦ Γ x τ) (Set.Ici h₀) h₀ :=
      (h.continuousOn_hydration.comp (continuous_const.prodMk continuous_id).continuousOn hmaps)
        h₀ (Set.mem_Ici.mpr le_rfl)
    have hg_deriv : ∀ τ > h₀, HasDerivAt (fun r ↦ Γ x r) (1 - Γ x τ) τ := by
      intro τ hτ
      have hτ_pos : 0 < τ := hh₀_pos.trans hτ
      have hx_lt : x < s τ := by
        rw [hfront τ hτ_pos.le, ← hx_at_h₀]
        exact strictMonoOn_explicitFront hφ Y hh₀_pos.le hτ_pos.le hτ
      exact h.hasDerivAt_hydration hτ_pos ⟨hx_pos, hx_lt⟩
    have heq := eq_one_sub_exp_sub_of_ode hg_cont hg0 hg_deriv t hh₀_lt.le
    simpa [explicitHydration_def, h₀] using heq
  intro x t hq
  simp only [mem_saturatedRegion_iff] at hq
  rcases hq with ⟨ht, hx0, hxs⟩
  rcases hx0.eq_or_lt with rfl | hx_pos
  · have hpos_st : 0 < s t := h.front_pos ht
    have hneBot : (𝓝[Set.Ioo 0 (s t)] 0).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hpos_st.ne]
      exact Set.left_mem_Icc.mpr hpos_st.le
    have htend₁ : Filter.Tendsto (fun y ↦ Γ y t) (𝓝[Set.Ioo 0 (s t)] 0) (𝓝 (Γ 0 t)) :=
      (h.continuousOn_hydration_slice ht 0 (Set.left_mem_Icc.mpr hpos_st.le)).tendsto.mono_left
        (nhdsWithin_mono (0 : ℝ) Set.Ioo_subset_Icc_self)
    have hcont₂ : Continuous (fun y ↦ explicitHydration φ Y y t) :=
      (continuous_explicitHydration hφ Y).comp (continuous_id.prodMk continuous_const)
    have htend₂ : Filter.Tendsto (fun y ↦ explicitHydration φ Y y t)
        (𝓝[Set.Ioo 0 (s t)] 0) (𝓝 (explicitHydration φ Y 0 t)) :=
      (hcont₂.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have htend₁' : Filter.Tendsto (fun y ↦ Γ y t) (𝓝[Set.Ioo 0 (s t)] 0)
        (𝓝 (explicitHydration φ Y 0 t)) :=
      htend₂.congr' (eventually_mem_nhdsWithin.mono fun y hy ↦ (hinterior t ht y hy).symm)
    exact tendsto_nhds_unique htend₁ htend₁'
  · rcases hxs.eq_or_lt with rfl | hx_lt
    · rw [h.hydration_at_front ht, hfront t ht.le, explicitHydration_at_front hφ Y ht.le]
    · exact hinterior t ht x ⟨hx_pos, hx_lt⟩

/-- Uniqueness of the pressure field on `saturatedRegion s`. -/
theorem pressure_eq_explicitPressure_of_isDimensionlessSol {φ : ℝ} (hφ : 0 < φ) {Y : ℝ}
    {s : ℝ → ℝ} {p Γ : ℝ → ℝ → ℝ} (h : IsDimensionlessSol φ Y s p Γ) :
    ∀ x t, (x, t) ∈ saturatedRegion s → p x t = explicitPressure φ Y x t := by
  intro x t hq
  rcases mem_saturatedRegion_iff.mp hq with ⟨ht, hx0, hxs⟩
  have hfront : s t = explicitFront φ Y t :=
    front_eq_explicitFront_of_isDimensionlessSol hφ h t ht.le
  have hb : 0 < explicitFront φ Y t := explicitFront_pos hφ Y ht
  have hexp := isDimensionlessSol_explicit hφ Y
  have hu₁_cont : ContinuousOn (fun y ↦ p y t) (Set.Icc 0 (explicitFront φ Y t)) := by
    rw [← hfront]
    exact h.continuousOn_pressure_slice ht
  have hu₁_c2 : ContDiffOn ℝ 2 (fun y ↦ p y t) (Set.Ioo 0 (explicitFront φ Y t)) := by
    rw [← hfront]
    exact h.contDiffOn_pressure ht
  have hu₁_eq : ∀ y ∈ Set.Ioo 0 (explicitFront φ Y t),
      iteratedDeriv 2 (fun z ↦ p z t) y = 2 * Y * (1 - explicitHydration φ Y y t) := by
    intro y hy
    have hy' : y ∈ Set.Ioo 0 (s t) := by rwa [hfront]
    have hq' : (y, t) ∈ saturatedRegion s :=
      mem_saturatedRegion_iff.mpr ⟨ht, hy'.1.le, hy'.2.le⟩
    rw [h.pressure_second_deriv ht hy',
      hydration_eq_explicitHydration_of_isDimensionlessSol hφ h y t hq']
  have hb_eq : p (explicitFront φ Y t) t =
      explicitPressure φ Y (explicitFront φ Y t) t := by
    rw [← hfront, h.pressure_at_front ht, hfront, explicitPressure_at_front hφ Y ht]
  have hx_mem : x ∈ Set.Icc 0 (explicitFront φ Y t) := ⟨hx0, hfront ▸ hxs⟩
  exact poisson_bvp_unique_on_Icc hb hu₁_cont (hexp.continuousOn_pressure_slice ht)
    hu₁_c2 (hexp.contDiffOn_pressure ht) hu₁_eq
    (fun y hy ↦ hexp.pressure_second_deriv ht hy)
    (by rw [h.pressure_zero_left ht, explicitPressure_zero_left]) hb_eq x hx_mem

/-! ### Main existence and uniqueness theorems -/

/-- Global existence and uniqueness for the dimensionless infiltration–hydration problem
`\eqref{dim-prob}`: for every `φ > 0` and `Y : ℝ`, there exists a solution `(s, p, Γ)` with
strictly increasing free boundary `s` on `[0, ∞)`, and every solution agrees on `[0, ∞)` and on
its saturated region with `(explicitFront φ Y, explicitPressure φ Y, explicitHydration φ Y)`. -/
theorem existsUnique_isDimensionlessSol {φ : ℝ} (hφ : 0 < φ) (Y : ℝ) :
    ∃ s p Γ, IsDimensionlessSol φ Y s p Γ ∧ StrictMonoOn s (Set.Ici 0) ∧
      ∀ s' p' Γ', IsDimensionlessSol φ Y s' p' Γ' →
        (∀ t ≥ 0, s' t = explicitFront φ Y t) ∧
        (∀ x t, (x, t) ∈ saturatedRegion s' →
          p' x t = explicitPressure φ Y x t ∧ Γ' x t = explicitHydration φ Y x t) := by
  refine ⟨explicitFront φ Y, explicitPressure φ Y, explicitHydration φ Y,
    isDimensionlessSol_explicit hφ Y, strictMonoOn_explicitFront hφ Y, ?_⟩
  intro s' p' Γ' h'
  exact ⟨front_eq_explicitFront_of_isDimensionlessSol hφ h', fun x t hq ↦
    ⟨pressure_eq_explicitPressure_of_isDimensionlessSol hφ h' x t hq,
      hydration_eq_explicitHydration_of_isDimensionlessSol hφ h' x t hq⟩⟩

/-- Global existence and uniqueness for the dimensional infiltration–hydration problem under
physical positivity `0 < κ`, `0 < μ`, `0 < p₀`, `0 < k`, `0 < C₀`, `0 < φ`, and any `ν : ℝ`. -/
theorem existsUnique_isDimensionalInfiltrationSol {κ μ p₀ k C₀ ν φ : ℝ}
    (hκ : 0 < κ) (hμ : 0 < μ) (hp₀ : 0 < p₀) (hk : 0 < k) (hC₀ : 0 < C₀) (hφ : 0 < φ) :
    ∃ s p C, IsDimensionalInfiltrationSol κ μ p₀ k C₀ ν φ s p C ∧ StrictMonoOn s (Set.Ici 0) ∧
      ∀ s' p' C', IsDimensionalInfiltrationSol κ μ p₀ k C₀ ν φ s' p' C' →
        (∀ t ≥ 0, s' t = s t) ∧
        (∀ x t, (x, t) ∈ saturatedRegion s → p' x t = p x t ∧ C' x t = C x t) := by
  let s : ℝ → ℝ := toDimensionalFront κ μ p₀ k (explicitFront φ (ν * C₀))
  let p : ℝ → ℝ → ℝ := toDimensionalPressure κ μ p₀ k (explicitPressure φ (ν * C₀))
  let C : ℝ → ℝ → ℝ := toDimensionalConcentration κ μ p₀ k C₀ (explicitHydration φ (ν * C₀))
  have hℓ : 0 < lengthScale κ μ p₀ k := lengthScale_pos hκ hμ hp₀ hk
  have htStar : 0 < timeScale k := timeScale_pos hk
  have hsol : IsDimensionalInfiltrationSol κ μ p₀ k C₀ ν φ s p C :=
    (isDimensionlessSol_iff_isDimensionalInfiltrationSol hκ hμ hp₀ hk hC₀).mp
      (isDimensionlessSol_explicit hφ (ν * C₀))
  have hs_mono : StrictMonoOn s (Set.Ici 0) := by
    intro t₁ ht₁ t₂ ht₂ hlt
    dsimp only [s]
    rw [toDimensionalFront_def, toDimensionalFront_def]
    exact mul_lt_mul_of_pos_left
      (strictMonoOn_explicitFront hφ (ν * C₀)
        (div_nonneg ht₁ htStar.le) (div_nonneg ht₂ htStar.le) (div_lt_div_of_pos_right hlt htStar))
      hℓ
  refine ⟨s, p, C, hsol, hs_mono, ?_⟩
  intro s' p' C' h'
  have hbar' : IsDimensionlessSol φ (ν * C₀)
      (toDimensionlessFront κ μ p₀ k s')
      (toDimensionlessPressure κ μ p₀ k p')
      (toDimensionlessHydration κ μ p₀ k C₀ C') :=
    (isDimensionalInfiltrationSol_iff_isDimensionlessSol hκ hμ hp₀ hk hC₀).mp h'
  have hsbar'_eq : ∀ τ ≥ 0, toDimensionlessFront κ μ p₀ k s' τ = explicitFront φ (ν * C₀) τ :=
    front_eq_explicitFront_of_isDimensionlessSol hφ hbar'
  have hs'_eq : ∀ t ≥ 0, s' t = s t := by
    intro t ht
    have hback := congrArg (fun f ↦ f t) (toDimensionalFront_toDimensionlessFront hκ hμ hp₀ hk s')
    rw [← hback]
    dsimp only [s]
    rw [toDimensionalFront_def, toDimensionalFront_def, hsbar'_eq (t / timeScale k)
      (div_nonneg ht htStar.le)]
  refine ⟨hs'_eq, ?_⟩
  intro x t hq
  rcases mem_saturatedRegion_iff.mp hq with ⟨ht, hx0, hxs⟩
  let y : ℝ := x / lengthScale κ μ p₀ k
  let τ : ℝ := t / timeScale k
  have hτ : 0 < τ := div_pos ht htStar
  have hy0 : 0 ≤ y := div_nonneg hx0 hℓ.le
  have hy_le : y ≤ toDimensionlessFront κ μ p₀ k s' τ := by
    rw [hsbar'_eq τ hτ.le]
    have hxs' : x ≤ lengthScale κ μ p₀ k * explicitFront φ (ν * C₀) τ := by
      simpa [s, toDimensionalFront_def, τ] using hxs
    exact (div_le_iff₀' hℓ).mpr hxs'
  have hqbar : (y, τ) ∈ saturatedRegion (toDimensionlessFront κ μ p₀ k s') :=
    mem_saturatedRegion_iff.mpr ⟨hτ, hy0, hy_le⟩
  have hp_eq := pressure_eq_explicitPressure_of_isDimensionlessSol hφ hbar' y τ hqbar
  have hΓ_eq := hydration_eq_explicitHydration_of_isDimensionlessSol hφ hbar' y τ hqbar
  have hp_back := congrFun (congrFun (toDimensionalPressure_toDimensionlessPressure hκ hμ hp₀ hk p')
    x) t
  have hC_back := congrFun (congrFun
    (toDimensionalConcentration_toDimensionlessHydration hκ hμ hp₀ hk hC₀ C') x) t
  constructor
  · rw [← hp_back]
    dsimp only [p]
    rw [toDimensionalPressure_def, toDimensionalPressure_def]
    exact congrArg (p₀ * ·) hp_eq
  · rw [← hC_back]
    dsimp only [C]
    rw [toDimensionalConcentration_def, toDimensionalConcentration_def]
    exact congrArg (fun z ↦ C₀ * (1 - z)) hΓ_eq

end Papers.arxiv_2608_20189
