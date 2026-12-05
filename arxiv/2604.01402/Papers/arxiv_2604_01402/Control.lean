module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bowen Xie, Yijin Gao, "Joint Pricing and
   Innovation Control in Regulated Recycling-Rate Diffusion", arXiv:2604.01402,
   https://arxiv.org/abs/2604.01402. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.NonlinearComparison
public import Papers.arxiv_2604_01402.Model
public import Papers.arxiv_2604_01402.ReflectedIto

import PaperLib.Probability.FunctionalLimit.BrownianGluing
import PaperLib.Probability.FunctionalLimit.Donsker
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.BrownianMotion.Filtered

/-!
# Deterministic and Regulated Stochastic Control Problem Formulations

This module formalizes the deterministic motivation control problem (Section 2) and the infinite-
horizon regulated stochastic control problem with two-sided Skorokhod reflection and lower-barrier
penalty (Section 3.2) for Bowen Xie and Yijin Gao, *Joint Pricing and Innovation Control in
Regulated Recycling-Rate Diffusion* (`arXiv:2604.01402v1`), under standard Lean axioms.

## Main declarations

* Section 2 deterministic model: `IsDeterministicControl`, `detObjectiveValue`, `detValueFn`,
  `deterministic_recycling_mem_Icc`, `exists_deterministic_zero_control`.
* Section 3.2 stochastic control problem: `finiteHorizonProfit`, `finiteHorizonPenalty`,
  `HasObjectiveValue`, `objectiveValue`, `IsAdmissibleControl`, `admissibleObjectives`, `valueFn`,
  `valueFn_le_of_forall_admissible`, `le_valueFn_of_isAdmissibleControl`,
  `bound_integral_abs_recyclingDrift`.
* Closed-form Wiener-space witness: `exists_isAdmissibleControl_zero_drift`.

## Source correspondence

* `main.tex` (`arXiv:2604.01402v1`):
  * Section 2 (`iniwithoutbm`) and Remark `rm: L and U`: deterministic dynamics invariance on
    `[0, 1]` and objective functional `V₁`.
  * Section 3.2 (`sec: stochastic control problem`, `eq: sde with reflections`, `rm: L and U`,
    `equwithbm`): regulated state process `(r, L, U)`, finite-horizon net profits, admissible
    control set `𝒜(r₀)`, and value function `V₂(r₀)`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2604_01402

/-! ### 1. Section 2 Deterministic Control Problem and `[0, 1]` Invariance -/

section DeterministicControl

/-- Finite-horizon discounted deterministic objective
`∫₀ᵀ e^{-α t} π(p(t), u(t), r(t)) dt` from `(iniwithoutbm)`. -/
def detObjectiveValue (T a₀ a₁ a₂ cᵥ α : ℝ) (u p r : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, Real.exp (-α * t) * profitFn a₀ a₁ a₂ cᵥ (p t) (u t) (r t)

/-- Admissible deterministic control triple `(u, p, r)` solving `r'(t) = R(u(t), r(t))` on `[0, T]`
with `r(0) = r₀`, `u(t) ≥ 0`, `p(t) > 0`, and `r(t) ∈ [0, 1]`. -/
def IsDeterministicControl (T r₀ γ δ : ℝ) (u p r : ℝ → ℝ) : Prop :=
  0 < T ∧ r₀ ∈ Icc 0 1 ∧ ContinuousOn u (Icc 0 T) ∧ ContinuousOn p (Icc 0 T) ∧
    ContinuousOn r (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, 0 ≤ u t) ∧ (∀ t ∈ Icc 0 T, 0 < p t) ∧
    (∀ t ∈ Icc 0 T, r t ∈ Icc 0 1) ∧ r 0 = r₀ ∧
    ∀ t ∈ Ioo 0 T, HasDerivAt r (recyclingDrift γ δ (u t) (r t)) t

/-- Definitional `↔` characterization of `IsDeterministicControl`. -/
@[simp, grind =]
theorem isDeterministicControl_iff (T r₀ γ δ : ℝ) (u p r : ℝ → ℝ) :
    IsDeterministicControl T r₀ γ δ u p r ↔
      0 < T ∧ r₀ ∈ Icc 0 1 ∧ ContinuousOn u (Icc 0 T) ∧ ContinuousOn p (Icc 0 T) ∧
        ContinuousOn r (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, 0 ≤ u t) ∧ (∀ t ∈ Icc 0 T, 0 < p t) ∧
        (∀ t ∈ Icc 0 T, r t ∈ Icc 0 1) ∧ r 0 = r₀ ∧
        ∀ t ∈ Ioo 0 T, HasDerivAt r (recyclingDrift γ δ (u t) (r t)) t := Iff.rfl

/-- Deterministic finite-horizon value function `V₁(r₀)` from `(iniwithoutbm)`. -/
def detValueFn (T r₀ γ δ a₀ a₁ a₂ cᵥ α : ℝ) : ℝ :=
  sSup { detObjectiveValue T a₀ a₁ a₂ cᵥ α u p r |
    (u : ℝ → ℝ) (p : ℝ → ℝ) (r : ℝ → ℝ) (_ : IsDeterministicControl T r₀ γ δ u p r) }

/-- Remark `rm: L and U`: any deterministic trajectory `r'(t) = R(u(t), r(t))` with `r₀ ∈ [0, 1]`,
`γ ≥ 0`, `δ ≥ 0`, and `u ≥ 0` remains inside `[0, 1]` on `[0, T]`. -/
theorem deterministic_recycling_mem_Icc {T r₀ γ δ : ℝ} {u r : ℝ → ℝ}
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hr₀ : r₀ ∈ Icc 0 1) (hr_cont : ContinuousOn r (Icc 0 T))
    (hr0 : r 0 = r₀) (hu : ∀ t ∈ Icc 0 T, 0 ≤ u t)
    (hr_ode : ∀ t ∈ Ioo 0 T, HasDerivAt r (recyclingDrift γ δ (u t) (r t)) t) :
    ∀ t ∈ Icc 0 T, r t ∈ Icc 0 1 := by
  let F : ℝ → ℝ → ℝ := fun t z ↦ recyclingDrift γ δ (u t) z
  have hF_one_sided : ∀ t ∈ Ioo 0 T, ∀ y₁ y₂ : ℝ, y₂ ≤ y₁ →
      F t y₁ - F t y₂ ≤ (0 : ℝ) * (y₁ - y₂) := by
    intro t ht y₁ y₂ hy
    dsimp only [F]; rw [recyclingDrift_def, recyclingDrift_def]
    have hcoeff : 0 ≤ γ * u t ^ (1 / γ) + δ := by
      have := mul_nonneg hγ (Real.rpow_nonneg (hu t (Ioo_subset_Icc_self ht)) (1 / γ))
      linarith
    have hmul : 0 ≤ (γ * u t ^ (1 / γ) + δ) * (y₁ - y₂) :=
      mul_nonneg hcoeff (sub_nonneg.mpr hy)
    linarith [show γ * u t ^ (1 / γ) * (1 - y₁) - δ * y₁ -
        (γ * u t ^ (1 / γ) * (1 - y₂) - δ * y₂) =
        -((γ * u t ^ (1 / γ) + δ) * (y₁ - y₂)) by ring]
  have hlow : ∀ t ∈ Icc 0 T, (0 : ℝ) ≤ r t := ODE.ode_comparison_le_of_le
    (a := 0) (b := T) (K := 0) (F := F) (φ₁ := fun _ ↦ 0) (φ₂ := r)
    (φ₁' := fun _ ↦ 0) (φ₂' := fun t ↦ F t (r t))
    le_rfl continuousOn_const hr_cont (fun t _ ↦ hasDerivAt_const t (0 : ℝ)) hr_ode
    hF_one_sided
    (fun t ht ↦ by
      dsimp only [F]; rw [recyclingDrift_def]
      have := mul_nonneg hγ (Real.rpow_nonneg (hu t (Ioo_subset_Icc_self ht)) (1 / γ))
      linarith)
    (fun _ _ ↦ le_rfl) (by simpa [hr0] using hr₀.1)
  have hupp : ∀ t ∈ Icc 0 T, r t ≤ 1 := ODE.ode_comparison_le_of_le
    (a := 0) (b := T) (K := 0) (F := F) (φ₁ := r) (φ₂ := fun _ ↦ 1)
    (φ₁' := fun t ↦ F t (r t)) (φ₂' := fun _ ↦ 0)
    le_rfl hr_cont continuousOn_const hr_ode (fun t _ ↦ hasDerivAt_const t (1 : ℝ))
    hF_one_sided (fun _ _ ↦ le_rfl)
    (fun t _ ↦ by dsimp only [F]; rw [recyclingDrift_def]; linarith)
    (by simpa [hr0] using hr₀.2)
  exact fun t ht ↦ ⟨hlow t ht, hupp t ht⟩

/-- Explicit deterministic admissible control witness with `u ≡ 0` and `p ≡ p₀`. -/
theorem exists_deterministic_zero_control {T r₀ γ δ p₀ : ℝ} (hT : 0 < T) (hr₀ : r₀ ∈ Icc 0 1)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hp₀ : 0 < p₀) :
    ∃ u p r : ℝ → ℝ, IsDeterministicControl T r₀ γ δ u p r := by
  let u : ℝ → ℝ := fun _ ↦ 0
  let p : ℝ → ℝ := fun _ ↦ p₀
  let r : ℝ → ℝ := fun t ↦ r₀ * Real.exp (-δ * t)
  have hr_deriv (t : ℝ) : HasDerivAt r (recyclingDrift γ δ (u t) (r t)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ r₀ * Real.exp (-δ * s)) (r₀ * (-δ * Real.exp (-δ * t))) t :=
      (((hasDerivAt_id t).const_mul (-δ)).exp.const_mul r₀).congr_deriv
        (by simp only [id_eq]; ring)
    refine h1.congr_deriv ?_
    dsimp only [u, r]; rw [recyclingDrift_def]
    rcases eq_or_ne (1 / γ) 0 with h0 | h0
    · have : γ = 0 := (div_eq_zero_iff.mp h0).resolve_left one_ne_zero
      subst this; ring
    · rw [Real.zero_rpow h0]; ring
  have hr_cont : ContinuousOn r (Icc 0 T) :=
    (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  have hr_mem : ∀ t ∈ Icc 0 T, r t ∈ Icc 0 1 :=
    deterministic_recycling_mem_Icc hγ hδ hr₀ hr_cont (by simp [r]) (fun _ _ ↦ le_rfl)
      fun t _ ↦ hr_deriv t
  exact ⟨u, p, r, hT, hr₀, continuousOn_const, continuousOn_const, hr_cont,
    fun _ _ ↦ le_rfl, fun _ _ ↦ hp₀, hr_mem, by simp [r], fun t _ ↦ hr_deriv t⟩

end DeterministicControl

/-! ### 2. Section 3.2 Regulated Stochastic Control Problem -/

section ControlProblem

/-- Finite-horizon discounted profit integral `∫₀ᵀ e^{-α s} π(p_s, u_s, r_s) ds`. -/
def finiteHorizonProfit {Ω : Type*} (a₀ a₁ a₂ cᵥ α : ℝ) (u p r : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ s in (0 : ℝ)..(T : ℝ), Real.exp (-α * s) *
    profitFn a₀ a₁ a₂ cᵥ (p s.toNNReal ω) (u s.toNNReal ω) (r s.toNNReal ω)

/-- Unfolding identity for `finiteHorizonProfit`. -/
theorem finiteHorizonProfit_def {Ω : Type*} (a₀ a₁ a₂ cᵥ α : ℝ) (u p r : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (ω : Ω) :
    finiteHorizonProfit a₀ a₁ a₂ cᵥ α u p r T ω =
      ∫ s in (0 : ℝ)..(T : ℝ), Real.exp (-α * s) *
        profitFn a₀ a₁ a₂ cᵥ (p s.toNNReal ω) (u s.toNNReal ω) (r s.toNNReal ω) := rfl

/-- Finite-horizon discounted lower-boundary penalty `C_L ∫_{(0, T]} e^{-α s} dL_s`. -/
def finiteHorizonPenalty {Ω : Type*} (C_L α : ℝ) (L : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  C_L * stieltjesProcessIntegral (fun s _ ↦ Real.exp (-α * (s : ℝ))) L T ω

/-- Unfolding identity for `finiteHorizonPenalty`. -/
theorem finiteHorizonPenalty_def {Ω : Type*} (C_L α : ℝ) (L : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    finiteHorizonPenalty C_L α L T ω =
      C_L * stieltjesProcessIntegral (fun s _ ↦ Real.exp (-α * (s : ℝ))) L T ω := rfl

/-- Convergence of finite-horizon expected net profits to `J` as `T → ∞`. -/
def HasObjectiveValue {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (a₀ a₁ a₂ cᵥ α C_L : ℝ) (u p r L : ℝ≥0 → Ω → ℝ) (J : ℝ) : Prop :=
  Tendsto (fun T : ℝ≥0 ↦ ∫ ω,
    (finiteHorizonProfit a₀ a₁ a₂ cᵥ α u p r T ω - finiteHorizonPenalty C_L α L T ω) ∂P)
    atTop (𝓝 J)

/-- Definitional `↔` characterization of `HasObjectiveValue`. -/
@[simp, grind =]
theorem hasObjectiveValue_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (a₀ a₁ a₂ cᵥ α C_L : ℝ) (u p r L : ℝ≥0 → Ω → ℝ) (J : ℝ) :
    HasObjectiveValue P a₀ a₁ a₂ cᵥ α C_L u p r L J ↔
      Tendsto (fun T : ℝ≥0 ↦ ∫ ω,
        (finiteHorizonProfit a₀ a₁ a₂ cᵥ α u p r T ω - finiteHorizonPenalty C_L α L T ω) ∂P)
        atTop (𝓝 J) := Iff.rfl

/-- Infinite-horizon discounted objective functional `J(r₀, u, p)`. -/
def objectiveValue {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (a₀ a₁ a₂ cᵥ α C_L : ℝ) (u p r L : ℝ≥0 → Ω → ℝ) : ℝ :=
  Filter.limUnder atTop (fun T : ℝ≥0 ↦ ∫ ω,
    (finiteHorizonProfit a₀ a₁ a₂ cᵥ α u p r T ω - finiteHorizonPenalty C_L α L T ω) ∂P)

/-- When `HasObjectiveValue ... J` holds, `objectiveValue` equals `J`. -/
theorem objectiveValue_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a₀ a₁ a₂ cᵥ α C_L : ℝ} {u p r L : ℝ≥0 → Ω → ℝ} {J : ℝ}
    (hJ : HasObjectiveValue P a₀ a₁ a₂ cᵥ α C_L u p r L J) :
    objectiveValue P a₀ a₁ a₂ cᵥ α C_L u p r L = J :=
  hJ.limUnder_eq

/-- Admissible controlled reflected recycling-rate diffusion on `(Ω, mΩ, ℱ, P, W)`. -/
def IsAdmissibleControl {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ)
    (r₀ : ℝ) (pMax : Option ℝ) (γ δ σ a₀ a₁ a₂ cᵥ α C_L : ℝ)
    (u p r L U : ℝ≥0 → Ω → ℝ) : Prop :=
  IsFilteredPreBrownianReal ℱ W P ∧ IsBrownianReal W P ∧
    StronglyAdapted ℱ u ∧ StronglyAdapted ℱ p ∧ StronglyAdapted ℱ r ∧
    StronglyAdapted ℱ L ∧ StronglyAdapted ℱ U ∧
    (∀ t ω, 0 ≤ u t ω) ∧ (∀ t ω, 0 < p t ω) ∧
    (∀ p₀, pMax = some p₀ → ∀ t ω, p t ω ≤ p₀) ∧
    (∀ t ω, r t ω ∈ Icc 0 1) ∧ (∀ ω, r 0 ω = r₀) ∧
    (∀ ω, Continuous (fun t ↦ r t ω) ∧ Continuous (fun t ↦ L t ω) ∧
      Continuous (fun t ↦ U t ω) ∧ Monotone (fun t ↦ L t ω) ∧
      Monotone (fun t ↦ U t ω) ∧ L 0 ω = 0 ∧ U 0 ω = 0) ∧
    (∀ ω (t : ℝ≥0),
      IntervalIntegrable (fun s : ℝ ↦ recyclingDrift γ δ (u s.toNNReal ω) (r s.toNNReal ω))
        volume 0 (t : ℝ) ∧
      r t ω = r₀ + (∫ s in (0 : ℝ)..(t : ℝ),
        recyclingDrift γ δ (u s.toNNReal ω) (r s.toNNReal ω)) +
        σ * (W t ω - W 0 ω) + L t ω - U t ω) ∧
    (∀ ω (T : ℝ≥0),
      (pathStieltjes (fun t ↦ L t ω)).measure {s ∈ Ioc 0 (T : ℝ) | 0 < r s.toNNReal ω} = 0 ∧
      (pathStieltjes (fun t ↦ U t ω)).measure {s ∈ Ioc 0 (T : ℝ) | r s.toNNReal ω < 1} = 0) ∧
    (∀ ω (T : ℝ≥0),
      IntervalIntegrable (fun s : ℝ ↦ Real.exp (-α * s) *
        profitFn a₀ a₁ a₂ cᵥ (p s.toNNReal ω) (u s.toNNReal ω) (r s.toNNReal ω))
        volume 0 (T : ℝ)) ∧
    (∀ T : ℝ≥0, Integrable (finiteHorizonProfit a₀ a₁ a₂ cᵥ α u p r T) P) ∧
    (∀ T : ℝ≥0, Integrable (finiteHorizonPenalty C_L α L T) P) ∧
    (∃ J : ℝ, HasObjectiveValue P a₀ a₁ a₂ cᵥ α C_L u p r L J)

/-- Definitional `↔` characterization of `IsAdmissibleControl`. -/
@[simp, grind =]
theorem isAdmissibleControl_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ)
    (r₀ : ℝ) (pMax : Option ℝ) (γ δ σ a₀ a₁ a₂ cᵥ α C_L : ℝ)
    (u p r L U : ℝ≥0 → Ω → ℝ) :
    IsAdmissibleControl ℱ P W r₀ pMax γ δ σ a₀ a₁ a₂ cᵥ α C_L u p r L U ↔
      IsFilteredPreBrownianReal ℱ W P ∧ IsBrownianReal W P ∧
        StronglyAdapted ℱ u ∧ StronglyAdapted ℱ p ∧ StronglyAdapted ℱ r ∧
        StronglyAdapted ℱ L ∧ StronglyAdapted ℱ U ∧
        (∀ t ω, 0 ≤ u t ω) ∧ (∀ t ω, 0 < p t ω) ∧
        (∀ p₀, pMax = some p₀ → ∀ t ω, p t ω ≤ p₀) ∧
        (∀ t ω, r t ω ∈ Icc 0 1) ∧ (∀ ω, r 0 ω = r₀) ∧
        (∀ ω, Continuous (fun t ↦ r t ω) ∧ Continuous (fun t ↦ L t ω) ∧
          Continuous (fun t ↦ U t ω) ∧ Monotone (fun t ↦ L t ω) ∧
          Monotone (fun t ↦ U t ω) ∧ L 0 ω = 0 ∧ U 0 ω = 0) ∧
        (∀ ω (t : ℝ≥0),
          IntervalIntegrable (fun s : ℝ ↦ recyclingDrift γ δ (u s.toNNReal ω) (r s.toNNReal ω))
            volume 0 (t : ℝ) ∧
          r t ω = r₀ + (∫ s in (0 : ℝ)..(t : ℝ),
            recyclingDrift γ δ (u s.toNNReal ω) (r s.toNNReal ω)) +
            σ * (W t ω - W 0 ω) + L t ω - U t ω) ∧
        (∀ ω (T : ℝ≥0),
          (pathStieltjes (fun t ↦ L t ω)).measure {s ∈ Ioc 0 (T : ℝ) | 0 < r s.toNNReal ω} = 0 ∧
          (pathStieltjes (fun t ↦ U t ω)).measure {s ∈ Ioc 0 (T : ℝ) | r s.toNNReal ω < 1} = 0) ∧
        (∀ ω (T : ℝ≥0),
          IntervalIntegrable (fun s : ℝ ↦ Real.exp (-α * s) *
            profitFn a₀ a₁ a₂ cᵥ (p s.toNNReal ω) (u s.toNNReal ω) (r s.toNNReal ω))
            volume 0 (T : ℝ)) ∧
        (∀ T : ℝ≥0, Integrable (finiteHorizonProfit a₀ a₁ a₂ cᵥ α u p r T) P) ∧
        (∀ T : ℝ≥0, Integrable (finiteHorizonPenalty C_L α L T) P) ∧
        (∃ J : ℝ, HasObjectiveValue P a₀ a₁ a₂ cᵥ α C_L u p r L J) := Iff.rfl

/-- Set of achievable discounted objective values across all admissible controls on `Type`. -/
def admissibleObjectives (r₀ : ℝ) (pMax : Option ℝ) (γ δ σ a₀ a₁ a₂ cᵥ α C_L : ℝ) : Set ℝ :=
  { J : ℝ | ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ) (u p r L U : ℝ≥0 → Ω → ℝ),
      IsAdmissibleControl ℱ P W r₀ pMax γ δ σ a₀ a₁ a₂ cᵥ α C_L u p r L U ∧
      HasObjectiveValue P a₀ a₁ a₂ cᵥ α C_L u p r L J }

/-- Unfolding identity for `admissibleObjectives`. -/
theorem admissibleObjectives_def (r₀ : ℝ) (pMax : Option ℝ) (γ δ σ a₀ a₁ a₂ cᵥ α C_L : ℝ) :
    admissibleObjectives r₀ pMax γ δ σ a₀ a₁ a₂ cᵥ α C_L =
      { J : ℝ | ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
          (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ) (u p r L U : ℝ≥0 → Ω → ℝ),
          IsAdmissibleControl ℱ P W r₀ pMax γ δ σ a₀ a₁ a₂ cᵥ α C_L u p r L U ∧
          HasObjectiveValue P a₀ a₁ a₂ cᵥ α C_L u p r L J } := rfl

/-- Value function `V₂(r₀) = sup J(r₀, u, p)` over all admissible controls. -/
def valueFn (r₀ : ℝ) (pMax : Option ℝ) (γ δ σ a₀ a₁ a₂ cᵥ α C_L : ℝ) : ℝ :=
  sSup (admissibleObjectives r₀ pMax γ δ σ a₀ a₁ a₂ cᵥ α C_L)

/-- Unfolding identity for `valueFn`. -/
theorem valueFn_def (r₀ : ℝ) (pMax : Option ℝ) (γ δ σ a₀ a₁ a₂ cᵥ α C_L : ℝ) :
    valueFn r₀ pMax γ δ σ a₀ a₁ a₂ cᵥ α C_L =
      sSup (admissibleObjectives r₀ pMax γ δ σ a₀ a₁ a₂ cᵥ α C_L) := rfl

/-- Every admissible control system has its `objectiveValue` in `admissibleObjectives`. -/
theorem objectiveValue_mem_admissibleObjectives {Ω : Type} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    {r₀ : ℝ} {pMax : Option ℝ} {γ δ σ a₀ a₁ a₂ cᵥ α C_L : ℝ}
    {u p r L U : ℝ≥0 → Ω → ℝ}
    (h : IsAdmissibleControl ℱ P W r₀ pMax γ δ σ a₀ a₁ a₂ cᵥ α C_L u p r L U) :
    objectiveValue P a₀ a₁ a₂ cᵥ α C_L u p r L ∈
      admissibleObjectives r₀ pMax γ δ σ a₀ a₁ a₂ cᵥ α C_L := by
  obtain ⟨J, hJ⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨Ω, mΩ, ℱ, P, W, u, p, r, L, U, h, (objectiveValue_eq hJ).symm ▸ hJ⟩

/-- Upper bound on `valueFn` from a uniform upper bound on all admissible controls. -/
theorem valueFn_le_of_forall_admissible {r₀ : ℝ} {pMax : Option ℝ}
    {γ δ σ a₀ a₁ a₂ cᵥ α C_L M : ℝ}
    (hne : (admissibleObjectives r₀ pMax γ δ σ a₀ a₁ a₂ cᵥ α C_L).Nonempty)
    (hub : ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
      (W u p r L U : ℝ≥0 → Ω → ℝ),
      IsAdmissibleControl ℱ P W r₀ pMax γ δ σ a₀ a₁ a₂ cᵥ α C_L u p r L U →
      ∀ J : ℝ, HasObjectiveValue P a₀ a₁ a₂ cᵥ α C_L u p r L J → J ≤ M) :
    valueFn r₀ pMax γ δ σ a₀ a₁ a₂ cᵥ α C_L ≤ M := by
  refine csSup_le hne ?_
  rintro J ⟨Ω, mΩ, ℱ, P, W, u, p, r, L, U, hadm, hJ⟩
  exact hub Ω mΩ ℱ P W u p r L U hadm J hJ

/-- Lower bound `J ≤ valueFn` for any bounded-above admissible control. -/
theorem le_valueFn_of_isAdmissibleControl {Ω : Type} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    {r₀ : ℝ} {pMax : Option ℝ} {γ δ σ a₀ a₁ a₂ cᵥ α C_L : ℝ}
    {u p r L U : ℝ≥0 → Ω → ℝ}
    (h : IsAdmissibleControl ℱ P W r₀ pMax γ δ σ a₀ a₁ a₂ cᵥ α C_L u p r L U)
    (hbdd : BddAbove (admissibleObjectives r₀ pMax γ δ σ a₀ a₁ a₂ cᵥ α C_L)) :
    objectiveValue P a₀ a₁ a₂ cᵥ α C_L u p r L ≤ valueFn r₀ pMax γ δ σ a₀ a₁ a₂ cᵥ α C_L :=
  le_csSup hbdd (objectiveValue_mem_admissibleObjectives h)

/-- In the bounded-price regime `a₁ ≤ 1`, `0 ≤ a₂`, `0 < p ≤ p₀`, `α ≥ 0`, any admissible
control has its integrated drift norm `∫₀ᵀ |R(u_s, r_s)| ds` dominated by an `L¹(P)` random
variable constructed directly from `finiteHorizonProfit`. -/
theorem bound_integral_abs_recyclingDrift {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    {r₀ p₀ γ δ σ a₀ a₁ a₂ cᵥ α C_L : ℝ} {u p r L U : ℝ≥0 → Ω → ℝ}
    (hγ : 1 < γ) (ha₀ : 0 < a₀) (ha₁_le : a₁ ≤ 1) (ha₂ : 0 ≤ a₂)
    (hcᵥ : 0 ≤ cᵥ) (hα : 0 ≤ α)
    (hadm : IsAdmissibleControl ℱ P W r₀ (some p₀) γ δ σ a₀ a₁ a₂ cᵥ α C_L u p r L U)
    (T : ℝ≥0) :
    ∃ H : Ω → ℝ, Integrable H P ∧
      ∀ ω, ∫ s in (0 : ℝ)..(T : ℝ),
        |recyclingDrift γ δ (u s.toNNReal ω) (r s.toNNReal ω)| ≤ H ω := by
  have hprob : IsProbabilityMeasure P := (hadm.2.1.hasLaw_eval 0).isProbabilityMeasure
  have hne : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hu := hprob.measure_univ
    rw [univ_eq_empty_iff.mpr h, measure_empty] at hu
    exact zero_ne_one hu
  obtain ⟨ω₀⟩ := hne
  have hu_nn := hadm.2.2.2.2.2.2.2.1
  have hp_pos := hadm.2.2.2.2.2.2.2.2.1
  have hp_le := hadm.2.2.2.2.2.2.2.2.2.1 p₀ rfl
  have hr_mem := hadm.2.2.2.2.2.2.2.2.2.2.1
  have hb_int := hadm.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpi_int := hadm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hprof_int := hadm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 T
  have hp₀_pos : 0 < p₀ := (hp_pos 0 ω₀).trans_le (hp_le 0 ω₀)
  let C₀ : ℝ := a₀ * p₀ ^ (1 - a₁)
  have hC₀_nn : 0 ≤ C₀ := mul_nonneg ha₀.le (Real.rpow_nonneg hp₀_pos.le _)
  let K : ℝ := γ + |δ| + γ * Real.exp (α * (T : ℝ)) * C₀
  refine ⟨fun ω ↦ K * (T : ℝ) - γ * Real.exp (α * (T : ℝ)) *
      finiteHorizonProfit a₀ a₁ a₂ cᵥ α u p r T ω,
    (integrable_const _).sub (hprof_int.const_mul _), fun ω ↦ ?_⟩
  have hint1 : IntervalIntegrable
      (fun s : ℝ ↦ |recyclingDrift γ δ (u s.toNNReal ω) (r s.toNNReal ω)|) volume 0 (T : ℝ) :=
    (hb_int ω T).1.norm
  have hint2 : IntervalIntegrable (fun s : ℝ ↦ K - γ * Real.exp (α * (T : ℝ)) *
      (Real.exp (-α * s) * profitFn a₀ a₁ a₂ cᵥ (p s.toNNReal ω) (u s.toNNReal ω)
        (r s.toNNReal ω))) volume 0 (T : ℝ) :=
    intervalIntegrable_const.sub ((hpi_int ω T).const_mul _)
  have hpt : ∀ s ∈ Icc (0 : ℝ) (T : ℝ),
      |recyclingDrift γ δ (u s.toNNReal ω) (r s.toNNReal ω)| ≤
        K - γ * Real.exp (α * (T : ℝ)) * (Real.exp (-α * s) *
          profitFn a₀ a₁ a₂ cᵥ (p s.toNNReal ω) (u s.toNNReal ω) (r s.toNNReal ω)) := by
    intro s hs
    have hdrift := abs_recyclingDrift_le (δ := δ) hγ (hu_nn s.toNNReal ω) (hr_mem s.toNNReal ω)
    have hprof := profitFn_le_of_a1_le_one (u := u s.toNNReal ω) ha₀ ha₁_le ha₂ hcᵥ
      (hp_pos s.toNNReal ω) (hp_le s.toNNReal ω) (hr_mem s.toNNReal ω)
    have hexp_le1 : Real.exp (-α * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
    have hexp_ge : Real.exp (-α * (T : ℝ)) ≤ Real.exp (-α * s) :=
      Real.exp_le_exp.mpr (by nlinarith [hs.2])
    have hu_bound : Real.exp (-α * (T : ℝ)) * u s.toNNReal ω ≤
        C₀ - Real.exp (-α * s) *
          profitFn a₀ a₁ a₂ cᵥ (p s.toNNReal ω) (u s.toNNReal ω) (r s.toNNReal ω) := by
      have h1 := mul_le_mul_of_nonneg_right hexp_ge (hu_nn s.toNNReal ω)
      have h2 := mul_le_mul_of_nonneg_left hprof (Real.exp_pos (-α * s)).le
      have h3 : Real.exp (-α * s) * C₀ ≤ C₀ := by
        simpa using mul_le_mul_of_nonneg_right hexp_le1 hC₀_nn
      linarith
    have hu_mul : u s.toNNReal ω ≤ Real.exp (α * (T : ℝ)) * (C₀ - Real.exp (-α * s) *
        profitFn a₀ a₁ a₂ cᵥ (p s.toNNReal ω) (u s.toNNReal ω) (r s.toNNReal ω)) := by
      have h := mul_le_mul_of_nonneg_left hu_bound (Real.exp_pos (α * (T : ℝ))).le
      rwa [← mul_assoc, ← Real.exp_add, show α * (T : ℝ) + -α * (T : ℝ) = 0 by ring,
        Real.exp_zero, one_mul] at h
    have hmul_γ := mul_le_mul_of_nonneg_left hu_mul (by linarith : 0 ≤ γ)
    dsimp only [K]; linarith
  have hmono := intervalIntegral.integral_mono_on T.coe_nonneg hint1 hint2 hpt
  rw [intervalIntegral.integral_sub intervalIntegrable_const ((hpi_int ω T).const_mul _),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    intervalIntegral.integral_const_mul] at hmono
  simpa only [mul_comm (T : ℝ) K, finiteHorizonProfit_def] using hmono

end ControlProblem

/-! ### 3. Closed-Form Non-Vacuity Witness on Wiener Space -/

section NonVacuityWitness

/-- Explicit closed-form non-vacuity witness on Wiener space `(stdWienerInfinitePi,
gluedWienerProcess)`: zero innovation `u = 0`, constant price `p = 1`, `σ = 0`, `δ = 0`,
starting at `r₀ = 1 / 2`, yielding exact objective value `1 / 4`. -/
theorem exists_isAdmissibleControl_zero_drift :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (P : Measure Ω) (W u p r L U : ℝ≥0 → Ω → ℝ),
      IsAdmissibleControl ℱ P W (1 / 2) (some 1) 2 0 0 1 (1 / 2) 1 1 1 1 u p r L U ∧
        HasObjectiveValue P 1 (1 / 2) 1 1 1 1 u p r L (1 / 4) := by
  let Ω := ℕ → C(unitInterval, ℝ)
  let mΩ : MeasurableSpace Ω := inferInstance
  let ℱ := Filtration.natural gluedWienerProcess
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let P := stdWienerInfinitePi
  let W := gluedWienerProcess
  let u : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 0
  let p : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 1
  let r : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 1 / 2
  let L : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 0
  let U : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 0
  have hB := isBrownianReal_gluedWienerProcess
  have hF : IsFilteredPreBrownianReal ℱ W P :=
    hB.toIsPreBrownianReal.isFilteredPreBrownianReal_natural
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  have hprofit : profitFn 1 (1 / 2) 1 1 1 0 (1 / 2) = (1 / 4 : ℝ) := by
    rw [profitFn_def, cobbDouglasDemand_def]; norm_num
  have hexp_int (T : ℝ≥0) : ∫ s in (0 : ℝ)..(T : ℝ), Real.exp (-s) = 1 - Real.exp (-(T : ℝ)) := by
    have hd : ∀ s ∈ uIcc (0 : ℝ) (T : ℝ),
        HasDerivAt (fun x : ℝ ↦ -Real.exp (-x)) (Real.exp (-s)) s := fun s _ ↦
      ((hasDerivAt_id s).neg.exp).neg.congr_deriv (by simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 (T : ℝ)),
      neg_zero, Real.exp_zero]
    ring
  have hFHP (T : ℝ≥0) (ω : Ω) :
      finiteHorizonProfit 1 (1 / 2) 1 1 1 u p r T ω = (1 / 4) * (1 - Real.exp (-(T : ℝ))) := by
    rw [finiteHorizonProfit_def]
    simp_rw [u, p, r, hprofit, show ∀ s : ℝ, Real.exp (-1 * s) * (1 / 4 : ℝ) =
      (1 / 4 : ℝ) * Real.exp (-s) from fun s ↦ by ring_nf]
    rw [intervalIntegral.integral_const_mul, hexp_int T]
  have hFHL (T : ℝ≥0) (ω : Ω) : finiteHorizonPenalty 1 1 L T ω = 0 := by
    rw [finiteHorizonPenalty_def]
    have heq := stieltjesProcessIntegral_eq_setIntegral_pathStieltjes
      (Y := fun s _ ↦ Real.exp (-1 * (s : ℝ))) (A := L) (T := T) (ω := ω)
      (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).continuousOn
      rfl (fun _ _ _ ↦ le_rfl) continuous_const
    have hmeas0 : (pathStieltjes (fun _ ↦ (0 : ℝ))).measure (Ioc 0 (T : ℝ)) = 0 := by
      simp [pathStieltjes_measure_Ioc_zero rfl (fun _ _ _ ↦ le_rfl) continuous_const]
    rw [heq, show ((pathStieltjes (fun _ ↦ (0 : ℝ))).measure.restrict (Ioc 0 (T : ℝ))) = 0 from
      Measure.restrict_eq_zero.mpr hmeas0, integral_zero_measure, mul_zero]
  have hobj : HasObjectiveValue P 1 (1 / 2) 1 1 1 1 u p r L (1 / 4) := by
    rw [hasObjectiveValue_iff]
    have hprob : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
    simp_rw [hFHP, hFHL, sub_zero, integral_const, smul_eq_mul, Measure.real,
      hprob.measure_univ, ENNReal.toReal_one, one_mul]
    have hexp : Tendsto (fun T : ℝ≥0 ↦ Real.exp (-(T : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
    simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub hexp).const_mul (1 / 4 : ℝ)
  refine ⟨Ω, mΩ, ℱ, P, W, u, p, r, L, U, ?_, hobj⟩
  refine ⟨hF, hB, stronglyAdapted_const ℱ 0, stronglyAdapted_const ℱ 1,
    stronglyAdapted_const ℱ (1 / 2), stronglyAdapted_const ℱ 0, stronglyAdapted_const ℱ 0,
    fun _ _ ↦ le_rfl, fun _ _ ↦ one_pos, fun p₀ hp₀ _ _ ↦ by cases hp₀; exact le_rfl,
    fun _ _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ rfl,
    fun _ ↦ ⟨continuous_const, continuous_const, continuous_const,
      fun _ _ _ ↦ le_rfl, fun _ _ _ ↦ le_rfl, rfl, rfl⟩,
    fun ω t ↦ ⟨by dsimp only [u, r]; exact intervalIntegrable_const, by
      have hr0 : recyclingDrift 2 0 0 (1 / 2) = 0 := by rw [recyclingDrift_def]; norm_num
      simp only [u, r, L, U, hr0, intervalIntegral.integral_zero, zero_mul, add_zero, sub_zero]⟩,
    fun ω T ↦ ⟨measure_mono_null (fun _ h ↦ h.1) (by
      rw [pathStieltjes_measure_Ioc_zero rfl (fun _ _ _ ↦ le_rfl) continuous_const]; simp),
      measure_mono_null (fun _ h ↦ h.1) (by
        rw [pathStieltjes_measure_Ioc_zero rfl (fun _ _ _ ↦ le_rfl) continuous_const]; simp)⟩,
    fun ω T ↦ by
      have hpt : (fun s : ℝ ↦ Real.exp (-1 * s) *
          profitFn 1 (1 / 2) 1 1 (p s.toNNReal ω) (u s.toNNReal ω) (r s.toNNReal ω)) =
          fun s : ℝ ↦ Real.exp (-1 * s) * (1 / 4 : ℝ) := by
        ext s; dsimp only [u, p, r]; rw [hprofit]
      rw [hpt]
      exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        continuous_const).intervalIntegrable 0 (T : ℝ),
    fun T ↦ by
      rw [show finiteHorizonProfit 1 (1 / 2) 1 1 1 u p r T =
          fun _ ↦ (1 / 4 : ℝ) * (1 - Real.exp (-(T : ℝ))) from funext (hFHP T)]
      exact integrable_const _,
    fun T ↦ by
      rw [show finiteHorizonPenalty 1 1 L T = fun _ ↦ (0 : ℝ) from funext (hFHL T)]
      exact integrable_const 0,
    ⟨1 / 4, hobj⟩⟩

end NonVacuityWitness

end Papers.arxiv_2604_01402
