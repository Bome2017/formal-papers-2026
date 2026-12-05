/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Izyumtseva, Wasiur R. KhudaBukhsh, M.
   Gabriela M. Gomes, Grzegorz A. Rempala, "From Individual-Based Stochastic Epidemics to
   Heterogeneous SIR Equations", arXiv:2608.22122v1, https://arxiv.org/abs/2608.22122v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2608_22122.LaplaceTransform

import PaperLib.Analysis.ODE.NonlinearComparison
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Deterministic Cumulative-Pressure ODE and Compartment Definitions

This module constructs the unique global solution `detPressure` (`A(t)`) to the scalar
initial-value problem
`A'(t) = τ (1 - r₀ - s₀ G(A(t))) - γ A(t)`, `A(0) = 0`,
and defines the corresponding deterministic compartment trajectories `detSusceptible`,
`detRemoved`, and `detInfectious` from Theorem 1 (`thm:1`) of Izyumtseva, KhudaBukhsh, Gomes,
and Rempala (`arXiv:2608.22122`).

## Main declarations

- `Papers.«arxiv-2608.22122».continuousOn_susceptibilityLaplaceDeriv` and
  `Papers.«arxiv-2608.22122».continuousOn_tiltedSusceptibilityMean`: continuity of `G'` and `λ̄`
  on `[0, ∞)` under finite first moment.
- `Papers.«arxiv-2608.22122».pressureVectorField` and
  `Papers.«arxiv-2608.22122».lipschitzWith_pressureVectorField`: globally Lipschitz right-hand
  side for the `A(t)` ODE.
- `Papers.«arxiv-2608.22122».IsDetPressureSol`,
  `Papers.«arxiv-2608.22122».eqOn_of_isDetPressureSol`,
  `Papers.«arxiv-2608.22122».exists_isDetPressureSol`, and
  `Papers.«arxiv-2608.22122».detPressure`: global existence, uniqueness, and bounds for `A(t)`.
- `Papers.«arxiv-2608.22122».detSusceptible`, `Papers.«arxiv-2608.22122».detRemoved`,
  `Papers.«arxiv-2608.22122».detInfectious`: deterministic compartment fractions.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_22122

section GlobalODE

private lemma exists_local_ode_of_lipschitzWith {v : ℝ → ℝ} {K : ℝ≥0}
    (hv : LipschitzWith K v) (t₀ x₀ δ : ℝ) (hδ0 : 0 ≤ δ) (hKδ : (K : ℝ) * δ ≤ 1 / 2) :
    ∃ φ : ℝ → ℝ, φ t₀ = x₀ ∧
      ∀ t ∈ Icc t₀ (t₀ + δ), HasDerivWithinAt φ (v (φ t)) (Icc t₀ (t₀ + δ)) t := by
  by_cases hδ : δ = 0
  · subst hδ
    refine ⟨fun _ ↦ x₀, rfl, ?_⟩
    intro t ht
    rw [add_zero, Icc_self, mem_singleton_iff] at ht
    subst ht
    exact hasDerivWithinAt_iff_tendsto_slope.mpr (by simp)
  · let a : ℝ≥0 := Real.toNNReal (2 * (|v x₀| + 1) * δ)
    have ha_val : (a : ℝ) = 2 * (|v x₀| + 1) * δ :=
      Real.coe_toNNReal _ (by positivity)
    let L : ℝ≥0 := Real.toNNReal (|v x₀| + 1 + (K : ℝ) * (a : ℝ))
    have hL_val : (L : ℝ) = |v x₀| + 1 + (K : ℝ) * (a : ℝ) :=
      Real.coe_toNNReal _ (by positivity)
    have ht₀ : t₀ ∈ Icc t₀ (t₀ + δ) := ⟨le_rfl, by linarith⟩
    have hmax : max (t₀ + δ - t₀) (t₀ - t₀) = δ := by
      simp [max_eq_left hδ0]
    have hPL : IsPicardLindelof (fun _ ↦ v) ⟨t₀, ht₀⟩ x₀ a 0 L K := by
      refine IsPicardLindelof.of_time_independent ?_ (hv.lipschitzOnWith) ?_
      · intro x hx
        rw [Metric.mem_closedBall, Real.dist_eq] at hx
        have hlip := hv.dist_le_mul x x₀
        rw [Real.dist_eq, Real.dist_eq] at hlip
        have habs : |v x| ≤ |v x₀| + (K : ℝ) * (a : ℝ) := by
          have h1 : |v x| - |v x₀| ≤ |v x - v x₀| := abs_sub_abs_le_abs_sub _ _
          nlinarith [NNReal.coe_nonneg K]
        rw [Real.norm_eq_abs, hL_val]
        linarith
      · simp only [hmax, NNReal.coe_zero, sub_zero, hL_val, ha_val]
        have h1 : (K : ℝ) * δ * (2 * (|v x₀| + 1) * δ) ≤ (1 / 2 : ℝ) * (2 * (|v x₀| + 1) * δ) :=
          mul_le_mul_of_nonneg_right hKδ (by positivity)
        linarith
    exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

private lemma exists_global_ode_of_lipschitzWith {v : ℝ → ℝ} {K : ℝ≥0}
    (hv : LipschitzWith K v) (x₀ T : ℝ) (hT : 0 ≤ T) :
    ∃ φ : ℝ → ℝ, φ 0 = x₀ ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt φ (v (φ t)) (Icc 0 T) t := by
  let N : ℕ := ⌊2 * (K : ℝ) * T⌋₊ + 1
  let δ : ℝ := T / (N : ℝ)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hδ0 : 0 ≤ δ := div_nonneg hT hN_pos.le
  have hKδ : (K : ℝ) * δ ≤ 1 / 2 := by
    have hlt : 2 * (K : ℝ) * T < (N : ℝ) := by
      have := Nat.lt_floor_add_one (2 * (K : ℝ) * T)
      push_cast [N]
      linarith
    dsimp only [δ]
    rw [← mul_div_assoc, div_le_iff₀ hN_pos]
    linarith
  have hstep : ∀ k : ℕ, ∃ φ : ℝ → ℝ, φ 0 = x₀ ∧
      ∀ t ∈ Icc 0 ((k : ℝ) * δ), HasDerivWithinAt φ (v (φ t)) (Icc 0 ((k : ℝ) * δ)) t := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun _ ↦ x₀, rfl, ?_⟩
      intro t ht
      rw [Nat.cast_zero, zero_mul, Icc_self, mem_singleton_iff] at ht
      subst ht
      exact hasDerivWithinAt_iff_tendsto_slope.mpr (by simp)
    | succ k ih =>
      obtain ⟨φ₁, hφ₁0, hφ₁d⟩ := ih
      let tk : ℝ := (k : ℝ) * δ
      have hφ₁d' : ∀ t ∈ Icc 0 tk, HasDerivWithinAt φ₁ (v (φ₁ t)) (Icc 0 tk) t := hφ₁d
      have htk0 : 0 ≤ tk := mul_nonneg (Nat.cast_nonneg k) hδ0
      have htk1 : tk + δ = ((k + 1 : ℕ) : ℝ) * δ := by
        push_cast
        ring
      obtain ⟨φ₂, hφ₂0, hφ₂d⟩ := exists_local_ode_of_lipschitzWith hv tk (φ₁ tk) δ hδ0 hKδ
      let φ : ℝ → ℝ := fun t ↦ if t ≤ tk then φ₁ t else φ₂ t
      have hφ_eq1 : ∀ t ≤ tk, φ t = φ₁ t := fun t ht ↦ by simp [φ, ht]
      have hφ_eq2 : ∀ t, tk ≤ t → φ t = φ₂ t := by
        intro t ht
        by_cases heq : t = tk
        · subst heq
          simp [φ, hφ₂0]
        · have hnot : ¬t ≤ tk := not_le.mpr (lt_of_le_of_ne ht (Ne.symm heq))
          simp [φ, hnot]
      refine ⟨φ, ?_, ?_⟩
      · rw [hφ_eq1 0 htk0, hφ₁0]
      · intro t ht
        rw [← htk1] at ht ⊢
        rcases lt_trichotomy t tk with hlt | rfl | hgt
        · have hnhds : Icc 0 tk ∈ 𝓝[Icc 0 (tk + δ)] t := by
            rw [mem_nhdsWithin]
            exact ⟨Iio tk, isOpen_Iio, hlt, fun s hs ↦ ⟨hs.2.1, le_of_lt hs.1⟩⟩
          have hmem : t ∈ Icc 0 tk := ⟨ht.1, hlt.le⟩
          have hφ₁d_tk : HasDerivWithinAt φ₁ (v (φ₁ t)) (Icc 0 tk) t := hφ₁d' t hmem
          have hd1 : HasDerivWithinAt φ₁ (v (φ₁ t)) (Icc 0 (tk + δ)) t :=
            hφ₁d_tk.mono_of_mem_nhdsWithin hnhds
          have hev : φ =ᶠ[𝓝[Icc 0 (tk + δ)] t] φ₁ := by
            filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with s hs
            exact hφ_eq1 s (le_of_lt hs)
          have hcongr := hd1.congr_of_eventuallyEq hev (hφ_eq1 t hlt.le)
          rwa [← hφ_eq1 t hlt.le] at hcongr
        · have hd1 : HasDerivWithinAt φ (v (φ tk)) (Icc 0 tk) tk := by
            rw [hφ_eq1 tk le_rfl]
            exact (hφ₁d' tk ⟨htk0, le_rfl⟩).congr (fun s hs ↦ hφ_eq1 s hs.2) (hφ_eq1 tk le_rfl)
          have hd2 : HasDerivWithinAt φ (v (φ tk)) (Icc tk (tk + δ)) tk := by
            rw [hφ_eq2 tk le_rfl]
            exact (hφ₂d tk ⟨le_rfl, by linarith⟩).congr
              (fun s hs ↦ hφ_eq2 s hs.1) (hφ_eq2 tk le_rfl)
          have hunion : Icc 0 tk ∪ Icc tk (tk + δ) = Icc 0 (tk + δ) :=
            Icc_union_Icc_eq_Icc htk0 (by linarith)
          rw [← hunion]
          exact hd1.union hd2
        · have hnhds : Icc tk (tk + δ) ∈ 𝓝[Icc 0 (tk + δ)] t := by
            rw [mem_nhdsWithin]
            exact ⟨Ioi tk, isOpen_Ioi, hgt,
              fun s hs ↦ ⟨le_of_lt hs.1, hs.2.2⟩⟩
          have hmem : t ∈ Icc tk (tk + δ) := ⟨hgt.le, ht.2⟩
          have hφ₂d_tk : HasDerivWithinAt φ₂ (v (φ₂ t)) (Icc tk (tk + δ)) t := hφ₂d t hmem
          have hd2 : HasDerivWithinAt φ₂ (v (φ₂ t)) (Icc 0 (tk + δ)) t :=
            hφ₂d_tk.mono_of_mem_nhdsWithin hnhds
          have hev : φ =ᶠ[𝓝[Icc 0 (tk + δ)] t] φ₂ := by
            filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with s hs
            exact hφ_eq2 s (le_of_lt hs)
          have hcongr := hd2.congr_of_eventuallyEq hev (hφ_eq2 t hgt.le)
          rwa [← hφ_eq2 t hgt.le] at hcongr
  obtain ⟨φ, hφ0, hφd⟩ := hstep N
  have hNT : (N : ℝ) * δ = T := mul_div_cancel₀ T hN_pos.ne'
  rw [hNT] at hφd
  exact ⟨φ, hφ0, hφd⟩

end GlobalODE

/-- Continuity of `susceptibilityLaplaceDeriv` on `[0, ∞)` under finite first moment. -/
theorem continuousOn_susceptibilityLaplaceDeriv {μ : Measure ℝ}
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ) :
    ContinuousOn (susceptibilityLaplaceDeriv μ) (Ici 0) := by
  intro a ha
  have hdom : ∀ b ∈ Ici (0 : ℝ), ∀ᵐ x ∂μ, ‖x * Real.exp (-b * x)‖ ≤ x := by
    intro b hb
    have hb0 : 0 ≤ b := hb
    filter_upwards [ae_nonneg_of_Iio_zero hμ] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx (Real.exp_nonneg _))]
    exact mul_le_of_le_one_right hx (Real.exp_le_one_iff.mpr (by nlinarith))
  have hpt : ∀ᵐ x ∂μ, Tendsto (fun b : ℝ ↦ x * Real.exp (-b * x)) (𝓝[Ici 0] a)
      (𝓝 (x * Real.exp (-a * x))) := by
    filter_upwards with x
    exact ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_id.neg.mul continuous_const))).continuousAt).tendsto.mono_left
      nhdsWithin_le_nhds
  have hconv := tendsto_integral_filter_of_dominated_convergence (fun x ↦ x)
    (Eventually.of_forall fun b ↦ by fun_prop)
    (eventually_of_mem self_mem_nhdsWithin hdom) hm1 hpt
  exact hconv.neg

/-- Continuity of the tilted mean susceptibility `λ̄(a)` on `[0, ∞)`. -/
theorem continuousOn_tiltedSusceptibilityMean {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ) :
    ContinuousOn (tiltedSusceptibilityMean μ) (Ici 0) := by
  have hcongr : EqOn (tiltedSusceptibilityMean μ)
      (fun a ↦ -susceptibilityLaplaceDeriv μ a / susceptibilityLaplace μ a) (Ici 0) :=
    fun a _ ↦ tiltedSusceptibilityMean_eq_neg_deriv_div μ a
  refine ContinuousOn.congr ?_ hcongr
  exact (continuousOn_susceptibilityLaplaceDeriv hμ hm1).neg.div
    (continuousOn_susceptibilityLaplace hμ hm1)
    fun a ha ↦ (susceptibilityLaplace_pos hμ ha).ne'

/-- Right-hand side of the cumulative-pressure differential equation, extended constantly for
`a < 0` via `max a 0` so global Picard-Lindelöf uniqueness applies on `ℝ`. -/
@[expose] noncomputable def pressureVectorField
    (μ : Measure ℝ) (τ γ s₀ r₀ a : ℝ) : ℝ :=
  τ * (1 - r₀ - s₀ * susceptibilityLaplace μ (max a 0)) - γ * a

/-- Definitional unfolding of `pressureVectorField`. -/
theorem pressureVectorField_def (μ : Measure ℝ) (τ γ s₀ r₀ a : ℝ) :
    pressureVectorField μ τ γ s₀ r₀ a =
      τ * (1 - r₀ - s₀ * susceptibilityLaplace μ (max a 0)) - γ * a :=
  rfl

/-- `pressureVectorField` is globally Lipschitz with constant `L = τ * s₀ * ∫ x ∂μ + γ`. -/
theorem lipschitzWith_pressureVectorField {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ : ℝ} (hτ : 0 ≤ τ) (hγ : 0 ≤ γ) (hs₀ : 0 ≤ s₀) (r₀ : ℝ) :
    LipschitzWith (Real.toNNReal (τ * s₀ * (∫ x, x ∂μ) + γ))
      (pressureVectorField μ τ γ s₀ r₀) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro a b
  have hnonneg : 0 ≤ τ * s₀ * (∫ x, x ∂μ) + γ := by
    have := integral_id_nonneg hμ
    positivity
  rw [Real.coe_toNNReal _ hnonneg, Real.dist_eq, Real.dist_eq]
  have hmax : |max a 0 - max b 0| ≤ |a - b| := by
    rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
    · simp [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb,
        abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha,
        abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left ha, max_eq_left hb]
  have hG := abs_susceptibilityLaplace_sub_le hμ hm1 (le_max_right a 0) (le_max_right b 0)
  have hdiff : pressureVectorField μ τ γ s₀ r₀ a - pressureVectorField μ τ γ s₀ r₀ b =
      -(τ * s₀ * (susceptibilityLaplace μ (max a 0) - susceptibilityLaplace μ (max b 0))) -
        γ * (a - b) := by
    simp only [pressureVectorField]
    ring
  rw [hdiff]
  calc
    |-(τ * s₀ * (susceptibilityLaplace μ (max a 0) - susceptibilityLaplace μ (max b 0))) -
        γ * (a - b)| ≤
      |-(τ * s₀ * (susceptibilityLaplace μ (max a 0) - susceptibilityLaplace μ (max b 0)))| +
        |γ * (a - b)| := abs_sub _ _
    _ = τ * s₀ * |susceptibilityLaplace μ (max a 0) - susceptibilityLaplace μ (max b 0)| +
        γ * |a - b| := by
      rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg hτ, abs_of_nonneg hs₀,
        abs_of_nonneg hγ]
    _ ≤ τ * s₀ * ((∫ x, x ∂μ) * |a - b|) + γ * |a - b| := by
      have hm1_nn := integral_id_nonneg hμ
      have hG' : |susceptibilityLaplace μ (max a 0) - susceptibilityLaplace μ (max b 0)| ≤
          (∫ x, x ∂μ) * |a - b| :=
        hG.trans (mul_le_mul_of_nonneg_left hmax hm1_nn)
      gcongr
    _ = (τ * s₀ * (∫ x, x ∂μ) + γ) * |a - b| := by ring

/-- Predicate asserting that `φ : ℝ → ℝ` solves the deterministic cumulative-pressure IVP on
`[0, ∞)`. -/
def IsDetPressureSol (μ : Measure ℝ) (τ γ s₀ r₀ : ℝ) (φ : ℝ → ℝ) : Prop :=
  φ 0 = 0 ∧ ∀ t ≥ 0, HasDerivWithinAt φ (pressureVectorField μ τ γ s₀ r₀ (φ t)) (Ici 0) t

/-- Uniqueness of solutions to the deterministic cumulative-pressure IVP on `[0, ∞)`. -/
theorem eqOn_of_isDetPressureSol {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ r₀ : ℝ} (hτ : 0 ≤ τ) (hγ : 0 ≤ γ) (hs₀ : 0 ≤ s₀)
    {φ₁ φ₂ : ℝ → ℝ} (h₁ : IsDetPressureSol μ τ γ s₀ r₀ φ₁)
    (h₂ : IsDetPressureSol μ τ γ s₀ r₀ φ₂) :
    EqOn φ₁ φ₂ (Ici 0) := by
  intro t ht
  by_cases ht0 : t = 0
  · subst ht0
    exact h₁.1.trans h₂.1.symm
  · have hv := lipschitzWith_pressureVectorField hμ hm1 hτ hγ hs₀ r₀
    have hsub : Ico 0 t ⊆ Ici 0 := Ico_subset_Ici_self
    have hsub' : Icc 0 t ⊆ Ici 0 := Icc_subset_Ici_self
    exact ODE_solution_unique (fun _ ↦ hv)
      (fun s hs ↦ (h₁.2 s (hsub' hs)).continuousWithinAt.mono hsub')
      (fun s hs ↦ (h₁.2 s (hsub hs)).mono (Ici_subset_Ici.mpr hs.1))
      (fun s hs ↦ (h₂.2 s (hsub' hs)).continuousWithinAt.mono hsub')
      (fun s hs ↦ (h₂.2 s (hsub hs)).mono (Ici_subset_Ici.mpr hs.1))
      (h₁.1.trans h₂.1.symm) ⟨ht, le_rfl⟩

/-- Existence of a global solution to the deterministic cumulative-pressure IVP on `[0, ∞)`. -/
theorem exists_isDetPressureSol {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ r₀ : ℝ} (hτ : 0 ≤ τ) (hγ : 0 ≤ γ) (hs₀ : 0 ≤ s₀) :
    ∃ φ : ℝ → ℝ, IsDetPressureSol μ τ γ s₀ r₀ φ := by
  have hv := lipschitzWith_pressureVectorField hμ hm1 hτ hγ hs₀ r₀
  have hex : ∀ n : ℕ, ∃ φ : ℝ → ℝ, φ 0 = 0 ∧
      ∀ t ∈ Icc 0 (n : ℝ), HasDerivWithinAt φ (pressureVectorField μ τ γ s₀ r₀ (φ t))
        (Icc 0 (n : ℝ)) t :=
    fun n ↦ exists_global_ode_of_lipschitzWith hv 0 (n : ℝ) (Nat.cast_nonneg n)
  choose Φ hΦ0 hΦd using hex
  have hagree : ∀ m n : ℕ, m ≤ n → ∀ t ∈ Icc 0 (m : ℝ), Φ m t = Φ n t := by
    intro m n hmn t ht
    by_cases hm0 : m = 0
    · subst hm0
      rw [Nat.cast_zero, Icc_self, mem_singleton_iff] at ht
      subst ht
      exact (hΦ0 0).trans (hΦ0 n).symm
    · have hsub : Icc (0 : ℝ) m ⊆ Icc 0 n := Icc_subset_Icc_right (Nat.cast_le.mpr hmn)
      exact ODE_solution_unique (fun _ ↦ hv)
        (fun s hs ↦ (hΦd m s hs).continuousWithinAt)
        (fun s hs ↦ (hΦd m s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
          (Filter.mem_of_superset (Ico_mem_nhdsGE hs.2)
            (Ico_subset_Icc_self.trans (Icc_subset_Icc_left hs.1))))
        (fun s hs ↦ (hΦd n s (hsub hs)).continuousWithinAt.mono hsub)
        (fun s hs ↦ (hΦd n s (hsub (Ico_subset_Icc_self hs))).mono_of_mem_nhdsWithin
          (Filter.mem_of_superset (Ico_mem_nhdsGE hs.2)
            ((Ico_subset_Icc_self.trans (Icc_subset_Icc_left hs.1)).trans hsub)))
        ((hΦ0 m).trans (hΦ0 n).symm) ht
  refine ⟨fun t ↦ if 0 ≤ t then Φ (⌊t⌋₊ + 1) t else 0, ?_, ?_⟩
  · simp [hΦ0 1]
  · intro t ht
    let n := ⌊t⌋₊ + 1
    have htn : t < (n : ℝ) := by
      push_cast [n]
      exact Nat.lt_floor_add_one t
    have hmem : t ∈ Icc (0 : ℝ) n := ⟨ht, htn.le⟩
    have hev : (fun s ↦ if 0 ≤ s then Φ (⌊s⌋₊ + 1) s else 0) =ᶠ[𝓝[Ici 0] t] Φ n := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htn), self_mem_nhdsWithin] with s hs_lt hs0
      have hs0' : 0 ≤ s := hs0
      have hs_val : (if 0 ≤ s then Φ (⌊s⌋₊ + 1) s else 0) = Φ (⌊s⌋₊ + 1) s := by simp [hs0']
      rw [hs_val]
      let m := ⌊s⌋₊ + 1
      change Φ m s = Φ n s
      rcases le_total m n with hmn | hnm
      · exact hagree m n hmn s ⟨hs0', by
          have : s < (m : ℝ) := by push_cast [m]; exact Nat.lt_floor_add_one s
          exact this.le⟩
      · exact (hagree n m hnm s ⟨hs0', hs_lt.le⟩).symm
    have hd_within :
        HasDerivWithinAt (Φ n) (pressureVectorField μ τ γ s₀ r₀ (Φ n t)) (Ici 0) t := by
      by_cases ht0 : t = 0
      · subst ht0
        have hnhds : Icc (0 : ℝ) n ∈ 𝓝[Ici (0 : ℝ)] 0 := by
          rw [mem_nhdsWithin]
          refine ⟨Iio (n : ℝ), isOpen_Iio, ?_, fun s hs ↦ ⟨hs.2, le_of_lt hs.1⟩⟩
          exact Nat.cast_pos.mpr (Nat.succ_pos _)
        exact (hΦd n 0 hmem).mono_of_mem_nhdsWithin hnhds
      · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
        have hnhds : Icc (0 : ℝ) n ∈ 𝓝 t := Icc_mem_nhds htpos htn
        exact ((hΦd n t hmem).hasDerivAt hnhds).hasDerivWithinAt
    have hval : (if 0 ≤ t then Φ (⌊t⌋₊ + 1) t else 0) = Φ n t := by simp [ht, n]
    have hv_eq : pressureVectorField μ τ γ s₀ r₀ (Φ n t) =
        pressureVectorField μ τ γ s₀ r₀ ((fun s ↦ if 0 ≤ s then Φ (⌊s⌋₊ + 1) s else 0) t) := by
      dsimp only
      rw [hval]
    exact (hd_within.congr_of_eventuallyEq hev hval).congr_deriv hv_eq

/-- Deterministic cumulative infection pressure `A(t)` solving
`A'(t) = τ(1 - r₀ - s₀ G(A(t))) - γ A(t)` with `A(0) = 0`. -/
noncomputable def detPressure (μ : Measure ℝ) (τ γ s₀ r₀ : ℝ) (t : ℝ) : ℝ := by
  classical
  exact if h : IsProbabilityMeasure μ ∧ μ (Iio 0) = 0 ∧ Integrable id μ ∧
      0 ≤ τ ∧ 0 ≤ γ ∧ 0 ≤ s₀ then
    let _ := h.1
    Classical.choose
      (exists_isDetPressureSol h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 (r₀ := r₀)) t
  else 0

/-- Deterministic susceptible fraction `s(t) = s₀ G(A(t))`. -/
@[expose] noncomputable def detSusceptible (μ : Measure ℝ) (τ γ s₀ r₀ : ℝ) (t : ℝ) : ℝ :=
  s₀ * susceptibilityLaplace μ (detPressure μ τ γ s₀ r₀ t)

/-- Definitional unfolding of `detSusceptible`. -/
theorem detSusceptible_def (μ : Measure ℝ) (τ γ s₀ r₀ t : ℝ) :
    detSusceptible μ τ γ s₀ r₀ t = s₀ * susceptibilityLaplace μ (detPressure μ τ γ s₀ r₀ t) :=
  rfl

/-- Deterministic removed fraction `r(t) = r₀ + (γ / τ) A(t)`. -/
@[expose] noncomputable def detRemoved (μ : Measure ℝ) (τ γ s₀ r₀ : ℝ) (t : ℝ) : ℝ :=
  r₀ + (γ / τ) * detPressure μ τ γ s₀ r₀ t

/-- Definitional unfolding of `detRemoved`. -/
theorem detRemoved_def (μ : Measure ℝ) (τ γ s₀ r₀ t : ℝ) :
    detRemoved μ τ γ s₀ r₀ t = r₀ + (γ / τ) * detPressure μ τ γ s₀ r₀ t :=
  rfl

/-- Deterministic infectious fraction `ι(t) = 1 - s(t) - r(t)`. -/
@[expose] noncomputable def detInfectious (μ : Measure ℝ) (τ γ s₀ r₀ : ℝ) (t : ℝ) : ℝ :=
  1 - detSusceptible μ τ γ s₀ r₀ t - detRemoved μ τ γ s₀ r₀ t

/-- Definitional unfolding of `detInfectious`. -/
theorem detInfectious_def (μ : Measure ℝ) (τ γ s₀ r₀ t : ℝ) :
    detInfectious μ τ γ s₀ r₀ t =
      1 - detSusceptible μ τ γ s₀ r₀ t - detRemoved μ τ γ s₀ r₀ t :=
  rfl

/-- `detPressure` satisfies `IsDetPressureSol`. -/
theorem isDetPressureSol_detPressure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ : ℝ} (hτ : 0 ≤ τ) (hγ : 0 ≤ γ) (hs₀ : 0 ≤ s₀) (r₀ : ℝ) :
    IsDetPressureSol μ τ γ s₀ r₀ (detPressure μ τ γ s₀ r₀) := by
  have hcond : IsProbabilityMeasure μ ∧ μ (Iio 0) = 0 ∧ Integrable id μ ∧
      0 ≤ τ ∧ 0 ≤ γ ∧ 0 ≤ s₀ := ⟨‹_›, hμ, hm1, hτ, hγ, hs₀⟩
  have heq : detPressure μ τ γ s₀ r₀ =
      Classical.choose (exists_isDetPressureSol hμ hm1 hτ hγ hs₀ (r₀ := r₀)) := by
    ext t
    simp [detPressure, hcond]
  rw [heq]
  exact Classical.choose_spec (exists_isDetPressureSol hμ hm1 hτ hγ hs₀ (r₀ := r₀))

/-- Initial condition `A(0) = 0`. -/
@[simp]
theorem detPressure_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ : ℝ} (hτ : 0 ≤ τ) (hγ : 0 ≤ γ) (hs₀ : 0 ≤ s₀) (r₀ : ℝ) :
    detPressure μ τ γ s₀ r₀ 0 = 0 :=
  (isDetPressureSol_detPressure hμ hm1 hτ hγ hs₀ r₀).1

/-- Initial condition `s(0) = s₀`. -/
@[simp]
theorem detSusceptible_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ : ℝ} (hτ : 0 ≤ τ) (hγ : 0 ≤ γ) (hs₀ : 0 ≤ s₀) (r₀ : ℝ) :
    detSusceptible μ τ γ s₀ r₀ 0 = s₀ := by
  simp [detSusceptible, detPressure_zero hμ hm1 hτ hγ hs₀ r₀]

/-- Initial condition `r(0) = r₀`. -/
@[simp]
theorem detRemoved_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ : ℝ} (hτ : 0 ≤ τ) (hγ : 0 ≤ γ) (hs₀ : 0 ≤ s₀) (r₀ : ℝ) :
    detRemoved μ τ γ s₀ r₀ 0 = r₀ := by
  simp [detRemoved, detPressure_zero hμ hm1 hτ hγ hs₀ r₀]

/-- Initial condition `ι(0) = 1 - s₀ - r₀`. -/
@[simp]
theorem detInfectious_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ : ℝ} (hτ : 0 ≤ τ) (hγ : 0 ≤ γ) (hs₀ : 0 ≤ s₀) (r₀ : ℝ) :
    detInfectious μ τ γ s₀ r₀ 0 = 1 - s₀ - r₀ := by
  simp [detInfectious, detSusceptible_zero hμ hm1 hτ hγ hs₀ r₀,
    detRemoved_zero hμ hm1 hτ hγ hs₀ r₀]

/-- Population conservation `s(t) + ι(t) + r(t) = 1` for all `t`. -/
theorem detCompartments_sum_eq_one (μ : Measure ℝ) (τ γ s₀ r₀ t : ℝ) :
    detSusceptible μ τ γ s₀ r₀ t + detInfectious μ τ γ s₀ r₀ t +
      detRemoved μ τ γ s₀ r₀ t = 1 := by
  simp only [detInfectious]
  ring

/-- Nonnegativity `0 ≤ A(t)` for all `t ≥ 0` when `s₀ + r₀ ≤ 1`. -/
theorem detPressure_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ r₀ : ℝ} (hτ : 0 ≤ τ) (hγ : 0 ≤ γ) (hs₀ : 0 ≤ s₀) (hinit : s₀ + r₀ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ detPressure μ τ γ s₀ r₀ t := by
  by_cases ht0 : t = 0
  · subst ht0
    simp [detPressure_zero hμ hm1 hτ hγ hs₀ r₀]
  · have hsol := isDetPressureSol_detPressure hμ hm1 hτ hγ hs₀ r₀
    have hv := lipschitzWith_pressureVectorField hμ hm1 hτ hγ hs₀ r₀
    exact ODE.ode_comparison_le_of_le (NNReal.coe_nonneg _)
      (continuousOn_const)
      (fun s hs ↦ (hsol.2 s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
      (fun s _ ↦ hasDerivAt_const s (0 : ℝ))
      (fun s hs ↦ (hsol.2 s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1))
      (fun _ _ y₁ y₂ hy ↦ (le_abs_self _).trans <| by
        have hlip := hv.dist_le_mul y₁ y₂
        rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy)] at hlip
        exact hlip)
      (fun _ _ ↦ by
        simp only [pressureVectorField, max_self, susceptibilityLaplace_zero, mul_one, mul_zero,
          sub_zero]
        nlinarith)
      (fun _ _ ↦ le_rfl)
      (by simp [detPressure_zero hμ hm1 hτ hγ hs₀ r₀])
      t ⟨ht, le_rfl⟩

/-- Upper bound `A(t) ≤ τ * (1 - r₀) / γ` for all `t ≥ 0` when `r₀ ≤ 1`. -/
theorem detPressure_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ r₀ : ℝ} (hτ : 0 ≤ τ) (hγ : 0 < γ) (hs₀ : 0 ≤ s₀) (hr₀ : r₀ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    detPressure μ τ γ s₀ r₀ t ≤ τ * (1 - r₀) / γ := by
  let M : ℝ := τ * (1 - r₀) / γ
  have hM0 : 0 ≤ M := div_nonneg (mul_nonneg hτ (sub_nonneg.mpr hr₀)) hγ.le
  by_cases ht0 : t = 0
  · subst ht0
    rw [detPressure_zero hμ hm1 hτ hγ.le hs₀ r₀]
    exact hM0
  · have hsol := isDetPressureSol_detPressure hμ hm1 hτ hγ.le hs₀ r₀
    have hv := lipschitzWith_pressureVectorField hμ hm1 hτ hγ.le hs₀ r₀
    exact ODE.ode_comparison_le_of_le (NNReal.coe_nonneg _)
      (fun s hs ↦ (hsol.2 s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
      (continuousOn_const)
      (fun s hs ↦ (hsol.2 s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1))
      (fun s _ ↦ hasDerivAt_const s M)
      (fun _ _ y₁ y₂ hy ↦ (le_abs_self _).trans <| by
        have hlip := hv.dist_le_mul y₁ y₂
        rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy)] at hlip
        exact hlip)
      (fun _ _ ↦ le_rfl)
      (fun _ _ ↦ by
        simp only [pressureVectorField, max_eq_left hM0]
        have hγM : γ * M = τ * (1 - r₀) := mul_div_cancel₀ _ hγ.ne'
        have hG0 : 0 ≤ susceptibilityLaplace μ M := susceptibilityLaplace_nonneg μ M
        nlinarith [mul_nonneg hτ hs₀])
      (by
        rw [detPressure_zero hμ hm1 hτ hγ.le hs₀ r₀]
        exact hM0)
      t ⟨ht, le_rfl⟩

/-- Differential equation `A'(t) = τ (1 - r₀ - s₀ G(A(t))) - γ A(t)` for `t > 0`. -/
theorem hasDerivAt_detPressure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ r₀ : ℝ} (hτ : 0 ≤ τ) (hγ : 0 ≤ γ) (hs₀ : 0 ≤ s₀) (hinit : s₀ + r₀ ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (detPressure μ τ γ s₀ r₀)
      (τ * (1 - r₀ - s₀ * susceptibilityLaplace μ (detPressure μ τ γ s₀ r₀ t)) -
        γ * detPressure μ τ γ s₀ r₀ t) t := by
  have hsol := isDetPressureSol_detPressure hμ hm1 hτ hγ hs₀ r₀
  have hd := (hsol.2 t ht.le).hasDerivAt (Ici_mem_nhds ht)
  have hnn := detPressure_nonneg hμ hm1 hτ hγ hs₀ hinit ht.le
  simpa [pressureVectorField, max_eq_left hnn] using hd

/-- Right-differential equation for `A(t)` on `[0, ∞)`. -/
theorem hasDerivWithinAt_detPressure_Ici {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ r₀ : ℝ} (hτ : 0 ≤ τ) (hγ : 0 ≤ γ) (hs₀ : 0 ≤ s₀) (hinit : s₀ + r₀ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (detPressure μ τ γ s₀ r₀)
      (τ * (1 - r₀ - s₀ * susceptibilityLaplace μ (detPressure μ τ γ s₀ r₀ t)) -
        γ * detPressure μ τ γ s₀ r₀ t) (Ici 0) t := by
  have hsol := isDetPressureSol_detPressure hμ hm1 hτ hγ hs₀ r₀
  have hnn := detPressure_nonneg hμ hm1 hτ hγ hs₀ hinit ht
  simpa [pressureVectorField, max_eq_left hnn] using hsol.2 t ht

/-- Continuity of `A(t)` on `[0, ∞)`. -/
theorem continuousOn_detPressure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ r₀ : ℝ} (hτ : 0 ≤ τ) (hγ : 0 ≤ γ) (hs₀ : 0 ≤ s₀) :
    ContinuousOn (detPressure μ τ γ s₀ r₀) (Ici 0) :=
  fun t ht ↦ ((isDetPressureSol_detPressure hμ hm1 hτ hγ hs₀ r₀).2 t ht).continuousWithinAt

/-- Positivity and upper bound `0 < s(t) ≤ s₀` for `t ≥ 0`. -/
theorem detSusceptible_pos_and_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ r₀ : ℝ} (hτ : 0 ≤ τ) (hγ : 0 ≤ γ) (hs₀ : 0 < s₀) (hinit : s₀ + r₀ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    0 < detSusceptible μ τ γ s₀ r₀ t ∧ detSusceptible μ τ γ s₀ r₀ t ≤ s₀ := by
  have hAnn := detPressure_nonneg hμ hm1 hτ hγ hs₀.le hinit ht
  have hGpos := susceptibilityLaplace_pos hμ hAnn
  have hGle := susceptibilityLaplace_le_one hμ hAnn
  exact ⟨mul_pos hs₀ hGpos, mul_le_of_le_one_right hs₀.le hGle⟩

end Papers.arxiv_2608_22122
