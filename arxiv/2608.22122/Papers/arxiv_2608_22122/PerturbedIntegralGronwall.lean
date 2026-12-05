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

public import Papers.arxiv_2608_22122.StochasticEstimates

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Perturbed Integral Equation and Grönwall Bound

This module establishes the perturbed integral equation and deterministic Grönwall inequality of
Appendix A (`app:general-proof`) of Izyumtseva, KhudaBukhsh, Gomes, and Rempala
(`arXiv:2608.22122`):

1. `detPressure_eq_integral`: integral equation characterization
   `A(t) = ∫₀ᵗ [τ (1 - r₀ - s₀ G(A(u))) - γ A(u)] du`.
2. `tendstoInMeasure_susceptible_sub_laplace_sup`: uniform-on-compact convergence
   `sup_{0 ≤ t ≤ T} |s_N(t) - s₀ G(A_N(t))| →^P 0` (Appendix A, line 1447).
3. `pressure_eq_integral_add_perturbation`: perturbed integral equation
   `A_N(t) = ∫₀ᵗ F(A_N(u)) du + η_N(t)`, with `abs_pressurePerturbation_le` and
   `tendstoInMeasure_pressurePerturbation_sup` (`sup_{0 ≤ t ≤ T} |η_N(t)| →^P 0`).
4. `gronwall_integral_perturbation`: integral Grönwall inequality
   `|φ(t) - ψ(t)| ≤ η e^{L T}` on `[0, T]`.

## Main declarations

- `Papers.«arxiv-2608.22122».detPressure_eq_integral`:
  integral equation for `detPressure`.
- `Papers.«arxiv-2608.22122».tendstoInMeasure_susceptible_sub_laplace_sup`:
  `sup_{0 ≤ t ≤ T} |s_N(t) - s₀ G(A_N(t))| →^P 0`.
- `Papers.«arxiv-2608.22122».pressure_eq_integral_add_perturbation` and
  `Papers.«arxiv-2608.22122».tendstoInMeasure_pressurePerturbation_sup`:
  perturbed integral equation and vanishing perturbation estimate.
- `Papers.«arxiv-2608.22122».gronwall_integral_perturbation`:
  integral Grönwall inequality.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2608_22122

/-- Integral equation characterization `A(t) = ∫₀ᵗ [τ(1 - r₀ - s₀ G(A(u))) - γ A(u)] du` for the
deterministic cumulative infection pressure (Appendix A, line 1588). -/
theorem detPressure_eq_integral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ r₀ : ℝ} (hτ : 0 ≤ τ) (hγ : 0 ≤ γ) (hs₀ : 0 ≤ s₀) (hinit : s₀ + r₀ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    detPressure μ τ γ s₀ r₀ t =
      ∫ u in (0 : ℝ)..t,
        (τ * (1 - r₀ - s₀ * susceptibilityLaplace μ (detPressure μ τ γ s₀ r₀ u)) -
          γ * detPressure μ τ γ s₀ r₀ u) := by
  have hcontA : ContinuousOn (detPressure μ τ γ s₀ r₀) (Icc 0 t) :=
    (continuousOn_detPressure hμ hm1 hτ hγ hs₀).mono Icc_subset_Ici_self
  have hcontG : ContinuousOn (fun u ↦ susceptibilityLaplace μ (detPressure μ τ γ s₀ r₀ u))
      (Icc 0 t) :=
    (continuousOn_susceptibilityLaplace hμ hm1).comp hcontA
      (fun u hu ↦ detPressure_nonneg hμ hm1 hτ hγ hs₀ hinit hu.1)
  have hcontF : ContinuousOn
      (fun u ↦ τ * (1 - r₀ - s₀ * susceptibilityLaplace μ (detPressure μ τ γ s₀ r₀ u)) -
        γ * detPressure μ τ γ s₀ r₀ u) (Icc 0 t) :=
    (continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul hcontG))).sub
      (continuousOn_const.mul hcontA)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcontA
    (fun u hu ↦ hasDerivAt_detPressure hμ hm1 hτ hγ hs₀ hinit hu.1)
    (hcontF.intervalIntegrable_of_Icc ht)
  rw [detPressure_zero hμ hm1 hτ hγ hs₀ r₀, sub_zero] at hftc
  exact hftc.symm

private lemma continuousOn_primitive_of_intervalIntegrable
    {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hf : IntervalIntegrable f volume 0 t) :
    ContinuousOn (fun u ↦ ∫ v in (0 : ℝ)..u, f v) (Icc 0 t) :=
  (intervalIntegral.continuousOn_primitive_interval' hf left_mem_uIcc).mono
    (by rw [uIcc_of_le ht])

private lemma intervalIntegrable_mono_sub
    {f : ℝ → ℝ} {a b c : ℝ} (hf : IntervalIntegrable f volume a c)
    (hab : a ≤ b) (hbc : b ≤ c) :
    IntervalIntegrable f volume a b ∧ IntervalIntegrable f volume b c := by
  have hsub1 : uIcc a b ⊆ uIcc a c := by
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le (hab.trans hbc)]
    exact Icc_subset_Icc_right hbc
  have hsub2 : uIcc b c ⊆ uIcc a c := by
    rw [Set.uIcc_of_le hbc, Set.uIcc_of_le (hab.trans hbc)]
    exact Icc_subset_Icc_left hab
  exact ⟨hf.mono_set hsub1, hf.mono_set hsub2⟩

/-- Continuity of `A_N(t) = τ ∫₀ᵗ ι_N(u) du` on `[0, t]`. -/
theorem continuousOn_A_Icc
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {τ γ s₀ ι₀ r₀ : ℝ}
    (E : MixedSellkeEpidemic P μ τ γ s₀ ι₀ r₀)
    {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    ContinuousOn (fun u ↦ E.A N u ω) (Icc 0 t) := by
  have hprim := continuousOn_primitive_of_intervalIntegrable ht (E.integrable_I N hN t ht ω)
  refine ((continuousOn_const (c := τ)).mul hprim).congr fun u hu ↦ ?_
  simp only [Pi.mul_apply]
  exact E.A_eq_integral N hN u hu.1 ω

private lemma monotoneOn_A_Icc
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {τ γ s₀ ι₀ r₀ : ℝ} (hτ : 0 ≤ τ)
    (E : MixedSellkeEpidemic P μ τ γ s₀ ι₀ r₀)
    {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    MonotoneOn (fun u ↦ E.A N u ω) (Icc 0 t) := by
  have hI_int : IntervalIntegrable (fun u ↦ (E.I N u ω : ℝ) / N) volume 0 t :=
    E.integrable_I N hN t ht ω
  intro u₁ hu₁ u₂ hu₂ hu12
  dsimp only
  rw [E.A_eq_integral N hN u₁ hu₁.1 ω, E.A_eq_integral N hN u₂ hu₂.1 ω]
  refine mul_le_mul_of_nonneg_left ?_ hτ
  have h1 := (intervalIntegrable_mono_sub hI_int hu₂.1 hu₂.2).1
  obtain ⟨h1a, h1b⟩ := intervalIntegrable_mono_sub h1 hu₁.1 hu12
  rw [← intervalIntegral.integral_add_adjacent_intervals h1a h1b]
  have hnonneg : 0 ≤ ∫ v in u₁..u₂, (E.I N v ω : ℝ) / N :=
    intervalIntegral.integral_nonneg hu12 fun v _ ↦ by positivity
  linarith

private lemma intervalIntegrable_perturbationIntegrand
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    {τ γ s₀ ι₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 ≤ γ)
    (E : MixedSellkeEpidemic P μ τ γ s₀ ι₀ r₀)
    {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    IntervalIntegrable
      (fun u ↦ (r₀ - E.rProp N 0 ω) +
        (s₀ * susceptibilityLaplace μ (E.A N u ω) -
          E.sProp N 0 ω *
            empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω) (E.A N u ω)) -
        recoveryMartingale E.YR γ N (fun v ↦ E.iProp N v ω) u ω) volume 0 t := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hI_int : IntervalIntegrable (fun u ↦ E.iProp N u ω) volume 0 t :=
    E.integrable_I N hN t ht ω
  have hA_mono := monotoneOn_A_Icc hτ.le E hN ht ω
  have hG_int : IntervalIntegrable (fun u ↦ s₀ * susceptibilityLaplace μ (E.A N u ω))
      volume 0 t := by
    have hanti : AntitoneOn (fun u ↦ susceptibilityLaplace μ (E.A N u ω)) (uIcc 0 t) := by
      rw [Set.uIcc_of_le ht]
      exact fun _ hu₁ _ hu₂ hu12 ↦
        susceptibilityLaplace_antitoneOn hμ
          (E.A_nonneg N hN _ hu₁.1 ω) (E.A_nonneg N hN _ hu₂.1 ω) (hA_mono hu₁ hu₂ hu12)
    exact hanti.intervalIntegrable.const_mul s₀
  have hS_int : IntervalIntegrable
      (fun u ↦ E.sProp N 0 ω *
        empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω) (E.A N u ω)) volume 0 t := by
    have hanti : AntitoneOn
        (fun u ↦ empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω) (E.A N u ω))
        (uIcc 0 t) := by
      rw [Set.uIcc_of_le ht]
      exact fun _ hu₁ _ hu₂ hu12 ↦
        empiricalThresholdSurvival_antitone (E.S N 0 ω) (fun j ↦ E.Q j ω) (hA_mono hu₁ hu₂ hu12)
    exact hanti.intervalIntegrable.const_mul _
  have hM_int : IntervalIntegrable
      (fun u ↦ recoveryMartingale E.YR γ N (fun v ↦ E.iProp N v ω) u ω) volume 0 t := by
    let clock : ℝ → ℝ := fun u ↦ (N : ℝ) * γ * ∫ v in (0 : ℝ)..u, E.iProp N v ω
    have hclock_cont : ContinuousOn clock (Icc 0 t) :=
      continuousOn_const.mul (continuousOn_primitive_of_intervalIntegrable ht hI_int)
    have hclock_mono : MonotoneOn clock (Icc 0 t) := by
      intro u₁ hu₁ u₂ hu₂ hu12
      dsimp only [clock]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hN_pos.le hγ)
      have h1 := (intervalIntegrable_mono_sub hI_int hu₂.1 hu₂.2).1
      obtain ⟨h1a, h1b⟩ := intervalIntegrable_mono_sub h1 hu₁.1 hu12
      rw [← intervalIntegral.integral_add_adjacent_intervals h1a h1b]
      have hnonneg : 0 ≤ ∫ v in u₁..u₂, E.iProp N v ω :=
        intervalIntegral.integral_nonneg hu12 fun v _ ↦ E.iProp_nonneg N v ω
      linarith
    have hclock_nn : ∀ u ∈ Icc 0 t, clock u ∈ Ici (0 : ℝ) := fun u hu ↦
      mul_nonneg (mul_nonneg hN_pos.le hγ)
        (intervalIntegral.integral_nonneg hu.1 fun v _ ↦ E.iProp_nonneg N v ω)
    have hYR_mono : MonotoneOn (fun u ↦ E.YR (clock u) ω) (uIcc 0 t) := by
      rw [Set.uIcc_of_le ht]
      exact fun u₁ hu₁ u₂ hu₂ hu12 ↦
        E.mono_YR ω (hclock_nn u₁ hu₁) (hclock_nn u₂ hu₂) (hclock_mono hu₁ hu₂ hu12)
    exact (hYR_mono.intervalIntegrable.sub (hclock_cont.intervalIntegrable_of_Icc ht)).const_mul
      (1 / (N : ℝ))
  exact (intervalIntegrable_const.add (hG_int.sub hS_int)).sub hM_int

/-- Perturbed integral equation `A_N(t) = ∫₀ᵗ F(A_N(u)) du + η_N(t)` from Appendix A
(lines 1496–1522). -/
theorem pressure_eq_integral_add_perturbation
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    {τ γ s₀ ι₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 ≤ γ)
    (E : MixedSellkeEpidemic P μ τ γ s₀ ι₀ r₀)
    {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    E.A N t ω =
      (∫ u in (0 : ℝ)..t,
        (τ * (1 - r₀ - s₀ * susceptibilityLaplace μ (E.A N u ω)) - γ * E.A N u ω)) +
        E.pressurePerturbation N t ω := by
  have hcontA := continuousOn_A_Icc E hN ht ω
  have hA_mono := monotoneOn_A_Icc hτ.le E hN ht ω
  have hG_int : IntervalIntegrable (fun u ↦ s₀ * susceptibilityLaplace μ (E.A N u ω))
      volume 0 t := by
    have hanti : AntitoneOn (fun u ↦ susceptibilityLaplace μ (E.A N u ω)) (uIcc 0 t) := by
      rw [Set.uIcc_of_le ht]
      exact fun _ hu₁ _ hu₂ hu12 ↦
        susceptibilityLaplace_antitoneOn hμ
          (E.A_nonneg N hN _ hu₁.1 ω) (E.A_nonneg N hN _ hu₂.1 ω) (hA_mono hu₁ hu₂ hu12)
    exact hanti.intervalIntegrable.const_mul s₀
  have hF_int : IntervalIntegrable
      (fun u ↦ τ * (1 - r₀ - s₀ * susceptibilityLaplace μ (E.A N u ω)) - γ * E.A N u ω)
      volume 0 t :=
    (((intervalIntegrable_const.sub hG_int).const_mul τ).sub
      ((continuousOn_const.mul hcontA).intervalIntegrable_of_Icc ht))
  have hpert_int := intervalIntegrable_perturbationIntegrand hμ hτ hγ E hN ht ω
  have hsplit : E.pressurePerturbation N t ω =
      τ * ∫ u in (0 : ℝ)..t,
        ((r₀ - E.rProp N 0 ω) +
          (s₀ * susceptibilityLaplace μ (E.A N u ω) -
            E.sProp N 0 ω *
              empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω) (E.A N u ω)) -
          recoveryMartingale E.YR γ N (fun v ↦ E.iProp N v ω) u ω) := rfl
  have hsum_int :
      (∫ u in (0 : ℝ)..t,
        (τ * (1 - r₀ - s₀ * susceptibilityLaplace μ (E.A N u ω)) - γ * E.A N u ω)) +
        E.pressurePerturbation N t ω =
      ∫ u in (0 : ℝ)..t,
        ((τ * (1 - r₀ - s₀ * susceptibilityLaplace μ (E.A N u ω)) - γ * E.A N u ω) +
          τ * ((r₀ - E.rProp N 0 ω) +
            (s₀ * susceptibilityLaplace μ (E.A N u ω) -
              E.sProp N 0 ω *
                empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω) (E.A N u ω)) -
            recoveryMartingale E.YR γ N (fun v ↦ E.iProp N v ω) u ω)) := by
    rw [hsplit, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hF_int (hpert_int.const_mul τ)]
  rw [hsum_int, E.A_eq_integral N hN t ht ω, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le ht] at hu
  have hi_eq := E.iProp_eq_one_sub hN hu.1 ω
  have hs_eq := E.sProp_eq_mul_empiricalThresholdSurvival hN hu.1 ω
  have hr_eq := E.rProp_eq_add_recoveryMartingale hN hτ hu.1 ω
  change τ * E.iProp N u ω = _
  rw [hi_eq, hs_eq, hr_eq]
  field_simp [hτ.ne']
  ring

/-- Uniform upper bound `BddAbove` for `|G_N(a) - G(a)|` on `[0, ∞)`. -/
theorem bddAbove_empiricalThresholdSurvival_diff
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (S0 : ℕ) (Q : ℕ → ℝ≥0∞) :
    BddAbove
      ((fun a ↦ |empiricalThresholdSurvival S0 Q a - susceptibilityLaplace μ a|) '' Ici 0) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  have h1 := empiricalThresholdSurvival_nonneg S0 Q a
  have h2 := empiricalThresholdSurvival_le_one S0 Q a
  have h3 := susceptibilityLaplace_nonneg μ (a := a)
  have h4 := susceptibilityLaplace_le_one hμ ha
  rw [abs_le]
  constructor <;> linarith

/-- Uniform upper bound `BddAbove` for `|M_N(u)|` on `[0, T]`. -/
theorem bddAbove_recoveryMartingale
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {τ γ s₀ ι₀ r₀ : ℝ} (hγ : 0 ≤ γ)
    (E : MixedSellkeEpidemic P μ τ γ s₀ ι₀ r₀)
    {N : ℕ} (hN : 1 ≤ N) (T : ℝ) (ω : Ω) :
    BddAbove ((fun u ↦ |recoveryMartingale E.YR γ N (fun v ↦ E.iProp N v ω) u ω|) '' Icc 0 T) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨(1 / (N : ℝ)) * (|E.YR 0 ω| + |E.YR ((N : ℝ) * γ * T) ω| + (N : ℝ) * γ * T), ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  let c : ℝ := (N : ℝ) * γ * ∫ v in (0 : ℝ)..u, E.iProp N v ω
  have hc0 : 0 ≤ c := mul_nonneg (mul_nonneg hN_pos.le hγ)
    (intervalIntegral.integral_nonneg hu.1 fun v _ ↦ E.iProp_nonneg N v ω)
  have hcT : c ≤ (N : ℝ) * γ * T := by
    have hint_le : ∫ v in (0 : ℝ)..u, E.iProp N v ω ≤ T := by
      calc
        ∫ v in (0 : ℝ)..u, E.iProp N v ω ≤ ∫ _ in (0 : ℝ)..u, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hu.1 (E.integrable_I N hN u hu.1 ω)
            intervalIntegrable_const fun v hv ↦ E.iProp_le_one hN hv.1 ω
        _ = u := by simp
        _ ≤ T := hu.2
    dsimp only [c]
    exact mul_le_mul_of_nonneg_left hint_le (mul_nonneg hN_pos.le hγ)
  have hY_lo : E.YR 0 ω ≤ E.YR c ω := E.mono_YR ω le_rfl hc0 hc0
  have hY_hi : E.YR c ω ≤ E.YR ((N : ℝ) * γ * T) ω :=
    E.mono_YR ω hc0 (hc0.trans hcT) hcT
  have hY_abs : |E.YR c ω| ≤ |E.YR 0 ω| + |E.YR ((N : ℝ) * γ * T) ω| := by
    have h1 := neg_abs_le (E.YR 0 ω)
    have h2 := le_abs_self (E.YR ((N : ℝ) * γ * T) ω)
    rw [abs_le]
    constructor <;> linarith [abs_nonneg (E.YR 0 ω), abs_nonneg (E.YR ((N : ℝ) * γ * T) ω)]
  change |(1 / (N : ℝ)) * (E.YR c ω - c)| ≤ _
  rw [abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    |E.YR c ω - c| ≤ |E.YR c ω| + |c| := abs_sub _ _
    _ ≤ (|E.YR 0 ω| + |E.YR ((N : ℝ) * γ * T) ω|) + (N : ℝ) * γ * T := by
      rw [abs_of_nonneg hc0]
      exact add_le_add hY_abs hcT

/-- Uniform-on-compact convergence in probability `sup_{0 ≤ t ≤ T} |s_N(t) - s₀ G(A_N(t))| →^P 0`
as `N → ∞` (Appendix A, line 1447). -/
theorem tendstoInMeasure_susceptible_sub_laplace_sup
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ ι₀ r₀ : ℝ} (hs₀ : 0 < s₀)
    (E : MixedSellkeEpidemic P μ τ γ s₀ ι₀ r₀) {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ P {ω | ε ≤
      sSup ((fun t ↦ |E.sProp N t ω - s₀ * susceptibilityLaplace μ (E.A N t ω)|) '' Icc 0 T)})
      atTop (𝓝 0) := by
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hs0_lim := (tendstoInMeasure_iff_norm.mp E.tendsto_s0) δ hδ
  have hG_lim := tendstoInMeasure_empiricalThresholdSurvival_sup hμ hm1 hs₀ E hδ
  have hsum_lim :
      Tendsto (fun N ↦
        P {ω | δ ≤ ‖E.sProp N 0 ω - s₀‖} +
          P {ω | δ ≤ sSup ((fun a ↦ |empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω) a -
            susceptibilityLaplace μ a|) '' Ici 0)}) atTop (𝓝 (0 + 0)) :=
    hs0_lim.add hG_lim
  rw [add_zero] at hsum_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  simp only [mem_ofPred_eq, mem_union, Real.norm_eq_abs] at hω ⊢
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨h1, h2⟩
  have hsup_le : sSup ((fun t ↦
      |E.sProp N t ω - s₀ * susceptibilityLaplace μ (E.A N t ω)|) '' Icc 0 T) ≤
      |E.sProp N 0 ω - s₀| +
        sSup ((fun a ↦ |empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω) a -
          susceptibilityLaplace μ a|) '' Ici 0) := by
    refine csSup_le (Set.Nonempty.image _ ⟨0, mem_Icc.mpr ⟨le_rfl, hT.le⟩⟩) ?_
    rintro _ ⟨t, ht, rfl⟩
    dsimp only
    rw [E.sProp_eq_mul_empiricalThresholdSurvival hN ht.1 ω]
    have hAnn := E.A_nonneg N hN t ht.1 ω
    have hG_nn := susceptibilityLaplace_nonneg μ (E.A N t ω)
    have hG_le := susceptibilityLaplace_le_one hμ hAnn
    have hs0_nn := E.sProp_nonneg N 0 ω
    have hs0_le := E.sProp_le_one hN le_rfl ω
    have hDG_t := le_csSup (bddAbove_empiricalThresholdSurvival_diff hμ (E.S N 0 ω)
      (fun j ↦ E.Q j ω)) ⟨E.A N t ω, hAnn, rfl⟩
    have hid : E.sProp N 0 ω *
        empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω) (E.A N t ω) -
        s₀ * susceptibilityLaplace μ (E.A N t ω) =
        (E.sProp N 0 ω - s₀) * susceptibilityLaplace μ (E.A N t ω) +
          E.sProp N 0 ω *
            (empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω) (E.A N t ω) -
              susceptibilityLaplace μ (E.A N t ω)) := by
      ring
    rw [hid]
    calc
      |(E.sProp N 0 ω - s₀) * susceptibilityLaplace μ (E.A N t ω) +
          E.sProp N 0 ω * (empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω)
            (E.A N t ω) - susceptibilityLaplace μ (E.A N t ω))| ≤
        |(E.sProp N 0 ω - s₀) * susceptibilityLaplace μ (E.A N t ω)| +
          |E.sProp N 0 ω * (empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω)
            (E.A N t ω) - susceptibilityLaplace μ (E.A N t ω))| := abs_add_le _ _
      _ = |E.sProp N 0 ω - s₀| * susceptibilityLaplace μ (E.A N t ω) +
            E.sProp N 0 ω * |empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω)
              (E.A N t ω) - susceptibilityLaplace μ (E.A N t ω)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hG_nn, abs_of_nonneg hs0_nn]
      _ ≤ |E.sProp N 0 ω - s₀| * 1 + 1 *
            sSup ((fun a ↦ |empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω) a -
              susceptibilityLaplace μ a|) '' Ici 0) :=
        add_le_add (mul_le_mul_of_nonneg_left hG_le (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hDG_t zero_le_one |>.trans'
            (mul_le_mul_of_nonneg_right hs0_le (abs_nonneg _)))
      _ = _ := by ring
  have h2δ : δ + δ = ε := by dsimp only [δ]; ring
  linarith

/-- Deterministic supremum bound on the perturbation `η_N(t)` from Appendix A (line 1559). -/
theorem abs_pressurePerturbation_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    {τ γ s₀ ι₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 ≤ γ)
    (E : MixedSellkeEpidemic P μ τ γ s₀ ι₀ r₀)
    {N : ℕ} (hN : 1 ≤ N) {T t : ℝ} (ht : t ∈ Icc 0 T) (ω : Ω) :
    |E.pressurePerturbation N t ω| ≤
      τ * T *
        (|E.rProp N 0 ω - r₀| + |E.sProp N 0 ω - s₀| +
          sSup ((fun a ↦ |empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω) a -
            susceptibilityLaplace μ a|) '' Ici 0) +
          sSup ((fun u ↦ |recoveryMartingale E.YR γ N (fun v ↦ E.iProp N v ω) u ω|) ''
            Icc 0 T)) := by
  let DG : ℝ := sSup ((fun a ↦ |empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω) a -
    susceptibilityLaplace μ a|) '' Ici 0)
  let DM : ℝ := sSup ((fun u ↦ |recoveryMartingale E.YR γ N (fun v ↦ E.iProp N v ω) u ω|) ''
    Icc 0 T)
  let B : ℝ := |E.rProp N 0 ω - r₀| + |E.sProp N 0 ω - s₀| + DG + DM
  have hDG_nn : 0 ≤ DG :=
    Real.sSup_nonneg (by rintro _ ⟨a, _, rfl⟩; exact abs_nonneg _)
  have hDM_nn : 0 ≤ DM :=
    Real.sSup_nonneg (by rintro _ ⟨u, _, rfl⟩; exact abs_nonneg _)
  have hB_nn : 0 ≤ B := by positivity
  have hpw : ∀ u ∈ Icc 0 t,
      |(r₀ - E.rProp N 0 ω) +
        (s₀ * susceptibilityLaplace μ (E.A N u ω) -
          E.sProp N 0 ω *
            empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω) (E.A N u ω)) -
        recoveryMartingale E.YR γ N (fun v ↦ E.iProp N v ω) u ω| ≤ B := by
    intro u hu
    have huT : u ∈ Icc 0 T := ⟨hu.1, hu.2.trans ht.2⟩
    have hAu_nn : 0 ≤ E.A N u ω := E.A_nonneg N hN u hu.1 ω
    have hGA_nn : 0 ≤ susceptibilityLaplace μ (E.A N u ω) := susceptibilityLaplace_nonneg μ _
    have hGA_le : susceptibilityLaplace μ (E.A N u ω) ≤ 1 :=
      susceptibilityLaplace_le_one hμ hAu_nn
    have hs0_nn : 0 ≤ E.sProp N 0 ω := E.sProp_nonneg N 0 ω
    have hs0_le : E.sProp N 0 ω ≤ 1 := E.sProp_le_one hN le_rfl ω
    have hDG_u : |empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω) (E.A N u ω) -
        susceptibilityLaplace μ (E.A N u ω)| ≤ DG :=
      le_csSup (bddAbove_empiricalThresholdSurvival_diff hμ (E.S N 0 ω) (fun j ↦ E.Q j ω))
        ⟨E.A N u ω, hAu_nn, rfl⟩
    have hDM_u : |recoveryMartingale E.YR γ N (fun v ↦ E.iProp N v ω) u ω| ≤ DM :=
      le_csSup (bddAbove_recoveryMartingale hγ E hN T ω) ⟨u, huT, rfl⟩
    have hs_term :
        |s₀ * susceptibilityLaplace μ (E.A N u ω) -
          E.sProp N 0 ω *
            empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω) (E.A N u ω)| ≤
          |E.sProp N 0 ω - s₀| + DG := by
      have hid : s₀ * susceptibilityLaplace μ (E.A N u ω) -
          E.sProp N 0 ω *
            empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω) (E.A N u ω) =
          (s₀ - E.sProp N 0 ω) * susceptibilityLaplace μ (E.A N u ω) +
            E.sProp N 0 ω * (susceptibilityLaplace μ (E.A N u ω) -
              empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω) (E.A N u ω)) := by
        ring
      rw [hid]
      calc
        |(s₀ - E.sProp N 0 ω) * susceptibilityLaplace μ (E.A N u ω) +
            E.sProp N 0 ω * (susceptibilityLaplace μ (E.A N u ω) -
              empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω) (E.A N u ω))| ≤
          |(s₀ - E.sProp N 0 ω) * susceptibilityLaplace μ (E.A N u ω)| +
            |E.sProp N 0 ω * (susceptibilityLaplace μ (E.A N u ω) -
              empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω) (E.A N u ω))| :=
          abs_add_le _ _
        _ = |E.sProp N 0 ω - s₀| * susceptibilityLaplace μ (E.A N u ω) +
              E.sProp N 0 ω * |empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω)
                (E.A N u ω) - susceptibilityLaplace μ (E.A N u ω)| := by
          rw [abs_mul, abs_mul, abs_sub_comm s₀, abs_sub_comm (susceptibilityLaplace μ _),
            abs_of_nonneg hGA_nn, abs_of_nonneg hs0_nn]
        _ ≤ |E.sProp N 0 ω - s₀| * 1 + 1 * DG :=
          add_le_add (mul_le_mul_of_nonneg_left hGA_le (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hDG_u zero_le_one |>.trans'
              (mul_le_mul_of_nonneg_right hs0_le (abs_nonneg _)))
        _ = |E.sProp N 0 ω - s₀| + DG := by ring
    calc
      |(r₀ - E.rProp N 0 ω) +
          (s₀ * susceptibilityLaplace μ (E.A N u ω) -
            E.sProp N 0 ω *
              empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω) (E.A N u ω)) -
          recoveryMartingale E.YR γ N (fun v ↦ E.iProp N v ω) u ω| ≤
        |(r₀ - E.rProp N 0 ω) +
          (s₀ * susceptibilityLaplace μ (E.A N u ω) -
            E.sProp N 0 ω *
              empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω) (E.A N u ω))| +
          |recoveryMartingale E.YR γ N (fun v ↦ E.iProp N v ω) u ω| := abs_sub _ _
      _ ≤ (|r₀ - E.rProp N 0 ω| +
            |s₀ * susceptibilityLaplace μ (E.A N u ω) -
              E.sProp N 0 ω *
                empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω) (E.A N u ω)|) +
            |recoveryMartingale E.YR γ N (fun v ↦ E.iProp N v ω) u ω| :=
        add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (|E.rProp N 0 ω - r₀| + (|E.sProp N 0 ω - s₀| + DG)) + DM := by
        rw [abs_sub_comm r₀]
        exact add_le_add (add_le_add le_rfl hs_term) hDM_u
      _ = B := by dsimp only [B]; ring
  have hint_abs := (intervalIntegrable_perturbationIntegrand hμ hτ hγ E hN ht.1 ω).abs
  change |τ * ∫ u in (0 : ℝ)..t,
      ((r₀ - E.rProp N 0 ω) +
        (s₀ * susceptibilityLaplace μ (E.A N u ω) -
          E.sProp N 0 ω *
            empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω) (E.A N u ω)) -
        recoveryMartingale E.YR γ N (fun v ↦ E.iProp N v ω) u ω)| ≤
    τ * T * B
  rw [abs_mul, abs_of_pos hτ, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hτ.le
  calc
    |∫ u in (0 : ℝ)..t,
        ((r₀ - E.rProp N 0 ω) +
          (s₀ * susceptibilityLaplace μ (E.A N u ω) -
            E.sProp N 0 ω *
              empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω) (E.A N u ω)) -
          recoveryMartingale E.YR γ N (fun v ↦ E.iProp N v ω) u ω)| ≤
      ∫ u in (0 : ℝ)..t,
        |(r₀ - E.rProp N 0 ω) +
          (s₀ * susceptibilityLaplace μ (E.A N u ω) -
            E.sProp N 0 ω *
              empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω) (E.A N u ω)) -
          recoveryMartingale E.YR γ N (fun v ↦ E.iProp N v ω) u ω| :=
      intervalIntegral.abs_integral_le_integral_abs ht.1
    _ ≤ ∫ _ in (0 : ℝ)..t, B :=
      intervalIntegral.integral_mono_ae_restrict ht.1 hint_abs
        intervalIntegrable_const
        (ae_restrict_of_forall_mem measurableSet_Icc fun u hu ↦ hpw u hu)
    _ = t * B := by simp
    _ ≤ T * B := mul_le_mul_of_nonneg_right ht.2 hB_nn

/-- Uniform-on-compact convergence in probability `sup_{0 ≤ t ≤ T} |η_N(t)| →^P 0`
(Appendix A, line 1577). -/
theorem tendstoInMeasure_pressurePerturbation_sup
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ ι₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hs₀ : 0 < s₀)
    (E : MixedSellkeEpidemic P μ τ γ s₀ ι₀ r₀) {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ P {ω | ε ≤
      sSup ((fun t ↦ |E.pressurePerturbation N t ω|) '' Icc 0 T)}) atTop (𝓝 0) := by
  let δ : ℝ := ε / (4 * τ * T)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hr_lim := (tendstoInMeasure_iff_norm.mp E.tendsto_r0) δ hδ
  have hs_lim := (tendstoInMeasure_iff_norm.mp E.tendsto_s0) δ hδ
  have hG_lim := tendstoInMeasure_empiricalThresholdSurvival_sup hμ hm1 hs₀ E hδ
  have hM_lim := tendstoInMeasure_recoveryMartingale_sup hγ E hT hδ
  have hsum_lim :
      Tendsto (fun N ↦
        P {ω | δ ≤ ‖E.rProp N 0 ω - r₀‖} +
          P {ω | δ ≤ ‖E.sProp N 0 ω - s₀‖} +
          P {ω | δ ≤ sSup ((fun a ↦ |empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω) a -
            susceptibilityLaplace μ a|) '' Ici 0)} +
          P {ω | δ ≤ sSup ((fun u ↦ |recoveryMartingale E.YR γ N (fun v ↦ E.iProp N v ω) u ω|) ''
            Icc 0 T)}) atTop (𝓝 (0 + 0 + 0 + 0)) :=
    ((hr_lim.add hs_lim).add hG_lim).add hM_lim
  rw [add_zero, add_zero, add_zero] at hsum_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hsub :
      {ω | ε ≤ sSup ((fun t ↦ |E.pressurePerturbation N t ω|) '' Icc 0 T)} ⊆
        {ω | δ ≤ ‖E.rProp N 0 ω - r₀‖} ∪
          {ω | δ ≤ ‖E.sProp N 0 ω - s₀‖} ∪
          {ω | δ ≤ sSup ((fun a ↦ |empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω) a -
            susceptibilityLaplace μ a|) '' Ici 0)} ∪
          {ω | δ ≤ sSup ((fun u ↦ |recoveryMartingale E.YR γ N (fun v ↦ E.iProp N v ω) u ω|) ''
            Icc 0 T)} := by
    intro ω hω
    simp only [mem_ofPred_eq, mem_union, Real.norm_eq_abs] at hω ⊢
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    have hsup_le : sSup ((fun t ↦ |E.pressurePerturbation N t ω|) '' Icc 0 T) ≤
        τ * T *
          (|E.rProp N 0 ω - r₀| + |E.sProp N 0 ω - s₀| +
            sSup ((fun a ↦ |empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω) a -
              susceptibilityLaplace μ a|) '' Ici 0) +
            sSup ((fun u ↦ |recoveryMartingale E.YR γ N (fun v ↦ E.iProp N v ω) u ω|) ''
              Icc 0 T)) := by
      refine csSup_le (Set.Nonempty.image _ ⟨0, mem_Icc.mpr ⟨le_rfl, hT.le⟩⟩) ?_
      rintro _ ⟨t, ht, rfl⟩
      exact abs_pressurePerturbation_le hμ hτ hγ.le E hN ht ω
    have h4δ : τ * T * (4 * δ) = ε := by
      dsimp only [δ]
      field_simp [hτ.ne', hT.ne']
    have hlt : sSup ((fun t ↦ |E.pressurePerturbation N t ω|) '' Icc 0 T) < ε := by
      calc
        sSup ((fun t ↦ |E.pressurePerturbation N t ω|) '' Icc 0 T) ≤
            τ * T *
              (|E.rProp N 0 ω - r₀| + |E.sProp N 0 ω - s₀| +
                sSup ((fun a ↦ |empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω) a -
                  susceptibilityLaplace μ a|) '' Ici 0) +
                sSup ((fun u ↦ |recoveryMartingale E.YR γ N (fun v ↦ E.iProp N v ω) u ω|) ''
                  Icc 0 T)) := hsup_le
        _ < τ * T * (δ + δ + δ + δ) := by gcongr
        _ = τ * T * (4 * δ) := by ring
        _ = ε := h4δ
    linarith
  calc
    P {ω | ε ≤ sSup ((fun t ↦ |E.pressurePerturbation N t ω|) '' Icc 0 T)} ≤
        P ({ω | δ ≤ ‖E.rProp N 0 ω - r₀‖} ∪
          {ω | δ ≤ ‖E.sProp N 0 ω - s₀‖} ∪
          {ω | δ ≤ sSup ((fun a ↦ |empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω) a -
            susceptibilityLaplace μ a|) '' Ici 0)} ∪
          {ω | δ ≤ sSup ((fun u ↦ |recoveryMartingale E.YR γ N (fun v ↦ E.iProp N v ω) u ω|) ''
            Icc 0 T)}) := measure_mono hsub
    _ ≤ P {ω | δ ≤ ‖E.rProp N 0 ω - r₀‖} +
          P {ω | δ ≤ ‖E.sProp N 0 ω - s₀‖} +
          P {ω | δ ≤ sSup ((fun a ↦ |empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω) a -
            susceptibilityLaplace μ a|) '' Ici 0)} +
          P {ω | δ ≤ sSup ((fun u ↦ |recoveryMartingale E.YR γ N (fun v ↦ E.iProp N v ω) u ω|) ''
            Icc 0 T)} :=
      (measure_union_le _ _).trans
        (add_le_add ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
          le_rfl)

/-- Integral Grönwall inequality used in Appendix A (lines 1591–1607): if `φ` and `ψ` are
continuous on `[0, T]` and satisfy `|φ(t) - ψ(t)| ≤ η + L ∫₀ᵗ |φ(u) - ψ(u)| du` on `[0, T]`
with `η ≥ 0` and `L ≥ 0`, then `|φ(t) - ψ(t)| ≤ η e^{L t} ≤ η e^{L T}` for all `t ∈ [0, T]`. -/
theorem gronwall_integral_perturbation {φ ψ : ℝ → ℝ} {T η L : ℝ}
    (hT : 0 ≤ T) (hη : 0 ≤ η) (hL : 0 ≤ L)
    (hφ : ContinuousOn φ (Icc 0 T)) (hψ : ContinuousOn ψ (Icc 0 T))
    (hineq : ∀ t ∈ Icc 0 T, |φ t - ψ t| ≤ η + L * ∫ u in (0 : ℝ)..t, |φ u - ψ u|) :
    ∀ t ∈ Icc 0 T, |φ t - ψ t| ≤ η * Real.exp (L * T) := by
  let d : ℝ → ℝ := fun u ↦ |φ u - ψ u|
  have hd_cont : ContinuousOn d (Icc 0 T) := (hφ.sub hψ).abs
  have hd_int : IntervalIntegrable d volume 0 T := hd_cont.intervalIntegrable_of_Icc hT
  let w : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, d u
  have hw_cont : ContinuousOn w (Icc 0 T) := continuousOn_primitive_of_intervalIntegrable hT hd_int
  have hw_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt w (d t) t := fun t ht ↦
    intervalIntegral.integral_hasDerivAt_right
      (intervalIntegrable_mono_sub hd_int ht.1.le ht.2.le).1
      ((hd_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hd_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))
  let z : ℝ → ℝ := fun t ↦ w t * Real.exp (-L * t)
  have hz_cont : ContinuousOn z (Icc 0 T) :=
    hw_cont.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hz_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt z ((d t - L * w t) * Real.exp (-L * t)) t := by
    intro t ht
    have hexp : HasDerivAt (fun s ↦ Real.exp (-L * s)) (Real.exp (-L * t) * (-L)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-L)).exp
    convert (hw_deriv t ht).mul hexp using 1
    ring
  intro t ht
  by_cases hL0 : L = 0
  · subst hL0
    have h0 := hineq t ht
    simpa [d] using h0
  · have hL_pos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
    have hz_int : IntervalIntegrable (fun u ↦ (d u - L * w u) * Real.exp (-L * u)) volume 0 t := by
      have hcont_dz : ContinuousOn (fun u ↦ (d u - L * w u) * Real.exp (-L * u)) (Icc 0 t) :=
        ((hd_cont.mono (Icc_subset_Icc_right ht.2)).sub
          (continuousOn_const.mul (hw_cont.mono (Icc_subset_Icc_right ht.2)))).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      exact hcont_dz.intervalIntegrable_of_Icc ht.1
    have hexp_int : IntervalIntegrable (fun u ↦ η * Real.exp (-L * u)) volume 0 t :=
      (continuousOn_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
        |>.intervalIntegrable_of_Icc ht.1
    have hftc_z := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hz_cont.mono (Icc_subset_Icc_right ht.2))
      (fun u hu ↦ hz_deriv u ⟨hu.1, hu.2.trans_le ht.2⟩) hz_int
    have hmono_z : ∫ u in (0 : ℝ)..t, (d u - L * w u) * Real.exp (-L * u) ≤
        ∫ u in (0 : ℝ)..t, η * Real.exp (-L * u) := by
      refine intervalIntegral.integral_mono_on ht.1 hz_int hexp_int fun u hu ↦ ?_
      have hdu := hineq u ⟨hu.1, hu.2.trans ht.2⟩
      exact mul_le_mul_of_nonneg_right (by dsimp only [d, w] at hdu ⊢; linarith)
        (Real.exp_nonneg _)
    have hexp_prim : ∀ u ∈ Ioo 0 t,
        HasDerivAt (fun s ↦ -(η / L) * Real.exp (-L * s)) (η * Real.exp (-L * u)) u := by
      intro u _
      have hexp : HasDerivAt (fun s ↦ Real.exp (-L * s)) (Real.exp (-L * u) * (-L)) u := by
        simpa using ((hasDerivAt_id u).const_mul (-L)).exp
      convert hexp.const_mul (-(η / L)) using 1
      field_simp [hL_pos.ne']
    have hftc_exp := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (continuousOn_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
      hexp_prim hexp_int
    have hz0 : z 0 = 0 := by simp [z, w]
    rw [hz0, sub_zero] at hftc_z
    simp only [Pi.mul_apply, Function.comp_apply, id_eq, mul_zero, Real.exp_zero,
      mul_one] at hftc_exp
    have hzt_le : w t * Real.exp (-L * t) ≤ -(η / L) * Real.exp (-L * t) - -(η / L) := by
      have h1 : z t ≤ ∫ u in (0 : ℝ)..t, η * Real.exp (-L * u) := hftc_z.symm.trans_le hmono_z
      exact h1.trans_eq hftc_exp
    have hmul_exp := mul_le_mul_of_nonneg_right hzt_le (Real.exp_nonneg (L * t))
    have hexp_cancel : Real.exp (-L * t) * Real.exp (L * t) = 1 := by
      rw [← Real.exp_add]
      ring_nf
      exact Real.exp_zero
    have hw_le : w t ≤ (η / L) * (Real.exp (L * t) - 1) := by
      calc
        w t = w t * (Real.exp (-L * t) * Real.exp (L * t)) := by rw [hexp_cancel, mul_one]
        _ = (w t * Real.exp (-L * t)) * Real.exp (L * t) := by ring
        _ ≤ (-(η / L) * Real.exp (-L * t) - -(η / L)) * Real.exp (L * t) := hmul_exp
        _ = -(η / L) * (Real.exp (-L * t) * Real.exp (L * t)) + (η / L) * Real.exp (L * t) := by
          ring
        _ = (η / L) * (Real.exp (L * t) - 1) := by
          rw [hexp_cancel]
          ring
    have hLw_le : L * w t ≤ η * (Real.exp (L * t) - 1) := by
      calc
        L * w t ≤ L * ((η / L) * (Real.exp (L * t) - 1)) :=
          mul_le_mul_of_nonneg_left hw_le hL
        _ = η * (Real.exp (L * t) - 1) := by
          field_simp [hL_pos.ne']
    have hdt_le : d t ≤ η * Real.exp (L * t) := by
      have h1 := hineq t ht
      dsimp only [d, w] at h1 ⊢
      linarith
    have hexp_mono : Real.exp (L * t) ≤ Real.exp (L * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hL)
    exact hdt_le.trans (mul_le_mul_of_nonneg_left hexp_mono hη)

end Papers.arxiv_2608_22122
