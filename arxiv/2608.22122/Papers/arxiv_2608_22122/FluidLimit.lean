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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2608_22122.PerturbedIntegralGronwall

/-!
# General Mixed-Sellke Fluid Limit Theorem

This module proves Theorem 1 (`thm:1`) of Izyumtseva, KhudaBukhsh, Gomes, and Rempala
(`arXiv:2608.22122`): uniform-on-compact convergence in probability of
`(s_N(t), ι_N(t), r_N(t), A_N(t))` to the deterministic trajectory `(s(t), ι(t), r(t), A(t))` on
`[0, T]` for every finite `T > 0`, both componentwise and jointly in both the product sup-norm
on `ℝ × ℝ × ℝ × ℝ` and the Euclidean `L²`-norm on `EuclideanSpace ℝ (Fin 4)`.

## Main declarations

- `Papers.«arxiv-2608.22122».tendsto_detPressure_fluidLimit`:
  `sup_{0 ≤ t ≤ T} |A_N(t) - A(t)| →^P 0`.
- `Papers.«arxiv-2608.22122».tendsto_detSusceptible_fluidLimit`:
  `sup_{0 ≤ t ≤ T} |s_N(t) - s(t)| →^P 0`.
- `Papers.«arxiv-2608.22122».tendsto_detRemoved_fluidLimit`:
  `sup_{0 ≤ t ≤ T} |r_N(t) - r(t)| →^P 0`.
- `Papers.«arxiv-2608.22122».tendsto_detInfectious_fluidLimit`:
  `sup_{0 ≤ t ≤ T} |ι_N(t) - ι(t)| →^P 0`.
- `Papers.«arxiv-2608.22122».tendsto_mixedSellke_fluidLimit`:
  Theorem 1 (`thm:1`) on `ℝ × ℝ × ℝ × ℝ`.
- `Papers.«arxiv-2608.22122».tendsto_mixedSellke_fluidLimit_euclidean`:
  Theorem 1 (`thm:1`) in the Euclidean norm on `EuclideanSpace ℝ (Fin 4)`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2608_22122

/-- Uniform-on-compact convergence in probability of the cumulative infection pressure:
`sup_{0 ≤ t ≤ T} |A_N(t) - A(t)| →^P 0` as `N → ∞` (Appendix A, line 1604). -/
theorem tendsto_detPressure_fluidLimit
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ ι₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hs₀ : 0 < s₀) (hinit : s₀ + r₀ ≤ 1)
    (E : MixedSellkeEpidemic P μ τ γ s₀ ι₀ r₀) {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ P {ω | ε ≤
      sSup ((fun t ↦ |E.A N t ω - detPressure μ τ γ s₀ r₀ t|) '' Icc 0 T)}) atTop (𝓝 0) := by
  let L : ℝ := τ * s₀ * (∫ x, x ∂μ) + γ
  have hL_nn : 0 ≤ L := by
    have := integral_id_nonneg hμ
    positivity
  have hexp_pos : 0 < Real.exp (L * T) := Real.exp_pos _
  let δ : ℝ := ε / Real.exp (L * T)
  have hδ : 0 < δ := div_pos hε hexp_pos
  have hη_lim := tendstoInMeasure_pressurePerturbation_sup hμ hm1 hτ hγ hs₀ E hT hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hη_lim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  refine measure_mono fun ω hω ↦ ?_
  simp only [mem_ofPred_eq] at hω ⊢
  let η : ℝ := sSup ((fun t ↦ |E.pressurePerturbation N t ω|) '' Icc 0 T)
  have hη_nn : 0 ≤ η := Real.sSup_nonneg (by rintro _ ⟨t, _, rfl⟩; exact abs_nonneg _)
  have hbdd_η : BddAbove ((fun t ↦ |E.pressurePerturbation N t ω|) '' Icc 0 T) := by
    refine ⟨τ * T *
      (|E.rProp N 0 ω - r₀| + |E.sProp N 0 ω - s₀| +
        sSup ((fun a ↦ |empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω) a -
          susceptibilityLaplace μ a|) '' Ici 0) +
        sSup ((fun u ↦ |recoveryMartingale E.YR γ N (fun v ↦ E.iProp N v ω) u ω|) ''
          Icc 0 T)), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact abs_pressurePerturbation_le hμ hτ hγ.le E hN ht ω
  have hcont_AN := continuousOn_A_Icc E hN hT.le ω
  have hcont_A : ContinuousOn (detPressure μ τ γ s₀ r₀) (Icc 0 T) :=
    (continuousOn_detPressure hμ hm1 hτ.le hγ.le hs₀.le).mono Icc_subset_Ici_self
  have hgron : ∀ t ∈ Icc 0 T, |E.A N t ω - detPressure μ τ γ s₀ r₀ t| ≤ η * Real.exp (L * T) := by
    refine gronwall_integral_perturbation hT.le hη_nn hL_nn hcont_AN hcont_A fun t ht ↦ ?_
    have hAN_eq := pressure_eq_integral_add_perturbation hμ hτ hγ.le E hN ht.1 ω
    have hA_eq := detPressure_eq_integral hμ hm1 hτ.le hγ.le hs₀.le hinit ht.1
    have hcont_diff1 : ContinuousOn
        (fun u ↦ τ * (1 - r₀ - s₀ * susceptibilityLaplace μ (E.A N u ω)) - γ * E.A N u ω)
        (Icc 0 t) := by
      have hG1 : ContinuousOn (fun u ↦ susceptibilityLaplace μ (E.A N u ω)) (Icc 0 t) :=
        (continuousOn_susceptibilityLaplace hμ hm1).comp
          (hcont_AN.mono (Icc_subset_Icc_right ht.2)) (fun u hu ↦ E.A_nonneg N hN u hu.1 ω)
      exact (continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul hG1))).sub
        (continuousOn_const.mul (hcont_AN.mono (Icc_subset_Icc_right ht.2)))
    have hcont_diff2 : ContinuousOn
        (fun u ↦ τ * (1 - r₀ - s₀ * susceptibilityLaplace μ (detPressure μ τ γ s₀ r₀ u)) -
          γ * detPressure μ τ γ s₀ r₀ u) (Icc 0 t) := by
      have hG2 : ContinuousOn (fun u ↦ susceptibilityLaplace μ (detPressure μ τ γ s₀ r₀ u))
          (Icc 0 t) :=
        (continuousOn_susceptibilityLaplace hμ hm1).comp
          (hcont_A.mono (Icc_subset_Icc_right ht.2))
          (fun u hu ↦ detPressure_nonneg hμ hm1 hτ.le hγ.le hs₀.le hinit hu.1)
      exact (continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul hG2))).sub
        (continuousOn_const.mul (hcont_A.mono (Icc_subset_Icc_right ht.2)))
    have hdiff : E.A N t ω - detPressure μ τ γ s₀ r₀ t =
        E.pressurePerturbation N t ω +
          ∫ u in (0 : ℝ)..t,
            ((τ * (1 - r₀ - s₀ * susceptibilityLaplace μ (E.A N u ω)) - γ * E.A N u ω) -
              (τ * (1 - r₀ - s₀ * susceptibilityLaplace μ (detPressure μ τ γ s₀ r₀ u)) -
                γ * detPressure μ τ γ s₀ r₀ u)) := by
      rw [hAN_eq, hA_eq]
      have hint1 : IntervalIntegrable
          (fun u ↦ τ * (1 - r₀ - s₀ * susceptibilityLaplace μ (E.A N u ω)) - γ * E.A N u ω)
          volume 0 t :=
        hcont_diff1.intervalIntegrable_of_Icc ht.1
      have hint2 : IntervalIntegrable
          (fun u ↦ τ * (1 - r₀ - s₀ * susceptibilityLaplace μ (detPressure μ τ γ s₀ r₀ u)) -
            γ * detPressure μ τ γ s₀ r₀ u)
          volume 0 t :=
        hcont_diff2.intervalIntegrable_of_Icc ht.1
      have hsub := intervalIntegral.integral_sub hint1 hint2
      linarith
    have hlip_F : ∀ u ∈ Icc 0 t,
        |(τ * (1 - r₀ - s₀ * susceptibilityLaplace μ (E.A N u ω)) - γ * E.A N u ω) -
          (τ * (1 - r₀ - s₀ * susceptibilityLaplace μ (detPressure μ τ γ s₀ r₀ u)) -
            γ * detPressure μ τ γ s₀ r₀ u)| ≤
          L * |E.A N u ω - detPressure μ τ γ s₀ r₀ u| := by
      intro u hu
      have hG_lip := abs_susceptibilityLaplace_sub_le hμ hm1
        (E.A_nonneg N hN u hu.1 ω) (detPressure_nonneg hμ hm1 hτ.le hγ.le hs₀.le hinit hu.1)
      have hid : (τ * (1 - r₀ - s₀ * susceptibilityLaplace μ (E.A N u ω)) - γ * E.A N u ω) -
          (τ * (1 - r₀ - s₀ * susceptibilityLaplace μ (detPressure μ τ γ s₀ r₀ u)) -
            γ * detPressure μ τ γ s₀ r₀ u) =
          -(τ * s₀ * (susceptibilityLaplace μ (E.A N u ω) -
            susceptibilityLaplace μ (detPressure μ τ γ s₀ r₀ u))) -
            γ * (E.A N u ω - detPressure μ τ γ s₀ r₀ u) := by ring
      rw [hid]
      calc
        |-(τ * s₀ * (susceptibilityLaplace μ (E.A N u ω) -
              susceptibilityLaplace μ (detPressure μ τ γ s₀ r₀ u))) -
            γ * (E.A N u ω - detPressure μ τ γ s₀ r₀ u)| ≤
          |-(τ * s₀ * (susceptibilityLaplace μ (E.A N u ω) -
              susceptibilityLaplace μ (detPressure μ τ γ s₀ r₀ u)))| +
            |γ * (E.A N u ω - detPressure μ τ γ s₀ r₀ u)| := abs_sub _ _
        _ = τ * s₀ * |susceptibilityLaplace μ (E.A N u ω) -
              susceptibilityLaplace μ (detPressure μ τ γ s₀ r₀ u)| +
            γ * |E.A N u ω - detPressure μ τ γ s₀ r₀ u| := by
          rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos hτ, abs_of_pos hs₀, abs_of_pos hγ]
        _ ≤ τ * s₀ * ((∫ x, x ∂μ) * |E.A N u ω - detPressure μ τ γ s₀ r₀ u|) +
              γ * |E.A N u ω - detPressure μ τ γ s₀ r₀ u| := by gcongr
        _ = L * |E.A N u ω - detPressure μ τ γ s₀ r₀ u| := by dsimp only [L]; ring
    have hint_diff : IntervalIntegrable
        (fun u ↦ (τ * (1 - r₀ - s₀ * susceptibilityLaplace μ (E.A N u ω)) - γ * E.A N u ω) -
          (τ * (1 - r₀ - s₀ * susceptibilityLaplace μ (detPressure μ τ γ s₀ r₀ u)) -
            γ * detPressure μ τ γ s₀ r₀ u)) volume 0 t :=
      (hcont_diff1.sub hcont_diff2).intervalIntegrable_of_Icc ht.1
    have hint_abs_L : IntervalIntegrable
        (fun u ↦ L * |E.A N u ω - detPressure μ τ γ s₀ r₀ u|) volume 0 t :=
      (continuousOn_const.mul ((hcont_AN.mono (Icc_subset_Icc_right ht.2)).sub
        (hcont_A.mono (Icc_subset_Icc_right ht.2))).abs).intervalIntegrable_of_Icc ht.1
    rw [hdiff]
    calc
      |E.pressurePerturbation N t ω +
          ∫ u in (0 : ℝ)..t,
            ((τ * (1 - r₀ - s₀ * susceptibilityLaplace μ (E.A N u ω)) - γ * E.A N u ω) -
              (τ * (1 - r₀ - s₀ * susceptibilityLaplace μ (detPressure μ τ γ s₀ r₀ u)) -
                γ * detPressure μ τ γ s₀ r₀ u))| ≤
        |E.pressurePerturbation N t ω| +
          |∫ u in (0 : ℝ)..t,
            ((τ * (1 - r₀ - s₀ * susceptibilityLaplace μ (E.A N u ω)) - γ * E.A N u ω) -
              (τ * (1 - r₀ - s₀ * susceptibilityLaplace μ (detPressure μ τ γ s₀ r₀ u)) -
                γ * detPressure μ τ γ s₀ r₀ u))| := abs_add_le _ _
      _ ≤ η + ∫ u in (0 : ℝ)..t,
            |(τ * (1 - r₀ - s₀ * susceptibilityLaplace μ (E.A N u ω)) - γ * E.A N u ω) -
              (τ * (1 - r₀ - s₀ * susceptibilityLaplace μ (detPressure μ τ γ s₀ r₀ u)) -
                γ * detPressure μ τ γ s₀ r₀ u)| :=
        add_le_add (le_csSup hbdd_η ⟨t, ht, rfl⟩)
          (intervalIntegral.abs_integral_le_integral_abs ht.1)
      _ ≤ η + ∫ u in (0 : ℝ)..t, L * |E.A N u ω - detPressure μ τ γ s₀ r₀ u| :=
        add_le_add le_rfl
          (intervalIntegral.integral_mono_ae_restrict ht.1 hint_diff.abs hint_abs_L
            (ae_restrict_of_forall_mem measurableSet_Icc fun u hu ↦ hlip_F u hu))
      _ = η + L * ∫ u in (0 : ℝ)..t, |E.A N u ω - detPressure μ τ γ s₀ r₀ u| := by
        rw [intervalIntegral.integral_const_mul]
  have hsup_le : sSup ((fun t ↦ |E.A N t ω - detPressure μ τ γ s₀ r₀ t|) '' Icc 0 T) ≤
      η * Real.exp (L * T) := by
    refine csSup_le (Set.Nonempty.image _ ⟨0, mem_Icc.mpr ⟨le_rfl, hT.le⟩⟩) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hgron t ht
  have hε_le := hω.trans hsup_le
  rwa [div_le_iff₀ hexp_pos]

private lemma bddAbove_pressure_diff
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ ι₀ r₀ : ℝ} (hτ : 0 ≤ τ) (hγ : 0 ≤ γ) (hs₀ : 0 ≤ s₀)
    (E : MixedSellkeEpidemic P μ τ γ s₀ ι₀ r₀)
    {N : ℕ} (hN : 1 ≤ N) {T : ℝ} (hT : 0 ≤ T) (ω : Ω) :
    BddAbove ((fun t ↦ |E.A N t ω - detPressure μ τ γ s₀ r₀ t|) '' Icc 0 T) := by
  have hcont_AN := continuousOn_A_Icc E hN hT ω
  have hcont_A : ContinuousOn (detPressure μ τ γ s₀ r₀) (Icc 0 T) :=
    (continuousOn_detPressure hμ hm1 hτ hγ hs₀).mono Icc_subset_Ici_self
  exact (isCompact_Icc.image_of_continuousOn (hcont_AN.sub hcont_A).abs).bddAbove

private lemma bddAbove_susceptible_diff
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ ι₀ r₀ : ℝ} (hτ : 0 ≤ τ) (hγ : 0 ≤ γ) (hs₀ : 0 < s₀) (hinit : s₀ + r₀ ≤ 1)
    (E : MixedSellkeEpidemic P μ τ γ s₀ ι₀ r₀)
    {N : ℕ} (hN : 1 ≤ N) {T : ℝ} (ω : Ω) :
    BddAbove ((fun t ↦ |E.sProp N t ω - detSusceptible μ τ γ s₀ r₀ t|) '' Icc 0 T) := by
  refine ⟨1 + s₀, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  dsimp only
  have := E.sProp_nonneg N t ω
  have := E.sProp_le_one hN ht.1 ω
  have := (detSusceptible_pos_and_le hμ hm1 hτ hγ hs₀ hinit ht.1).1
  have := (detSusceptible_pos_and_le hμ hm1 hτ hγ hs₀ hinit ht.1).2
  rw [abs_le]
  constructor <;> linarith

private lemma bddAbove_removed_diff
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ ι₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hs₀ : 0 ≤ s₀)
    (E : MixedSellkeEpidemic P μ τ γ s₀ ι₀ r₀)
    {N : ℕ} (hN : 1 ≤ N) {T : ℝ} (hT : 0 ≤ T) (ω : Ω) :
    BddAbove ((fun t ↦ |E.rProp N t ω - detRemoved μ τ γ s₀ r₀ t|) '' Icc 0 T) := by
  obtain ⟨M, hM⟩ := bddAbove_pressure_diff hμ hm1 hτ.le hγ.le hs₀ E hN hT ω
  refine ⟨|E.rProp N 0 ω - r₀| + (γ / τ) * M +
    sSup ((fun u ↦ |recoveryMartingale E.YR γ N (fun v ↦ E.iProp N v ω) u ω|) '' Icc 0 T), ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  dsimp only
  rw [E.rProp_eq_add_recoveryMartingale hN hτ ht.1 ω, detRemoved_def]
  have hMt_le := le_csSup (bddAbove_recoveryMartingale hγ.le E hN T ω) ⟨t, ht, rfl⟩
  have hAt_le := hM ⟨t, ht, rfl⟩
  have hid : E.rProp N 0 ω + (γ / τ) * E.A N t ω +
      recoveryMartingale E.YR γ N (fun v ↦ E.iProp N v ω) t ω -
      (r₀ + (γ / τ) * detPressure μ τ γ s₀ r₀ t) =
      (E.rProp N 0 ω - r₀) +
        (γ / τ) * (E.A N t ω - detPressure μ τ γ s₀ r₀ t) +
        recoveryMartingale E.YR γ N (fun v ↦ E.iProp N v ω) t ω := by ring
  rw [hid]
  calc
    |(E.rProp N 0 ω - r₀) +
        (γ / τ) * (E.A N t ω - detPressure μ τ γ s₀ r₀ t) +
        recoveryMartingale E.YR γ N (fun v ↦ E.iProp N v ω) t ω| ≤
      |(E.rProp N 0 ω - r₀) + (γ / τ) * (E.A N t ω - detPressure μ τ γ s₀ r₀ t)| +
        |recoveryMartingale E.YR γ N (fun v ↦ E.iProp N v ω) t ω| := abs_add_le _ _
    _ ≤ (|E.rProp N 0 ω - r₀| + |(γ / τ) * (E.A N t ω - detPressure μ τ γ s₀ r₀ t)|) +
          |recoveryMartingale E.YR γ N (fun v ↦ E.iProp N v ω) t ω| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ = |E.rProp N 0 ω - r₀| +
          (γ / τ) * |E.A N t ω - detPressure μ τ γ s₀ r₀ t| +
          |recoveryMartingale E.YR γ N (fun v ↦ E.iProp N v ω) t ω| := by
      rw [abs_mul, abs_of_pos (div_pos hγ hτ)]
    _ ≤ _ := add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hAt_le (by positivity)))
      hMt_le

private lemma bddAbove_infectious_diff
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ ι₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hs₀ : 0 < s₀) (hinit : s₀ + r₀ ≤ 1)
    (E : MixedSellkeEpidemic P μ τ γ s₀ ι₀ r₀)
    {N : ℕ} (hN : 1 ≤ N) {T : ℝ} (ω : Ω) :
    BddAbove ((fun t ↦ |E.iProp N t ω - detInfectious μ τ γ s₀ r₀ t|) '' Icc 0 T) := by
  refine ⟨2 + s₀ + |r₀| + (γ / τ) * (τ * (1 - r₀) / γ), ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  dsimp only
  have := E.iProp_nonneg N t ω
  have := E.iProp_le_one hN ht.1 ω
  have := (detSusceptible_pos_and_le hμ hm1 hτ.le hγ.le hs₀ hinit ht.1).1
  have := (detSusceptible_pos_and_le hμ hm1 hτ.le hγ.le hs₀ hinit ht.1).2
  have := detPressure_nonneg hμ hm1 hτ.le hγ.le hs₀.le hinit ht.1
  have := detPressure_le hμ hm1 hτ.le hγ hs₀.le (show r₀ ≤ 1 by linarith) ht.1
  have hr_lo : -|r₀| ≤ detRemoved μ τ γ s₀ r₀ t := by
    rw [detRemoved_def]
    have := neg_abs_le r₀
    have : 0 ≤ (γ / τ) * detPressure μ τ γ s₀ r₀ t := by positivity
    linarith
  have hr_hi : detRemoved μ τ γ s₀ r₀ t ≤ |r₀| + (γ / τ) * (τ * (1 - r₀) / γ) := by
    rw [detRemoved_def]
    have := le_abs_self r₀
    gcongr
  have hnonneg_bound : 0 ≤ (γ / τ) * (τ * (1 - r₀) / γ) := by
    have hr₀ : r₀ ≤ 1 := by linarith
    positivity
  rw [detInfectious_def, abs_le]
  constructor <;> linarith

/-- Uniform-on-compact convergence in probability of the susceptible proportion:
`sup_{0 ≤ t ≤ T} |s_N(t) - s(t)| →^P 0` as `N → ∞` (Appendix A, line 1610). -/
theorem tendsto_detSusceptible_fluidLimit
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ ι₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hs₀ : 0 < s₀) (hinit : s₀ + r₀ ≤ 1)
    (E : MixedSellkeEpidemic P μ τ γ s₀ ι₀ r₀) {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ P {ω | ε ≤
      sSup ((fun t ↦ |E.sProp N t ω - detSusceptible μ τ γ s₀ r₀ t|) '' Icc 0 T)})
      atTop (𝓝 0) := by
  let m₁ : ℝ := ∫ x, x ∂μ
  have hm₁_nn : 0 ≤ m₁ := integral_id_nonneg hμ
  let C : ℝ := s₀ * m₁ + 1
  have hC_pos : 0 < C := by positivity
  let δ : ℝ := ε / (3 * C)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hs0_lim := (tendstoInMeasure_iff_norm.mp E.tendsto_s0) δ hδ
  have hG_lim := tendstoInMeasure_empiricalThresholdSurvival_sup hμ hm1 hs₀ E hδ
  have hA_lim := tendsto_detPressure_fluidLimit hμ hm1 hτ hγ hs₀ hinit E hT hδ
  have hsum_lim :
      Tendsto (fun N ↦
        P {ω | δ ≤ ‖E.sProp N 0 ω - s₀‖} +
          P {ω | δ ≤ sSup ((fun a ↦
            |empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω) a -
              susceptibilityLaplace μ a|) '' Ici 0)} +
          P {ω | δ ≤ sSup ((fun t ↦ |E.A N t ω - detPressure μ τ γ s₀ r₀ t|) '' Icc 0 T)})
        atTop (𝓝 (0 + 0 + 0)) :=
    (hs0_lim.add hG_lim).add hA_lim
  rw [add_zero, add_zero] at hsum_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  refine (measure_mono ?_).trans
    ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
  intro ω hω
  simp only [mem_ofPred_eq, mem_union, Real.norm_eq_abs] at hω ⊢
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨⟨h1, h2⟩, h3⟩
  have hbdd_A := bddAbove_pressure_diff hμ hm1 hτ.le hγ.le hs₀.le E hN hT.le ω
  have hsup_le : sSup ((fun t ↦ |E.sProp N t ω - detSusceptible μ τ γ s₀ r₀ t|) '' Icc 0 T) ≤
      |E.sProp N 0 ω - s₀| +
        sSup ((fun a ↦ |empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω) a -
          susceptibilityLaplace μ a|) '' Ici 0) +
        s₀ * m₁ * sSup ((fun t ↦ |E.A N t ω - detPressure μ τ γ s₀ r₀ t|) '' Icc 0 T) := by
    refine csSup_le (Set.Nonempty.image _ ⟨0, mem_Icc.mpr ⟨le_rfl, hT.le⟩⟩) ?_
    rintro _ ⟨t, ht, rfl⟩
    dsimp only
    rw [E.sProp_eq_mul_empiricalThresholdSurvival hN ht.1 ω, detSusceptible_def]
    have hAu_nn := E.A_nonneg N hN t ht.1 ω
    have hAt_nn := detPressure_nonneg hμ hm1 hτ.le hγ.le hs₀.le hinit ht.1
    have hGA_nn := susceptibilityLaplace_nonneg μ (E.A N t ω)
    have hGA_le := susceptibilityLaplace_le_one hμ hAu_nn
    have hs0_nn := E.sProp_nonneg N 0 ω
    have hs0_le := E.sProp_le_one hN le_rfl ω
    have hDG_t : |empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω) (E.A N t ω) -
        susceptibilityLaplace μ (E.A N t ω)| ≤
        sSup ((fun a ↦ |empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω) a -
          susceptibilityLaplace μ a|) '' Ici 0) :=
      le_csSup (bddAbove_empiricalThresholdSurvival_diff hμ (E.S N 0 ω) (fun j ↦ E.Q j ω))
        ⟨E.A N t ω, hAu_nn, rfl⟩
    have hG_lip : |susceptibilityLaplace μ (E.A N t ω) -
        susceptibilityLaplace μ (detPressure μ τ γ s₀ r₀ t)| ≤
        m₁ * sSup ((fun u ↦ |E.A N u ω - detPressure μ τ γ s₀ r₀ u|) '' Icc 0 T) :=
      (abs_susceptibilityLaplace_sub_le hμ hm1 hAu_nn hAt_nn).trans
        (mul_le_mul_of_nonneg_left (le_csSup hbdd_A ⟨t, ht, rfl⟩) hm₁_nn)
    have hid : E.sProp N 0 ω *
        empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω) (E.A N t ω) -
        s₀ * susceptibilityLaplace μ (detPressure μ τ γ s₀ r₀ t) =
        (E.sProp N 0 ω - s₀) * susceptibilityLaplace μ (E.A N t ω) +
          E.sProp N 0 ω * (empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω) (E.A N t ω) -
            susceptibilityLaplace μ (E.A N t ω)) +
          s₀ * (susceptibilityLaplace μ (E.A N t ω) -
            susceptibilityLaplace μ (detPressure μ τ γ s₀ r₀ t)) := by ring
    rw [hid]
    calc
      |(E.sProp N 0 ω - s₀) * susceptibilityLaplace μ (E.A N t ω) +
          E.sProp N 0 ω * (empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω) (E.A N t ω) -
            susceptibilityLaplace μ (E.A N t ω)) +
          s₀ * (susceptibilityLaplace μ (E.A N t ω) -
            susceptibilityLaplace μ (detPressure μ τ γ s₀ r₀ t))| ≤
        |(E.sProp N 0 ω - s₀) * susceptibilityLaplace μ (E.A N t ω) +
          E.sProp N 0 ω * (empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω) (E.A N t ω) -
            susceptibilityLaplace μ (E.A N t ω))| +
          |s₀ * (susceptibilityLaplace μ (E.A N t ω) -
            susceptibilityLaplace μ (detPressure μ τ γ s₀ r₀ t))| := abs_add_le _ _
      _ ≤ (|(E.sProp N 0 ω - s₀) * susceptibilityLaplace μ (E.A N t ω)| +
            |E.sProp N 0 ω * (empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω)
              (E.A N t ω) - susceptibilityLaplace μ (E.A N t ω))|) +
            |s₀ * (susceptibilityLaplace μ (E.A N t ω) -
              susceptibilityLaplace μ (detPressure μ τ γ s₀ r₀ t))| :=
        add_le_add (abs_add_le _ _) le_rfl
      _ = |E.sProp N 0 ω - s₀| * susceptibilityLaplace μ (E.A N t ω) +
            E.sProp N 0 ω * |empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω)
              (E.A N t ω) - susceptibilityLaplace μ (E.A N t ω)| +
            s₀ * |susceptibilityLaplace μ (E.A N t ω) -
              susceptibilityLaplace μ (detPressure μ τ γ s₀ r₀ t)| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hGA_nn, abs_of_nonneg hs0_nn, abs_of_pos hs₀]
      _ ≤ |E.sProp N 0 ω - s₀| * 1 + 1 *
            sSup ((fun a ↦ |empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω) a -
              susceptibilityLaplace μ a|) '' Ici 0) +
            s₀ * (m₁ * sSup ((fun u ↦ |E.A N u ω - detPressure μ τ γ s₀ r₀ u|) '' Icc 0 T)) :=
        add_le_add
          (add_le_add (mul_le_mul_of_nonneg_left hGA_le (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hDG_t zero_le_one |>.trans'
              (mul_le_mul_of_nonneg_right hs0_le (abs_nonneg _))))
          (mul_le_mul_of_nonneg_left hG_lip hs₀.le)
      _ = _ := by ring
  have hlt : sSup ((fun t ↦ |E.sProp N t ω - detSusceptible μ τ γ s₀ r₀ t|) '' Icc 0 T) < ε := by
    have hs₀m₁ : s₀ * m₁ ≤ C := by dsimp only [C]; linarith
    have hA_nn : 0 ≤ sSup ((fun t ↦ |E.A N t ω - detPressure μ τ γ s₀ r₀ t|) '' Icc 0 T) :=
      Real.sSup_nonneg (by rintro _ ⟨t, _, rfl⟩; exact abs_nonneg _)
    calc
      sSup ((fun t ↦ |E.sProp N t ω - detSusceptible μ τ γ s₀ r₀ t|) '' Icc 0 T) ≤
          |E.sProp N 0 ω - s₀| +
            sSup ((fun a ↦ |empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω) a -
              susceptibilityLaplace μ a|) '' Ici 0) +
            s₀ * m₁ * sSup ((fun t ↦ |E.A N t ω - detPressure μ τ γ s₀ r₀ t|) '' Icc 0 T) :=
        hsup_le
      _ < C * δ + C * δ + C * δ := by
        have hC1 : (1 : ℝ) ≤ C := by dsimp only [C]; nlinarith
        have h1' : |E.sProp N 0 ω - s₀| < C * δ := by nlinarith
        have h2' : sSup ((fun a ↦ |empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω) a -
            susceptibilityLaplace μ a|) '' Ici 0) < C * δ := by nlinarith
        have h3' : s₀ * m₁ *
            sSup ((fun t ↦ |E.A N t ω - detPressure μ τ γ s₀ r₀ t|) '' Icc 0 T) < C * δ := by
          calc
            s₀ * m₁ * sSup ((fun t ↦ |E.A N t ω - detPressure μ τ γ s₀ r₀ t|) '' Icc 0 T) ≤
                C * sSup ((fun t ↦ |E.A N t ω - detPressure μ τ γ s₀ r₀ t|) '' Icc 0 T) :=
              mul_le_mul_of_nonneg_right hs₀m₁ hA_nn
            _ < C * δ := mul_lt_mul_of_pos_left h3 hC_pos
        linarith
      _ = 3 * C * δ := by ring
      _ = ε := by dsimp only [δ]; field_simp [hC_pos.ne']
  linarith

/-- Uniform-on-compact convergence in probability of the removed proportion:
`sup_{0 ≤ t ≤ T} |r_N(t) - r(t)| →^P 0` as `N → ∞` (Appendix A, line 1615). -/
theorem tendsto_detRemoved_fluidLimit
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ ι₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hs₀ : 0 < s₀) (hinit : s₀ + r₀ ≤ 1)
    (E : MixedSellkeEpidemic P μ τ γ s₀ ι₀ r₀) {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ P {ω | ε ≤
      sSup ((fun t ↦ |E.rProp N t ω - detRemoved μ τ γ s₀ r₀ t|) '' Icc 0 T)})
      atTop (𝓝 0) := by
  let C : ℝ := γ / τ + 1
  have hC_pos : 0 < C := by positivity
  let δ : ℝ := ε / (3 * C)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hr0_lim := (tendstoInMeasure_iff_norm.mp E.tendsto_r0) δ hδ
  have hA_lim := tendsto_detPressure_fluidLimit hμ hm1 hτ hγ hs₀ hinit E hT hδ
  have hM_lim := tendstoInMeasure_recoveryMartingale_sup hγ E hT hδ
  have hsum_lim :
      Tendsto (fun N ↦
        P {ω | δ ≤ ‖E.rProp N 0 ω - r₀‖} +
          P {ω | δ ≤ sSup ((fun t ↦ |E.A N t ω - detPressure μ τ γ s₀ r₀ t|) '' Icc 0 T)} +
          P {ω | δ ≤ sSup ((fun u ↦ |recoveryMartingale E.YR γ N (fun v ↦ E.iProp N v ω) u ω|) ''
            Icc 0 T)}) atTop (𝓝 (0 + 0 + 0)) :=
    (hr0_lim.add hA_lim).add hM_lim
  rw [add_zero, add_zero] at hsum_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  refine (measure_mono ?_).trans
    ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
  intro ω hω
  simp only [mem_ofPred_eq, mem_union, Real.norm_eq_abs] at hω ⊢
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨⟨h1, h2⟩, h3⟩
  have hbdd_A := bddAbove_pressure_diff hμ hm1 hτ.le hγ.le hs₀.le E hN hT.le ω
  have hsup_le : sSup ((fun t ↦ |E.rProp N t ω - detRemoved μ τ γ s₀ r₀ t|) '' Icc 0 T) ≤
      |E.rProp N 0 ω - r₀| +
        (γ / τ) * sSup ((fun t ↦ |E.A N t ω - detPressure μ τ γ s₀ r₀ t|) '' Icc 0 T) +
        sSup ((fun u ↦ |recoveryMartingale E.YR γ N (fun v ↦ E.iProp N v ω) u ω|) '' Icc 0 T) := by
    refine csSup_le (Set.Nonempty.image _ ⟨0, mem_Icc.mpr ⟨le_rfl, hT.le⟩⟩) ?_
    rintro _ ⟨t, ht, rfl⟩
    dsimp only
    rw [E.rProp_eq_add_recoveryMartingale hN hτ ht.1 ω, detRemoved_def]
    have hAt_le := le_csSup hbdd_A ⟨t, ht, rfl⟩
    have hMt_le := le_csSup (bddAbove_recoveryMartingale hγ.le E hN T ω) ⟨t, ht, rfl⟩
    have hid : E.rProp N 0 ω + (γ / τ) * E.A N t ω +
        recoveryMartingale E.YR γ N (fun v ↦ E.iProp N v ω) t ω -
        (r₀ + (γ / τ) * detPressure μ τ γ s₀ r₀ t) =
        (E.rProp N 0 ω - r₀) +
          (γ / τ) * (E.A N t ω - detPressure μ τ γ s₀ r₀ t) +
          recoveryMartingale E.YR γ N (fun v ↦ E.iProp N v ω) t ω := by ring
    rw [hid]
    calc
      |(E.rProp N 0 ω - r₀) +
          (γ / τ) * (E.A N t ω - detPressure μ τ γ s₀ r₀ t) +
          recoveryMartingale E.YR γ N (fun v ↦ E.iProp N v ω) t ω| ≤
        |(E.rProp N 0 ω - r₀) + (γ / τ) * (E.A N t ω - detPressure μ τ γ s₀ r₀ t)| +
          |recoveryMartingale E.YR γ N (fun v ↦ E.iProp N v ω) t ω| := abs_add_le _ _
      _ ≤ (|E.rProp N 0 ω - r₀| + |(γ / τ) * (E.A N t ω - detPressure μ τ γ s₀ r₀ t)|) +
            |recoveryMartingale E.YR γ N (fun v ↦ E.iProp N v ω) t ω| :=
        add_le_add (abs_add_le _ _) le_rfl
      _ = |E.rProp N 0 ω - r₀| +
            (γ / τ) * |E.A N t ω - detPressure μ τ γ s₀ r₀ t| +
            |recoveryMartingale E.YR γ N (fun v ↦ E.iProp N v ω) t ω| := by
        rw [abs_mul, abs_of_pos (div_pos hγ hτ)]
      _ ≤ _ := add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hAt_le (by positivity)))
        hMt_le
  have hlt : sSup ((fun t ↦ |E.rProp N t ω - detRemoved μ τ γ s₀ r₀ t|) '' Icc 0 T) < ε := by
    have hC1 : (1 : ℝ) ≤ C := by dsimp only [C]; linarith [div_pos hγ hτ]
    have hA_nn : 0 ≤ sSup ((fun t ↦ |E.A N t ω - detPressure μ τ γ s₀ r₀ t|) '' Icc 0 T) :=
      Real.sSup_nonneg (by rintro _ ⟨t, _, rfl⟩; exact abs_nonneg _)
    calc
      sSup ((fun t ↦ |E.rProp N t ω - detRemoved μ τ γ s₀ r₀ t|) '' Icc 0 T) ≤
          |E.rProp N 0 ω - r₀| +
            (γ / τ) * sSup ((fun t ↦ |E.A N t ω - detPressure μ τ γ s₀ r₀ t|) '' Icc 0 T) +
            sSup ((fun u ↦ |recoveryMartingale E.YR γ N (fun v ↦ E.iProp N v ω) u ω|) ''
              Icc 0 T) := hsup_le
      _ < C * δ + C * δ + C * δ := by
        have h1' : |E.rProp N 0 ω - r₀| < C * δ := by nlinarith
        have h2' : (γ / τ) *
            sSup ((fun t ↦ |E.A N t ω - detPressure μ τ γ s₀ r₀ t|) '' Icc 0 T) < C * δ := by
          calc
            (γ / τ) * sSup ((fun t ↦ |E.A N t ω - detPressure μ τ γ s₀ r₀ t|) '' Icc 0 T) ≤
                C * sSup ((fun t ↦ |E.A N t ω - detPressure μ τ γ s₀ r₀ t|) '' Icc 0 T) :=
              mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hA_nn
            _ < C * δ := mul_lt_mul_of_pos_left h2 hC_pos
        have h3' : sSup ((fun u ↦ |recoveryMartingale E.YR γ N (fun v ↦ E.iProp N v ω) u ω|) ''
            Icc 0 T) < C * δ := by nlinarith
        linarith
      _ = 3 * C * δ := by ring
      _ = ε := by dsimp only [δ]; field_simp [hC_pos.ne']
  linarith

/-- Uniform-on-compact convergence in probability of the infectious proportion:
`sup_{0 ≤ t ≤ T} |ι_N(t) - ι(t)| →^P 0` as `N → ∞` (Appendix A, line 1621). -/
theorem tendsto_detInfectious_fluidLimit
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ ι₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hs₀ : 0 < s₀) (hinit : s₀ + r₀ ≤ 1)
    (E : MixedSellkeEpidemic P μ τ γ s₀ ι₀ r₀) {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ P {ω | ε ≤
      sSup ((fun t ↦ |E.iProp N t ω - detInfectious μ τ γ s₀ r₀ t|) '' Icc 0 T)})
      atTop (𝓝 0) := by
  have hs_lim := tendsto_detSusceptible_fluidLimit hμ hm1 hτ hγ hs₀ hinit E hT (half_pos hε)
  have hr_lim := tendsto_detRemoved_fluidLimit hμ hm1 hτ hγ hs₀ hinit E hT (half_pos hε)
  have hsum_lim :
      Tendsto (fun N ↦
        P {ω | ε / 2 ≤
          sSup ((fun t ↦ |E.sProp N t ω - detSusceptible μ τ γ s₀ r₀ t|) '' Icc 0 T)} +
        P {ω | ε / 2 ≤
          sSup ((fun t ↦ |E.rProp N t ω - detRemoved μ τ γ s₀ r₀ t|) '' Icc 0 T)})
        atTop (𝓝 (0 + 0)) := hs_lim.add hr_lim
  rw [add_zero] at hsum_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  simp only [mem_ofPred_eq, mem_union] at hω ⊢
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨h1, h2⟩
  have hbdd_s := bddAbove_susceptible_diff hμ hm1 hτ.le hγ.le hs₀ hinit E hN (T := T) ω
  have hbdd_r := bddAbove_removed_diff hμ hm1 hτ hγ hs₀.le E hN hT.le ω
  have hsup_le : sSup ((fun t ↦ |E.iProp N t ω - detInfectious μ τ γ s₀ r₀ t|) '' Icc 0 T) ≤
      sSup ((fun t ↦ |E.sProp N t ω - detSusceptible μ τ γ s₀ r₀ t|) '' Icc 0 T) +
        sSup ((fun t ↦ |E.rProp N t ω - detRemoved μ τ γ s₀ r₀ t|) '' Icc 0 T) := by
    refine csSup_le (Set.Nonempty.image _ ⟨0, mem_Icc.mpr ⟨le_rfl, hT.le⟩⟩) ?_
    rintro _ ⟨t, ht, rfl⟩
    dsimp only
    rw [E.iProp_eq_one_sub hN ht.1 ω, detInfectious_def]
    have hid : 1 - E.sProp N t ω - E.rProp N t ω -
        (1 - detSusceptible μ τ γ s₀ r₀ t - detRemoved μ τ γ s₀ r₀ t) =
        -(E.sProp N t ω - detSusceptible μ τ γ s₀ r₀ t) -
          (E.rProp N t ω - detRemoved μ τ γ s₀ r₀ t) := by ring
    rw [hid]
    calc
      |-(E.sProp N t ω - detSusceptible μ τ γ s₀ r₀ t) -
          (E.rProp N t ω - detRemoved μ τ γ s₀ r₀ t)| ≤
        |-(E.sProp N t ω - detSusceptible μ τ γ s₀ r₀ t)| +
          |E.rProp N t ω - detRemoved μ τ γ s₀ r₀ t| := abs_sub _ _
      _ = |E.sProp N t ω - detSusceptible μ τ γ s₀ r₀ t| +
            |E.rProp N t ω - detRemoved μ τ γ s₀ r₀ t| := by rw [abs_neg]
      _ ≤ _ := add_le_add (le_csSup hbdd_s ⟨t, ht, rfl⟩) (le_csSup hbdd_r ⟨t, ht, rfl⟩)
  linarith

private lemma norm_prod4_le (x : ℝ × ℝ × ℝ × ℝ) :
    ‖x‖ ≤ |x.1| + |x.2.1| + |x.2.2.1| + |x.2.2.2| := by
  rcases x with ⟨x₁, x₂, x₃, x₄⟩
  simp only [Prod.norm_def, Real.norm_eq_abs]
  have h34 : max |x₃| |x₄| ≤ |x₃| + |x₄| :=
    max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  have h234 : max |x₂| (max |x₃| |x₄|) ≤ |x₂| + |x₃| + |x₄| :=
    (max_le_max_left _ h34).trans
      ((max_le (le_add_of_nonneg_right (by positivity))
        (le_add_of_nonneg_left (abs_nonneg _))).trans (le_of_eq (by ring)))
  exact (max_le_max_left _ h234).trans
    ((max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (abs_nonneg _))).trans
      (le_of_eq (by ring)))

private lemma norm_euclidean4_le (x : EuclideanSpace ℝ (Fin 4)) :
    ‖x‖ ≤ 2 * ‖((x 0, x 1, x 2, x 3) : ℝ × ℝ × ℝ × ℝ)‖ := by
  let m : ℝ := ‖((x 0, x 1, x 2, x 3) : ℝ × ℝ × ℝ × ℝ)‖
  have hm0 : 0 ≤ m := norm_nonneg _
  have hm_eq : m = max |x 0| (max |x 1| (max |x 2| |x 3|)) := by
    simp [m, Prod.norm_def, Real.norm_eq_abs]
  have h0 : |x 0| ≤ m := hm_eq ▸ le_max_left _ _
  have h1 : |x 1| ≤ m := hm_eq ▸ (le_max_left _ _).trans (le_max_right _ _)
  have h2 : |x 2| ≤ m := hm_eq ▸
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have h3 : |x 3| ≤ m := hm_eq ▸
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hsq : ‖x‖ ^ 2 ≤ (2 * m) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    have hs0 : x 0 ^ 2 ≤ m ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hm0])
    have hs1 : x 1 ^ 2 ≤ m ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hm0])
    have hs2 : x 2 ^ 2 ≤ m ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hm0])
    have hs3 : x 3 ^ 2 ≤ m ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hm0])
    linarith
  exact (sq_le_sq₀ (norm_nonneg x) (by positivity)).mp hsq

/-- **Theorem 1 (`thm:1`, General mixed-Sellke fluid limit)**: for every finite `T > 0`,
`sup_{0 ≤ t ≤ T} ‖(s_N(t), ι_N(t), r_N(t), A_N(t)) - (s(t), ι(t), r(t), A(t))‖ →^P 0`
as `N → ∞`. -/
theorem tendsto_mixedSellke_fluidLimit
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ ι₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hs₀ : 0 < s₀) (hinit : s₀ + r₀ ≤ 1)
    (E : MixedSellkeEpidemic P μ τ γ s₀ ι₀ r₀) {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ P {ω | ε ≤
      sSup ((fun t ↦
        ‖((E.sProp N t ω, E.iProp N t ω, E.rProp N t ω, E.A N t ω) : ℝ × ℝ × ℝ × ℝ) -
          (detSusceptible μ τ γ s₀ r₀ t, detInfectious μ τ γ s₀ r₀ t,
            detRemoved μ τ γ s₀ r₀ t, detPressure μ τ γ s₀ r₀ t)‖) '' Icc 0 T)})
      atTop (𝓝 0) := by
  let δ : ℝ := ε / 4
  have hδ : 0 < δ := by positivity
  have hs_lim := tendsto_detSusceptible_fluidLimit hμ hm1 hτ hγ hs₀ hinit E hT hδ
  have hi_lim := tendsto_detInfectious_fluidLimit hμ hm1 hτ hγ hs₀ hinit E hT hδ
  have hr_lim := tendsto_detRemoved_fluidLimit hμ hm1 hτ hγ hs₀ hinit E hT hδ
  have hA_lim := tendsto_detPressure_fluidLimit hμ hm1 hτ hγ hs₀ hinit E hT hδ
  have hsum_lim :
      Tendsto (fun N ↦
        P {ω | δ ≤ sSup ((fun t ↦ |E.sProp N t ω - detSusceptible μ τ γ s₀ r₀ t|) '' Icc 0 T)} +
        P {ω | δ ≤ sSup ((fun t ↦ |E.iProp N t ω - detInfectious μ τ γ s₀ r₀ t|) '' Icc 0 T)} +
        P {ω | δ ≤ sSup ((fun t ↦ |E.rProp N t ω - detRemoved μ τ γ s₀ r₀ t|) '' Icc 0 T)} +
        P {ω | δ ≤ sSup ((fun t ↦ |E.A N t ω - detPressure μ τ γ s₀ r₀ t|) '' Icc 0 T)})
        atTop (𝓝 (0 + 0 + 0 + 0)) :=
    ((hs_lim.add hi_lim).add hr_lim).add hA_lim
  rw [add_zero, add_zero, add_zero] at hsum_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  refine (measure_mono ?_).trans
    ((measure_union_le _ _).trans
      (add_le_add ((measure_union_le _ _).trans
        (add_le_add (measure_union_le _ _) le_rfl)) le_rfl))
  intro ω hω
  simp only [mem_ofPred_eq, mem_union] at hω ⊢
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  have hbdd_s := bddAbove_susceptible_diff hμ hm1 hτ.le hγ.le hs₀ hinit E hN (T := T) ω
  have hbdd_i := bddAbove_infectious_diff hμ hm1 hτ hγ hs₀ hinit E hN (T := T) ω
  have hbdd_A := bddAbove_pressure_diff hμ hm1 hτ.le hγ.le hs₀.le E hN hT.le ω
  have hbdd_r := bddAbove_removed_diff hμ hm1 hτ hγ hs₀.le E hN hT.le ω
  have hsup_le :
      sSup ((fun t ↦
        ‖((E.sProp N t ω, E.iProp N t ω, E.rProp N t ω, E.A N t ω) : ℝ × ℝ × ℝ × ℝ) -
          (detSusceptible μ τ γ s₀ r₀ t, detInfectious μ τ γ s₀ r₀ t,
            detRemoved μ τ γ s₀ r₀ t, detPressure μ τ γ s₀ r₀ t)‖) '' Icc 0 T) ≤
        sSup ((fun t ↦ |E.sProp N t ω - detSusceptible μ τ γ s₀ r₀ t|) '' Icc 0 T) +
        sSup ((fun t ↦ |E.iProp N t ω - detInfectious μ τ γ s₀ r₀ t|) '' Icc 0 T) +
        sSup ((fun t ↦ |E.rProp N t ω - detRemoved μ τ γ s₀ r₀ t|) '' Icc 0 T) +
        sSup ((fun t ↦ |E.A N t ω - detPressure μ τ γ s₀ r₀ t|) '' Icc 0 T) := by
    refine csSup_le (Set.Nonempty.image _ ⟨0, mem_Icc.mpr ⟨le_rfl, hT.le⟩⟩) ?_
    rintro _ ⟨t, ht, rfl⟩
    refine (norm_prod4_le _).trans ?_
    exact add_le_add
      (add_le_add
        (add_le_add (le_csSup hbdd_s ⟨t, ht, rfl⟩) (le_csSup hbdd_i ⟨t, ht, rfl⟩))
        (le_csSup hbdd_r ⟨t, ht, rfl⟩))
      (le_csSup hbdd_A ⟨t, ht, rfl⟩)
  have h4δ : δ + δ + δ + δ = ε := by dsimp only [δ]; ring
  linarith

/-- **Theorem 1 (`thm:1`, Euclidean `L²` norm)**: for every finite `T > 0`,
`sup_{0 ≤ t ≤ T} ‖!₂[s_N(t), ι_N(t), r_N(t), A_N(t)] - !₂[s(t), ι(t), r(t), A(t)]‖ →^P 0`
in `EuclideanSpace ℝ (Fin 4)` as `N → ∞`. -/
theorem tendsto_mixedSellke_fluidLimit_euclidean
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ ι₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hs₀ : 0 < s₀) (hinit : s₀ + r₀ ≤ 1)
    (E : MixedSellkeEpidemic P μ τ γ s₀ ι₀ r₀) {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ P {ω | ε ≤
      sSup ((fun t ↦
        ‖!₂[E.sProp N t ω, E.iProp N t ω, E.rProp N t ω, E.A N t ω] -
          !₂[detSusceptible μ τ γ s₀ r₀ t, detInfectious μ τ γ s₀ r₀ t,
            detRemoved μ τ γ s₀ r₀ t, detPressure μ τ γ s₀ r₀ t]‖) '' Icc 0 T)})
      atTop (𝓝 0) := by
  have hsup := tendsto_mixedSellke_fluidLimit hμ hm1 hτ hγ hs₀ hinit E hT (half_pos hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsup
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  refine measure_mono fun ω hω ↦ ?_
  simp only [mem_ofPred_eq] at hω ⊢
  have hbdd_s := bddAbove_susceptible_diff hμ hm1 hτ.le hγ.le hs₀ hinit E hN (T := T) ω
  have hbdd_i := bddAbove_infectious_diff hμ hm1 hτ hγ hs₀ hinit E hN (T := T) ω
  have hbdd_r := bddAbove_removed_diff hμ hm1 hτ hγ hs₀.le E hN hT.le ω
  have hbdd_A := bddAbove_pressure_diff hμ hm1 hτ.le hγ.le hs₀.le E hN hT.le ω
  obtain ⟨Ms, hMs⟩ := hbdd_s
  obtain ⟨Mi, hMi⟩ := hbdd_i
  obtain ⟨Mr, hMr⟩ := hbdd_r
  obtain ⟨MA, hMA⟩ := hbdd_A
  have hbdd_prod : BddAbove ((fun t ↦
      ‖((E.sProp N t ω, E.iProp N t ω, E.rProp N t ω, E.A N t ω) : ℝ × ℝ × ℝ × ℝ) -
        (detSusceptible μ τ γ s₀ r₀ t, detInfectious μ τ γ s₀ r₀ t,
          detRemoved μ τ γ s₀ r₀ t, detPressure μ τ γ s₀ r₀ t)‖) '' Icc 0 T) := by
    refine ⟨Ms + Mi + Mr + MA, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (norm_prod4_le _).trans (add_le_add (add_le_add
      (add_le_add (hMs ⟨t, ht, rfl⟩) (hMi ⟨t, ht, rfl⟩)) (hMr ⟨t, ht, rfl⟩)) (hMA ⟨t, ht, rfl⟩))
  have hsup_le : sSup ((fun t ↦
      ‖!₂[E.sProp N t ω, E.iProp N t ω, E.rProp N t ω, E.A N t ω] -
        !₂[detSusceptible μ τ γ s₀ r₀ t, detInfectious μ τ γ s₀ r₀ t,
          detRemoved μ τ γ s₀ r₀ t, detPressure μ τ γ s₀ r₀ t]‖) '' Icc 0 T) ≤
      2 * sSup ((fun t ↦
        ‖((E.sProp N t ω, E.iProp N t ω, E.rProp N t ω, E.A N t ω) : ℝ × ℝ × ℝ × ℝ) -
          (detSusceptible μ τ γ s₀ r₀ t, detInfectious μ τ γ s₀ r₀ t,
            detRemoved μ τ γ s₀ r₀ t, detPressure μ τ γ s₀ r₀ t)‖) '' Icc 0 T) := by
    refine csSup_le (Set.Nonempty.image _ ⟨0, mem_Icc.mpr ⟨le_rfl, hT.le⟩⟩) ?_
    rintro _ ⟨t, ht, rfl⟩
    have hnorm := norm_euclidean4_le
      (!₂[E.sProp N t ω, E.iProp N t ω, E.rProp N t ω, E.A N t ω] -
        !₂[detSusceptible μ τ γ s₀ r₀ t, detInfectious μ τ γ s₀ r₀ t,
          detRemoved μ τ γ s₀ r₀ t, detPressure μ τ γ s₀ r₀ t])
    have hcoord :
        (((!₂[E.sProp N t ω, E.iProp N t ω, E.rProp N t ω, E.A N t ω] -
            !₂[detSusceptible μ τ γ s₀ r₀ t, detInfectious μ τ γ s₀ r₀ t,
              detRemoved μ τ γ s₀ r₀ t, detPressure μ τ γ s₀ r₀ t]) 0,
          (!₂[E.sProp N t ω, E.iProp N t ω, E.rProp N t ω, E.A N t ω] -
            !₂[detSusceptible μ τ γ s₀ r₀ t, detInfectious μ τ γ s₀ r₀ t,
              detRemoved μ τ γ s₀ r₀ t, detPressure μ τ γ s₀ r₀ t]) 1,
          (!₂[E.sProp N t ω, E.iProp N t ω, E.rProp N t ω, E.A N t ω] -
            !₂[detSusceptible μ τ γ s₀ r₀ t, detInfectious μ τ γ s₀ r₀ t,
              detRemoved μ τ γ s₀ r₀ t, detPressure μ τ γ s₀ r₀ t]) 2,
          (!₂[E.sProp N t ω, E.iProp N t ω, E.rProp N t ω, E.A N t ω] -
            !₂[detSusceptible μ τ γ s₀ r₀ t, detInfectious μ τ γ s₀ r₀ t,
              detRemoved μ τ γ s₀ r₀ t, detPressure μ τ γ s₀ r₀ t]) 3) : ℝ × ℝ × ℝ × ℝ) =
        ((E.sProp N t ω, E.iProp N t ω, E.rProp N t ω, E.A N t ω) : ℝ × ℝ × ℝ × ℝ) -
          (detSusceptible μ τ γ s₀ r₀ t, detInfectious μ τ γ s₀ r₀ t,
            detRemoved μ τ γ s₀ r₀ t, detPressure μ τ γ s₀ r₀ t) := by
      simp [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hcoord] at hnorm
    exact hnorm.trans (mul_le_mul_of_nonneg_left (le_csSup hbdd_prod ⟨t, ht, rfl⟩) zero_le_two)
  linarith

end Papers.arxiv_2608_22122
