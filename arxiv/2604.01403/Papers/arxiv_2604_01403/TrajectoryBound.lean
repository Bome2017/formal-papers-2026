module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zishun Liu, Liqian Ma, Hongzhe Yu, Yongxin
   Chen, "Concentration of Stochastic System Trajectories with Time-varying Contraction
   Conditions", arXiv:2604.01403, https://arxiv.org/abs/2604.01403. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_01403.SingleTimeBound
public import Papers.arxiv_2604_01403.AffineMartingale

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Trajectory-Level Concentration Bound

This module formalizes Theorem 2 in Section IV-A
of Zishun Liu, Liqian Ma, Hongzhe Yu, and Yongxin Chen,
*Concentration of Stochastic System Trajectories with Time-varying Contraction Conditions*
(`arXiv:2604.01403v1`):

* Combining `amgfExpMultiplierFlow_stopped_supermartingale`, $L^2$ truncation continuity of the
  weighted spherical AMGF set-integrals, and the continuous-time affine martingale inequality
  (`affineMartingale_sublevel_prob_of_init_eq`), `trajectory_concentration_bound_flow` and
  `trajectory_concentration_bound` prove that for any `[NeZero n]`, `δ ∈ (0, 1)`, and
  `ε ∈ (0, 1)`,
  `P(∀ t ≤ T, ‖X_t - x_t‖_{M_t} ≤ r̄_{δ, t}) ≥ 1 - δ` with
  `r̄_{δ, t} = √(exp(2 ψ_t) Ψ_T (ε₁ n + ε₂ log(1/δ)))`.

## Main declarations

* `Papers.arxiv_2604_01403.trajectory_concentration_bound_flow`,
  `Papers.arxiv_2604_01403.trajectory_concentration_bound`.

## Source correspondence

* `main.tex` (`arXiv:2604.01403v1`):
  `\label{thm: traj_bound}`,
  `\label{eq: CT r_scale}`.

## Formalization Notes

None (see `Papers/arxiv_2604_01403/AffineMartingale.lean` and `Papers/arxiv_2604_01403/README.md`
for Lemma 2).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder NNReal ENNReal Topology

namespace Papers.arxiv_2604_01403

/-! ### Uniform Trajectory-Level Concentration Bounds -/

section TrajectoryBoundHelpers

private lemma continuousOn_rate_and_energy_integrable {n p m : ℕ}
    {sde : ControlledItoSDE n p m} {T : ℝ≥0} {σ : ℝ} {c : ℝ → ℝ}
    {M Mdot : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Jf : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → Matrix (Fin n) (Fin n) ℝ}
    (hcon : IsTimeVaryingContracting sde T c M Mdot Jf) :
    ContinuousOn (cumulativeContractionRate c) (Set.Icc 0 (T : ℝ)) ∧
    ContinuousOn (fun s : ℝ ↦ effectiveDiffusionBound M σ s ^ 2 *
      Real.exp (-2 * cumulativeContractionRate c s)) (Set.Icc 0 (T : ℝ)) ∧
    IntervalIntegrable (fun s : ℝ ↦ effectiveDiffusionBound M σ s ^ 2 *
      Real.exp (-2 * cumulativeContractionRate c s)) MeasureTheory.volume 0 (T : ℝ) := by
  have hT_nonneg : (0 : ℝ) ≤ (T : ℝ) := T.coe_nonneg
  have hc_uIcc : ContinuousOn c (Set.uIcc 0 (T : ℝ)) := by
    rw [Set.uIcc_of_le hT_nonneg]
    exact hcon.rate_cont
  have hψ_cont : ContinuousOn (cumulativeContractionRate c) (Set.Icc 0 (T : ℝ)) := by
    have h1 : ContinuousOn (fun x ↦ ∫ τ in (0 : ℝ)..x, c τ) (Set.uIcc 0 (T : ℝ)) :=
      intervalIntegral.continuousOn_primitive_interval
        (hc_uIcc.integrableOn_uIcc (μ := MeasureTheory.volume))
    have h2 : cumulativeContractionRate c = fun x ↦ ∫ τ in (0 : ℝ)..x, c τ :=
      funext (cumulativeContractionRate_def c)
    rw [h2, ← Set.uIcc_of_le hT_nonneg]
    exact h1
  have hM_cont : ContinuousOn M (Set.Icc 0 (T : ℝ)) :=
    fun s hs ↦ (hcon.metric_hasDerivAt s hs).continuousAt.continuousWithinAt
  have hnorm : ContinuousOn
      (fun s : ℝ ↦ ‖M s‖ * σ ^ 2 * Real.exp (-2 * cumulativeContractionRate c s))
      (Set.Icc 0 (T : ℝ)) :=
    ((continuous_norm.comp_continuousOn hM_cont).mul continuousOn_const).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hψ_cont))
  have heq : Set.EqOn
      (fun s : ℝ ↦ effectiveDiffusionBound M σ s ^ 2 *
        Real.exp (-2 * cumulativeContractionRate c s))
      (fun s : ℝ ↦ ‖M s‖ * σ ^ 2 * Real.exp (-2 * cumulativeContractionRate c s))
      (Set.Icc 0 (T : ℝ)) := by
    intro s hs
    dsimp only
    have hpsd : (M s).PosSemidef := (hcon.metric_posDef s hs).posSemidef
    rw [effectiveDiffusionBound_def, mul_pow, Real.sq_sqrt hpsd.lambdaMax_nonneg,
      hpsd.lambdaMax_eq_norm]
  have hcont_Icc := hnorm.congr heq
  have hcont_uIcc : ContinuousOn
      (fun s : ℝ ↦ effectiveDiffusionBound M σ s ^ 2 *
        Real.exp (-2 * cumulativeContractionRate c s)) (Set.uIcc 0 (T : ℝ)) := by
    rwa [Set.uIcc_of_le hT_nonneg]
  exact ⟨hψ_cont, hcont_Icc, hcont_uIcc.intervalIntegrable⟩

private lemma continuousOn_setIntegral_of_ae_continuous_of_sq_integral_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {a b : ℝ} {F : ℝ → Ω → ℝ} {A : Set Ω}
    (hF_nn : ∀ t ∈ Set.Icc a b, ∀ ω : Ω, 0 ≤ F t ω)
    (hF_int : ∀ t ∈ Set.Icc a b, Integrable (F t) P)
    (hF_sq : ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Set.Icc a b, Integrable (fun ω ↦ (F t ω) ^ 2) P ∧ ∫ ω, (F t ω) ^ 2 ∂P ≤ C)
    (hF_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ F t ω) (Set.Icc a b)) :
    ContinuousOn (fun t ↦ ∫ ω in A, F t ω ∂P) (Set.Icc a b) := by
  obtain ⟨C, _, hC⟩ := hF_sq
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let R : ℝ := 4 * (C + 1) / ε
  have hR_pos : 0 < R := by positivity
  have hCR_le : C / R ≤ ε / 4 := by
    dsimp only [R]
    rw [div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
    nlinarith
  have htail_bound : ∀ s ∈ Set.Icc a b,
      |∫ ω in A, F s ω ∂P - ∫ ω in A, min (F s ω) R ∂P| ≤ ε / 4 := by
    intro s hs
    have hFs_int := (hF_int s hs).integrableOn (s := A)
    have hFmin_int : IntegrableOn (fun ω ↦ min (F s ω) R) A P := by
      refine Integrable.of_bound
        ((continuous_id.min continuous_const).comp_aestronglyMeasurable
          (hF_int s hs).aestronglyMeasurable.restrict) R ?_
      exact .of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [le_min (hF_nn s hs ω) hR_pos.le], min_le_right _ _⟩
    have hsq_int : IntegrableOn (fun ω ↦ (F s ω) ^ 2 / R) A P :=
      ((hC s hs).1.div_const R).integrableOn
    have hsub_nn : ∀ ω : Ω, 0 ≤ F s ω - min (F s ω) R := fun ω ↦
      sub_nonneg.mpr (min_le_left _ _)
    have hsub_le_sq : ∀ ω : Ω, F s ω - min (F s ω) R ≤ (F s ω) ^ 2 / R := by
      intro ω
      rw [le_div_iff₀ hR_pos]
      rcases le_total (F s ω) R with hle | hge
      · rw [min_eq_left hle, sub_self, zero_mul]
        exact sq_nonneg _
      · rw [min_eq_right hge]
        nlinarith [sq_nonneg (F s ω - R), hF_nn s hs ω]
    have hint_diff : ∫ ω in A, F s ω ∂P - ∫ ω in A, min (F s ω) R ∂P =
        ∫ ω in A, (F s ω - min (F s ω) R) ∂P :=
      (integral_sub hFs_int hFmin_int).symm
    have hdiff_nn : 0 ≤ ∫ ω in A, (F s ω - min (F s ω) R) ∂P :=
      integral_nonneg hsub_nn
    have hdiff_le : ∫ ω in A, (F s ω - min (F s ω) R) ∂P ≤
        ∫ ω in A, (F s ω) ^ 2 / R ∂P :=
      integral_mono_of_nonneg (.of_forall hsub_nn) hsq_int (.of_forall hsub_le_sq)
    have hsq_set_le : ∫ ω in A, (F s ω) ^ 2 / R ∂P ≤ (∫ ω, (F s ω) ^ 2 ∂P) / R := by
      rw [integral_div]
      exact div_le_div_of_nonneg_right
        (setIntegral_le_integral (hC s hs).1 (.of_forall fun ω ↦ sq_nonneg _)) hR_pos.le
    rw [hint_diff, abs_of_nonneg hdiff_nn]
    exact hdiff_le.trans
      (hsq_set_le.trans ((div_le_div_of_nonneg_right (hC s hs).2 hR_pos.le).trans hCR_le))
  have hlim_min : Tendsto (fun s ↦ ∫ ω in A, min (F s ω) R ∂P)
      (𝓝[Set.Icc a b] t) (𝓝 (∫ ω in A, min (F t ω) R ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ R) ?_ ?_
      (integrable_const R) ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (continuous_id.min continuous_const).comp_aestronglyMeasurable
        (hF_int s hs).aestronglyMeasurable.restrict
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact .of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [le_min (hF_nn s hs ω) hR_pos.le], min_le_right _ _⟩
    · filter_upwards [ae_restrict_of_ae hF_cont] with ω hcω
      exact (hcω t ht).min tendsto_const_nhds
  have hIcc_mem : ∀ᶠ s in 𝓝[Set.Icc a b] t, s ∈ Set.Icc a b := self_mem_nhdsWithin
  have hmem_nhds : ∀ᶠ s in 𝓝[Set.Icc a b] t,
      s ∈ Set.Icc a b ∧
        dist (∫ ω in A, min (F s ω) R ∂P) (∫ ω in A, min (F t ω) R ∂P) < ε / 4 :=
    hIcc_mem.and (Metric.tendsto_nhds.mp hlim_min (ε / 4) (by positivity))
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hmem_nhds)
  refine ⟨δ, hδ_pos, fun s hs_mem hs_dist ↦ ?_⟩
  obtain ⟨_, hmin_dist⟩ := hδ hs_dist hs_mem
  rw [Real.dist_eq] at hmin_dist ⊢
  have h1 := htail_bound s hs_mem
  have h2 := htail_bound t ht
  exact abs_lt.mpr
    ⟨by linarith [(abs_le.mp h1).1, (abs_le.mp h2).2, (abs_lt.mp hmin_dist).1],
      by linarith [(abs_le.mp h1).2, (abs_le.mp h2).1, (abs_lt.mp hmin_dist).2]⟩

private lemma amgfExpMultiplierFlow_isAffineMartingale {n p m : ℕ} [NeZero n] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {sde : ControlledItoSDE n p m}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {T : ℝ≥0} {X : Fin n → ℝ≥0 → Ω → ℝ} {y : Ω → ℝ → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ i : Fin n,
      IsFilteredMultiItoProcess ℱ B P (X i) (fun ω ↦ X i 0 ω)
        (fun t ω ↦ sde.f (t : ℝ) (stateAt X t ω) (sde.u (t : ℝ)) i)
        (fun j t ω ↦ sde.g (t : ℝ) (stateAt X t ω) i j))
    (hflow : AdaptedDeterministicFlow sde ℱ P T X y)
    {σ : ℝ} (hg : HasUniformDiffusionBound sde T σ)
    {c : ℝ → ℝ} {M Mdot : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Jf : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → Matrix (Fin n) (Fin n) ℝ}
    (hcon : IsTimeVaryingContracting sde T c M Mdot Jf) (lam : ℝ) :
    let Bam : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun z t ↦
      weightedSphericalAMGF (M t) (lam * Real.exp (-cumulativeContractionRate c t)) z
    let aam : ℝ → ℝ := fun t ↦
      (1 / 2 : ℝ) * lam ^ 2 * effectiveDiffusionBound M σ t ^ 2 *
        Real.exp (-2 * cumulativeContractionRate c t)
    IsAffineMartingale ℱ P T (fun t ω ↦ stateAt X t ω - y ω (t : ℝ)) Bam aam (fun _ ↦ 0) ∧
      (∀ t ≤ T, ∀ ω : Ω,
        affineMartingaleTransformed Bam aam (fun _ ↦ 0) (T : ℝ)
            (stateAt X t ω - y ω (t : ℝ)) (t : ℝ) =
          Real.exp ((1 / 2 : ℝ) * lam ^ 2 * scaledDiffusionEnergy M σ c (T : ℝ)) *
            amgfExpMultiplierFlow M σ c X y lam t ω) := by
  intro Bam aam
  have hB := (hX ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩).isFilteredIndepPreBrownian
  have hprob : IsProbabilityMeasure P := hB.isProbabilityMeasure
  obtain ⟨hsup, hnonneg, hcont, _, hint, _⟩ :=
    amgfExpMultiplierFlow_stopped_supermartingale hX hflow hg hcon lam
  obtain ⟨hsup2, hnonneg2, _, _, hint2, hle2⟩ :=
    amgfExpMultiplierFlow_stopped_supermartingale hX hflow hg hcon (2 * lam)
  obtain ⟨_, hrate_cont, hrate_int⟩ := continuousOn_rate_and_energy_integrable (σ := σ) hcon
  have hT_nonneg : (0 : ℝ) ≤ (T : ℝ) := T.coe_nonneg
  have haam_cont : ContinuousOn aam (Set.Icc 0 (T : ℝ)) := by
    have heq : aam = fun s ↦ (1 / 2 : ℝ) * lam ^ 2 *
        (effectiveDiffusionBound M σ s ^ 2 * Real.exp (-2 * cumulativeContractionRate c s)) := by
      ext s
      dsimp only [aam]
      ring
    rw [heq]
    exact continuousOn_const.mul hrate_cont
  have haam_uIcc : ContinuousOn aam (Set.uIcc 0 (T : ℝ)) := by
    rwa [Set.uIcc_of_le hT_nonneg]
  have haam_int : IntervalIntegrable aam MeasureTheory.volume 0 (T : ℝ) :=
    haam_uIcc.intervalIntegrable
  have htrans_eq {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (T : ℝ)) (z : EuclideanSpace ℝ (Fin n)) :
      affineMartingaleTransformed Bam aam (fun _ ↦ 0) (T : ℝ) z t =
        Real.exp ((1 / 2 : ℝ) * lam ^ 2 * scaledDiffusionEnergy M σ c (T : ℝ)) *
          (Real.exp (-(1 / 2 : ℝ) * lam ^ 2 * scaledDiffusionEnergy M σ c t) * Bam z t) := by
    have hsplit : (∫ τ in t..(T : ℝ), aam τ) =
        (1 / 2 : ℝ) * lam ^ 2 *
          (scaledDiffusionEnergy M σ c (T : ℝ) - scaledDiffusionEnergy M σ c t) := by
      have hsub := intervalIntegral.integral_add_adjacent_intervals
        (haam_int.mono_set (by
          rw [Set.uIcc_of_le (ht.1 : 0 ≤ t), Set.uIcc_of_le hT_nonneg]
          exact Set.Icc_subset_Icc_right ht.2))
        (haam_int.mono_set (by
          rw [Set.uIcc_of_le (ht.2 : t ≤ (T : ℝ)), Set.uIcc_of_le hT_nonneg]
          exact Set.Icc_subset_Icc_left ht.1))
      have h0T : (∫ τ in (0 : ℝ)..(T : ℝ), aam τ) =
          (1 / 2 : ℝ) * lam ^ 2 * scaledDiffusionEnergy M σ c (T : ℝ) := by
        simp only [aam, scaledDiffusionEnergy_def, mul_assoc, intervalIntegral.integral_const_mul]
      have h0t : (∫ τ in (0 : ℝ)..t, aam τ) =
          (1 / 2 : ℝ) * lam ^ 2 * scaledDiffusionEnergy M σ c t := by
        simp only [aam, scaledDiffusionEnergy_def, mul_assoc, intervalIntegral.integral_const_mul]
      rw [h0t, h0T] at hsub
      linarith
    simp only [affineMartingaleTransformed_def, affineMartingaleMultiplier_def, zero_mul,
      intervalIntegral.integral_zero, add_zero, hsplit]
    rw [mul_comm (Bam z t), ← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hident (t : ℝ≥0) (ht : t ≤ T) (ω : Ω) :
      affineMartingaleTransformed Bam aam (fun _ ↦ 0) (T : ℝ)
          (stateAt X t ω - y ω (t : ℝ)) (t : ℝ) =
        Real.exp ((1 / 2 : ℝ) * lam ^ 2 * scaledDiffusionEnergy M σ c (T : ℝ)) *
          amgfExpMultiplierFlow M σ c X y lam t ω := by
    have ht_mem : (t : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
    rw [htrans_eq ht_mem, amgfExpMultiplierFlow_def]
  let ZT : ℝ≥0 → Ω → ℝ := fun t ω ↦ amgfExpMultiplierFlow M σ c X y lam (min t T) ω
  let ZT2 : ℝ≥0 → Ω → ℝ := fun t ω ↦ amgfExpMultiplierFlow M σ c X y (2 * lam) (min t T) ω
  let aamExt : ℝ → ℝ := fun τ ↦ aam (clampToIcc (T : ℝ) τ)
  let ηExt : ℝ → ℝ := fun r ↦ Real.exp (∫ τ in (0 : ℝ)..r, aamExt τ)
  have haamExt_cont : Continuous aamExt :=
    haam_cont.comp_continuous (continuous_clampToIcc (T : ℝ)) (clampToIcc_mem_Icc hT_nonneg)
  have hηExt_deriv (r : ℝ) : HasDerivAt ηExt (aamExt r * ηExt r) r := by
    have hint_r := intervalIntegral.integral_hasDerivAt_right (haamExt_cont.intervalIntegrable 0 r)
      (haamExt_cont.stronglyMeasurableAtFilter _ _) haamExt_cont.continuousAt
    simpa only [ηExt, mul_comm] using hint_r.exp
  have hηExt_cont : Continuous ηExt :=
    continuous_iff_continuousAt.mpr fun r ↦ (hηExt_deriv r).continuousAt
  have hηExt_eq {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (T : ℝ)) :
      ηExt r = Real.exp ((1 / 2 : ℝ) * lam ^ 2 * scaledDiffusionEnergy M σ c r) := by
    have hint_eq : (∫ τ in (0 : ℝ)..r, aamExt τ) = ∫ τ in (0 : ℝ)..r, aam τ := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [Set.uIcc_of_le hr.1] at hτ
      dsimp only [aamExt]
      rw [clampToIcc_eq_self ⟨hτ.1, hτ.2.trans hr.2⟩]
    have h0r : (∫ τ in (0 : ℝ)..r, aam τ) =
        (1 / 2 : ℝ) * lam ^ 2 * scaledDiffusionEnergy M σ c r := by
      simp only [aam, scaledDiffusionEnergy_def, mul_assoc, intervalIntegral.integral_const_mul]
    simp only [ηExt, hint_eq, h0r]
  have hBam_eq {t : ℝ≥0} (ht : t ≤ T) (ω : Ω) :
      Bam (stateAt X t ω - y ω (t : ℝ)) (t : ℝ) = ηExt (t : ℝ) * ZT t ω := by
    have ht_mem : (t : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
    rw [hηExt_eq ht_mem]
    dsimp only [ZT, Bam]
    rw [min_eq_left ht, amgfExpMultiplierFlow_def, ← mul_assoc, ← Real.exp_add]
    have hzero : (1 / 2 : ℝ) * lam ^ 2 * scaledDiffusionEnergy M σ c (t : ℝ) +
        -(1 / 2 : ℝ) * lam ^ 2 * scaledDiffusionEnergy M σ c (t : ℝ) = 0 := by ring
    rw [hzero, Real.exp_zero, one_mul]
  refine ⟨⟨fun _ _ _ ↦ weightedSphericalAMGF_nonneg _ _ _, fun _ _ ↦ le_rfl, haam_cont,
    continuousOn_const, ?_, ?_, ?_, ?_, ?_⟩, hident⟩
  · intro t ht
    have heq : (fun ω ↦ Bam (stateAt X t ω - y ω (t : ℝ)) (t : ℝ)) =
        fun ω ↦ ηExt (t : ℝ) * ZT t ω := funext (hBam_eq ht)
    rw [heq]
    exact (hsup.stronglyAdapted t).const_mul _
  · intro t ht
    have heq : (fun ω ↦ Bam (stateAt X t ω - y ω (t : ℝ)) (t : ℝ)) =
        fun ω ↦ ηExt (t : ℝ) * ZT t ω := funext (hBam_eq ht)
    rw [heq]
    exact (hint t).const_mul _
  · filter_upwards [hcont] with ω hcω
    have heq : Set.EqOn (fun s : ℝ≥0 ↦ Bam (stateAt X s ω - y ω (s : ℝ)) (s : ℝ))
        (fun s : ℝ≥0 ↦ ηExt (s : ℝ) * ZT s ω) (Set.Iic T) := fun s hs ↦ hBam_eq hs ω
    exact ((hηExt_cont.comp NNReal.continuous_coe).mul hcω).continuousOn.congr heq
  · intro t₀ ht₀ A _
    let F : ℝ → Ω → ℝ := fun t ω ↦ ηExt t * ZT t.toNNReal ω
    let C₂ : ℝ := Real.exp (2 * lam ^ 2 * scaledDiffusionEnergy M σ c (T : ℝ))
    have hF_nn : ∀ t ∈ Set.Icc (t₀ : ℝ) (T : ℝ), ∀ ω : Ω, 0 ≤ F t ω := fun t _ ω ↦
      mul_nonneg (Real.exp_pos _).le (hnonneg t.toNNReal ω)
    have hF_int : ∀ t ∈ Set.Icc (t₀ : ℝ) (T : ℝ), Integrable (F t) P := fun t _ ↦
      (hint t.toNNReal).const_mul _
    have hF_sq : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc (t₀ : ℝ) (T : ℝ),
        Integrable (fun ω ↦ (F t ω) ^ 2) P ∧ ∫ ω, (F t ω) ^ 2 ∂P ≤ C := by
      refine ⟨C₂, (Real.exp_pos _).le, fun t ht ↦ ?_⟩
      have ht0 : 0 ≤ t := t₀.coe_nonneg.trans ht.1
      have ht_mem : t ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨ht0, ht.2⟩
      have ht_coe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht0
      have ht_le : t.toNNReal ≤ T := NNReal.coe_le_coe.mp (by rw [ht_coe]; exact ht.2)
      have hF_Bam (ω : Ω) : F t ω = Bam (stateAt X t.toNNReal ω - y ω t) t := by
        simpa only [ht_coe] using (hBam_eq ht_le ω).symm
      have hsq_le (ω : Ω) : (F t ω) ^ 2 ≤ C₂ * ZT2 t.toNNReal ω := by
        rw [hF_Bam ω]
        have hpow := weightedSphericalAMGF_pow_le (Fintype.card_pos : 0 < Fintype.card (Fin n))
          (M t) (lam * Real.exp (-cumulativeContractionRate c t))
          (stateAt X t.toNNReal ω - y ω t) 2
        have h2lam : (2 : ℕ) * (lam * Real.exp (-cumulativeContractionRate c t)) =
            (2 * lam) * Real.exp (-cumulativeContractionRate c t) := by
          push_cast; ring
        rw [h2lam] at hpow
        have hΨt_le : scaledDiffusionEnergy M σ c t ≤ scaledDiffusionEnergy M σ c (T : ℝ) := by
          rw [scaledDiffusionEnergy_def, scaledDiffusionEnergy_def]
          exact intervalIntegral.integral_mono_interval le_rfl ht0 ht.2
            (.of_forall fun τ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hrate_int
        have hZT2_eq : weightedSphericalAMGF (M t)
              ((2 * lam) * Real.exp (-cumulativeContractionRate c t))
              (stateAt X t.toNNReal ω - y ω t) =
            Real.exp (2 * lam ^ 2 * scaledDiffusionEnergy M σ c t) * ZT2 t.toNNReal ω := by
          dsimp only [ZT2]
          rw [min_eq_left ht_le, amgfExpMultiplierFlow_def, ht_coe, ← mul_assoc, ← Real.exp_add]
          have hzero : 2 * lam ^ 2 * scaledDiffusionEnergy M σ c t +
              -(1 / 2 : ℝ) * (2 * lam) ^ 2 * scaledDiffusionEnergy M σ c t = 0 := by ring
          rw [hzero, Real.exp_zero, one_mul]
        have hexp_le : Real.exp (2 * lam ^ 2 * scaledDiffusionEnergy M σ c t) ≤ C₂ :=
          Real.exp_le_exp.mpr (by nlinarith [sq_nonneg lam])
        exact hpow.trans (hZT2_eq ▸ mul_le_mul_of_nonneg_right hexp_le (hnonneg2 t.toNNReal ω))
      have hsq_int : Integrable (fun ω ↦ (F t ω) ^ 2) P := by
        refine ((hint2 t.toNNReal).const_mul C₂).mono'
          ((hF_int t ht).aestronglyMeasurable.pow 2) (.of_forall fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hsq_le ω
      refine ⟨hsq_int, ?_⟩
      calc ∫ ω, (F t ω) ^ 2 ∂P
          ≤ ∫ ω, C₂ * ZT2 t.toNNReal ω ∂P :=
            integral_mono hsq_int ((hint2 t.toNNReal).const_mul C₂) hsq_le
        _ = C₂ * ∫ ω, ZT2 t.toNNReal ω ∂P := integral_const_mul _ _
        _ ≤ C₂ * 1 := mul_le_mul_of_nonneg_left (hle2 t.toNNReal) (Real.exp_pos _).le
        _ = C₂ := mul_one C₂
    have hF_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ F t ω) (Set.Icc (t₀ : ℝ) (T : ℝ)) := by
      filter_upwards [hcont] with ω hcω
      exact (hηExt_cont.mul (hcω.comp continuous_real_toNNReal)).continuousOn
    have hcont_F := continuousOn_setIntegral_of_ae_continuous_of_sq_integral_le
      (A := A) hF_nn hF_int hF_sq hF_cont
    refine hcont_F.congr fun t ht ↦ ?_
    have ht0 : 0 ≤ t := t₀.coe_nonneg.trans ht.1
    have ht_coe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht0
    have ht_le : t.toNNReal ≤ T := NNReal.coe_le_coe.mp (by rw [ht_coe]; exact ht.2)
    congr 1 with ω
    simpa only [ht_coe] using hBam_eq ht_le ω
  · intro t ht A hA ε hε
    have ht_mem : (t : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht.le⟩
    have hlim : Tendsto (fun h : ℝ ↦
        (h⁻¹ * (ηExt ((t : ℝ) + h) - ηExt (t : ℝ))) * ∫ ω in A, ZT t ω ∂P)
        (𝓝[>] 0)
        (𝓝 (∫ ω in A, (aam (t : ℝ) * Bam (stateAt X t ω - y ω (t : ℝ)) (t : ℝ) + 0) ∂P)) := by
      have hslope := (hηExt_deriv (t : ℝ)).tendsto_slope_zero_right
      have hderiv_eq : aamExt (t : ℝ) * ηExt (t : ℝ) = aam (t : ℝ) * ηExt (t : ℝ) := by
        dsimp only [aamExt]
        rw [clampToIcc_eq_self ht_mem]
      rw [hderiv_eq] at hslope
      have hlim_eq : (aam (t : ℝ) * ηExt (t : ℝ)) * ∫ ω in A, ZT t ω ∂P =
          ∫ ω in A, (aam (t : ℝ) * Bam (stateAt X t ω - y ω (t : ℝ)) (t : ℝ) + 0) ∂P := by
        have heq : (fun ω ↦ aam (t : ℝ) * Bam (stateAt X t ω - y ω (t : ℝ)) (t : ℝ) + 0) =
            fun ω ↦ (aam (t : ℝ) * ηExt (t : ℝ)) * ZT t ω := by
          ext ω
          rw [add_zero, hBam_eq ht.le ω]
          ring
        rw [heq, integral_const_mul]
      rw [← hlim_eq]
      simpa only [smul_eq_mul] using hslope.mul_const (∫ ω in A, ZT t ω ∂P)
    have hrhs_lt : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        (h⁻¹ * (ηExt ((t : ℝ) + h) - ηExt (t : ℝ))) * ∫ ω in A, ZT t ω ∂P <
          ∫ ω in A, (aam (t : ℝ) * Bam (stateAt X t ω - y ω (t : ℝ)) (t : ℝ) + 0) ∂P + ε :=
      hlim.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hrhs_lt)
    refine ⟨δ, hδ_pos, fun h hh_pos hh_lt hh_ub ↦ ?_⟩
    have hh_dist : dist h 0 < δ := by
      simpa only [Real.dist_eq, sub_zero, abs_of_pos hh_pos] using hh_lt
    have hbound := hδ hh_dist hh_pos
    have hle_T : t + h.toNNReal ≤ T := NNReal.coe_le_coe.mp (by
      simpa [NNReal.coe_add, Real.coe_toNNReal h hh_pos.le] using hh_ub)
    have hcoe_add : ((t + h.toNNReal : ℝ≥0) : ℝ) = (t : ℝ) + h := by
      simp [NNReal.coe_add, Real.coe_toNNReal h hh_pos.le]
    have hZ_le : ∫ ω in A, ZT (t + h.toNNReal) ω ∂P ≤ ∫ ω in A, ZT t ω ∂P :=
      hsup.setIntegral_le le_self_add hA
    have hIB_add : ∫ ω in A, Bam (stateAt X (t + h.toNNReal) ω - y ω ((t : ℝ) + h))
        ((t : ℝ) + h) ∂P = ηExt ((t : ℝ) + h) * ∫ ω in A, ZT (t + h.toNNReal) ω ∂P := by
      have heq : (fun ω ↦ Bam (stateAt X (t + h.toNNReal) ω - y ω ((t : ℝ) + h)) ((t : ℝ) + h)) =
          fun ω ↦ ηExt ((t : ℝ) + h) * ZT (t + h.toNNReal) ω := by
        ext ω
        simpa only [hcoe_add] using hBam_eq hle_T ω
      rw [heq, integral_const_mul]
    have hIB_t : ∫ ω in A, Bam (stateAt X t ω - y ω (t : ℝ)) (t : ℝ) ∂P =
        ηExt (t : ℝ) * ∫ ω in A, ZT t ω ∂P := by
      have heq : (fun ω ↦ Bam (stateAt X t ω - y ω (t : ℝ)) (t : ℝ)) =
          fun ω ↦ ηExt (t : ℝ) * ZT t ω := funext (hBam_eq ht.le)
      rw [heq, integral_const_mul]
    rw [hcoe_add, hIB_add, hIB_t]
    have hnum_le : ηExt ((t : ℝ) + h) * ∫ ω in A, ZT (t + h.toNNReal) ω ∂P -
          ηExt (t : ℝ) * ∫ ω in A, ZT t ω ∂P ≤
        (ηExt ((t : ℝ) + h) - ηExt (t : ℝ)) * ∫ ω in A, ZT t ω ∂P := by
      have hη_nn : 0 ≤ ηExt ((t : ℝ) + h) := (Real.exp_pos _).le
      have hmul := mul_le_mul_of_nonneg_left hZ_le hη_nn
      linarith
    have hdiv_le : (ηExt ((t : ℝ) + h) * ∫ ω in A, ZT (t + h.toNNReal) ω ∂P -
          ηExt (t : ℝ) * ∫ ω in A, ZT t ω ∂P) / h ≤
        (h⁻¹ * (ηExt ((t : ℝ) + h) - ηExt (t : ℝ))) * ∫ ω in A, ZT t ω ∂P := by
      calc (ηExt ((t : ℝ) + h) * ∫ ω in A, ZT (t + h.toNNReal) ω ∂P -
              ηExt (t : ℝ) * ∫ ω in A, ZT t ω ∂P) / h
          ≤ ((ηExt ((t : ℝ) + h) - ηExt (t : ℝ)) * ∫ ω in A, ZT t ω ∂P) / h :=
            div_le_div_of_nonneg_right hnum_le hh_pos.le
        _ = (h⁻¹ * (ηExt ((t : ℝ) + h) - ηExt (t : ℝ))) * ∫ ω in A, ZT t ω ∂P := by ring
    exact hdiv_le.trans hbound.le

private lemma tendsto_log_div_two_pow_atTop (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    Tendsto (fun m : ℕ ↦ Real.log (c₁ * (2 : ℝ) ^ m) / (c₂ * (2 : ℝ) ^ m)) atTop (𝓝 0) := by
  have hpow_atTop : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa only [pow_one, one_mul, add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Tendsto (fun m : ℕ ↦ Real.log (c₁ * (2 : ℝ) ^ m) / (c₁ * (2 : ℝ) ^ m))
      atTop (𝓝 0) :=
    h1.comp (hpow_atTop.const_mul_atTop hc₁)
  have hscale : (fun m : ℕ ↦ Real.log (c₁ * (2 : ℝ) ^ m) / (c₂ * (2 : ℝ) ^ m)) =
      fun m : ℕ ↦ (c₁ / c₂) * (Real.log (c₁ * (2 : ℝ) ^ m) / (c₁ * (2 : ℝ) ^ m)) := by
    ext m
    field_simp [hc₁.ne', hc₂.ne']
  rw [hscale]
  simpa only [mul_zero] using h2.const_mul (c₁ / c₂)

private lemma trajectory_concentration_bound_flow_of_energy_zero {n p m : ℕ} [NeZero n]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {sde : ControlledItoSDE n p m}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {T : ℝ≥0} {X : Fin n → ℝ≥0 → Ω → ℝ} {y : Ω → ℝ → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ i : Fin n,
      IsFilteredMultiItoProcess ℱ B P (X i) (fun ω ↦ X i 0 ω)
        (fun t ω ↦ sde.f (t : ℝ) (stateAt X t ω) (sde.u (t : ℝ)) i)
        (fun j t ω ↦ sde.g (t : ℝ) (stateAt X t ω) i j))
    (hflow : AdaptedDeterministicFlow sde ℱ P T X y)
    {σ : ℝ} (hg : HasUniformDiffusionBound sde T σ)
    {c : ℝ → ℝ} {M Mdot : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Jf : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → Matrix (Fin n) (Fin n) ℝ}
    (hcon : IsTimeVaryingContracting sde T c M Mdot Jf)
    (hΨ0 : scaledDiffusionEnergy M σ c (T : ℝ) = 0)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 - δ ≤ P.real {ω | ∀ t ≤ T, (M (t : ℝ)).weightedNorm (stateAt X t ω - y ω (t : ℝ)) ≤
      trajectoryTubeRadius (n := n) M σ c δ ε (T : ℝ) (t : ℝ)} := by
  have hB := (hX ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩).isFilteredIndepPreBrownian
  have hprob := hB.isProbabilityMeasure
  have hrad0 (t : ℝ≥0) : trajectoryTubeRadius (n := n) M σ c δ ε (T : ℝ) (t : ℝ) = 0 := by
    simp [trajectoryTubeRadius_def, hΨ0]
  obtain ⟨hψ_cont, _, hint_T⟩ := continuousOn_rate_and_energy_integrable (σ := σ) hcon
  obtain ⟨Mψ, hMψ⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ_cont
  have hΨ_le (t : ℝ≥0) (ht : t ≤ T) : scaledDiffusionEnergy M σ c (t : ℝ) = 0 := by
    have hnn : 0 ≤ scaledDiffusionEnergy M σ c (t : ℝ) := by
      rw [scaledDiffusionEnergy_def]
      exact intervalIntegral.integral_nonneg t.coe_nonneg fun τ _ ↦
        mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    have hle : scaledDiffusionEnergy M σ c (t : ℝ) ≤ scaledDiffusionEnergy M σ c (T : ℝ) := by
      rw [scaledDiffusionEnergy_def, scaledDiffusionEnergy_def]
      exact intervalIntegral.integral_mono_interval le_rfl t.coe_nonneg
        (NNReal.coe_le_coe.mpr ht)
        (.of_forall fun τ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hint_T
    linarith
  have hX0_ae : ∀ᵐ ω ∂P, stateAt X 0 ω = y ω 0 := hflow.init.mono fun _ h ↦ h.symm
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hδ0 (by norm_num : (1 / 2 : ℝ) < 1)
  let kSeq (m : ℕ) : ℕ := 2 ^ (K + 1 + m)
  let c₁ : ℝ := (2 : ℝ) ^ (K + 1) / (1 - ε ^ 2) ^ ((n : ℝ) / 2)
  let c₂ : ℝ := ε * (2 : ℝ) ^ (K + 1) * Real.exp (-Mψ)
  have hc₁_pos : 0 < c₁ := by
    have : 0 < (1 - ε ^ 2) ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos (by nlinarith) _
    positivity
  have hc₂_pos : 0 < c₂ := by positivity
  let Bad (m : ℕ) : Set Ω :=
    {ω | ∃ t ≤ T, Real.log (c₁ * (2 : ℝ) ^ m) / (c₂ * (2 : ℝ) ^ m) <
      (M (t : ℝ)).weightedNorm (stateAt X t ω - y ω (t : ℝ))}
  have hBad_le (m : ℕ) : P (Bad m) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (K + 1 + m)) := by
    have hk_pos : (0 : ℝ) < (kSeq m : ℝ) := by positivity
    obtain ⟨hAM, hident⟩ :=
      amgfExpMultiplierFlow_isAffineMartingale hX hflow hg hcon (kSeq m : ℝ)
    let V : ℝ≥0 → Ω → ℝ := fun t ω ↦
      affineMartingaleTransformed
        (fun z t ↦ weightedSphericalAMGF (M t)
          ((kSeq m : ℝ) * Real.exp (-cumulativeContractionRate c t)) z)
        (fun t ↦ (1 / 2 : ℝ) * (kSeq m : ℝ) ^ 2 * effectiveDiffusionBound M σ t ^ 2 *
          Real.exp (-2 * cumulativeContractionRate c t))
        (fun _ ↦ 0) (T : ℝ) (stateAt X (min t T) ω - y ω ((min t T : ℝ≥0) : ℝ))
        ((min t T : ℝ≥0) : ℝ)
    let εNN : ℝ≥0 := ⟨(kSeq m : ℝ), hk_pos.le⟩
    have hεNN_ne : εNN ≠ 0 := by
      intro h0
      exact hk_pos.ne' (congrArg Subtype.val h0)
    have hville := hAM.supermartingale.mul_measure_exists_gt_le
      (.of_forall fun ω t ↦ hAM.transformed_nonneg (min_le_right t T) ω)
      hAM.ae_rightContinuous εNN
    have hV0_ae : V 0 =ᵐ[P] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hX0_ae] with ω hω
      have h0T : (∫ τ in (0 : ℝ)..(T : ℝ), (1 / 2 : ℝ) * (kSeq m : ℝ) ^ 2 *
            effectiveDiffusionBound M σ τ ^ 2 *
            Real.exp (-2 * cumulativeContractionRate c τ)) = 0 := by
        have hmul : (∫ τ in (0 : ℝ)..(T : ℝ), (1 / 2 : ℝ) * (kSeq m : ℝ) ^ 2 *
              effectiveDiffusionBound M σ τ ^ 2 *
              Real.exp (-2 * cumulativeContractionRate c τ)) =
            (1 / 2 : ℝ) * (kSeq m : ℝ) ^ 2 * scaledDiffusionEnergy M σ c (T : ℝ) := by
          simp only [scaledDiffusionEnergy_def, mul_assoc, intervalIntegral.integral_const_mul]
        rw [hmul, hΨ0, mul_zero]
      have hmin0 : min (0 : ℝ≥0) T = 0 := min_eq_left bot_le
      simp only [V, hmin0, NNReal.coe_zero, hω, sub_self,
        affineMartingaleTransformed_def, weightedSphericalAMGF_zero_vec,
        affineMartingaleMultiplier_def, h0T, Real.exp_zero, mul_one,
        zero_mul, intervalIntegral.integral_zero, add_zero]
    have hV0_int : (∫ ω, V 0 ω ∂P) = 1 := by
      rw [integral_congr_ae hV0_ae, integral_const, smul_eq_mul, probReal_univ, one_mul]
    rw [hV0_int, ENNReal.ofReal_one] at hville
    have hP_lt : P {ω | ∃ t : ℝ≥0, (kSeq m : ℝ) < V t ω} ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (K + 1 + m)) := by
      have hdiv : P {ω | ∃ t : ℝ≥0, (kSeq m : ℝ) < V t ω} ≤ 1 / (εNN : ℝ≥0∞) := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.coe_ne_zero.mpr hεNN_ne))
          (Or.inl ENNReal.coe_ne_top), mul_comm]
        exact hville
      refine hdiv.trans_eq ?_
      rw [ENNReal.ofReal_pow (by positivity) (K + 1 + m),
        ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
        ENNReal.ofReal_ofNat]
      have hcoe : (εNN : ℝ≥0∞) = (2 : ℝ≥0∞) ^ (K + 1 + m) := by
        dsimp only [εNN, kSeq]
        norm_cast
      rw [hcoe, one_div, ENNReal.inv_pow, ← one_div]
    have hBad_sub : Bad m ⊆ {ω | ∃ t : ℝ≥0, (kSeq m : ℝ) < V t ω} := by
      intro ω ⟨t, ht, hgt⟩
      refine ⟨t, lt_of_not_ge fun hle ↦ ?_⟩
      have ht_mem : (t : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
      have hpsd : (M (t : ℝ)).PosSemidef := (hcon.metric_posDef (t : ℝ) ht_mem).posSemidef
      have h1 : affineMartingaleTransformed
          (fun z t ↦ weightedSphericalAMGF (M t)
            ((kSeq m : ℝ) * Real.exp (-cumulativeContractionRate c t)) z)
          (fun t ↦ (1 / 2 : ℝ) * (kSeq m : ℝ) ^ 2 * effectiveDiffusionBound M σ t ^ 2 *
            Real.exp (-2 * cumulativeContractionRate c t))
          (fun _ ↦ 0) (T : ℝ) (stateAt X t ω - y ω (t : ℝ)) (t : ℝ) ≤ (kSeq m : ℝ) := by
        simpa only [V, min_eq_left ht] using hle
      rw [hident t ht ω, hΨ0, mul_zero, Real.exp_zero, one_mul, amgfExpMultiplierFlow_def,
        hΨ_le t ht, mul_zero, Real.exp_zero, one_mul] at h1
      have hlow := amgf_lower_bound hpsd hε0 hε1
        ((kSeq m : ℝ) * Real.exp (-cumulativeContractionRate c (t : ℝ)))
        (stateAt X t ω - y ω (t : ℝ))
      have hle_prod := hlow.trans h1
      have h1eps : 0 < (1 - ε ^ 2) ^ ((n : ℝ) / 2) :=
        Real.rpow_pos_of_pos (by nlinarith) _
      have habs : |(kSeq m : ℝ) * Real.exp (-cumulativeContractionRate c (t : ℝ))| =
          (kSeq m : ℝ) * Real.exp (-cumulativeContractionRate c (t : ℝ)) :=
        abs_of_pos (mul_pos hk_pos (Real.exp_pos _))
      rw [habs] at hle_prod
      have hexp_le :
          Real.exp (ε * ((kSeq m : ℝ) * Real.exp (-cumulativeContractionRate c (t : ℝ))) *
            (M (t : ℝ)).weightedNorm (stateAt X t ω - y ω (t : ℝ))) ≤
          c₁ * (2 : ℝ) ^ m := by
        have hk_cast : (kSeq m : ℝ) = (2 : ℝ) ^ (K + 1) * (2 : ℝ) ^ m := by
          dsimp only [kSeq]; push_cast; rw [pow_add]
        rw [mul_comm, ← le_div_iff₀ h1eps] at hle_prod
        convert hle_prod using 1
        dsimp only [c₁]
        rw [hk_cast]
        ring
      have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
      rw [Real.log_exp] at hlog
      have hψ_bound : -Mψ ≤ -cumulativeContractionRate c (t : ℝ) := by
        have habs_ψ : |cumulativeContractionRate c (t : ℝ)| ≤ Mψ := by
          simpa [Real.norm_eq_abs] using hMψ (t : ℝ) ht_mem
        linarith [(abs_le.mp habs_ψ).2]
      have hk_cast : (kSeq m : ℝ) = (2 : ℝ) ^ (K + 1) * (2 : ℝ) ^ m := by
        dsimp only [kSeq]; push_cast; rw [pow_add]
      have hden_pos : 0 < c₂ * (2 : ℝ) ^ m := by positivity
      have hle_div : (M (t : ℝ)).weightedNorm (stateAt X t ω - y ω (t : ℝ)) ≤
          Real.log (c₁ * (2 : ℝ) ^ m) / (c₂ * (2 : ℝ) ^ m) := by
        rw [le_div_iff₀ hden_pos]
        calc (M (t : ℝ)).weightedNorm (stateAt X t ω - y ω (t : ℝ)) * (c₂ * (2 : ℝ) ^ m)
            = (M (t : ℝ)).weightedNorm (stateAt X t ω - y ω (t : ℝ)) *
                (ε * (kSeq m : ℝ) * Real.exp (-Mψ)) := by
              dsimp only [c₂]; rw [hk_cast]; ring
          _ ≤ (M (t : ℝ)).weightedNorm (stateAt X t ω - y ω (t : ℝ)) *
                (ε * (kSeq m : ℝ) * Real.exp (-cumulativeContractionRate c (t : ℝ))) := by
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hψ_bound) (by positivity))
                (Matrix.weightedNorm_nonneg _ _)
          _ = ε * ((kSeq m : ℝ) * Real.exp (-cumulativeContractionRate c (t : ℝ))) *
                (M (t : ℝ)).weightedNorm (stateAt X t ω - y ω (t : ℝ)) := by ring
          _ ≤ Real.log (c₁ * (2 : ℝ) ^ m) := hlog
      linarith
    exact (measure_mono hBad_sub).trans hP_lt
  have hUnion_le : P (⋃ m : ℕ, Bad m) ≤ ENNReal.ofReal δ := by
    have hsum : (∑' m : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (K + 1 + m))) =
        ENNReal.ofReal ((1 / 2 : ℝ) ^ K) := by
      have hterm (m : ℕ) : ENNReal.ofReal ((1 / 2 : ℝ) ^ (K + 1 + m)) =
          ENNReal.ofReal ((1 / 2 : ℝ) ^ (K + 1)) * (ENNReal.ofReal (1 / 2 : ℝ)) ^ m := by
        rw [pow_add, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity) m]
      simp_rw [hterm, ENNReal.tsum_mul_left]
      have hgeom : (∑' m : ℕ, (ENNReal.ofReal (1 / 2 : ℝ)) ^ m) = 2 := by
        rw [ENNReal.tsum_geometric, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
        norm_num
      rw [hgeom, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [pow_succ]
      ring
    calc P (⋃ m : ℕ, Bad m)
        ≤ ∑' m : ℕ, P (Bad m) := measure_iUnion_le Bad
      _ ≤ ∑' m : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (K + 1 + m)) := tsum_le_tsum hBad_le
      _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ K) := hsum
      _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hK.le
  let GoodAll : Set Ω := {ω | ∀ t ≤ T, (M (t : ℝ)).weightedNorm (stateAt X t ω - y ω (t : ℝ)) ≤ 0}
  have hcompl_sub : GoodAllᶜ ⊆ ⋃ m : ℕ, Bad m := by
    intro ω hω
    simp only [GoodAll, mem_compl_iff, mem_ofPred_eq, not_forall, not_le] at hω
    obtain ⟨t, ht, hpos⟩ := hω
    have hlim := tendsto_log_div_two_pow_atTop c₁ c₂ hc₁_pos hc₂_pos
    obtain ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds hpos)).exists
    exact mem_iUnion.mpr ⟨m, t, ht, hm⟩
  have hGoodAllc_real : P.real GoodAllᶜ ≤ δ := by
    calc P.real GoodAllᶜ ≤ P.real (⋃ m : ℕ, Bad m) := measureReal_mono hcompl_sub
      _ = (P (⋃ m : ℕ, Bad m)).toReal := Measure.real_def P _
      _ ≤ (ENNReal.ofReal δ).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hUnion_le
      _ = δ := ENNReal.toReal_ofReal hδ0.le
  have huniv_le : (1 : ℝ≥0∞) ≤ P GoodAll + P GoodAllᶜ := by
    calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
      _ = P (GoodAll ∪ GoodAllᶜ) := by rw [Set.union_compl_self]
      _ ≤ P GoodAll + P GoodAllᶜ := measure_union_le GoodAll GoodAllᶜ
  have huniv_real : 1 ≤ P.real GoodAll + P.real GoodAllᶜ := by
    have h1 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top P GoodAll, measure_ne_top P GoodAllᶜ⟩) huniv_le
    rwa [ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top P GoodAll)
      (measure_ne_top P GoodAllᶜ)] at h1
  have hGood_eq : {ω | ∀ t ≤ T, (M (t : ℝ)).weightedNorm (stateAt X t ω - y ω (t : ℝ)) ≤
      trajectoryTubeRadius (n := n) M σ c δ ε (T : ℝ) (t : ℝ)} = GoodAll := by
    ext ω
    simp [GoodAll, hrad0]
  rw [hGood_eq]
  linarith

end TrajectoryBoundHelpers

/-- Uniform trajectory-level concentration bound along an `AdaptedDeterministicFlow` `y` on
`[0, T]`: under `HasUniformDiffusionBound` and `IsTimeVaryingContracting`, for any `[NeZero n]`,
`δ ∈ (0, 1)`, and `ε ∈ (0, 1)`,
`P(∀ t ≤ T, ‖X_t - y_t‖_{M_t} ≤ trajectoryTubeRadius M σ c δ ε T t) ≥ 1 - δ`. -/
theorem trajectory_concentration_bound_flow {n p m : ℕ} [NeZero n] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {sde : ControlledItoSDE n p m}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {T : ℝ≥0} {X : Fin n → ℝ≥0 → Ω → ℝ} {y : Ω → ℝ → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ i : Fin n,
      IsFilteredMultiItoProcess ℱ B P (X i) (fun ω ↦ X i 0 ω)
        (fun t ω ↦ sde.f (t : ℝ) (stateAt X t ω) (sde.u (t : ℝ)) i)
        (fun j t ω ↦ sde.g (t : ℝ) (stateAt X t ω) i j))
    (hflow : AdaptedDeterministicFlow sde ℱ P T X y)
    {σ : ℝ} (hg : HasUniformDiffusionBound sde T σ)
    {c : ℝ → ℝ} {M Mdot : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Jf : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → Matrix (Fin n) (Fin n) ℝ}
    (hcon : IsTimeVaryingContracting sde T c M Mdot Jf)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 - δ ≤ P.real {ω | ∀ t ≤ T, (M (t : ℝ)).weightedNorm (stateAt X t ω - y ω (t : ℝ)) ≤
      trajectoryTubeRadius (n := n) M σ c δ ε (T : ℝ) (t : ℝ)} := by
  have hB := (hX ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩).isFilteredIndepPreBrownian
  have hprob := hB.isProbabilityMeasure
  have hΨT_nn : 0 ≤ scaledDiffusionEnergy M σ c (T : ℝ) := by
    rw [scaledDiffusionEnergy_def]
    exact intervalIntegral.integral_nonneg T.coe_nonneg fun τ _ ↦
      mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  rcases hΨT_nn.eq_or_lt with hΨ0 | hΨT_pos
  · exact trajectory_concentration_bound_flow_of_energy_zero hX hflow hg hcon hΨ0.symm hδ0 hε0 hε1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have heps1_pos : 0 < epsOne ε := epsOne_pos hε0 hε1
  have heps2_pos : 0 < epsTwo ε := epsTwo_pos hε0
  have hlogδ_pos : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ0 hδ1)
  let Qrad : ℝ := epsOne ε * (n : ℝ) + epsTwo ε * Real.log (1 / δ)
  have hQrad_pos : 0 < Qrad := by positivity
  let R : ℝ := Real.sqrt Qrad
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hQrad_pos
  have hR_sq : R ^ 2 = Qrad := Real.sq_sqrt hQrad_pos.le
  let sqrtΨT : ℝ := Real.sqrt (scaledDiffusionEnergy M σ c (T : ℝ))
  have hsqrtΨT_pos : 0 < sqrtΨT := Real.sqrt_pos.mpr hΨT_pos
  have hsqrtΨT_sq : sqrtΨT ^ 2 = scaledDiffusionEnergy M σ c (T : ℝ) :=
    Real.sq_sqrt hΨT_pos.le
  let lam : ℝ := ε * R / sqrtΨT
  have hlam_pos : 0 < lam := by positivity
  have h1eps_pos : 0 < (1 - ε ^ 2) ^ ((n : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by nlinarith) _
  let BBar : ℝ := (1 - ε ^ 2) ^ ((n : ℝ) / 2) * Real.exp (ε * lam * sqrtΨT * R)
  have hBBar_pos : 0 < BBar := mul_pos h1eps_pos (Real.exp_pos _)
  obtain ⟨hAM, hident⟩ := amgfExpMultiplierFlow_isAffineMartingale hX hflow hg hcon lam
  have hX0_ae : ∀ᵐ ω ∂P, stateAt X 0 ω = y ω 0 := hflow.init.mono fun _ h ↦ h.symm
  have hsub := affineMartingale_sublevel_prob_of_init_eq hAM (B₀ := 1) hBBar_pos
    (hX0_ae.mono fun ω hω ↦ by simp [hω, weightedSphericalAMGF_zero_vec])
  have hnum : (1 * affineMartingaleMultiplier
        (fun t ↦ (1 / 2 : ℝ) * lam ^ 2 * effectiveDiffusionBound M σ t ^ 2 *
          Real.exp (-2 * cumulativeContractionRate c t)) (T : ℝ) 0 +
      ∫ τ in (0 : ℝ)..(T : ℝ), (0 : ℝ) * affineMartingaleMultiplier
        (fun t ↦ (1 / 2 : ℝ) * lam ^ 2 * effectiveDiffusionBound M σ t ^ 2 *
          Real.exp (-2 * cumulativeContractionRate c t)) (T : ℝ) τ) =
      Real.exp ((1 / 2 : ℝ) * lam ^ 2 * scaledDiffusionEnergy M σ c (T : ℝ)) := by
    have h0T : (∫ τ in (0 : ℝ)..(T : ℝ), (1 / 2 : ℝ) * lam ^ 2 *
          effectiveDiffusionBound M σ τ ^ 2 *
          Real.exp (-2 * cumulativeContractionRate c τ)) =
        (1 / 2 : ℝ) * lam ^ 2 * scaledDiffusionEnergy M σ c (T : ℝ) := by
      simp only [scaledDiffusionEnergy_def, mul_assoc, intervalIntegral.integral_const_mul]
    simp only [affineMartingaleMultiplier_def, h0T, one_mul, zero_mul,
      intervalIntegral.integral_zero, add_zero]
  rw [hnum] at hsub
  have hratio :
      Real.exp ((1 / 2 : ℝ) * lam ^ 2 * scaledDiffusionEnergy M σ c (T : ℝ)) / BBar = δ := by
    have hBBar_exp : BBar =
        Real.exp (((n : ℝ) / 2) * Real.log (1 - ε ^ 2) + ε * lam * sqrtΨT * R) := by
      dsimp only [BBar]
      rw [Real.rpow_def_of_pos (by nlinarith : 0 < 1 - ε ^ 2), ← Real.exp_add]
      congr 1
      ring
    rw [hBBar_exp, ← Real.exp_sub]
    have hlog1 : Real.log (1 - ε ^ 2) = -Real.log (1 / (1 - ε ^ 2)) := by
      rw [one_div, Real.log_inv, neg_neg]
    have harg : (1 / 2 : ℝ) * lam ^ 2 * scaledDiffusionEnergy M σ c (T : ℝ) -
        (((n : ℝ) / 2) * Real.log (1 - ε ^ 2) + ε * lam * sqrtΨT * R) = Real.log δ := by
      have hterm1 :
          (1 / 2 : ℝ) * lam ^ 2 * scaledDiffusionEnergy M σ c (T : ℝ) =
            (1 / 2 : ℝ) * ε ^ 2 * Qrad := by
        dsimp only [lam]
        rw [div_pow, mul_pow, ← hsqrtΨT_sq, hR_sq]
        field_simp [hsqrtΨT_pos.ne']
      have hterm2 :
          ε * lam * sqrtΨT * R = ε ^ 2 * Qrad := by
        dsimp only [lam]
        rw [← hR_sq]
        field_simp [hsqrtΨT_pos.ne']
      rw [hterm1, hterm2, hlog1]
      dsimp only [Qrad]
      rw [epsOne_def, epsTwo_def]
      field_simp [hε0.ne']
      simp only [one_div, Real.log_inv]
      ring
    rw [harg, Real.exp_log hδ0]
  rw [hratio] at hsub
  obtain ⟨_, _, hint_T⟩ := continuousOn_rate_and_energy_integrable (σ := σ) hcon
  have hevent_sub :
      {ω | ∀ t ≤ T, affineMartingaleTransformed
        (fun z t ↦ weightedSphericalAMGF (M t) (lam * Real.exp (-cumulativeContractionRate c t)) z)
        (fun t ↦ (1 / 2 : ℝ) * lam ^ 2 * effectiveDiffusionBound M σ t ^ 2 *
          Real.exp (-2 * cumulativeContractionRate c t))
        (fun _ ↦ 0) (T : ℝ) (stateAt X t ω - y ω (t : ℝ)) (t : ℝ) ≤ BBar} ⊆
      {ω | ∀ t ≤ T, (M (t : ℝ)).weightedNorm (stateAt X t ω - y ω (t : ℝ)) ≤
        trajectoryTubeRadius (n := n) M σ c δ ε (T : ℝ) (t : ℝ)} := by
    intro ω hω t ht
    have ht_mem : (t : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
    have hpsd : (M (t : ℝ)).PosSemidef := (hcon.metric_posDef (t : ℝ) ht_mem).posSemidef
    have hΨt_le : scaledDiffusionEnergy M σ c (t : ℝ) ≤ scaledDiffusionEnergy M σ c (T : ℝ) := by
      rw [scaledDiffusionEnergy_def, scaledDiffusionEnergy_def]
      exact intervalIntegral.integral_mono_interval le_rfl t.coe_nonneg
        (NNReal.coe_le_coe.mpr ht)
        (.of_forall fun τ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hint_T
    have h1 := hω t ht
    rw [hident t ht ω, amgfExpMultiplierFlow_def] at h1
    have hmult_ge : 1 ≤ Real.exp ((1 / 2 : ℝ) * lam ^ 2 * scaledDiffusionEnergy M σ c (T : ℝ)) *
        Real.exp (-(1 / 2 : ℝ) * lam ^ 2 * scaledDiffusionEnergy M σ c (t : ℝ)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [sq_nonneg lam])
    have hw_le : weightedSphericalAMGF (M (t : ℝ))
          (lam * Real.exp (-cumulativeContractionRate c (t : ℝ)))
          (stateAt X t ω - y ω (t : ℝ)) ≤ BBar := by
      calc weightedSphericalAMGF (M (t : ℝ))
              (lam * Real.exp (-cumulativeContractionRate c (t : ℝ)))
              (stateAt X t ω - y ω (t : ℝ))
          ≤ (Real.exp ((1 / 2 : ℝ) * lam ^ 2 * scaledDiffusionEnergy M σ c (T : ℝ)) *
                Real.exp (-(1 / 2 : ℝ) * lam ^ 2 * scaledDiffusionEnergy M σ c (t : ℝ))) *
              weightedSphericalAMGF (M (t : ℝ))
                (lam * Real.exp (-cumulativeContractionRate c (t : ℝ)))
                (stateAt X t ω - y ω (t : ℝ)) :=
            le_mul_of_one_le_left (weightedSphericalAMGF_nonneg _ _ _) hmult_ge
        _ ≤ BBar := by linarith
    have hlow := amgf_lower_bound hpsd hε0 hε1
      (lam * Real.exp (-cumulativeContractionRate c (t : ℝ))) (stateAt X t ω - y ω (t : ℝ))
    have habs : |lam * Real.exp (-cumulativeContractionRate c (t : ℝ))| =
        lam * Real.exp (-cumulativeContractionRate c (t : ℝ)) :=
      abs_of_pos (mul_pos hlam_pos (Real.exp_pos _))
    rw [habs] at hlow
    have hexp_le :
        Real.exp (ε * (lam * Real.exp (-cumulativeContractionRate c (t : ℝ))) *
          (M (t : ℝ)).weightedNorm (stateAt X t ω - y ω (t : ℝ))) ≤
        Real.exp (ε * lam * sqrtΨT * R) := by
      have hprod := hlow.trans hw_le
      dsimp only [BBar] at hprod
      exact (mul_le_mul_iff_of_pos_left h1eps_pos).mp hprod
    have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
    rw [Real.log_exp, Real.log_exp] at hlog
    have hεlam_pos : 0 < ε * lam := mul_pos hε0 hlam_pos
    have hmul_le : (ε * lam) * (Real.exp (-cumulativeContractionRate c (t : ℝ)) *
          (M (t : ℝ)).weightedNorm (stateAt X t ω - y ω (t : ℝ))) ≤
        (ε * lam) * (sqrtΨT * R) := by linarith
    have hstep := (mul_le_mul_iff_of_pos_left hεlam_pos).mp hmul_le
    have hnorm_le : (M (t : ℝ)).weightedNorm (stateAt X t ω - y ω (t : ℝ)) ≤
        Real.exp (cumulativeContractionRate c (t : ℝ)) * sqrtΨT * R := by
      have h1 := mul_le_mul_of_nonneg_left hstep
        (Real.exp_pos (cumulativeContractionRate c (t : ℝ))).le
      have hcancel : Real.exp (cumulativeContractionRate c (t : ℝ)) *
          (Real.exp (-cumulativeContractionRate c (t : ℝ)) *
            (M (t : ℝ)).weightedNorm (stateAt X t ω - y ω (t : ℝ))) =
          (M (t : ℝ)).weightedNorm (stateAt X t ω - y ω (t : ℝ)) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      linarith
    have hrad_eq : Real.exp (cumulativeContractionRate c (t : ℝ)) * sqrtΨT * R =
        trajectoryTubeRadius (n := n) M σ c δ ε (T : ℝ) (t : ℝ) := by
      rw [trajectoryTubeRadius_def]
      have hexp_sqrt : Real.exp (cumulativeContractionRate c (t : ℝ)) =
          Real.sqrt (Real.exp (2 * cumulativeContractionRate c (t : ℝ))) := by
        rw [show 2 * cumulativeContractionRate c (t : ℝ) =
            cumulativeContractionRate c (t : ℝ) + cumulativeContractionRate c (t : ℝ) by ring,
          Real.exp_add, ← sq, Real.sqrt_sq (Real.exp_pos _).le]
      rw [hexp_sqrt]
      dsimp only [sqrtΨT, R, Qrad]
      rw [← Real.sqrt_mul (Real.exp_pos _).le,
        ← Real.sqrt_mul (mul_nonneg (Real.exp_pos _).le hΨT_pos.le)]
    rwa [hrad_eq] at hnorm_le
  exact hsub.trans (measureReal_mono hevent_sub)

/-- Under `HasUniformDiffusionBound` and `IsTimeVaryingContracting`, for any `[NeZero n]`,
`δ ∈ (0, 1)`, and `ε ∈ (0, 1)`, the stochastic trajectory `X_t` stays uniformly within the
probabilistic tube around `x_t` on `[0, T]`:
`P(∀ t ≤ T, ‖X_t - x_t‖_{M_t} ≤ trajectoryTubeRadius M σ c δ ε T t) ≥ 1 - δ`. -/
theorem trajectory_concentration_bound {n p m : ℕ} [NeZero n] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {sde : ControlledItoSDE n p m}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {T : ℝ≥0} {X₀ : EuclideanSpace ℝ (Fin n)} {X : Fin n → ℝ≥0 → Ω → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hassoc : AssociatedTrajectories sde ℱ B P T X₀ X x)
    {σ : ℝ} (hg : HasUniformDiffusionBound sde T σ)
    {c : ℝ → ℝ} {M Mdot : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Jf : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → Matrix (Fin n) (Fin n) ℝ}
    (hcon : IsTimeVaryingContracting sde T c M Mdot Jf)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsTrajectoryConcentrationBound P T M X x δ
      (fun t ↦ trajectoryTubeRadius (n := n) M σ c δ ε (T : ℝ) (t : ℝ)) := by
  have hX0_ae (i : Fin n) : X i 0 =ᵐ[P] fun _ ↦ X₀ i := (hassoc.ito_coord i).zero_ae_eq
  have hX : ∀ i : Fin n,
      IsFilteredMultiItoProcess ℱ B P (X i) (fun ω ↦ X i 0 ω)
        (fun t ω ↦ sde.f (t : ℝ) (stateAt X t ω) (sde.u (t : ℝ)) i)
        (fun j t ω ↦ sde.g (t : ℝ) (stateAt X t ω) i j) := fun i ↦
    (hassoc.ito_coord i).congr_ae (hassoc.ito_coord i).isStronglyPredictable_X
      (hassoc.ito_coord i).isStronglyPredictable_drift
      (fun j ↦ ((hassoc.ito_coord i).locallyBrownianIntegrable_diff j).isStronglyPredictable)
      (.of_forall fun _ _ ↦ rfl) (hX0_ae i).symm
      (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ rfl)
      (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ rfl)
  have hflow : AdaptedDeterministicFlow sde ℱ P T X (fun _ t ↦ x t) := by
    refine ⟨?_, fun _ t ht ↦ hassoc.det_deriv t ht, fun _ ↦ hassoc.det_deriv_cont,
      fun _ _ ↦ stronglyMeasurable_const⟩
    filter_upwards [ae_all_iff.mpr hX0_ae] with ω hω
    ext i
    simp [stateAt_apply, hω i, hassoc.det_init]
  rw [isTrajectoryConcentrationBound_iff]
  exact trajectory_concentration_bound_flow hX hflow hg hcon hδ0 hδ1 hε0 hε1

end Papers.arxiv_2604_01403
