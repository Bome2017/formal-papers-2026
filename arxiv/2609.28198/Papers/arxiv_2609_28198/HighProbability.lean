module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian E. Häggblom, "Gaussian
   Critical-Threshold Instability in Real Phase Retrieval", arXiv:2609.28198,
   https://arxiv.org/abs/2609.28198. Original paper copyright (c) 2026 Christian E. Häggblom,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28198.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Moments.Variance
import Papers.arxiv_2609_28198.CentralLinearization
import Papers.arxiv_2609_28198.Combinatorics
import Papers.arxiv_2609_28198.CriticalThreshold
import Papers.arxiv_2609_28198.OverlapProfile
import Papers.arxiv_2609_28198.SquareHardEdge

/-!
# High-Probability Gaussian Instability and Typical Exponential Rate (Section 9.5)

This module proves the headline results of Section 9.5 of Christian E. Häggblom,
"Gaussian Critical-Threshold Instability in Real Phase Retrieval" (`arXiv:2609.28198`):

* `high_probability_gaussian_instability` (Theorem `thm:high-probability-gaussian-instability`,
  `eq:hp-omega` and `eq:hp-normalized`): for every sequence `w_M → ∞` with `w_M = e^{o(M)}`,
  both `ω(A) ≤ w_M / (√M K_M)` and `ω(A) / max_k ‖A_k‖₂ ≤ w_M / (M K_M)` hold with probability
  tending to `1`.
* `typical_exponential_rate` (Corollary `cor:typical-exponential-rate`): matching two-sided
  high-probability envelope `1 / (w_M √M K_M) ≤ ω(A) ≤ w_M / (√M K_M)` and convergence in
  probability `-(1 / M) log ω(A) → log 4`.
* `high_probability_witness`: concrete non-vacuity instantiation of the sequence hypotheses with
  `w M = M + 1`.
-/

public section

namespace Papers.arxiv_2609_28198

open scoped BigOperators ENNReal Matrix Topology
open MeasureTheory ProbabilityTheory TauCeti.Probability

section Helpers

private lemma measureReal_mono_ae' {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {s t : Set Ω}
    (h : ∀ᵐ ω ∂μ, ω ∈ s → ω ∈ t) : μ.real s ≤ μ.real t := by
  rw [Measure.real_def, Measure.real_def]
  exact ENNReal.toReal_mono (measure_ne_top μ t) (measure_mono_ae h)

private lemma measurable_maxRowNorm' {N M : ℕ} (hN : 0 < N) :
    Measurable (fun A : Matrix (Fin N) (Fin M) ℝ ↦ maxRowNorm A) := by
  have hfun : (fun A : Matrix (Fin N) (Fin M) ℝ ↦ maxRowNorm A) =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
        (fun (k : Fin N) (A : Matrix (Fin N) (Fin M) ℝ) ↦ ‖WithLp.toLp 2 (A k)‖) := by
    ext A; rw [maxRowNorm_eq_sup' hN A, Finset.sup'_apply]
  rw [hfun]
  refine Finset.measurable_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) fun k _ ↦ ?_
  have hnorm : (fun A : Matrix (Fin N) (Fin M) ℝ ↦ ‖WithLp.toLp 2 (A k)‖) =
      fun A ↦ Real.sqrt (∑ j : Fin M, (A k j) ^ 2) := by
    ext A; rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs]
  rw [hnorm]
  exact Real.continuous_sqrt.measurable.comp
    (Finset.measurable_sum _ fun j _ ↦
      ((measurable_pi_apply j).comp (measurable_pi_apply k)).pow_const 2)

private lemma tendsto_mul_sqrt_div_K_M_of_subexp {w : ℕ → ℝ}
    (hw_top : Filter.Tendsto w Filter.atTop Filter.atTop)
    (hw_subexp : Filter.Tendsto (fun M : ℕ ↦ Real.log (w M) / (M : ℝ))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun M : ℕ ↦ w M * Real.sqrt (M : ℝ) / (K_M M : ℝ))
      Filter.atTop (nhds 0) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hupper : Filter.Tendsto (fun M : ℕ ↦ 4 * (M : ℝ) ^ 2 * Real.exp (-Real.log 2 * (M : ℝ)))
      Filter.atTop (nhds 0) := by
    have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      ((Filter.tendsto_id.const_mul_atTop hlog2_pos).comp tendsto_natCast_atTop_atTop)
    have h1 : Filter.Tendsto
        (fun M : ℕ ↦ (4 / (Real.log 2) ^ 2) *
          (((Real.log 2 * (M : ℝ)) ^ 2) * Real.exp (-(Real.log 2 * (M : ℝ)))))
        Filter.atTop (nhds ((4 / (Real.log 2) ^ 2) * 0)) := h0.const_mul _
    rw [mul_zero] at h1
    refine h1.congr fun M ↦ ?_
    have hne : Real.log 2 ≠ 0 := hlog2_pos.ne'
    have hneg : -(Real.log 2 * (M : ℝ)) = -Real.log 2 * (M : ℝ) := by ring
    rw [hneg]
    field_simp [hne]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [hw_top.eventually_gt_atTop 0, Filter.eventually_ge_atTop 1] with M hw hM
    have hKpos : (0 : ℝ) < (K_M M : ℝ) := Nat.cast_pos.mpr (by
      rw [K_M_def]; exact Nat.choose_pos (by omega))
    positivity
  · filter_upwards [hw_top.eventually_gt_atTop 0,
      hw_subexp.eventually (Iic_mem_nhds hlog2_pos),
      Filter.eventually_ge_atTop 1] with M hw hlog hM
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hsqrt_le : Real.sqrt (M : ℝ) ≤ (M : ℝ) := by
      calc Real.sqrt (M : ℝ) ≤ Real.sqrt ((M : ℝ) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = (M : ℝ) := Real.sqrt_sq hMpos.le
    have hw_le : w M ≤ Real.exp (Real.log 2 * (M : ℝ)) := by
      have h1 : Real.log (w M) ≤ Real.log 2 * (M : ℝ) := (div_le_iff₀ hMpos).mp hlog
      calc w M = Real.exp (Real.log (w M)) := (Real.exp_log hw).symm
        _ ≤ Real.exp (Real.log 2 * (M : ℝ)) := Real.exp_le_exp.mpr h1
    have h4M : (4 : ℝ) ^ M = Real.exp (2 * Real.log 2 * (M : ℝ)) := by
      have h4 : (4 : ℝ) = Real.exp (2 * Real.log 2) := by
        rw [show (2 : ℝ) * Real.log 2 = ((2 : ℕ) : ℝ) * Real.log 2 by norm_num,
          ← Real.log_pow, Real.exp_log (by norm_num)]
        norm_num
      rw [h4, ← Real.exp_nat_mul]; congr 1; ring
    calc w M * Real.sqrt (M : ℝ) / (K_M M : ℝ)
        ≤ Real.exp (Real.log 2 * (M : ℝ)) * (M : ℝ) / ((4 : ℝ) ^ M / (4 * (M : ℝ))) :=
          div_le_div₀ (by positivity)
            (mul_le_mul hw_le hsqrt_le (Real.sqrt_nonneg _) (Real.exp_nonneg _))
            (by positivity) (K_M_bounds hM).1
      _ = 4 * (M : ℝ) ^ 2 *
            (Real.exp (Real.log 2 * (M : ℝ)) / Real.exp (2 * Real.log 2 * (M : ℝ))) := by
          rw [h4M]; field_simp [hMpos.ne', (Real.exp_pos _).ne']
      _ = 4 * (M : ℝ) ^ 2 * Real.exp (-Real.log 2 * (M : ℝ)) := by
          rw [← Real.exp_sub]; congr 2; ring

private lemma tendsto_tM_zero_of_subexp {w : ℕ → ℝ}
    (hw_top : Filter.Tendsto w Filter.atTop Filter.atTop)
    (hw_subexp : Filter.Tendsto (fun M : ℕ ↦ Real.log (w M) / (M : ℝ))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun M : ℕ ↦ w M / (K_M M : ℝ)) Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_mul_sqrt_div_K_M_of_subexp hw_top hw_subexp) ?_ ?_
  · filter_upwards [hw_top.eventually_gt_atTop 0, Filter.eventually_ge_atTop 1] with M hw hM
    have hKpos : (0 : ℝ) < (K_M M : ℝ) := Nat.cast_pos.mpr (by
      rw [K_M_def]; exact Nat.choose_pos (by omega))
    positivity
  · filter_upwards [hw_top.eventually_gt_atTop 0, Filter.eventually_ge_atTop 1] with M hw hM
    have hKpos : (0 : ℝ) < (K_M M : ℝ) := Nat.cast_pos.mpr (by
      rw [K_M_def]; exact Nat.choose_pos (by omega))
    have hsq1 : 1 ≤ Real.sqrt (M : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hM)
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hw.le hsq1) hKpos.le

/-- Chebyshev zero-probability bound for an `L²` random variable `Z`:
if `0 < E[Z]`, then `P(Z = 0) ≤ Var(Z) / (E[Z])²`. -/
private lemma measureReal_eq_zero_le_variance_div_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℝ}
    (hZ_meas : Measurable Z) (hZ_memLp : MemLp Z 2 μ)
    (hEZ_pos : 0 < ∫ ω, Z ω ∂μ) :
    μ.real {ω | Z ω = 0} ≤ ProbabilityTheory.variance Z μ / (∫ ω, Z ω ∂μ) ^ 2 := by
  set m : ℝ := ∫ ω, Z ω ∂μ
  let S : Set Ω := {ω | Z ω = 0}
  have hS_meas : MeasurableSet S := hZ_meas (measurableSet_singleton 0)
  have hvar_eq : ProbabilityTheory.variance Z μ = ∫ ω, (Z ω - m) ^ 2 ∂μ := by
    rw [ProbabilityTheory.variance_eq_integral hZ_meas.aemeasurable]
  have hint_sq : Integrable (fun ω ↦ (Z ω - m) ^ 2) μ := by
    have hsub : MemLp (fun ω ↦ Z ω - m) 2 μ := hZ_memLp.sub (memLp_const m)
    simpa [Real.norm_eq_abs, sq_abs] using hsub.integrable_sq
  have hind_int : Integrable (S.indicator (fun _ : Ω ↦ m ^ 2)) μ :=
    (integrable_const (m ^ 2)).indicator hS_meas
  have hpt : ∀ ω, S.indicator (fun _ : Ω ↦ m ^ 2) ω ≤ (Z ω - m) ^ 2 := fun ω ↦ by
    by_cases hω : ω ∈ S
    · simp only [Set.indicator_of_mem hω, S, Set.mem_ofPred_eq] at hω ⊢
      rw [hω]; ring_nf; exact le_rfl
    · simp only [Set.indicator_of_notMem hω]
      exact sq_nonneg _
  have hle : m ^ 2 * μ.real S ≤ ProbabilityTheory.variance Z μ := by
    rw [hvar_eq]
    calc m ^ 2 * μ.real S
        = ∫ ω, S.indicator (fun _ : Ω ↦ m ^ 2) ω ∂μ := by
            rw [integral_indicator_const (m ^ 2) hS_meas, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω, (Z ω - m) ^ 2 ∂μ := integral_mono hind_int hint_sq hpt
  rw [le_div_iff₀ (sq_pos_of_pos hEZ_pos)]
  linarith

private lemma measureReal_inter_ge_sub_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A B : Set Ω} (hB : MeasurableSet B) :
    μ.real A + μ.real B - 1 ≤ μ.real (A ∩ B) := by
  have hunion := measureReal_union_add_inter (μ := μ) hB (s := A)
  have hunion_le : μ.real (A ∪ B) ≤ 1 := by
    rw [Measure.real_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  linarith

private lemma measureReal_le_one' {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (S : Set Ω) :
    μ.real S ≤ 1 := by
  rw [Measure.real_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

private lemma measureReal_compl_eq_one_sub {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Set Ω} (hS : MeasurableSet S) :
    μ.real Sᶜ = 1 - μ.real S := by
  rw [Measure.real_def, Measure.real_def, prob_compl_eq_one_sub hS,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]

/-- Second-moment concentration: `P(Z_{t_M} > 0) → 1` for `t_M = w_M / K_M` with `w_M → ∞`
and `w_M = e^{o(M)}`. -/
private lemma measureReal_badMinorCount_pos_tendsto_one {w : ℕ → ℝ}
    (hw_top : Filter.Tendsto w Filter.atTop Filter.atTop)
    (hw_subexp : Filter.Tendsto (fun M : ℕ ↦ Real.log (w M) / (M : ℝ))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun M : ℕ ↦ (stdGaussianMatrix (2 * M - 1) M).real
        {A | 0 < badMinorCount M (w M / (K_M M : ℝ)) A})
      Filter.atTop (nhds 1) := by
  classical
  let η : ℝ := 1 / 4
  have hη0 : 0 < η := by norm_num
  have hη1 : η < 1 / 2 := by norm_num
  let tM : ℕ → ℝ := fun M ↦ w M / (K_M M : ℝ)
  have htM_pos_ev : ∀ᶠ M in Filter.atTop, 0 < tM M := by
    filter_upwards [hw_top.eventually_gt_atTop 0, Filter.eventually_ge_atTop 1] with M hw hM
    have hKpos : (0 : ℝ) < (K_M M : ℝ) := Nat.cast_pos.mpr (by
      rw [K_M_def]; exact Nat.choose_pos (by omega))
    exact div_pos hw hKpos
  have htM_zero : Filter.Tendsto tM Filter.atTop (nhds 0) :=
    tendsto_tM_zero_of_subexp hw_top hw_subexp
  have htM_sqrt_zero : Filter.Tendsto (fun M : ℕ ↦ tM M * Real.sqrt (M : ℝ))
      Filter.atTop (nhds 0) := by
    simpa only [tM, div_mul_eq_mul_div] using tendsto_mul_sqrt_div_K_M_of_subexp hw_top hw_subexp
  have hp_ratio : Filter.Tendsto (fun M : ℕ ↦ singleMinorProb M (tM M) / tM M)
      Filter.atTop (nhds 1) :=
    triangular_square_hard_edge htM_pos_ev htM_zero
  have hp_ge_half_ev : ∀ᶠ M in Filter.atTop, (1 / 2 : ℝ) * tM M ≤ singleMinorProb M (tM M) := by
    filter_upwards [htM_pos_ev,
      hp_ratio.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with M htM hrat
    have h1 := (lt_div_iff₀ htM).mp hrat
    linarith
  have hEZ_top : Filter.Tendsto (fun M : ℕ ↦ (K_M M : ℝ) * singleMinorProb M (tM M))
      Filter.atTop Filter.atTop := by
    have hprod : Filter.Tendsto
        (fun M : ℕ ↦ w M * (singleMinorProb M (tM M) / tM M))
        Filter.atTop Filter.atTop :=
      hw_top.atTop_mul_pos zero_lt_one hp_ratio
    refine hprod.congr' ?_
    filter_upwards [hw_top.eventually_gt_atTop 0, Filter.eventually_ge_atTop 1] with M hw hM
    have hKpos : (0 : ℝ) < (K_M M : ℝ) := Nat.cast_pos.mpr (by
      rw [K_M_def]; exact Nat.choose_pos (by omega))
    dsimp only [tM]
    field_simp [hw.ne', hKpos.ne']
  have hdiag_zero : Filter.Tendsto (fun M : ℕ ↦ 1 / ((K_M M : ℝ) * singleMinorProb M (tM M)))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hEZ_top
  obtain ⟨Cov, hCov, cov, hcov, hov_main, hov_s1⟩ := overlap_profile_bound
  have hnc_zero : Filter.Tendsto (fun M : ℕ ↦
      (1 / (K_M M : ℝ)) *
        ∑ s ∈ (Finset.Icc 1 (M - 1)).filter (fun s ↦ s ∉ centralOverlapSet η M),
          (overlapCount M s : ℝ) * ((M : ℝ) / (s : ℝ)))
      Filter.atTop (nhds 0) :=
    tendsto_noncentral_weighted_overlap_sum hη0 hη1
  have hs1_zero : Filter.Tendsto (fun M : ℕ ↦
      (overlapCount M 1 : ℝ) * (M : ℝ) *
        Real.log (Real.exp 1 / ((w M / (K_M M : ℝ)) * Real.sqrt (M : ℝ))) / (K_M M : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_overlap_s1_subexp (hw_top.eventually_ge_atTop 1) hw_subexp
  have hvar_ratio_zero : Filter.Tendsto (fun M : ℕ ↦
      ProbabilityTheory.variance (badMinorCount M (tM M)) (stdGaussianMatrix (2 * M - 1) M) /
        (∫ A, badMinorCount M (tM M) A ∂(stdGaussianMatrix (2 * M - 1) M)) ^ 2)
      Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M_c, hcentral⟩ := central_asymptotic_independence hη0 hη1 hw_top hw_subexp
      (ε / 4) (by positivity)
    have h1_ev := hdiag_zero.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 4))
    have hnc_mul := hnc_zero.const_mul (4 * Cov)
    rw [mul_zero] at hnc_mul
    have hs1_mul := hs1_zero.const_mul (4 * Cov)
    rw [mul_zero] at hs1_mul
    have h2_ev := hnc_mul.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 4))
    have h3_ev := hs1_mul.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 4))
    have h4_ev := htM_sqrt_zero.eventually (Iio_mem_nhds (lt_min hcov zero_lt_one))
    have hall := (Filter.eventually_ge_atTop (max M_c 5)).and <|
      htM_pos_ev.and <| hp_ge_half_ev.and <| h1_ev.and <| h2_ev.and <| h3_ev.and h4_ev
    rw [Filter.eventually_atTop] at hall
    obtain ⟨M₀, hM₀⟩ := hall
    refine ⟨M₀, fun M hM ↦ ?_⟩
    obtain ⟨hM_ge, htM_pos, hp_half, hdiag_lt, hnc_lt, hs1_lt, htsqrt_lt⟩ := hM₀ M hM
    have hM_c : M_c ≤ M := le_trans (le_max_left _ _) hM_ge
    have hM5 : 5 ≤ M := le_trans (le_max_right _ _) hM_ge
    have hM2 : 2 ≤ M := by omega
    have hM1 : 1 ≤ M := by omega
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
    have hsqM_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
    have hK_pos : (0 : ℝ) < (K_M M : ℝ) := Nat.cast_pos.mpr (by
      rw [K_M_def]; exact Nat.choose_pos (by omega))
    have hp_pos : 0 < singleMinorProb M (tM M) := lt_of_lt_of_le (by positivity) hp_half
    have ht_div_p_sq : (tM M) ^ 2 / (singleMinorProb M (tM M)) ^ 2 ≤ 4 := by
      rw [div_le_iff₀ (sq_pos_of_pos hp_pos)]
      have h2p : tM M ≤ 2 * singleMinorProb M (tM M) := by linarith
      nlinarith [sq_nonneg (2 * singleMinorProb M (tM M) - tM M)]
    have hEZ_eq : ∫ A, badMinorCount M (tM M) A ∂(stdGaussianMatrix (2 * M - 1) M) =
        (K_M M : ℝ) * singleMinorProb M (tM M) :=
      integral_badMinorCount_eq M (tM M)
    have hvar_nn : 0 ≤ ProbabilityTheory.variance (badMinorCount M (tM M))
        (stdGaussianMatrix (2 * M - 1) M) :=
      ProbabilityTheory.variance_nonneg _ _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hvar_nn (sq_nonneg _)), hEZ_eq]
    have hvar_bd := variance_badMinorCount_le hM1 (tM M)
    let S_all := Finset.Icc 1 (M - 1)
    let S_cent := S_all.filter (fun s ↦ s ∈ centralOverlapSet η M)
    let S_nc := S_all.filter (fun s ↦ s ∉ centralOverlapSet η M)
    have hsplit :
        ∑ s ∈ S_all, (overlapCount M s : ℝ) *
            (pairOverlapProb M s (tM M) - (singleMinorProb M (tM M)) ^ 2) =
          (∑ s ∈ S_cent, (overlapCount M s : ℝ) *
              (pairOverlapProb M s (tM M) - (singleMinorProb M (tM M)) ^ 2)) +
            (∑ s ∈ S_nc, (overlapCount M s : ℝ) *
              (pairOverlapProb M s (tM M) - (singleMinorProb M (tM M)) ^ 2)) :=
      (Finset.sum_filter_add_sum_filter_not S_all (fun s ↦ s ∈ centralOverlapSet η M) _).symm
    have hcent_bd :
        ∑ s ∈ S_cent, (overlapCount M s : ℝ) *
            (pairOverlapProb M s (tM M) - (singleMinorProb M (tM M)) ^ 2) ≤
          (ε / 4) * (K_M M : ℝ) * (singleMinorProb M (tM M)) ^ 2 := by
      calc ∑ s ∈ S_cent, (overlapCount M s : ℝ) *
              (pairOverlapProb M s (tM M) - (singleMinorProb M (tM M)) ^ 2)
          ≤ ∑ s ∈ S_cent, (overlapCount M s : ℝ) *
              ((ε / 4) * (singleMinorProb M (tM M)) ^ 2) := by
            refine Finset.sum_le_sum fun s hs ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            exact (le_abs_self _).trans (hcentral M s hM_c (Finset.mem_filter.mp hs).2)
        _ = (∑ s ∈ S_cent, (overlapCount M s : ℝ)) *
              ((ε / 4) * (singleMinorProb M (tM M)) ^ 2) := (Finset.sum_mul _ _ _).symm
        _ ≤ (K_M M : ℝ) * ((ε / 4) * (singleMinorProb M (tM M)) ^ 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hle_all : ∑ s ∈ S_cent, (overlapCount M s : ℝ) ≤
                ∑ s ∈ S_all, (overlapCount M s : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ ↦ Nat.cast_nonneg _
            have hsum_Icc : ∑ s ∈ S_all, (overlapCount M s : ℝ) = (K_M M : ℝ) - 1 := by
              have hK1 : 1 ≤ K_M M := by rw [K_M_def]; exact Nat.choose_pos (by omega)
              have hcast : ((∑ s ∈ S_all, overlapCount M s : ℕ) : ℝ) =
                  ((K_M M - 1 : ℕ) : ℝ) := by exact_mod_cast sum_overlapCount_Icc_eq hM1
              rwa [Nat.cast_sum, Nat.cast_sub hK1, Nat.cast_one] at hcast
            linarith
        _ = (ε / 4) * (K_M M : ℝ) * (singleMinorProb M (tM M)) ^ 2 := by ring
    have h1_not_cent : (1 : ℕ) ∉ centralOverlapSet η M := by
      rw [mem_centralOverlapSet]; intro h
      have hM5R : (5 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM5
      dsimp only [η] at h
      norm_num at h
      linarith [h.1]
    have h1_mem_nc : (1 : ℕ) ∈ S_nc :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, h1_not_cent⟩
    have ht_le_cov : tM M ≤ cov / Real.sqrt (M : ℝ) :=
      (le_div_iff₀ hsqM_pos).mpr (lt_of_lt_of_le htsqrt_lt (min_le_left _ _)).le
    have htsqrt_le_one : tM M * Real.sqrt (M : ℝ) ≤ 1 :=
      (lt_of_lt_of_le htsqrt_lt (min_le_right _ _)).le
    have hnc_bd :
        ∑ s ∈ S_nc, (overlapCount M s : ℝ) *
            (pairOverlapProb M s (tM M) - (singleMinorProb M (tM M)) ^ 2) ≤
          Cov * (tM M) ^ 2 *
            ((overlapCount M 1 : ℝ) * (M : ℝ) *
                Real.log (Real.exp 1 / (tM M * Real.sqrt (M : ℝ))) +
              ∑ s ∈ S_nc, (overlapCount M s : ℝ) * ((M : ℝ) / (s : ℝ))) := by
      have hdrop :
          ∑ s ∈ S_nc, (overlapCount M s : ℝ) *
              (pairOverlapProb M s (tM M) - (singleMinorProb M (tM M)) ^ 2) ≤
            ∑ s ∈ S_nc, (overlapCount M s : ℝ) * pairOverlapProb M s (tM M) :=
        Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (singleMinorProb M (tM M))])
            (Nat.cast_nonneg _)
      refine hdrop.trans ?_
      rw [← Finset.add_sum_erase _ _ h1_mem_nc]
      have hs1_term : (overlapCount M 1 : ℝ) * pairOverlapProb M 1 (tM M) ≤
          Cov * (tM M) ^ 2 * ((overlapCount M 1 : ℝ) * (M : ℝ) *
            Real.log (Real.exp 1 / (tM M * Real.sqrt (M : ℝ)))) := by
        have hq1 := hov_s1 M hM2 (tM M) htM_pos ht_le_cov
        have := mul_le_mul_of_nonneg_left hq1 (Nat.cast_nonneg (α := ℝ) (overlapCount M 1))
        linarith
      have hrest : ∑ s ∈ S_nc.erase 1, (overlapCount M s : ℝ) * pairOverlapProb M s (tM M) ≤
          Cov * (tM M) ^ 2 * ∑ s ∈ S_nc, (overlapCount M s : ℝ) * ((M : ℝ) / (s : ℝ)) := by
        calc ∑ s ∈ S_nc.erase 1, (overlapCount M s : ℝ) * pairOverlapProb M s (tM M)
            ≤ ∑ s ∈ S_nc.erase 1,
                (overlapCount M s : ℝ) * (Cov * (tM M) ^ 2 * ((M : ℝ) / (s : ℝ))) := by
              refine Finset.sum_le_sum fun s hs ↦ ?_
              have hne1 : s ≠ 1 := (Finset.mem_erase.mp hs).1
              have hsIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hs).2).1
              have hs2 : 2 ≤ s := by omega
              have hsqs : 1 ≤ Real.sqrt (s : ℝ) :=
                Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ s))
              have ht_s : tM M ≤ cov * Real.sqrt ((s : ℝ) / (M : ℝ)) := by
                rw [Real.sqrt_div (Nat.cast_nonneg s)]
                calc tM M ≤ cov * (1 / Real.sqrt (M : ℝ)) := by rw [mul_one_div]; exact ht_le_cov
                  _ ≤ cov * (Real.sqrt (s : ℝ) / Real.sqrt (M : ℝ)) :=
                      mul_le_mul_of_nonneg_left
                        (div_le_div_of_nonneg_right hsqs hsqM_pos.le) hcov.le
              exact mul_le_mul_of_nonneg_left
                (hov_main M s hs2 hsIcc.2 (tM M) htM_pos ht_s) (Nat.cast_nonneg _)
          _ = Cov * (tM M) ^ 2 *
                ∑ s ∈ S_nc.erase 1, (overlapCount M s : ℝ) * ((M : ℝ) / (s : ℝ)) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ ≤ Cov * (tM M) ^ 2 * ∑ s ∈ S_nc, (overlapCount M s : ℝ) * ((M : ℝ) / (s : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                  fun _ _ _ ↦ by positivity)
                (by positivity)
      linarith
    have hlog_nn : 0 ≤ Real.log (Real.exp 1 / (tM M * Real.sqrt (M : ℝ))) := by
      have hexp1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      exact Real.log_nonneg ((one_le_div (by positivity)).mpr (htsqrt_le_one.trans hexp1))
    set A1 : ℝ := (overlapCount M 1 : ℝ) * (M : ℝ) *
        Real.log (Real.exp 1 / (tM M * Real.sqrt (M : ℝ)))
    set A2 : ℝ := ∑ s ∈ S_nc, (overlapCount M s : ℝ) * ((M : ℝ) / (s : ℝ))
    have hA1_nn : 0 ≤ A1 := by positivity
    have hA2_nn : 0 ≤ A2 := Finset.sum_nonneg fun _ _ ↦ by positivity
    have htot :
        ProbabilityTheory.variance (badMinorCount M (tM M)) (stdGaussianMatrix (2 * M - 1) M) ≤
          (K_M M : ℝ) * singleMinorProb M (tM M) +
            (ε / 4) * ((K_M M : ℝ) * singleMinorProb M (tM M)) ^ 2 +
            Cov * (K_M M : ℝ) * (tM M) ^ 2 * (A1 + A2) := by
      rw [hsplit] at hvar_bd
      have h1 := mul_le_mul_of_nonneg_left (add_le_add hcent_bd hnc_bd) hK_pos.le
      linarith
    have hdenom_pos : 0 < ((K_M M : ℝ) * singleMinorProb M (tM M)) ^ 2 :=
      sq_pos_of_pos (mul_pos hK_pos hp_pos)
    have hdiv_le := div_le_div_of_nonneg_right htot hdenom_pos.le
    have hterm1 : (K_M M : ℝ) * singleMinorProb M (tM M) /
        ((K_M M : ℝ) * singleMinorProb M (tM M)) ^ 2 =
        1 / ((K_M M : ℝ) * singleMinorProb M (tM M)) := by
      field_simp [hK_pos.ne', hp_pos.ne']
    have hterm2 : (ε / 4) * ((K_M M : ℝ) * singleMinorProb M (tM M)) ^ 2 /
        ((K_M M : ℝ) * singleMinorProb M (tM M)) ^ 2 = ε / 4 := by
      field_simp [hK_pos.ne', hp_pos.ne']
    have hterm3 : Cov * (K_M M : ℝ) * (tM M) ^ 2 * (A1 + A2) /
        ((K_M M : ℝ) * singleMinorProb M (tM M)) ^ 2 ≤
        4 * Cov * (A1 / (K_M M : ℝ)) + 4 * Cov * ((1 / (K_M M : ℝ)) * A2) := by
      have heq : Cov * (K_M M : ℝ) * (tM M) ^ 2 * (A1 + A2) /
          ((K_M M : ℝ) * singleMinorProb M (tM M)) ^ 2 =
          ((tM M) ^ 2 / (singleMinorProb M (tM M)) ^ 2) *
            (Cov * (A1 / (K_M M : ℝ) + (1 / (K_M M : ℝ)) * A2)) := by
        field_simp [hK_pos.ne', hp_pos.ne']
      rw [heq]
      have hfac : 0 ≤ Cov * (A1 / (K_M M : ℝ) + (1 / (K_M M : ℝ)) * A2) := by positivity
      have hle := mul_le_mul_of_nonneg_right ht_div_p_sq hfac
      linarith
    have hsum_div :
        ((K_M M : ℝ) * singleMinorProb M (tM M) +
          (ε / 4) * ((K_M M : ℝ) * singleMinorProb M (tM M)) ^ 2 +
          Cov * (K_M M : ℝ) * (tM M) ^ 2 * (A1 + A2)) /
            ((K_M M : ℝ) * singleMinorProb M (tM M)) ^ 2 =
        (K_M M : ℝ) * singleMinorProb M (tM M) /
            ((K_M M : ℝ) * singleMinorProb M (tM M)) ^ 2 +
          (ε / 4) * ((K_M M : ℝ) * singleMinorProb M (tM M)) ^ 2 /
            ((K_M M : ℝ) * singleMinorProb M (tM M)) ^ 2 +
          Cov * (K_M M : ℝ) * (tM M) ^ 2 * (A1 + A2) /
            ((K_M M : ℝ) * singleMinorProb M (tM M)) ^ 2 := by ring
    rw [hsum_div, hterm1, hterm2] at hdiv_le
    linarith [hdiv_le, hterm3, hdiag_lt, hs1_lt, hnc_lt]
  have hlower : Filter.Tendsto (fun M : ℕ ↦
      1 - ProbabilityTheory.variance (badMinorCount M (tM M)) (stdGaussianMatrix (2 * M - 1) M) /
        (∫ A, badMinorCount M (tM M) A ∂(stdGaussianMatrix (2 * M - 1) M)) ^ 2)
      Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hvar_ratio_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [htM_pos_ev, hp_ge_half_ev, Filter.eventually_ge_atTop 1] with M htM hp_half hM
    have hK_pos : (0 : ℝ) < (K_M M : ℝ) := Nat.cast_pos.mpr (by
      rw [K_M_def]; exact Nat.choose_pos (by omega))
    have hp_pos : 0 < singleMinorProb M (tM M) := lt_of_lt_of_le (by positivity) hp_half
    have hEZ_pos : 0 < ∫ A, badMinorCount M (tM M) A ∂(stdGaussianMatrix (2 * M - 1) M) := by
      rw [integral_badMinorCount_eq M (tM M)]; exact mul_pos hK_pos hp_pos
    have hcheb := measureReal_eq_zero_le_variance_div_sq
      (measurable_badMinorCount M (tM M)) (memLp_two_badMinorCount M (tM M)) hEZ_pos
    have hcompl : {A | 0 < badMinorCount M (tM M) A} = {A | badMinorCount M (tM M) A = 0}ᶜ := by
      ext A
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
      exact ⟨fun h ↦ h.ne', fun h ↦ lt_of_le_of_ne (badMinorCount_nonneg M (tM M) A) (Ne.symm h)⟩
    have hzero_meas : MeasurableSet {A | badMinorCount M (tM M) A = 0} :=
      (measurable_badMinorCount M (tM M)) (measurableSet_singleton 0)
    rw [hcompl, measureReal_compl_eq_one_sub hzero_meas]
    linarith
  · exact Filter.Eventually.of_forall fun M ↦ measureReal_le_one' _

private lemma ae_badMinorCount_pos_imp_omega_le {M : ℕ} (hM : 1 ≤ M) {t : ℝ} :
    ∀ᵐ A ∂(stdGaussianMatrix (2 * M - 1) M),
      0 < badMinorCount M t A → omega A ≤ t / Real.sqrt (M : ℝ) := by
  filter_upwards [ae_isFullSpark_stdGaussianMatrix (N := 2 * M - 1) (M := M) (by omega)]
    with A hfs hA
  rw [badMinorCount_def] at hA
  have hex : ∃ T ∈ (Finset.univ : Finset (Fin (2 * M - 1))).powersetCard M,
      A ∈ badMinorEvent T t := by
    by_contra hall; push Not at hall
    have hzero : ∑ T ∈ (Finset.univ : Finset (Fin (2 * M - 1))).powersetCard M,
        (badMinorEvent T t).indicator (fun _ ↦ (1 : ℝ)) A = 0 :=
      Finset.sum_eq_zero fun T hT ↦ Set.indicator_of_notMem (hall T hT) _
    linarith
  obtain ⟨T, hT, hAT⟩ := hex
  have hred := critical_threshold_reduction hM hfs ⟨T, hT⟩
  have homega_le : omega A ≤ sigmaMin (rowSubmatrix A T) := by
    rw [hred.1, hred.2.1, hred.2.2.1]; exact Finset.inf'_le _ hT
  rw [mem_badMinorEvent] at hAT
  exact homega_le.trans hAT

private lemma measureReal_lowBadUnion_le {M : ℕ} (hM : 1 ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussianMatrix (2 * M - 1) M).real
      (⋃ T ∈ (Finset.univ : Finset (Fin (2 * M - 1))).powersetCard M, badMinorEvent T t) ≤
        (K_M M : ℝ) * t := by
  let P := (Finset.univ : Finset (Fin (2 * M - 1))).powersetCard M
  let μ := stdGaussianMatrix (2 * M - 1) M
  have h1 : μ (⋃ T ∈ P, badMinorEvent T t) ≤ ∑ T ∈ P, μ (badMinorEvent T t) :=
    measure_biUnion_finset_le P (fun T ↦ badMinorEvent T t)
  have hsum_ne_top : ∑ T ∈ P, μ (badMinorEvent T t) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top μ _
  have hreal : μ.real (⋃ T ∈ P, badMinorEvent T t) ≤ ∑ T ∈ P, μ.real (badMinorEvent T t) := by
    rw [Measure.real_def]
    calc (μ (⋃ T ∈ P, badMinorEvent T t)).toReal
        ≤ (∑ T ∈ P, μ (badMinorEvent T t)).toReal := ENNReal.toReal_mono hsum_ne_top h1
      _ = ∑ T ∈ P, μ.real (badMinorEvent T t) := by
          rw [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _]
          rfl
  have hterm : ∑ T ∈ P, μ.real (badMinorEvent T t) = (K_M M : ℝ) * singleMinorProb M t := by
    have hcongr : ∑ T ∈ P, μ.real (badMinorEvent T t) = ∑ _T ∈ P, singleMinorProb M t :=
      Finset.sum_congr rfl fun T hT ↦
        measureReal_badMinorEvent_eq T (Finset.mem_powersetCard.mp hT).2 t
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    simp [P, Finset.card_powersetCard, K_M_def]
  rw [hterm] at hreal
  exact hreal.trans (mul_le_mul_of_nonneg_left (singleMinorProb_le hM ht) (Nat.cast_nonneg _))

end Helpers

/-! ### 1. High-Probability Gaussian Instability Theorem (Section 9.5) -/

section HighProbabilityTheorem

/-- **High-probability Gaussian instability (unnormalized part, `eq:hp-omega`)**:
for every `w_M → ∞` satisfying `w_M = e^{o(M)}`,
`P(ω(A) ≤ w_M / (√M K_M)) → 1`. -/
theorem high_probability_gaussian_instability_omega {w : ℕ → ℝ}
    (hw_top : Filter.Tendsto w Filter.atTop Filter.atTop)
    (hw_subexp : Filter.Tendsto (fun M : ℕ ↦ Real.log (w M) / (M : ℝ))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun M : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix (2 * M - 1) M).real
        {A | omega A ≤ w M / (Real.sqrt (M : ℝ) * (K_M M : ℝ))})
      Filter.atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (measureReal_badMinorCount_pos_tendsto_one hw_top hw_subexp) tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqM_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
    have hK_pos : (0 : ℝ) < (K_M M : ℝ) := Nat.cast_pos.mpr (by
      rw [K_M_def]; exact Nat.choose_pos (by omega))
    refine measureReal_mono_ae' ?_
    filter_upwards [ae_badMinorCount_pos_imp_omega_le hM (t := w M / (K_M M : ℝ))] with A hA hpos
    have heq : (w M / (K_M M : ℝ)) / Real.sqrt (M : ℝ) =
        w M / (Real.sqrt (M : ℝ) * (K_M M : ℝ)) := by
      field_simp [hsqM_pos.ne', hK_pos.ne']
    exact (hA hpos).trans_eq heq
  · exact Filter.Eventually.of_forall fun M ↦ measureReal_le_one' _

/-- **High-probability Gaussian instability** (Section 9.5,
Theorem `thm:high-probability-gaussian-instability`, `eq:hp-omega` and `eq:hp-normalized`):
for every sequence `w_M → ∞` with `w_M = e^{o(M)}`,
`P(ω(A) ≤ w_M / (√M K_M)) → 1` and
`P(ω(A) / max_k ‖A_k‖₂ ≤ w_M / (M K_M)) → 1`. -/
theorem high_probability_gaussian_instability {w : ℕ → ℝ}
    (hw_top : Filter.Tendsto w Filter.atTop Filter.atTop)
    (hw_subexp : Filter.Tendsto (fun M : ℕ ↦ Real.log (w M) / (M : ℝ))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun M : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix (2 * M - 1) M).real
        {A | omega A ≤ w M / (Real.sqrt (M : ℝ) * (K_M M : ℝ))})
      Filter.atTop (nhds 1) ∧
    Filter.Tendsto
      (fun M : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix (2 * M - 1) M).real
        {A | omega A / maxRowNorm A ≤ w M / ((M : ℝ) * (K_M M : ℝ))})
      Filter.atTop (nhds 1) := by
  refine ⟨high_probability_gaussian_instability_omega hw_top hw_subexp, ?_⟩
  let w2 : ℕ → ℝ := fun M ↦ w M / 2
  have hw2_top : Filter.Tendsto w2 Filter.atTop Filter.atTop := by
    simpa only [w2, div_eq_mul_inv] using
      Filter.Tendsto.atTop_mul_const (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹) hw_top
  have hw2_subexp : Filter.Tendsto (fun M : ℕ ↦ Real.log (w2 M) / (M : ℝ))
      Filter.atTop (nhds 0) := by
    have hlog2_div : Filter.Tendsto (fun M : ℕ ↦ Real.log 2 / (M : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hsub : Filter.Tendsto (fun M : ℕ ↦ Real.log (w M) / (M : ℝ) - Real.log 2 / (M : ℝ))
        Filter.atTop (nhds 0) := by
      simpa using hw_subexp.sub hlog2_div
    refine hsub.congr' ?_
    filter_upwards [hw_top.eventually_gt_atTop 0] with M hw
    dsimp only [w2]
    rw [Real.log_div hw.ne' (by norm_num), sub_div]
  have h1 := high_probability_gaussian_instability_omega hw2_top hw2_subexp
  have h2 := tendsto_measureReal_maxRowNorm_ge_half_sqrt
  have hlow : Filter.Tendsto (fun M : ℕ ↦
      (stdGaussianMatrix (2 * M - 1) M).real
          {A | omega A ≤ w2 M / (Real.sqrt (M : ℝ) * (K_M M : ℝ))} +
        (stdGaussianMatrix (2 * M - 1) M).real
          {A | (1 / 2 : ℝ) * Real.sqrt (M : ℝ) ≤ maxRowNorm A} - 1)
      Filter.atTop (nhds 1) := by
    simpa using (h1.add h2).sub (tendsto_const_nhds (x := (1 : ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hw_top.eventually_gt_atTop 0, Filter.eventually_ge_atTop 1] with M hw hM
    have hN : 0 < 2 * M - 1 := by omega
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqM_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
    have hK_pos : (0 : ℝ) < (K_M M : ℝ) := Nat.cast_pos.mpr (by
      rw [K_M_def]; exact Nat.choose_pos (by omega))
    let E := {A : Matrix (Fin (2 * M - 1)) (Fin M) ℝ |
      omega A ≤ w2 M / (Real.sqrt (M : ℝ) * (K_M M : ℝ))}
    let F := {A : Matrix (Fin (2 * M - 1)) (Fin M) ℝ |
      (1 / 2 : ℝ) * Real.sqrt (M : ℝ) ≤ maxRowNorm A}
    have hF_meas : MeasurableSet F := measurableSet_le measurable_const (measurable_maxRowNorm' hN)
    have hinter : (stdGaussianMatrix (2 * M - 1) M).real E +
        (stdGaussianMatrix (2 * M - 1) M).real F - 1 ≤
        (stdGaussianMatrix (2 * M - 1) M).real (E ∩ F) :=
      measureReal_inter_ge_sub_one hF_meas
    refine hinter.trans (measureReal_mono fun A hA ↦ ?_)
    rcases hA with ⟨hAE, hAF⟩
    simp only [Set.mem_ofPred_eq, E, F, w2] at hAE hAF ⊢
    calc omega A / maxRowNorm A
        ≤ (w M / 2 / (Real.sqrt (M : ℝ) * (K_M M : ℝ))) / ((1 / 2 : ℝ) * Real.sqrt (M : ℝ)) :=
          div_le_div₀ (by positivity) hAE (by positivity) hAF
      _ = w M / ((M : ℝ) * (K_M M : ℝ)) := by
          have hsq := Real.mul_self_sqrt hM_pos.le
          field_simp [hsqM_pos.ne', hK_pos.ne', hM_pos.ne']; linarith
  · exact Filter.Eventually.of_forall fun M ↦ measureReal_le_one' _

end HighProbabilityTheorem

/-! ### 2. Typical Exponential Rate Corollary and Non-Vacuity Witness (Section 9.5) -/

section TypicalExponentialRate

/-- **Two-sided high-probability envelope** (first part of Corollary
`cor:typical-exponential-rate`): for every `w_M → ∞` satisfying `w_M = e^{o(M)}`,
`P(1 / (w_M √M K_M) ≤ ω(A) ≤ w_M / (√M K_M)) → 1`. -/
theorem typical_exponential_rate_envelope {w : ℕ → ℝ}
    (hw_top : Filter.Tendsto w Filter.atTop Filter.atTop)
    (hw_subexp : Filter.Tendsto (fun M : ℕ ↦ Real.log (w M) / (M : ℝ))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun M : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix (2 * M - 1) M).real
        {A | 1 / (w M * Real.sqrt (M : ℝ) * (K_M M : ℝ)) ≤ omega A ∧
          omega A ≤ w M / (Real.sqrt (M : ℝ) * (K_M M : ℝ))})
      Filter.atTop (nhds 1) := by
  have hpos_one := measureReal_badMinorCount_pos_tendsto_one hw_top hw_subexp
  have hinv_zero : Filter.Tendsto (fun M : ℕ ↦ 1 / w M) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hw_top
  have hlow : Filter.Tendsto (fun M : ℕ ↦
      (stdGaussianMatrix (2 * M - 1) M).real
          {A | 0 < badMinorCount M (w M / (K_M M : ℝ)) A} - 1 / w M)
      Filter.atTop (nhds 1) := by
    simpa using hpos_one.sub hinv_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hw_top.eventually_gt_atTop 0, Filter.eventually_ge_atTop 1] with M hw hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqM_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
    have hK_pos : (0 : ℝ) < (K_M M : ℝ) := Nat.cast_pos.mpr (by
      rw [K_M_def]; exact Nat.choose_pos (by omega))
    let P := (Finset.univ : Finset (Fin (2 * M - 1))).powersetCard M
    let tLow : ℝ := 1 / (w M * (K_M M : ℝ))
    let B : Set (Matrix (Fin (2 * M - 1)) (Fin M) ℝ) := ⋃ T ∈ P, badMinorEvent T tLow
    let Epos : Set (Matrix (Fin (2 * M - 1)) (Fin M) ℝ) :=
      {A | 0 < badMinorCount M (w M / (K_M M : ℝ)) A}
    have hB_meas : MeasurableSet B :=
      Finset.measurableSet_biUnion P fun T _ ↦ measurableSet_badMinorEvent T tLow
    have hB_le : (stdGaussianMatrix (2 * M - 1) M).real B ≤ 1 / w M := by
      have h1 := measureReal_lowBadUnion_le hM (by positivity : 0 ≤ tLow)
      have heq : (K_M M : ℝ) * tLow = 1 / w M := by
        dsimp only [tLow]; field_simp [hw.ne', hK_pos.ne']
      exact h1.trans_eq heq
    have hBc_ge : 1 - 1 / w M ≤ (stdGaussianMatrix (2 * M - 1) M).real Bᶜ := by
      rw [measureReal_compl_eq_one_sub hB_meas]; linarith
    have hinter_ge : (stdGaussianMatrix (2 * M - 1) M).real Epos - 1 / w M ≤
        (stdGaussianMatrix (2 * M - 1) M).real (Epos ∩ Bᶜ) := by
      have h1 := measureReal_inter_ge_sub_one (μ := stdGaussianMatrix (2 * M - 1) M)
        (A := Epos) hB_meas.compl
      linarith
    refine hinter_ge.trans (measureReal_mono_ae' ?_)
    filter_upwards [ae_isFullSpark_stdGaussianMatrix (N := 2 * M - 1) (M := M) (by omega),
      ae_badMinorCount_pos_imp_omega_le hM (t := w M / (K_M M : ℝ))] with A hfs hupper hmem
    rcases hmem with ⟨hApos, hAnB⟩
    refine ⟨?_, ?_⟩
    · have hPne : P.Nonempty := Finset.powersetCard_nonempty.mpr (by simp; omega)
      have hred := critical_threshold_reduction hM hfs hPne
      rw [hred.1, hred.2.1, hred.2.2.1, Finset.le_inf'_iff]
      intro T hT
      have hnot : A ∉ badMinorEvent T tLow := fun hAT ↦
        hAnB (Set.mem_biUnion hT hAT)
      rw [mem_badMinorEvent, not_le] at hnot
      have heq : tLow / Real.sqrt (M : ℝ) = 1 / (w M * Real.sqrt (M : ℝ) * (K_M M : ℝ)) := by
        dsimp only [tLow]; field_simp [hw.ne', hsqM_pos.ne', hK_pos.ne']
      linarith [hnot]
    · have heq : (w M / (K_M M : ℝ)) / Real.sqrt (M : ℝ) =
          w M / (Real.sqrt (M : ℝ) * (K_M M : ℝ)) := by
        field_simp [hsqM_pos.ne', hK_pos.ne']
      exact (hupper hApos).trans_eq heq
  · exact Filter.Eventually.of_forall fun M ↦ measureReal_le_one' _

/-- **Typical exponential rate** (Section 9.5, Corollary `cor:typical-exponential-rate`):
for every `w_M → ∞` with `w_M = e^{o(M)}`,
`P(1 / (w_M √M K_M) ≤ ω(A) ≤ w_M / (√M K_M)) → 1`, and consequently
`-(1 / M) log ω(A) → log 4` in probability (expressed in both the `≤ ε → 1` and `> ε → 0`
forms). -/
theorem typical_exponential_rate :
    (∀ w : ℕ → ℝ,
      Filter.Tendsto w Filter.atTop Filter.atTop →
      Filter.Tendsto (fun M : ℕ ↦ Real.log (w M) / (M : ℝ)) Filter.atTop (nhds 0) →
      Filter.Tendsto
        (fun M : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix (2 * M - 1) M).real
          {A | 1 / (w M * Real.sqrt (M : ℝ) * (K_M M : ℝ)) ≤ omega A ∧
            omega A ≤ w M / (Real.sqrt (M : ℝ) * (K_M M : ℝ))})
        Filter.atTop (nhds 1)) ∧
    (∀ ε > 0,
      Filter.Tendsto
        (fun M : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix (2 * M - 1) M).real
          {A | |-(1 / (M : ℝ)) * Real.log (omega A) - Real.log 4| ≤ ε})
        Filter.atTop (nhds 1)) ∧
    (∀ ε > 0,
      Filter.Tendsto
        (fun M : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix (2 * M - 1) M).real
          {A | ε < |-(1 / (M : ℝ)) * Real.log (omega A) - Real.log 4|})
        Filter.atTop (nhds 0)) := by
  let w : ℕ → ℝ := fun M ↦ (M : ℝ) + 1
  have hw_top : Filter.Tendsto w Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hw_subexp : Filter.Tendsto (fun M : ℕ ↦ Real.log (w M) / (M : ℝ)) Filter.atTop (nhds 0) := by
    have hlog_div : Filter.Tendsto (fun M : ℕ ↦ Real.log (M : ℝ) / (M : ℝ))
        Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, pow_one, one_mul, add_zero] using
        (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
    have hupper : Filter.Tendsto (fun M : ℕ ↦ (Real.log (M : ℝ) + Real.log 2) / (M : ℝ))
        Filter.atTop (nhds 0) := by
      have h2 : Filter.Tendsto (fun M : ℕ ↦ Real.log 2 / (M : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa only [add_div, add_zero] using hlog_div.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      have hM1 : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith [show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM]
      exact div_nonneg (Real.log_nonneg hM1) (Nat.cast_nonneg M)
    · filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
      have hle : Real.log ((M : ℝ) + 1) ≤ Real.log (M : ℝ) + Real.log 2 := by
        calc Real.log ((M : ℝ) + 1)
            ≤ Real.log ((M : ℝ) * 2) := Real.log_le_log (by positivity) (by linarith)
          _ = Real.log (M : ℝ) + Real.log 2 := Real.log_mul hM_pos.ne' (by norm_num)
      exact div_le_div_of_nonneg_right hle hM_pos.le
  have hlog_err : ∀ ε > 0, ∀ᶠ M : ℕ in Filter.atTop,
      |Real.log (Real.sqrt (M : ℝ) * (K_M M : ℝ)) / (M : ℝ) - Real.log 4| +
        Real.log (w M) / (M : ℝ) ≤ ε := by
    intro ε hε
    have hdiff : Filter.Tendsto (fun M : ℕ ↦
        |Real.log (Real.sqrt (M : ℝ) * (K_M M : ℝ)) / (M : ℝ) - Real.log 4|)
        Filter.atTop (nhds 0) := by
      simpa [Real.dist_eq] using
        tendsto_log_sqrt_mul_K_M_div.dist (tendsto_const_nhds (x := Real.log 4))
    have hsum : Filter.Tendsto (fun M : ℕ ↦
        |Real.log (Real.sqrt (M : ℝ) * (K_M M : ℝ)) / (M : ℝ) - Real.log 4| +
          Real.log (w M) / (M : ℝ)) Filter.atTop (nhds 0) := by
      simpa using hdiff.add hw_subexp
    exact (hsum.eventually (Iio_mem_nhds hε)).mono fun _ h ↦ h.le
  have henv_imp : ∀ {M : ℕ} {A : Matrix (Fin (2 * M - 1)) (Fin M) ℝ} {ε : ℝ},
      1 ≤ M →
      |Real.log (Real.sqrt (M : ℝ) * (K_M M : ℝ)) / (M : ℝ) - Real.log 4| +
        Real.log (w M) / (M : ℝ) ≤ ε →
      1 / (w M * Real.sqrt (M : ℝ) * (K_M M : ℝ)) ≤ omega A →
      omega A ≤ w M / (Real.sqrt (M : ℝ) * (K_M M : ℝ)) →
      |-(1 / (M : ℝ)) * Real.log (omega A) - Real.log 4| ≤ ε := by
    intro M A ε hM hε_bd hlo hhi
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqM_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
    have hK_pos : (0 : ℝ) < (K_M M : ℝ) := Nat.cast_pos.mpr (by
      rw [K_M_def]; exact Nat.choose_pos (by omega))
    have hw_pos : 0 < w M := by dsimp only [w]; positivity
    have hlo_pos : 0 < 1 / (w M * Real.sqrt (M : ℝ) * (K_M M : ℝ)) := by positivity
    have homega_pos : 0 < omega A := lt_of_lt_of_le hlo_pos hlo
    have hlog_lo : Real.log (1 / (w M * Real.sqrt (M : ℝ) * (K_M M : ℝ))) ≤
        Real.log (omega A) := Real.log_le_log hlo_pos hlo
    have hlog_hi : Real.log (omega A) ≤ Real.log (w M / (Real.sqrt (M : ℝ) * (K_M M : ℝ))) :=
      Real.log_le_log homega_pos hhi
    have hlog1 : Real.log (1 / (w M * Real.sqrt (M : ℝ) * (K_M M : ℝ))) =
        -Real.log (w M) - Real.log (Real.sqrt (M : ℝ) * (K_M M : ℝ)) := by
      rw [one_div, Real.log_inv, mul_assoc,
        Real.log_mul hw_pos.ne' (mul_pos hsqM_pos hK_pos).ne']
      ring
    have hlog2 : Real.log (w M / (Real.sqrt (M : ℝ) * (K_M M : ℝ))) =
        Real.log (w M) - Real.log (Real.sqrt (M : ℝ) * (K_M M : ℝ)) :=
      Real.log_div hw_pos.ne' (mul_pos hsqM_pos hK_pos).ne'
    rw [hlog1] at hlog_lo
    rw [hlog2] at hlog_hi
    have hneg_lo : Real.log (Real.sqrt (M : ℝ) * (K_M M : ℝ)) - Real.log (w M) ≤
        -Real.log (omega A) := by linarith
    have hneg_hi : -Real.log (omega A) ≤
        Real.log (Real.sqrt (M : ℝ) * (K_M M : ℝ)) + Real.log (w M) := by linarith
    have hdiv_lo := div_le_div_of_nonneg_right hneg_lo hM_pos.le
    have hdiv_hi := div_le_div_of_nonneg_right hneg_hi hM_pos.le
    have hrewrite : -(1 / (M : ℝ)) * Real.log (omega A) = -Real.log (omega A) / (M : ℝ) := by ring
    rw [hrewrite]
    rw [sub_div] at hdiv_lo
    rw [add_div] at hdiv_hi
    rw [abs_le]
    have habs := abs_le.mp (le_rfl : |Real.log (Real.sqrt (M : ℝ) * (K_M M : ℝ)) /
      (M : ℝ) - Real.log 4| ≤ _)
    constructor <;> linarith [habs.1, habs.2, hε_bd, hdiv_lo, hdiv_hi]
  refine ⟨fun w' hw'1 hw'2 ↦ typical_exponential_rate_envelope hw'1 hw'2, ?_, ?_⟩
  · intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (typical_exponential_rate_envelope hw_top hw_subexp) tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1, hlog_err ε hε] with M hM hε_bd
      exact measureReal_mono fun A ⟨hlo, hhi⟩ ↦ henv_imp hM hε_bd hlo hhi
    · exact Filter.Eventually.of_forall fun M ↦ measureReal_le_one' _
  · intro ε hε
    have hpos_one := measureReal_badMinorCount_pos_tendsto_one hw_top hw_subexp
    have hinv_zero : Filter.Tendsto (fun M : ℕ ↦ 1 / w M) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hw_top
    have hupper : Filter.Tendsto (fun M : ℕ ↦
        1 - (stdGaussianMatrix (2 * M - 1) M).real
            {A | 0 < badMinorCount M (w M / (K_M M : ℝ)) A} + 1 / w M)
        Filter.atTop (nhds 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hpos_one).add hinv_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · exact Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg
    · filter_upwards [Filter.eventually_ge_atTop 1, hlog_err ε hε] with M hM hε_bd
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsqM_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
      have hK_pos : (0 : ℝ) < (K_M M : ℝ) := Nat.cast_pos.mpr (by
        rw [K_M_def]; exact Nat.choose_pos (by omega))
      have hw_pos : 0 < w M := by dsimp only [w]; positivity
      let P := (Finset.univ : Finset (Fin (2 * M - 1))).powersetCard M
      let tLow : ℝ := 1 / (w M * (K_M M : ℝ))
      let B : Set (Matrix (Fin (2 * M - 1)) (Fin M) ℝ) := ⋃ T ∈ P, badMinorEvent T tLow
      let Epos : Set (Matrix (Fin (2 * M - 1)) (Fin M) ℝ) :=
        {A | 0 < badMinorCount M (w M / (K_M M : ℝ)) A}
      have hB_meas : MeasurableSet B :=
        Finset.measurableSet_biUnion P fun T _ ↦ measurableSet_badMinorEvent T tLow
      have hEpos_meas : MeasurableSet Epos :=
        measurableSet_lt measurable_const (measurable_badMinorCount M (w M / (K_M M : ℝ)))
      have hgood_meas : MeasurableSet (Epos ∩ Bᶜ) := hEpos_meas.inter hB_meas.compl
      have hB_le : (stdGaussianMatrix (2 * M - 1) M).real B ≤ 1 / w M := by
        have h1 := measureReal_lowBadUnion_le hM (by positivity : 0 ≤ tLow)
        have heq : (K_M M : ℝ) * tLow = 1 / w M := by
          dsimp only [tLow]; field_simp [hw_pos.ne', hK_pos.ne']
        exact h1.trans_eq heq
      have hsub_ae : ∀ᵐ A ∂(stdGaussianMatrix (2 * M - 1) M),
          A ∈ {A | ε < |-(1 / (M : ℝ)) * Real.log (omega A) - Real.log 4|} →
            A ∈ (Epos ∩ Bᶜ)ᶜ := by
        filter_upwards [ae_isFullSpark_stdGaussianMatrix (N := 2 * M - 1) (M := M) (by omega),
          ae_badMinorCount_pos_imp_omega_le hM (t := w M / (K_M M : ℝ))]
          with A hfs hup hgt hmem
        rcases hmem with ⟨hApos, hAnB⟩
        have hlo : 1 / (w M * Real.sqrt (M : ℝ) * (K_M M : ℝ)) ≤ omega A := by
          have hPne : P.Nonempty := Finset.powersetCard_nonempty.mpr (by simp; omega)
          have hred := critical_threshold_reduction hM hfs hPne
          rw [hred.1, hred.2.1, hred.2.2.1, Finset.le_inf'_iff]
          intro T hT
          have hnot : A ∉ badMinorEvent T tLow := fun hAT ↦ hAnB (Set.mem_biUnion hT hAT)
          rw [mem_badMinorEvent, not_le] at hnot
          have heq : tLow / Real.sqrt (M : ℝ) = 1 / (w M * Real.sqrt (M : ℝ) * (K_M M : ℝ)) := by
            dsimp only [tLow]; field_simp [hw_pos.ne', hsqM_pos.ne', hK_pos.ne']
          linarith
        have hhi : omega A ≤ w M / (Real.sqrt (M : ℝ) * (K_M M : ℝ)) := by
          have heq : (w M / (K_M M : ℝ)) / Real.sqrt (M : ℝ) =
              w M / (Real.sqrt (M : ℝ) * (K_M M : ℝ)) := by
            field_simp [hsqM_pos.ne', hK_pos.ne']
          exact (hup hApos).trans_eq heq
        have hle := henv_imp hM hε_bd hlo hhi
        linarith [show ε < |-(1 / (M : ℝ)) * Real.log (omega A) - Real.log 4| from hgt]
      have h1 : (stdGaussianMatrix (2 * M - 1) M).real
          {A | ε < |-(1 / (M : ℝ)) * Real.log (omega A) - Real.log 4|} ≤
          (stdGaussianMatrix (2 * M - 1) M).real (Epos ∩ Bᶜ)ᶜ :=
        measureReal_mono_ae' hsub_ae
      have h2 : (stdGaussianMatrix (2 * M - 1) M).real (Epos ∩ Bᶜ)ᶜ =
          1 - (stdGaussianMatrix (2 * M - 1) M).real (Epos ∩ Bᶜ) :=
        measureReal_compl_eq_one_sub hgood_meas
      have h3 := measureReal_inter_ge_sub_one (μ := stdGaussianMatrix (2 * M - 1) M)
        (A := Epos) hB_meas.compl
      have h4 := measureReal_compl_eq_one_sub (μ := stdGaussianMatrix (2 * M - 1) M) hB_meas
      linarith

/-- Non-vacuity witness for `high_probability_gaussian_instability` and
`typical_exponential_rate_envelope` with the concrete sequence `w M = M + 1`. -/
theorem high_probability_witness :
    Filter.Tendsto
      (fun M : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix (2 * M - 1) M).real
        {A | 1 / (((M : ℝ) + 1) * Real.sqrt (M : ℝ) * (K_M M : ℝ)) ≤ omega A ∧
          omega A ≤ ((M : ℝ) + 1) / (Real.sqrt (M : ℝ) * (K_M M : ℝ))})
      Filter.atTop (nhds 1) := by
  have hw_top : Filter.Tendsto (fun M : ℕ ↦ (M : ℝ) + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hw_subexp : Filter.Tendsto (fun M : ℕ ↦ Real.log ((M : ℝ) + 1) / (M : ℝ))
      Filter.atTop (nhds 0) := by
    have hlog_div : Filter.Tendsto (fun M : ℕ ↦ Real.log (M : ℝ) / (M : ℝ))
        Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, pow_one, one_mul, add_zero] using
        (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
    have hupper : Filter.Tendsto (fun M : ℕ ↦ (Real.log (M : ℝ) + Real.log 2) / (M : ℝ))
        Filter.atTop (nhds 0) := by
      have h2 : Filter.Tendsto (fun M : ℕ ↦ Real.log 2 / (M : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa only [add_div, add_zero] using hlog_div.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      have hM1 : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith [show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM]
      exact div_nonneg (Real.log_nonneg hM1) (Nat.cast_nonneg M)
    · filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
      have hle : Real.log ((M : ℝ) + 1) ≤ Real.log (M : ℝ) + Real.log 2 := by
        calc Real.log ((M : ℝ) + 1)
            ≤ Real.log ((M : ℝ) * 2) := Real.log_le_log (by positivity) (by linarith)
          _ = Real.log (M : ℝ) + Real.log 2 := Real.log_mul hM_pos.ne' (by norm_num)
      exact div_le_div_of_nonneg_right hle hM_pos.le
  exact typical_exponential_rate_envelope hw_top hw_subexp

end TypicalExponentialRate

end Papers.arxiv_2609_28198
