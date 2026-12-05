module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Johannes Hagel,
"Algebraic Detection of Tube Rupture via a Cubic Discriminant Criterion",
arXiv:2601.10736 (v1), https://arxiv.org/abs/2601.10736.
Original paper copyright (c) 2026 Johannes Hagel, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2601_10736.BridgeWindows
public import Papers.arxiv_2601_10736.BenchmarkQuarterBounds

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Benchmark Regime Transitions (`y₀ = 1`, `ε = 8 / 100`, `z₀ = 1 / 4`)

Formalization of the benchmark numerical/analytical transition results in Section 3 ("Results",
lines 532--596; Figures 3--6) of Johannes Hagel,
*Algebraic Detection of Tube Rupture via a Cubic Discriminant Criterion* (`arXiv:2601.10736v1`).

## Main declarations

- **Onset and period-halving transitions**:
  `Papers.arxiv_2601_10736.Dynamics.benchmark_closed_initial_times`,
  `Papers.arxiv_2601_10736.Dynamics.benchmark_bridge_onset_transition`,
  `Papers.arxiv_2601_10736.Dynamics.benchmark_exists_onset_root`,
  `Papers.arxiv_2601_10736.Dynamics.benchmark_single_window_per_two_pi_before_transition`,
  `Papers.arxiv_2601_10736.Dynamics.benchmark_period_halving_pi_spaced_windows`,
  `Papers.arxiv_2601_10736.Dynamics.benchmark_period_halving_alternating_closed_gaps`,
  `Papers.arxiv_2601_10736.Dynamics.benchmark_inequivalent_phase_classes`.

## Source correspondence

From `paper4.tex` (`arXiv:2601.10736v1`, Section 3, "Results"):
- Early-time confinement and bridge onset around `t ≈ 330π` (`Figure 3(a)` and `Figure 4`,
  lines 544--548): `benchmark_closed_initial_times`, `benchmark_bridge_onset_transition`,
  `benchmark_exists_onset_root`.
- Single window per `2π` period (`360 ≤ t/π ≤ 366`, `Figure 5(a)`, lines 556--562):
  `benchmark_single_window_per_two_pi_before_transition`.
- Period-halving transition to `π`-spaced windows with two inequivalent phase classes
  (`366 ≤ t/π ≤ 373`, lines 534--537; `Figures 5(b)` and `6`, lines 563--588):
  `benchmark_period_halving_pi_spaced_windows`,
  `benchmark_period_halving_alternating_closed_gaps`,
  `benchmark_inequivalent_phase_classes`.
-/

public section

namespace Papers.arxiv_2601_10736.Dynamics

open scoped ContDiff

private lemma sqrt_two_bounds :
    (141421 / 100000 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < (141422 / 100000 : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma pi_bounds_d4 :
    (31415 / 10000 : ℝ) < Real.pi ∧ Real.pi < (31416 / 10000 : ℝ) :=
  ⟨by linarith [Real.pi_gt_d4], by linarith [Real.pi_lt_d4]⟩

private lemma discrLoNegC_eq (a_min b_min b_max c_min d_min d_max : ℝ) :
    discrLoNegC a_min b_min b_max c_min d_min d_max =
      18 * a_min * b_min * c_min * d_max - 4 * b_max ^ 3 * d_min -
        4 * a_min * c_min ^ 3 - 27 * a_min ^ 2 * d_max ^ 2 := rfl

private lemma discrHiNegC_eq (a_max b_min b_max c_min c_max d_min d_max : ℝ) :
    discrHiNegC a_max b_min b_max c_min c_max d_min d_max =
      18 * a_max * b_max * c_max * d_min - 4 * b_min ^ 3 * d_max + b_min ^ 2 * c_min ^ 2 -
        4 * a_max * c_max ^ 3 - 27 * a_max ^ 2 * d_min ^ 2 := rfl

private lemma discrLoPosC_eq (a_min a_max b_max c_min d_min d_max : ℝ) :
    discrLoPosC a_min a_max b_max c_min d_min d_max =
      18 * a_max * b_max * c_min * d_min - 4 * b_max ^ 3 * d_min +
        b_max ^ 2 * c_min ^ 2 - 4 * a_max * c_min ^ 3 - 27 * a_min ^ 2 * d_max ^ 2 := rfl

private lemma discrHiPosC_eq (a_min a_max b_min c_max d_min d_max : ℝ) :
    discrHiPosC a_min a_max b_min c_max d_min d_max =
      18 * a_min * b_min * c_max * d_max - 4 * b_min ^ 3 * d_max + b_min ^ 2 * c_max ^ 2 -
        4 * a_min * c_max ^ 3 - 27 * a_max ^ 2 * d_min ^ 2 := rfl

private lemma benchmarkDisc_pos_328 : 0 < benchmarkDisc ((328 + 1 / 4 : ℝ) * Real.pi) := by
  obtain ⟨hpi_gt, hpi_lt⟩ := pi_bounds_d4; obtain ⟨hr2_gt, hr2_lt⟩ := sqrt_two_bounds
  have hb := benchmarkDisc_even_quarter_bounds 164
    (t_lo := (328 + 1 / 4 : ℝ) * (31415 / 10000)) (t_hi := (328 + 1 / 4 : ℝ) * (31416 / 10000))
    (u_lo := 34895 / 100000) (u_hi := 34899 / 100000)
    (d2u_lo := -(13402 / 10000)) (d2u_hi := -(13400 / 10000))
    (by push_cast; nlinarith only [hpi_gt]) (by push_cast; nlinarith only [hpi_lt])
    (by linarith) (by linarith) (by linarith) (by linarith)
    (by norm_num) (by norm_num)
    (e_lo := 8398 / 10000) (e_hi := 8400 / 10000)
    (yh_lo := 11905 / 10000) (yh_hi := 11908 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h1 := hb.1; rw [discrLoNegC_eq] at h1; norm_num at h1
  rw [show (328 + 1 / 4 : ℝ) = 1313 / 4 by norm_num]; linarith

private lemma benchmarkDisc_pos_329 : 0 < benchmarkDisc ((329 + 1 / 4 : ℝ) * Real.pi) := by
  obtain ⟨hpi_gt, hpi_lt⟩ := pi_bounds_d4; obtain ⟨hr2_gt, hr2_lt⟩ := sqrt_two_bounds
  have hb := benchmarkDisc_odd_quarter_bounds 164
    (t_lo := (329 + 1 / 4 : ℝ) * (31415 / 10000)) (t_hi := (329 + 1 / 4 : ℝ) * (31416 / 10000))
    (u_lo := 31255 / 100000) (u_hi := 31258 / 100000)
    (d2u_lo := -(13060 / 10000)) (d2u_hi := -(13058 / 10000))
    (by push_cast; nlinarith only [hpi_gt]) (by push_cast; nlinarith only [hpi_lt])
    (by linarith) (by linarith) (by linarith) (by linarith)
    (by norm_num) (by norm_num)
    (e_lo := 8552 / 10000) (e_hi := 8555 / 10000)
    (yh_lo := 11690 / 10000) (yh_hi := 11693 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h1 := hb.1; rw [discrLoPosC_eq] at h1; norm_num at h1
  rw [show (329 + 1 / 4 : ℝ) = 1317 / 4 by norm_num]; linarith

private lemma benchmarkDisc_neg_330 : benchmarkDisc ((330 + 1 / 4 : ℝ) * Real.pi) < 0 := by
  obtain ⟨hpi_gt, hpi_lt⟩ := pi_bounds_d4; obtain ⟨hr2_gt, hr2_lt⟩ := sqrt_two_bounds
  have hb := benchmarkDisc_even_quarter_bounds 165
    (t_lo := (330 + 1 / 4 : ℝ) * (31415 / 10000)) (t_hi := (330 + 1 / 4 : ℝ) * (31416 / 10000))
    (u_lo := 35105 / 100000) (u_hi := 35109 / 100000)
    (d2u_lo := -(13486 / 10000)) (d2u_hi := -(13484 / 10000))
    (by push_cast; nlinarith only [hpi_gt]) (by push_cast; nlinarith only [hpi_lt])
    (by linarith) (by linarith) (by linarith) (by linarith)
    (by norm_num) (by norm_num)
    (e_lo := 83898 / 100000) (e_hi := 83903 / 100000)
    (yh_lo := 119185 / 100000) (yh_hi := 119191 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h2 := hb.2; rw [discrHiNegC_eq] at h2; norm_num at h2
  rw [show (330 + 1 / 4 : ℝ) = 1321 / 4 by norm_num]; linarith

private lemma benchmarkDisc_pos_331 : 0 < benchmarkDisc ((331 + 1 / 4 : ℝ) * Real.pi) := by
  obtain ⟨hpi_gt, hpi_lt⟩ := pi_bounds_d4; obtain ⟨hr2_gt, hr2_lt⟩ := sqrt_two_bounds
  have hb := benchmarkDisc_odd_quarter_bounds 165
    (t_lo := (331 + 1 / 4 : ℝ) * (31415 / 10000)) (t_hi := (331 + 1 / 4 : ℝ) * (31416 / 10000))
    (u_lo := 31464 / 100000) (u_hi := 31468 / 100000)
    (d2u_lo := -(13144 / 10000)) (d2u_hi := -(13141 / 10000))
    (by push_cast; nlinarith only [hpi_gt]) (by push_cast; nlinarith only [hpi_lt])
    (by linarith) (by linarith) (by linarith) (by linarith)
    (by norm_num) (by norm_num)
    (e_lo := 8543 / 10000) (e_hi := 8546 / 10000)
    (yh_lo := 11703 / 10000) (yh_hi := 11705 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h1 := hb.1; rw [discrLoPosC_eq] at h1; norm_num at h1
  rw [show (331 + 1 / 4 : ℝ) = 1325 / 4 by norm_num]; linarith

private lemma benchmarkDisc_neg_332 : benchmarkDisc ((332 + 1 / 4 : ℝ) * Real.pi) < 0 := by
  obtain ⟨hpi_gt, hpi_lt⟩ := pi_bounds_d4; obtain ⟨hr2_gt, hr2_lt⟩ := sqrt_two_bounds
  have hb := benchmarkDisc_even_quarter_bounds 166
    (t_lo := (332 + 1 / 4 : ℝ) * (31415 / 10000)) (t_hi := (332 + 1 / 4 : ℝ) * (31416 / 10000))
    (u_lo := 35315 / 100000) (u_hi := 35319 / 100000)
    (d2u_lo := -(13570 / 10000)) (d2u_hi := -(13568 / 10000))
    (by push_cast; nlinarith only [hpi_gt]) (by push_cast; nlinarith only [hpi_lt])
    (by linarith) (by linarith) (by linarith) (by linarith)
    (by norm_num) (by norm_num)
    (e_lo := 8380 / 10000) (e_hi := 8383 / 10000)
    (yh_lo := 11930 / 10000) (yh_hi := 11933 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h2 := hb.2; rw [discrHiNegC_eq] at h2; norm_num at h2
  rw [show (332 + 1 / 4 : ℝ) = 1329 / 4 by norm_num]; linarith

private lemma benchmarkIndicator_eq_one_of_disc_neg {t : ℝ} (ht : benchmarkDisc t < 0) :
    benchmarkIndicator t = 1 :=
  (bridgeIndicator_eq_one_iff_bridgeDiscriminant_neg (yExpPert_pos zero_lt_one _ t) _ _).mpr ht

private lemma benchmarkIndicator_eq_zero_of_disc_pos {t : ℝ} (ht : 0 < benchmarkDisc t) :
    benchmarkIndicator t = 0 :=
  (bridgeIndicator_eq_zero_iff_bridgeDiscriminant_nonneg (yExpPert_pos zero_lt_one _ t) _ _).mpr
    ht.le

/-- **Early-Time Tube Confinement (`paper4.tex`, Figure 3(a), Figure 4 at `t ≈ 328π`)**:
at `t = 0`, `t = π / 2`, and `t = (328 + 1 / 4) π`, `benchmarkDisc` is strictly positive and
`benchmarkIndicator` vanishes (no bridge window is open). -/
theorem benchmark_closed_initial_times :
    0 < benchmarkDisc 0 ∧ benchmarkIndicator 0 = 0 ∧
      0 < benchmarkDisc (Real.pi / 2) ∧ benchmarkIndicator (Real.pi / 2) = 0 ∧
      0 < benchmarkDisc ((328 + 1 / 4 : ℝ) * Real.pi) ∧
      benchmarkIndicator ((328 + 1 / 4 : ℝ) * Real.pi) = 0 :=
  ⟨benchmarkDisc_pos_at_zero, benchmarkIndicator_eq_zero_of_disc_pos benchmarkDisc_pos_at_zero,
    benchmarkDisc_pos_at_pi_div_two,
    benchmarkIndicator_eq_zero_of_disc_pos benchmarkDisc_pos_at_pi_div_two,
    benchmarkDisc_pos_328, benchmarkIndicator_eq_zero_of_disc_pos benchmarkDisc_pos_328⟩

/-- **Onset of Bridge Windows around `t ≈ 330π` (`paper4.tex`, Figure 4)**:
while `328.25π`, `329.25π`, and `331.25π` remain closed (`benchmarkIndicator = 0`), open bridge
windows (`benchmarkIndicator = 1`) appear at `330.25π` and `332.25π`. -/
theorem benchmark_bridge_onset_transition :
    benchmarkIndicator ((328 + 1 / 4 : ℝ) * Real.pi) = 0 ∧
      benchmarkIndicator ((329 + 1 / 4 : ℝ) * Real.pi) = 0 ∧
      benchmarkIndicator ((330 + 1 / 4 : ℝ) * Real.pi) = 1 ∧
      benchmarkIndicator ((331 + 1 / 4 : ℝ) * Real.pi) = 0 ∧
      benchmarkIndicator ((332 + 1 / 4 : ℝ) * Real.pi) = 1 :=
  ⟨benchmarkIndicator_eq_zero_of_disc_pos benchmarkDisc_pos_328,
    benchmarkIndicator_eq_zero_of_disc_pos benchmarkDisc_pos_329,
    benchmarkIndicator_eq_one_of_disc_neg benchmarkDisc_neg_330,
    benchmarkIndicator_eq_zero_of_disc_pos benchmarkDisc_pos_331,
    benchmarkIndicator_eq_one_of_disc_neg benchmarkDisc_neg_332⟩

/-- **Existence of Bridge-Window Boundary Roots (`paper4.tex`, Section 3, line 535 and Figure 4)**:
by continuity of `benchmarkDisc`, there exist a bridge-opening threshold time
`t₁ ∈ (329.25π, 330.25π)` and a bridge-closing threshold time `t₂ ∈ (330.25π, 331.25π)` at which
`benchmarkDisc` vanishes (`paper4.tex`, Figure 4). -/
theorem benchmark_exists_onset_root :
    ∃ t₁ t₂ : ℝ,
      (329 + 1 / 4 : ℝ) * Real.pi < t₁ ∧ t₁ < (330 + 1 / 4 : ℝ) * Real.pi ∧
      (330 + 1 / 4 : ℝ) * Real.pi < t₂ ∧ t₂ < (331 + 1 / 4 : ℝ) * Real.pi ∧
      benchmarkDisc t₁ = 0 ∧ benchmarkDisc t₂ = 0 := by
  have hcont : Continuous benchmarkDisc :=
    continuous_bridgeDiscriminant ((contDiff_yExpPert 1 (8 / 100)).of_le le_top)
      (yExpPert_pos zero_lt_one (8 / 100)) _ _
  have ht_le1 : (329 + 1 / 4 : ℝ) * Real.pi ≤ (330 + 1 / 4 : ℝ) * Real.pi := by
    nlinarith [Real.pi_pos]
  have ht_le2 : (330 + 1 / 4 : ℝ) * Real.pi ≤ (331 + 1 / 4 : ℝ) * Real.pi := by
    nlinarith [Real.pi_pos]
  obtain ⟨t₁, ht₁_mem, ht₁_zero⟩ := intermediate_value_Icc' ht_le1 hcont.continuousOn
    ⟨benchmarkDisc_neg_330.le, benchmarkDisc_pos_329.le⟩
  obtain ⟨t₂, ht₂_mem, ht₂_zero⟩ := intermediate_value_Icc ht_le2 hcont.continuousOn
    ⟨benchmarkDisc_neg_330.le, benchmarkDisc_pos_331.le⟩
  have ht₁_gt : (329 + 1 / 4 : ℝ) * Real.pi < t₁ := by
    refine lt_of_le_of_ne ht₁_mem.1 fun h ↦ ?_
    rw [← h] at ht₁_zero; linarith [benchmarkDisc_pos_329]
  have ht₁_lt : t₁ < (330 + 1 / 4 : ℝ) * Real.pi := by
    refine lt_of_le_of_ne ht₁_mem.2 fun h ↦ ?_
    rw [h] at ht₁_zero; linarith [benchmarkDisc_neg_330]
  have ht₂_gt : (330 + 1 / 4 : ℝ) * Real.pi < t₂ := by
    refine lt_of_le_of_ne ht₂_mem.1 fun h ↦ ?_
    rw [← h] at ht₂_zero; linarith [benchmarkDisc_neg_330]
  have ht₂_lt : t₂ < (331 + 1 / 4 : ℝ) * Real.pi := by
    refine lt_of_le_of_ne ht₂_mem.2 fun h ↦ ?_
    rw [h] at ht₂_zero; linarith [benchmarkDisc_pos_331]
  exact ⟨t₁, t₂, ht₁_gt, ht₁_lt, ht₂_gt, ht₂_lt, ht₁_zero, ht₂_zero⟩

/-- **Pre-Transition `2π`-Periodic Regime (`paper4.tex`, Figure 5(a), `360 ≤ t/π ≤ 366`)**:
on `360 ≤ t/π ≤ 366`, even-cycle phases `360.25π`, `362.25π`, `364.25π` are open bridge windows
(`benchmarkIndicator = 1`), whereas odd-cycle phases `361.25π`, `363.25π`, `365.25π` remain
closed (`benchmarkIndicator = 0`). -/
theorem benchmark_single_window_per_two_pi_before_transition :
    benchmarkIndicator ((360 + 1 / 4 : ℝ) * Real.pi) = 1 ∧
      benchmarkIndicator ((361 + 1 / 4 : ℝ) * Real.pi) = 0 ∧
      benchmarkIndicator ((362 + 1 / 4 : ℝ) * Real.pi) = 1 ∧
      benchmarkIndicator ((363 + 1 / 4 : ℝ) * Real.pi) = 0 ∧
      benchmarkIndicator ((364 + 1 / 4 : ℝ) * Real.pi) = 1 ∧
      benchmarkIndicator ((365 + 1 / 4 : ℝ) * Real.pi) = 0 := by
  obtain ⟨hpi_gt, hpi_lt⟩ := pi_bounds_d4; obtain ⟨hr2_gt, hr2_lt⟩ := sqrt_two_bounds
  have h360 : benchmarkDisc ((360 + 1 / 4 : ℝ) * Real.pi) < 0 := by
    have hb := benchmarkDisc_even_quarter_bounds 180
      (t_lo := (360 + 1 / 4 : ℝ) * (31415 / 10000)) (t_hi := (360 + 1 / 4 : ℝ) * (31416 / 10000))
      (u_lo := 38247 / 100000) (u_hi := 38251 / 100000)
      (d2u_lo := -(14743 / 10000)) (d2u_hi := -(14741 / 10000))
      (by push_cast; nlinarith only [hpi_gt]) (by push_cast; nlinarith only [hpi_lt])
      (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
      (e_lo := 8258 / 10000) (e_hi := 8261 / 10000)
      (yh_lo := 12106 / 10000) (yh_hi := 12109 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have h2 := hb.2; rw [discrHiNegC_eq] at h2; norm_num at h2
    rw [show (360 + 1 / 4 : ℝ) = 1441 / 4 by norm_num]; linarith
  have h361 : 0 < benchmarkDisc ((361 + 1 / 4 : ℝ) * Real.pi) := by
    have hb := benchmarkDisc_odd_quarter_bounds 180
      (t_lo := (361 + 1 / 4 : ℝ) * (31415 / 10000)) (t_hi := (361 + 1 / 4 : ℝ) * (31416 / 10000))
      (u_lo := 34606 / 100000) (u_hi := 34609 / 100000)
      (d2u_lo := -(14400 / 10000)) (d2u_hi := -(14398 / 10000))
      (by push_cast; nlinarith only [hpi_gt]) (by push_cast; nlinarith only [hpi_lt])
      (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
      (e_lo := 8410 / 10000) (e_hi := 8412 / 10000)
      (yh_lo := 11888 / 10000) (yh_hi := 11891 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have h1 := hb.1; rw [discrLoPosC_eq] at h1; norm_num at h1
    rw [show (361 + 1 / 4 : ℝ) = 1445 / 4 by norm_num]; linarith
  have h362 : benchmarkDisc ((362 + 1 / 4 : ℝ) * Real.pi) < 0 := by
    have hb := benchmarkDisc_even_quarter_bounds 181
      (t_lo := (362 + 1 / 4 : ℝ) * (31415 / 10000)) (t_hi := (362 + 1 / 4 : ℝ) * (31416 / 10000))
      (u_lo := 38457 / 100000) (u_hi := 38461 / 100000)
      (d2u_lo := -(14827 / 10000)) (d2u_hi := -(14824 / 10000))
      (by push_cast; nlinarith only [hpi_gt]) (by push_cast; nlinarith only [hpi_lt])
      (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
      (e_lo := 8249 / 10000) (e_hi := 8252 / 10000)
      (yh_lo := 12119 / 10000) (yh_hi := 12122 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have h2 := hb.2; rw [discrHiNegC_eq] at h2; norm_num at h2
    rw [show (362 + 1 / 4 : ℝ) = 1449 / 4 by norm_num]; linarith
  have h363 : 0 < benchmarkDisc ((363 + 1 / 4 : ℝ) * Real.pi) := by
    have hb := benchmarkDisc_odd_quarter_bounds 181
      (t_lo := (363 + 1 / 4 : ℝ) * (31415 / 10000)) (t_hi := (363 + 1 / 4 : ℝ) * (31416 / 10000))
      (u_lo := 34815 / 100000) (u_hi := 34819 / 100000)
      (d2u_lo := -(14484 / 10000)) (d2u_hi := -(14482 / 10000))
      (by push_cast; nlinarith only [hpi_gt]) (by push_cast; nlinarith only [hpi_lt])
      (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
      (e_lo := 8401 / 10000) (e_hi := 8403 / 10000)
      (yh_lo := 11901 / 10000) (yh_hi := 11903 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have h1 := hb.1; rw [discrLoPosC_eq] at h1; norm_num at h1
    rw [show (363 + 1 / 4 : ℝ) = 1453 / 4 by norm_num]; linarith
  have h364 : benchmarkDisc ((364 + 1 / 4 : ℝ) * Real.pi) < 0 := by
    have hb := benchmarkDisc_even_quarter_bounds 182
      (t_lo := (364 + 1 / 4 : ℝ) * (31415 / 10000)) (t_hi := (364 + 1 / 4 : ℝ) * (31416 / 10000))
      (u_lo := 38666 / 100000) (u_hi := 38670 / 100000)
      (d2u_lo := -(14911 / 10000)) (d2u_hi := -(14908 / 10000))
      (by push_cast; nlinarith only [hpi_gt]) (by push_cast; nlinarith only [hpi_lt])
      (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
      (e_lo := 8241 / 10000) (e_hi := 8243 / 10000)
      (yh_lo := 12132 / 10000) (yh_hi := 12134 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have h2 := hb.2; rw [discrHiNegC_eq] at h2; norm_num at h2
    rw [show (364 + 1 / 4 : ℝ) = 1457 / 4 by norm_num]; linarith
  have h365 : 0 < benchmarkDisc ((365 + 1 / 4 : ℝ) * Real.pi) := by
    have hpi6_gt : (3141592 / 1000000 : ℝ) < Real.pi := by
      have h := Real.pi_gt_d6; linarith only [h]
    have hpi6_lt : Real.pi < (3141593 / 1000000 : ℝ) := by
      have h := Real.pi_lt_d6; linarith only [h]
    have hb := benchmarkDisc_odd_quarter_bounds 182
      (t_lo := (365 + 1 / 4 : ℝ) * (3141592 / 1000000))
      (t_hi := (365 + 1 / 4 : ℝ) * (3141593 / 1000000))
      (u_lo := 350268 / 1000000) (u_hi := 350271 / 1000000)
      (d2u_lo := -(1456680 / 1000000)) (d2u_hi := -(1456677 / 1000000))
      (by push_cast; nlinarith only [hpi6_gt]) (by push_cast; nlinarith only [hpi6_lt])
      (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
      (e_lo := 839334 / 1000000) (e_hi := 839356 / 1000000)
      (yh_lo := 1191394 / 1000000) (yh_hi := 1191417 / 1000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have h1 := hb.1; rw [discrLoPosC_eq] at h1; norm_num at h1
    rw [show (365 + 1 / 4 : ℝ) = 1461 / 4 by norm_num]; linarith only [h1]
  exact ⟨benchmarkIndicator_eq_one_of_disc_neg h360,
    benchmarkIndicator_eq_zero_of_disc_pos h361,
    benchmarkIndicator_eq_one_of_disc_neg h362,
    benchmarkIndicator_eq_zero_of_disc_pos h363,
    benchmarkIndicator_eq_one_of_disc_neg h364,
    benchmarkIndicator_eq_zero_of_disc_pos h365⟩

/-- **Period-Halving Transition to `π`-Spaced Bridge Windows (`paper4.tex`, Section 3,
lines 534--537; Figures 5(b) and 6)**: all seven consecutive `π`-spaced phases
`366.25π`, `367.25π`, `368.25π`, `369.25π`, `370.25π`, `371.25π`, `372.25π` lie inside open
bridge windows (`benchmarkIndicator = 1`), establishing two openings per `2π` cycle. -/
theorem benchmark_period_halving_pi_spaced_windows :
    benchmarkIndicator ((366 + 1 / 4 : ℝ) * Real.pi) = 1 ∧
      benchmarkIndicator ((367 + 1 / 4 : ℝ) * Real.pi) = 1 ∧
      benchmarkIndicator ((368 + 1 / 4 : ℝ) * Real.pi) = 1 ∧
      benchmarkIndicator ((369 + 1 / 4 : ℝ) * Real.pi) = 1 ∧
      benchmarkIndicator ((370 + 1 / 4 : ℝ) * Real.pi) = 1 ∧
      benchmarkIndicator ((371 + 1 / 4 : ℝ) * Real.pi) = 1 ∧
      benchmarkIndicator ((372 + 1 / 4 : ℝ) * Real.pi) = 1 := by
  obtain ⟨hpi_gt, hpi_lt⟩ := pi_bounds_d4; obtain ⟨hr2_gt, hr2_lt⟩ := sqrt_two_bounds
  have h366 : benchmarkDisc ((366 + 1 / 4 : ℝ) * Real.pi) < 0 := by
    have hb := benchmarkDisc_even_quarter_bounds 183
      (t_lo := (366 + 1 / 4 : ℝ) * (31415 / 10000)) (t_hi := (366 + 1 / 4 : ℝ) * (31416 / 10000))
      (u_lo := 38875 / 100000) (u_hi := 38880 / 100000)
      (d2u_lo := -(14995 / 10000)) (d2u_hi := -(14992 / 10000))
      (by push_cast; nlinarith only [hpi_gt]) (by push_cast; nlinarith only [hpi_lt])
      (by linarith) (by linarith) (by linarith) (by linarith)
      (by norm_num) (by norm_num)
      (e_lo := 8232 / 10000) (e_hi := 8235 / 10000)
      (yh_lo := 12144 / 10000) (yh_hi := 12147 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have h2 := hb.2; rw [discrHiNegC_eq] at h2; norm_num at h2
    rw [show (366 + 1 / 4 : ℝ) = 1465 / 4 by norm_num]; linarith
  have h367 : benchmarkDisc ((367 + 1 / 4 : ℝ) * Real.pi) < 0 := by
    have hb := benchmarkDisc_odd_quarter_bounds 183
      (t_lo := (367 + 1 / 4 : ℝ) * (31415 / 10000)) (t_hi := (367 + 1 / 4 : ℝ) * (31416 / 10000))
      (u_lo := 35234 / 100000) (u_hi := 35238 / 100000)
      (d2u_lo := -(14652 / 10000)) (d2u_hi := -(14649 / 10000))
      (by push_cast; nlinarith only [hpi_gt]) (by push_cast; nlinarith only [hpi_lt])
      (by linarith) (by linarith) (by linarith) (by linarith)
      (by norm_num) (by norm_num)
      (e_lo := 8383 / 10000) (e_hi := 8386 / 10000)
      (yh_lo := 11925 / 10000) (yh_hi := 11928 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have h2 := hb.2; rw [discrHiPosC_eq] at h2; norm_num at h2
    rw [show (367 + 1 / 4 : ℝ) = 1469 / 4 by norm_num]; linarith
  have h368 : benchmarkDisc ((368 + 1 / 4 : ℝ) * Real.pi) < 0 := by
    have hb := benchmarkDisc_even_quarter_bounds 184
      (t_lo := (368 + 1 / 4 : ℝ) * (31415 / 10000)) (t_hi := (368 + 1 / 4 : ℝ) * (31416 / 10000))
      (u_lo := 39085 / 100000) (u_hi := 39089 / 100000)
      (d2u_lo := -(15078 / 10000)) (d2u_hi := -(15076 / 10000))
      (by push_cast; nlinarith only [hpi_gt]) (by push_cast; nlinarith only [hpi_lt])
      (by linarith) (by linarith) (by linarith) (by linarith)
      (by norm_num) (by norm_num)
      (e_lo := 8223 / 10000) (e_hi := 8226 / 10000)
      (yh_lo := 12157 / 10000) (yh_hi := 12160 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have h2 := hb.2; rw [discrHiNegC_eq] at h2; norm_num at h2
    rw [show (368 + 1 / 4 : ℝ) = 1473 / 4 by norm_num]; linarith
  have h369 : benchmarkDisc ((369 + 1 / 4 : ℝ) * Real.pi) < 0 := by
    have hb := benchmarkDisc_odd_quarter_bounds 184
      (t_lo := (369 + 1 / 4 : ℝ) * (31415 / 10000)) (t_hi := (369 + 1 / 4 : ℝ) * (31416 / 10000))
      (u_lo := 35444 / 100000) (u_hi := 35448 / 100000)
      (d2u_lo := -(14736 / 10000)) (d2u_hi := -(14733 / 10000))
      (by push_cast; nlinarith only [hpi_gt]) (by push_cast; nlinarith only [hpi_lt])
      (by linarith) (by linarith) (by linarith) (by linarith)
      (by norm_num) (by norm_num)
      (e_lo := 8375 / 10000) (e_hi := 8377 / 10000)
      (yh_lo := 11938 / 10000) (yh_hi := 11941 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have h2 := hb.2; rw [discrHiPosC_eq] at h2; norm_num at h2
    rw [show (369 + 1 / 4 : ℝ) = 1477 / 4 by norm_num]; linarith
  have h370 : benchmarkDisc ((370 + 1 / 4 : ℝ) * Real.pi) < 0 := by
    have hb := benchmarkDisc_even_quarter_bounds 185
      (t_lo := (370 + 1 / 4 : ℝ) * (31415 / 10000)) (t_hi := (370 + 1 / 4 : ℝ) * (31416 / 10000))
      (u_lo := 39294 / 100000) (u_hi := 39299 / 100000)
      (d2u_lo := -(15162 / 10000)) (d2u_hi := -(15159 / 10000))
      (by push_cast; nlinarith only [hpi_gt]) (by push_cast; nlinarith only [hpi_lt])
      (by linarith) (by linarith) (by linarith) (by linarith)
      (by norm_num) (by norm_num)
      (e_lo := 8215 / 10000) (e_hi := 8218 / 10000)
      (yh_lo := 12170 / 10000) (yh_hi := 12173 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have h2 := hb.2; rw [discrHiNegC_eq] at h2; norm_num at h2
    rw [show (370 + 1 / 4 : ℝ) = 1481 / 4 by norm_num]; linarith
  have h371 : benchmarkDisc ((371 + 1 / 4 : ℝ) * Real.pi) < 0 := by
    have hb := benchmarkDisc_odd_quarter_bounds 185
      (t_lo := (371 + 1 / 4 : ℝ) * (31415 / 10000)) (t_hi := (371 + 1 / 4 : ℝ) * (31416 / 10000))
      (u_lo := 35653 / 100000) (u_hi := 35657 / 100000)
      (d2u_lo := -(14820 / 10000)) (d2u_hi := -(14817 / 10000))
      (by push_cast; nlinarith only [hpi_gt]) (by push_cast; nlinarith only [hpi_lt])
      (by linarith) (by linarith) (by linarith) (by linarith)
      (by norm_num) (by norm_num)
      (e_lo := 8366 / 10000) (e_hi := 8369 / 10000)
      (yh_lo := 11950 / 10000) (yh_hi := 11953 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have h2 := hb.2; rw [discrHiPosC_eq] at h2; norm_num at h2
    rw [show (371 + 1 / 4 : ℝ) = 1485 / 4 by norm_num]; linarith
  have h372 : benchmarkDisc ((372 + 1 / 4 : ℝ) * Real.pi) < 0 := by
    have hb := benchmarkDisc_even_quarter_bounds 186
      (t_lo := (372 + 1 / 4 : ℝ) * (31415 / 10000)) (t_hi := (372 + 1 / 4 : ℝ) * (31416 / 10000))
      (u_lo := 39503 / 100000) (u_hi := 39508 / 100000)
      (d2u_lo := -(15246 / 10000)) (d2u_hi := -(15243 / 10000))
      (by push_cast; nlinarith only [hpi_gt]) (by push_cast; nlinarith only [hpi_lt])
      (by linarith) (by linarith) (by linarith) (by linarith)
      (by norm_num) (by norm_num)
      (e_lo := 8206 / 10000) (e_hi := 8209 / 10000)
      (yh_lo := 12183 / 10000) (yh_hi := 12186 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have h2 := hb.2; rw [discrHiNegC_eq] at h2; norm_num at h2
    rw [show (372 + 1 / 4 : ℝ) = 1489 / 4 by norm_num]; linarith
  exact ⟨benchmarkIndicator_eq_one_of_disc_neg h366,
    benchmarkIndicator_eq_one_of_disc_neg h367,
    benchmarkIndicator_eq_one_of_disc_neg h368,
    benchmarkIndicator_eq_one_of_disc_neg h369,
    benchmarkIndicator_eq_one_of_disc_neg h370,
    benchmarkIndicator_eq_one_of_disc_neg h371,
    benchmarkIndicator_eq_one_of_disc_neg h372⟩

/-- **Separation of `π`-Spaced Bridge Windows by Closed Gaps (`paper4.tex`, Figure 6)**:
between every pair of consecutive `π`-spaced openings in `366.25π .. 372.25π`, the intermediate
three-quarter-`π` times `366.75π .. 371.75π` remain strictly closed (`benchmarkIndicator = 0`),
proving that the `π`-spaced bridge windows are isolated intervals rather than a single merged
window. -/
theorem benchmark_period_halving_alternating_closed_gaps :
    ∀ k : ℕ, 366 ≤ k → k ≤ 371 →
      benchmarkIndicator (((k : ℝ) + 1 / 4) * Real.pi) = 1 ∧
        benchmarkIndicator (((k : ℝ) + 3 / 4) * Real.pi) = 0 ∧
        benchmarkIndicator ((((k + 1 : ℕ) : ℝ) + 1 / 4) * Real.pi) = 1 := by
  intro k hk1 hk2
  have hmid : 0 < benchmarkDisc (((k : ℝ) + 3 / 4) * Real.pi) :=
    benchmarkDisc_pos_of_three_quarter_pi k (by exact_mod_cast hk1)
      (by exact_mod_cast hk2.trans (by decide : 371 ≤ 372))
  obtain ⟨h366, h367, h368, h369, h370, h371, h372⟩ := benchmark_period_halving_pi_spaced_windows
  have hlr : benchmarkIndicator (((k : ℝ) + 1 / 4) * Real.pi) = 1 ∧
      benchmarkIndicator ((((k + 1 : ℕ) : ℝ) + 1 / 4) * Real.pi) = 1 := by
    interval_cases k
    · refine ⟨h366, ?_⟩
      simpa [show (((366 + 1 : ℕ) : ℝ) + 1 / 4) = 367 + 1 / 4 by norm_num] using h367
    · refine ⟨h367, ?_⟩
      simpa [show (((367 + 1 : ℕ) : ℝ) + 1 / 4) = 368 + 1 / 4 by norm_num] using h368
    · refine ⟨h368, ?_⟩
      simpa [show (((368 + 1 : ℕ) : ℝ) + 1 / 4) = 369 + 1 / 4 by norm_num] using h369
    · refine ⟨h369, ?_⟩
      simpa [show (((369 + 1 : ℕ) : ℝ) + 1 / 4) = 370 + 1 / 4 by norm_num] using h370
    · refine ⟨h370, ?_⟩
      simpa [show (((370 + 1 : ℕ) : ℝ) + 1 / 4) = 371 + 1 / 4 by norm_num] using h371
    · refine ⟨h371, ?_⟩
      simpa [show (((371 + 1 : ℕ) : ℝ) + 1 / 4) = 372 + 1 / 4 by norm_num] using h372
  exact ⟨hlr.1, benchmarkIndicator_eq_zero_of_disc_pos hmid, hlr.2⟩

/-- **Inequivalent Alternating Phase Classes (`paper4.tex`, Section 3, line 536 and Figure 5(b),
line 565)**: in the period-halved regime, the even and odd phase classes within each `2π` cycle
have strictly distinct discriminant depths (`benchmarkDisc (368.25π) < -8` vs.
`-3 < benchmarkDisc (369.25π) < 0`), reflecting the alternating shape and width of the two
inequivalent bridge windows per `2π` cycle. -/
theorem benchmark_inequivalent_phase_classes :
    benchmarkDisc ((368 + 1 / 4 : ℝ) * Real.pi) < -8 ∧
      -3 < benchmarkDisc ((369 + 1 / 4 : ℝ) * Real.pi) ∧
      benchmarkDisc ((369 + 1 / 4 : ℝ) * Real.pi) < 0 ∧
      benchmarkDisc ((368 + 1 / 4 : ℝ) * Real.pi) ≠
        benchmarkDisc ((369 + 1 / 4 : ℝ) * Real.pi) := by
  obtain ⟨hpi_gt, hpi_lt⟩ := pi_bounds_d4; obtain ⟨hr2_gt, hr2_lt⟩ := sqrt_two_bounds
  have hbe := benchmarkDisc_even_quarter_bounds 184
    (t_lo := (368 + 1 / 4 : ℝ) * (31415 / 10000)) (t_hi := (368 + 1 / 4 : ℝ) * (31416 / 10000))
    (u_lo := 39085 / 100000) (u_hi := 39089 / 100000)
    (d2u_lo := -(15078 / 10000)) (d2u_hi := -(15076 / 10000))
    (by push_cast; nlinarith only [hpi_gt]) (by push_cast; nlinarith only [hpi_lt])
    (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
    (e_lo := 8223 / 10000) (e_hi := 8226 / 10000)
    (yh_lo := 12157 / 10000) (yh_hi := 12160 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hbo := benchmarkDisc_odd_quarter_bounds 184
    (t_lo := (369 + 1 / 4 : ℝ) * (31415 / 10000)) (t_hi := (369 + 1 / 4 : ℝ) * (31416 / 10000))
    (u_lo := 35444 / 100000) (u_hi := 35448 / 100000)
    (d2u_lo := -(14736 / 10000)) (d2u_hi := -(14733 / 10000))
    (by push_cast; nlinarith only [hpi_gt]) (by push_cast; nlinarith only [hpi_lt])
    (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
    (e_lo := 8375 / 10000) (e_hi := 8377 / 10000)
    (yh_lo := 11938 / 10000) (yh_hi := 11941 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hnum := hbe.2; rw [discrHiNegC_eq] at hnum; norm_num at hnum
    rw [show (368 + 1 / 4 : ℝ) = 1473 / 4 by norm_num]; linarith
  · have hnum := hbo.1; rw [discrLoPosC_eq] at hnum; norm_num at hnum
    rw [show (369 + 1 / 4 : ℝ) = 1477 / 4 by norm_num]; linarith
  · have hnum := hbo.2; rw [discrHiPosC_eq] at hnum; norm_num at hnum
    rw [show (369 + 1 / 4 : ℝ) = 1477 / 4 by norm_num]; linarith
  · have h1 := hbe.2; rw [discrHiNegC_eq] at h1; norm_num at h1
    have h2 := hbo.1; rw [discrLoPosC_eq] at h2; norm_num at h2
    rw [show (368 + 1 / 4 : ℝ) = 1473 / 4 by norm_num,
      show (369 + 1 / 4 : ℝ) = 1477 / 4 by norm_num]; linarith

end Papers.arxiv_2601_10736.Dynamics

end
