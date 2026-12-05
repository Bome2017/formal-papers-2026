/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yitzchak Shmalo, "Finite-state
   counterexamples to Ross's second queueing conjecture", arXiv:2609.25084 (v1),
   https://arxiv.org/abs/2609.25084. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Random-Offset Dyadic `L¹` Approximation of Bounded Measurable Paths

This module provides the random-offset dyadic grid sampling operator `shiftedDyadicPoint` and
proves that for every bounded measurable path `g : ℝ → ℝ`, the averaged `L¹(a, b]` approximation
error `∫_0^1 ∫_a^b |g(shiftedDyadicPoint n θ s) - g(s)| ds dθ` converges to `0` as `n → ∞`.
This decouples pathwise functional expectations of general stationary environments into finite-grid
expectations in the stationary workload balance proof (`Section 2.3` of `arXiv:2609.25084v1`).

## Main declarations

- `Papers.«arxiv-2609.25084».shiftedDyadicPoint`:
  random-offset dyadic grid point `((⌊s * 2^n - θ⌋ : ℝ) + θ) / 2^n`.
- `Papers.«arxiv-2609.25084».shiftedDyadicPoint_mem_Ioc`:
  inclusion `shiftedDyadicPoint n θ s ∈ (s - 2⁻ⁿ, s]`.
- `Papers.«arxiv-2609.25084».measurable_shiftedDyadicPoint`:
  joint measurability of `(θ, s) ↦ shiftedDyadicPoint n θ s`.
- `Papers.«arxiv-2609.25084».integral_Ioc_abs_shiftedDyadic_continuous`,
  `Papers.«arxiv-2609.25084».integral_Ioc_abs_shiftedDyadic_tendsto_zero`:
  uniform `L¹` convergence for continuous functions and averaged `L¹` convergence for general
  bounded measurable functions.

## Source correspondence

- `main.tex`:
  - Section 2.3 (`\eqref{eq:balance}`): auxiliary discretization used to pass the martingale /
    Poisson compensation identity from finite-dimensional cylinder environments to arbitrary
    jointly measurable bounded stationary environments.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2609_25084

section ShiftedDyadic

/-- Random-offset dyadic grid approximation `s ↦ ((⌊s * 2^n - θ⌋ : ℝ) + θ) / 2^n` used to
approximate any jointly measurable stationary environment by countably-evaluated step paths. -/
@[expose] def shiftedDyadicPoint (n : ℕ) (θ s : ℝ) : ℝ :=
  ((⌊s * (2 : ℝ) ^ n - θ⌋ : ℝ) + θ) / (2 : ℝ) ^ n

theorem shiftedDyadicPoint_def (n : ℕ) (θ s : ℝ) :
    shiftedDyadicPoint n θ s = ((⌊s * (2 : ℝ) ^ n - θ⌋ : ℝ) + θ) / (2 : ℝ) ^ n := rfl

/-- Every shifted dyadic grid point `shiftedDyadicPoint n θ s` lies in `(s - 2⁻ⁿ, s]`. -/
theorem shiftedDyadicPoint_mem_Ioc (n : ℕ) (θ s : ℝ) :
    shiftedDyadicPoint n θ s ∈ Set.Ioc (s - (2 : ℝ)⁻¹ ^ n) s := by
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hfl : (⌊s * (2 : ℝ) ^ n - θ⌋ : ℝ) ≤ s * (2 : ℝ) ^ n - θ := Int.floor_le _
  have hlt : s * (2 : ℝ) ^ n - θ < (⌊s * (2 : ℝ) ^ n - θ⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hinv : ((2 : ℝ)⁻¹ ^ n) * (2 : ℝ) ^ n = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
  have hprod : ((⌊s * (2 : ℝ) ^ n - θ⌋ : ℝ) + θ) / (2 : ℝ) ^ n * (2 : ℝ) ^ n =
      (⌊s * (2 : ℝ) ^ n - θ⌋ : ℝ) + θ := div_mul_cancel₀ _ h2n_pos.ne'
  dsimp [shiftedDyadicPoint]
  rw [Set.mem_Ioc, sub_lt_iff_lt_add, div_le_iff₀ h2n_pos]
  refine ⟨lt_of_mul_lt_mul_right ?_ h2n_pos.le, by linarith⟩
  rw [add_mul, hprod, hinv]
  linarith

/-- Joint measurability of `(θ, s) ↦ shiftedDyadicPoint n θ s`. -/
theorem measurable_shiftedDyadicPoint (n : ℕ) :
    Measurable fun q : ℝ × ℝ ↦ shiftedDyadicPoint n q.1 q.2 :=
  ((Measurable.of_discrete.comp
    (Measurable.floor ((measurable_snd.mul measurable_const).sub measurable_fst))).add
      measurable_fst).div_const _

/-- Measurability of `s ↦ shiftedDyadicPoint n θ s` for fixed offset `θ`. -/
theorem measurable_shiftedDyadicPoint_snd (n : ℕ) (θ : ℝ) :
    Measurable fun s ↦ shiftedDyadicPoint n θ s :=
  ((Measurable.of_discrete.comp
    (Measurable.floor ((measurable_id.mul measurable_const).sub measurable_const))).add
      measurable_const).div_const _

private def dyadicApproxErr (g φ : ℝ → ℝ) (u : ℝ) : ℝ :=
  |g u - φ u|

private lemma measurable_dyadicApproxErr {g φ : ℝ → ℝ} (hg : Measurable g) (hφ : Continuous φ) :
    Measurable (dyadicApproxErr g φ) :=
  continuous_abs.measurable.comp (hg.sub hφ.measurable)

private lemma dyadicApproxErr_le {g φ : ℝ → ℝ} {M Cφ : ℝ}
    (hg_nn : ∀ u, 0 ≤ g u) (hg_le : ∀ u, g u ≤ M) (hCφ : ∀ u, |φ u| ≤ Cφ) (u : ℝ) :
    dyadicApproxErr g φ u ≤ M + Cφ := by
  calc |g u - φ u| ≤ |g u| + |φ u| := abs_sub _ _
    _ ≤ M + Cφ := add_le_add (by rw [abs_of_nonneg (hg_nn u)]; exact hg_le u) (hCφ u)

/-- Uniform `L¹(a, b]` convergence of random-offset dyadic sampling for continuous functions. -/
theorem integral_Ioc_abs_shiftedDyadic_continuous {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    {a b : ℝ} (hab : a ≤ b) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ θ : ℝ,
      ∫ s in Set.Ioc a b, |φ (shiftedDyadicPoint n θ s) - φ s| ≤ δ := by
  have hφ_unif : UniformContinuousOn φ (Set.Icc (a - 1) b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hφ_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hφ_unif
  obtain ⟨η, hη, hφ_mod⟩ := hφ_unif (δ / (b - a + 1)) (by positivity)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hη (by norm_num : (1 / 2 : ℝ) < 1)
  rw [one_div] at hN
  refine ⟨N, fun n hn θ ↦ ?_⟩
  have h2n_lt : (2 : ℝ)⁻¹ ^ n < η :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans_lt hN
  have h2n_le_one : (2 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hmod_s (s : ℝ) (hs : s ∈ Set.Ioc a b) :
      |φ (shiftedDyadicPoint n θ s) - φ s| ≤ δ / (b - a + 1) := by
    have hmem := shiftedDyadicPoint_mem_Ioc n θ s
    refine le_of_lt (hφ_mod _ ⟨by linarith [hs.1, hmem.1, h2n_le_one], hmem.2.trans hs.2⟩
      _ ⟨by linarith [hs.1], hs.2⟩ ?_)
    rw [Real.dist_eq, abs_of_nonpos (by linarith [hmem.2]), neg_sub]
    linarith [hmem.1, h2n_lt]
  have hnonneg_int : 0 ≤ ∫ s in Set.Ioc a b, |φ (shiftedDyadicPoint n θ s) - φ s| :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ abs_nonneg _
  calc ∫ s in Set.Ioc a b, |φ (shiftedDyadicPoint n θ s) - φ s|
      = ‖∫ s in Set.Ioc a b, |φ (shiftedDyadicPoint n θ s) - φ s|‖ := by
        rw [Real.norm_eq_abs, abs_of_nonneg hnonneg_int]
    _ ≤ (δ / (b - a + 1)) * (volume.restrict (Set.Ioc a b)).real Set.univ :=
        norm_integral_le_of_norm_le_const
          (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
            rw [Real.norm_eq_abs, abs_abs]; exact hmod_s s hs)
    _ = (δ / (b - a + 1)) * (b - a) := by
        simp only [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    _ ≤ δ := by
        have h1 : (b - a) / (b - a + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        calc (δ / (b - a + 1)) * (b - a) = δ * ((b - a) / (b - a + 1)) := by ring
          _ ≤ δ * 1 := mul_le_mul_of_nonneg_left h1 hδ.le
          _ = δ := mul_one _

private lemma integral_theta_shiftedDyadic_eq {h : ℝ → ℝ} (hh : Measurable h)
    {C : ℝ} (hh_nn : ∀ u, 0 ≤ h u) (hh_le : ∀ u, h u ≤ C) (n : ℕ) (s : ℝ) :
    ∫ θ in (0 : ℝ)..1, h (shiftedDyadicPoint n θ s) =
      (2 : ℝ) ^ n * ∫ u in (s - (2 : ℝ)⁻¹ ^ n)..s, h u := by
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2n_ge : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hC_nn : 0 ≤ C := (hh_nn 0).trans (hh_le 0)
  have hint_h : IntervalIntegrable h volume (s - 2) (s + 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    exact Integrable.of_bound hh.aestronglyMeasurable C
      (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hh_nn u)]; exact hh_le u)
  obtain ⟨k, r, hr_def, hr0, hr1⟩ :
      ∃ (k : ℤ) (r : ℝ), r = s * (2 : ℝ) ^ n - (k : ℝ) ∧ 0 ≤ r ∧ r < 1 :=
    ⟨⌊s * (2 : ℝ) ^ n⌋, s * (2 : ℝ) ^ n - (⌊s * (2 : ℝ) ^ n⌋ : ℝ), rfl,
      sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
  have hk_le : (k : ℝ) ≤ s * (2 : ℝ) ^ n := by linarith
  have hk_gt : s * (2 : ℝ) ^ n < (k : ℝ) + 1 := by linarith
  have hcongr1 : Set.EqOn (fun θ ↦ h (shiftedDyadicPoint n θ s))
      (fun θ ↦ h ((θ + (k : ℝ)) / (2 : ℝ) ^ n)) (Set.uIoc 0 r) := by
    intro θ hθ
    rw [Set.uIoc_of_le hr0] at hθ
    have hfl : ⌊s * (2 : ℝ) ^ n - θ⌋ = k := by
      rw [Int.floor_eq_iff]
      have heq : s * (2 : ℝ) ^ n - θ = (k : ℝ) + (r - θ) := by rw [hr_def]; ring
      rw [heq]; constructor <;> linarith [hθ.1, hθ.2]
    dsimp [shiftedDyadicPoint]; rw [hfl, add_comm (k : ℝ) θ]
  have hcongr2 : Set.EqOn (fun θ ↦ h (shiftedDyadicPoint n θ s))
      (fun θ ↦ h ((θ + ((k - 1 : ℤ) : ℝ)) / (2 : ℝ) ^ n)) (Set.uIoc r 1) := by
    intro θ hθ
    rw [Set.uIoc_of_le hr1.le] at hθ
    have hfl : ⌊s * (2 : ℝ) ^ n - θ⌋ = k - 1 := by
      rw [Int.floor_eq_iff]
      have heq : s * (2 : ℝ) ^ n - θ = ((k - 1 : ℤ) : ℝ) + (1 + r - θ) := by
        rw [hr_def]; push_cast; ring
      rw [heq]; constructor <;> linarith [hθ.1, hθ.2]
    dsimp [shiftedDyadicPoint]; rw [hfl, add_comm ((k - 1 : ℤ) : ℝ) θ]
  have hsub1 : Set.uIcc ((0 + (k : ℝ)) / (2 : ℝ) ^ n) ((r + (k : ℝ)) / (2 : ℝ) ^ n) ⊆
      Set.uIcc (s - 2) (s + 2) := by
    rw [Set.uIcc_of_le (div_le_div_of_nonneg_right (by linarith) h2n_pos.le),
      Set.uIcc_of_le (by linarith)]
    refine Set.Icc_subset_Icc ?_ ?_
    · rw [le_div_iff₀ h2n_pos]; nlinarith
    · rw [div_le_iff₀ h2n_pos]; nlinarith
  have hsub2 : Set.uIcc ((r + ((k - 1 : ℤ) : ℝ)) / (2 : ℝ) ^ n)
      ((1 + ((k - 1 : ℤ) : ℝ)) / (2 : ℝ) ^ n) ⊆ Set.uIcc (s - 2) (s + 2) := by
    rw [Set.uIcc_of_le (div_le_div_of_nonneg_right (by linarith) h2n_pos.le),
      Set.uIcc_of_le (by linarith)]
    refine Set.Icc_subset_Icc ?_ ?_
    · rw [le_div_iff₀ h2n_pos]; push_cast; nlinarith
    · rw [div_le_iff₀ h2n_pos]; push_cast; nlinarith
  have h_int1 : IntervalIntegrable (fun θ ↦ h (shiftedDyadicPoint n θ s)) volume 0 r := by
    rw [intervalIntegrable_congr hcongr1]
    simp_rw [div_eq_mul_inv]
    convert (IntervalIntegrable.comp_mul_right (hint_h.mono_set hsub1)
      (c := ((2 : ℝ) ^ n)⁻¹)).comp_add_right (k : ℝ) using 1 <;>
      (field_simp [h2n_pos.ne']; ring)
  have h_int2 : IntervalIntegrable (fun θ ↦ h (shiftedDyadicPoint n θ s)) volume r 1 := by
    rw [intervalIntegrable_congr hcongr2]
    simp_rw [div_eq_mul_inv]
    convert (IntervalIntegrable.comp_mul_right (hint_h.mono_set hsub2)
      (c := ((2 : ℝ) ^ n)⁻¹)).comp_add_right ((k - 1 : ℤ) : ℝ) using 1 <;>
      (push_cast; field_simp [h2n_pos.ne']; ring)
  rw [← intervalIntegral.integral_add_adjacent_intervals h_int1 h_int2,
    intervalIntegral.integral_congr_ae (ae_of_all _ hcongr1),
    intervalIntegral.integral_congr_ae (ae_of_all _ hcongr2),
    intervalIntegral.integral_comp_add_right (f := fun x ↦ h (x / (2 : ℝ) ^ n)),
    intervalIntegral.integral_comp_div (f := h) (hc := h2n_pos.ne'),
    intervalIntegral.integral_comp_add_right (f := fun x ↦ h (x / (2 : ℝ) ^ n)),
    intervalIntegral.integral_comp_div (f := h) (hc := h2n_pos.ne')]
  simp_rw [smul_eq_mul]
  rw [← mul_add, add_comm (∫ u in _.._, h u)]
  have heq_lo : (r + ((k - 1 : ℤ) : ℝ)) / (2 : ℝ) ^ n = s - (2 : ℝ)⁻¹ ^ n := by
    rw [hr_def, inv_pow]; push_cast; field_simp [h2n_pos.ne']; ring
  have heq_mid : (1 + ((k - 1 : ℤ) : ℝ)) / (2 : ℝ) ^ n = (0 + (k : ℝ)) / (2 : ℝ) ^ n := by
    push_cast; ring
  have heq_hi : (r + (k : ℝ)) / (2 : ℝ) ^ n = s := by
    rw [hr_def]; field_simp [h2n_pos.ne']; ring
  symm
  rw [← heq_lo, ← heq_hi, ← intervalIntegral.integral_add_adjacent_intervals
    (b := (1 + ((k - 1 : ℤ) : ℝ)) / (2 : ℝ) ^ n)]
  · rw [heq_mid]
  · exact hint_h.mono_set hsub2
  · exact hint_h.mono_set (by convert hsub1 using 2)

private lemma integral_theta_Ioc_shiftedDyadic_le {h : ℝ → ℝ} (hh : Measurable h)
    {C : ℝ} (hh_nn : ∀ u, 0 ≤ h u) (hh_le : ∀ u, h u ≤ C) (a b : ℝ) (n : ℕ) :
    (∫ θ in (0 : ℝ)..1, ∫ s in Set.Ioc a b, h (shiftedDyadicPoint n θ s)) ≤
      ∫ u in Set.Ioc (a - 1) b, h u := by
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hC_nn : 0 ≤ C := (hh_nn 0).trans (hh_le 0)
  have hfub : (∫ θ in (0 : ℝ)..1, ∫ s in Set.Ioc a b, h (shiftedDyadicPoint n θ s)) =
      ∫ s in Set.Ioc a b, ∫ θ in (0 : ℝ)..1, h (shiftedDyadicPoint n θ s) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    have hprod : Integrable (fun q : ℝ × ℝ ↦ h (shiftedDyadicPoint n q.1 q.2))
        ((volume.restrict (Set.Ioc 0 1)).prod (volume.restrict (Set.Ioc a b))) :=
      Integrable.of_bound (hh.comp (measurable_shiftedDyadicPoint n)).aestronglyMeasurable
        C (ae_of_all _ fun q ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hh_nn _)]; exact hh_le _)
    exact MeasureTheory.integral_integral_swap hprod
  rw [hfub]
  simp_rw [integral_theta_shiftedDyadic_eq hh hh_nn hh_le n]
  let W : Set (ℝ × ℝ) := {q | q.1 - (2 : ℝ)⁻¹ ^ n < q.2 ∧ q.2 ≤ q.1}
  have hW : MeasurableSet W :=
    (measurableSet_lt (measurable_fst.sub measurable_const) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  have hle_s (s : ℝ) : s - (2 : ℝ)⁻¹ ^ n ≤ s :=
    sub_le_self s (pow_nonneg (by norm_num) n)
  have hstep_s (s : ℝ) (hs : s ∈ Set.Ioc a b) :
      (2 : ℝ) ^ n * ∫ u in (s - (2 : ℝ)⁻¹ ^ n)..s, h u =
        ∫ u in Set.Ioc (a - 1) b, (2 : ℝ) ^ n * W.indicator (fun q ↦ h q.2) (s, u) := by
    rw [← intervalIntegral.integral_const_mul]
    have hs_meas : MeasurableSet (Set.Ioc (s - (2 : ℝ)⁻¹ ^ n) s) := measurableSet_Ioc
    have hab_meas : MeasurableSet (Set.Ioc (a - 1) b) := measurableSet_Ioc
    rw [intervalIntegral.integral_of_le (μ := (volume : Measure ℝ)) (hle_s s),
      ← MeasureTheory.integral_indicator hs_meas,
      ← MeasureTheory.integral_indicator hab_meas]
    refine MeasureTheory.integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    by_cases hsu : s - (2 : ℝ)⁻¹ ^ n < u ∧ u ≤ s
    · have h2n_le1 : (2 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hmem : u ∈ Set.Ioc (a - 1) b := ⟨by linarith [hs.1, hsu.1, h2n_le1], hsu.2.trans hs.2⟩
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (show u ∈ Set.Ioc _ _ from hsu),
        Set.indicator_of_mem (show (s, u) ∈ W from hsu)]
    · rw [Set.indicator_of_notMem (show u ∉ Set.Ioc _ _ from hsu)]
      by_cases hmem : u ∈ Set.Ioc (a - 1) b
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem (show (s, u) ∉ W from hsu), mul_zero]
      · rw [Set.indicator_of_notMem hmem]
  have hswap2 : (∫ s in Set.Ioc a b,
      ∫ u in Set.Ioc (a - 1) b, (2 : ℝ) ^ n * W.indicator (fun q ↦ h q.2) (s, u)) =
      ∫ u in Set.Ioc (a - 1) b,
        ∫ s in Set.Ioc a b, (2 : ℝ) ^ n * W.indicator (fun q ↦ h q.2) (s, u) := by
    refine MeasureTheory.integral_integral_swap ?_
    refine Integrable.of_bound
      (measurable_const.mul ((hh.comp measurable_snd).indicator hW)).aestronglyMeasurable
      ((2 : ℝ) ^ n * C) (ae_of_all _ fun q ↦ ?_)
    dsimp only [Function.uncurry_def]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos h2n_pos]
    refine mul_le_mul_of_nonneg_left ?_ h2n_pos.le
    by_cases hqW : q ∈ W
    · rw [Set.indicator_of_mem hqW, abs_of_nonneg (hh_nn _)]; exact hh_le _
    · rw [Set.indicator_of_notMem hqW, abs_zero]; exact hC_nn
  rw [setIntegral_congr_fun measurableSet_Ioc hstep_s, hswap2]
  have hint_lhs : Integrable (fun u ↦ ∫ s in Set.Ioc a b,
      (2 : ℝ) ^ n * W.indicator (fun q ↦ h q.2) (s, u))
      (volume.restrict (Set.Ioc (a - 1) b)) := by
    have hK_swap : Integrable (fun q : ℝ × ℝ ↦
        (2 : ℝ) ^ n * W.indicator (fun q ↦ h q.2) (q.2, q.1))
        ((volume.restrict (Set.Ioc (a - 1) b)).prod (volume.restrict (Set.Ioc a b))) :=
      Integrable.of_bound
        ((measurable_const.mul ((hh.comp measurable_snd).indicator hW)).comp
          measurable_swap).aestronglyMeasurable
        ((2 : ℝ) ^ n * C) (ae_of_all _ fun q ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos h2n_pos]
          refine mul_le_mul_of_nonneg_left ?_ h2n_pos.le
          by_cases hqW : (q.2, q.1) ∈ W
          · rw [Set.indicator_of_mem hqW, abs_of_nonneg (hh_nn _)]; exact hh_le _
          · rw [Set.indicator_of_notMem hqW, abs_zero]; exact hC_nn)
    exact hK_swap.integral_prod_left
  have hint_rhs : Integrable h (volume.restrict (Set.Ioc (a - 1) b)) :=
    Integrable.of_bound hh.aestronglyMeasurable C
      (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hh_nn _)]; exact hh_le _)
  refine MeasureTheory.integral_mono_ae hint_lhs hint_rhs
    (ae_restrict_of_forall_mem measurableSet_Ioc fun u _ ↦ ?_)
  dsimp only
  have hsec : {s : ℝ | (s, u) ∈ W} = Set.Ico u (u + (2 : ℝ)⁻¹ ^ n) := by
    ext s; simp only [W, Set.mem_ofPred_eq, Set.mem_Ico]; constructor <;> intro h <;>
      exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
  have heq_in : (fun s : ℝ ↦ (2 : ℝ) ^ n * W.indicator (fun q ↦ h q.2) (s, u)) =
      (Set.Ico u (u + (2 : ℝ)⁻¹ ^ n)).indicator (fun _ ↦ (2 : ℝ) ^ n * h u) := by
    ext s
    by_cases hsu : (s, u) ∈ W
    · have hsI : s ∈ Set.Ico u (u + (2 : ℝ)⁻¹ ^ n) := hsec ▸ hsu
      rw [Set.indicator_of_mem hsu, Set.indicator_of_mem hsI]
    · have hsI : s ∉ Set.Ico u (u + (2 : ℝ)⁻¹ ^ n) := hsec ▸ hsu
      rw [Set.indicator_of_notMem hsu, Set.indicator_of_notMem hsI, mul_zero]
  rw [heq_in, setIntegral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul,
    Measure.real]
  have hvol_le : (volume (Set.Ioc a b ∩ Set.Ico u (u + (2 : ℝ)⁻¹ ^ n))).toReal ≤
      (2 : ℝ)⁻¹ ^ n := by
    have hle_enn : volume (Set.Ioc a b ∩ Set.Ico u (u + (2 : ℝ)⁻¹ ^ n)) ≤
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) := by
      calc volume (Set.Ioc a b ∩ Set.Ico u (u + (2 : ℝ)⁻¹ ^ n))
          ≤ volume (Set.Ico u (u + (2 : ℝ)⁻¹ ^ n)) := measure_mono Set.inter_subset_right
        _ = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) := by
            rw [Real.volume_Ico]; congr 1; ring
    calc (volume (Set.Ioc a b ∩ Set.Ico u (u + (2 : ℝ)⁻¹ ^ n))).toReal
        ≤ (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
      _ = (2 : ℝ)⁻¹ ^ n := ENNReal.toReal_ofReal (by positivity)
  have hinv : ((2 : ℝ)⁻¹ ^ n) * ((2 : ℝ) ^ n) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
  calc (volume (Set.Ioc a b ∩ Set.Ico u (u + (2 : ℝ)⁻¹ ^ n))).toReal *
        ((2 : ℝ) ^ n * h u)
      ≤ (2 : ℝ)⁻¹ ^ n * ((2 : ℝ) ^ n * h u) :=
        mul_le_mul_of_nonneg_right hvol_le (mul_nonneg h2n_pos.le (hh_nn u))
    _ = (((2 : ℝ)⁻¹ ^ n) * ((2 : ℝ) ^ n)) * h u := by ring
    _ = h u := by rw [hinv, one_mul]

private lemma integral_le_add_add_of_le {μ : Measure ℝ} {f₀ f₁ f₂ f₃ : ℝ → ℝ}
    (h₀ : Integrable f₀ μ) (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ)
    (hpt : ∀ x, f₀ x ≤ f₁ x + f₂ x + f₃ x) :
    ∫ x, f₀ x ∂μ ≤ (∫ x, f₁ x ∂μ) + (∫ x, f₂ x ∂μ) + (∫ x, f₃ x ∂μ) := by
  have h12 : (∫ x, f₁ x ∂μ) + (∫ x, f₂ x ∂μ) = ∫ x, (f₁ x + f₂ x) ∂μ :=
    (integral_add h₁ h₂).symm
  have h123 : (∫ x, (f₁ x + f₂ x) ∂μ) + (∫ x, f₃ x ∂μ) = ∫ x, (f₁ x + f₂ x + f₃ x) ∂μ :=
    (integral_add (h₁.add h₂) h₃).symm
  rw [h12, h123]
  exact MeasureTheory.integral_mono_ae h₀ ((h₁.add h₂).add h₃) (ae_of_all _ hpt)

private lemma integral_Ioc_abs_shiftedDyadic_triangle {g φ : ℝ → ℝ}
    (hg : Measurable g) (hφ : Measurable φ) {M Cφ : ℝ}
    (hg_nn : ∀ u, 0 ≤ g u) (hg_le : ∀ u, g u ≤ M) (hCφ : ∀ u, |φ u| ≤ Cφ)
    {a b : ℝ} (n : ℕ) (θ : ℝ) :
    ∫ s in Set.Ioc a b, |g (shiftedDyadicPoint n θ s) - g s| ≤
      (∫ s in Set.Ioc a b, dyadicApproxErr g φ (shiftedDyadicPoint n θ s)) +
      (∫ s in Set.Ioc a b, |φ (shiftedDyadicPoint n θ s) - φ s|) +
      (∫ s in Set.Ioc a b, dyadicApproxErr g φ s) := by
  have hm1 : Measurable fun s ↦ shiftedDyadicPoint n θ s :=
    measurable_shiftedDyadicPoint_snd n θ
  have hh_meas : Measurable (dyadicApproxErr g φ) :=
    continuous_abs.measurable.comp (hg.sub hφ)
  have hh_nn : ∀ u, 0 ≤ dyadicApproxErr g φ u := fun _ ↦ abs_nonneg _
  have hh_le : ∀ u, dyadicApproxErr g φ u ≤ M + Cφ := dyadicApproxErr_le hg_nn hg_le hCφ
  have hi0 : Integrable (fun s ↦ |g (shiftedDyadicPoint n θ s) - g s|)
      (volume.restrict (Set.Ioc a b)) :=
    Integrable.of_bound
      (continuous_abs.measurable.comp ((hg.comp hm1).sub hg)).aestronglyMeasurable M
      (ae_of_all _ fun s ↦ by
        rw [Real.norm_eq_abs, abs_abs, abs_le]
        constructor <;> linarith [hg_nn (shiftedDyadicPoint n θ s),
          hg_le (shiftedDyadicPoint n θ s), hg_nn s, hg_le s])
  have hi1 : Integrable (fun s ↦ dyadicApproxErr g φ (shiftedDyadicPoint n θ s))
      (volume.restrict (Set.Ioc a b)) :=
    Integrable.of_bound (hh_meas.comp hm1).aestronglyMeasurable (M + Cφ)
      (ae_of_all _ fun s ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hh_nn _)]; exact hh_le _)
  have hi2 : Integrable (fun s ↦ |φ (shiftedDyadicPoint n θ s) - φ s|)
      (volume.restrict (Set.Ioc a b)) :=
    Integrable.of_bound
      (continuous_abs.measurable.comp ((hφ.comp hm1).sub hφ)).aestronglyMeasurable
      (2 * Cφ) (ae_of_all _ fun s ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        calc |φ (shiftedDyadicPoint n θ s) - φ s| ≤ |φ _| + |φ s| := abs_sub _ _
          _ ≤ Cφ + Cφ := add_le_add (hCφ _) (hCφ _)
          _ = 2 * Cφ := by ring)
  have hi3 : Integrable (dyadicApproxErr g φ) (volume.restrict (Set.Ioc a b)) :=
    Integrable.of_bound hh_meas.aestronglyMeasurable (M + Cφ)
      (ae_of_all _ fun s ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hh_nn _)]; exact hh_le _)
  refine integral_le_add_add_of_le
    (f₀ := fun s ↦ |g (shiftedDyadicPoint n θ s) - g s|)
    (f₁ := fun s ↦ dyadicApproxErr g φ (shiftedDyadicPoint n θ s))
    (f₂ := fun s ↦ |φ (shiftedDyadicPoint n θ s) - φ s|)
    (f₃ := dyadicApproxErr g φ)
    hi0 hi1 hi2 hi3 fun s ↦ ?_
  calc |g (shiftedDyadicPoint n θ s) - g s|
      ≤ |g (shiftedDyadicPoint n θ s) - φ (shiftedDyadicPoint n θ s)| +
          |φ (shiftedDyadicPoint n θ s) - g s| := abs_sub_le _ _ _
    _ ≤ |g (shiftedDyadicPoint n θ s) - φ (shiftedDyadicPoint n θ s)| +
          (|φ (shiftedDyadicPoint n θ s) - φ s| + |φ s - g s|) :=
        add_le_add le_rfl (abs_sub_le (φ (shiftedDyadicPoint n θ s)) (φ s) (g s))
    _ = dyadicApproxErr g φ (shiftedDyadicPoint n θ s) +
          |φ (shiftedDyadicPoint n θ s) - φ s| + dyadicApproxErr g φ s := by
        unfold dyadicApproxErr; rw [abs_sub_comm (φ s) (g s)]; ring

/-- Averaged `L¹(a, b]` convergence of random-offset dyadic grid sampling for any bounded
measurable path `g : ℝ → ℝ`. -/
theorem integral_Ioc_abs_shiftedDyadic_tendsto_zero {g : ℝ → ℝ} (hg : Measurable g)
    {M : ℝ} (hg_nn : ∀ s, 0 ≤ g s) (hg_le : ∀ s, g s ≤ M)
    {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun n : ℕ ↦
      ∫ θ in (0 : ℝ)..1, ∫ s in Set.Ioc a b, |g (shiftedDyadicPoint n θ s) - g s|)
      atTop (𝓝 0) := by
  have hint_g : Integrable g (volume.restrict (Set.Ioc (a - 1) b)) :=
    Integrable.of_bound hg.aestronglyMeasurable M
      (ae_of_all _ fun s ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn s)]; exact hg_le s)
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨φb, hφ_int_le, -⟩ :=
    Integrable.exists_boundedContinuous_integral_sub_le hint_g (show 0 < δ / 6 by linarith)
  obtain ⟨φ, Cφ, hφ_cont, hCφ_nn, hCφ, hφ_int⟩ :
      ∃ (φ : ℝ → ℝ) (Cφ : ℝ), Continuous φ ∧ 0 ≤ Cφ ∧ (∀ x, |φ x| ≤ Cφ) ∧
        (∫ s in Set.Ioc (a - 1) b, dyadicApproxErr g φ s) < δ / 3 :=
    ⟨φb, ‖φb‖, φb.continuous, norm_nonneg φb,
      fun x ↦ by simpa [Real.norm_eq_abs] using φb.norm_coe_le_norm x,
      lt_of_le_of_lt (by simpa [Real.norm_eq_abs, dyadicApproxErr] using hφ_int_le) (by linarith)⟩
  obtain ⟨N, hpiece2⟩ := integral_Ioc_abs_shiftedDyadic_continuous hφ_cont hab
    (show 0 < δ / 3 by linarith)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hnonneg_outer : 0 ≤ ∫ θ in (0 : ℝ)..1,
      ∫ s in Set.Ioc a b, |g (shiftedDyadicPoint n θ s) - g s| :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
      setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ abs_nonneg _
  rw [abs_of_nonneg hnonneg_outer]
  have hh_meas : Measurable (dyadicApproxErr g φ) := measurable_dyadicApproxErr hg hφ_cont
  have hh_nn : ∀ u, 0 ≤ dyadicApproxErr g φ u := fun _ ↦ abs_nonneg _
  have hh_le : ∀ u, dyadicApproxErr g φ u ≤ M + Cφ := dyadicApproxErr_le hg_nn hg_le hCφ
  have hpiece1 : (∫ θ in (0 : ℝ)..1,
      ∫ s in Set.Ioc a b, dyadicApproxErr g φ (shiftedDyadicPoint n θ s)) < δ / 3 :=
    (integral_theta_Ioc_shiftedDyadic_le hh_meas hh_nn hh_le a b n).trans_lt hφ_int
  have hpiece3 : ∫ s in Set.Ioc a b, dyadicApproxErr g φ s < δ / 3 := by
    have hint_err_big : Integrable (dyadicApproxErr g φ) (volume.restrict (Set.Ioc (a - 1) b)) :=
      Integrable.of_bound hh_meas.aestronglyMeasurable (M + Cφ)
        (ae_of_all _ fun s ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hh_nn _)]; exact hh_le _)
    have hint_err_ind : Integrable ((Set.Ioc a b).indicator (dyadicApproxErr g φ))
        (volume.restrict (Set.Ioc (a - 1) b)) :=
      hint_err_big.indicator measurableSet_Ioc
    calc ∫ s in Set.Ioc a b, dyadicApproxErr g φ s
        = ∫ s in Set.Ioc (a - 1) b, (Set.Ioc a b).indicator (dyadicApproxErr g φ) s := by
          rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
            Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc (by linarith) le_rfl)]
      _ ≤ ∫ s in Set.Ioc (a - 1) b, dyadicApproxErr g φ s :=
          MeasureTheory.integral_mono_ae hint_err_ind hint_err_big
            (ae_of_all _ fun s ↦ by by_cases hs : s ∈ Set.Ioc a b <;> simp [hs, hh_nn s])
      _ < δ / 3 := hφ_int
  have hint_t1 : IntervalIntegrable
      (fun θ ↦ ∫ s in Set.Ioc a b, dyadicApproxErr g φ (shiftedDyadicPoint n θ s))
      volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hprod : Integrable
        (fun q : ℝ × ℝ ↦ dyadicApproxErr g φ (shiftedDyadicPoint n q.1 q.2))
        ((volume.restrict (Set.Ioc 0 1)).prod (volume.restrict (Set.Ioc a b))) :=
      Integrable.of_bound (hh_meas.comp (measurable_shiftedDyadicPoint n)).aestronglyMeasurable
        (M + Cφ) (ae_of_all _ fun q ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hh_nn _)]; exact hh_le _)
    exact hprod.integral_prod_left
  have hint_lhs : IntervalIntegrable
      (fun θ ↦ ∫ s in Set.Ioc a b, |g (shiftedDyadicPoint n θ s) - g s|) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hm_q : Measurable fun q : ℝ × ℝ ↦ |g (shiftedDyadicPoint n q.1 q.2) - g q.2| :=
      continuous_abs.measurable.comp
        ((hg.comp (measurable_shiftedDyadicPoint n)).sub (hg.comp measurable_snd))
    have hprod : Integrable (fun q : ℝ × ℝ ↦ |g (shiftedDyadicPoint n q.1 q.2) - g q.2|)
        ((volume.restrict (Set.Ioc 0 1)).prod (volume.restrict (Set.Ioc a b))) :=
      Integrable.of_bound hm_q.aestronglyMeasurable M (ae_of_all _ fun q ↦ by
        rw [Real.norm_eq_abs, abs_abs, abs_le]
        constructor <;> linarith [hg_nn (shiftedDyadicPoint n q.1 q.2),
          hg_le (shiftedDyadicPoint n q.1 q.2), hg_nn q.2, hg_le q.2])
    exact hprod.integral_prod_left
  calc ∫ θ in (0 : ℝ)..1, ∫ s in Set.Ioc a b, |g (shiftedDyadicPoint n θ s) - g s|
      ≤ ∫ θ in (0 : ℝ)..1,
          ((∫ s in Set.Ioc a b, dyadicApproxErr g φ (shiftedDyadicPoint n θ s)) +
           (δ / 3) + (∫ s in Set.Ioc a b, dyadicApproxErr g φ s)) :=
        intervalIntegral.integral_mono_on zero_le_one hint_lhs
          ((hint_t1.add intervalIntegrable_const).add intervalIntegrable_const)
          fun θ _ ↦
            (integral_Ioc_abs_shiftedDyadic_triangle
              hg hφ_cont.measurable hg_nn hg_le hCφ n θ).trans
              (by linarith [hpiece2 n hn θ])
    _ = (∫ θ in (0 : ℝ)..1,
          ∫ s in Set.Ioc a b, dyadicApproxErr g φ (shiftedDyadicPoint n θ s)) +
        (∫ _ in (0 : ℝ)..1, δ / 3) +
        (∫ _ in (0 : ℝ)..1, ∫ s in Set.Ioc a b, dyadicApproxErr g φ s) := by
        rw [intervalIntegral.integral_add (hint_t1.add intervalIntegrable_const)
          intervalIntegrable_const,
          intervalIntegral.integral_add hint_t1 intervalIntegrable_const]
    _ < δ / 3 + δ / 3 + δ / 3 := by
        simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
        linarith [hpiece1, hpiece3]
    _ = δ := by ring

end ShiftedDyadic

end Papers.arxiv_2609_25084
