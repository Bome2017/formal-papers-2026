module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bosco Nyandwi, Christian Hägg, Celestin
   Kurujyibwami, Leon Fidele Ruganzu Uwimbabazi, "Voronoi limit measures for iterates of
   constant-coefficient differential operators on rational functions with simple poles",
   arXiv:2604.05189v1, https://arxiv.org/abs/2604.05189. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_05189.PotentialTheory
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.SpecialFunctions.Integrability.Log

/-!
# Asymptotic Total Mass of Distributional Riesz Measures

Proves the general `O(1)` asymptotic total-mass theorem for distributional Riesz measures of
continuous subharmonic functions on `ℂ`: if `u(z) - α log ‖z‖ = O(1)` as `‖z‖ → ∞`, then
`0 ≤ α` and `(2π)⁻¹ Δu` has total mass `ENNReal.ofReal α`, proved under standard Lean axioms via
a sequence of smooth radial logarithmic cutoffs `χ_k(z) = f(log ‖z‖ / log (2 ^ k))` whose
Laplacians satisfy `∫ |Δ χ_k| = O(k⁻¹) → 0`.

## Main declarations

* `Papers.«arxiv-2604.05189».rieszMeasure_univ_of_sub_log_norm_isBigO_one`: total mass of
  `rieszMeasure u` under `u(z) - α log ‖z‖ = O(1)` along `cocompact ℂ`.
* `Papers.«arxiv-2604.05189».rieszMeasure_univ_of_sub_log_norm_tendsto`,
  `Papers.«arxiv-2604.05189».rieszMeasure_univ_of_sub_log_norm_tendsto_zero`: specializations for
  convergent remainders `u(z) - α log ‖z‖ → c` and `→ 0`.
* `Papers.«arxiv-2604.05189».isProbabilityMeasure_rieszMeasure_of_sub_log_norm_isBigO_one`,
  `Papers.«arxiv-2604.05189».isProbabilityMeasure_rieszMeasure_of_sub_log_norm_tendsto`:
  probability-measure specializations for `α = 1`.

## Source correspondence

Reference: `Paper3BoscoArxiv.tex` (`arXiv:2604.05189v1`).

* Subsection 2.5, Remark 5 (`\label{sub:sec2_BH}`):
  `rieszMeasure_univ_of_sub_log_norm_isBigO_one`,
  `isProbabilityMeasure_rieszMeasure_of_sub_log_norm_isBigO_one`.

-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal NNReal CompactlySupported Distributions ContDiff Laplacian

namespace Papers.arxiv_2604_05189

private lemma exists_dyadic_ring_mem {k : ℕ} :
    ∀ {m : ℕ} {z : ℂ}, (2 : ℝ) ^ k ≤ ‖z‖ → ‖z‖ ≤ (2 : ℝ) ^ (k + m) →
      1 ≤ m → ∃ j ∈ Finset.range m,
        z ∈ closedBall (0 : ℂ) ((2 : ℝ) ^ (k + j + 1)) \ ball (0 : ℂ) ((2 : ℝ) ^ (k + j)) := by
  intro m
  induction m with
  | zero => intro _ _ _ hm; omega
  | succ m ih =>
    intro z hlow hhigh _
    rcases m with _ | m'
    · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
      simp only [add_zero, Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt]
      exact ⟨hhigh, hlow⟩
    · by_cases hle : ‖z‖ ≤ (2 : ℝ) ^ (k + (m' + 1))
      · obtain ⟨j, hj, hmem⟩ := ih hlow hle (by omega)
        exact ⟨j, Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans (Nat.lt_succ_self _)), hmem⟩
      · refine ⟨m' + 1, Finset.mem_range.mpr (Nat.lt_succ_self _), ?_⟩
        simp only [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt]
        exact ⟨by simpa [add_assoc] using hhigh, le_of_not_ge hle⟩

private lemma exists_log_cutoff_sequence :
    ∃ (χ : ℕ → 𝓓((⊤ : Opens ℂ), ℝ)) (C : ℝ), 0 ≤ C ∧
      (∀ k, 1 ≤ k → ∀ z : ℂ, ‖z‖ < (2 : ℝ) ^ k → (χ k : ℂ → ℝ) =ᶠ[𝓝 z] fun _ ↦ 1) ∧
      (∀ k, 1 ≤ k → ∀ z : ℂ, (2 : ℝ) ^ (2 * k) < ‖z‖ → (χ k : ℂ → ℝ) =ᶠ[𝓝 z] fun _ ↦ 0) ∧
      (∀ k z, χ k z ∈ Icc (0 : ℝ) 1) ∧
      (∀ k, 1 ≤ k → ∫ z, |Δ (χ k : ℂ → ℝ) z| ≤ C / (k : ℝ)) := by
  let f : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hf : ContDiff ℝ ∞ f := f.contDiff
  have hf1 : ContDiff ℝ ((1 : ℕ∞ω) + 1) (deriv f) :=
    (hf.of_le (by simp : ((1 : ℕ∞ω) + 1 + 1) ≤ (∞ : ℕ∞ω))).deriv'
  have hf2_cont : Continuous (deriv (deriv f)) := hf1.deriv'.continuous
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℝ) 2).exists_bound_of_continuousOn
    hf2_cont.continuousOn
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hM_bound : ∀ t : ℝ, ‖deriv (deriv f) t‖ ≤ M := fun t ↦ by
    by_cases ht : t ∈ closedBall (0 : ℝ) 2
    · exact (hM₀ t ht).trans (le_max_left _ _)
    · have hlt : 2 < |t| := by simpa [mem_closedBall_zero_iff, Real.norm_eq_abs] using ht
      have hzero : (f : ℝ → ℝ) =ᶠ[𝓝 t] fun _ ↦ 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hlt] with s hs
        exact f.zero_of_le_dist (by simpa [dist_zero_right, Real.norm_eq_abs] using hs.le)
      have hd1 : deriv f =ᶠ[𝓝 t] fun _ ↦ 0 :=
        hzero.deriv.trans (Eventually.of_forall fun _ ↦ by simp)
      have hd2 : deriv (deriv f) t = 0 := by
        rw [hd1.deriv_eq]; simp
      rw [hd2, norm_zero]
      exact hM_nn
  have hbuild : ∀ k : ℕ, ∃ χ : 𝓓((⊤ : Opens ℂ), ℝ),
      (1 ≤ k → ∀ z : ℂ, ‖z‖ < (2 : ℝ) ^ k → (χ : ℂ → ℝ) =ᶠ[𝓝 z] fun _ ↦ 1) ∧
      (1 ≤ k → ∀ z : ℂ, (2 : ℝ) ^ (2 * k) < ‖z‖ → (χ : ℂ → ℝ) =ᶠ[𝓝 z] fun _ ↦ 0) ∧
      (∀ z : ℂ, χ z ∈ Icc (0 : ℝ) 1) ∧
      (1 ≤ k → ∀ z : ℂ, (2 : ℝ) ^ k ≤ ‖z‖ →
        |Δ (χ : ℂ → ℝ) z| ≤ M / (((k : ℝ) * Real.log 2) ^ 2 * ‖z‖ ^ 2)) := fun k ↦ by
    by_cases hk : 1 ≤ k
    · let L : ℝ := 2 * (k : ℝ) * Real.log 2
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hL_pos : 0 < L := by positivity
      have hpow_gt_one : (1 : ℝ) < (2 : ℝ) ^ (2 * k) :=
        one_lt_pow₀ one_lt_two (by omega)
      let ρ : ℝ → ℝ := fun s ↦ if s ≤ 1 then 1 else f (Real.log s / L)
      have hρ_one : ∀ s < (2 : ℝ) ^ (2 * k), ρ s = 1 := fun s hs ↦ by
        dsimp only [ρ]
        split_ifs with h1
        · rfl
        · have hs1 : 1 < s := lt_of_not_ge h1
          have hlog_nn : 0 ≤ Real.log s := Real.log_nonneg hs1.le
          have hlog_le : Real.log s ≤ L := by
            have hle : Real.log s ≤ Real.log ((2 : ℝ) ^ (2 * k)) :=
              Real.log_le_log (by positivity) hs.le
            simpa [L, Real.log_pow, mul_assoc] using hle
          refine f.one_of_mem_closedBall ?_
          rw [mem_closedBall_zero_iff, Real.norm_eq_abs,
            abs_of_nonneg (div_nonneg hlog_nn hL_pos.le)]
          exact (div_le_one hL_pos).mpr hlog_le
      have hρ_zero : ∀ s, (2 : ℝ) ^ (4 * k) < s → ρ s = 0 := fun s hs ↦ by
        have hs1 : 1 < s :=
          (one_lt_pow₀ one_lt_two (by omega : 4 * k ≠ 0)).trans hs
        dsimp only [ρ]
        rw [ite_eq_right (not_le.mpr hs1)]
        refine f.zero_of_le_dist ?_
        rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg
          (div_nonneg (Real.log_nonneg hs1.le) hL_pos.le)]
        have hlog_ge : 2 * L ≤ Real.log s := by
          have hle : Real.log ((2 : ℝ) ^ (4 * k)) ≤ Real.log s :=
            Real.log_le_log (by positivity) hs.le
          rw [Real.log_pow] at hle
          push_cast at hle
          dsimp only [L]
          linarith
        exact (le_div_iff₀ hL_pos).mpr hlog_ge
      have hρ_eq_log : ∀ s, 1 < s → ρ =ᶠ[𝓝 s] fun t ↦ f (Real.log t / L) := fun s hs ↦ by
        filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
        dsimp only [ρ]
        rw [ite_eq_right (not_le.mpr ht)]
      have hρ_smooth : ContDiff ℝ ∞ ρ := by
        rw [contDiff_iff_contDiffAt]
        intro s
        by_cases hs : s < (2 : ℝ) ^ (2 * k)
        · have hev : ρ =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) := by
            filter_upwards [isOpen_Iio.mem_nhds hs] with t ht using hρ_one t ht
          exact contDiffAt_const.congr_of_eventuallyEq hev
        · have hs1 : 1 < s := hpow_gt_one.trans_le (le_of_not_gt hs)
          have hlog_sm : ContDiffAt ℝ ∞ (fun t ↦ Real.log t / L) s :=
            (Real.contDiffAt_log.mpr (by linarith)).div_const L
          exact (hf.contDiffAt.comp s hlog_sm).congr_of_eventuallyEq (hρ_eq_log s hs1)
      have hρ_deriv : ∀ s, 1 < s →
          deriv ρ s = deriv f (Real.log s / L) * (L⁻¹ * s⁻¹) := fun s hs ↦ by
        have h1 : HasDerivAt (fun t ↦ Real.log t / L) (L⁻¹ * s⁻¹) s := by
          simpa [div_eq_inv_mul, mul_comm] using
            (Real.hasDerivAt_log (by linarith : s ≠ 0)).div_const L
        have h2 : HasDerivAt (fun t ↦ f (Real.log t / L))
            (deriv f (Real.log s / L) * (L⁻¹ * s⁻¹)) s :=
          ((hf.differentiable (by simp) _).hasDerivAt).comp s h1
        exact (h2.congr_of_eventuallyEq (hρ_eq_log s hs)).deriv
      have hρ_deriv2 : ∀ s, 1 < s →
          deriv (deriv ρ) s =
            deriv (deriv f) (Real.log s / L) * (L⁻¹ * s⁻¹) ^ 2 -
              deriv f (Real.log s / L) * (L⁻¹ * (s ^ 2)⁻¹) := fun s hs ↦ by
        have hs0 : s ≠ 0 := by linarith
        have hev : deriv ρ =ᶠ[𝓝 s] fun t ↦ deriv f (Real.log t / L) * (L⁻¹ * t⁻¹) := by
          filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht using hρ_deriv t ht
        have h1 : HasDerivAt (fun t ↦ Real.log t / L) (L⁻¹ * s⁻¹) s := by
          simpa [div_eq_inv_mul, mul_comm] using (Real.hasDerivAt_log hs0).div_const L
        have ha : HasDerivAt (fun t ↦ deriv f (Real.log t / L))
            (deriv (deriv f) (Real.log s / L) * (L⁻¹ * s⁻¹)) s :=
          ((hf1.differentiable (by simp) _).hasDerivAt).comp s h1
        have hb : HasDerivAt (fun t ↦ L⁻¹ * t⁻¹) (L⁻¹ * (-(s ^ 2)⁻¹)) s :=
          (hasDerivAt_inv hs0).const_mul L⁻¹
        have hmul := ha.mul hb
        rw [(hmul.congr_of_eventuallyEq hev).deriv]
        ring
      let g : ℂ → ℝ := fun z ↦ ρ (‖z‖ ^ 2)
      have hg_smooth : ContDiff ℝ ∞ g := hρ_smooth.comp (contDiff_norm_sq ℝ)
      have hg_supp : HasCompactSupport g := by
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall (0 : ℂ) ((2 : ℝ) ^ (2 * k))) fun z hz ↦ ?_
        by_contra hnot
        have hgt : (2 : ℝ) ^ (2 * k) < ‖z‖ := by
          simpa [mem_closedBall_zero_iff, not_le] using hnot
        have hsq : (2 : ℝ) ^ (4 * k) < ‖z‖ ^ 2 := by
          have h1 : ((2 : ℝ) ^ (2 * k)) ^ 2 < ‖z‖ ^ 2 :=
            sq_lt_sq' (by linarith [show (0 : ℝ) < (2 : ℝ) ^ (2 * k) by positivity]) hgt
          simpa [← pow_mul, show 2 * k * 2 = 4 * k by ring] using h1
        exact hz (hρ_zero (‖z‖ ^ 2) hsq)
      refine ⟨⟨g, hg_smooth, hg_supp, subset_univ _⟩, ?_, ?_, ?_, ?_⟩
      · intro _ z hz
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with w hw
        have hw_lt : ‖w‖ < (2 : ℝ) ^ k := mem_ball_zero_iff.mp hw
        have hsq : ‖w‖ ^ 2 < (2 : ℝ) ^ (2 * k) := by
          have h1 : ‖w‖ ^ 2 < ((2 : ℝ) ^ k) ^ 2 :=
            sq_lt_sq' (by linarith [norm_nonneg w, show (0 : ℝ) < (2 : ℝ) ^ k by positivity]) hw_lt
          simpa [← pow_mul, mul_comm] using h1
        exact hρ_one (‖w‖ ^ 2) hsq
      · intro _ z hz
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
        have hsq : (2 : ℝ) ^ (4 * k) < ‖w‖ ^ 2 := by
          have h1 : ((2 : ℝ) ^ (2 * k)) ^ 2 < ‖w‖ ^ 2 :=
            sq_lt_sq' (by linarith [show (0 : ℝ) < (2 : ℝ) ^ (2 * k) by positivity]) hw
          simpa [← pow_mul, show 2 * k * 2 = 4 * k by ring] using h1
        exact hρ_zero (‖w‖ ^ 2) hsq
      · intro z
        change ρ (‖z‖ ^ 2) ∈ Icc (0 : ℝ) 1
        dsimp only [ρ]
        split_ifs
        · exact ⟨zero_le_one, le_rfl⟩
        · exact ⟨f.nonneg, f.le_one⟩
      · intro _ z hz
        have hpow_gt : (1 : ℝ) < (2 : ℝ) ^ k := one_lt_pow₀ one_lt_two (by omega)
        have hz_gt : 1 < ‖z‖ := hpow_gt.trans_le hz
        have hs1 : 1 < ‖z‖ ^ 2 := one_lt_pow₀ hz_gt two_ne_zero
        have hlap : Δ (g : ℂ → ℝ) z =
            4 * deriv (deriv f) (Real.log (‖z‖ ^ 2) / L) / (L ^ 2 * ‖z‖ ^ 2) := by
          have hrad := (hρ_smooth.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).laplacian_comp_norm_sq z
          rw [Complex.finrank_real_complex] at hrad
          change Δ (fun y : ℂ ↦ ρ (‖y‖ ^ 2)) z = _
          rw [hrad, hρ_deriv (‖z‖ ^ 2) hs1, hρ_deriv2 (‖z‖ ^ 2) hs1]
          have hs0 : ‖z‖ ^ 2 ≠ 0 := by linarith
          have hL0 : L ≠ 0 := hL_pos.ne'
          field_simp [hs0, hL0]
          ring
        change |Δ g z| ≤ _
        rw [hlap, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4),
          abs_of_pos (by positivity : 0 < L ^ 2 * ‖z‖ ^ 2)]
        have hden : 4 / (L ^ 2 * ‖z‖ ^ 2) = 1 / (((k : ℝ) * Real.log 2) ^ 2 * ‖z‖ ^ 2) := by
          dsimp only [L]
          have h1 : (k : ℝ) * Real.log 2 ≠ 0 := by positivity
          have h2 : ‖z‖ ^ 2 ≠ 0 := by linarith
          field_simp [h1, h2]
          ring
        calc 4 * |deriv (deriv f) (Real.log (‖z‖ ^ 2) / L)| / (L ^ 2 * ‖z‖ ^ 2)
            = |deriv (deriv f) (Real.log (‖z‖ ^ 2) / L)| * (4 / (L ^ 2 * ‖z‖ ^ 2)) := by ring
          _ = |deriv (deriv f) (Real.log (‖z‖ ^ 2) / L)| *
                (1 / (((k : ℝ) * Real.log 2) ^ 2 * ‖z‖ ^ 2)) := by rw [hden]
          _ ≤ M * (1 / (((k : ℝ) * Real.log 2) ^ 2 * ‖z‖ ^ 2)) :=
              mul_le_mul_of_nonneg_right
                (by simpa only [Real.norm_eq_abs] using hM_bound (Real.log (‖z‖ ^ 2) / L))
                (by positivity)
          _ = M / (((k : ℝ) * Real.log 2) ^ 2 * ‖z‖ ^ 2) := by ring
    · exact ⟨0, fun h ↦ (hk h).elim, fun h ↦ (hk h).elim,
        fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun h ↦ (hk h).elim⟩
  choose χ hχ1 hχ0 hχ01 hχΔ using hbuild
  let V : ℝ := volume.real (closedBall (0 : ℂ) 1)
  have hV_nn : 0 ≤ V := measureReal_nonneg
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C : ℝ := 4 * V * M / (Real.log 2) ^ 2
  refine ⟨χ, C, by positivity, hχ1, hχ0, hχ01, fun k hk ↦ ?_⟩
  let A : ℕ → Set ℂ := fun j ↦
    closedBall (0 : ℂ) ((2 : ℝ) ^ (k + j + 1)) \ ball (0 : ℂ) ((2 : ℝ) ^ (k + j))
  let c_j : ℕ → ℝ := fun j ↦ M / (((k : ℝ) * Real.log 2) ^ 2 * ((2 : ℝ) ^ (k + j)) ^ 2)
  let maj : ℂ → ℝ := fun z ↦ ∑ j ∈ Finset.range k, (A j).indicator (fun _ ↦ c_j j) z
  have hA_meas : ∀ j, MeasurableSet (A j) := fun _ ↦
    measurableSet_closedBall.diff measurableSet_ball
  have hA_fin : ∀ j, volume (A j) < ⊤ := fun j ↦
    (measure_mono sdiff_subset).trans_lt measure_closedBall_lt_top
  have hterm_int : ∀ j, Integrable ((A j).indicator (fun _ ↦ c_j j)) volume := fun j ↦
    (integrableOn_const (hA_fin j).ne).integrable_indicator (hA_meas j)
  have hmaj_int : Integrable maj volume :=
    integrable_finsetSum (Finset.range k) fun j _ ↦ hterm_int j
  have hΔ_int : Integrable (fun z ↦ |Δ (χ k : ℂ → ℝ) z|) volume :=
    (((χ k).contDiff.of_le (by simp)).continuous_laplacian.abs).integrable_of_hasCompactSupport
      (χ k).hasCompactSupport.laplacian.abs
  have hpt : ∀ z : ℂ, |Δ (χ k : ℂ → ℝ) z| ≤ maj z := fun z ↦ by
    have hmaj_nn : 0 ≤ maj z :=
      Finset.sum_nonneg fun j _ ↦ Set.indicator_nonneg (fun _ _ ↦ by dsimp [c_j]; positivity) z
    by_cases h1 : ‖z‖ < (2 : ℝ) ^ k
    · rw [(InnerProductSpace.laplacian_congr_nhds (hχ1 k hk z h1)).eq_of_nhds,
        InnerProductSpace.laplacian_const]
      simpa using hmaj_nn
    · by_cases h2 : (2 : ℝ) ^ (2 * k) < ‖z‖
      · rw [(InnerProductSpace.laplacian_congr_nhds (hχ0 k hk z h2)).eq_of_nhds,
          InnerProductSpace.laplacian_const]
        simpa using hmaj_nn
      · have hlow : (2 : ℝ) ^ k ≤ ‖z‖ := not_lt.mp h1
        have hhigh : ‖z‖ ≤ (2 : ℝ) ^ (k + k) := by
          simpa [two_mul] using not_lt.mp h2
        obtain ⟨j₀, hj₀, hmem⟩ := exists_dyadic_ring_mem hlow hhigh hk
        have hz_j₀ : (2 : ℝ) ^ (k + j₀) ≤ ‖z‖ := by
          simpa [A, Set.mem_sdiff, mem_ball_zero_iff] using hmem.2
        have hle_c : |Δ (χ k : ℂ → ℝ) z| ≤ c_j j₀ := by
          refine (hχΔ k hk z hlow).trans ?_
          dsimp only [c_j]
          gcongr
        have hsingle : (A j₀).indicator (fun _ ↦ c_j j₀) z ≤ maj z :=
          Finset.single_le_sum (f := fun j ↦ (A j).indicator (fun _ ↦ c_j j) z)
            (fun j _ ↦ Set.indicator_nonneg (fun _ _ ↦ by dsimp [c_j]; positivity) z) hj₀
        exact hle_c.trans (by rwa [Set.indicator_of_mem hmem] at hsingle)
  have hring_int : ∀ j : ℕ,
      ∫ z, (A j).indicator (fun _ ↦ c_j j) z ≤ 4 * V * M / ((k : ℝ) * Real.log 2) ^ 2 := fun j ↦ by
    rw [integral_indicator_const _ (hA_meas j), smul_eq_mul]
    have hvol_le : volume.real (A j) ≤ 4 * ((2 : ℝ) ^ (k + j)) ^ 2 * V := by
      have hsub : volume.real (A j) ≤ volume.real (closedBall (0 : ℂ) ((2 : ℝ) ^ (k + j + 1))) :=
        measureReal_mono sdiff_subset measure_closedBall_lt_top.ne
      rw [Measure.addHaar_real_closedBall' volume (0 : ℂ) (by positivity),
        Complex.finrank_real_complex] at hsub
      calc volume.real (A j)
          ≤ ((2 : ℝ) ^ (k + j + 1)) ^ 2 * V := hsub
        _ = 4 * ((2 : ℝ) ^ (k + j)) ^ 2 * V := by rw [pow_succ]; ring
    calc volume.real (A j) * c_j j
        ≤ (4 * ((2 : ℝ) ^ (k + j)) ^ 2 * V) * c_j j :=
          mul_le_mul_of_nonneg_right hvol_le (by dsimp [c_j]; positivity)
      _ = 4 * V * M / ((k : ℝ) * Real.log 2) ^ 2 := by
          dsimp only [c_j]
          have hpow0 : ((2 : ℝ) ^ (k + j)) ^ 2 ≠ 0 := by positivity
          have hk0 : ((k : ℝ) * Real.log 2) ^ 2 ≠ 0 := by
            have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
            positivity
          field_simp [hpow0, hk0]
  calc ∫ z, |Δ (χ k : ℂ → ℝ) z|
      ≤ ∫ z, maj z := integral_mono hΔ_int hmaj_int hpt
    _ = ∑ j ∈ Finset.range k, ∫ z, (A j).indicator (fun _ ↦ c_j j) z :=
        integral_finsetSum (Finset.range k) fun j _ ↦ hterm_int j
    _ ≤ ∑ _j ∈ Finset.range k, (4 * V * M / ((k : ℝ) * Real.log 2) ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ hring_int j
    _ = (k : ℝ) * (4 * V * M / ((k : ℝ) * Real.log 2) ^ 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = C / (k : ℝ) := by
        dsimp only [C]
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hk0, hlog2_pos.ne']

/-- **Asymptotic total-mass formula for Riesz measures**: if `u : ℂ → ℝ` is continuous and
subharmonic on `ℂ`, and `u(z) - α log ‖z‖ = O(1)` as `z → ∞` (`cocompact ℂ`), then
`0 ≤ α` and `rieszMeasure u Set.univ = ENNReal.ofReal α`. -/
theorem rieszMeasure_univ_of_sub_log_norm_isBigO_one {u : ℂ → ℝ} {α : ℝ}
    (hu_cont : Continuous u)
    (hu_psh : Complex.IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Set.univ)
    (hasymp : Asymptotics.IsBigO (cocompact ℂ)
      (fun z : ℂ ↦ u z - α * Real.log ‖z‖) (fun _ ↦ (1 : ℝ))) :
    0 ≤ α ∧ rieszMeasure u Set.univ = ENNReal.ofReal α := by
  let μ := rieszMeasure u
  have hμ := isDistributionalRieszMeasure_rieszMeasure hu_cont hu_psh
  have hdirac_supp : ∃ R, (Measure.dirac (0 : ℂ)) (closedBall 0 R)ᶜ = 0 := ⟨0, by simp⟩
  have hlog_id : ∀ φ : 𝓓((⊤ : Opens ℂ), ℝ),
      (2 * Real.pi)⁻¹ * ∫ z, (α * Real.log ‖z‖) * Δ (φ : ℂ → ℝ) z = α * φ 0 := fun φ ↦ by
    have h1 := integral_logPotential_mul_laplacian hdirac_supp φ
    rw [integral_dirac] at h1
    have heq : (fun z : ℂ ↦ (α * Real.log ‖z‖) * Δ (φ : ℂ → ℝ) z) =
        fun z ↦ α * (logPotential (Measure.dirac 0) z * Δ (φ : ℂ → ℝ) z) := by
      ext z
      rw [logPotential_def, integral_dirac, sub_zero]
      ring
    rw [heq, integral_const_mul, mul_left_comm, h1]
  obtain ⟨χ, C, hC_nn, hχ1, hχ0, hχ01, hχL1⟩ := exists_log_cutoff_sequence
  obtain ⟨C₀, hC₀_ev⟩ := hasymp.bound
  obtain ⟨R₀, -, hR₀⟩ := hasBasis_cobounded_norm.eventually_iff.mp
    (cobounded_eq_cocompact (α := ℂ) ▸ hC₀_ev)
  let B₀ : ℝ := max C₀ 0
  have hB₀_nn : 0 ≤ B₀ := le_max_right _ _
  have hdiff_k : ∀ k : ℕ, 1 ≤ k → (∫ z, χ k z ∂μ) - α =
      (2 * Real.pi)⁻¹ * ∫ z, (u z - α * Real.log ‖z‖) * Δ (χ k : ℂ → ℝ) z := fun k hk ↦ by
    have hχk_0 : χ k 0 = 1 := (hχ1 k hk 0 (by simp only [norm_zero]; positivity)).self_of_nhds
    have hΔ_c : HasCompactSupport (Δ (χ k : ℂ → ℝ)) := (χ k).hasCompactSupport.laplacian
    have hΔ_cont : Continuous (Δ (χ k : ℂ → ℝ)) :=
      ((χ k).contDiff.of_le (by simp)).continuous_laplacian
    have hint_u : Integrable (fun z ↦ u z * Δ (χ k : ℂ → ℝ) z) volume :=
      hu_cont.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hΔ_cont hΔ_c
    have hint_log : Integrable (fun z ↦ (α * Real.log ‖z‖) * Δ (χ k : ℂ → ℝ) z) volume := by
      have hsm := (TauCeti.locallyIntegrable_log_norm (E := ℂ) (μ := volume)).smul α
      simpa [smul_eq_mul] using hsm.integrable_smul_right_of_hasCompactSupport hΔ_cont hΔ_c
    have hsub_eq : (∫ z, χ k z ∂μ) - α =
        (2 * Real.pi)⁻¹ *
          ((∫ z, u z * Δ (χ k : ℂ → ℝ) z) - ∫ z, (α * Real.log ‖z‖) * Δ (χ k : ℂ → ℝ) z) := by
      rw [mul_sub, hμ.2.2 (χ k), hlog_id (χ k), hχk_0, mul_one]
    rw [hsub_eq, ← integral_sub hint_u hint_log]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    ring
  have hpow_top : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hbound_ev : ∀ᶠ k : ℕ in atTop,
      ‖(∫ z, χ k z ∂μ) - α‖ ≤ (2 * Real.pi)⁻¹ * B₀ * C / (k : ℝ) := by
    filter_upwards [eventually_ge_atTop 1, hpow_top.eventually_ge_atTop (max R₀ 0)] with k hk h2k
    have hΔ_c : HasCompactSupport (Δ (χ k : ℂ → ℝ)) := (χ k).hasCompactSupport.laplacian
    have hΔ_cont : Continuous (Δ (χ k : ℂ → ℝ)) :=
      ((χ k).contDiff.of_le (by simp)).continuous_laplacian
    have hΔ_abs_int : Integrable (fun z ↦ |Δ (χ k : ℂ → ℝ) z|) volume :=
      hΔ_cont.abs.integrable_of_hasCompactSupport hΔ_c.abs
    have hpt_le : ∀ z : ℂ, ‖(u z - α * Real.log ‖z‖) * Δ (χ k : ℂ → ℝ) z‖ ≤
        B₀ * |Δ (χ k : ℂ → ℝ) z| := fun z ↦ by
      by_cases h1 : ‖z‖ < (2 : ℝ) ^ k
      · rw [(InnerProductSpace.laplacian_congr_nhds (hχ1 k hk z h1)).eq_of_nhds,
          InnerProductSpace.laplacian_const]
        simp
      · have hz_ge : R₀ ≤ ‖z‖ := (le_max_left R₀ 0).trans (h2k.trans (not_lt.mp h1))
        have hu_bd : ‖u z - α * Real.log ‖z‖‖ ≤ B₀ := by
          have h := hR₀ hz_ge
          rw [norm_one, mul_one] at h
          exact h.trans (le_max_left _ _)
        rw [norm_mul, Real.norm_eq_abs (Δ (χ k : ℂ → ℝ) z)]
        exact mul_le_mul_of_nonneg_right hu_bd (abs_nonneg _)
    rw [hdiff_k k hk, norm_mul, Real.norm_eq_abs (2 * Real.pi)⁻¹,
      abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
    calc (2 * Real.pi)⁻¹ * ‖∫ z, (u z - α * Real.log ‖z‖) * Δ (χ k : ℂ → ℝ) z‖
        ≤ (2 * Real.pi)⁻¹ * ∫ z, B₀ * |Δ (χ k : ℂ → ℝ) z| :=
          mul_le_mul_of_nonneg_left
            (norm_integral_le_of_norm_le (hΔ_abs_int.const_mul B₀) (ae_of_all _ hpt_le))
            (inv_nonneg.mpr Real.two_pi_pos.le)
      _ = (2 * Real.pi)⁻¹ * B₀ * ∫ z, |Δ (χ k : ℂ → ℝ) z| := by rw [integral_const_mul]; ring
      _ ≤ (2 * Real.pi)⁻¹ * B₀ * (C / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left (hχL1 k hk) (by positivity)
      _ = (2 * Real.pi)⁻¹ * B₀ * C / (k : ℝ) := by ring
  have hlim_sub : Tendsto (fun k : ℕ ↦ (∫ z, χ k z ∂μ) - α) atTop (nhds 0) := by
    refine squeeze_zero_norm' hbound_ev ?_
    have h0 : Tendsto (fun k : ℕ ↦ ((2 * Real.pi)⁻¹ * B₀ * C) * ((k : ℝ)⁻¹)) atTop (nhds 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
        ((2 * Real.pi)⁻¹ * B₀ * C)
    exact h0.congr fun k ↦ by rw [div_eq_mul_inv]
  have hlim_int : Tendsto (fun k : ℕ ↦ ∫ z, χ k z ∂μ) atTop (nhds α) := by
    simpa using hlim_sub.add_const α
  have hα_nn : 0 ≤ α :=
    ge_of_tendsto' hlim_int fun k ↦ integral_nonneg fun z ↦ (hχ01 k z).1
  have hball_le : ∀ k : ℕ, 1 ≤ k → μ (ball 0 ((2 : ℝ) ^ k)) ≤ ENNReal.ofReal α := fun k hk ↦ by
    have hsub_le : ∀ j : ℕ, k ≤ j → μ.real (ball 0 ((2 : ℝ) ^ k)) ≤ ∫ z, χ j z ∂μ :=
      fun j hj ↦ by
        have hball_sub : ball (0 : ℂ) ((2 : ℝ) ^ k) ⊆ ball 0 ((2 : ℝ) ^ j) :=
          ball_subset_ball (pow_le_pow_right₀ one_le_two hj)
        have hlt_top : μ (ball (0 : ℂ) ((2 : ℝ) ^ k)) < ⊤ :=
          (measure_mono ball_subset_closedBall).trans_lt
            (isCompact_closedBall (0 : ℂ) ((2 : ℝ) ^ k)).measure_lt_top
        have hind : Integrable ((ball (0 : ℂ) ((2 : ℝ) ^ k)).indicator (1 : ℂ → ℝ)) μ :=
          (integrableOn_const hlt_top.ne).integrable_indicator measurableSet_ball
        rw [← integral_indicator_one measurableSet_ball]
        refine integral_mono hind
          ((χ j).contDiff.continuous.integrable_of_hasCompactSupport (χ j).hasCompactSupport)
          fun z ↦ ?_
        by_cases hz : z ∈ ball (0 : ℂ) ((2 : ℝ) ^ k)
        · rw [Set.indicator_of_mem hz, Pi.one_apply,
            (hχ1 j (hk.trans hj) z (mem_ball_zero_iff.mp (hball_sub hz))).self_of_nhds]
        · rw [Set.indicator_of_notMem hz]
          exact (hχ01 j z).1
    have hreal_le : μ.real (ball 0 ((2 : ℝ) ^ k)) ≤ α :=
      ge_of_tendsto hlim_int (eventually_atTop.mpr ⟨k, hsub_le⟩)
    have hlt_top : μ (ball (0 : ℂ) ((2 : ℝ) ^ k)) < ⊤ :=
      (measure_mono ball_subset_closedBall).trans_lt
        (isCompact_closedBall (0 : ℂ) ((2 : ℝ) ^ k)).measure_lt_top
    rw [← ENNReal.ofReal_toReal hlt_top.ne]
    exact ENNReal.ofReal_le_ofReal hreal_le
  have hunion_lim : Tendsto (fun k : ℕ ↦ μ (ball 0 ((2 : ℝ) ^ (k + 1)))) atTop
      (nhds (μ (⋃ k : ℕ, ball 0 ((2 : ℝ) ^ (k + 1))))) :=
    tendsto_measure_iUnion_atTop fun _ _ hij ↦
      ball_subset_ball (pow_le_pow_right₀ one_le_two (Nat.add_le_add_right hij 1))
  have hunion : (⋃ k : ℕ, ball (0 : ℂ) ((2 : ℝ) ^ (k + 1))) = Set.univ := by
    ext z
    simp only [mem_iUnion, mem_ball_zero_iff, mem_univ, iff_true]
    obtain ⟨k, hk⟩ := (hpow_top.eventually_gt_atTop ‖z‖).exists
    exact ⟨k, hk.trans (pow_lt_pow_right₀ one_lt_two (Nat.lt_succ_self k))⟩
  rw [hunion] at hunion_lim
  have hμ_le : μ Set.univ ≤ ENNReal.ofReal α :=
    le_of_tendsto' hunion_lim fun k ↦ hball_le (k + 1) (Nat.succ_pos k)
  have : IsFiniteMeasure μ := ⟨lt_of_le_of_lt hμ_le ENNReal.ofReal_lt_top⟩
  have hα_le_real : α ≤ μ.real Set.univ := by
    refine le_of_tendsto' hlim_int fun k ↦ ?_
    calc ∫ z, χ k z ∂μ
        ≤ ∫ _z, (1 : ℝ) ∂μ :=
          integral_mono
            ((χ k).contDiff.continuous.integrable_of_hasCompactSupport (χ k).hasCompactSupport)
            (integrable_const 1) fun z ↦ (hχ01 k z).2
      _ = μ.real Set.univ := by simp
  refine ⟨hα_nn, le_antisymm hμ_le ?_⟩
  calc ENNReal.ofReal α
      ≤ ENNReal.ofReal (μ.real Set.univ) := ENNReal.ofReal_le_ofReal hα_le_real
    _ = μ Set.univ := ENNReal.ofReal_toReal (measure_ne_top μ Set.univ)

/-- **Asymptotic total-mass formula with constant limit**: if `u : ℂ → ℝ` is continuous and
subharmonic on `ℂ` and `u(z) - α log ‖z‖ → c` as `z → ∞` (`cocompact ℂ`), then
`0 ≤ α` and `rieszMeasure u Set.univ = ENNReal.ofReal α`. -/
theorem rieszMeasure_univ_of_sub_log_norm_tendsto {u : ℂ → ℝ} {α c : ℝ}
    (hu_cont : Continuous u)
    (hu_psh : Complex.IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Set.univ)
    (hasymp : Tendsto (fun z : ℂ ↦ u z - α * Real.log ‖z‖) (cocompact ℂ) (nhds c)) :
    0 ≤ α ∧ rieszMeasure u Set.univ = ENNReal.ofReal α :=
  rieszMeasure_univ_of_sub_log_norm_isBigO_one hu_cont hu_psh (hasymp.isBigO_one ℝ)

/-- **Asymptotic total-mass formula with vanishing remainder**: if `u : ℂ → ℝ` is continuous and
subharmonic on `ℂ` and `u(z) - α log ‖z‖ → 0` as `z → ∞` (`cocompact ℂ`), then
`0 ≤ α` and `rieszMeasure u Set.univ = ENNReal.ofReal α`. -/
theorem rieszMeasure_univ_of_sub_log_norm_tendsto_zero {u : ℂ → ℝ} {α : ℝ}
    (hu_cont : Continuous u)
    (hu_psh : Complex.IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Set.univ)
    (hasymp : Tendsto (fun z : ℂ ↦ u z - α * Real.log ‖z‖) (cocompact ℂ) (nhds 0)) :
    0 ≤ α ∧ rieszMeasure u Set.univ = ENNReal.ofReal α :=
  rieszMeasure_univ_of_sub_log_norm_tendsto hu_cont hu_psh hasymp

/-- Probability-measure specialization of `rieszMeasure_univ_of_sub_log_norm_isBigO_one` for
`α = 1`. -/
theorem isProbabilityMeasure_rieszMeasure_of_sub_log_norm_isBigO_one {u : ℂ → ℝ}
    (hu_cont : Continuous u)
    (hu_psh : Complex.IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Set.univ)
    (hasymp : Asymptotics.IsBigO (cocompact ℂ)
      (fun z : ℂ ↦ u z - Real.log ‖z‖) (fun _ ↦ (1 : ℝ))) :
    IsProbabilityMeasure (rieszMeasure u) := by
  refine ⟨?_⟩
  have h :=
    (rieszMeasure_univ_of_sub_log_norm_isBigO_one (α := 1) hu_cont hu_psh (by simpa using hasymp)).2
  simpa using h

/-- Probability-measure specialization of `rieszMeasure_univ_of_sub_log_norm_tendsto` for
`α = 1`. -/
theorem isProbabilityMeasure_rieszMeasure_of_sub_log_norm_tendsto {u : ℂ → ℝ} {c : ℝ}
    (hu_cont : Continuous u)
    (hu_psh : Complex.IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Set.univ)
    (hasymp : Tendsto (fun z : ℂ ↦ u z - Real.log ‖z‖) (cocompact ℂ) (nhds c)) :
    IsProbabilityMeasure (rieszMeasure u) :=
  isProbabilityMeasure_rieszMeasure_of_sub_log_norm_isBigO_one hu_cont hu_psh (hasymp.isBigO_one ℝ)

end Papers.arxiv_2604_05189
