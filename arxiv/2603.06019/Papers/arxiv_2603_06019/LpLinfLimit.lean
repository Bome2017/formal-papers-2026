module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Meng, Yuzhou Tian, Bing Xie, Meirong
   Zhang, "Characterization of Maximizers for Sums of the First Two Eigenvalues of
   Sturm-Liouville Operators", arXiv:2603.06019, https://arxiv.org/abs/2603.06019v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_06019/README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniform `L^p` to `L^\infty` Norm Limit on `[0, 1]`

Formalization of the limiting `L^\gamma` to `L^\infty` norm convergence lemma for uniformly
convergent families of continuous functions on `[0, 1]`, together with a concrete linear witness,
from `arXiv:2603.06019`.

## Main declarations

* `Papers.arxiv_2603_06019.tendsto_lpNorm_Icc_of_tendstoUniformlyOn`
* `Papers.arxiv_2603_06019.tendsto_measureTheory_lpNorm_Icc_of_tendstoUniformlyOn`
* `Papers.arxiv_2603_06019.tendsto_eLpNorm_Icc_of_tendstoUniformlyOn`
* `Papers.arxiv_2603_06019.tendsto_norm_toLp_Icc_of_tendstoUniformlyOn`
* `Papers.arxiv_2603_06019.tendsto_lpNorm_Icc_linear_witness`

## Source correspondence

* `sum-max-v1.tex`: `\label{l-ii}` (line 584), `\label{uc6}`–
  `\label{uc1}` (lines 586–592).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal

namespace Papers.arxiv_2603_06019

/-- If `γ → +∞` along a filter `l` and continuous functions `u_γ` converge uniformly on `[0, 1]`
to a continuous function `u`, then `(∫_{[0, 1]} |u_γ(t)|^{γ} dt)^{1/γ}` converges to
`sup_{t ∈ [0, 1]} |u(t)|`. -/
theorem tendsto_lpNorm_Icc_of_tendstoUniformlyOn {ι : Type*} {l : Filter ι}
    {γ : ι → ℝ} (hγ : Tendsto γ l atTop)
    {u_γ : ι → ℝ → ℝ} (hu_γ : ∀ i, ContinuousOn (u_γ i) (Icc (0 : ℝ) 1))
    {u : ℝ → ℝ} (hu : ContinuousOn u (Icc (0 : ℝ) 1))
    (hunif : TendstoUniformlyOn u_γ u l (Icc (0 : ℝ) 1)) :
    Tendsto (fun i ↦ (∫ t in Icc (0 : ℝ) 1, |u_γ i t| ^ γ i) ^ (1 / γ i))
      l (𝓝 (sSup ((fun t ↦ |u t|) '' Icc (0 : ℝ) 1))) := by
  set M : ℝ := sSup ((fun t ↦ |u t|) '' Icc (0 : ℝ) 1)
  have hne : (Icc (0 : ℝ) 1).Nonempty := nonempty_Icc.2 zero_le_one
  obtain ⟨t₀, ht₀, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn hne hu.abs
  have hM_eq : |u t₀| = M := le_antisymm
    (le_csSup (isCompact_Icc.image_of_continuousOn hu.abs).bddAbove ⟨t₀, ht₀, rfl⟩)
    (csSup_le (hne.image _) fun _ ⟨t, ht, h⟩ ↦ h ▸ ht₀_max ht)
  rw [Metric.tendsto_nhds]; intro ε hε
  have hγ_pos := hγ.eventually_gt_atTop 0
  have hunif_up := Metric.tendstoUniformlyOn_iff.mp hunif (ε / 2) (half_pos hε)
  have h_upper : ∀ᶠ i in l, (∫ t in Icc (0 : ℝ) 1, |u_γ i t| ^ γ i) ^ (1 / γ i) < M + ε := by
    filter_upwards [hγ_pos, hunif_up] with i hγi hi_unif
    have hint : IntegrableOn (fun t ↦ |u_γ i t| ^ γ i) (Icc (0 : ℝ) 1) volume :=
      ((hu_γ i).abs.rpow_const fun _ _ ↦ Or.inr hγi.le).integrableOn_Icc
    have hmono : ∫ t in Icc (0 : ℝ) 1, |u_γ i t| ^ γ i ≤ (M + ε / 2) ^ γ i := by
      calc ∫ t in Icc (0 : ℝ) 1, |u_γ i t| ^ γ i
          ≤ ∫ _ in Icc (0 : ℝ) 1, (M + ε / 2) ^ γ i := by
            refine setIntegral_mono_on hint (integrableOn_const (by simp)) measurableSet_Icc
              fun t ht ↦ Real.rpow_le_rpow (abs_nonneg _) ?_ hγi.le
            have htu : |u t| ≤ |u t₀| := ht₀_max ht
            have hdu : |u_γ i t - u t| < ε / 2 := by
              simpa only [Real.dist_eq, abs_sub_comm] using hi_unif t ht
            linarith [abs_sub_abs_le_abs_sub (u_γ i t) (u t)]
        _ = (M + ε / 2) ^ γ i := by simp
    have hrpow := Real.rpow_le_rpow (setIntegral_nonneg measurableSet_Icc
      fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hmono (one_div_nonneg.2 hγi.le)
    rw [one_div] at hrpow ⊢
    rw [Real.rpow_rpow_inv (by linarith [hM_eq ▸ abs_nonneg (u t₀)]) hγi.ne'] at hrpow; linarith
  have h_lower : ∀ᶠ i in l, M - ε < (∫ t in Icc (0 : ℝ) 1, |u_γ i t| ^ γ i) ^ (1 / γ i) := by
    rcases eq_or_lt_of_le (hM_eq ▸ abs_nonneg (u t₀)) with hM0 | hMpos
    · filter_upwards with i
      have h0 : 0 ≤ (∫ t in Icc (0 : ℝ) 1, |u_γ i t| ^ γ i) ^ (1 / γ i) :=
        Real.rpow_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦
          Real.rpow_nonneg (abs_nonneg _) _) _
      linarith
    · set η := min (ε / 2) (M / 2); have hη : 0 < η := lt_min (half_pos hε) (half_pos hMpos)
      have hMη : 0 < M - η := by linarith [min_le_right (ε / 2) (M / 2)]
      obtain ⟨r, hr, hr_ball⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hu.abs t₀ ht₀)
        (η / 2) (half_pos hη)
      set c := max 0 (t₀ - r / 2); set d := min 1 (t₀ + r / 2)
      have hcd : c < d := max_lt (lt_min zero_lt_one (by linarith [ht₀.1, hr]))
        (lt_min (by linarith [ht₀.2, hr]) (by linarith [hr]))
      have hsub : Icc c d ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
      have hunif_lo := Metric.tendstoUniformlyOn_iff.mp hunif (η / 2) (half_pos hη)
      have h_len_pow : Tendsto (fun i ↦ (d - c) ^ (1 / γ i)) l (𝓝 1) := by
        simpa [Function.comp_def, one_div] using ((Real.hasStrictDerivAt_const_rpow (sub_pos.2 hcd)
          0).hasDerivAt.continuousAt.tendsto).comp
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hγ)
      have h_mul_lim : ∀ᶠ i in l, M - ε < (d - c) ^ (1 / γ i) * (M - η) :=
        (h_len_pow.mul_const (M - η)).eventually_const_lt
          (by linarith [min_le_left (ε / 2) (M / 2)])
      filter_upwards [hγ_pos, hunif_lo, h_mul_lim] with i hγi hi_unif hi_lim
      have hint : IntegrableOn (fun t ↦ |u_γ i t| ^ γ i) (Icc (0 : ℝ) 1) volume :=
        ((hu_γ i).abs.rpow_const fun _ _ ↦ Or.inr hγi.le).integrableOn_Icc
      have hsub_mono : (d - c) * (M - η) ^ γ i ≤ ∫ t in Icc c d, |u_γ i t| ^ γ i := by
        calc (d - c) * (M - η) ^ γ i = ∫ _ in Icc c d, (M - η) ^ γ i := by
              simp [hcd.le, smul_eq_mul]
          _ ≤ ∫ t in Icc c d, |u_γ i t| ^ γ i := by
            refine setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set hsub)
              measurableSet_Icc fun t ht ↦ Real.rpow_le_rpow hMη.le ?_ hγi.le
            have hb := hr_ball (hsub ht) (by
              rw [Real.dist_eq, abs_lt]
              constructor <;> linarith [(le_max_right 0 (t₀ - r / 2)).trans ht.1,
                ht.2.trans (min_le_right 1 (t₀ + r / 2))])
            dsimp only at hb; rw [Real.dist_eq, hM_eq, abs_lt] at hb
            have hdu : |u t - u_γ i t| < η / 2 := by simpa [Real.dist_eq] using hi_unif t (hsub ht)
            linarith [abs_sub_abs_le_abs_sub (u t) (u_γ i t)]
      have hchain := hsub_mono.trans (setIntegral_mono_set hint
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hsub.eventuallySubset)
      have hrpow := Real.rpow_le_rpow
        (mul_nonneg (sub_pos.2 hcd).le (Real.rpow_nonneg hMη.le _)) hchain (one_div_nonneg.2 hγi.le)
      rw [Real.mul_rpow (sub_pos.2 hcd).le (Real.rpow_nonneg hMη.le _),
        one_div, Real.rpow_rpow_inv hMη.le hγi.ne'] at hrpow
      rw [← one_div] at hrpow; exact hi_lim.trans_le hrpow
  filter_upwards [h_lower, h_upper] with i hlo hup
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- `MeasureTheory.lpNorm` formulation of `tendsto_lpNorm_Icc_of_tendstoUniformlyOn`. -/
theorem tendsto_measureTheory_lpNorm_Icc_of_tendstoUniformlyOn {ι : Type*} {l : Filter ι}
    {γ : ι → ℝ} (hγ : Tendsto γ l atTop) {u_γ : ι → ℝ → ℝ}
    (hu_γ : ∀ i, ContinuousOn (u_γ i) (Icc (0 : ℝ) 1)) {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 1))
    (hunif : TendstoUniformlyOn u_γ u l (Icc (0 : ℝ) 1)) :
    Tendsto (fun i ↦ lpNorm (u_γ i) (ENNReal.ofReal (γ i)) (volume.restrict (Icc (0 : ℝ) 1)))
      l (𝓝 (sSup ((fun t ↦ |u t|) '' Icc (0 : ℝ) 1))) := by
  refine (tendsto_lpNorm_Icc_of_tendstoUniformlyOn hγ hu_γ hu hunif).congr' ?_
  filter_upwards [hγ.eventually_gt_atTop 0] with i hγi
  rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.2 hγi).ne' ENNReal.ofReal_ne_top
    ((hu_γ i).aestronglyMeasurable measurableSet_Icc), ENNReal.toReal_ofReal hγi.le, inv_eq_one_div]
  simp only [Real.norm_eq_abs]

/-- `MeasureTheory.eLpNorm` formulation of `tendsto_lpNorm_Icc_of_tendstoUniformlyOn`. -/
theorem tendsto_eLpNorm_Icc_of_tendstoUniformlyOn {ι : Type*} {l : Filter ι} {γ : ι → ℝ}
    (hγ : Tendsto γ l atTop) {u_γ : ι → ℝ → ℝ}
    (hu_γ : ∀ i, ContinuousOn (u_γ i) (Icc (0 : ℝ) 1)) {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 1))
    (hunif : TendstoUniformlyOn u_γ u l (Icc (0 : ℝ) 1)) :
    Tendsto (fun i ↦ eLpNorm (u_γ i) (ENNReal.ofReal (γ i)) (volume.restrict (Icc (0 : ℝ) 1)))
      l (𝓝 (ENNReal.ofReal (sSup ((fun t ↦ |u t|) '' Icc (0 : ℝ) 1)))) := by
  refine ((ENNReal.continuous_ofReal.tendsto _).comp
    (tendsto_measureTheory_lpNorm_Icc_of_tendstoUniformlyOn hγ hu_γ hu hunif)).congr' ?_
  filter_upwards [hγ.eventually_gt_atTop 0] with i _
  obtain ⟨t₁, _, ht₁_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) (hu_γ i).norm
  have hfin : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  exact ofReal_lpNorm (MemLp.of_bound ((hu_γ i).aestronglyMeasurable measurableSet_Icc)
    ‖u_γ i t₁‖ ((ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun t ht ↦ ht₁_max ht)))

/-- `MeasureTheory.Lp` norm formulation of `tendsto_lpNorm_Icc_of_tendstoUniformlyOn`. -/
theorem tendsto_norm_toLp_Icc_of_tendstoUniformlyOn {ι : Type*} {l : Filter ι} {γ : ι → ℝ}
    (hγ : Tendsto γ l atTop) {u_γ : ι → ℝ → ℝ}
    (hu_γ : ∀ i, ContinuousOn (u_γ i) (Icc (0 : ℝ) 1)) {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 1))
    (hunif : TendstoUniformlyOn u_γ u l (Icc (0 : ℝ) 1))
    (hmem : ∀ i, MemLp (u_γ i) (ENNReal.ofReal (γ i)) (volume.restrict (Icc (0 : ℝ) 1))) :
    Tendsto (fun i ↦ ‖(hmem i).toLp (u_γ i)‖)
      l (𝓝 (sSup ((fun t ↦ |u t|) '' Icc (0 : ℝ) 1))) :=
  (tendsto_measureTheory_lpNorm_Icc_of_tendstoUniformlyOn hγ hu_γ hu hunif).congr fun i ↦ by
    rw [Lp.norm_toLp, toReal_eLpNorm]

/-- Non-vacuity witness for `tendsto_lpNorm_Icc_of_tendstoUniformlyOn` using linear functions
`(1 - 1 / (n + 1)) * t`. -/
theorem tendsto_lpNorm_Icc_linear_witness :
    Tendsto (fun n : ℕ ↦ (∫ t in Icc (0 : ℝ) 1,
      |(1 - 1 / ((n : ℝ) + 1)) * t| ^ ((n : ℝ) + 1)) ^ (1 / ((n : ℝ) + 1)))
      atTop (𝓝 (sSup ((fun t : ℝ ↦ |t|) '' Icc (0 : ℝ) 1))) := by
  refine tendsto_lpNorm_Icc_of_tendstoUniformlyOn
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    (fun n ↦ (continuous_const.mul continuous_id).continuousOn) continuous_id.continuousOn ?_
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [eventually_gt_atTop (Nat.ceil (1 / ε))] with n hn t ht
  have h1 : (1 / ε : ℝ) < (n : ℝ) + 1 := by linarith [Nat.lt_of_ceil_lt hn]
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  change dist t ((1 - 1 / ((n : ℝ) + 1)) * t) < ε
  rw [Real.dist_eq, show t - (1 - 1 / ((n : ℝ) + 1)) * t = t / ((n : ℝ) + 1) by ring,
    abs_div, abs_of_pos hn_pos, div_lt_iff₀ hn_pos]
  calc |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
    _ = ε * (1 / ε) := by field_simp
    _ < ε * ((n : ℝ) + 1) := mul_lt_mul_of_pos_left h1 hε

end Papers.arxiv_2603_06019
