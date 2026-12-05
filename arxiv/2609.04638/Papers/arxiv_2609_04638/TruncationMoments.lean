module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muneya Matsui, "Can we further improve the
   central limit theorem for stationary $\rho$-mixing sequences $?$", arXiv:2609.04638,
   https://arxiv.org/abs/2609.04638. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_04638.MomentBounds
public import Papers.arxiv_2609_04638.TruncationVariance

/-!
Copyright (c) 2026 Muneya Matsui (original LaTeX source, `arXiv:2609.04638`, CC BY 4.0)
and the Formal Papers contributors (Lean 4 formalization).
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0).
See `SOURCE_LICENSE.txt`.

# Uniform $(2+\delta)$-th Moment Bounds for Truncated Partial Sums (`arXiv:2609.04638`)

This module establishes the uniform $(2+\delta)$-th moment bound for partial sums of the
left-truncated process $X_{t,1}$ along a truncation sequence $B_n$ satisfying the variance and
first-block lower bounds required in the proof of Theorem 2.2.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2609_04638

section UniformTruncationMoments

lemma sigma_le_const_mul_sigma_of_le {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) :
    ∃ C_mono : ℝ, 0 < C_mono ∧ ∀ m n : ℕ, 1 ≤ m → m ≤ n →
      sigma X μ m ≤ C_mono * sigma X μ n := by
  obtain ⟨N_mono, hN_mono⟩ := ibragimov_variance_almost_mono hX.measurable hX.stationary
    hX.memLp_two hX.isRhoMixing hX.variance_tendsto_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hX.sigma_tendsto_atTop.eventually_ge_atTop 1)
  let K₁ : ℕ := max N₁ 1
  have hK₁_pos : 1 ≤ K₁ := le_max_right _ _
  have hfin_pos : ∀ k ∈ Finset.Icc 1 K₁, 0 < sigma X μ k := fun k hk ↦
    hX.sigma_pos (Finset.mem_Icc.mp hk).1
  let c_inf : ℝ := min 1 ((Finset.Icc 1 K₁).inf'
    ⟨1, Finset.left_mem_Icc.mpr hK₁_pos⟩ fun k ↦ sigma X μ k)
  have hc_inf_pos : 0 < c_inf :=
    lt_min zero_lt_one ((Finset.lt_inf'_iff _).mpr hfin_pos)
  have hc_inf_le : ∀ n : ℕ, 1 ≤ n → c_inf ≤ sigma X μ n := by
    intro n hn
    by_cases hnK : n ≤ K₁
    · exact (min_le_right _ _).trans
        (Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨hn, hnK⟩))
    · exact (min_le_left _ _).trans (hN₁ n ((le_max_left N₁ 1).trans (by omega)))
  let K_m : ℕ := max N_mono 1
  have hKm_pos : 1 ≤ K_m := le_max_right _ _
  let M_fin : ℝ := (Finset.Icc 1 K_m).sup'
    ⟨1, Finset.left_mem_Icc.mpr hKm_pos⟩ fun k ↦ sigma X μ k
  let C_mono : ℝ := max (Real.sqrt 2) (M_fin / c_inf)
  have hC_mono_pos : 0 < C_mono :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) (le_max_left _ _)
  refine ⟨C_mono, hC_mono_pos, fun m n hm hmn ↦ ?_⟩
  by_cases hmN : N_mono ≤ m
  · have hv := hN_mono m n hmN hmn
    rw [← sq_sigma, ← sq_sigma] at hv
    have hsq : sigma X μ m ^ 2 ≤ (Real.sqrt 2 * sigma X μ n) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith
    have h1 := (Real.sqrt_le_sqrt hsq).trans_eq
      (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (sigma_nonneg X μ n)))
    rw [Real.sqrt_sq (sigma_nonneg X μ m)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sigma_nonneg X μ n))
  · have hm_le : m ≤ K_m := le_trans (by omega : m ≤ N_mono) (le_max_left N_mono 1)
    have hm_sup : sigma X μ m ≤ M_fin :=
      Finset.le_sup' (fun k ↦ sigma X μ k) (Finset.mem_Icc.mpr ⟨hm, hm_le⟩)
    have hn_ge : 1 ≤ n := hm.trans hmn
    have hc_inf_le_n : c_inf ≤ sigma X μ n := hc_inf_le n hn_ge
    have hM_nn : 0 ≤ M_fin := (sigma_nonneg X μ m).trans hm_sup
    have h1 : sigma X μ m ≤ (M_fin / c_inf) * sigma X μ n := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc_inf_pos]
      exact mul_le_mul hm_sup hc_inf_le_n hc_inf_pos.le hM_nn
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sigma_nonneg X μ n))

private lemma lpNorm_rpow_eq_eLpNorm_clt {Ω : Type*} [MeasurableSpace Ω]
    {Y : ℤ → Ω → ℝ} {μ : Measure Ω} (hY_meas : ∀ t : ℤ, Measurable (Y t))
    (hY_stat : IsStationaryIntLaw (μ.map fun ω t ↦ Y t ω))
    {p : ℝ} (hp : 0 < p) (hYp : MemLp (Y 0) (ENNReal.ofReal p) μ) (m : ℕ) :
    (∫ ω, |partialSum Y m ω| ^ p ∂μ) ^ (1 / p) =
      (eLpNorm (partialSum Y m) (ENNReal.ofReal p) μ).toReal := by
  have hm_mem : MemLp (partialSum Y m) (ENNReal.ofReal p) μ :=
    memLp_shiftedPartialSum_of_stat hY_meas hY_stat hYp 0 m
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) ENNReal.ofReal_ne_top
        hm_mem.aestronglyMeasurable,
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hp.le]
  congr 1
  have hmeas : Measurable (fun ω ↦ |partialSum Y m ω| ^ p) :=
    (measurable_shiftedPartialSum hY_meas 0 m).norm.pow_const p
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    hmeas.aestronglyMeasurable]
  refine congr_arg ENNReal.toReal (lintegral_congr fun ω ↦ ?_)
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]

private lemma lpNorm_partialSum_le_sum_dyadic_clt {Ω : Type*} [MeasurableSpace Ω]
    {Y : ℤ → Ω → ℝ} {μ : Measure Ω} (hY_meas : ∀ t : ℤ, Measurable (Y t))
    (hY_stat : IsStationaryIntLaw (μ.map fun ω t ↦ Y t ω))
    {p : ℝ} (hp1 : 1 ≤ p) (hYp : MemLp (Y 0) (ENNReal.ofReal p) μ)
    (r m : ℕ) (hm : m < 2 ^ (r + 1)) :
    (∫ ω, |partialSum Y m ω| ^ p ∂μ) ^ (1 / p) ≤
      ∑ j ∈ Finset.range (r + 1), (∫ ω, |partialSum Y (2 ^ j) ω| ^ p ∂μ) ^ (1 / p) := by
  have hp_pos : 0 < p := by linarith
  simp_rw [lpNorm_rpow_eq_eLpNorm_clt hY_meas hY_stat hp_pos hYp]
  induction r generalizing m with
  | zero =>
    rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
    · simp [partialSum_zero]
    · simp
  | succ r ihr =>
    by_cases hlt : m < 2 ^ (r + 1)
    · rw [Finset.sum_range_succ]
      exact (ihr m hlt).trans (le_add_of_nonneg_right ENNReal.toReal_nonneg)
    · have hsub_lt : m - 2 ^ (r + 1) < 2 ^ (r + 1) := by rw [pow_succ'] at hm; omega
      have hadd := lpNorm_partialSum_add_le_of_stat hY_meas hY_stat hp1 hYp
        (2 ^ (r + 1)) (m - 2 ^ (r + 1))
      rw [show 2 ^ (r + 1) + (m - 2 ^ (r + 1)) = m by omega] at hadd
      rw [Finset.sum_range_succ]
      linarith [ihr (m - 2 ^ (r + 1)) hsub_lt]

private lemma finset_prod_rpow_clt {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (p : ℝ) :
    (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma abel_floor_sum_le_clt {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {f : ℕ → ℝ} (hf_nn : ∀ m : ℕ, 0 ≤ f m) (hf_anti : AntitoneOn f {m : ℕ | 1 ≤ m})
    (i₀ r : ℕ) (hi₀ : ∀ i : ℕ, i₀ ≤ i → 1 ≤ intPart (α * (i : ℝ)) - 1)
    (hr_up : ∀ i ∈ Finset.Icc i₀ r, intPart (α * (i : ℝ)) - 1 ≤ r) :
    α * ∑ i ∈ Finset.Icc i₀ r, f (intPart (α * (i : ℝ)) - 1) ≤
      2 * f 1 + ∑ s ∈ Finset.Icc 1 r, f s := by
  have hi₀_pos : 1 ≤ i₀ := by
    by_contra h
    have h0 : i₀ = 0 := by omega
    have h1 := hi₀ 0 (by omega)
    simp [intPart_def] at h1
  let k : ℕ → ℕ := fun i ↦ intPart (α * (i : ℝ)) - 1
  have hrep : ∀ m ∈ Finset.Icc 1 r,
      f m = f (r + 1) + ∑ s ∈ Finset.Ico m (r + 1), (f s - f (s + 1)) := by
    intro m hm
    have hmr : m ≤ r + 1 := Nat.le_succ_of_le (Finset.mem_Icc.mp hm).2
    have hgen : ∀ d m : ℕ,
        f m = f (m + d) + ∑ s ∈ Finset.Ico m (m + d), (f s - f (s + 1)) := by
      intro d
      induction d with
      | zero => intro m; simp
      | succ d ihd =>
        intro m
        rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right m d)]
        linarith [ihd m]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmr
    rw [hd]
    exact hgen d m
  have hcard_le : ∀ s ∈ Finset.Icc 1 r,
      α * (((Finset.Icc i₀ r).filter (fun i ↦ k i ≤ s)).card : ℝ) ≤ (s : ℝ) + 2 := by
    intro s _
    set S := (Finset.Icc i₀ r).filter (fun i ↦ k i ≤ s)
    rcases S.eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero]; positivity
    · let M := S.max' hne
      have hM_mem : M ∈ S := Finset.max'_mem S hne
      have hM_le_s : k M ≤ s := (Finset.mem_filter.mp hM_mem).2
      have hS_sub : S ⊆ Finset.Icc 1 M := fun i hi ↦
        Finset.mem_Icc.mpr
          ⟨hi₀_pos.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1,
            Finset.le_max' S i hi⟩
      have hcard : S.card ≤ M := (Finset.card_le_card hS_sub).trans (by rw [Nat.card_Icc]; omega)
      have hαM : α * (M : ℝ) < (s : ℝ) + 2 := by
        have h1 : intPart (α * (M : ℝ)) ≤ s + 1 := by dsimp only [k] at hM_le_s; omega
        have h2 : (intPart (α * (M : ℝ)) : ℝ) ≤ (s : ℝ) + 1 := by exact_mod_cast h1
        have h3 : α * (M : ℝ) < (intPart (α * (M : ℝ)) : ℝ) + 1 := Nat.lt_floor_add_one _
        linarith
      have hcard_r : (S.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hcard
      nlinarith
  have hcard_tot : α * ((Finset.Icc i₀ r).card : ℝ) ≤ (r : ℝ) + 2 := by
    by_cases hle : i₀ ≤ r
    · have h1 : (Finset.Icc i₀ r).card ≤ r := by rw [Nat.card_Icc]; omega
      have h1r : ((Finset.Icc i₀ r).card : ℝ) ≤ (r : ℝ) := by exact_mod_cast h1
      nlinarith
    · have hemp : Finset.Icc i₀ r = ∅ := Finset.Icc_eq_empty hle
      rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero]; positivity
  have hsum_swap : ∑ i ∈ Finset.Icc i₀ r, f (k i) =
      f (r + 1) * ((Finset.Icc i₀ r).card : ℝ) +
        ∑ s ∈ Finset.Icc 1 r, (f s - f (s + 1)) *
          (((Finset.Icc i₀ r).filter (fun i ↦ k i ≤ s)).card : ℝ) := by
    have h1 : ∑ i ∈ Finset.Icc i₀ r, f (k i) =
        ∑ i ∈ Finset.Icc i₀ r,
          (f (r + 1) + ∑ s ∈ Finset.Ico (k i) (r + 1), (f s - f (s + 1))) :=
      Finset.sum_congr rfl fun i hi ↦
        hrep (k i) (Finset.mem_Icc.mpr ⟨hi₀ i (Finset.mem_Icc.mp hi).1, hr_up i hi⟩)
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm _ (f (r + 1))]
    congr 1
    have h2 : ∑ i ∈ Finset.Icc i₀ r, ∑ s ∈ Finset.Ico (k i) (r + 1), (f s - f (s + 1)) =
        ∑ i ∈ Finset.Icc i₀ r, ∑ s ∈ Finset.Icc 1 r,
          (if k i ≤ s then f s - f (s + 1) else 0) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hki1 : 1 ≤ k i := hi₀ i (Finset.mem_Icc.mp hi).1
      rw [← Finset.sum_filter]
      congr 1; ext s; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_Icc]; omega
    rw [h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have htele_id : ∀ R : ℕ, f (R + 1) * ((R : ℝ) + 2) +
      ∑ s ∈ Finset.Icc 1 R, (f s - f (s + 1)) * ((s : ℝ) + 2) =
      2 * f 1 + ∑ s ∈ Finset.Icc 1 R, f s := by
    intro R
    induction R with
    | zero => simp; ring
    | succ R ihR =>
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 R),
        Finset.sum_Icc_succ_top (Nat.le_add_left 1 R)]
      push_cast
      calc
        f (R + 1 + 1) * ((R : ℝ) + 1 + 2) +
            (∑ s ∈ Finset.Icc 1 R, (f s - f (s + 1)) * ((s : ℝ) + 2) +
              (f (R + 1) - f (R + 1 + 1)) * ((R : ℝ) + 1 + 2))
            = f (R + 1) * ((R : ℝ) + 2) +
                ∑ s ∈ Finset.Icc 1 R, (f s - f (s + 1)) * ((s : ℝ) + 2) + f (R + 1) := by ring
        _ = 2 * f 1 + ∑ s ∈ Finset.Icc 1 R, f s + f (R + 1) := by rw [ihR]
        _ = 2 * f 1 + (∑ s ∈ Finset.Icc 1 R, f s + f (R + 1)) := by ring
  rw [hsum_swap, mul_add, Finset.mul_sum]
  have hterm1 : α * (f (r + 1) * ((Finset.Icc i₀ r).card : ℝ)) ≤ f (r + 1) * ((r : ℝ) + 2) := by
    have hnn := hf_nn (r + 1)
    calc
      α * (f (r + 1) * ((Finset.Icc i₀ r).card : ℝ))
          = f (r + 1) * (α * ((Finset.Icc i₀ r).card : ℝ)) := by ring
      _ ≤ f (r + 1) * ((r : ℝ) + 2) := mul_le_mul_of_nonneg_left hcard_tot hnn
  have hterm2 : ∑ s ∈ Finset.Icc 1 r,
      α * ((f s - f (s + 1)) * (((Finset.Icc i₀ r).filter (fun i ↦ k i ≤ s)).card : ℝ)) ≤
      ∑ s ∈ Finset.Icc 1 r, (f s - f (s + 1)) * ((s : ℝ) + 2) := by
    refine Finset.sum_le_sum fun s hs ↦ ?_
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have hdiff_nn : 0 ≤ f s - f (s + 1) :=
      sub_nonneg.mpr (hf_anti hs1 (by omega : 1 ≤ s + 1) (Nat.le_succ s))
    calc
      α * ((f s - f (s + 1)) * (((Finset.Icc i₀ r).filter (fun i ↦ k i ≤ s)).card : ℝ))
          = (f s - f (s + 1)) *
              (α * (((Finset.Icc i₀ r).filter (fun i ↦ k i ≤ s)).card : ℝ)) := by
            ring
      _ ≤ (f s - f (s + 1)) * ((s : ℝ) + 2) :=
            mul_le_mul_of_nonneg_left (hcard_le s hs) hdiff_nn
  linarith [hterm1, hterm2, htele_id r]

private lemma truncProcLeft_sigma_bounds {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) {B : ℝ} {m : ℕ}
    (hZ_le : sigma (truncProcRight X μ B) μ m ≤ (1 / 2) * sigma X μ m) :
    (1 / 2) * sigma X μ m ≤ sigma (truncProcLeft X μ B) μ m ∧
      sigma (truncProcLeft X μ B) μ m ≤ (3 / 2) * sigma X μ m := by
  let Y : ℤ → Ω → ℝ := truncProcLeft X μ B
  let Z : ℤ → Ω → ℝ := truncProcRight X μ B
  have hY_meas := truncProcLeft_measurable hX B
  have hY_stat := truncProcLeft_stationary hX B
  have hY_mean := truncProcLeft_mean_zero hX B
  have hZ_meas := truncProcRight_measurable hX B
  have hZ_stat := truncProcRight_stationary hX B
  have hZ_mean := truncProcRight_mean_zero hX B
  have hZ_mem2 := truncProcRight_memLp_two hX B
  have hYZ : Y 0 = X 0 - Z 0 := by
    ext ω; simp only [Pi.sub_apply]
    linarith [truncProcLeft_add_truncProcRight hX B 0 ω]
  have hY_mem2 : MemLp (Y 0) 2 μ := hYZ ▸ hX.memLp_two.sub hZ_mem2
  have hsig_eq : ∀ (W : ℤ → Ω → ℝ), (∀ t, Measurable (W t)) →
      IsStationaryIntLaw (μ.map fun ω t ↦ W t ω) → (∫ ω, W 0 ω ∂μ = 0) → MemLp (W 0) 2 μ →
      sigma W μ m = (eLpNorm (partialSum W m) 2 μ).toReal := by
    intro W hWm hWs hWz hW2
    have hSm : MemLp (partialSum W m) 2 μ := memLp_shiftedPartialSum hWm hWs hW2 0 m
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          hSm.aestronglyMeasurable]
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow]
    have hsq : (∫⁻ ω, ‖partialSum W m ω‖ₑ ^ (2 : ℝ) ∂μ).toReal = sigma W μ m ^ 2 := by
      have hmean0 : ∫ ω, partialSum W m ω ∂μ = 0 := by
        simpa [partialSum_apply] using integral_shiftedPartialSum_eq_zero hWm hWs hW2 hWz 0 m
      rw [sq_sigma, variance_eq_sub hSm, hmean0]
      simp only [Pi.pow_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
        (hSm.aestronglyMeasurable.pow 2)]
      refine congr_arg ENNReal.toReal (lintegral_congr fun ω ↦ ?_)
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two,
        ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]
    rw [hsq, Real.sqrt_sq (sigma_nonneg W μ m)]
  have hsplit1 : partialSum X m = partialSum Y m + partialSum Z m := by
    ext ω; exact (partialSum_trunc_add hX B m ω).symm
  have hsplit2 : partialSum Y m = partialSum X m - partialSum Z m := by
    ext ω; have := partialSum_trunc_add hX B m ω; simp only [Pi.sub_apply]; linarith
  have hXm : MemLp (partialSum X m) 2 μ :=
    memLp_shiftedPartialSum hX.measurable hX.stationary hX.memLp_two 0 m
  have hYm : MemLp (partialSum Y m) 2 μ := memLp_shiftedPartialSum hY_meas hY_stat hY_mem2 0 m
  have hZm : MemLp (partialSum Z m) 2 μ := memLp_shiftedPartialSum hZ_meas hZ_stat hZ_mem2 0 m
  have htri1 :=
    ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hYm.eLpNorm_ne_top, hZm.eLpNorm_ne_top⟩)
      (eLpNorm_add_le (f := partialSum Y m) (g := partialSum Z m) (μ := μ) one_le_two)
  rw [ENNReal.toReal_add hYm.eLpNorm_ne_top hZm.eLpNorm_ne_top, ← hsplit1,
    ← hsig_eq X hX.measurable hX.stationary hX.mean_zero hX.memLp_two,
    ← hsig_eq Y hY_meas hY_stat hY_mean hY_mem2,
    ← hsig_eq Z hZ_meas hZ_stat hZ_mean hZ_mem2] at htri1
  have htri2 :=
    ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hXm.eLpNorm_ne_top, hZm.eLpNorm_ne_top⟩)
      (eLpNorm_sub_le (f := partialSum X m) (g := partialSum Z m) (μ := μ) one_le_two)
  rw [ENNReal.toReal_add hXm.eLpNorm_ne_top hZm.eLpNorm_ne_top, ← hsplit2,
    ← hsig_eq X hX.measurable hX.stationary hX.mean_zero hX.memLp_two,
    ← hsig_eq Y hY_meas hY_stat hY_mean hY_mem2,
    ← hsig_eq Z hZ_meas hZ_stat hZ_mean hZ_mem2] at htri2
  exact ⟨by linarith, by linarith⟩

private lemma truncLeft_Pw_rpow_le {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (μ : Measure Ω) {δ : ℝ} (hδ0 : 0 < δ) (hδ_small : δ ≤ 1 / 16) :
    ∃ C_exp : ℝ, 1 ≤ C_exp ∧ ∀ n : ℕ, 1 ≤ n →
      let p : ℝ := 2 + δ
      let q₁ : ℕ → ℝ := fun m ↦ ((max m 1 : ℕ) : ℝ) ^ (-((1 / 20 : ℝ) / p))
      let w : ℕ → ℝ := fun i ↦
        (1 + p * (2 : ℝ) ^ (p - 2) * rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p)) ^ (1 / p)
      (∏ i ∈ Finset.Icc 1 (intPart (log2 (n : ℝ))), w i) ^ p ≤ C_exp * hDelta X μ δ n := by
  let p : ℝ := 2 + δ
  have hp2 : 2 < p := by dsimp only [p]; linarith
  have hp_pos : 0 < p := by linarith
  let ε : ℝ := 1 / 20
  have hε0 : 0 < ε := by norm_num
  let q₁ : ℕ → ℝ := fun m ↦ ((max m 1 : ℕ) : ℝ) ^ (-(ε / p))
  let w : ℕ → ℝ := fun i ↦
    (1 + p * (2 : ℝ) ^ (p - 2) * rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p)) ^ (1 / p)
  have hq₁_2i : ∀ i : ℕ, q₁ (2 ^ i) = (2 : ℝ) ^ (-((i : ℝ) * ε / p)) := fun i ↦ by
    dsimp only [q₁]; rw [max_eq_left (Nat.one_le_pow i 2 (by norm_num)), Nat.cast_pow,
      Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
  let α : ℝ := (1 - ε) / p
  have hα0 : 0 < α := by dsimp only [α, ε]; positivity
  have hα1 : α < 1 := by dsimp only [α, ε, p]; rw [div_lt_one (by linarith)]; linarith
  let i₀ : ℕ := Nat.ceil (2 / α) + 2
  have hi₀_bound : ∀ i : ℕ, i₀ ≤ i → 2 ≤ α * (i : ℝ) := fun i hi ↦ by
    have hceil_le : Nat.ceil (2 / α) ≤ i := by dsimp only [i₀] at hi; omega
    have h1 : (2 / α : ℝ) ≤ (i : ℝ) := (Nat.le_ceil (2 / α)).trans (Nat.cast_le.mpr hceil_le)
    exact (div_le_iff₀ hα0).mp h1 |>.trans_eq (mul_comm _ _)
  have hgap_bound : ∀ i : ℕ, i₀ ≤ i → 2 ^ (intPart (α * (i : ℝ)) - 1) ≤ twoDDagger q₁ p i := by
    intro i hi
    have hαi : 2 ≤ α * (i : ℝ) := hi₀_bound i hi
    have hk_ge2 : 2 ≤ intPart (α * (i : ℝ)) := by
      have h1 : (2 : ℝ) < (intPart (α * (i : ℝ)) : ℝ) + 1 :=
        hαi.trans_lt (Nat.lt_floor_add_one _)
      have h2 : 2 < intPart (α * (i : ℝ)) + 1 := by exact_mod_cast h1
      omega
    have hprod_eq : (2 : ℝ) ^ ((i : ℝ) / p) * q₁ (2 ^ i) = (2 : ℝ) ^ (α * (i : ℝ)) := by
      rw [hq₁_2i, ← Real.rpow_add (by norm_num)]; congr 1; dsimp only [α]; ring
    have h2k_le : ((2 ^ intPart (α * (i : ℝ)) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (α * (i : ℝ)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (by positivity))
    have h2k_split : 2 ^ (intPart (α * (i : ℝ)) - 1) + 1 ≤ 2 ^ intPart (α * (i : ℝ)) := by
      have heq : intPart (α * (i : ℝ)) = (intPart (α * (i : ℝ)) - 1) + 1 :=
        (Nat.sub_add_cancel (by omega)).symm
      calc
        2 ^ (intPart (α * (i : ℝ)) - 1) + 1
            ≤ 2 ^ (intPart (α * (i : ℝ)) - 1) + 2 ^ (intPart (α * (i : ℝ)) - 1) :=
              Nat.add_le_add_left (Nat.one_le_pow _ 2 (by norm_num)) _
        _ = 2 ^ ((intPart (α * (i : ℝ)) - 1) + 1) := by rw [pow_succ', two_mul]
        _ = 2 ^ intPart (α * (i : ℝ)) := by rw [← heq]
    have h1 : ((2 ^ (intPart (α * (i : ℝ)) - 1) : ℕ) : ℝ) + 1 ≤
        (intPart ((2 : ℝ) ^ ((i : ℝ) / p) * q₁ (2 ^ i)) : ℝ) + 1 := by
      rw [hprod_eq]
      have hcast : ((2 ^ (intPart (α * (i : ℝ)) - 1) : ℕ) : ℝ) + 1 ≤
          ((2 ^ intPart (α * (i : ℝ)) : ℕ) : ℝ) := by exact_mod_cast h2k_split
      exact hcast.trans (h2k_le.trans (Nat.lt_floor_add_one _).le)
    rw [twoDDagger_def]
    exact Nat.lt_succ_iff.mp (by exact_mod_cast (by linarith :
      ((2 ^ (intPart (α * (i : ℝ)) - 1) : ℕ) : ℝ) <
        (intPart ((2 : ℝ) ^ ((i : ℝ) / p) * q₁ (2 ^ i)) : ℝ) + 1))
  have hcoeff_le5 : p ^ 2 * (2 : ℝ) ^ (p - 2) / (1 - ε) ≤ 5 := by
    have h2δ : (2 : ℝ) ^ (p - 2) ≤ 17 / 16 := by
      rw [show p - 2 = δ by dsimp only [p]; ring]
      have h2 : (2 : ℝ) ≤ (17 / 16 : ℝ) ^ (16 : ℕ) := by
        have hb := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ (1 / 16 : ℝ)) 16
        linarith [show (1 : ℝ) + 1 / 16 = 17 / 16 by norm_num,
          show (1 : ℝ) + (16 : ℕ) * (1 / 16 : ℝ) = 2 by norm_num]
      have h3 : (2 : ℝ) ^ (1 / 16 : ℝ) ≤ 17 / 16 := by
        have hpow := Real.rpow_le_rpow (by norm_num) h2 (by norm_num : (0 : ℝ) ≤ 1 / 16)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hpow
        norm_num at hpow; exact hpow
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ_small).trans h3
    have hp_sq : p ^ 2 ≤ (33 / 16 : ℝ) ^ 2 := by
      have : p ≤ 33 / 16 := by dsimp only [p]; linarith
      nlinarith
    have hmul : p ^ 2 * (2 : ℝ) ^ (p - 2) ≤ (33 / 16 : ℝ) ^ 2 * (17 / 16) :=
      mul_le_mul hp_sq h2δ (by positivity) (by positivity)
    have h1me : 1 - ε = 19 / 20 := by dsimp only [ε]; norm_num
    rw [h1me, div_le_iff₀ (by norm_num)]; linarith
  have hw_ge1 : ∀ i : ℕ, 1 ≤ w i := fun i ↦ by
    have hnn : 0 ≤ p * (2 : ℝ) ^ (p - 2) * rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p) := by
      have := rhoCoeff_nonneg X μ (twoDDagger q₁ p i); positivity
    exact Real.one_le_rpow (by linarith) (by positivity)
  let C_exp : ℝ := Real.exp (p * (2 : ℝ) ^ (p - 2) * ((i₀ : ℝ) + 2 / α))
  refine ⟨C_exp, Real.one_le_exp_iff.mpr (by positivity), fun n _ ↦ ?_⟩
  dsimp only
  set r : ℕ := intPart (log2 (n : ℝ))
  have hprod_rpow : (∏ i ∈ Finset.Icc 1 r, w i) ^ p = ∏ i ∈ Finset.Icc 1 r, w i ^ p :=
    finset_prod_rpow_clt (Finset.Icc 1 r) (fun i _ ↦ le_trans zero_le_one (hw_ge1 i)) p
  have hwi_le : ∀ i : ℕ, w i ^ p ≤
      Real.exp (p * (2 : ℝ) ^ (p - 2) * rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p)) := by
    intro i
    dsimp only [w]
    rw [← Real.rpow_mul (by have := rhoCoeff_nonneg X μ (twoDDagger q₁ p i); positivity),
      one_div_mul_cancel hp_pos.ne', Real.rpow_one, add_comm]
    exact Real.add_one_le_exp _
  rw [hprod_rpow]
  have hprod_exp := (finset_prod_le_prod_clt (Finset.Icc 1 r)
    (fun i _ ↦ Real.rpow_nonneg (le_trans zero_le_one (hw_ge1 i)) p)
    (fun i _ ↦ hwi_le i)).trans_eq (Real.exp_sum _ _).symm
  have hsum_split : ∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p) ≤
      (i₀ : ℝ) + ∑ i ∈ Finset.Icc i₀ r, rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p) := by
    have hsub : Finset.Icc 1 r ⊆ Finset.Ico 1 i₀ ∪ Finset.Icc i₀ r := by
      intro i hi; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico] at hi ⊢; omega
    have hdisj : Disjoint (Finset.Ico 1 i₀) (Finset.Icc i₀ r) :=
      Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2; omega
    have h1 : ∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p) ≤
        ∑ i ∈ Finset.Ico 1 i₀, rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p) +
          ∑ i ∈ Finset.Icc i₀ r, rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦
        Real.rpow_nonneg (rhoCoeff_nonneg X μ (twoDDagger q₁ p i)) (2 / p)).trans_eq
        (Finset.sum_union hdisj)
    have h2 : ∑ i ∈ Finset.Ico 1 i₀, rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p) ≤ (i₀ : ℝ) := by
      have hle1 : ∀ i ∈ Finset.Ico 1 i₀, rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p) ≤ 1 :=
        fun i _ ↦
          Real.rpow_le_one (rhoCoeff_nonneg X μ _) (rhoCoeff_le_one X μ _) (by positivity)
      refine (Finset.sum_le_sum hle1).trans ?_
      simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      exact_mod_cast (by omega : i₀ - 1 ≤ i₀)
    linarith
  have htail_le : ∑ i ∈ Finset.Icc i₀ r, rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p) ≤
      (1 / α) * (2 + ∑ s ∈ Finset.Icc 1 r, rhoCoeff X μ (2 ^ s) ^ (2 / (2 + δ))) := by
    have hanti : ∑ i ∈ Finset.Icc i₀ r, rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p) ≤
        ∑ i ∈ Finset.Icc i₀ r, rhoCoeff X μ (2 ^ (intPart (α * (i : ℝ)) - 1)) ^ (2 / p) := by
      refine Finset.sum_le_sum fun i hi ↦
        Real.rpow_le_rpow (rhoCoeff_nonneg X μ _) ?_ (by positivity)
      exact rhoCoeff_anti X μ (hgap_bound i (Finset.mem_Icc.mp hi).1)
    have hf_anti : AntitoneOn (fun s ↦ rhoCoeff X μ (2 ^ s) ^ (2 / p)) {s : ℕ | 1 ≤ s} :=
      fun s₁ _ s₂ _ hs ↦ Real.rpow_le_rpow (rhoCoeff_nonneg X μ _)
        (rhoCoeff_anti X μ (Nat.pow_le_pow_right (by norm_num) hs)) (by positivity)
    have hi₀_ge1 : ∀ i : ℕ, i₀ ≤ i → 1 ≤ intPart (α * (i : ℝ)) - 1 := by
      intro i hi
      have hαi := hi₀_bound i hi
      have h1 : (2 : ℝ) < (intPart (α * (i : ℝ)) : ℝ) + 1 :=
        hαi.trans_lt (Nat.lt_floor_add_one _)
      have h2 : 2 < intPart (α * (i : ℝ)) + 1 := by exact_mod_cast h1
      omega
    have hi_le_r : ∀ i ∈ Finset.Icc i₀ r, intPart (α * (i : ℝ)) - 1 ≤ r := by
      intro i hi
      have hir : i ≤ r := (Finset.mem_Icc.mp hi).2
      have hfl : (intPart (α * (i : ℝ)) : ℝ) ≤ (i : ℝ) :=
        (Nat.floor_le (by positivity)).trans (by nlinarith [Nat.cast_nonneg (α := ℝ) i])
      have hfl_nat : intPart (α * (i : ℝ)) ≤ i := by exact_mod_cast hfl
      omega
    have habel := abel_floor_sum_le_clt hα0 hα1
      (f := fun s ↦ rhoCoeff X μ (2 ^ s) ^ (2 / p))
      (fun s ↦ Real.rpow_nonneg (rhoCoeff_nonneg X μ _) _) hf_anti i₀ r hi₀_ge1 hi_le_r
    have hmul := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hanti hα0.le).trans habel) (by positivity : 0 ≤ 1 / α)
    rw [← mul_assoc, one_div_mul_cancel hα0.ne', one_mul] at hmul
    have h1 : rhoCoeff X μ (2 ^ 1) ^ (2 / p) ≤ 1 :=
      Real.rpow_le_one (rhoCoeff_nonneg X μ _) (rhoCoeff_le_one X μ _) (by positivity)
    refine hmul.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    dsimp only [p]; linarith
  have hexp_arg : p * (2 : ℝ) ^ (p - 2) *
      ∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p) ≤
      p * (2 : ℝ) ^ (p - 2) * ((i₀ : ℝ) + 2 / α) +
        5 * ∑ s ∈ Finset.Icc 1 r, rhoCoeff X μ (2 ^ s) ^ (2 / (2 + δ)) := by
    have h1me_pos : 0 < 1 - ε := by dsimp only [ε]; norm_num
    have hcoeff_eq : p * (2 : ℝ) ^ (p - 2) * (1 / α) =
        p ^ 2 * (2 : ℝ) ^ (p - 2) / (1 - ε) := by
      dsimp only [α]; field_simp [hp_pos.ne', h1me_pos.ne']
    have hsum1 : (i₀ : ℝ) + ∑ i ∈ Finset.Icc i₀ r, rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p) ≤
        (i₀ : ℝ) + (1 / α) * (2 + ∑ s ∈ Finset.Icc 1 r,
          rhoCoeff X μ (2 ^ s) ^ (2 / (2 + δ))) :=
      add_le_add le_rfl htail_le
    have h1 := mul_le_mul_of_nonneg_left (hsum_split.trans hsum1)
      (by positivity : 0 ≤ p * (2 : ℝ) ^ (p - 2))
    have hsum_nn : 0 ≤ ∑ s ∈ Finset.Icc 1 r, rhoCoeff X μ (2 ^ s) ^ (2 / (2 + δ)) :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (rhoCoeff_nonneg X μ _) _
    have h2 : p * (2 : ℝ) ^ (p - 2) * (1 / α) *
        ∑ s ∈ Finset.Icc 1 r, rhoCoeff X μ (2 ^ s) ^ (2 / (2 + δ)) ≤
        5 * ∑ s ∈ Finset.Icc 1 r, rhoCoeff X μ (2 ^ s) ^ (2 / (2 + δ)) := by
      rw [hcoeff_eq]; exact mul_le_mul_of_nonneg_right hcoeff_le5 hsum_nn
    linarith [h1, h2, show p * (2 : ℝ) ^ (p - 2) * ((i₀ : ℝ) +
        (1 / α) * (2 + ∑ s ∈ Finset.Icc 1 r, rhoCoeff X μ (2 ^ s) ^ (2 / (2 + δ)))) =
      p * (2 : ℝ) ^ (p - 2) * ((i₀ : ℝ) + 2 / α) +
        p * (2 : ℝ) ^ (p - 2) * (1 / α) *
          ∑ s ∈ Finset.Icc 1 r, rhoCoeff X μ (2 ^ s) ^ (2 / (2 + δ)) by ring]
  have hprod_sum : Real.exp (∑ i ∈ Finset.Icc 1 r, p * (2 : ℝ) ^ (p - 2) *
      rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p)) =
      Real.exp (p * (2 : ℝ) ^ (p - 2) *
        ∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p)) := by
    rw [Finset.mul_sum]
  refine hprod_exp.trans (hprod_sum.symm ▸ (Real.exp_le_exp.mpr hexp_arg).trans_eq ?_)
  rw [Real.exp_add]; dsimp only [C_exp, r]; rw [hDelta_def]

private lemma truncLeft_dyadic_step {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} {p : ℝ} (hp2 : 2 < p)
    {C_mono c_back C_step C_sig_dyad K_back C_b0 r_q r_eps ε_w : ℝ}
    (hC_mono_pos : 0 < C_mono) (hc_back_pos : 0 < c_back)
    (hrq0 : 0 ≤ r_q) (hrq_lt1 : r_q < 1) (hreps_lt1 : r_eps < 1)
    (hreps_eq : (2 : ℝ) ^ (1 / p) * (2 : ℝ) ^ (ε_w / 2) * (2 : ℝ) ^ ((ε_w - 1) / 2) = r_eps)
    (hCstep_eq : C_step = (2 : ℝ) ^ ((p + 1) / 2) * (3 / 2) * (2 : ℝ) ^ ((ε_w - 1) / 2))
    (hCsig_fix : r_eps * C_sig_dyad + C_step = C_sig_dyad)
    (hKback_eq : K_back = (2 : ℝ) ^ ((p + 1) / 2) * (3 / 2) * (2 * c_back))
    (hsig_back : ∀ i r : ℕ, i ≤ r → sigma X μ (2 ^ i) ≤
      (2 : ℝ) ^ (((r - i : ℕ) : ℝ) * (ε_w - 1) / 2) * sigma X μ (2 ^ r) + c_back * sigma X μ 1)
    (hX_mono : ∀ m n : ℕ, 1 ≤ m → m ≤ n → sigma X μ m ≤ C_mono * sigma X μ n)
    {n r k_w d : ℕ} (hdr : k_w + (d + 1) ≤ r) (h2r_le_n : 2 ^ r ≤ n)
    {a w P_w : ℕ → ℝ} (ha1_nn : 0 ≤ a 1) (hsig1_le_2a1 : sigma X μ 1 ≤ 2 * a 1)
    (hw_ge1 : ∀ i : ℕ, 1 ≤ w i) (hPw_ge1 : ∀ m : ℕ, 1 ≤ P_w m)
    (hPw_s : ∀ j : ℕ, P_w (j + 1) = w (j + 1) * P_w j)
    (h1_le_rq : ∀ j : ℕ, 1 ≤ (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * r_q ^ (j + 1))
    (hk_w_le : w (k_w + d + 1) ≤ (2 : ℝ) ^ (ε_w / 2))
    (hstep_a : a (2 ^ (k_w + d + 1)) ≤
      (2 : ℝ) ^ (1 / p) * w (k_w + d + 1) * a (2 ^ (k_w + d)) +
        (2 : ℝ) ^ ((p + 1) / 2) * (3 / 2) * sigma X μ (2 ^ (k_w + d)) +
        2 * (2 : ℝ) ^ (((k_w + d + 1 : ℕ) : ℝ) / p) * r_q ^ (k_w + d + 1) * a 1)
    (ihd : a (2 ^ (k_w + d)) ≤
      (2 : ℝ) ^ (((k_w + d : ℕ) : ℝ) / p) * P_w (k_w + d) *
        (C_b0 + (K_back + 2) * ∑ m ∈ Finset.Icc 1 d, r_q ^ m) * a 1 +
      C_sig_dyad * C_mono *
        (2 : ℝ) ^ (((r - (k_w + d) : ℕ) : ℝ) * (ε_w - 1) / 2) * sigma X μ n) :
    a (2 ^ (k_w + (d + 1))) ≤
      (2 : ℝ) ^ (((k_w + (d + 1) : ℕ) : ℝ) / p) * P_w (k_w + (d + 1)) *
        (C_b0 + (K_back + 2) * ∑ m ∈ Finset.Icc 1 (d + 1), r_q ^ m) * a 1 +
      C_sig_dyad * C_mono *
        (2 : ℝ) ^ (((r - (k_w + (d + 1)) : ℕ) : ℝ) * (ε_w - 1) / 2) * sigma X μ n := by
  have hp_pos : 0 < p := by linarith
  have hCsig_dyad_nn : 0 ≤ C_sig_dyad := by
    have hCstep_nn : 0 ≤ C_step := by rw [hCstep_eq]; positivity
    have h1mr_pos : 0 < 1 - r_eps := sub_pos.mpr hreps_lt1
    exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (1 - r_eps) * C_sig_dyad) h1mr_pos
  set j : ℕ := k_w + d
  have hj_succ : k_w + (d + 1) = j + 1 := by omega
  rw [hj_succ]
  have hpow_s : (2 : ℝ) ^ (1 / p) * (2 : ℝ) ^ ((j : ℝ) / p) =
      (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
  have hwj_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (1 / p) * w (j + 1) :=
    mul_nonneg (by positivity) (le_trans zero_le_one (hw_ge1 (j + 1)))
  have hih_w := mul_le_mul_of_nonneg_left ihd hwj_nn
  rw [mul_add] at hih_w
  have hsig_2r : sigma X μ (2 ^ r) ≤ C_mono * sigma X μ n :=
    hX_mono (2 ^ r) n (Nat.one_le_pow r 2 (by norm_num)) h2r_le_n
  have hback := hsig_back j r (by omega)
  have hsig_j_bound : sigma X μ (2 ^ j) ≤
      2 * c_back * a 1 +
        C_mono * (2 : ℝ) ^ (((r - j : ℕ) : ℝ) * (ε_w - 1) / 2) * sigma X μ n := by
    have h1 := mul_le_mul_of_nonneg_left hsig1_le_2a1 hc_back_pos.le
    have h2 := mul_le_mul_of_nonneg_left hsig_2r
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (((r - j : ℕ) : ℝ) * (ε_w - 1) / 2))
    linarith [hback, h1, h2,
      show (2 : ℝ) ^ (((r - j : ℕ) : ℝ) * (ε_w - 1) / 2) * (C_mono * sigma X μ n) =
        C_mono * (2 : ℝ) ^ (((r - j : ℕ) : ℝ) * (ε_w - 1) / 2) * sigma X μ n by ring]
  have hqb_split : (2 : ℝ) ^ (((r - j : ℕ) : ℝ) * (ε_w - 1) / 2) =
      (2 : ℝ) ^ ((ε_w - 1) / 2) * (2 : ℝ) ^ (((r - (j + 1) : ℕ) : ℝ) * (ε_w - 1) / 2) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1
    have hsub : ((r - j : ℕ) : ℝ) = ((r - (j + 1) : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : r - j = (r - (j + 1)) + 1)
    rw [hsub]; ring
  let G_d : ℝ := ∑ m ∈ Finset.Icc 1 d, r_q ^ m
  have ha_part1 : (2 : ℝ) ^ (1 / p) * w (j + 1) *
      ((2 : ℝ) ^ ((j : ℝ) / p) * P_w j * (C_b0 + (K_back + 2) * G_d) * a 1) =
      (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * P_w (j + 1) *
        (C_b0 + (K_back + 2) * G_d) * a 1 := by
    rw [hPw_s, ← hpow_s]; ring
  have hs_part1 : (2 : ℝ) ^ (1 / p) * w (j + 1) *
      (C_sig_dyad * C_mono * (2 : ℝ) ^ (((r - j : ℕ) : ℝ) * (ε_w - 1) / 2) * sigma X μ n) ≤
      r_eps * C_sig_dyad * C_mono *
        (2 : ℝ) ^ (((r - (j + 1) : ℕ) : ℝ) * (ε_w - 1) / 2) * sigma X μ n := by
    rw [hqb_split]
    have hmul : (2 : ℝ) ^ (1 / p) * w (j + 1) ≤ (2 : ℝ) ^ (1 / p) * (2 : ℝ) ^ (ε_w / 2) :=
      mul_le_mul_of_nonneg_left hk_w_le (by positivity)
    have hnonneg : 0 ≤ C_sig_dyad * C_mono *
        ((2 : ℝ) ^ ((ε_w - 1) / 2) *
          (2 : ℝ) ^ (((r - (j + 1) : ℕ) : ℝ) * (ε_w - 1) / 2)) * sigma X μ n := by
      have := sigma_nonneg X μ n; positivity
    have hstep1 := mul_le_mul_of_nonneg_right hmul hnonneg
    have hrew : (2 : ℝ) ^ (1 / p) * (2 : ℝ) ^ (ε_w / 2) *
        (C_sig_dyad * C_mono *
          ((2 : ℝ) ^ ((ε_w - 1) / 2) *
            (2 : ℝ) ^ (((r - (j + 1) : ℕ) : ℝ) * (ε_w - 1) / 2)) * sigma X μ n) =
        r_eps * C_sig_dyad * C_mono *
          (2 : ℝ) ^ (((r - (j + 1) : ℕ) : ℝ) * (ε_w - 1) / 2) * sigma X μ n := by
      rw [← hreps_eq]; ring
    linarith
  have hsig_expand : (2 : ℝ) ^ ((p + 1) / 2) * (3 / 2) * sigma X μ (2 ^ j) ≤
      K_back * a 1 +
        C_step * C_mono * (2 : ℝ) ^ (((r - (j + 1) : ℕ) : ℝ) * (ε_w - 1) / 2) * sigma X μ n := by
    have h1 := mul_le_mul_of_nonneg_left hsig_j_bound
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((p + 1) / 2) * (3 / 2))
    rw [hqb_split] at h1
    have hrew : (2 : ℝ) ^ ((p + 1) / 2) * (3 / 2) *
        (2 * c_back * a 1 +
          C_mono * ((2 : ℝ) ^ ((ε_w - 1) / 2) *
            (2 : ℝ) ^ (((r - (j + 1) : ℕ) : ℝ) * (ε_w - 1) / 2)) * sigma X μ n) =
        K_back * a 1 +
          C_step * C_mono *
            (2 : ℝ) ^ (((r - (j + 1) : ℕ) : ℝ) * (ε_w - 1) / 2) * sigma X μ n := by
      rw [hKback_eq, hCstep_eq]; ring
    linarith
  have hKback_nn : 0 ≤ K_back := by rw [hKback_eq]; positivity
  have hrq_le : r_q ^ (j + 1) ≤ r_q ^ (d + 1) :=
    pow_le_pow_of_le_one hrq0 hrq_lt1.le (by omega)
  have hpow_P_le : (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * r_q ^ (j + 1) ≤
      (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * P_w (j + 1) * r_q ^ (d + 1) := by
    have hstep1 := mul_le_mul_of_nonneg_left hrq_le
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p))
    have hstep2 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hPw_ge1 (j + 1)) (pow_nonneg hrq0 (d + 1)))
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p))
    linarith [hstep1, hstep2,
      show (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * (1 * r_q ^ (d + 1)) =
        (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * r_q ^ (d + 1) by ring,
      show (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * (P_w (j + 1) * r_q ^ (d + 1)) =
        (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * P_w (j + 1) * r_q ^ (d + 1) by ring]
  have ha_back : K_back * a 1 ≤
      (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * P_w (j + 1) * (K_back * r_q ^ (d + 1)) * a 1 := by
    have h1_le : 1 ≤ (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * P_w (j + 1) * r_q ^ (d + 1) :=
      (h1_le_rq j).trans hpow_P_le
    have hmul := mul_le_mul_of_nonneg_right h1_le (mul_nonneg hKback_nn ha1_nn)
    linarith [hmul, show (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * P_w (j + 1) * r_q ^ (d + 1) *
        (K_back * a 1) =
      (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * P_w (j + 1) * (K_back * r_q ^ (d + 1)) * a 1 by ring]
  have ha_two : 2 * (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * r_q ^ (j + 1) * a 1 ≤
      (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * P_w (j + 1) * (2 * r_q ^ (d + 1)) * a 1 := by
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow_P_le (by norm_num : (0 : ℝ) ≤ 2)) ha1_nn
    linarith [hmul,
      show 2 * ((2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * r_q ^ (j + 1)) * a 1 =
        2 * (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * r_q ^ (j + 1) * a 1 by ring,
      show 2 * ((2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * P_w (j + 1) * r_q ^ (d + 1)) * a 1 =
        (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * P_w (j + 1) * (2 * r_q ^ (d + 1)) * a 1 by ring]
  have hG_s : ∑ m ∈ Finset.Icc 1 (d + 1), r_q ^ m = G_d + r_q ^ (d + 1) := by
    dsimp only [G_d]; rw [Finset.sum_Icc_succ_top (by omega)]
  have hcomb_a : (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * P_w (j + 1) *
        (C_b0 + (K_back + 2) * G_d) * a 1 +
      (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * P_w (j + 1) * (K_back * r_q ^ (d + 1)) * a 1 +
      (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * P_w (j + 1) * (2 * r_q ^ (d + 1)) * a 1 =
      (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * P_w (j + 1) *
        (C_b0 + (K_back + 2) * ∑ m ∈ Finset.Icc 1 (d + 1), r_q ^ m) * a 1 := by
    rw [hG_s]; ring
  have hcomb_s : r_eps * C_sig_dyad * C_mono *
        (2 : ℝ) ^ (((r - (j + 1) : ℕ) : ℝ) * (ε_w - 1) / 2) * sigma X μ n +
      C_step * C_mono *
        (2 : ℝ) ^ (((r - (j + 1) : ℕ) : ℝ) * (ε_w - 1) / 2) * sigma X μ n =
      C_sig_dyad * C_mono *
        (2 : ℝ) ^ (((r - (j + 1) : ℕ) : ℝ) * (ε_w - 1) / 2) * sigma X μ n := by
    calc
      r_eps * C_sig_dyad * C_mono *
          (2 : ℝ) ^ (((r - (j + 1) : ℕ) : ℝ) * (ε_w - 1) / 2) * sigma X μ n +
        C_step * C_mono *
          (2 : ℝ) ^ (((r - (j + 1) : ℕ) : ℝ) * (ε_w - 1) / 2) * sigma X μ n
          = (r_eps * C_sig_dyad + C_step) * C_mono *
              (2 : ℝ) ^ (((r - (j + 1) : ℕ) : ℝ) * (ε_w - 1) / 2) * sigma X μ n := by ring
      _ = C_sig_dyad * C_mono *
            (2 : ℝ) ^ (((r - (j + 1) : ℕ) : ℝ) * (ε_w - 1) / 2) * sigma X μ n := by
          rw [hCsig_fix]
  dsimp only [G_d] at ha_part1 hcomb_a
  linarith [hstep_a, hih_w, ha_part1, hs_part1, hsig_expand, ha_back, ha_two, hcomb_a, hcomb_s]

private lemma truncLeft_small_j_bound {p K_0 r_q : ℝ} {k_w n : ℕ}
    (hp_pos : 0 < p) (hrq0 : 0 ≤ r_q) (hrq_lt1 : r_q < 1)
    (hK0_eq : K_0 = (2 : ℝ) ^ ((p + 1) / 2) * (3 / 2) * (2 : ℝ) ^ (k_w + 1) + 2)
    {a sig w P_w : ℕ → ℝ} (ha1_nn : 0 ≤ a 1)
    (hw_ge1 : ∀ i : ℕ, 1 ≤ w i) (hPw_ge1 : ∀ m : ℕ, 1 ≤ P_w m)
    (hPw0 : P_w 0 = 1) (hPw_s : ∀ j : ℕ, P_w (j + 1) = w (j + 1) * P_w j)
    (hsig_doubling : ∀ j : ℕ, sig (2 ^ j) ≤ (2 : ℝ) ^ (j + 1) * a 1)
    (hstep_a : ∀ j : ℕ, 2 ^ j ≤ n → a (2 ^ (j + 1)) ≤
      (2 : ℝ) ^ (1 / p) * w (j + 1) * a (2 ^ j) +
        (2 : ℝ) ^ ((p + 1) / 2) * (3 / 2) * sig (2 ^ j) +
        2 * (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * r_q ^ (j + 1) * a 1)
    {j : ℕ} (hjkw : j ≤ k_w) (hj_le_n : 2 ^ j ≤ n) :
    a (2 ^ j) ≤ (2 : ℝ) ^ ((j : ℝ) / p) * P_w j * (1 + (j : ℝ) * K_0) * a 1 := by
  have hpow_s : ∀ m : ℕ, (2 : ℝ) ^ (1 / p) * (2 : ℝ) ^ ((m : ℝ) / p) =
      (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / p) := fun m ↦ by
    rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
  have h1_le_P : ∀ m : ℕ, 1 ≤ (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / p) * P_w (m + 1) := fun m ↦
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) (by positivity)) (hPw_ge1 _)
  induction j with
  | zero => simp [hPw0]
  | succ j ihj =>
    have hj_le : j ≤ k_w := Nat.le_of_succ_le hjkw
    have hj_le_n' : 2 ^ j ≤ n :=
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j)).trans hj_le_n
    have hs := hstep_a j hj_le_n'
    have hsig_j : sig (2 ^ j) ≤ (2 : ℝ) ^ (k_w + 1) * a 1 :=
      (hsig_doubling j).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (by omega)) ha1_nn)
    have hwj_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (1 / p) * w (j + 1) :=
      mul_nonneg (by positivity) (le_trans zero_le_one (hw_ge1 (j + 1)))
    have hih_w := mul_le_mul_of_nonneg_left (ihj hj_le hj_le_n') hwj_nn
    have h1 : (2 : ℝ) ^ (1 / p) * w (j + 1) *
        ((2 : ℝ) ^ ((j : ℝ) / p) * P_w j * (1 + (j : ℝ) * K_0) * a 1) =
        (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * P_w (j + 1) * (1 + (j : ℝ) * K_0) * a 1 := by
      rw [hPw_s, ← hpow_s]; ring
    have hsig_k : (2 : ℝ) ^ ((p + 1) / 2) * (3 / 2) * sig (2 ^ j) ≤
        (2 : ℝ) ^ ((p + 1) / 2) * (3 / 2) * (2 : ℝ) ^ (k_w + 1) * a 1 :=
      (mul_le_mul_of_nonneg_left hsig_j (by positivity)).trans_eq (by ring)
    have ha_term : (2 : ℝ) ^ ((p + 1) / 2) * (3 / 2) * sig (2 ^ j) ≤
        (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * P_w (j + 1) *
          ((2 : ℝ) ^ ((p + 1) / 2) * (3 / 2) * (2 : ℝ) ^ (k_w + 1)) * a 1 := by
      have h1_mul := mul_le_mul_of_nonneg_right (h1_le_P j)
        (mul_nonneg
          (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((p + 1) / 2) * (3 / 2) * (2 : ℝ) ^ (k_w + 1))
          ha1_nn)
      linarith [hsig_k, h1_mul,
        show (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * P_w (j + 1) *
            ((2 : ℝ) ^ ((p + 1) / 2) * (3 / 2) * (2 : ℝ) ^ (k_w + 1) * a 1) =
          (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * P_w (j + 1) *
            ((2 : ℝ) ^ ((p + 1) / 2) * (3 / 2) * (2 : ℝ) ^ (k_w + 1)) * a 1 by ring]
    have hb_term : 2 * (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * r_q ^ (j + 1) * a 1 ≤
        (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * P_w (j + 1) * 2 * a 1 := by
      have hrq_le_P : r_q ^ (j + 1) ≤ P_w (j + 1) :=
        (pow_le_one₀ hrq0 hrq_lt1.le).trans (hPw_ge1 (j + 1))
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hrq_le_P
          (by positivity : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p)))
        ha1_nn
      exact hmul.trans_eq (by ring)
    have hsum_eq : (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * P_w (j + 1) * (1 + (j : ℝ) * K_0) * a 1 +
        (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * P_w (j + 1) * K_0 * a 1 =
        (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * P_w (j + 1) *
          (1 + ((j + 1 : ℕ) : ℝ) * K_0) * a 1 := by push_cast; ring
    have ha_plus_b : (2 : ℝ) ^ ((p + 1) / 2) * (3 / 2) * sig (2 ^ j) +
        2 * (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * r_q ^ (j + 1) * a 1 ≤
        (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * P_w (j + 1) * K_0 * a 1 := by
      have hK0_mul : (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * P_w (j + 1) * K_0 * a 1 =
          (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * P_w (j + 1) *
            ((2 : ℝ) ^ ((p + 1) / 2) * (3 / 2) * (2 : ℝ) ^ (k_w + 1)) * a 1 +
            (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * P_w (j + 1) * 2 * a 1 := by
        rw [hK0_eq]; ring
      linarith [ha_term, hb_term, hK0_mul]
    calc
      a (2 ^ (j + 1))
          ≤ (2 : ℝ) ^ (1 / p) * w (j + 1) * a (2 ^ j) +
              ((2 : ℝ) ^ ((p + 1) / 2) * (3 / 2) * sig (2 ^ j) +
                2 * (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * r_q ^ (j + 1) * a 1) := by
            linarith [hs]
      _ ≤ ((2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * P_w (j + 1) * (1 + (j : ℝ) * K_0) * a 1) +
            ((2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * P_w (j + 1) * K_0 * a 1) :=
            add_le_add (hih_w.trans_eq h1) ha_plus_b
      _ = (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * P_w (j + 1) *
            (1 + ((j + 1 : ℕ) : ℝ) * K_0) * a 1 := hsum_eq

private lemma geom_Icc_le_clt {q C_geom : ℝ} (hq0 : 0 ≤ q) (hq_lt1 : q < 1)
    (hCgeom_eq : C_geom = 1 / (1 - q)) (d : ℕ) :
    ∑ m ∈ Finset.Icc 1 d, q ^ m ≤ q * C_geom := by
  have hsub : ∑ m ∈ Finset.Icc 1 d, q ^ m = q * ∑ m ∈ Finset.range d, q ^ m := by
    have himg : Finset.Icc 1 d = (Finset.range d).image (· + 1) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hm; exact ⟨m - 1, by omega, by omega⟩
      · rintro ⟨a, ha, rfl⟩; omega
    rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by rw [pow_succ']
  have hgeom : (1 - q) * ∑ m ∈ Finset.range d, q ^ m ≤ 1 := by
    have h1 := mul_geom_sum q d
    have hpos_pow : 0 ≤ q ^ d := by positivity
    linarith
  have hsum_le : ∑ m ∈ Finset.range d, q ^ m ≤ C_geom := by
    rw [hCgeom_eq, le_div_iff₀ (by linarith)]; linarith
  rw [hsub]
  exact mul_le_mul_of_nonneg_left hsum_le hq0

private lemma truncLeft_large_d_bound {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} {p : ℝ} (hp2 : 2 < p)
    {C_mono c_back C_step C_sig_dyad K_back C_b0 r_q r_eps ε_w K_0 : ℝ}
    (hC_mono_pos : 0 < C_mono) (hc_back_pos : 0 < c_back)
    (hrq0 : 0 ≤ r_q) (hrq_lt1 : r_q < 1) (hreps_lt1 : r_eps < 1)
    (hreps_eq : (2 : ℝ) ^ (1 / p) * (2 : ℝ) ^ (ε_w / 2) * (2 : ℝ) ^ ((ε_w - 1) / 2) = r_eps)
    (hCstep_eq : C_step = (2 : ℝ) ^ ((p + 1) / 2) * (3 / 2) * (2 : ℝ) ^ ((ε_w - 1) / 2))
    (hCsig_fix : r_eps * C_sig_dyad + C_step = C_sig_dyad)
    (hCsig_dyad_nn : 0 ≤ C_sig_dyad)
    (hKback_eq : K_back = (2 : ℝ) ^ ((p + 1) / 2) * (3 / 2) * (2 * c_back))
    {n r k_w : ℕ} (hCb0_eq : C_b0 = 1 + (k_w : ℝ) * K_0)
    (hsig_back : ∀ i r : ℕ, i ≤ r → sigma X μ (2 ^ i) ≤
      (2 : ℝ) ^ (((r - i : ℕ) : ℝ) * (ε_w - 1) / 2) * sigma X μ (2 ^ r) + c_back * sigma X μ 1)
    (hX_mono : ∀ m n : ℕ, 1 ≤ m → m ≤ n → sigma X μ m ≤ C_mono * sigma X μ n)
    (h2r_le_n : 2 ^ r ≤ n)
    {a w P_w : ℕ → ℝ} (ha1_nn : 0 ≤ a 1) (hsig1_le_2a1 : sigma X μ 1 ≤ 2 * a 1)
    (hw_ge1 : ∀ i : ℕ, 1 ≤ w i) (hPw_ge1 : ∀ m : ℕ, 1 ≤ P_w m)
    (hPw_s : ∀ j : ℕ, P_w (j + 1) = w (j + 1) * P_w j)
    (h1_le_rq : ∀ j : ℕ, 1 ≤ (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * r_q ^ (j + 1))
    (hk_w_le : ∀ i : ℕ, k_w ≤ i → w i ≤ (2 : ℝ) ^ (ε_w / 2))
    (hstep_a : ∀ j : ℕ, 2 ^ j ≤ n → a (2 ^ (j + 1)) ≤
      (2 : ℝ) ^ (1 / p) * w (j + 1) * a (2 ^ j) +
        (2 : ℝ) ^ ((p + 1) / 2) * (3 / 2) * sigma X μ (2 ^ j) +
        2 * (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * r_q ^ (j + 1) * a 1)
    (hsmall_kw : k_w ≤ r →
      a (2 ^ k_w) ≤ (2 : ℝ) ^ ((k_w : ℝ) / p) * P_w k_w * (1 + (k_w : ℝ) * K_0) * a 1)
    (d : ℕ) (hdr : k_w + d ≤ r) :
    a (2 ^ (k_w + d)) ≤
      (2 : ℝ) ^ (((k_w + d : ℕ) : ℝ) / p) * P_w (k_w + d) *
        (C_b0 + (K_back + 2) * ∑ m ∈ Finset.Icc 1 d, r_q ^ m) * a 1 +
      C_sig_dyad * C_mono *
        (2 : ℝ) ^ (((r - (k_w + d) : ℕ) : ℝ) * (ε_w - 1) / 2) * sigma X μ n := by
  induction d with
  | zero =>
    have h0 := hsmall_kw (by omega)
    have hIcc0 : Finset.Icc 1 0 = ∅ := by simp
    rw [Nat.add_zero, hIcc0, Finset.sum_empty, mul_zero, add_zero]
    rw [← hCb0_eq] at h0
    have hnn : 0 ≤ C_sig_dyad * C_mono *
        (2 : ℝ) ^ (((r - k_w : ℕ) : ℝ) * (ε_w - 1) / 2) * sigma X μ n := by
      have := sigma_nonneg X μ n; positivity
    linarith
  | succ d ihd =>
    have hj_le_n : 2 ^ (k_w + d) ≤ n :=
      (Nat.pow_le_pow_right (by norm_num) (by omega : k_w + d ≤ r)).trans h2r_le_n
    exact truncLeft_dyadic_step hp2 hC_mono_pos hc_back_pos
      hrq0 hrq_lt1 hreps_lt1 hreps_eq hCstep_eq hCsig_fix hKback_eq hsig_back hX_mono
      hdr h2r_le_n ha1_nn hsig1_le_2a1 hw_ge1 hPw_ge1 hPw_s h1_le_rq
      (hk_w_le (k_w + d + 1) (by omega)) (hstep_a (k_w + d) hj_le_n) (ihd (by omega))

private lemma truncLeft_all_j_bound
    {p C_mono C_sig_dyad K_back K_0 C_b0 r_q C_geom_q C_b_max q_b ε_w sig_n : ℝ}
    (hC_mono_pos : 0 < C_mono) (hCsig_nn : 0 ≤ C_sig_dyad)
    (hKback_nn : 0 ≤ K_back) (hK0_nn : 0 ≤ K_0)
    (hrq0 : 0 ≤ r_q) (hCgeomq_nn : 0 ≤ C_geom_q)
    {n r k_w : ℕ} (hCb0_eq : C_b0 = 1 + (k_w : ℝ) * K_0)
    (hCbmax_eq : C_b_max = C_b0 + (K_back + 2) * r_q * C_geom_q)
    (hqb_eq_def : q_b = (2 : ℝ) ^ ((ε_w - 1) / 2))
    (hsig_n_nn : 0 ≤ sig_n) (h2r_le_n : 2 ^ r ≤ n)
    {a P_w : ℕ → ℝ} (ha1_nn : 0 ≤ a 1)
    (hPw_ge1 : ∀ m : ℕ, 1 ≤ P_w m) (hPw_mono : Monotone P_w)
    (hsmall_j : ∀ j : ℕ, j ≤ k_w → 2 ^ j ≤ n →
      a (2 ^ j) ≤ (2 : ℝ) ^ ((j : ℝ) / p) * P_w j * (1 + (j : ℝ) * K_0) * a 1)
    (hG_bound : ∀ d : ℕ, ∑ m ∈ Finset.Icc 1 d, r_q ^ m ≤ r_q * C_geom_q)
    (hlarge_d : ∀ d : ℕ, k_w + d ≤ r →
      a (2 ^ (k_w + d)) ≤
        (2 : ℝ) ^ (((k_w + d : ℕ) : ℝ) / p) * P_w (k_w + d) *
          (C_b0 + (K_back + 2) * ∑ m ∈ Finset.Icc 1 d, r_q ^ m) * a 1 +
        C_sig_dyad * C_mono *
          (2 : ℝ) ^ (((r - (k_w + d) : ℕ) : ℝ) * (ε_w - 1) / 2) * sig_n)
    {j : ℕ} (hjr : j ≤ r) :
    a (2 ^ j) ≤ (2 : ℝ) ^ ((j : ℝ) / p) * P_w r * C_b_max * a 1 +
      C_sig_dyad * C_mono * q_b ^ (r - j) * sig_n := by
  have hqb_eq : (2 : ℝ) ^ (((r - j : ℕ) : ℝ) * (ε_w - 1) / 2) = q_b ^ (r - j) := by
    rw [hqb_eq_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
  have hP_le : P_w j ≤ P_w r := hPw_mono hjr
  have hPr_nn : 0 ≤ P_w r := le_trans zero_le_one (hPw_ge1 r)
  have hK_tot_nn : 0 ≤ K_back + 2 := by linarith
  rcases le_or_gt j k_w with hjkw | hjgt
  · have hj_le_n : 2 ^ j ≤ n :=
      (Nat.pow_le_pow_right (by norm_num) hjr).trans h2r_le_n
    have h1 := hsmall_j j hjkw hj_le_n
    have hcb : 1 + (j : ℝ) * K_0 ≤ C_b_max := by
      have hle : 1 + (j : ℝ) * K_0 ≤ C_b0 := by
        rw [hCb0_eq]
        have hj_cast : (j : ℝ) ≤ (k_w : ℝ) := Nat.cast_le.mpr hjkw
        linarith [mul_le_mul_of_nonneg_right hj_cast hK0_nn]
      have htail_nn : 0 ≤ (K_back + 2) * r_q * C_geom_q :=
        mul_nonneg (mul_nonneg hK_tot_nn hrq0) hCgeomq_nn
      rw [hCbmax_eq]; linarith
    have h1j_nn : 0 ≤ 1 + (j : ℝ) * K_0 :=
      add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg j) hK0_nn)
    have ha_le : (2 : ℝ) ^ ((j : ℝ) / p) * P_w j * (1 + (j : ℝ) * K_0) * a 1 ≤
        (2 : ℝ) ^ ((j : ℝ) / p) * P_w r * C_b_max * a 1 := by
      have hstep1 : P_w j * (1 + (j : ℝ) * K_0) ≤ P_w r * C_b_max :=
        mul_le_mul hP_le hcb h1j_nn hPr_nn
      have hstep2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hstep1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((j : ℝ) / p)))
        ha1_nn
      simpa only [mul_assoc] using hstep2
    have hqb_nn : 0 ≤ q_b := by rw [hqb_eq_def]; positivity
    have hs_nn : 0 ≤ C_sig_dyad * C_mono * q_b ^ (r - j) * sig_n :=
      mul_nonneg (mul_nonneg (mul_nonneg hCsig_nn hC_mono_pos.le) (pow_nonneg hqb_nn _))
        hsig_n_nn
    linarith
  · have hd : k_w + (j - k_w) = j := by omega
    have h1 := hlarge_d (j - k_w) (by omega)
    rw [hd, hqb_eq] at h1
    have hcb : C_b0 + (K_back + 2) * ∑ m ∈ Finset.Icc 1 (j - k_w), r_q ^ m ≤ C_b_max := by
      have hmul := mul_le_mul_of_nonneg_left (hG_bound (j - k_w)) hK_tot_nn
      rw [hCbmax_eq]; linarith
    have hCb0_nn : 0 ≤ C_b0 := by
      rw [hCb0_eq]; exact add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg k_w) hK0_nn)
    have hG_nn : 0 ≤ ∑ m ∈ Finset.Icc 1 (j - k_w), r_q ^ m :=
      Finset.sum_nonneg fun _ _ ↦ pow_nonneg hrq0 _
    have hfac_nn : 0 ≤ C_b0 + (K_back + 2) * ∑ m ∈ Finset.Icc 1 (j - k_w), r_q ^ m :=
      add_nonneg hCb0_nn (mul_nonneg hK_tot_nn hG_nn)
    have ha_le : (2 : ℝ) ^ ((j : ℝ) / p) * P_w j *
          (C_b0 + (K_back + 2) * ∑ m ∈ Finset.Icc 1 (j - k_w), r_q ^ m) * a 1 ≤
        (2 : ℝ) ^ ((j : ℝ) / p) * P_w r * C_b_max * a 1 := by
      have hstep1 : P_w j * (C_b0 + (K_back + 2) *
            ∑ m ∈ Finset.Icc 1 (j - k_w), r_q ^ m) ≤ P_w r * C_b_max :=
        mul_le_mul hP_le hcb hfac_nn hPr_nn
      have hstep2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hstep1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((j : ℝ) / p)))
        ha1_nn
      simpa only [mul_assoc] using hstep2
    linarith

private lemma truncLeft_sum_terms_bound
    {p C_mono C_sig_dyad C_geom_s C_geom_b C_b_max q_s q_b sig_n : ℝ}
    (hp_pos : 0 < p) (hC_mono_pos : 0 < C_mono) (hCsig_nn : 0 ≤ C_sig_dyad)
    (hqs0 : 0 ≤ q_s) (hqs_lt1 : q_s < 1) (hqb0 : 0 ≤ q_b) (hqb_lt1 : q_b < 1)
    (hqs_eq : q_s = (2 : ℝ) ^ (-(1 / p)))
    (hCgeoms_eq : C_geom_s = 1 / (1 - q_s))
    (hCgeomb_eq : C_geom_b = 1 / (1 - q_b))
    (hCbmax_nn : 0 ≤ C_b_max) (hsig_nn : 0 ≤ sig_n)
    {n r : ℕ} (h2r_le_n : 2 ^ r ≤ n)
    {a P_w : ℕ → ℝ} (ha1_nn : 0 ≤ a 1) (hPr_nn : 0 ≤ P_w r)
    (hall_j : ∀ j : ℕ, j ≤ r →
      a (2 ^ j) ≤ (2 : ℝ) ^ ((j : ℝ) / p) * P_w r * C_b_max * a 1 +
        C_sig_dyad * C_mono * q_b ^ (r - j) * sig_n) :
    ∑ j ∈ Finset.Icc 1 r, a (2 ^ j) ≤
      C_geom_s * (n : ℝ) ^ (1 / p) * P_w r * C_b_max * a 1 +
        C_sig_dyad * C_mono * C_geom_b * sig_n := by
  have hC_geom_s_pos : 0 < C_geom_s := by rw [hCgeoms_eq]; exact div_pos zero_lt_one (by linarith)
  have h1 : ∑ j ∈ Finset.Icc 1 r, a (2 ^ j) ≤
      ∑ j ∈ Finset.Icc 1 r, ((2 : ℝ) ^ ((j : ℝ) / p) * P_w r * C_b_max * a 1 +
        C_sig_dyad * C_mono * q_b ^ (r - j) * sig_n) :=
    Finset.sum_le_sum fun j hj ↦ hall_j j (Finset.mem_Icc.mp hj).2
  rw [Finset.sum_add_distrib] at h1
  have h2r_rpow : (2 : ℝ) ^ ((r : ℝ) / p) ≤ (n : ℝ) ^ (1 / p) := by
    have h2r_real : ((2 ^ r : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2r_le_n
    have hpow := Real.rpow_le_rpow (by positivity) h2r_real (by positivity : 0 ≤ 1 / p)
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hpow
    simpa [div_eq_mul_inv] using hpow
  have hsum_qs : ∑ j ∈ Finset.Icc 1 r, q_s ^ (r - j) ≤ C_geom_s := by
    have himg : (Finset.Icc 1 r).image (fun j ↦ r - j) ⊆ Finset.range (r + 1) := by
      intro m hm; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
      rw [Finset.mem_range]; have := Finset.mem_Icc.mp hj; omega
    have hsum_eq : ∑ j ∈ Finset.Icc 1 r, q_s ^ (r - j) =
        ∑ m ∈ (Finset.Icc 1 r).image (fun j ↦ r - j), q_s ^ m :=
      (Finset.sum_image fun j₁ hj₁ j₂ hj₂ h ↦ by
        have := Finset.mem_Icc.mp hj₁; have := Finset.mem_Icc.mp hj₂; omega).symm
    rw [hsum_eq]
    refine (Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ by positivity).trans ?_
    have hgeom : (1 - q_s) * ∑ m ∈ Finset.range (r + 1), q_s ^ m ≤ 1 := by
      have h := mul_geom_sum q_s (r + 1)
      have : 0 ≤ q_s ^ (r + 1) := by positivity
      linarith
    rw [hCgeoms_eq, le_div_iff₀ (by linarith)]; linarith
  have hsum_qb : ∑ j ∈ Finset.Icc 1 r, q_b ^ (r - j) ≤ C_geom_b := by
    have himg : (Finset.Icc 1 r).image (fun j ↦ r - j) ⊆ Finset.range (r + 1) := by
      intro m hm; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
      rw [Finset.mem_range]; have := Finset.mem_Icc.mp hj; omega
    have hsum_eq : ∑ j ∈ Finset.Icc 1 r, q_b ^ (r - j) =
        ∑ m ∈ (Finset.Icc 1 r).image (fun j ↦ r - j), q_b ^ m :=
      (Finset.sum_image fun j₁ hj₁ j₂ hj₂ h ↦ by
        have := Finset.mem_Icc.mp hj₁; have := Finset.mem_Icc.mp hj₂; omega).symm
    rw [hsum_eq]
    refine (Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ by positivity).trans ?_
    have hgeom : (1 - q_b) * ∑ m ∈ Finset.range (r + 1), q_b ^ m ≤ 1 := by
      have h := mul_geom_sum q_b (r + 1)
      have : 0 ≤ q_b ^ (r + 1) := by positivity
      linarith
    rw [hCgeomb_eq, le_div_iff₀ (by linarith)]; linarith
  have ha_sum : ∑ j ∈ Finset.Icc 1 r, (2 : ℝ) ^ ((j : ℝ) / p) * P_w r * C_b_max * a 1 ≤
      C_geom_s * (n : ℝ) ^ (1 / p) * P_w r * C_b_max * a 1 := by
    have hsplit_j : ∀ j ∈ Finset.Icc 1 r,
        (2 : ℝ) ^ ((j : ℝ) / p) = (2 : ℝ) ^ ((r : ℝ) / p) * q_s ^ (r - j) := by
      intro j hj
      have hjr := (Finset.mem_Icc.mp hj).2
      rw [hqs_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_add (by norm_num)]
      congr 1; have : ((r - j : ℕ) : ℝ) = (r : ℝ) - (j : ℝ) := Nat.cast_sub hjr
      rw [this]; ring
    have hLHS_eq : ∑ j ∈ Finset.Icc 1 r, (2 : ℝ) ^ ((j : ℝ) / p) * P_w r * C_b_max * a 1 =
        (∑ j ∈ Finset.Icc 1 r, q_s ^ (r - j)) *
          ((2 : ℝ) ^ ((r : ℝ) / p) * P_w r * C_b_max * a 1) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hsplit_j j hj]; ring
    rw [hLHS_eq]
    exact (mul_le_mul hsum_qs (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2r_rpow hPr_nn) hCbmax_nn) ha1_nn)
      (by positivity) hC_geom_s_pos.le).trans_eq (by ring)
  have hs_sum : ∑ j ∈ Finset.Icc 1 r, C_sig_dyad * C_mono * q_b ^ (r - j) * sig_n ≤
      C_sig_dyad * C_mono * C_geom_b * sig_n := by
    have hLHS_eq : ∑ j ∈ Finset.Icc 1 r, C_sig_dyad * C_mono * q_b ^ (r - j) * sig_n =
        C_sig_dyad * C_mono * (∑ j ∈ Finset.Icc 1 r, q_b ^ (r - j)) * sig_n := by
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hLHS_eq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsum_qb (mul_nonneg hCsig_nn hC_mono_pos.le)) hsig_nn
  linarith

private lemma truncLeft_dyadic_iteration {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) {p C_mono : ℝ} (hp2 : 2 < p)
    (hC_mono_pos : 0 < C_mono)
    (hX_mono : ∀ m n : ℕ, 1 ≤ m → m ≤ n → sigma X μ m ≤ C_mono * sigma X μ n) :
    ∃ C_a_tot C_s_tot : ℝ, 0 < C_a_tot ∧ 0 < C_s_tot ∧ ∀ (n : ℕ) (a : ℕ → ℝ),
      1 ≤ n →
      (∀ m : ℕ, 0 ≤ a m) →
      (∀ r m : ℕ, m < 2 ^ (r + 1) → a m ≤ ∑ j ∈ Finset.range (r + 1), a (2 ^ j)) →
      sigma X μ 1 ≤ 2 * a 1 →
      (∀ j : ℕ, 2 ^ j ≤ n →
        let q₁ : ℕ → ℝ := fun m ↦ ((max m 1 : ℕ) : ℝ) ^ (-((1 / 20 : ℝ) / p))
        let w : ℕ → ℝ := fun i ↦
          (1 + p * (2 : ℝ) ^ (p - 2) * rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p)) ^ (1 / p)
        a (2 ^ (j + 1)) ≤
          (2 : ℝ) ^ (1 / p) * w (j + 1) * a (2 ^ j) +
            (2 : ℝ) ^ ((p + 1) / 2) * (3 / 2) * sigma X μ (2 ^ j) +
            2 * (twoDDagger q₁ p (j + 1) : ℝ) * a 1) →
      let q₁ : ℕ → ℝ := fun m ↦ ((max m 1 : ℕ) : ℝ) ^ (-((1 / 20 : ℝ) / p))
      let w : ℕ → ℝ := fun i ↦
        (1 + p * (2 : ℝ) ^ (p - 2) * rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p)) ^ (1 / p)
      let P_w : ℕ → ℝ := fun r ↦ ∏ i ∈ Finset.Icc 1 r, w i
      a n ≤ C_a_tot * (n : ℝ) ^ (1 / p) * P_w (intPart (log2 (n : ℝ))) * a 1 +
        C_s_tot * sigma X μ n := by
  have hp_pos : 0 < p := by linarith
  let ε : ℝ := 1 / 20
  have hε0 : 0 < ε := by norm_num
  let q₁ : ℕ → ℝ := fun m ↦ ((max m 1 : ℕ) : ℝ) ^ (-(ε / p))
  have hq₁_pos : ∀ m : ℕ, 1 ≤ m → 0 < q₁ m := fun _ _ ↦ by dsimp only [q₁]; positivity
  have hq₁_2i : ∀ i : ℕ, q₁ (2 ^ i) = (2 : ℝ) ^ (-((i : ℝ) * ε / p)) := fun i ↦ by
    dsimp only [q₁]; rw [max_eq_left (Nat.one_le_pow i 2 (by norm_num)), Nat.cast_pow,
      Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
  let r_q : ℝ := (2 : ℝ) ^ (-(ε / p))
  have hrq_lt1 : r_q < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr (by positivity))
  have hq₁_rq : ∀ i : ℕ, q₁ (2 ^ i) = r_q ^ i := fun i ↦ by
    rw [hq₁_2i]; dsimp only [r_q]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  let C_geom_q : ℝ := 1 / (1 - r_q)
  have hC_geom_q_pos : 0 < C_geom_q := div_pos zero_lt_one (by linarith)
  let q_s : ℝ := (2 : ℝ) ^ (-(1 / p))
  have hqs_lt1 : q_s < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr (by positivity))
  let C_geom_s : ℝ := 1 / (1 - q_s)
  have hC_geom_s_pos : 0 < C_geom_s := div_pos zero_lt_one (by linarith)
  let w : ℕ → ℝ := fun i ↦
    (1 + p * (2 : ℝ) ^ (p - 2) * rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p)) ^ (1 / p)
  have hw_ge1 : ∀ i : ℕ, 1 ≤ w i := fun i ↦ by
    have hnn : 0 ≤ p * (2 : ℝ) ^ (p - 2) * rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p) := by
      have := rhoCoeff_nonneg X μ (twoDDagger q₁ p i); positivity
    exact Real.one_le_rpow (by linarith) (by positivity)
  let P_w : ℕ → ℝ := fun r ↦ ∏ i ∈ Finset.Icc 1 r, w i
  have hPw_ge1 : ∀ r : ℕ, 1 ≤ P_w r := fun r ↦
    finset_one_le_prod_clt (Finset.Icc 1 r) fun i _ ↦ hw_ge1 i
  have hPw_mono : Monotone P_w := fun r₁ r₂ hr ↦ by
    dsimp only [P_w]; rw [← Finset.prod_sdiff (Finset.Icc_subset_Icc_right hr)]
    exact le_mul_of_one_le_left (Finset.prod_nonneg fun i _ ↦ le_trans zero_le_one (hw_ge1 i))
      (finset_one_le_prod_clt _ fun i _ ↦ hw_ge1 i)
  let δ : ℝ := p - 2
  have hδ0 : 0 < δ := by dsimp only [δ]; linarith
  let ε_w : ℝ := (p - 2) / (4 * p)
  have hεw0 : 0 < ε_w := div_pos (by linarith) (by positivity)
  have hεw1 : ε_w < 1 := by dsimp only [ε_w]; rw [div_lt_one (by positivity)]; linarith
  obtain ⟨c_back, hc_back_pos, hsig_back⟩ := peligrad_backward_dyadic_ineq hX hεw0 hεw1
  have hlim_w : Tendsto w atTop (𝓝 1) := by
    have hgrowth : Tendsto (fun i : ℕ ↦ (2 : ℝ) ^ ((i : ℝ) / p) * q₁ (2 ^ i)) atTop atTop := by
      have hrew : (fun i : ℕ ↦ (2 : ℝ) ^ ((i : ℝ) / p) * q₁ (2 ^ i)) =
          fun i : ℕ ↦ ((2 : ℝ) ^ ((1 - ε) / p)) ^ i := by
        ext i; rw [hq₁_2i, ← Real.rpow_add (by norm_num), ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]; congr 1; ring
      rw [hrew]; exact tendsto_pow_atTop_atTop_of_one_lt
        (Real.one_lt_rpow (by norm_num) (by dsimp only [ε]; positivity))
    have hgap_top : Tendsto (fun i : ℕ ↦ twoDDagger q₁ p i) atTop atTop := by
      rw [tendsto_atTop_atTop]; intro b
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hgrowth.eventually_ge_atTop ((b : ℝ) + 1))
      refine ⟨N, fun i hi ↦ ?_⟩
      have h1 : (b : ℝ) + 1 < (intPart ((2 : ℝ) ^ ((i : ℝ) / p) * q₁ (2 ^ i)) : ℝ) + 1 :=
        (hN i hi).trans_lt (Nat.lt_floor_add_one _)
      have h2 : b < intPart ((2 : ℝ) ^ ((i : ℝ) / p) * q₁ (2 ^ i)) := by
        exact_mod_cast (by linarith :
          (b : ℝ) < (intPart ((2 : ℝ) ^ ((i : ℝ) / p) * q₁ (2 ^ i)) : ℝ))
      exact h2.le
    have hrpow_0 : Tendsto (fun i ↦ rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p)) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) ^ (2 / p) = 0 := Real.zero_rpow (by positivity)
      rw [← h0]
      exact ((Real.continuous_rpow_const (by positivity : 0 ≤ 2 / p)).continuousAt.tendsto.comp
        (hX.rho_tendsto_zero.comp hgap_top))
    have h1 : (1 : ℝ) ^ (1 / p) = 1 := Real.one_rpow _
    have ht := (Real.continuous_rpow_const (by positivity : 0 ≤ 1 / p)).continuousAt.tendsto.comp
      (tendsto_const_nhds (x := (1 : ℝ)).add (hrpow_0.const_mul (p * (2 : ℝ) ^ (p - 2))))
    rw [mul_zero, add_zero, h1] at ht
    simpa [Function.comp_def, w] using ht
  have h2ew_gt1 : 1 < (2 : ℝ) ^ (ε_w / 2) := Real.one_lt_rpow (by norm_num) (by positivity)
  obtain ⟨k_w0, hk_w0⟩ := eventually_atTop.mp
    ((tendsto_order.mp hlim_w).2 ((2 : ℝ) ^ (ε_w / 2)) h2ew_gt1)
  let k_w : ℕ := max k_w0 1
  have hk_w_le : ∀ i : ℕ, k_w ≤ i → w i ≤ (2 : ℝ) ^ (ε_w / 2) := fun i hi ↦
    (hk_w0 i ((le_max_left k_w0 1).trans hi)).le
  let r_eps : ℝ := (2 : ℝ) ^ (-(δ / (4 * p)))
  have hreps_lt1 : r_eps < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr (by positivity))
  have hreps_eq :
      (2 : ℝ) ^ (1 / p) * (2 : ℝ) ^ (ε_w / 2) * (2 : ℝ) ^ ((ε_w - 1) / 2) = r_eps := by
    dsimp only [r_eps, ε_w, δ]
    rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1; field_simp [hp_pos.ne']; ring
  let C_step : ℝ := (2 : ℝ) ^ ((p + 1) / 2) * (3 / 2) * (2 : ℝ) ^ ((ε_w - 1) / 2)
  have hCstep_pos : 0 < C_step := by positivity
  let C_sig_dyad : ℝ := C_step / (1 - r_eps)
  have hCsig_dyad_pos : 0 < C_sig_dyad := div_pos hCstep_pos (by linarith)
  have hCsig_fix : r_eps * C_sig_dyad + C_step = C_sig_dyad := by
    have h1 : 0 < 1 - r_eps := by linarith
    dsimp only [C_sig_dyad]; field_simp [h1.ne']; ring
  let K_0 : ℝ := (2 : ℝ) ^ ((p + 1) / 2) * (3 / 2) * (2 : ℝ) ^ (k_w + 1) + 2
  have hK0_pos : 0 < K_0 := by positivity
  let C_b0 : ℝ := 1 + (k_w : ℝ) * K_0
  let K_back : ℝ := (2 : ℝ) ^ ((p + 1) / 2) * (3 / 2) * (2 * c_back)
  have hKback_pos : 0 < K_back := by positivity
  let C_b_max : ℝ := C_b0 + (K_back + 2) * r_q * C_geom_q
  let q_b : ℝ := (2 : ℝ) ^ ((ε_w - 1) / 2)
  have hqb_lt1 : q_b < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let C_geom_b : ℝ := 1 / (1 - q_b)
  have hC_geom_b_pos : 0 < C_geom_b := div_pos zero_lt_one (by linarith)
  let C_a_tot : ℝ := (1 + C_geom_s) * C_b_max
  let C_s_tot : ℝ := C_sig_dyad * C_mono * C_geom_b
  have hCatot_pos : 0 < C_a_tot := by dsimp only [C_a_tot, C_b_max, C_b0]; positivity
  have hCstot_pos : 0 < C_s_tot := by positivity
  refine ⟨C_a_tot, C_s_tot, hCatot_pos, hCstot_pos,
    fun n a hn ha_nn hsum_dyad_raw hsig1_le_2a1 hstep_raw ↦ ?_⟩
  dsimp only
  let r : ℕ := intPart (log2 (n : ℝ))
  have h2r_le_n : 2 ^ r ≤ n := two_pow_intPart_log2_le hn
  have h1_le_rq : ∀ j : ℕ, 1 ≤ (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * r_q ^ (j + 1) := fun j ↦ by
    dsimp only [r_q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    refine Real.one_le_rpow (by norm_num) ?_
    have h1_ε : 0 ≤ 1 - ε := by dsimp only [ε]; norm_num
    have hexp : (((j + 1 : ℕ) : ℝ) / p) + -(ε / p) * ((j + 1 : ℕ) : ℝ) =
        ((j + 1 : ℕ) : ℝ) * (1 - ε) / p := by ring
    rw [hexp]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) h1_ε) hp_pos.le
  have hstep_a : ∀ j : ℕ, 2 ^ j ≤ n → a (2 ^ (j + 1)) ≤
      (2 : ℝ) ^ (1 / p) * w (j + 1) * a (2 ^ j) +
        (2 : ℝ) ^ ((p + 1) / 2) * (3 / 2) * sigma X μ (2 ^ j) +
        2 * (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * r_q ^ (j + 1) * a 1 := by
    intro j hj_le_n
    have hs : a (2 ^ (j + 1)) ≤ (2 : ℝ) ^ (1 / p) * w (j + 1) * a (2 ^ j) +
        (2 : ℝ) ^ ((p + 1) / 2) * (3 / 2) * sigma X μ (2 ^ j) +
        2 * (twoDDagger q₁ p (j + 1) : ℝ) * a 1 := hstep_raw j hj_le_n
    have hdd_le : (twoDDagger q₁ p (j + 1) : ℝ) ≤
        (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * r_q ^ (j + 1) := by
      rw [twoDDagger_def, intPart_def]
      have hnn : 0 ≤ (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * q₁ (2 ^ (j + 1)) :=
        mul_nonneg (Real.rpow_nonneg (by norm_num) _)
          (hq₁_pos (2 ^ (j + 1)) (Nat.one_le_pow (j + 1) 2 (by norm_num))).le
      have hfl := Nat.floor_le hnn
      rw [← hq₁_rq (j + 1)]; exact hfl
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdd_le (by norm_num : (0 : ℝ) ≤ 2)) (ha_nn 1)
    linarith [hs, h2, show 2 * ((2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * r_q ^ (j + 1)) * a 1 =
      2 * (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * r_q ^ (j + 1) * a 1 by ring]
  have hPw_s : ∀ j : ℕ, P_w (j + 1) = w (j + 1) * P_w j := fun j ↦ by
    dsimp only [P_w]
    rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ j + 1),
      Finset.prod_insert (by simp)]
  have hsig_doubling : ∀ j : ℕ, sigma X μ (2 ^ j) ≤ (2 : ℝ) ^ (j + 1) * a 1 := by
    intro j
    induction j with
    | zero => simpa using hsig1_le_2a1
    | succ j ihj =>
      have hsig_le2 : sigma X μ (2 ^ (j + 1)) ≤ 2 * sigma X μ (2 ^ j) := by
        have h2 := partialSumStd_add_le hX.measurable hX.stationary hX.memLp_two (2 ^ j) (2 ^ j)
        rw [← two_mul, ← pow_succ'] at h2
        simp only [sigma_def]; linarith
      calc
        sigma X μ (2 ^ (j + 1)) ≤ 2 * sigma X μ (2 ^ j) := hsig_le2
        _ ≤ 2 * ((2 : ℝ) ^ (j + 1) * a 1) := mul_le_mul_of_nonneg_left ihj (by norm_num)
        _ = (2 : ℝ) ^ (j + 2) * a 1 := by rw [pow_succ']; ring
  have hPw0 : P_w 0 = 1 := by simp [P_w]
  have hsmall_j : ∀ j : ℕ, j ≤ k_w → 2 ^ j ≤ n →
      a (2 ^ j) ≤ (2 : ℝ) ^ ((j : ℝ) / p) * P_w j * (1 + (j : ℝ) * K_0) * a 1 :=
    fun j hjkw hj_le_n ↦ truncLeft_small_j_bound hp_pos (by positivity : 0 ≤ r_q) hrq_lt1
      rfl (ha_nn 1) hw_ge1 hPw_ge1 hPw0 hPw_s hsig_doubling hstep_a hjkw hj_le_n
  have hG_bound : ∀ d : ℕ, ∑ m ∈ Finset.Icc 1 d, r_q ^ m ≤ r_q * C_geom_q :=
    fun d ↦ geom_Icc_le_clt (by positivity : 0 ≤ r_q) hrq_lt1 rfl d
  have hlarge_d : ∀ d : ℕ, k_w + d ≤ r →
      a (2 ^ (k_w + d)) ≤
        (2 : ℝ) ^ (((k_w + d : ℕ) : ℝ) / p) * P_w (k_w + d) *
          (C_b0 + (K_back + 2) * ∑ m ∈ Finset.Icc 1 d, r_q ^ m) * a 1 +
        C_sig_dyad * C_mono *
          (2 : ℝ) ^ (((r - (k_w + d) : ℕ) : ℝ) * (ε_w - 1) / 2) * sigma X μ n :=
    fun d hdr ↦ truncLeft_large_d_bound hp2 hC_mono_pos hc_back_pos
      (by positivity : 0 ≤ r_q) hrq_lt1 hreps_lt1 hreps_eq rfl hCsig_fix
      hCsig_dyad_pos.le rfl rfl hsig_back hX_mono h2r_le_n (ha_nn 1) hsig1_le_2a1
      hw_ge1 hPw_ge1 hPw_s h1_le_rq hk_w_le hstep_a
      (fun hkr ↦
        hsmall_j k_w (le_refl k_w) ((Nat.pow_le_pow_right (by norm_num) hkr).trans h2r_le_n))
      d hdr
  have hall_j : ∀ j : ℕ, j ≤ r →
      a (2 ^ j) ≤ (2 : ℝ) ^ ((j : ℝ) / p) * P_w r * C_b_max * a 1 +
        C_sig_dyad * C_mono * q_b ^ (r - j) * sigma X μ n :=
    fun j hjr ↦ truncLeft_all_j_bound hC_mono_pos hCsig_dyad_pos.le
      hKback_pos.le hK0_pos.le (by positivity : 0 ≤ r_q) hC_geom_q_pos.le
      rfl rfl rfl (sigma_nonneg X μ n) h2r_le_n (ha_nn 1) hPw_ge1 hPw_mono
      hsmall_j hG_bound hlarge_d hjr
  have hsum_dyad : a n ≤ a (2 ^ 0) + ∑ j ∈ Finset.Icc 1 r, a (2 ^ j) := by
    have h0 := hsum_dyad_raw r n (lt_two_pow_intPart_log2_succ hn)
    have hsplit_range : Finset.range (r + 1) = insert 0 (Finset.Icc 1 r) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have h0_notMem : (0 : ℕ) ∉ Finset.Icc 1 r := by simp
    rw [hsplit_range, Finset.sum_insert h0_notMem] at h0; exact h0
  have hCbmax_nn : 0 ≤ C_b_max := by dsimp only [C_b_max, C_b0]; positivity
  have hsum_terms : ∑ j ∈ Finset.Icc 1 r, a (2 ^ j) ≤
      C_geom_s * (n : ℝ) ^ (1 / p) * P_w r * C_b_max * a 1 +
        C_sig_dyad * C_mono * C_geom_b * sigma X μ n :=
    truncLeft_sum_terms_bound hp_pos hC_mono_pos hCsig_dyad_pos.le
      (by positivity : 0 ≤ q_s) hqs_lt1 (by positivity : 0 ≤ q_b) hqb_lt1
      rfl rfl rfl hCbmax_nn (sigma_nonneg X μ n) h2r_le_n (ha_nn 1)
      (le_trans zero_le_one (hPw_ge1 r)) hall_j
  have ha1_le : a 1 ≤ 1 * (n : ℝ) ^ (1 / p) * P_w r * C_b_max * a 1 := by
    have hn1 : 1 ≤ (n : ℝ) ^ (1 / p) := Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
    have hP1 : 1 ≤ P_w r := hPw_ge1 r
    have hC1 : 1 ≤ C_b_max := by
      have h1 : 0 ≤ (k_w : ℝ) * K_0 := by positivity
      have h2 : 0 ≤ (K_back + 2) * r_q * C_geom_q := by positivity
      dsimp only [C_b_max, C_b0]
      linarith
    have hprod1 : 1 ≤ (n : ℝ) ^ (1 / p) * P_w r * C_b_max :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hn1 hP1) hC1
    have hmul := mul_le_mul_of_nonneg_right hprod1 (ha_nn 1)
    linarith [hmul, show 1 * (n : ℝ) ^ (1 / p) * P_w r * C_b_max * a 1 =
      (n : ℝ) ^ (1 / p) * P_w r * C_b_max * a 1 by ring]
  have ha0_eq : a (2 ^ 0) = a 1 := by simp
  have hrew : 1 * (n : ℝ) ^ (1 / p) * P_w r * C_b_max * a 1 +
      C_geom_s * (n : ℝ) ^ (1 / p) * P_w r * C_b_max * a 1 =
      C_a_tot * (n : ℝ) ^ (1 / p) * P_w r * a 1 := by dsimp only [C_a_tot]; ring
  have hCs_eq : C_sig_dyad * C_mono * C_geom_b = C_s_tot := rfl
  change a n ≤ C_a_tot * (n : ℝ) ^ (1 / p) * P_w r * a 1 + C_s_tot * sigma X μ n
  rw [← hCs_eq]
  linarith [hsum_dyad, hsum_terms, ha1_le, ha0_eq, hrew]

/-- Uniform $(2+\delta)$-th moment bound for partial sums of the left-truncated process
$X_{t,1}$ along a truncation sequence $B_n$ satisfying $\sigma_{m,2}(B_n) \le \frac{1}{2}\sigma_m$
for $1 \le m \le n$ and $\sigma_1 \le 2 \|X_{0,1}(B_n)\|_{2+\delta}$. -/
theorem uniform_truncLeft_rpow_moment {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) {δ : ℝ} (hδ0 : 0 < δ) (hδ_small : δ ≤ 1 / 16)
    {B : ℕ → ℝ} (hB_nonneg : ∀ n : ℕ, 0 ≤ B n)
    (hB_var : ∀ n m : ℕ, 1 ≤ m → m ≤ n →
      sigma (truncProcRight X μ (B n)) μ m ≤ (1 / 2) * sigma X μ m)
    (hB_a1 : ∀ n : ℕ, sigma X μ 1 ≤
      2 * (∫ ω, |truncProcLeft X μ (B n) 0 ω| ^ (2 + δ) ∂μ) ^ (1 / (2 + δ))) :
    ∃ C_mom : ℝ, 0 < C_mom ∧ ∀ n : ℕ, 1 ≤ n →
      ∫ ω, |partialSum (truncProcLeft X μ (B n)) n ω| ^ (2 + δ) ∂μ ≤
        C_mom * ((n : ℝ) * hDelta X μ δ n *
          (∫ ω, |truncProcLeft X μ (B n) 0 ω| ^ (2 + δ) ∂μ) +
          sigma X μ n ^ (2 + δ)) := by
  let p : ℝ := 2 + δ
  have hp2 : 2 < p := by dsimp only [p]; linarith
  have hp4 : p ≤ 4 := by dsimp only [p]; linarith
  have hp_pos : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  obtain ⟨C_mono, hC_mono_pos, hX_mono⟩ := sigma_le_const_mul_sigma_of_le hX
  obtain ⟨C_a_tot, C_s_tot, hCatot_pos, hCstot_pos, hiter⟩ :=
    truncLeft_dyadic_iteration hX hp2 hC_mono_pos hX_mono
  obtain ⟨C_exp, hCexp_ge1, hPw_bound⟩ := truncLeft_Pw_rpow_le X μ hδ0 hδ_small
  let C_mom : ℝ := (2 : ℝ) ^ p * max (C_a_tot ^ p) (C_s_tot ^ p) * C_exp
  have hCmom_pos : 0 < C_mom := by
    have : 0 < C_exp := lt_of_lt_of_le zero_lt_one hCexp_ge1
    dsimp only [C_mom]; positivity
  refine ⟨C_mom, hCmom_pos, fun n hn ↦ ?_⟩
  let Y : ℤ → Ω → ℝ := truncProcLeft X μ (B n)
  have hY_meas : ∀ t : ℤ, Measurable (Y t) := truncProcLeft_measurable hX (B n)
  have hY_stat : IsStationaryIntLaw (μ.map fun ω t ↦ Y t ω) :=
    truncProcLeft_stationary hX (B n)
  have hY_mean : ∫ ω, Y 0 ω ∂μ = 0 := truncProcLeft_mean_zero hX (B n)
  have hY_memp : MemLp (Y 0) (ENNReal.ofReal p) μ :=
    truncProcLeft_memLp hX (hB_nonneg n) (ENNReal.ofReal p)
  have hY_rho : ∀ k : ℕ, rhoCoeff Y μ k ≤ rhoCoeff X μ k := truncProcLeft_rhoCoeff_le μ (B n)
  let a : ℕ → ℝ := fun m ↦ (∫ ω, |partialSum Y m ω| ^ p ∂μ) ^ (1 / p)
  have ha_nn : ∀ m : ℕ, 0 ≤ a m := fun m ↦
    Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
  have ha1_eq_Y0 : a 1 = (∫ ω, |Y 0 ω| ^ p ∂μ) ^ (1 / p) := by
    have hid : IdentDistrib (partialSum Y 1) (Y 0) μ μ := by
      refine ⟨(measurable_shiftedPartialSum hY_meas 0 1).aemeasurable,
        (hY_meas 0).aemeasurable, ?_⟩
      have hp0 : Measurable (fun f : ℤ → ℝ ↦ f 0) := measurable_pi_apply 0
      have hmap0 : (μ.map fun ω t ↦ Y t ω).map (fun f : ℤ → ℝ ↦ f 0) = μ.map (Y 0) := by
        rw [Measure.map_map hp0 (Measurable.of_eval hY_meas)]; rfl
      have hmap1 : ((μ.map fun ω t ↦ Y t ω).map (intCoordShift 1)).map
          (fun f : ℤ → ℝ ↦ f 0) = μ.map (partialSum Y 1) := by
        rw [Measure.map_map hp0 (measurable_intCoordShift 1),
          Measure.map_map (hp0.comp (measurable_intCoordShift 1)) (Measurable.of_eval hY_meas)]
        congr 1; ext ω
        simp only [Function.comp_apply, partialSum_apply, shiftedPartialSum_apply,
          intCoordShift_apply]
        simp [Y]
      rw [← hmap1, ← hmap0, hY_stat.map_intShift 1]
    have hint_id := hid.comp (u := fun x : ℝ ↦ |x| ^ p)
      (continuous_abs.rpow_const fun _ ↦ Or.inr hp_pos.le).measurable
    have heq_int : ∫ ω, |partialSum Y 1 ω| ^ p ∂μ = ∫ ω, |Y 0 ω| ^ p ∂μ := by
      simpa [Function.comp_def] using hint_id.integral_eq
    dsimp only [a]; rw [heq_int]
  have hsig1_le_2a1 : sigma X μ 1 ≤ 2 * a 1 := by
    rw [ha1_eq_Y0]; exact hB_a1 n
  have hstep_a : ∀ j : ℕ, 2 ^ j ≤ n →
      let q₁ : ℕ → ℝ := fun m ↦ ((max m 1 : ℕ) : ℝ) ^ (-((1 / 20 : ℝ) / p))
      let w : ℕ → ℝ := fun i ↦
        (1 + p * (2 : ℝ) ^ (p - 2) * rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p)) ^ (1 / p)
      a (2 ^ (j + 1)) ≤
        (2 : ℝ) ^ (1 / p) * w (j + 1) * a (2 ^ j) +
          (2 : ℝ) ^ ((p + 1) / 2) * (3 / 2) * sigma X μ (2 ^ j) +
          2 * (twoDDagger q₁ p (j + 1) : ℝ) * a 1 := by
    intro j hj_le_n q₁ w
    have hstep := pth_moment_two_mul_step_of_stat hY_meas hY_stat hY_mean hp2 hp4
      hY_memp (2 ^ j) (twoDDagger q₁ p (j + 1))
    rw [← pow_succ'] at hstep
    have hrho_le : rhoCoeff Y μ (twoDDagger q₁ p (j + 1)) ^ (2 / p) ≤
        rhoCoeff X μ (twoDDagger q₁ p (j + 1)) ^ (2 / p) :=
      Real.rpow_le_rpow (rhoCoeff_nonneg Y μ _) (hY_rho _) (by positivity)
    have hbase_le :
        1 + p * (2 : ℝ) ^ (p - 2) * rhoCoeff Y μ (twoDDagger q₁ p (j + 1)) ^ (2 / p) ≤
        1 + p * (2 : ℝ) ^ (p - 2) * rhoCoeff X μ (twoDDagger q₁ p (j + 1)) ^ (2 / p) := by
      gcongr
    have hw_le0 : (1 + p * (2 : ℝ) ^ (p - 2) *
        rhoCoeff Y μ (twoDDagger q₁ p (j + 1)) ^ (2 / p)) ^ (1 / p) ≤ w (j + 1) := by
      dsimp only [w]
      exact Real.rpow_le_rpow
        (by have := rhoCoeff_nonneg Y μ (twoDDagger q₁ p (j + 1)); positivity)
        hbase_le (by positivity)
    have hw_le : (2 : ℝ) ^ (1 / p) *
        (1 + p * (2 : ℝ) ^ (p - 2) * rhoCoeff Y μ (twoDDagger q₁ p (j + 1)) ^ (2 / p)) ^ (1 / p) ≤
        (2 : ℝ) ^ (1 / p) * w (j + 1) :=
      mul_le_mul_of_nonneg_left hw_le0 (by positivity)
    have hsig_j := (truncProcLeft_sigma_bounds hX
      (hB_var n (2 ^ j) (Nat.one_le_pow j 2 (by norm_num)) hj_le_n)).2
    have ht1 := mul_le_mul_of_nonneg_right hw_le (ha_nn (2 ^ j))
    have ht2 : (2 : ℝ) ^ ((p + 1) / 2) * sigma Y μ (2 ^ j) ≤
        (2 : ℝ) ^ ((p + 1) / 2) * (3 / 2) * sigma X μ (2 ^ j) := by
      have h1 := mul_le_mul_of_nonneg_left hsig_j
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((p + 1) / 2))
      exact h1.trans_eq (by ring)
    change a (2 ^ (j + 1)) ≤
      (2 : ℝ) ^ (1 / p) * (1 + p * (2 : ℝ) ^ (p - 2) *
        rhoCoeff Y μ (twoDDagger q₁ p (j + 1)) ^ (2 / p)) ^ (1 / p) * a (2 ^ j) +
      (2 : ℝ) ^ ((p + 1) / 2) * sigma Y μ (2 ^ j) +
      2 * (twoDDagger q₁ p (j + 1) : ℝ) * a 1 at hstep
    change (2 : ℝ) ^ (1 / p) * (1 + p * (2 : ℝ) ^ (p - 2) *
      rhoCoeff Y μ (twoDDagger q₁ p (j + 1)) ^ (2 / p)) ^ (1 / p) * a (2 ^ j) ≤
      (2 : ℝ) ^ (1 / p) * w (j + 1) * a (2 ^ j) at ht1
    linarith [hstep, ht1, ht2]
  have han_le := hiter n a hn ha_nn
    (lpNorm_partialSum_le_sum_dyadic_clt hY_meas hY_stat hp1 hY_memp)
    hsig1_le_2a1 hstep_a
  have hPw_rpow := hPw_bound n hn
  dsimp only [p] at han_le hPw_rpow
  set r : ℕ := intPart (log2 (n : ℝ))
  set q₁ : ℕ → ℝ := fun m ↦ ((max m 1 : ℕ) : ℝ) ^ (-((1 / 20 : ℝ) / p))
  set w : ℕ → ℝ := fun i ↦
    (1 + p * (2 : ℝ) ^ (p - 2) * rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p)) ^ (1 / p)
  set P_w : ℝ := ∏ i ∈ Finset.Icc 1 r, w i
  have hw_ge1 : ∀ i : ℕ, 1 ≤ w i := fun i ↦ by
    have hnn : 0 ≤ p * (2 : ℝ) ^ (p - 2) * rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p) := by
      have := rhoCoeff_nonneg X μ (twoDDagger q₁ p i); positivity
    exact Real.one_le_rpow (by linarith) (by positivity)
  have hPw_ge1 : 1 ≤ P_w := finset_one_le_prod_clt (Finset.Icc 1 r) fun i _ ↦ hw_ge1 i
  have hint_eq : ∫ ω, |partialSum Y n ω| ^ p ∂μ = a n ^ p := by
    dsimp only [a]
    rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  have ha1_rpow : a 1 ^ p = ∫ ω, |Y 0 ω| ^ p ∂μ := by
    rw [ha1_eq_Y0, ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  have hsum_rpow : (C_a_tot * (n : ℝ) ^ (1 / p) * P_w * a 1 + C_s_tot * sigma X μ n) ^ p ≤
      (2 : ℝ) ^ p *
        ((C_a_tot * (n : ℝ) ^ (1 / p) * P_w * a 1) ^ p + (C_s_tot * sigma X μ n) ^ p) := by
    set u : ℝ := C_a_tot * (n : ℝ) ^ (1 / p) * P_w * a 1
    set v : ℝ := C_s_tot * sigma X μ n
    have hu_nn : 0 ≤ u := by
      dsimp only [u]; have := le_trans zero_le_one hPw_ge1; have := ha_nn 1; positivity
    have hv_nn : 0 ≤ v := by dsimp only [v]; have := sigma_nonneg X μ n; positivity
    have hle_max : u + v ≤ 2 * max u v := by linarith [le_max_left u v, le_max_right u v]
    calc
      (u + v) ^ p ≤ (2 * max u v) ^ p := Real.rpow_le_rpow (by positivity) hle_max hp_pos.le
      _ = (2 : ℝ) ^ p * (max u v) ^ p := Real.mul_rpow (by norm_num) (le_max_of_le_left hu_nn)
      _ ≤ (2 : ℝ) ^ p * (u ^ p + v ^ p) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases le_total u v with huv | hvu
        · rw [max_eq_right huv]; linarith [Real.rpow_nonneg hu_nn p]
        · rw [max_eq_left hvu]; linarith [Real.rpow_nonneg hv_nn p]
  have hu_rpow : (C_a_tot * (n : ℝ) ^ (1 / p) * P_w * a 1) ^ p =
      C_a_tot ^ p * (n : ℝ) * P_w ^ p * (∫ ω, |Y 0 ω| ^ p ∂μ) := by
    have hP_nn : 0 ≤ P_w := le_trans zero_le_one hPw_ge1
    have hn_nn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    rw [Real.mul_rpow (by positivity) (ha_nn 1),
      Real.mul_rpow (by positivity) hP_nn,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hn_nn _),
      ← Real.rpow_mul hn_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one, ha1_rpow]
  have hv_rpow : (C_s_tot * sigma X μ n) ^ p = C_s_tot ^ p * sigma X μ n ^ p :=
    Real.mul_rpow (by positivity) (sigma_nonneg X μ n)
  change ∫ ω, |partialSum Y n ω| ^ p ∂μ ≤
    C_mom * ((n : ℝ) * hDelta X μ δ n * (∫ ω, |Y 0 ω| ^ p ∂μ) + sigma X μ n ^ p)
  rw [hint_eq]
  have hstep1 :
      a n ^ p ≤ (C_a_tot * (n : ℝ) ^ (1 / p) * P_w * a 1 + C_s_tot * sigma X μ n) ^ p :=
    Real.rpow_le_rpow (ha_nn n) han_le hp_pos.le
  have hstep2 := hstep1.trans hsum_rpow
  rw [hu_rpow, hv_rpow] at hstep2
  have hP_nn : 0 ≤ P_w := le_trans zero_le_one hPw_ge1
  have hY_nn : 0 ≤ ∫ ω, |Y 0 ω| ^ p ∂μ :=
    integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg (Y 0 ω)) p
  have hsig_nn := sigma_nonneg X μ n
  have hleft : C_a_tot ^ p * (n : ℝ) * P_w ^ p * (∫ ω, |Y 0 ω| ^ p ∂μ) ≤
      max (C_a_tot ^ p) (C_s_tot ^ p) * C_exp * (n : ℝ) * hDelta X μ δ n *
        (∫ ω, |Y 0 ω| ^ p ∂μ) := by
    have h1 : C_a_tot ^ p * (n : ℝ) * P_w ^ p * (∫ ω, |Y 0 ω| ^ p ∂μ) ≤
        max (C_a_tot ^ p) (C_s_tot ^ p) * (n : ℝ) * (C_exp * hDelta X μ δ n) *
          (∫ ω, |Y 0 ω| ^ p ∂μ) := by
      gcongr; exact le_max_left _ _
    linarith [h1, show max (C_a_tot ^ p) (C_s_tot ^ p) * (n : ℝ) * (C_exp * hDelta X μ δ n) *
        (∫ ω, |Y 0 ω| ^ p ∂μ) =
      max (C_a_tot ^ p) (C_s_tot ^ p) * C_exp * (n : ℝ) * hDelta X μ δ n *
        (∫ ω, |Y 0 ω| ^ p ∂μ) by ring]
  have hright : C_s_tot ^ p * sigma X μ n ^ p ≤
      max (C_a_tot ^ p) (C_s_tot ^ p) * C_exp * sigma X μ n ^ p := by
    have h1 : C_s_tot ^ p ≤ max (C_a_tot ^ p) (C_s_tot ^ p) * C_exp := by
      calc
        C_s_tot ^ p ≤ max (C_a_tot ^ p) (C_s_tot ^ p) := le_max_right _ _
        _ = max (C_a_tot ^ p) (C_s_tot ^ p) * 1 := (mul_one _).symm
        _ ≤ max (C_a_tot ^ p) (C_s_tot ^ p) * C_exp :=
          mul_le_mul_of_nonneg_left hCexp_ge1 (by positivity)
    exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hsig_nn p)
  have hstep3 :=
    hstep2.trans (mul_le_mul_of_nonneg_left (add_le_add hleft hright) (by positivity))
  exact hstep3.trans_eq (by dsimp only [C_mom]; ring)

end UniformTruncationMoments

end Papers.arxiv_2609_04638
