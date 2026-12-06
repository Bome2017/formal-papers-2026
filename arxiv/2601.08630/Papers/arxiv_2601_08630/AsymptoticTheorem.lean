module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grégoire Nadin, David Nahmani, Nicolas
   Vauchelet, "Optimal Dirac controls for time-periodic bistable ODEs, application to population
   replacement", arXiv:2601.08630v1, https://arxiv.org/abs/2601.08630. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_08630.AsymptoticMinimizer

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Sequences

/-!
# Full `Theorem OCP_asymptotic`, Unique-Minimizer Convergence, and Period-Shift Erratum

Completes the formalization of Theorem `OCP_asymptotic` (`main_results.tex:239-257`,
`proofs_ocp.tex:231-303`), the unique-minimizer remark (`main_results.tex:259`), and the Erratum 2
disproof (`exists_unbounded_ocp_minimizer_seq`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_08630.theorem_OCP_asymptotic`: existence of `C_S^*` for large `S`,
  convergence `C_S^* → C^*`, attainment of period-normalized `t₀^{S*} ∈ [1/S, 1/S + T]` with
  `p_S^* < p^T_M` on `[0, t₀^{S*})` and `p_S^* = p^T_M` on `[t₀^{S*}, +∞)`, and subsequential
  convergence of normalized optimal release times to a global minimizer of `K · G ∘ p^T_M` on
  `[0, T]`.
* `Papers.arxiv_2601_08630.tendsto_optimalReleaseTime_of_unique_minimizer`: full-sequence
  convergence of normalized optimal release times when the global minimizer on `[0, T]` is unique.
* `Papers.arxiv_2601_08630.exists_unbounded_ocp_minimizer_seq`: Erratum 2 disproof showing
  unnormalized optimal release times `t₀^{S*} + n T` satisfy all defining conditions of `ℐ_S` and
  still diverge to `+∞`.

## Source correspondence

* `main_results.tex`: Theorem `OCP_asymptotic` and unique-minimizer
  remark (`main_results.tex:239-261`).
* `proofs_ocp.tex`: Convergence of the sequence of minimizers
  (`proofs_ocp.tex:231-303`).

## Formalization Notes

* `main_results.tex:256` and `proofs_ocp.tex:231` state that optimal release times `t₀^{S*}` in
  `[1/S, +∞)` are bounded and subsequentially converge; by `T`-periodicity, `t₀^{S*} + n T` also
  minimizes at `C_S^*`, so unnormalized sequences can tend to `+∞`
  (`exists_unbounded_ocp_minimizer_seq`). Normalization to `[1/S, 1/S + T]` restores boundedness
  and convergence (`theorem_OCP_asymptotic`).
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff Interval NNReal

namespace Papers.arxiv_2601_08630

private lemma period_pos_at {f : ℝ → ℝ → ℝ} {T : ℝ} (hf : HasBistableODEHyps f T) : 0 < T :=
  (isTimePeriodic_iff.mp (hasBistableODEHyps_iff.mp hf).2.1).1

private lemma hasDerivWithinAt_antideriv_Icc {h : ℝ → ℝ} {b q : ℝ}
    (hcont : ContinuousOn h (Icc (0 : ℝ) b))
    (hpos : ∀ u ∈ Icc (0 : ℝ) b, 0 < h u) (hq : q ∈ Icc (0 : ℝ) b) :
    HasDerivWithinAt (fun x ↦ ∫ u in (0 : ℝ)..x, (h u)⁻¹) (h q)⁻¹ (Icc (0 : ℝ) b) q := by
  have hinv : ContinuousOn (fun u ↦ (h u)⁻¹) (Icc (0 : ℝ) b) :=
    hcont.inv₀ fun u hu ↦ (hpos u hu).ne'
  have hint : IntervalIntegrable (fun u ↦ (h u)⁻¹) volume 0 q :=
    (hinv.mono (Icc_subset_Icc_right hq.2)).intervalIntegrable_of_Icc hq.1
  have hmeas : StronglyMeasurableAtFilter (fun u ↦ (h u)⁻¹) (𝓝[Icc (0 : ℝ) b] q) volume :=
    hinv.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Icc q
  have : Fact (q ∈ Icc (0 : ℝ) b) := ⟨hq⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right (s := Icc (0 : ℝ) b) hint hmeas
    (hinv q hq)

private lemma isMinOn_of_tendsto_releaseTimes {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ} {T : ℝ}
    {S_n t₀_n : ℕ → ℝ} {φ : ℕ → ℕ} {t₀Inf : ℝ}
    (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T) (hS_tend : Tendsto S_n atTop atTop)
    (ht₀_mem : ∀ᶠ n in atTop, t₀_n n ∈ Icc (1 / S_n n) (1 / S_n n + T))
    (ht₀_eq : ∀ᶠ n in atTop,
      controlSol f g K (singlePulseControl (optimalEffort f g K (S_n n)) (t₀_n n) (1 / S_n n)) 0
        (t₀_n n) = maximalPeriodicSol f T (t₀_n n))
    (hφ_mono : StrictMono φ) (ht_tend : Tendsto (t₀_n ∘ φ) atTop (𝓝 t₀Inf)) :
    t₀Inf ∈ Icc (0 : ℝ) T ∧ IsMinOn (eqObjective f g K T) (Icc (0 : ℝ) T) t₀Inf := by
  have hT := period_pos_at hf
  have h1S_tend : Tendsto (fun n ↦ 1 / S_n n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hS_tend
  have h1S_φ : Tendsto (fun k ↦ 1 / S_n (φ k)) atTop (𝓝 0) :=
    h1S_tend.comp hφ_mono.tendsto_atTop
  have ht₀Inf_ge : 0 ≤ t₀Inf := le_of_tendsto_of_tendsto h1S_φ ht_tend
    ((hφ_mono.tendsto_atTop.eventually ht₀_mem).mono fun _ h ↦ h.1)
  have ht₀Inf_le : t₀Inf ≤ T := le_of_tendsto_of_tendsto ht_tend
    (by simpa only [zero_add] using h1S_φ.add tendsto_const_nhds)
    ((hφ_mono.tendsto_atTop.eventually ht₀_mem).mono fun _ h ↦ h.2)
  have ht₀Inf_mem : t₀Inf ∈ Icc (0 : ℝ) T := ⟨ht₀Inf_ge, ht₀Inf_le⟩
  refine ⟨ht₀Inf_mem, fun t ht ↦ ?_⟩
  set Cstar : ℝ := optimalAsymptoticEffort f g K T
  have hCstar_pos : 0 < Cstar := optimalAsymptoticEffort_pos hf hg hK
  have hCstar_le_t : Cstar ≤ eqObjective f g K T t :=
    optimalAsymptoticEffort_le hf hg hK ht.1
  suffices hG_eq : controlAntideriv g (maximalPeriodicSol f T t₀Inf) = Cstar / K t₀Inf by
    have hKt₀_pos : 0 < K t₀Inf := hK.pos_of_nonneg ht₀Inf_mem.1
    have heq_t₀ : eqObjective f g K T t₀Inf = Cstar := by
      rw [eqObjective_apply, hG_eq]; field_simp [hKt₀_pos.ne']
    change eqObjective f g K T t₀Inf ≤ eqObjective f g K T t
    rw [heq_t₀]
    exact hCstar_le_t
  obtain ⟨Mmax, hMmax_lt, hMmax⟩ := exists_maximalPeriodicSol_le_lt_one hf
  have hMmax_pos : 0 < Mmax :=
    ((maximalPeriodicSol_spec hf).2.1 0 le_rfl).1.trans_le (hMmax 0 le_rfl)
  have hMmax_Ico : Mmax ∈ Ico (0 : ℝ) 1 := ⟨hMmax_pos.le, hMmax_lt⟩
  have hgM_pos : 0 < g Mmax := hg.pos_of_mem_Ico hMmax_Ico
  set pCut : ℝ := (Mmax + 1) / 2
  have hpCut_gt : Mmax < pCut := by dsimp only [pCut]; linarith
  have hpCut_lt : pCut < 1 := by dsimp only [pCut]; linarith
  have hpCut_Ico : pCut ∈ Ico (0 : ℝ) 1 := ⟨hMmax_pos.le.trans hpCut_gt.le, hpCut_lt⟩
  have hgpCut_pos : 0 < g pCut := hg.pos_of_mem_Ico hpCut_Ico
  obtain ⟨M₁, hM₁_pos, hM₁⟩ := hf.exists_partialP_abs_le
  obtain ⟨Kmax, hKmax_pos, hKmax⟩ := hK.exists_max
  let Mf : ℝ := M₁ * Kmax
  have hMf_pos : 0 < Mf := mul_pos hM₁_pos hKmax_pos
  have hf_bound_M₁ : ∀ s q, 0 ≤ s → q ∈ Icc (0 : ℝ) 1 → |f s q| ≤ M₁ * q := by
    intro s q hs_nn hq
    rcases eq_or_lt_of_le hq.1 with rfl | hq_pos
    · rw [(hasZeroBoundary_iff.mp (hasBistableODEHyps_iff.mp hf).2.2.1 s hs_nn).1,
        abs_zero, mul_zero]
    have hslice := (hasSpatialC2Regularity_iff.mp (hasBistableODEHyps_iff.mp hf).1).2.1 s hs_nn
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (f s) hq_pos
      (hslice.continuousOn.mono (Icc_subset_Icc_right hq.2))
      ((hslice.differentiableOn (by norm_num)).mono
        ((Ioo_subset_Icc_self).trans (Icc_subset_Icc_right hq.2)))
    have hcIcc : c ∈ Icc (0 : ℝ) 1 := ⟨hc.1.le, hc.2.le.trans hq.2⟩
    have hder : deriv (f s) c = partialP f s c := by
      rw [partialP_def]
      have hda := (((hslice.contDiffWithinAt hcIcc).differentiableWithinAt
        (by simp)).differentiableAt (Icc_mem_nhds hc.1 (hc.2.trans_le hq.2))).hasDerivAt
      exact (hda.hasDerivWithinAt (s := Icc 0 1)).derivWithin
        (uniqueDiffOn_Icc_zero_one c hcIcc) |>.symm
    rw [(hasZeroBoundary_iff.mp (hasBistableODEHyps_iff.mp hf).2.2.1 s hs_nn).1,
      sub_zero, sub_zero, hder] at hslope
    have hfeq : f s q = partialP f s c * q := ((eq_div_iff hq_pos.ne').mp hslope).symm
    rw [hfeq, abs_mul, abs_of_pos hq_pos]
    exact mul_le_mul_of_nonneg_right (hM₁ s hs_nn c hcIcc) hq_pos.le
  have hf_bound : ∀ s q, 0 ≤ s → q ∈ Icc (0 : ℝ) 1 → |f s q| * K s ≤ Mf * q :=
    fun s q hs_nn hq ↦
      calc |f s q| * K s ≤ (M₁ * q) * Kmax :=
            mul_le_mul (hf_bound_M₁ s q hs_nn hq) (hKmax s hs_nn)
              (hK.pos_of_nonneg hs_nn).le (mul_nonneg hM₁_pos.le hq.1)
        _ = Mf * q := by dsimp only [Mf]; ring
  have hS_phi : Tendsto (S_n ∘ φ) atTop atTop := hS_tend.comp hφ_mono.tendsto_atTop
  have hC_tend : Tendsto (fun k ↦ optimalEffort f g K (S_n (φ k))) atTop (𝓝 Cstar) :=
    (tendsto_optimalEffort hf hg hK).comp hS_phi
  have hKinv_cont : ContinuousOn (fun s ↦ (K s)⁻¹) (Icc (0 : ℝ) (T + 1)) :=
    ((hasCarryingCapacityHyp_iff.mp hK).2.1.mono Icc_subset_Ici_self).inv₀
      fun s hs ↦ (hK.pos_of_nonneg hs.1).ne'
  have havg_tend : Tendsto (fun k ↦ S_n (φ k) *
      ∫ s in (t₀_n (φ k) - 1 / S_n (φ k))..(t₀_n (φ k)), (K s)⁻¹) atTop (𝓝 (K t₀Inf)⁻¹) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δK, hδK_pos, hδK⟩ := Metric.continuousOn_iff.mp hKinv_cont t₀Inf
      ⟨ht₀Inf_mem.1, by linarith [ht₀Inf_mem.2]⟩ (ε / 2) (half_pos hε)
    have hev1 : ∀ᶠ k in atTop, dist (t₀_n (φ k)) t₀Inf < δK / 2 :=
      eventually_atTop.mpr ((Metric.tendsto_atTop.mp ht_tend) (δK / 2) (half_pos hδK_pos))
    have hev2 : ∀ᶠ k in atTop, max 1 (2 / δK + 1) ≤ S_n (φ k) :=
      (tendsto_atTop.mp hS_phi) (max 1 (2 / δK + 1))
    have hev_mem := hφ_mono.tendsto_atTop.eventually ht₀_mem
    rw [← eventually_atTop]
    filter_upwards [hev1, hev2, hev_mem] with k hk1 hk2 hkm
    have hS1 : 1 ≤ S_n (φ k) := (le_max_left _ _).trans hk2
    have hSk_pos : 0 < S_n (φ k) := lt_of_lt_of_le zero_lt_one hS1
    have h1S_lt : 1 / S_n (φ k) < δK / 2 := by
      have h1 : 2 / δK < S_n (φ k) := lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans hk2)
      exact (div_lt_iff₀ hSk_pos).mpr
        (by linarith [(div_lt_iff₀ hδK_pos).mp h1])
    have h1S_le1 : 1 / S_n (φ k) ≤ 1 := div_le_one_of_le₀ hS1 hSk_pos.le
    have ha_le : t₀_n (φ k) - 1 / S_n (φ k) ≤ t₀_n (φ k) :=
      sub_le_self _ (one_div_pos.mpr hSk_pos).le
    have hsub_win : Icc (t₀_n (φ k) - 1 / S_n (φ k)) (t₀_n (φ k)) ⊆ Icc (0 : ℝ) (T + 1) :=
      Icc_subset_Icc (sub_nonneg.mpr hkm.1) (by linarith [hkm.2])
    have hi1 : IntervalIntegrable (fun s ↦ (K s)⁻¹) volume
        (t₀_n (φ k) - 1 / S_n (φ k)) (t₀_n (φ k)) :=
      (hKinv_cont.mono hsub_win).intervalIntegrable_of_Icc ha_le
    have h_int_const : S_n (φ k) *
        ∫ _ in (t₀_n (φ k) - 1 / S_n (φ k))..(t₀_n (φ k)), (K t₀Inf)⁻¹ = (K t₀Inf)⁻¹ := by
      rw [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul, one_div]
      field_simp [hSk_pos.ne']
    have h_diff_int : S_n (φ k) * (∫ s in (t₀_n (φ k) - 1 / S_n (φ k))..(t₀_n (φ k)),
        ((K s)⁻¹ - (K t₀Inf)⁻¹)) =
        S_n (φ k) * (∫ s in (t₀_n (φ k) - 1 / S_n (φ k))..(t₀_n (φ k)), (K s)⁻¹) -
          (K t₀Inf)⁻¹ := by
      rw [intervalIntegral.integral_sub hi1 (intervalIntegrable_const (μ := volume)),
        mul_sub, h_int_const]
    have hpt_K : ∀ s ∈ uIoc (t₀_n (φ k) - 1 / S_n (φ k)) (t₀_n (φ k)),
        ‖(K s)⁻¹ - (K t₀Inf)⁻¹‖ ≤ ε / 2 := fun s hs ↦ by
      rw [uIoc_of_le ha_le] at hs
      have hsIcc : s ∈ Icc (0 : ℝ) (T + 1) := hsub_win ⟨hs.1.le, hs.2⟩
      have hdist_s : dist s t₀Inf < δK := by
        rw [Real.dist_eq] at hk1 ⊢
        have h1 : |s - t₀_n (φ k)| ≤ 1 / S_n (φ k) := by
          rw [abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub]
          linarith [hs.1]
        have htri : |s - t₀Inf| ≤ |s - t₀_n (φ k)| + |t₀_n (φ k) - t₀Inf| := by
          simpa only [sub_add_sub_cancel] using
            abs_add_le (s - t₀_n (φ k)) (t₀_n (φ k) - t₀Inf)
        linarith
      have hbd := hδK s hsIcc hdist_s
      rw [Real.dist_eq, ← Real.norm_eq_abs] at hbd
      exact hbd.le
    have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const hpt_K
    rw [Real.norm_eq_abs, sub_sub_cancel, abs_of_pos (one_div_pos.mpr hSk_pos)] at hint_bd
    rw [Real.dist_eq, ← h_diff_int, abs_mul, abs_of_pos hSk_pos]
    calc S_n (φ k) * |∫ s in (t₀_n (φ k) - 1 / S_n (φ k))..(t₀_n (φ k)),
            ((K s)⁻¹ - (K t₀Inf)⁻¹)|
        ≤ S_n (φ k) * (ε / 2 * (1 / S_n (φ k))) := mul_le_mul_of_nonneg_left hint_bd hSk_pos.le
      _ = ε / 2 := by field_simp [hSk_pos.ne']
      _ < ε := half_lt_self hε
  have hK_int_tend : Tendsto (fun k ↦ optimalEffort f g K (S_n (φ k)) * (S_n (φ k) *
      ∫ s in (t₀_n (φ k) - 1 / S_n (φ k))..(t₀_n (φ k)), (K s)⁻¹)) atTop
      (𝓝 (Cstar / K t₀Inf)) := by
    simpa only [div_eq_mul_inv] using hC_tend.mul havg_tend
  have hG_comp_tend : Tendsto (fun k ↦ controlAntideriv g (maximalPeriodicSol f T (t₀_n (φ k))))
      atTop (𝓝 (controlAntideriv g (maximalPeriodicSol f T t₀Inf))) := by
    have hM_t' : Tendsto (fun k ↦ maximalPeriodicSol f T (t₀_n (φ k))) atTop
        (𝓝 (maximalPeriodicSol f T t₀Inf)) := by
      have hev_nonneg : ∀ᶠ k in atTop, 0 ≤ t₀_n (φ k) := by
        filter_upwards [hφ_mono.tendsto_atTop.eventually ht₀_mem,
          (tendsto_atTop.mp hS_phi) 1] with k hk hS1
        have hS1' : 1 ≤ S_n (φ k) := hS1
        linarith [hk.1, (one_div_pos.mpr (lt_of_lt_of_le zero_lt_one hS1')).le]
      exact ((maximalPeriodicSol_continuousOn hf) t₀Inf ht₀Inf_mem.1).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_tend hev_nonneg)
    refine (hg.continuousOn_controlAntideriv _ (Ioo_subset_Ico_self
      ((maximalPeriodicSol_spec hf).2.1 t₀Inf ht₀Inf_mem.1))).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hM_t' ?_)
    filter_upwards [hφ_mono.tendsto_atTop.eventually ht₀_mem,
      (tendsto_atTop.mp hS_phi) 1] with k hk hS1
    have hS1' : 1 ≤ S_n (φ k) := hS1
    have ht_nn : 0 ≤ t₀_n (φ k) := by
      linarith [hk.1, (one_div_pos.mpr (lt_of_lt_of_le zero_lt_one hS1')).le]
    exact Ioo_subset_Ico_self ((maximalPeriodicSol_spec hf).2.1 _ ht_nn)
  set a_seq : ℕ → ℝ := fun k ↦ Mf / (optimalEffort f g K (S_n (φ k)) * S_n (φ k))
  have ha_tend : Tendsto a_seq atTop (𝓝 0) := by
    have hden : Tendsto (fun k ↦ optimalEffort f g K (S_n (φ k)) * S_n (φ k)) atTop atTop :=
      Filter.Tendsto.pos_mul_atTop hCstar_pos hC_tend hS_phi
    exact tendsto_const_nhds.div_atTop hden
  let errBound : ℕ → ℝ := fun k ↦ 2 * a_seq k * Mmax / (g Mmax) ^ 2
  have herr_tend : Tendsto errBound atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul, zero_div] using
      ((ha_tend.const_mul 2).mul_const Mmax).div_const ((g Mmax) ^ 2)
  have hCS_half : ∀ᶠ k in atTop, Cstar / 2 ≤ optimalEffort f g K (S_n (φ k)) :=
    hC_tend.eventually (Ici_mem_nhds (by linarith : Cstar / 2 < Cstar))
  have ha_small : ∀ᶠ k in atTop, a_seq k * Mmax ≤ g Mmax / 2 :=
    (ha_tend.mul_const Mmax).eventually
      (Iic_mem_nhds (by simpa only [zero_mul] using half_pos hgM_pos))
  have hS_cut : ∀ᶠ k in atTop,
      2 * M₁ * Kmax / (Cstar * g pCut) + 1 ≤ S_n (φ k) :=
    (tendsto_atTop.mp hS_phi) _
  have hsand : ∀ᶠ k in atTop,
      controlAntideriv g (maximalPeriodicSol f T (t₀_n (φ k))) - errBound k ≤
        optimalEffort f g K (S_n (φ k)) * (S_n (φ k) *
          ∫ s in (t₀_n (φ k) - 1 / S_n (φ k))..(t₀_n (φ k)), (K s)⁻¹) ∧
      optimalEffort f g K (S_n (φ k)) * (S_n (φ k) *
          ∫ s in (t₀_n (φ k) - 1 / S_n (φ k))..(t₀_n (φ k)), (K s)⁻¹) ≤
        controlAntideriv g (maximalPeriodicSol f T (t₀_n (φ k))) + errBound k := by
    filter_upwards [hφ_mono.tendsto_atTop.eventually ht₀_mem,
      hφ_mono.tendsto_atTop.eventually ht₀_eq, (tendsto_atTop.mp hS_phi) 1,
      hCS_half, ha_small, hS_cut] with k hkm hk_eq hS1 hCk_half hak_sm hSk_cut
    set S := S_n (φ k)
    set t₀ := t₀_n (φ k)
    set C_k := optimalEffort f g K S
    set p := controlSol f g K (singlePulseControl C_k t₀ (1 / S)) 0
    have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS1
    have hC_pos : 0 < C_k := lt_of_lt_of_le (half_pos hCstar_pos) hCk_half
    have h1S_le : 1 / S ≤ t₀ := hkm.1
    have ha_nn : 0 ≤ a_seq k := div_nonneg hMf_pos.le (mul_pos hC_pos hS_pos).le
    have hp_0 : p (t₀ - 1 / S) = 0 :=
      controlSol_singlePulse_zero_pre hf hg hK hC_pos.le hS_pos h1S_le (t₀ - 1 / S)
        ⟨sub_nonneg.mpr h1S_le, le_rfl⟩
    have hp_deriv := controlSol_singlePulse_hasDerivWithinAt hf hg hK hC_pos.le hS_pos h1S_le
    have hp_cont : ContinuousOn p (Icc (t₀ - 1 / S) t₀) := fun s hs ↦
      (hp_deriv s hs).continuousWithinAt
    have hp_mem := controlSol_mem_Ico (u := singlePulseControl C_k t₀ (1 / S)) hf hg hK
      ⟨le_rfl, zero_lt_one⟩ (fun _ _ ↦ integrableOn_singlePulseControl)
      (ae_nonneg_singlePulseControl hC_pos.le (one_div_pos.mpr hS_pos))
    have ht₀_nn : 0 ≤ t₀ := (one_div_pos.mpr hS_pos).le.trans h1S_le
    have hp_t₀_le : p t₀ ≤ Mmax := hk_eq.symm ▸ hMmax t₀ ht₀_nn
    have hS_big : M₁ < (C_k * S / Kmax) * g pCut := by
      have h1 : 2 * M₁ * Kmax / (Cstar * g pCut) < S := lt_of_lt_of_le (lt_add_one _) hSk_cut
      have h2 := (div_lt_iff₀ (mul_pos hCstar_pos hgpCut_pos)).mp h1
      have h3 : (Cstar / 2) * g pCut * S ≤ C_k * g pCut * S := by
        gcongr
      have h4 : M₁ * Kmax < C_k * g pCut * S := by linarith
      have h5 : M₁ * Kmax < C_k * S * g pCut := by
        calc M₁ * Kmax < C_k * g pCut * S := h4
          _ = C_k * S * g pCut := by ring
      rw [show (C_k * S / Kmax) * g pCut = C_k * S * g pCut / Kmax by ring]
      exact (lt_div_iff₀ hKmax_pos).mpr h5
    have hderiv_pos_of_le : ∀ s ∈ Icc (t₀ - 1 / S) t₀, p s ≤ pCut →
        0 < f s (p s) + (C_k * S / K s) * g (p s) := fun s hs hps ↦ by
      have hs0 : 0 ≤ s := (sub_nonneg.mpr h1S_le).trans hs.1
      have hps_Ico : p s ∈ Ico (0 : ℝ) 1 := hp_mem s hs0
      have hps_Icc : p s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hps_Ico
      have hf_lb : -M₁ ≤ f s (p s) := by
        have h1 := (abs_le.mp (hf_bound_M₁ s (p s) hs0 hps_Icc)).1
        have h2 : M₁ * p s ≤ M₁ * 1 := mul_le_mul_of_nonneg_left hps_Icc.2 hM₁_pos.le
        linarith
      have hg_lb : g pCut ≤ g (p s) :=
        (hasControlWeightHyp_iff.mp hg).2.1.antitoneOn hps_Icc (Ico_subset_Icc_self hpCut_Ico) hps
      have hK_le : K s ≤ Kmax := hKmax s hs0
      have hcs_lb : (C_k * S / Kmax) * g pCut ≤ (C_k * S / K s) * g (p s) := by
        calc (C_k * S / Kmax) * g pCut ≤ (C_k * S / K s) * g pCut :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_left (by positivity) (hK.pos_of_nonneg hs0) hK_le)
                hgpCut_pos.le
          _ ≤ (C_k * S / K s) * g (p s) :=
              mul_le_mul_of_nonneg_left hg_lb
                (div_nonneg (mul_pos hC_pos hS_pos).le (hK.pos_of_nonneg hs0).le)
      linarith
    have hp_lt_pCut : ∀ s ∈ Icc (t₀ - 1 / S) t₀, p s < pCut := by
      by_contra hnot
      push Not at hnot
      let B : Set ℝ := {s ∈ Icc (t₀ - 1 / S) t₀ | pCut ≤ p s}
      have hB_ne : B.Nonempty := hnot
      have hB_closed : IsClosed B := by
        rw [show B = Icc (t₀ - 1 / S) t₀ ∩ p ⁻¹' Ici pCut by ext s; simp [B] ]
        exact hp_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      set s_star : ℝ := sSup B
      have hs_star_mem : s_star ∈ B :=
        hB_closed.csSup_mem hB_ne ⟨t₀, fun _ (h : _ ∈ B) ↦ h.1.2⟩
      have hs_star_lt : s_star < t₀ := lt_of_le_of_ne hs_star_mem.1.2 fun h ↦ by
        have := hs_star_mem.2; rw [h] at this; linarith
      have hp_le_after : ∀ r ∈ Icc s_star t₀, p r ≤ pCut := fun r hr ↦ by
        rcases eq_or_lt_of_le hr.1 with rfl | hgt
        · have hsub : 𝓝[>] s_star ≤ 𝓝[Icc (t₀ - 1 / S) t₀] s_star := nhdsWithin_le_of_mem (by
            filter_upwards [Ioo_mem_nhdsGT hs_star_lt] with s hs
            exact ⟨hs_star_mem.1.1.trans hs.1.le, hs.2.le⟩)
          exact le_of_tendsto ((hp_cont s_star hs_star_mem.1).mono_left hsub) (by
            filter_upwards [Ioo_mem_nhdsGT hs_star_lt] with s hs
            by_contra hgt_s
            push Not at hgt_s
            have hs_mem : s ∈ B := ⟨⟨hs_star_mem.1.1.trans hs.1.le, hs.2.le⟩, hgt_s.le⟩
            exact (le_csSup ⟨t₀, fun _ (h : _ ∈ B) ↦ h.1.2⟩ hs_mem).not_gt hs.1)
        · by_contra hgt_r
          push Not at hgt_r
          have hr_mem : r ∈ B := ⟨⟨hs_star_mem.1.1.trans hgt.le, hr.2⟩, hgt_r.le⟩
          exact (le_csSup ⟨t₀, fun _ (h : _ ∈ B) ↦ h.1.2⟩ hr_mem).not_gt hgt
      have hp_s_star_eq : p s_star = pCut :=
        le_antisymm (hp_le_after s_star ⟨le_rfl, hs_star_lt.le⟩) hs_star_mem.2
      have hd_pos : 0 < f s_star (p s_star) + (C_k * S / K s_star) * g (p s_star) :=
        hderiv_pos_of_le s_star hs_star_mem.1 hp_s_star_eq.le
      have hslope_le : ∀ᶠ r in 𝓝[>] s_star, slope p s_star r ≤ 0 := by
        filter_upwards [Ioo_mem_nhdsGT hs_star_lt] with r hr
        have hr_le : p r ≤ pCut := hp_le_after r ⟨hr.1.le, hr.2.le⟩
        rw [slope_def_field, hp_s_star_eq]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hr.1])
      have hslope_tend : Tendsto (slope p s_star) (𝓝[>] s_star)
          (𝓝 (f s_star (p s_star) + (C_k * S / K s_star) * g (p s_star))) := by
        have hsub : 𝓝[>] s_star ≤ 𝓝[Icc (t₀ - 1 / S) t₀ \ {s_star}] s_star := by
          refine nhdsWithin_le_of_mem ?_
          filter_upwards [Ioo_mem_nhdsGT hs_star_lt] with r hr
          exact ⟨⟨hs_star_mem.1.1.trans hr.1.le, hr.2.le⟩, hr.1.ne'⟩
        exact (hasDerivWithinAt_iff_tendsto_slope.mp (hp_deriv s_star hs_star_mem.1)).mono_left
          hsub
      have hd_le0 := le_of_tendsto hslope_tend hslope_le
      linarith
    have hp_mono : StrictMonoOn p (Icc (t₀ - 1 / S) t₀) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hp_cont fun s hs ↦ ?_
      rw [interior_Icc] at hs
      have hd_at := (hp_deriv s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
      rw [hd_at.deriv]
      exact hderiv_pos_of_le s (Ioo_subset_Icc_self hs) (hp_lt_pCut s (Ioo_subset_Icc_self hs)).le
    have hwin_le : t₀ - 1 / S ≤ t₀ := sub_le_self _ (one_div_pos.mpr hS_pos).le
    have hp_in_Mmax : ∀ s ∈ Icc (t₀ - 1 / S) t₀, p s ∈ Icc (0 : ℝ) Mmax := fun s hs ↦
      ⟨hp_0 ▸ hp_mono.monotoneOn ⟨le_rfl, hwin_le⟩ hs hs.1,
       (hp_mono.monotoneOn hs ⟨hwin_le, le_rfl⟩ hs.2).trans hp_t₀_le⟩
    let ug : ℝ → ℝ := fun u ↦ g u + a_seq k * u
    let og : ℝ → ℝ := fun u ↦ g u - a_seq k * u
    have hug_cont : ContinuousOn ug (Icc (0 : ℝ) Mmax) :=
      (hg.continuousOn.mono (Icc_subset_Icc_right hMmax_lt.le)).add
        (continuousOn_const.mul continuousOn_id)
    have hog_cont : ContinuousOn og (Icc (0 : ℝ) Mmax) :=
      (hg.continuousOn.mono (Icc_subset_Icc_right hMmax_lt.le)).sub
        (continuousOn_const.mul continuousOn_id)
    have hug_pos : ∀ u ∈ Icc (0 : ℝ) Mmax, g Mmax / 2 ≤ ug u := fun u hu ↦ by
      have hgu : g Mmax ≤ g u :=
        (hasControlWeightHyp_iff.mp hg).2.1.antitoneOn
          (Icc_subset_Icc_right hMmax_lt.le hu) (Ico_subset_Icc_self hMmax_Ico) hu.2
      have hnn : 0 ≤ a_seq k * u := mul_nonneg ha_nn hu.1
      dsimp only [ug]; linarith
    have hog_pos : ∀ u ∈ Icc (0 : ℝ) Mmax, g Mmax / 2 ≤ og u := fun u hu ↦ by
      have hgu : g Mmax ≤ g u :=
        (hasControlWeightHyp_iff.mp hg).2.1.antitoneOn
          (Icc_subset_Icc_right hMmax_lt.le hu) (Ico_subset_Icc_self hMmax_Ico) hu.2
      have h1 : a_seq k * u ≤ a_seq k * Mmax := mul_le_mul_of_nonneg_left hu.2 ha_nn
      dsimp only [og]; linarith
    let uG : ℝ → ℝ := fun q ↦ ∫ u in (0 : ℝ)..q, (ug u)⁻¹
    let oG : ℝ → ℝ := fun q ↦ ∫ u in (0 : ℝ)..q, (og u)⁻¹
    have huG_deriv : ∀ s ∈ Icc (t₀ - 1 / S) t₀,
        HasDerivWithinAt (uG ∘ p) ((ug (p s))⁻¹ * (f s (p s) + (C_k * S / K s) * g (p s)))
          (Icc (t₀ - 1 / S) t₀) s := fun s hs ↦
      (hasDerivWithinAt_antideriv_Icc hug_cont
        (fun u hu ↦ (half_pos hgM_pos).trans_le (hug_pos u hu)) (hp_in_Mmax s hs)).comp s
        (hp_deriv s hs) (fun r hr ↦ hp_in_Mmax r hr)
    have hoG_deriv : ∀ s ∈ Icc (t₀ - 1 / S) t₀,
        HasDerivWithinAt (oG ∘ p) ((og (p s))⁻¹ * (f s (p s) + (C_k * S / K s) * g (p s)))
          (Icc (t₀ - 1 / S) t₀) s := fun s hs ↦
      (hasDerivWithinAt_antideriv_Icc hog_cont
        (fun u hu ↦ (half_pos hgM_pos).trans_le (hog_pos u hu)) (hp_in_Mmax s hs)).comp s
        (hp_deriv s hs) (fun r hr ↦ hp_in_Mmax r hr)
    have ha_le_win : t₀ - 1 / S ≤ t₀ := sub_le_self _ (one_div_pos.mpr hS_pos).le
    have hp_cont_f : ContinuousOn (fun s ↦ f s (p s) + (C_k * S / K s) * g (p s))
        (Icc (t₀ - 1 / S) t₀) := by
      have hcont_f := (hasSpatialC2Regularity_iff.mp (hasBistableODEHyps_iff.mp hf).1).1
      have hcont_K := (hasCarryingCapacityHyp_iff.mp hK).2.1
      have hsub0 : Icc (t₀ - 1 / S) t₀ ⊆ Ici (0 : ℝ) :=
        fun _ hs ↦ (sub_nonneg.mpr h1S_le).trans hs.1
      exact (hcont_f.comp (continuousOn_id.prodMk hp_cont)
        fun s hs ↦ ⟨hsub0 hs, Icc_subset_Icc_right hMmax_lt.le (hp_in_Mmax s hs)⟩).add
        ((continuousOn_const.div (hcont_K.mono hsub0)
          fun s hs ↦ (hK.pos_of_nonneg (hsub0 hs)).ne').mul
          (hg.continuousOn.comp hp_cont
            fun s hs ↦ Icc_subset_Icc_right hMmax_lt.le (hp_in_Mmax s hs)))
    have huG_rhs_c : ContinuousOn
        (fun s ↦ (ug (p s))⁻¹ * (f s (p s) + (C_k * S / K s) * g (p s)))
        (Icc (t₀ - 1 / S) t₀) :=
      ((hug_cont.inv₀ fun u hu ↦ ((half_pos hgM_pos).trans_le (hug_pos u hu)).ne').comp
        hp_cont fun s hs ↦ hp_in_Mmax s hs).mul hp_cont_f
    have hoG_rhs_c : ContinuousOn
        (fun s ↦ (og (p s))⁻¹ * (f s (p s) + (C_k * S / K s) * g (p s)))
        (Icc (t₀ - 1 / S) t₀) :=
      ((hog_cont.inv₀ fun u hu ↦ ((half_pos hgM_pos).trans_le (hog_pos u hu)).ne').comp
        hp_cont fun s hs ↦ hp_in_Mmax s hs).mul hp_cont_f
    have hsub0' : Icc (t₀ - 1 / S) t₀ ⊆ Ici (0 : ℝ) :=
      fun _ hs ↦ (sub_nonneg.mpr h1S_le).trans hs.1
    have hKinv_win_c : ContinuousOn (fun s ↦ C_k * S * (K s)⁻¹) (Icc (t₀ - 1 / S) t₀) :=
      continuousOn_const.mul (((hasCarryingCapacityHyp_iff.mp hK).2.1.mono hsub0').inv₀
        fun s hs ↦ (hK.pos_of_nonneg (hsub0' hs)).ne')
    have hftc_u := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha_le_win
      (fun s hs ↦ (huG_deriv s hs).continuousWithinAt)
      (fun s hs ↦ (huG_deriv s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
      (huG_rhs_c.intervalIntegrable_of_Icc ha_le_win)
    have hftc_o := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha_le_win
      (fun s hs ↦ (hoG_deriv s hs).continuousWithinAt)
      (fun s hs ↦ (hoG_deriv s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
      (hoG_rhs_c.intervalIntegrable_of_Icc ha_le_win)
    have hpt_sand : ∀ s ∈ Icc (t₀ - 1 / S) t₀,
        (ug (p s))⁻¹ * (f s (p s) + (C_k * S / K s) * g (p s)) ≤ C_k * S * (K s)⁻¹ ∧
        C_k * S * (K s)⁻¹ ≤
          (og (p s))⁻¹ * (f s (p s) + (C_k * S / K s) * g (p s)) := fun s hs ↦ by
      have hs0 : 0 ≤ s := (sub_nonneg.mpr h1S_le).trans hs.1
      have hps := hp_in_Mmax s hs
      have hps_Icc : p s ∈ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hMmax_lt.le hps
      have hKs_pos : 0 < K s := hK.pos_of_nonneg hs0
      have hfK_abs : |f s (p s) * K s| ≤ Mf * p s := by
        rw [abs_mul, abs_of_pos hKs_pos]
        exact hf_bound s (p s) hs0 hps_Icc
      have hfK := abs_le.mp hfK_abs
      have ha_def : a_seq k = Mf / (C_k * S) := rfl
      have h_rhs_ub : f s (p s) + (C_k * S / K s) * g (p s) ≤ C_k * S * (K s)⁻¹ * ug (p s) := by
        have h1 : f s (p s) ≤ Mf * p s / K s := (le_div_iff₀ hKs_pos).mpr hfK.2
        have h2 : C_k * S * (K s)⁻¹ * ug (p s) =
            Mf * p s / K s + (C_k * S / K s) * g (p s) := by
          dsimp only [ug]
          rw [ha_def]
          field_simp [hC_pos.ne', hS_pos.ne', hKs_pos.ne']
          ring
        linarith
      have h_rhs_lb : C_k * S * (K s)⁻¹ * og (p s) ≤ f s (p s) + (C_k * S / K s) * g (p s) := by
        have h1 : -(Mf * p s) / K s ≤ f s (p s) := (div_le_iff₀ hKs_pos).mpr hfK.1
        have h2 : C_k * S * (K s)⁻¹ * og (p s) =
            -(Mf * p s) / K s + (C_k * S / K s) * g (p s) := by
          dsimp only [og]
          rw [ha_def]
          field_simp [hC_pos.ne', hS_pos.ne', hKs_pos.ne']
          ring
        linarith
      have hug_pos_s : 0 < ug (p s) := (half_pos hgM_pos).trans_le (hug_pos _ hps)
      have hog_pos_s : 0 < og (p s) := (half_pos hgM_pos).trans_le (hog_pos _ hps)
      refine ⟨?_, ?_⟩
      · rw [inv_mul_le_iff₀ hug_pos_s, mul_comm (ug (p s))]; exact h_rhs_ub
      · rw [le_inv_mul_iff₀ hog_pos_s, mul_comm (og (p s))]; exact h_rhs_lb
    have hint_u := intervalIntegral.integral_mono_on (μ := volume) ha_le_win
      (huG_rhs_c.intervalIntegrable_of_Icc ha_le_win)
      (hKinv_win_c.intervalIntegrable_of_Icc ha_le_win) fun s hs ↦ (hpt_sand s hs).1
    have hint_o := intervalIntegral.integral_mono_on (μ := volume) ha_le_win
      (hKinv_win_c.intervalIntegrable_of_Icc ha_le_win)
      (hoG_rhs_c.intervalIntegrable_of_Icc ha_le_win) fun s hs ↦ (hpt_sand s hs).2
    have h0_uG : uG 0 = 0 := intervalIntegral.integral_same
    have h0_oG : oG 0 = 0 := intervalIntegral.integral_same
    rw [hftc_u, Function.comp_apply, Function.comp_apply, hp_0, h0_uG, sub_zero, hk_eq,
      intervalIntegral.integral_const_mul, mul_assoc] at hint_u
    rw [hftc_o, Function.comp_apply, Function.comp_apply, hp_0, h0_oG, sub_zero, hk_eq,
      intervalIntegral.integral_const_mul, mul_assoc] at hint_o
    have hG_sub_u : |controlAntideriv g (maximalPeriodicSol f T t₀) -
        uG (maximalPeriodicSol f T t₀)| ≤ errBound k := by
      have hM_mem : maximalPeriodicSol f T t₀ ∈ Icc (0 : ℝ) Mmax :=
        ⟨((maximalPeriodicSol_spec hf).2.1 t₀ ht₀_nn).1.le, hMmax t₀ ht₀_nn⟩
      have hiG := (hg.intervalIntegrable_inv
        ⟨hM_mem.1, hM_mem.2.trans_lt hMmax_lt⟩).mono_set
        (by rw [uIcc_of_le hM_mem.1])
      have hiu : IntervalIntegrable (fun u ↦ (ug u)⁻¹) volume 0 (maximalPeriodicSol f T t₀) :=
        ((hug_cont.inv₀ fun u hu ↦ ((half_pos hgM_pos).trans_le (hug_pos u hu)).ne').mono
          (Icc_subset_Icc_right hM_mem.2)).intervalIntegrable_of_Icc hM_mem.1
      have hsub_eq : controlAntideriv g (maximalPeriodicSol f T t₀) -
          uG (maximalPeriodicSol f T t₀) =
          ∫ u in (0 : ℝ)..(maximalPeriodicSol f T t₀), ((g u)⁻¹ - (ug u)⁻¹) := by
        rw [controlAntideriv_def, intervalIntegral.integral_sub hiG hiu]
      have hpt : ∀ u ∈ uIoc (0 : ℝ) (maximalPeriodicSol f T t₀),
          ‖(g u)⁻¹ - (ug u)⁻¹‖ ≤ errBound k := fun u hu ↦ by
        rw [uIoc_of_le hM_mem.1] at hu
        have huIcc : u ∈ Icc (0 : ℝ) Mmax := ⟨hu.1.le, hu.2.trans hM_mem.2⟩
        have hgu_ge : g Mmax ≤ g u :=
          (hasControlWeightHyp_iff.mp hg).2.1.antitoneOn
            (Icc_subset_Icc_right hMmax_lt.le huIcc) (Ico_subset_Icc_self hMmax_Ico) huIcc.2
        have hgu_pos : 0 < g u := hgM_pos.trans_le hgu_ge
        have hug_ge : g Mmax ≤ ug u := by
          have : 0 ≤ a_seq k * u := mul_nonneg ha_nn huIcc.1
          dsimp only [ug]; linarith
        have hug_pos_u : 0 < ug u := hgM_pos.trans_le hug_ge
        have hdiff_id : (g u)⁻¹ - (ug u)⁻¹ = a_seq k * u / (g u * ug u) := by
          field_simp [hgu_pos.ne', hug_pos_u.ne']; dsimp only [ug]; ring
        rw [Real.norm_eq_abs, hdiff_id, abs_of_nonneg (div_nonneg (mul_nonneg ha_nn huIcc.1)
          (mul_pos hgu_pos hug_pos_u).le)]
        calc a_seq k * u / (g u * ug u) ≤ a_seq k * Mmax / (g Mmax * g Mmax) :=
              div_le_div₀ (mul_nonneg ha_nn hMmax_pos.le) (mul_le_mul_of_nonneg_left huIcc.2 ha_nn)
                (mul_pos hgM_pos hgM_pos) (mul_le_mul hgu_ge hug_ge hgM_pos.le hgu_pos.le)
          _ ≤ 2 * a_seq k * Mmax / (g Mmax) ^ 2 := by
              rw [sq, div_le_div_iff_of_pos_right (mul_pos hgM_pos hgM_pos)]
              nlinarith [mul_nonneg ha_nn hMmax_pos.le]
      have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hM_mem.1, ← hsub_eq] at hint_bd
      calc |controlAntideriv g (maximalPeriodicSol f T t₀) - uG (maximalPeriodicSol f T t₀)|
          ≤ errBound k * maximalPeriodicSol f T t₀ := hint_bd
        _ ≤ errBound k * 1 := mul_le_mul_of_nonneg_left
              (hM_mem.2.trans hMmax_lt.le) (by dsimp only [errBound]; positivity)
        _ = errBound k := mul_one _
    have hG_sub_o : |oG (maximalPeriodicSol f T t₀) -
        controlAntideriv g (maximalPeriodicSol f T t₀)| ≤ errBound k := by
      have hM_mem : maximalPeriodicSol f T t₀ ∈ Icc (0 : ℝ) Mmax :=
        ⟨((maximalPeriodicSol_spec hf).2.1 t₀ ht₀_nn).1.le, hMmax t₀ ht₀_nn⟩
      have hiG := (hg.intervalIntegrable_inv
        ⟨hM_mem.1, hM_mem.2.trans_lt hMmax_lt⟩).mono_set
        (by rw [uIcc_of_le hM_mem.1])
      have hio : IntervalIntegrable (fun u ↦ (og u)⁻¹) volume 0 (maximalPeriodicSol f T t₀) :=
        ((hog_cont.inv₀ fun u hu ↦ ((half_pos hgM_pos).trans_le (hog_pos u hu)).ne').mono
          (Icc_subset_Icc_right hM_mem.2)).intervalIntegrable_of_Icc hM_mem.1
      have hsub_eq : oG (maximalPeriodicSol f T t₀) -
          controlAntideriv g (maximalPeriodicSol f T t₀) =
          ∫ u in (0 : ℝ)..(maximalPeriodicSol f T t₀), ((og u)⁻¹ - (g u)⁻¹) := by
        rw [controlAntideriv_def, intervalIntegral.integral_sub hio hiG]
      have hpt : ∀ u ∈ uIoc (0 : ℝ) (maximalPeriodicSol f T t₀),
          ‖(og u)⁻¹ - (g u)⁻¹‖ ≤ errBound k := fun u hu ↦ by
        rw [uIoc_of_le hM_mem.1] at hu
        have huIcc : u ∈ Icc (0 : ℝ) Mmax := ⟨hu.1.le, hu.2.trans hM_mem.2⟩
        have hgu_ge : g Mmax ≤ g u :=
          (hasControlWeightHyp_iff.mp hg).2.1.antitoneOn
            (Icc_subset_Icc_right hMmax_lt.le huIcc) (Ico_subset_Icc_self hMmax_Ico) huIcc.2
        have hgu_pos : 0 < g u := hgM_pos.trans_le hgu_ge
        have hog_ge : g Mmax / 2 ≤ og u := hog_pos u huIcc
        have hog_pos_u : 0 < og u := (half_pos hgM_pos).trans_le hog_ge
        have hdiff_id : (og u)⁻¹ - (g u)⁻¹ = a_seq k * u / (og u * g u) := by
          field_simp [hgu_pos.ne', hog_pos_u.ne']; dsimp only [og]; ring
        rw [Real.norm_eq_abs, hdiff_id, abs_of_nonneg (div_nonneg (mul_nonneg ha_nn huIcc.1)
          (mul_pos hog_pos_u hgu_pos).le)]
        calc a_seq k * u / (og u * g u) ≤ a_seq k * Mmax / ((g Mmax / 2) * g Mmax) :=
              div_le_div₀ (mul_nonneg ha_nn hMmax_pos.le) (mul_le_mul_of_nonneg_left huIcc.2 ha_nn)
                (mul_pos (half_pos hgM_pos) hgM_pos)
                (mul_le_mul hog_ge hgu_ge hgM_pos.le hog_pos_u.le)
          _ = 2 * a_seq k * Mmax / (g Mmax) ^ 2 := by ring
      have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hM_mem.1, ← hsub_eq] at hint_bd
      calc |oG (maximalPeriodicSol f T t₀) - controlAntideriv g (maximalPeriodicSol f T t₀)|
          ≤ errBound k * maximalPeriodicSol f T t₀ := hint_bd
        _ ≤ errBound k * 1 := mul_le_mul_of_nonneg_left
              (hM_mem.2.trans hMmax_lt.le) (by dsimp only [errBound]; positivity)
        _ = errBound k := mul_one _
    exact ⟨by linarith [(abs_le.mp hG_sub_u).2], by linarith [(abs_le.mp hG_sub_o).2]⟩
  have hle_lim : controlAntideriv g (maximalPeriodicSol f T t₀Inf) ≤ Cstar / K t₀Inf :=
    le_of_tendsto_of_tendsto (by simpa only [sub_zero] using hG_comp_tend.sub herr_tend)
      hK_int_tend (hsand.mono fun _ h ↦ h.1)
  have hge_lim : Cstar / K t₀Inf ≤ controlAntideriv g (maximalPeriodicSol f T t₀Inf) :=
    le_of_tendsto_of_tendsto hK_int_tend
      (by simpa only [add_zero] using hG_comp_tend.add herr_tend)
      (hsand.mono fun _ h ↦ h.2)
  exact le_antisymm hle_lim hge_lim

/-- **Theorem `OCP_asymptotic`** (`main_results.tex:239-257`, `proofs_ocp.tex:105-303`):
for `S` sufficiently large:
1. `ℐ_S` is nonempty and bounded below (`optimalEffort f g K S` exists), and `C_S^* → C^*` as
   `S → +∞`;
2. there exists a period-normalized optimal release time `t₀^{S*} ∈ [1/S, 1/S + T]` achieving
   `p_S^*(t₀^{S*}) = p^T_M(t₀^{S*})`, `p_S^* < p^T_M` on `[0, t₀^{S*})`, and `p_S^* = p^T_M` on
   `[t₀^{S*}, +∞)`;
3. for any sequence `S_n → +∞` and any choice of normalized optimal release times
   `t₀_n ∈ [1/S_n, 1/S_n + T]` with `p_{S_n}^*(t₀_n) = p^T_M(t₀_n)`, there is a subsequence
   converging to a global minimizer `t₀^* ∈ [0, T]` of Problem `(𝒫_eq)` (`main_results.tex:230`). -/
theorem theorem_OCP_asymptotic {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ} {T : ℝ}
    (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T) :
    (∀ᶠ S in atTop,
      (admissibleEfforts f g K S).Nonempty ∧
      0 < optimalEffort f g K S ∧
      ∃ t₀Star ∈ Icc (1 / S) (1 / S + T),
        let pStar := controlSol f g K (singlePulseControl (optimalEffort f g K S) t₀Star (1 / S)) 0
        pStar t₀Star = maximalPeriodicSol f T t₀Star ∧
        (∀ t ∈ Ici t₀Star, pStar t = maximalPeriodicSol f T t) ∧
        (∀ t ∈ Ico (0 : ℝ) t₀Star, pStar t < maximalPeriodicSol f T t)) ∧
    Tendsto (optimalEffort f g K) atTop (𝓝 (optimalAsymptoticEffort f g K T)) ∧
    (∀ (S_n t₀_n : ℕ → ℝ),
      Tendsto S_n atTop atTop →
      (∀ᶠ n in atTop, t₀_n n ∈ Icc (1 / S_n n) (1 / S_n n + T)) →
      (∀ᶠ n in atTop,
        controlSol f g K (singlePulseControl (optimalEffort f g K (S_n n)) (t₀_n n) (1 / S_n n)) 0
          (t₀_n n) = maximalPeriodicSol f T (t₀_n n)) →
      ∃ t₀Inf ∈ Icc (0 : ℝ) T, IsMinOn (eqObjective f g K T) (Icc (0 : ℝ) T) t₀Inf ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (t₀_n ∘ φ) atTop (𝓝 t₀Inf)) := by
  have hCstar_pos := optimalAsymptoticEffort_pos hf hg hK
  have hC_tend := tendsto_optimalEffort hf hg hK
  obtain ⟨_, _, _, hne_ev⟩ := admissibleEfforts_nonempty_of_large hf hg hK
  have hpart1 : ∀ᶠ S in atTop,
      (admissibleEfforts f g K S).Nonempty ∧
      0 < optimalEffort f g K S ∧
      ∃ t₀Star ∈ Icc (1 / S) (1 / S + T),
        let pStar := controlSol f g K (singlePulseControl (optimalEffort f g K S) t₀Star (1 / S)) 0
        pStar t₀Star = maximalPeriodicSol f T t₀Star ∧
        (∀ t ∈ Ici t₀Star, pStar t = maximalPeriodicSol f T t) ∧
        (∀ t ∈ Ico (0 : ℝ) t₀Star, pStar t < maximalPeriodicSol f T t) := by
    have hpos_ev : ∀ᶠ S in atTop, 0 < optimalEffort f g K S :=
      hC_tend.eventually (Ioi_mem_nhds hCstar_pos)
    filter_upwards [Ioi_mem_atTop (0 : ℝ), hne_ev, hpos_ev] with S hS ⟨hne, _⟩ hpos
    exact ⟨hne, hpos, exists_optimalReleaseTime_period hf hg hK hS hne hpos⟩
  refine ⟨hpart1, hC_tend, fun S_n t₀_n hS_tend ht₀_mem ht₀_eq ↦ ?_⟩
  have hT := period_pos_at hf
  have hbdd : ∃ N : ℕ, ∀ n ≥ N, t₀_n n ∈ Icc (0 : ℝ) (T + 1) := by
    have hev : ∀ᶠ n in atTop, t₀_n n ∈ Icc (0 : ℝ) (T + 1) := by
      filter_upwards [ht₀_mem, (tendsto_atTop.mp hS_tend) 1] with n hn hS1
      have h1S_pos : 0 < 1 / S_n n := one_div_pos.mpr (lt_of_lt_of_le zero_lt_one hS1)
      have h1S_le1 : 1 / S_n n ≤ 1 := div_le_one_of_le₀ hS1 (by linarith)
      exact ⟨h1S_pos.le.trans hn.1, by linarith [hn.2]⟩
    exact eventually_atTop.mp hev
  obtain ⟨N, hN⟩ := hbdd
  have hsub_mem : ∀ k : ℕ, t₀_n (N + k) ∈ Icc (0 : ℝ) (T + 1) :=
    fun k ↦ hN (N + k) (Nat.le_add_right N k)
  obtain ⟨t₀Inf, _, ψ, hψ_mono, hψ_tend⟩ := isCompact_Icc.tendsto_subseq hsub_mem
  let φ : ℕ → ℕ := fun k ↦ N + ψ k
  have hφ_mono : StrictMono φ := fun _ _ h ↦ Nat.add_lt_add_left (hψ_mono h) N
  have ht_tend : Tendsto (t₀_n ∘ φ) atTop (𝓝 t₀Inf) := hψ_tend
  obtain ⟨ht₀Inf_mem, hmin⟩ := isMinOn_of_tendsto_releaseTimes hf hg hK hS_tend ht₀_mem ht₀_eq
    hφ_mono ht_tend
  exact ⟨t₀Inf, ht₀Inf_mem, hmin, φ, hφ_mono, ht_tend⟩

/-- **Unique-minimizer remark** (`main_results.tex:259`): if Problem `(𝒫_eq)` has a unique global
minimizer `t₀^*` on `[0, T]`, then `t₀^* ∈ (0, T)` and any sequence of normalized optimal release
times converges to `t₀^*` as a whole sequence. -/
theorem tendsto_optimalReleaseTime_of_unique_minimizer {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ} {T t₀Star : ℝ}
    (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T)
    (ht₀ : t₀Star ∈ Icc (0 : ℝ) T) (hmin : IsMinOn (eqObjective f g K T) (Icc (0 : ℝ) T) t₀Star)
    (huniq : ∀ t ∈ Icc (0 : ℝ) T,
      eqObjective f g K T t = eqObjective f g K T t₀Star → t = t₀Star)
    {S_n t₀_n : ℕ → ℝ} (hS_tend : Tendsto S_n atTop atTop)
    (ht₀_mem : ∀ᶠ n in atTop, t₀_n n ∈ Icc (1 / S_n n) (1 / S_n n + T))
    (ht₀_eq : ∀ᶠ n in atTop,
      controlSol f g K (singlePulseControl (optimalEffort f g K (S_n n)) (t₀_n n) (1 / S_n n)) 0
        (t₀_n n) = maximalPeriodicSol f T (t₀_n n)) :
    t₀Star ∈ Ioo (0 : ℝ) T ∧ Tendsto t₀_n atTop (𝓝 t₀Star) := by
  have hT := period_pos_at hf
  have heq0T : eqObjective f g K T T = eqObjective f g K T 0 := by
    simpa only [zero_add] using eqObjective_periodic hf hK 0 le_rfl
  have ht₀_Ioo : t₀Star ∈ Ioo (0 : ℝ) T := by
    refine ⟨lt_of_le_of_ne ht₀.1 ?_, lt_of_le_of_ne ht₀.2 ?_⟩
    · intro h0
      have hT_eq : eqObjective f g K T T = eqObjective f g K T t₀Star := by rw [← h0, heq0T]
      exact hT.ne' ((huniq T (right_mem_Icc.mpr hT.le) hT_eq).trans h0.symm)
    · intro hTeq
      have h0_eq : eqObjective f g K T 0 = eqObjective f g K T t₀Star := by rw [hTeq, ← heq0T]
      exact hT.ne' (hTeq.symm.trans (huniq 0 (left_mem_Icc.mpr hT.le) h0_eq).symm)
  refine ⟨ht₀_Ioo, ?_⟩
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε_pos, hε⟩ := hnot
  choose φ₀ hφ₀_ge hφ₀_dist using hε
  have hex_sub : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, ε ≤ dist (t₀_n (φ k)) t₀Star := by
    let g_idx : ℕ → ℕ := fun k ↦ Nat.rec (φ₀ 0) (fun _ prev ↦ φ₀ (prev + 1)) k
    have hg_strict : StrictMono g_idx := strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_lt_of_le (Nat.lt_succ_self (g_idx k)) (hφ₀_ge (g_idx k + 1))
    refine ⟨g_idx, hg_strict, fun k ↦ ?_⟩
    cases k with
    | zero => exact hφ₀_dist 0
    | succ k => exact hφ₀_dist (g_idx k + 1)
  obtain ⟨φ, hφ_mono, hφ_dist⟩ := hex_sub
  obtain ⟨N, hN⟩ := eventually_atTop.mp (by
    filter_upwards [ht₀_mem, (tendsto_atTop.mp hS_tend) 1] with n hn hS1
    have h1S_pos : 0 < 1 / S_n n := one_div_pos.mpr (lt_of_lt_of_le zero_lt_one hS1)
    have h1S_le1 : 1 / S_n n ≤ 1 := div_le_one_of_le₀ hS1 (by linarith)
    exact (⟨h1S_pos.le.trans hn.1, by linarith [hn.2]⟩ : t₀_n n ∈ Icc (0 : ℝ) (T + 1)))
  have hsub_mem : ∀ k : ℕ, t₀_n (φ (N + k)) ∈ Icc (0 : ℝ) (T + 1) := fun k ↦
    hN (φ (N + k)) (le_trans (Nat.le_add_right N k) (hφ_mono.id_le (N + k)))
  obtain ⟨t₀Inf, _, ψ, hψ_mono, ht_tend⟩ := isCompact_Icc.tendsto_subseq hsub_mem
  let φ' : ℕ → ℕ := fun k ↦ φ (N + ψ k)
  have hφ'_mono : StrictMono φ' := fun a b hab ↦
    hφ_mono (Nat.add_lt_add_left (hψ_mono hab) N)
  obtain ⟨ht₀Inf_mem, hmin_inf⟩ := isMinOn_of_tendsto_releaseTimes hf hg hK hS_tend
    ht₀_mem ht₀_eq hφ'_mono ht_tend
  have heq_obj : eqObjective f g K T t₀Inf = eqObjective f g K T t₀Star :=
    le_antisymm (hmin_inf ht₀) (hmin ht₀Inf_mem)
  have ht_eq : t₀Inf = t₀Star := huniq t₀Inf ht₀Inf_mem heq_obj
  rw [ht_eq] at ht_tend
  have hdist_tend : Tendsto (fun k ↦ dist (t₀_n (φ' k)) t₀Star) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp ht_tend
  have h0_lt := hdist_tend.eventually (gt_mem_nhds hε_pos)
  obtain ⟨k, hk⟩ := h0_lt.exists
  linarith [hφ_dist (N + ψ k)]

/-- **Erratum 2 disproof (`main_results.tex:256`, `proofs_ocp.tex:231`)**:
the unnormalized optimality conditions (`t₀ ≥ 1/S`, `p_S(t₀) = p^T_M(t₀)`, `p_S = p^T_M` on
`[t₀, +∞)`, and `p_S < p^T_M` on `[0, t₀)`) do not force optimal release times `t₀^S` to remain
bounded as `S → +∞`; for any `S_n → +∞`, shifting a period-normalized optimal release time by
`n * T` yields a sequence of optimal release times diverging to `+∞`. -/
theorem exists_unbounded_ocp_minimizer_seq {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ} {T : ℝ}
    (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T) {S_n : ℕ → ℝ} (hS_tend : Tendsto S_n atTop atTop) :
    ∃ t_unbdd : ℕ → ℝ,
      Tendsto t_unbdd atTop atTop ∧
      ∀ᶠ n in atTop,
        1 / S_n n ≤ t_unbdd n ∧
        let p_n := controlSol f g K (singlePulseControl (optimalEffort f g K (S_n n))
          (t_unbdd n) (1 / S_n n)) 0
        p_n (t_unbdd n) = maximalPeriodicSol f T (t_unbdd n) ∧
        (∀ t ∈ Ici (t_unbdd n), p_n t = maximalPeriodicSol f T t) ∧
        (∀ t ∈ Ico (0 : ℝ) (t_unbdd n), p_n t < maximalPeriodicSol f T t) := by
  have hT := period_pos_at hf
  obtain ⟨hpart1, _, _⟩ := theorem_OCP_asymptotic hf hg hK
  have hev_base := hS_tend.eventually (hpart1.and (Ioi_mem_atTop (0 : ℝ)))
  have hex_t : ∀ n : ℕ, ∃ t₀ : ℝ,
      1 / S_n n ≤ t₀ ∧
      ((admissibleEfforts f g K (S_n n)).Nonempty → 0 < optimalEffort f g K (S_n n) →
        0 < S_n n →
        t₀ ∈ Icc (1 / S_n n) (1 / S_n n + T) ∧
        let p₀ := controlSol f g K (singlePulseControl (optimalEffort f g K (S_n n))
          t₀ (1 / S_n n)) 0
        p₀ t₀ = maximalPeriodicSol f T t₀ ∧
        (∀ t ∈ Ici t₀, p₀ t = maximalPeriodicSol f T t) ∧
        (∀ t ∈ Ico (0 : ℝ) t₀, p₀ t < maximalPeriodicSol f T t)) := by
    intro n
    by_cases hcond : (admissibleEfforts f g K (S_n n)).Nonempty ∧
        0 < optimalEffort f g K (S_n n) ∧ 0 < S_n n
    · obtain ⟨hne, hpos, hS_pos⟩ := hcond
      obtain ⟨t₀, ht₀_mem, heq, hafter, hbefore⟩ :=
        exists_optimalReleaseTime_period hf hg hK hS_pos hne hpos
      exact ⟨t₀, ht₀_mem.1, fun _ _ _ ↦ ⟨ht₀_mem, heq, hafter, hbefore⟩⟩
    · exact ⟨1 / S_n n, le_rfl, fun hne hpos hS_pos ↦ absurd ⟨hne, hpos, hS_pos⟩ hcond⟩
  choose t₀_base ht₀_ge ht₀_spec using hex_t
  refine ⟨fun n ↦ t₀_base n + (n : ℝ) * T, ?_, ?_⟩
  · have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * T) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hT
    refine tendsto_atTop_mono' _ ?_ h1
    filter_upwards [hS_tend.eventually (Ioi_mem_atTop (0 : ℝ))] with n hSn
    have : 0 ≤ t₀_base n := (one_div_pos.mpr hSn).le.trans (ht₀_ge n)
    linarith
  · filter_upwards [hev_base] with n ⟨⟨hne, hpos, _⟩, hS_pos⟩
    obtain ⟨ht₀_mem, heq₀, _, _⟩ := ht₀_spec n hne hpos hS_pos
    have hshift : 1 / S_n n ≤ t₀_base n + (n : ℝ) * T :=
      ht₀_mem.1.trans (le_add_of_nonneg_right (mul_nonneg n.cast_nonneg hT.le))
    have hsol_eq : controlSol f g K (singlePulseControl (optimalEffort f g K (S_n n))
        (t₀_base n + (n : ℝ) * T) (1 / S_n n)) 0 (t₀_base n + (n : ℝ) * T) =
        controlSol f g K (singlePulseControl (optimalEffort f g K (S_n n))
          (t₀_base n) (1 / S_n n)) 0 (t₀_base n) :=
      controlSol_singlePulse_add_nat_mul_T hf hg hK hpos.le hS_pos ht₀_mem.1 n (t₀_base n)
        ((one_div_pos.mpr hS_pos).le.trans ht₀_mem.1)
    have hM_eq : maximalPeriodicSol f T (t₀_base n + (n : ℝ) * T) =
        maximalPeriodicSol f T (t₀_base n) := by
      have hper := (isPeriodicOdefSol_iff.mp (maximalPeriodicSol_spec hf).1).2
      have hnn : 0 ≤ t₀_base n := (one_div_pos.mpr hS_pos).le.trans ht₀_mem.1
      induction n with
      | zero => simp
      | succ m ihm =>
          have h1 : ∀ k : ℕ, ∀ r ∈ Ici (0 : ℝ),
              maximalPeriodicSol f T (r + (k : ℝ) * T) = maximalPeriodicSol f T r := fun k ↦ by
            induction k with
            | zero => intro _ _; simp
            | succ j ihj =>
                intro r hr
                rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc,
                  hper _ (add_nonneg hr (mul_nonneg j.cast_nonneg hT.le)), ihj r hr]
          exact h1 (m + 1) (t₀_base (m + 1)) hnn
    have heq_shift : controlSol f g K (singlePulseControl (optimalEffort f g K (S_n n))
        (t₀_base n + (n : ℝ) * T) (1 / S_n n)) 0 (t₀_base n + (n : ℝ) * T) =
        maximalPeriodicSol f T (t₀_base n + (n : ℝ) * T) := by
      rw [hsol_eq, hM_eq, heq₀]
    obtain ⟨hafter, hbefore⟩ := eq_maximal_after_and_lt_before_of_eq_at_release hf hg hK hpos
      hS_pos hshift heq_shift
    exact ⟨hshift, heq_shift, hafter, hbefore⟩

end Papers.arxiv_2601_08630
