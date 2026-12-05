module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Castillo, P. -C. Hang, "Equal-Phase
   Monotonicity for Weighted Jacobi-Radau Functions and Jacobi Lebesgue Constants",
   arXiv:2609.13030, https://arxiv.org/abs/2609.13030. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_13030/README.md.
-/

public import Papers.arxiv_2609_13030.EqualPhaseComparison

/-!
# Small-Phase Sharpness of the Equal-Phase Amplitude Comparison

Formalizes Section 4.4 (`\ref{prop:sharpness}`, `\eqref{eq:sharp-log-derivative}`--
`\eqref{eq:sharp-log-ratio}`) of K. Castillo and P.-C. Hang, *Equal-Phase Monotonicity for
Weighted Jacobi--Radau Functions and Jacobi Lebesgue Constants* (`arXiv:2609.13030`):

* `equalPhase_sharpness_small_phase`: for `-1 < β < -1 / 3` and `1 ≤ m`,
  `R_{m+1}(s) - R_m(s) = ((3β + 1)/4)(1/ω_m^2 - 1/ω_{m+1}^2) s^4 + O(s^6)` as `s → 0+`,
  so `R_{m+1}(s) < R_m(s)` for all sufficiently small `s > 0`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_13030

open Asymptotics Filter Real Set Topology

section EqualPhaseSharpness

/-- **Sharpness at small phase** (`\ref{prop:sharpness}`,
`\eqref{eq:sharp-log-derivative}`--`\eqref{eq:sharp-log-ratio}`):
for `-1 < β < -1 / 3` and `1 ≤ m`,
`R_{m+1}(s) - R_m(s) = ((3β + 1)/4)(1/ω_m^2 - 1/ω_{m+1}^2) s^4 + O(s^6)` as `s → 0+`,
and consequently `R_{m+1}(s) < R_m(s)` for all sufficiently small `s > 0`. -/
theorem equalPhase_sharpness_small_phase {β : ℝ} (hβ1 : -1 < β) (hβ2 : β < -1 / 3)
    {m : ℕ} (hm : 1 ≤ m) :
    (fun s : ℝ ↦ equalPhaseAmp β (m + 1) s - equalPhaseAmp β m s -
        (3 * β + 1) / 4 * (1 / radauFreq β m ^ 2 - 1 / radauFreq β (m + 1) ^ 2) * s ^ 4)
      =O[𝓝[>] 0] (fun s ↦ s ^ 6) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Set.Ioo 0 δ, equalPhaseAmp β (m + 1) s < equalPhaseAmp β m s := by
  obtain ⟨s₂, hs₂_pos, hcont1, hloc1, hlog1⟩ := isBigO_log_equalPhaseAmp_local hβ1 hm
  obtain ⟨s₃, hs₃_pos, hcont2, hloc2, hlog2⟩ :=
    isBigO_log_equalPhaseAmp_local hβ1 (by omega : 1 ≤ m + 1)
  obtain ⟨s₄, hs₄_pos, hD1_ge⟩ := exists_phaseSpeedFactor_ge_quarter hβ1 hm
  obtain ⟨s₅, hs₅_pos, hD2_ge⟩ := exists_phaseSpeedFactor_ge_quarter hβ1 (by omega : 1 ≤ m + 1)
  let s_min : ℝ := min (min s₂ s₃) (min s₄ s₅)
  have hs_min_pos : 0 < s_min :=
    lt_min (lt_min hs₂_pos hs₃_pos) (lt_min hs₄_pos hs₅_pos)
  let c_4 : ℝ := (3 * β + 1) / 4 * (1 / radauFreq β m ^ 2 - 1 / radauFreq β (m + 1) ^ 2)
  let L : ℝ → ℝ := fun s ↦ Real.log (equalPhaseAmp β (m + 1) s) - Real.log (equalPhaseAmp β m s)
  let L' : ℝ → ℝ := fun s ↦
    (normDamping β m s - normDamping β (m + 1) s) * Real.sin s ^ 2 /
      (phaseSpeedFactor β m s * phaseSpeedFactor β (m + 1) s)
  have hL0 : L 0 = 0 := by
    have h1 := hcont1 0 ⟨le_rfl, hs₂_pos.le⟩
    have h2 := hcont2 0 ⟨le_rfl, hs₃_pos.le⟩
    have hlim1 := tendsto_log_equalPhaseAmp_nhdsGT_zero hβ1 hm
    have hlim2 := tendsto_log_equalPhaseAmp_nhdsGT_zero hβ1 (by omega : 1 ≤ m + 1)
    have heq1 : Real.log (equalPhaseAmp β m 0) = 0 :=
      tendsto_nhds_unique
        (h1.mono_left (nhdsWithin_Ioo_eq_nhdsGT hs₂_pos ▸
          nhdsWithin_mono 0 Set.Ioo_subset_Icc_self))
        hlim1
    have heq2 : Real.log (equalPhaseAmp β (m + 1) 0) = 0 :=
      tendsto_nhds_unique
        (h2.mono_left (nhdsWithin_Ioo_eq_nhdsGT hs₃_pos ▸
          nhdsWithin_mono 0 Set.Ioo_subset_Icc_self))
        hlim2
    dsimp only [L]; linarith
  have hL_cont : ContinuousOn L (Set.Icc 0 s_min) :=
    (hcont2.mono (Set.Icc_subset_Icc_right (le_trans (min_le_left _ _) (min_le_right _ _)))).sub
      (hcont1.mono (Set.Icc_subset_Icc_right (le_trans (min_le_left _ _) (min_le_left _ _))))
  have hL_deriv : ∀ s ∈ Set.Ioo 0 s_min, HasDerivAt L (L' s) s := fun s hs ↦ by
    have hs_s₂ : s < s₂ :=
      lt_of_lt_of_le hs.2 (le_trans (min_le_left _ _) (min_le_left _ _))
    have hs_s₃ : s < s₃ :=
      lt_of_lt_of_le hs.2 (le_trans (min_le_left _ _) (min_le_right _ _))
    have hs_s₄ : s < s₄ :=
      lt_of_lt_of_le hs.2 (le_trans (min_le_right _ _) (min_le_left _ _))
    have hs_s₅ : s < s₅ :=
      lt_of_lt_of_le hs.2 (le_trans (min_le_right _ _) (min_le_right _ _))
    have hD1_ne : phaseSpeedFactor β m s ≠ 0 := by linarith [hD1_ge s ⟨hs.1, hs_s₄⟩]
    have hD2_ne : phaseSpeedFactor β (m + 1) s ≠ 0 := by linarith [hD2_ge s ⟨hs.1, hs_s₅⟩]
    refine ((hloc2 s ⟨hs.1, hs_s₃⟩).2.sub (hloc1 s ⟨hs.1, hs_s₂⟩).2).congr_deriv ?_
    dsimp only [L']; exact log_ratio_deriv_eq hD1_ne hD2_ne
  have hD_prod : (fun s : ℝ ↦ phaseSpeedFactor β m s * phaseSpeedFactor β (m + 1) s - 1 / 4)
      =O[𝓝[>] 0] (fun s ↦ s ^ 2) := by
    have h1 := isBigO_phaseSpeedFactor_sub_half hβ1 hm
    have h2 := isBigO_phaseSpeedFactor_sub_half hβ1 (by omega : 1 ≤ m + 1)
    have hprod_4 : (fun s : ℝ ↦ (phaseSpeedFactor β m s - 1 / 2) *
        (phaseSpeedFactor β (m + 1) s - 1 / 2)) =O[𝓝[>] 0] (fun s ↦ s ^ 4) :=
      (h1.mul h2).congr' EventuallyEq.rfl (Eventually.of_forall fun _ ↦ by ring)
    have hprod := hprod_4.trans (isBigO_pow_of_le (n := 2) (k := 4) (by norm_num))
    refine ((hprod.add (h1.const_mul_left (1 / 2 : ℝ))).add
      (h2.const_mul_left (1 / 2 : ℝ))).congr' ?_ EventuallyEq.rfl
    filter_upwards with s; ring
  have hD_prod_inv : (fun s : ℝ ↦ (phaseSpeedFactor β m s * phaseSpeedFactor β (m + 1) s)⁻¹ - 4)
      =O[𝓝[>] 0] (fun s ↦ s ^ 2) := by
    obtain ⟨C₀, hC₀_ev⟩ := isBigO_iff.mp hD_prod
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hC₀_ev)
    have hinv_bdd : (fun s : ℝ ↦ (phaseSpeedFactor β m s * phaseSpeedFactor β (m + 1) s)⁻¹)
        =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) := by
      refine isBigO_iff.mpr ⟨8, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT (lt_min (half_pos hδ₀_pos)
        (Real.sqrt_pos.mpr (by positivity : 0 < 1 / (8 * max C₀ 1))))] with s hs
      have hs_lt_δ₀ : s < δ₀ :=
        lt_of_lt_of_le hs.2 (le_trans (min_le_left _ _) (half_lt_self hδ₀_pos).le)
      have hrem := hδ₀ (by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs_lt_δ₀) hs.1
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hs.1)] at hrem
      have hs_sq : s ^ 2 ≤ 1 / (8 * max C₀ 1) := by
        have h1 := pow_le_pow_left₀ hs.1.le (le_trans hs.2.le (min_le_right _ _)) 2
        rwa [Real.sq_sqrt (by positivity)] at h1
      have hmax_pos : 0 < max C₀ 1 := lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1)
      have hCs2 : C₀ * s ^ 2 ≤ 1 / 8 := by
        have h1 : C₀ * s ^ 2 ≤ max C₀ 1 * (1 / (8 * max C₀ 1)) :=
          mul_le_mul (le_max_left C₀ 1) hs_sq (sq_nonneg s) hmax_pos.le
        have h2 : max C₀ 1 * (1 / (8 * max C₀ 1)) = 1 / 8 := by field_simp [hmax_pos.ne']
        exact h2 ▸ h1
      have habs := neg_abs_le (phaseSpeedFactor β m s * phaseSpeedFactor β (m + 1) s - 1 / 4)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, abs_of_pos (inv_pos.mpr (by linarith)),
        inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    refine ((hinv_bdd.mul (hD_prod.neg_left)).const_mul_left 4).congr' ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (lt_min (half_pos hδ₀_pos)
        (Real.sqrt_pos.mpr (by positivity : 0 < 1 / (8 * max C₀ 1))))] with s hs
      have hs_lt_δ₀ : s < δ₀ :=
        lt_of_lt_of_le hs.2 (le_trans (min_le_left _ _) (half_lt_self hδ₀_pos).le)
      have hrem := hδ₀ (by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs_lt_δ₀) hs.1
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hs.1)] at hrem
      have hs_sq : s ^ 2 ≤ 1 / (8 * max C₀ 1) := by
        have h1 := pow_le_pow_left₀ hs.1.le (le_trans hs.2.le (min_le_right _ _)) 2
        rwa [Real.sq_sqrt (by positivity)] at h1
      have hmax_pos : 0 < max C₀ 1 := lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1)
      have hCs2 : C₀ * s ^ 2 ≤ 1 / 8 := by
        have h1 : C₀ * s ^ 2 ≤ max C₀ 1 * (1 / (8 * max C₀ 1)) :=
          mul_le_mul (le_max_left C₀ 1) hs_sq (sq_nonneg s) hmax_pos.le
        have h2 : max C₀ 1 * (1 / (8 * max C₀ 1)) = 1 / 8 := by field_simp [hmax_pos.ne']
        exact h2 ▸ h1
      have habs := neg_abs_le (phaseSpeedFactor β m s * phaseSpeedFactor β (m + 1) s - 1 / 4)
      have hne : phaseSpeedFactor β m s * phaseSpeedFactor β (m + 1) s ≠ 0 := by linarith
      have hne1 : phaseSpeedFactor β m s ≠ 0 := left_ne_zero_of_mul hne
      have hne2 : phaseSpeedFactor β (m + 1) s ≠ 0 := right_ne_zero_of_mul hne
      field_simp [hne1, hne2]; ring
    · filter_upwards with s; ring
  have hq_diff : (fun s : ℝ ↦ normDamping β m s - normDamping β (m + 1) s - c_4 * s)
      =O[𝓝[>] 0] (fun s ↦ s ^ 3) := by
    refine ((isBigO_normDamping_three hβ1 hm).sub
      (isBigO_normDamping_three hβ1 (by omega : 1 ≤ m + 1))).congr_left fun s ↦ ?_
    dsimp only [c_4]; ring
  have hnum_diff : (fun s : ℝ ↦ (normDamping β m s - normDamping β (m + 1) s) * Real.sin s ^ 2 -
      c_4 * s ^ 3) =O[𝓝[>] 0] (fun s ↦ s ^ 5) := by
    have hsin2 : (fun s : ℝ ↦ Real.sin s ^ 2) =O[𝓝[>] 0] (fun s ↦ s ^ 2) :=
      isBigO_iff.mpr ⟨1, Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_pow, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := s)) 2⟩
    have hc4s : (fun s : ℝ ↦ c_4 * s) =O[𝓝[>] 0] (fun s ↦ s) :=
      (isBigO_refl (fun s : ℝ ↦ s) (𝓝[>] 0)).const_mul_left c_4
    have ht1 : (fun s : ℝ ↦ (normDamping β m s - normDamping β (m + 1) s - c_4 * s) *
        Real.sin s ^ 2) =O[𝓝[>] 0] (fun s ↦ s ^ 5) :=
      (hq_diff.mul hsin2).congr' EventuallyEq.rfl (Eventually.of_forall fun _ ↦ by ring)
    have ht2 : (fun s : ℝ ↦ (c_4 * s) * (Real.sin s ^ 2 - s ^ 2)) =O[𝓝[>] 0] (fun s ↦ s ^ 5) :=
      (hc4s.mul isBigO_sin_sq_quadratic).congr' EventuallyEq.rfl
        (Eventually.of_forall fun _ ↦ by ring)
    exact (ht1.add ht2).congr_left fun s ↦ by ring
  have hL'_big : (fun s : ℝ ↦ L' s - 4 * c_4 * s ^ 3) =O[𝓝[>] 0] (fun s ↦ s ^ 5) := by
    have hc4s3 : (fun s : ℝ ↦ c_4 * s ^ 3) =O[𝓝[>] 0] (fun s ↦ s ^ 3) :=
      (isBigO_refl (fun s : ℝ ↦ s ^ 3) (𝓝[>] 0)).const_mul_left c_4
    have ht1_7 : (fun s : ℝ ↦
        ((normDamping β m s - normDamping β (m + 1) s) * Real.sin s ^ 2 - c_4 * s ^ 3) *
        ((phaseSpeedFactor β m s * phaseSpeedFactor β (m + 1) s)⁻¹ - 4))
        =O[𝓝[>] 0] (fun s ↦ s ^ 7) :=
      (hnum_diff.mul hD_prod_inv).congr' EventuallyEq.rfl (Eventually.of_forall fun _ ↦ by ring)
    have ht1 := ht1_7.trans (isBigO_pow_of_le (n := 5) (k := 7) (by norm_num))
    have ht2 := hnum_diff.const_mul_left (4 : ℝ)
    have ht3 : (fun s : ℝ ↦ (c_4 * s ^ 3) *
        ((phaseSpeedFactor β m s * phaseSpeedFactor β (m + 1) s)⁻¹ - 4))
        =O[𝓝[>] 0] (fun s ↦ s ^ 5) :=
      (hc4s3.mul hD_prod_inv).congr' EventuallyEq.rfl (Eventually.of_forall fun _ ↦ by ring)
    refine ((ht1.add ht2).add ht3).congr' ?_ EventuallyEq.rfl
    filter_upwards with s
    dsimp only [L']; ring
  have hL_big : (fun s : ℝ ↦ L s - c_4 * s ^ 4) =O[𝓝[>] 0] (fun s ↦ s ^ 6) := by
    let g : ℝ → ℝ := fun s ↦ L s - c_4 * s ^ 4
    let g' : ℝ → ℝ := fun s ↦ L' s - 4 * c_4 * s ^ 3
    have hg0 : g 0 = 0 := by dsimp only [g]; rw [hL0]; ring
    have hg_cont : ContinuousOn g (Set.Icc 0 s_min) :=
      hL_cont.sub (continuousOn_const.mul (continuousOn_pow 4))
    have hg_deriv : ∀ s ∈ Set.Ioo 0 s_min, HasDerivAt g (g' s) s := fun s hs ↦ by
      refine ((hL_deriv s hs).sub ((hasDerivAt_pow 4 s).const_mul c_4)).congr_deriv ?_
      dsimp only [g']; ring
    exact isBigO_of_deriv_le_pow hs_min_pos hg0 hg_cont hg_deriv hL'_big
  have hL_ord4 : L =O[𝓝[>] 0] (fun s ↦ s ^ 4) := by
    refine ((hL_big.trans (isBigO_pow_of_le (n := 4) (k := 6) (by norm_num))).add
      ((isBigO_refl (fun s : ℝ ↦ s ^ 4) (𝓝[>] 0)).const_mul_left c_4)).congr'
      ?_ EventuallyEq.rfl
    filter_upwards with s; ring
  have hL_tend : Tendsto L (𝓝[>] 0) (𝓝 0) := by
    have h0_tend : Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) :=
      continuous_id.tendsto 0 |>.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have h0_pow4 : Tendsto (fun s : ℝ ↦ s ^ 4) (𝓝[>] 0) (𝓝 0) := by
      simpa using h0_tend.pow 4
    exact hL_ord4.trans_tendsto h0_pow4
  have hexp_rem : (fun s : ℝ ↦ Real.exp (L s) - (1 + L s)) =O[𝓝[>] 0] (fun s ↦ s ^ 6) := by
    have h8 : (fun s : ℝ ↦ Real.exp (L s) - (1 + L s)) =O[𝓝[>] 0] (fun s ↦ s ^ 8) :=
      ((isBigO_exp_sub_linear.comp_tendsto hL_tend).trans (hL_ord4.pow 2)).congr'
        EventuallyEq.rfl (Eventually.of_forall fun _ ↦ by ring)
    exact h8.trans (isBigO_pow_of_le (n := 6) (k := 8) (by norm_num))
  have hexp_lead : (fun s : ℝ ↦ Real.exp (L s) - 1 - c_4 * s ^ 4) =O[𝓝[>] 0] (fun s ↦ s ^ 6) := by
    refine (hexp_rem.add hL_big).congr' ?_ EventuallyEq.rfl
    filter_upwards with s; ring
  have hRm_sub : (fun s : ℝ ↦ equalPhaseAmp β m s - 1) =O[𝓝[>] 0] (fun s ↦ s ^ 2) := by
    have hlog_ord2 : (fun s : ℝ ↦ Real.log (equalPhaseAmp β m s)) =O[𝓝[>] 0] (fun s ↦ s ^ 2) := by
      refine ((hlog1.trans (isBigO_pow_of_le (n := 2) (k := 4) (by norm_num))).add
        ((isBigO_refl (fun s : ℝ ↦ s ^ 2) (𝓝[>] 0)).const_mul_left (-1 / 2 : ℝ))).congr'
        ?_ EventuallyEq.rfl
      filter_upwards with s; ring
    have hlog_tend : Tendsto (fun s : ℝ ↦ Real.log (equalPhaseAmp β m s)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_log_equalPhaseAmp_nhdsGT_zero hβ1 hm
    have hexp2 : (fun s : ℝ ↦ Real.exp (Real.log (equalPhaseAmp β m s)) -
        (1 + Real.log (equalPhaseAmp β m s))) =O[𝓝[>] 0] (fun s ↦ s ^ 2) := by
      have h4 : (fun s : ℝ ↦ Real.exp (Real.log (equalPhaseAmp β m s)) -
          (1 + Real.log (equalPhaseAmp β m s))) =O[𝓝[>] 0] (fun s ↦ s ^ 4) :=
        ((isBigO_exp_sub_linear.comp_tendsto hlog_tend).trans (hlog_ord2.pow 2)).congr'
          EventuallyEq.rfl (Eventually.of_forall fun _ ↦ by ring)
      exact h4.trans (isBigO_pow_of_le (n := 2) (k := 4) (by norm_num))
    refine (hexp2.add hlog_ord2).congr' ?_ EventuallyEq.rfl
    filter_upwards [Ioo_mem_nhdsGT hs₂_pos] with s hs
    rw [Real.exp_log (hloc1 s hs).1]
    ring
  have hasymp : (fun s : ℝ ↦ equalPhaseAmp β (m + 1) s - equalPhaseAmp β m s - c_4 * s ^ 4)
      =O[𝓝[>] 0] (fun s ↦ s ^ 6) := by
    have ht1_8 : (fun s : ℝ ↦ (equalPhaseAmp β m s - 1) * (Real.exp (L s) - 1 - c_4 * s ^ 4))
        =O[𝓝[>] 0] (fun s ↦ s ^ 8) :=
      (hRm_sub.mul hexp_lead).congr' EventuallyEq.rfl (Eventually.of_forall fun _ ↦ by ring)
    have ht1 := ht1_8.trans (isBigO_pow_of_le (n := 6) (k := 8) (by norm_num))
    have ht2 : (fun s : ℝ ↦ (equalPhaseAmp β m s - 1) * (c_4 * s ^ 4))
        =O[𝓝[>] 0] (fun s ↦ s ^ 6) :=
      (hRm_sub.mul ((isBigO_refl (fun s : ℝ ↦ s ^ 4) (𝓝[>] 0)).const_mul_left c_4)).congr'
        EventuallyEq.rfl (Eventually.of_forall fun _ ↦ by ring)
    refine ((ht1.add ht2).add hexp_lead).congr' ?_ EventuallyEq.rfl
    filter_upwards [Ioo_mem_nhdsGT hs_min_pos] with s hs
    have hR1 := (hloc1 s ⟨hs.1,
      lt_of_lt_of_le hs.2 (le_trans (min_le_left _ _) (min_le_left _ _))⟩).1
    have hR2 := (hloc2 s ⟨hs.1,
      lt_of_lt_of_le hs.2 (le_trans (min_le_left _ _) (min_le_right _ _))⟩).1
    dsimp only [L]
    rw [Real.exp_sub, Real.exp_log hR2, Real.exp_log hR1]
    field_simp [hR1.ne']; ring
  refine ⟨hasymp, ?_⟩
  have hω_pos : 0 < radauFreq β m := radauFreq_pos hβ1 hm
  have hω_lt : radauFreq β m < radauFreq β (m + 1) := by
    have hsq : radauFreq β m ^ 2 < radauFreq β (m + 1) ^ 2 := by
      rw [radauFreq_sq hβ1 m, radauFreq_sq hβ1 (m + 1)]
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
    nlinarith [radauFreq_def β m ▸ Real.sqrt_nonneg ((m : ℝ) * ((m : ℝ) + β)),
      radauFreq_def β (m + 1) ▸ Real.sqrt_nonneg (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + β))]
  have hc4_neg : c_4 < 0 := by
    have h3β : 3 * β + 1 < 0 := by linarith
    have hpow : radauFreq β m ^ 2 < radauFreq β (m + 1) ^ 2 :=
      pow_lt_pow_left₀ hω_lt hω_pos.le (by norm_num)
    have hdiv : 0 < 1 / radauFreq β m ^ 2 - 1 / radauFreq β (m + 1) ^ 2 :=
      sub_pos.mpr (one_div_lt_one_div_of_lt (pow_pos hω_pos 2) hpow)
    dsimp only [c_4]
    nlinarith
  let c : ℝ := -c_4
  have hc_pos : 0 < c := neg_pos.mpr hc4_neg
  obtain ⟨C, hC_ev⟩ := isBigO_iff.mp hasymp
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hC_ev)
  let δ : ℝ := min (δ₀ / 2) (Real.sqrt (c / (2 * max C 1)))
  refine ⟨δ, lt_min (half_pos hδ₀_pos) (Real.sqrt_pos.mpr (by positivity)), fun s hs ↦ ?_⟩
  have hs_δ₀ : s < δ₀ := lt_of_lt_of_le hs.2 (le_trans (min_le_left _ _) (half_lt_self hδ₀_pos).le)
  have hrem := hδ₀ (by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs_δ₀) hs.1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hs.1 6)] at hrem
  have hs_sq : s ^ 2 ≤ c / (2 * max C 1) := by
    have h1 := pow_le_pow_left₀ hs.1.le (le_trans hs.2.le (min_le_right _ _)) 2
    rwa [Real.sq_sqrt (by positivity)] at h1
  have hmax_pos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hCs6 : C * s ^ 6 ≤ c / 2 * s ^ 4 := by
    have h1 : C * s ^ 2 ≤ max C 1 * (c / (2 * max C 1)) :=
      mul_le_mul (le_max_left C 1) hs_sq (sq_nonneg s) hmax_pos.le
    have h2 : max C 1 * (c / (2 * max C 1)) = c / 2 := by field_simp [hmax_pos.ne']
    calc C * s ^ 6 = (C * s ^ 2) * s ^ 4 := by ring
      _ ≤ (c / 2) * s ^ 4 := mul_le_mul_of_nonneg_right (h2 ▸ h1) (pow_nonneg hs.1.le 4)
  have habs := le_abs_self (equalPhaseAmp β (m + 1) s - equalPhaseAmp β m s - c_4 * s ^ 4)
  have hs4_pos : 0 < s ^ 4 := pow_pos hs.1 4
  dsimp only [c] at hc_pos hCs6
  have hc_s4 : (-c_4) / 2 * s ^ 4 < (-c_4) * s ^ 4 := by nlinarith
  linarith

end EqualPhaseSharpness

end Papers.arxiv_2609_13030
