module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicente Vergara, "Normal-Direction Energy
   and Fourier Restriction for Convex Planar Curves", arXiv:2609.20643,
   https://arxiv.org/abs/2609.20643. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_20643/README.md.
-/

public import Papers.arxiv_2609_20643.MaximalCutoff

/-!
# Radius Comparison, Weighted $L^4$ Estimates, and Subendpoint Necessity

This module formalizes Section 3.4 (`30_direct_general_RGM-EN.tex:469-753`) and Headline Theorem
`thm:intro-direct-general` (`10_intro_RGM-EN.tex:88-105`) of `arXiv:2609.20643`:

- `weighted_lintegral_le_of_ball_and_growth`: dyadic annular decomposition reducing global weighted
  estimates to local ball bounds and polynomial energy radius growth.
- `ConvexPlanarCurve.radius_comparison_doubling` (Proposition `prop:radius-comparison-doubling`)
  and `ConvexPlanarCurve.weighted_doubling` (Corollary `cor:weighted-doubling`).
- `ConvexPlanarCurve.radius_comparison_general` (Proposition `prop:radius-comparison-general`)
  and `ConvexPlanarCurve.weighted_general` (Corollary `cor:weighted-general`).
- `ConvexPlanarCurve.weighted_threshold_necessary` and
  `ConvexPlanarCurve.weighted_threshold_necessary_maxOrder`
  (Proposition `prop:weighted-threshold-necessary`).
- `ConvexPlanarCurve.intro_direct_general` (Theorem `thm:intro-direct-general`).

All results are proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open scoped Real ENNReal NNReal Topology InnerProductSpace
open MeasureTheory Set Filter

namespace Papers.arxiv_2609_20643

/-! ### 1. Dyadic Annular Summation Lemma -/

/-- Dyadic annular decomposition: if ball integrals at radius `r ≥ 1` are controlled by `E_fn r`
and `E_fn (λ R) ≲ λ^β E_fn R` with `0 ≤ β < ι`, then the global weighted integral with weight
`(1 + ‖x - x₀‖ / R)^{-ι}` is bounded by a structural multiple of `E_fn R`. -/
theorem weighted_lintegral_le_of_ball_and_growth
    {g : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞} {E_fn : ℝ → ℝ≥0∞}
    {β ι C_ball C_rad R : ℝ} (hβ : 0 ≤ β) (hι : β < ι)
    (hC_ball : 0 < C_ball) (hC_rad : 0 < C_rad) (hR : 1 ≤ R)
    (x₀ : EuclideanSpace ℝ (Fin 2))
    (hball : ∀ r : ℝ, 1 ≤ r → ∫⁻ x in Metric.ball x₀ r, g x ≤ ENNReal.ofReal C_ball * E_fn r)
    (hgrowth : ∀ lam : ℝ, 1 ≤ lam →
      E_fn (lam * R) ≤ ENNReal.ofReal (C_rad * lam ^ β) * E_fn R) :
    ∫⁻ x, g x * ENNReal.ofReal ((1 + ‖x - x₀‖ / R) ^ (-ι)) ≤
      ENNReal.ofReal
        (C_ball * C_rad * ((2 : ℝ) ^ β + (2 : ℝ) ^ (2 * β) / (1 - (2 : ℝ) ^ (β - ι)))) *
        E_fn R := by
  have hRpos : 0 < R := by linarith
  have hι_pos : 0 < ι := lt_of_le_of_lt hβ hι
  set F : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
    fun x ↦ g x * ENNReal.ofReal ((1 + ‖x - x₀‖ / R) ^ (-ι))
  let B₀ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball x₀ (2 * R)
  let A : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun j ↦
    Metric.ball x₀ ((2 : ℝ) ^ (j + 2) * R) \ Metric.ball x₀ ((2 : ℝ) ^ (j + 1) * R)
  have hcov : (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ B₀ ∪ ⋃ j : ℕ, A j := by
    intro x _
    rcases lt_or_ge ‖x - x₀‖ (2 * R) with hlt | hge
    · left
      simpa [B₀, Metric.mem_ball, dist_eq_norm] using hlt
    · right
      set q := ‖x - x₀‖ / (2 * R)
      have hq1 : 1 ≤ q := (one_le_div (by positivity)).mpr hge
      have hq_pos : 0 < q := by positivity
      set j := ⌊Real.logb 2 q⌋₊
      have hj_lo : (j : ℝ) ≤ Real.logb 2 q :=
        Nat.floor_le (Real.logb_nonneg (by norm_num) hq1)
      have hj_hi : Real.logb 2 q < (j : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2_lo : (2 : ℝ) ^ j ≤ q := by
        rw [← Real.rpow_natCast]
        exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hj_lo).trans_eq
          (Real.rpow_logb (by norm_num) (by norm_num) hq_pos)
      have h2_hi : q < (2 : ℝ) ^ (j + 1) := by
        rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
        exact (Real.rpow_logb (by norm_num) (by norm_num) hq_pos).symm.trans_lt
          (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hj_hi)
      rw [Set.mem_iUnion]
      refine ⟨j, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        have hm := mul_lt_mul_of_pos_right h2_hi (by positivity : 0 < 2 * R)
        rwa [div_mul_cancel₀ _ (by positivity),
          show (2 : ℝ) ^ (j + 1) * (2 * R) = (2 : ℝ) ^ (j + 2) * R by ring] at hm
      · rw [Metric.mem_ball, dist_eq_norm, not_lt]
        have hm := mul_le_mul_of_nonneg_right h2_lo (by positivity : 0 ≤ 2 * R)
        rwa [div_mul_cancel₀ _ (by positivity),
          show (2 : ℝ) ^ j * (2 * R) = (2 : ℝ) ^ (j + 1) * R by ring] at hm
  have hB₀_bd : ∫⁻ x in B₀, F x ≤
      ENNReal.ofReal (C_ball * C_rad * (2 : ℝ) ^ β) * E_fn R := by
    have hpw : ∀ x, F x ≤ g x := fun x ↦ by
      dsimp [F]
      have hw : (1 + ‖x - x₀‖ / R) ^ (-ι) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos
          (by linarith [div_nonneg (norm_nonneg (x - x₀)) hRpos.le]) (by linarith)
      calc g x * ENNReal.ofReal ((1 + ‖x - x₀‖ / R) ^ (-ι))
          ≤ g x * ENNReal.ofReal 1 :=
            mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hw) zero_le
        _ = g x := by rw [ENNReal.ofReal_one, mul_one]
    calc ∫⁻ x in B₀, F x
        ≤ ∫⁻ x in B₀, g x := lintegral_mono hpw
      _ ≤ ENNReal.ofReal C_ball * E_fn (2 * R) := hball (2 * R) (by linarith)
      _ ≤ ENNReal.ofReal C_ball * (ENNReal.ofReal (C_rad * (2 : ℝ) ^ β) * E_fn R) :=
          mul_le_mul_of_nonneg_left (hgrowth 2 (by norm_num)) zero_le
      _ = ENNReal.ofReal (C_ball * C_rad * (2 : ℝ) ^ β) * E_fn R := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hC_ball.le, mul_assoc]
  set r_geo := (2 : ℝ) ^ (β - ι)
  have hr_pos : 0 < r_geo := Real.rpow_pos_of_pos two_pos _
  have hr_lt1 : r_geo < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hAj_bd : ∀ j : ℕ, ∫⁻ x in A j, F x ≤
      ENNReal.ofReal (C_ball * C_rad * (2 : ℝ) ^ (2 * β)) *
        (ENNReal.ofReal r_geo) ^ j * E_fn R := by
    intro j
    have hAj_meas : MeasurableSet (A j) :=
      Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet
    have hpw : ∀ x ∈ A j,
        F x ≤ ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-ι)) * g x := by
      intro x hx
      dsimp [F]
      rw [mul_comm]
      have hx_lo : (2 : ℝ) ^ (j + 1) * R ≤ ‖x - x₀‖ := by
        have := hx.2
        rwa [Metric.mem_ball, dist_eq_norm, not_lt] at this
      have hdiv_ge : (2 : ℝ) ^ j ≤ 1 + ‖x - x₀‖ / R := by
        have h1 : (2 : ℝ) ^ (j + 1) ≤ ‖x - x₀‖ / R := (le_div_iff₀ hRpos).mpr hx_lo
        have h2 : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j + 1) :=
          pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)
        linarith
      have hw : (1 + ‖x - x₀‖ / R) ^ (-ι) ≤ ((2 : ℝ) ^ j) ^ (-ι) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hdiv_ge (by linarith)
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hw) zero_le
    have h2j2_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 2) :=
      one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have halg_j : ((2 : ℝ) ^ j) ^ (-ι) * (C_ball * (C_rad * ((2 : ℝ) ^ (j + 2)) ^ β)) =
        (C_ball * C_rad * (2 : ℝ) ^ (2 * β)) * r_geo ^ j := by
      have h1 : ((2 : ℝ) ^ j) ^ (-ι) = (2 : ℝ) ^ ((j : ℝ) * (-ι)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
      have h2 : ((2 : ℝ) ^ (j + 2)) ^ β = (2 : ℝ) ^ ((2 : ℝ) * β + (j : ℝ) * β) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
        congr 1; push_cast; ring
      have h3 : r_geo ^ j = (2 : ℝ) ^ ((j : ℝ) * (β - ι)) := by
        dsimp [r_geo]
        rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, mul_comm]
      rw [h1, h2, h3, Real.rpow_add two_pos]
      have hcomb : (2 : ℝ) ^ ((j : ℝ) * (-ι)) * (2 : ℝ) ^ ((j : ℝ) * β) =
          (2 : ℝ) ^ ((j : ℝ) * (β - ι)) := by
        rw [← Real.rpow_add two_pos]; congr 1; ring
      calc (2 : ℝ) ^ ((j : ℝ) * (-ι)) *
            (C_ball * (C_rad * ((2 : ℝ) ^ ((2 : ℝ) * β) * (2 : ℝ) ^ ((j : ℝ) * β))))
          = (C_ball * C_rad * (2 : ℝ) ^ ((2 : ℝ) * β)) *
              ((2 : ℝ) ^ ((j : ℝ) * (-ι)) * (2 : ℝ) ^ ((j : ℝ) * β)) := by ring
        _ = (C_ball * C_rad * (2 : ℝ) ^ (2 * β)) * (2 : ℝ) ^ ((j : ℝ) * (β - ι)) := by
            rw [hcomb]
    calc ∫⁻ x in A j, F x
        ≤ ∫⁻ x in A j, ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-ι)) * g x :=
          setLIntegral_mono' hAj_meas hpw
      _ ≤ ∫⁻ x in Metric.ball x₀ ((2 : ℝ) ^ (j + 2) * R),
            ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-ι)) * g x :=
          lintegral_mono_set Set.sdiff_subset
      _ = ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-ι)) *
            ∫⁻ x in Metric.ball x₀ ((2 : ℝ) ^ (j + 2) * R), g x :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-ι)) *
            (ENNReal.ofReal C_ball * E_fn ((2 : ℝ) ^ (j + 2) * R)) :=
          mul_le_mul_of_nonneg_left (hball _ (by nlinarith)) zero_le
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-ι)) *
            (ENNReal.ofReal C_ball *
              (ENNReal.ofReal (C_rad * ((2 : ℝ) ^ (j + 2)) ^ β) * E_fn R)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hgrowth _ h2j2_ge1) zero_le) zero_le
      _ = ENNReal.ofReal (C_ball * C_rad * (2 : ℝ) ^ (2 * β)) *
            (ENNReal.ofReal r_geo) ^ j * E_fn R := by
          rw [← mul_assoc, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity),
            mul_assoc (((2 : ℝ) ^ j) ^ (-ι)), halg_j,
            ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_pow hr_pos.le j]
  have hsum_bd : ∑' j : ℕ, ∫⁻ x in A j, F x ≤
      ENNReal.ofReal (C_ball * C_rad * ((2 : ℝ) ^ (2 * β) / (1 - r_geo))) * E_fn R := by
    calc ∑' j : ℕ, ∫⁻ x in A j, F x
        ≤ ∑' j : ℕ, ENNReal.ofReal (C_ball * C_rad * (2 : ℝ) ^ (2 * β)) *
            (ENNReal.ofReal r_geo) ^ j * E_fn R := tsum_le_tsum hAj_bd
      _ = ENNReal.ofReal (C_ball * C_rad * (2 : ℝ) ^ (2 * β)) *
            (∑' j : ℕ, (ENNReal.ofReal r_geo) ^ j) * E_fn R := by
          simp_rw [mul_assoc]
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ← mul_assoc]
      _ = ENNReal.ofReal (C_ball * C_rad * ((2 : ℝ) ^ (2 * β) / (1 - r_geo))) * E_fn R := by
          have hsub : 1 - ENNReal.ofReal r_geo = ENNReal.ofReal (1 - r_geo) := by
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hr_pos.le]
          rw [ENNReal.tsum_geometric, hsub, ← ENNReal.ofReal_inv_of_pos (by linarith),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
  calc ∫⁻ x, F x
      = ∫⁻ x in Set.univ, F x := by rw [Measure.restrict_univ]
    _ ≤ ∫⁻ x in B₀ ∪ ⋃ j : ℕ, A j, F x := lintegral_mono_set hcov
    _ ≤ (∫⁻ x in B₀, F x) + ∫⁻ x in ⋃ j : ℕ, A j, F x := lintegral_union_le _ _ _
    _ ≤ (∫⁻ x in B₀, F x) + ∑' j : ℕ, ∫⁻ x in A j, F x :=
        add_le_add le_rfl (lintegral_iUnion_le _ _)
    _ ≤ ENNReal.ofReal (C_ball * C_rad * (2 : ℝ) ^ β) * E_fn R +
          ENNReal.ofReal (C_ball * C_rad * ((2 : ℝ) ^ (2 * β) / (1 - r_geo))) * E_fn R :=
        add_le_add hB₀_bd hsum_bd
    _ = ENNReal.ofReal
          (C_ball * C_rad * ((2 : ℝ) ^ β + (2 : ℝ) ^ (2 * β) / (1 - r_geo))) * E_fn R := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity)
          (mul_nonneg (by positivity) (div_nonneg (by positivity) (by linarith)))]
        congr 2; ring


/-! ### 2. Radius Comparison and Weighted Estimates (Doubling & Finite-Type) -/

namespace ConvexPlanarCurve

private lemma ae_mem_carrier_surfaceMeasure (Γ : ConvexPlanarCurve) :
    ∀ᵐ ξ ∂Γ.surfaceMeasure, ξ ∈ Γ.carrier := by
  have hcl : IsClosed Γ.carrier := by
    rw [carrier_def]
    exact (isCompact_Icc.image_of_continuousOn
      (Γ.continuousOn_pos.mono Γ.Icc_subset_paramDomain)).isClosed
  rw [ae_iff]
  change Γ.surfaceMeasure Γ.carrierᶜ = 0
  rw [surfaceMeasure_def,
    Measure.map_apply_of_aemeasurable Γ.aemeasurable_pos hcl.measurableSet.compl,
    arcLengthMeasure_def, Measure.restrict_apply' measurableSet_Icc]
  have hempty : Γ.pos ⁻¹' Γ.carrierᶜ ∩ Set.Icc 0 Γ.length = ∅ := by
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false]
    rintro ⟨hnot, ht⟩
    exact hnot (by rw [carrier_def]; exact ⟨t, ht, rfl⟩)
  rw [hempty, measure_empty]

private lemma generalEnergy_le_of_cutoff_ge (Γ : ConvexPlanarCurve) {R R' c_mul : ℝ}
    (hR : 0 < R) (hc_mul : 0 < c_mul) (hc_le1 : c_mul ≤ 1)
    (hcut : ∀ ξ ∈ Γ.carrier, c_mul * Γ.terminalCutoff R ξ ≤ Γ.terminalCutoff R' ξ)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) :
    Γ.generalEnergy R' f ≤ ENNReal.ofReal c_mul⁻¹ * Γ.generalEnergy R f := by
  rw [generalEnergy_def, generalEnergy_def, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_mem_carrier_surfaceMeasure Γ] with ξ hξ
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_mem_carrier_surfaceMeasure Γ] with η hη
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc_mul.le)]
  apply ENNReal.ofReal_le_ofReal
  have hmax_ge : c_mul * max (Γ.terminalCutoff R ξ) (Γ.terminalCutoff R η) ≤
      max (Γ.terminalCutoff R' ξ) (Γ.terminalCutoff R' η) := by
    rw [mul_max_of_nonneg _ _ hc_mul.le]
    exact max_le_max (hcut ξ hξ) (hcut η hη)
  have hnorm_ge : c_mul * ‖Γ.gaussMap ξ - Γ.gaussMap η‖ ≤ ‖Γ.gaussMap ξ - Γ.gaussMap η‖ :=
    mul_le_of_le_one_left (norm_nonneg _) hc_le1
  have hden_pos : 0 < ‖Γ.gaussMap ξ - Γ.gaussMap η‖ +
      max (Γ.terminalCutoff R ξ) (Γ.terminalCutoff R η) :=
    add_pos_of_nonneg_of_pos (norm_nonneg _)
      (lt_of_lt_of_le (Γ.terminalCutoff_pos hR hξ) (le_max_left _ _))
  have hden_cmp : c_mul * (‖Γ.gaussMap ξ - Γ.gaussMap η‖ +
        max (Γ.terminalCutoff R ξ) (Γ.terminalCutoff R η)) ≤
      ‖Γ.gaussMap ξ - Γ.gaussMap η‖ +
        max (Γ.terminalCutoff R' ξ) (Γ.terminalCutoff R' η) := by linarith
  have hmul_eq : c_mul⁻¹ * (‖f ξ‖ ^ 2 * ‖f η‖ ^ 2 /
        (‖Γ.gaussMap ξ - Γ.gaussMap η‖ +
          max (Γ.terminalCutoff R ξ) (Γ.terminalCutoff R η))) =
      ‖f ξ‖ ^ 2 * ‖f η‖ ^ 2 /
        (c_mul * (‖Γ.gaussMap ξ - Γ.gaussMap η‖ +
          max (Γ.terminalCutoff R ξ) (Γ.terminalCutoff R η))) := by
    field_simp
  rw [hmul_eq]
  exact div_le_div_of_nonneg_left (by positivity) (mul_pos hc_mul hden_pos) hden_cmp

/-- Unified derivation of terminal-cutoff and energy radius comparison from polynomial lower growth
of the turning measure. -/
private theorem radius_comparison_of_lower_growth (Γ : ConvexPlanarCurve)
    {Q r_cap c_lg : ℝ} (hQ : 0 ≤ Q) (hr_cap : 0 < r_cap) (hc_lg : 0 < c_lg)
    (hgrowth : ∀ ξ ∈ Γ.carrier, ∀ r' r : ℝ, 0 < r' → r' ≤ r → r ≤ r_cap →
      c_lg * (r' / r) ^ Q ≤
        (Γ.turningMeasure (Γ.intrinsicBall ξ r')).toReal /
          (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal) :
    let β := Q / (Q + 1)
    ∃ c_rad C_rad : ℝ, 0 < c_rad ∧ 0 < C_rad ∧
      (∀ {R lam : ℝ}, 1 ≤ R → 1 ≤ lam → ∀ ξ ∈ Γ.carrier,
        c_rad * lam ^ (-β) * Γ.terminalCutoff R ξ ≤ Γ.terminalCutoff (lam * R) ξ) ∧
      (∀ {R lam : ℝ}, 1 ≤ R → 1 ≤ lam → ∀ f : EuclideanSpace ℝ (Fin 2) → ℂ,
        Γ.generalEnergy (lam * R) f ≤
          ENNReal.ofReal (C_rad * lam ^ β) * Γ.generalEnergy R f) := by
  dsimp only
  set β := Q / (Q + 1)
  have hQ1_pos : 0 < Q + 1 := by linarith
  have hβ_nn : 0 ≤ β := div_nonneg hQ hQ1_pos.le
  set r₀ := min r_cap Γ.structuralRadius
  have hr₀_pos : 0 < r₀ := lt_min hr_cap Γ.structuralRadius_pos
  obtain ⟨m₀, hm₀_pos, hm₀⟩ := Γ.exists_pos_le_terminalProd hr₀_pos
    (by linarith [min_le_right r_cap Γ.structuralRadius, Γ.structuralRadius_pos])
  set R_thr := max Γ.terminalThreshold m₀⁻¹
  have hR_thr_ge : Γ.terminalThreshold ≤ R_thr := le_max_left _ _
  have hR_thr_ge1 : 1 ≤ R_thr := Γ.one_le_terminalThreshold.trans hR_thr_ge
  have hR_thr_pos : 0 < R_thr := by linarith
  have hscale_le_cap : ∀ {R : ℝ}, R_thr ≤ R → ∀ ξ ∈ Γ.carrier,
      Γ.terminalScale R ξ ≤ r_cap := by
    intro R hR ξ hξ
    have hspec := Γ.terminalScale_spec_of_ge (hR_thr_ge.trans hR) hξ
    have hm₀_inv : m₀⁻¹ ≤ R := (le_max_right _ _).trans hR
    have hinv_le : R⁻¹ ≤ m₀ := by
      simpa using (inv_le_comm₀ (by linarith : 0 < R) hm₀_pos).mpr hm₀_inv
    have hprod_le : Γ.terminalProd ξ (Γ.terminalScale R ξ) ≤ Γ.terminalProd ξ r₀ :=
      hspec.2.2.le.trans (hinv_le.trans (hm₀ ξ hξ))
    have hr_le_r₀ : Γ.terminalScale R ξ ≤ r₀ := by
      by_contra hgt
      push Not at hgt
      have hstrict := Γ.strictMonoOn_terminalProd hξ
        ⟨hr₀_pos.le, (min_le_right _ _).trans (by linarith [Γ.structuralRadius_pos])⟩
        ⟨hspec.1.le, hspec.2.1.trans (by linarith [Γ.structuralRadius_pos])⟩ hgt
      dsimp only at hstrict
      linarith
    exact hr_le_r₀.trans (min_le_left _ _)
  set c₀ := min 1 c_lg
  have hc₀_pos : 0 < c₀ := lt_min zero_lt_one hc_lg
  have hc₀_le1 : c₀ ≤ 1 := min_le_left _ _
  set c_high := c₀ ^ (1 / (Q + 1))
  have hc_high_pos : 0 < c_high := Real.rpow_pos_of_pos hc₀_pos _
  have hc_high_le1 : c_high ≤ 1 := Real.rpow_le_one hc₀_pos.le hc₀_le1 (by positivity)
  have hhigh_case : ∀ {R lam : ℝ}, R_thr ≤ R → 1 ≤ lam → ∀ ξ ∈ Γ.carrier,
      c_high * lam ^ (-β) * Γ.terminalCutoff R ξ ≤ Γ.terminalCutoff (lam * R) ξ := by
    intro R lam hR hlam ξ hξ
    have hRpos : 0 < R := lt_of_lt_of_le hR_thr_pos hR
    have hlam_pos : 0 < lam := by linarith
    have hlamR_ge : R ≤ lam * R := le_mul_of_one_le_left hRpos.le hlam
    set r₁ := Γ.terminalScale R ξ
    set r₂ := Γ.terminalScale (lam * R) ξ
    have hr₁_pos : 0 < r₁ := Γ.terminalScale_pos R hξ
    have hr₂_pos : 0 < r₂ := Γ.terminalScale_pos (lam * R) hξ
    have hr₂_le_r₁ : r₂ ≤ r₁ := Γ.terminalScale_antitone hξ hlamR_ge
    have hr₁_cap : r₁ ≤ r_cap := hscale_le_cap hR ξ hξ
    have hp₁ := Γ.terminalProd_terminalScale_eq (hR_thr_ge.trans hR) hξ
    have hp₂ := Γ.terminalProd_terminalScale_eq (hR_thr_ge.trans (hR.trans hlamR_ge)) hξ
    rw [terminalProd_def] at hp₁ hp₂
    set μ₁ := (Γ.turningMeasure (Γ.intrinsicBall ξ r₁)).toReal
    set μ₂ := (Γ.turningMeasure (Γ.intrinsicBall ξ r₂)).toReal
    have hμ₁_pos : 0 < μ₁ := ENNReal.toReal_pos
      (Γ.turningMeasure_intrinsicBall_pos_of_pos hξ hr₁_pos).ne' (Γ.turningMeasure_ne_top _)
    have hlg_step : c₀ * (r₂ / r₁) ^ Q ≤ μ₂ / μ₁ :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _)
        (Real.rpow_nonneg (div_nonneg hr₂_pos.le hr₁_pos.le) _)).trans
        (hgrowth ξ hξ r₂ r₁ hr₂_pos hr₂_le_r₁ hr₁_cap)
    have hprod_ratio : (r₂ / r₁) * (μ₂ / μ₁) = lam⁻¹ := by
      calc (r₂ / r₁) * (μ₂ / μ₁) = (r₂ * μ₂) / (r₁ * μ₁) := by ring
        _ = (lam * R)⁻¹ / R⁻¹ := by rw [hp₁, hp₂]
        _ = lam⁻¹ := by field_simp
    have hpow_le : (r₂ / r₁) ^ (Q + 1) ≤ (c₀ * lam)⁻¹ := by
      have hm := mul_le_mul_of_nonneg_left hlg_step (div_nonneg hr₂_pos.le hr₁_pos.le)
      rw [hprod_ratio] at hm
      have h1 : c₀ * (r₂ / r₁) ^ (Q + 1) ≤ lam⁻¹ := by
        rw [Real.rpow_add_one (div_pos hr₂_pos hr₁_pos).ne' Q]
        linarith
      rw [mul_inv]
      exact (le_inv_mul_iff₀' hc₀_pos).mpr (by linarith)
    have hr_ratio_le : r₂ / r₁ ≤ (c_high * lam ^ (1 / (Q + 1)))⁻¹ := by
      have hrp := Real.rpow_le_rpow
        (Real.rpow_nonneg (div_nonneg hr₂_pos.le hr₁_pos.le) _) hpow_le
        (by positivity : 0 ≤ 1 / (Q + 1))
      rw [← Real.rpow_mul (div_nonneg hr₂_pos.le hr₁_pos.le),
        mul_one_div_cancel hQ1_pos.ne', Real.rpow_one,
        Real.inv_rpow (by positivity), Real.mul_rpow hc₀_pos.le hlam_pos.le] at hrp
      exact hrp
    have hr₁_div_r₂ : c_high * lam ^ (1 / (Q + 1)) ≤ r₁ / r₂ := by
      have hi := inv_anti₀ (div_pos hr₂_pos hr₁_pos) hr_ratio_le
      rwa [inv_inv, inv_div] at hi
    have hexp_eq : lam⁻¹ * lam ^ (1 / (Q + 1)) = lam ^ (-β) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hlam_pos]
      congr 1; dsimp [β]; field_simp; ring
    rw [terminalCutoff_def, terminalCutoff_def]
    calc c_high * lam ^ (-β) * (R⁻¹ / r₁)
        = (lam⁻¹ * R⁻¹ / r₁) * (c_high * lam ^ (1 / (Q + 1))) := by
          rw [← hexp_eq]; ring
      _ ≤ (lam⁻¹ * R⁻¹ / r₁) * (r₁ / r₂) :=
          mul_le_mul_of_nonneg_left hr₁_div_r₂ (by positivity)
      _ = (lam * R)⁻¹ / r₂ := by rw [mul_inv]; field_simp
  have hξ₀_ex : ∃ ξ₀, ξ₀ ∈ Γ.carrier :=
    ⟨Γ.pos 0, by rw [carrier_def]; exact ⟨0, ⟨le_rfl, Γ.length_pos.le⟩, rfl⟩⟩
  obtain ⟨ξ₀, hξ₀⟩ := hξ₀_ex
  set M_tot := (Γ.turningMeasure Set.univ).toReal
  have hM_tot_pos : 0 < M_tot := by
    have hlt := Γ.turningMeasure_intrinsicBall_pos_of_pos hξ₀ Γ.structuralRadius_pos
    have hle : Γ.turningMeasure (Γ.intrinsicBall ξ₀ Γ.structuralRadius) ≤
        Γ.turningMeasure Set.univ := measure_mono (Set.subset_univ _)
    exact ENNReal.toReal_pos (lt_of_lt_of_le hlt hle).ne' (Γ.turningMeasure_ne_top _)
  have hlow_bounds : ∀ {S : ℝ}, 1 ≤ S → S ≤ R_thr → ∀ ξ ∈ Γ.carrier,
      R_thr⁻¹ / Γ.structuralRadius ≤ Γ.terminalCutoff S ξ ∧
        Γ.terminalCutoff S ξ ≤ R_thr * M_tot := by
    intro S hS1 hS2 ξ hξ
    have hSpos : 0 < S := by linarith
    refine ⟨?_, ?_⟩
    · exact (div_le_div_of_nonneg_right (inv_anti₀ hSpos hS2) Γ.structuralRadius_pos.le).trans
        (Γ.terminalCutoff_ge hSpos hξ)
    · have hmax_le : max S Γ.terminalThreshold ≤ R_thr := max_le hS2 hR_thr_ge
      have hsc_lo : (R_thr * M_tot)⁻¹ ≤ Γ.terminalScale S ξ :=
        (inv_anti₀ (mul_pos (lt_of_lt_of_le zero_lt_one
          (Γ.one_le_terminalThreshold.trans (le_max_right S _))) hM_tot_pos)
          (mul_le_mul_of_nonneg_right hmax_le hM_tot_pos.le)).trans
          (Γ.terminalScale_ge_inv_mul S hξ)
      rw [terminalCutoff_def]
      calc S⁻¹ / Γ.terminalScale S ξ
          ≤ 1 / (R_thr * M_tot)⁻¹ := div_le_div₀ zero_le_one (inv_le_one_of_one_le₀ hS1)
              (by positivity) hsc_lo
        _ = R_thr * M_tot := by rw [one_div, inv_inv]
  set c_low := min 1 ((R_thr⁻¹ / Γ.structuralRadius) / (R_thr * M_tot))
  have hc_low_pos : 0 < c_low := lt_min zero_lt_one
    (div_pos (div_pos (inv_pos.mpr hR_thr_pos) Γ.structuralRadius_pos) (by positivity))
  have hc_low_le1 : c_low ≤ 1 := min_le_left _ _
  have hlow_cmp : ∀ {S₁ S₂ : ℝ}, 1 ≤ S₁ → S₁ ≤ R_thr → 1 ≤ S₂ → S₂ ≤ R_thr →
      ∀ ξ ∈ Γ.carrier, c_low * Γ.terminalCutoff S₁ ξ ≤ Γ.terminalCutoff S₂ ξ := by
    intro S₁ S₂ hS1a hS1b hS2a hS2b ξ hξ
    have hRM_pos : 0 < R_thr * M_tot := mul_pos hR_thr_pos hM_tot_pos
    have hq_nn : 0 ≤ (R_thr⁻¹ / Γ.structuralRadius) / (R_thr * M_tot) :=
      div_nonneg (div_nonneg (inv_nonneg.mpr hR_thr_pos.le) Γ.structuralRadius_pos.le) hRM_pos.le
    calc c_low * Γ.terminalCutoff S₁ ξ
        ≤ ((R_thr⁻¹ / Γ.structuralRadius) / (R_thr * M_tot)) * (R_thr * M_tot) :=
          mul_le_mul (min_le_right _ _) (hlow_bounds hS1a hS1b ξ hξ).2
            (Γ.terminalCutoff_pos (by linarith) hξ).le hq_nn
      _ = R_thr⁻¹ / Γ.structuralRadius := div_mul_cancel₀ _ hRM_pos.ne'
      _ ≤ Γ.terminalCutoff S₂ ξ := (hlow_bounds hS2a hS2b ξ hξ).1
  set c_rad := c_high * c_low
  have hc_rad_pos : 0 < c_rad := mul_pos hc_high_pos hc_low_pos
  have hc_rad_le1 : c_rad ≤ 1 :=
    (mul_le_of_le_one_right hc_high_pos.le hc_low_le1).trans hc_high_le1
  have hcut_all : ∀ {R lam : ℝ}, 1 ≤ R → 1 ≤ lam → ∀ ξ ∈ Γ.carrier,
      c_rad * lam ^ (-β) * Γ.terminalCutoff R ξ ≤ Γ.terminalCutoff (lam * R) ξ := by
    intro R lam hR hlam ξ hξ
    have hRpos : 0 < R := by linarith
    rcases le_or_gt R_thr R with hge | hlt
    · have hcr : c_rad ≤ c_high := mul_le_of_le_one_right hc_high_pos.le hc_low_le1
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcr (by positivity))
        (Γ.terminalCutoff_pos hRpos hξ).le).trans (hhigh_case hge hlam ξ hξ)
    · rcases le_or_gt (lam * R) R_thr with hlam_le | hlam_gt
      · have hcr : c_rad ≤ c_low := mul_le_of_le_one_left hc_low_pos.le hc_high_le1
        have hlp : lam ^ (-β) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hlam (by linarith)
        have h1 : c_rad * lam ^ (-β) ≤ c_low := (mul_le_of_le_one_right hc_rad_pos.le hlp).trans hcr
        exact (mul_le_mul_of_nonneg_right h1 (Γ.terminalCutoff_pos hRpos hξ).le).trans
          (hlow_cmp hR hlt.le (one_le_mul_of_one_le_of_one_le hlam hR) hlam_le ξ hξ)
      · set lam' := (lam * R) / R_thr
        have hlam'_ge1 : 1 ≤ lam' := (one_le_div hR_thr_pos).mpr hlam_gt.le
        have hlam'_le : lam' ≤ lam := by
          dsimp [lam']
          rw [mul_div_assoc]
          exact mul_le_of_le_one_right (by linarith) ((div_le_one hR_thr_pos).mpr hlt.le)
        have hlp : lam ^ (-β) ≤ lam' ^ (-β) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hlam'_le (by linarith)
        have heq_prod : lam' * R_thr = lam * R := div_mul_cancel₀ _ hR_thr_pos.ne'
        calc c_rad * lam ^ (-β) * Γ.terminalCutoff R ξ
            = c_high * lam ^ (-β) * (c_low * Γ.terminalCutoff R ξ) := by dsimp [c_rad]; ring
          _ ≤ c_high * lam' ^ (-β) * Γ.terminalCutoff R_thr ξ := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hlp hc_high_pos.le)
                (hlow_cmp hR hlt.le hR_thr_ge1 le_rfl ξ hξ)
                (mul_nonneg hc_low_pos.le (Γ.terminalCutoff_pos hRpos hξ).le)
                (by positivity)
          _ ≤ Γ.terminalCutoff (lam' * R_thr) ξ := hhigh_case le_rfl hlam'_ge1 ξ hξ
          _ = Γ.terminalCutoff (lam * R) ξ := by rw [heq_prod]
  refine ⟨c_rad, c_rad⁻¹, hc_rad_pos, inv_pos.mpr hc_rad_pos, hcut_all,
    fun {R lam} hR hlam f ↦ ?_⟩
  have hlam_pos : 0 < lam := by linarith
  have hc_mul_pos : 0 < c_rad * lam ^ (-β) := mul_pos hc_rad_pos (Real.rpow_pos_of_pos hlam_pos _)
  have hc_mul_le1 : c_rad * lam ^ (-β) ≤ 1 :=
    (mul_le_of_le_one_right hc_rad_pos.le
      (Real.rpow_le_one_of_one_le_of_nonpos hlam (by linarith))).trans hc_rad_le1
  have hinv_eq : (c_rad * lam ^ (-β))⁻¹ = c_rad⁻¹ * lam ^ β := by
    rw [mul_inv, Real.rpow_neg hlam_pos.le, inv_inv]
  simpa [hinv_eq] using Γ.generalEnergy_le_of_cutoff_ge (by linarith) hc_mul_pos hc_mul_le1
    (hcut_all hR hlam) f

/-- Proposition `prop:radius-comparison-doubling` (`30_direct_general_RGM-EN.tex:472-542`):
if `Γ.IsLocallyDoubling D`, then with $\beta_D = \frac{\log_2 D}{\log_2 D + 1}$, for all
$R \ge 1$, $\lambda \ge 1$, $\xi \in \Gamma$, and $f : \mathbb{R}^2 \to \mathbb{C}$:
1. $\rho_{\lambda R}(\xi) \gtrsim_{\Gamma, D} \lambda^{-\beta_D} \rho_R(\xi)$;
2. $\mathcal{E}_{\lambda R}^\Gamma(f) \lesssim_{\Gamma, D}
   \lambda^{\beta_D} \mathcal{E}_R^\Gamma(f)$. -/
theorem radius_comparison_doubling (Γ : ConvexPlanarCurve) {D : ℝ}
    (hD : Γ.IsLocallyDoubling D) :
    let β_D := Real.logb 2 D / (Real.logb 2 D + 1)
    ∃ c_rad C_rad : ℝ, 0 < c_rad ∧ 0 < C_rad ∧
      (∀ {R lam : ℝ}, 1 ≤ R → 1 ≤ lam → ∀ ξ ∈ Γ.carrier,
        c_rad * lam ^ (-β_D) * Γ.terminalCutoff R ξ ≤ Γ.terminalCutoff (lam * R) ξ) ∧
      (∀ {R lam : ℝ}, 1 ≤ R → 1 ≤ lam → ∀ f : EuclideanSpace ℝ (Fin 2) → ℂ,
        Γ.generalEnergy (lam * R) f ≤
          ENNReal.ofReal (C_rad * lam ^ β_D) * Γ.generalEnergy R f) := by
  have hD1 : 1 ≤ D := (Γ.isLocallyDoubling_iff D).mp hD |>.1
  have hQ : 0 ≤ Real.logb 2 D := Real.logb_nonneg (by norm_num) hD1
  have hpos_Dinv : 0 < D⁻¹ := inv_pos.mpr (lt_of_lt_of_le zero_lt_one hD1)
  exact Γ.radius_comparison_of_lower_growth hQ
    (mul_pos two_pos Γ.structuralRadius_pos) hpos_Dinv (Γ.doubling_lower_growth hD)

/-- Corollary `cor:weighted-doubling` (`30_direct_general_RGM-EN.tex:544-563`):
if `Γ.IsLocallyDoubling D` and $\iota > \beta_D = \frac{\log_2 D}{\log_2 D + 1}$, then
$\int_{\mathbb{R}^2} |E_\Gamma f(x)|^4 (1 + |x - x_0| / R)^{-\iota}\,dx \lesssim_{\Gamma, D, \iota}
\mathcal{E}_R^\Gamma(f)$ uniformly in $R \ge 1$ and $x_0 \in \mathbb{R}^2$. -/
theorem weighted_doubling (Γ : ConvexPlanarCurve) {D ι : ℝ}
    (hD : Γ.IsLocallyDoubling D)
    (hι : Real.logb 2 D / (Real.logb 2 D + 1) < ι) :
    ∃ C_wt > 0, ∀ {R : ℝ}, 1 ≤ R → ∀ (x₀ : EuclideanSpace ℝ (Fin 2))
      {f : EuclideanSpace ℝ (Fin 2) → ℂ},
      AEStronglyMeasurable f Γ.surfaceMeasure →
      ∫⁻ x, ENNReal.ofReal (‖Γ.extensionOp f x‖ ^ 4) *
          ENNReal.ofReal ((1 + ‖x - x₀‖ / R) ^ (-ι)) ≤
        ENNReal.ofReal C_wt * Γ.generalEnergy R f := by
  set β_D := Real.logb 2 D / (Real.logb 2 D + 1)
  have hD1 : 1 ≤ D := (Γ.isLocallyDoubling_iff D).mp hD |>.1
  have hQ : 0 ≤ Real.logb 2 D := Real.logb_nonneg (by norm_num) hD1
  have hβ_nn : 0 ≤ β_D := div_nonneg hQ (by linarith)
  obtain ⟨C_ball, hC_ball, hball⟩ := Γ.direct_general_ball hD
  obtain ⟨_, C_rad, _, hC_rad, _, hrad⟩ := Γ.radius_comparison_doubling hD
  have hr_lt1 : (2 : ℝ) ^ (β_D - ι) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set C_wt := C_ball * C_rad *
    ((2 : ℝ) ^ β_D + (2 : ℝ) ^ (2 * β_D) / (1 - (2 : ℝ) ^ (β_D - ι)))
  have hsum_pos : 0 < (2 : ℝ) ^ β_D + (2 : ℝ) ^ (2 * β_D) / (1 - (2 : ℝ) ^ (β_D - ι)) :=
    add_pos (Real.rpow_pos_of_pos two_pos _)
      (div_pos (Real.rpow_pos_of_pos two_pos _) (by linarith))
  refine ⟨C_wt, mul_pos (mul_pos hC_ball hC_rad) hsum_pos, fun {R} hR x₀ {f} hf ↦ ?_⟩
  exact weighted_lintegral_le_of_ball_and_growth hβ_nn hι hC_ball hC_rad hR x₀
    (fun r hr ↦ hball hr x₀ hf) (fun lam hlam ↦ hrad hR hlam f)

/-- Proposition `prop:radius-comparison-general` (`30_direct_general_RGM-EN.tex:565-638`):
for quantitative finite-type data `T : Γ.QuantitativeFiniteTypeData`, with
$\beta_* = \frac{m_* + 1}{m_* + 2}$, for all $R \ge 1$, $\lambda \ge 1$, $\xi \in \Gamma$, and
$f : \mathbb{R}^2 \to \mathbb{C}$:
1. $\rho_{\lambda R}(\xi) \gtrsim_{\Gamma, \mathfrak{T}} \lambda^{-\beta_*} \rho_R(\xi)$;
2. $\mathcal{E}_{\lambda R}^\Gamma(f) \lesssim_{\Gamma, \mathfrak{T}} \lambda^{\beta_*}
   \mathcal{E}_R^\Gamma(f)$. -/
theorem radius_comparison_general (Γ : ConvexPlanarCurve)
    (T : Γ.QuantitativeFiniteTypeData) :
    let β_star := ((T.mStar : ℝ) + 1) / ((T.mStar : ℝ) + 2)
    ∃ c_rad C_rad : ℝ, 0 < c_rad ∧ 0 < C_rad ∧
      (∀ {R lam : ℝ}, 1 ≤ R → 1 ≤ lam → ∀ ξ ∈ Γ.carrier,
        c_rad * lam ^ (-β_star) * Γ.terminalCutoff R ξ ≤ Γ.terminalCutoff (lam * R) ξ) ∧
      (∀ {R lam : ℝ}, 1 ≤ R → 1 ≤ lam → ∀ f : EuclideanSpace ℝ (Fin 2) → ℂ,
        Γ.generalEnergy (lam * R) f ≤
          ENNReal.ofReal (C_rad * lam ^ β_star) * Γ.generalEnergy R f) := by
  obtain ⟨r_lg, c_lg, hr_lg, _, hc_lg, hlg_all⟩ :=
    ConvexPlanarCurve.finiteType_lower_growth T.mStar T.rFt_pos T.one_le_aFt
  have hlg := hlg_all Γ T rfl rfl rfl
  have hQ : 0 ≤ (T.mStar : ℝ) + 1 := by positivity
  have hlg_rpow : ∀ ξ ∈ Γ.carrier, ∀ r' r : ℝ, 0 < r' → r' ≤ r → r ≤ r_lg →
      c_lg * (r' / r) ^ ((T.mStar : ℝ) + 1) ≤
        (Γ.turningMeasure (Γ.intrinsicBall ξ r')).toReal /
          (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal := by
    intro ξ hξ r' r hr'0 hrr hr_le
    have hcast : ((T.mStar + 1 : ℕ) : ℝ) = (T.mStar : ℝ) + 1 := by push_cast; ring
    rw [← hcast, Real.rpow_natCast]
    exact hlg ξ hξ r' r hr'0 hrr hr_le
  have hres := Γ.radius_comparison_of_lower_growth hQ hr_lg hc_lg hlg_rpow
  simpa [show ((T.mStar : ℝ) + 1 + 1) = (T.mStar : ℝ) + 2 by ring] using hres

/-- Corollary `cor:weighted-general` (`30_direct_general_RGM-EN.tex:640-652`):
for `T : Γ.QuantitativeFiniteTypeData` and $\iota > \beta_* = \frac{m_* + 1}{m_* + 2}$,
$\int_{\mathbb{R}^2} |E_\Gamma f(x)|^4 (1 + |x - x_0| / R)^{-\iota}\,dx
\lesssim_{\Gamma, \mathfrak{T}, \iota} \mathcal{E}_R^\Gamma(f)$ uniformly in $R \ge 1$ and
$x_0 \in \mathbb{R}^2$. -/
theorem weighted_general (Γ : ConvexPlanarCurve)
    (T : Γ.QuantitativeFiniteTypeData) {ι : ℝ}
    (hι : ((T.mStar : ℝ) + 1) / ((T.mStar : ℝ) + 2) < ι) :
    ∃ C_wt > 0, ∀ {R : ℝ}, 1 ≤ R → ∀ (x₀ : EuclideanSpace ℝ (Fin 2))
      {f : EuclideanSpace ℝ (Fin 2) → ℂ},
      AEStronglyMeasurable f Γ.surfaceMeasure →
      ∫⁻ x, ENNReal.ofReal (‖Γ.extensionOp f x‖ ^ 4) *
          ENNReal.ofReal ((1 + ‖x - x₀‖ / R) ^ (-ι)) ≤
        ENNReal.ofReal C_wt * Γ.generalEnergy R f := by
  set β_star := ((T.mStar : ℝ) + 1) / ((T.mStar : ℝ) + 2)
  have hβ_nn : 0 ≤ β_star := by dsimp [β_star]; positivity
  obtain ⟨D, _, hD⟩ := Γ.isLocallyDoubling_of_quantitativeFiniteTypeData T
  obtain ⟨C_ball, hC_ball, hball⟩ := Γ.direct_general_ball hD
  obtain ⟨_, C_rad, _, hC_rad, _, hrad⟩ := Γ.radius_comparison_general T
  have hr_lt1 : (2 : ℝ) ^ (β_star - ι) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set C_wt := C_ball * C_rad *
    ((2 : ℝ) ^ β_star + (2 : ℝ) ^ (2 * β_star) / (1 - (2 : ℝ) ^ (β_star - ι)))
  have hsum_pos :
      0 < (2 : ℝ) ^ β_star + (2 : ℝ) ^ (2 * β_star) / (1 - (2 : ℝ) ^ (β_star - ι)) :=
    add_pos (Real.rpow_pos_of_pos two_pos _)
      (div_pos (Real.rpow_pos_of_pos two_pos _) (by linarith))
  refine ⟨C_wt, mul_pos (mul_pos hC_ball hC_rad) hsum_pos, fun {R} hR x₀ {f} hf ↦ ?_⟩
  exact weighted_lintegral_le_of_ball_and_growth hβ_nn hι hC_ball hC_rad hR x₀
    (fun r hr ↦ hball hr x₀ hf) (fun lam hlam ↦ hrad hR hlam f)

/-- Tightened quantitative finite-type data replacing `T.mStar` by the exact maximal vanishing
order `T.maxOrder` (`30_direct_general_RGM-EN.tex:751`). -/
def QuantitativeFiniteTypeData.withTightMaxOrder {Γ : ConvexPlanarCurve}
    (T : Γ.QuantitativeFiniteTypeData) : Γ.QuantitativeFiniteTypeData where
  nStar := T.nStar
  mStar := T.maxOrder
  rFt := T.rFt
  aFt := T.aFt
  rFt_pos := T.rFt_pos
  eight_mul_rFt_le := T.eight_mul_rFt_le
  one_le_aFt := T.one_le_aFt
  nFlat := T.nFlat
  nFlat_le := T.nFlat_le
  flatPoint := T.flatPoint
  order := T.order
  flatPoint_mem := T.flatPoint_mem
  zeroSet_eq := T.zeroSet_eq
  pairwiseDisjoint_balls := T.pairwiseDisjoint_balls
  order_bounds := fun j ↦ ⟨(T.order_bounds j).1, T.order_le_maxOrder j⟩
  curvature_near_flat := T.curvature_near_flat
  curvature_away := T.curvature_away

/-! ### 3. Subendpoint Necessity of the Weighted Threshold (`prop:weighted-threshold-necessary`) -/

private lemma generalEnergy_le_mass_sq_mul (Γ : ConvexPlanarCurve) {R₀ : ℝ} (hR₀ : 0 < R₀)
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : AEStronglyMeasurable f Γ.surfaceMeasure) :
    Γ.generalEnergy R₀ f ≤
      ENNReal.ofReal (Γ.structuralRadius * R₀) *
        (∫⁻ ξ, ENNReal.ofReal (‖f ξ‖ ^ 2) ∂Γ.surfaceMeasure) ^ 2 := by
  set ρ_min := R₀⁻¹ / Γ.structuralRadius
  have hρ_pos : 0 < ρ_min := div_pos (inv_pos.mpr hR₀) Γ.structuralRadius_pos
  have hinv_eq : ρ_min⁻¹ = Γ.structuralRadius * R₀ := by
    dsimp [ρ_min]; rw [inv_div, div_inv_eq_mul]
  have hfm : AEMeasurable (fun ξ ↦ ENNReal.ofReal (‖f ξ‖ ^ 2)) Γ.surfaceMeasure :=
    (hf.norm.pow 2).aemeasurable.ennreal_ofReal
  have h1 : Γ.generalEnergy R₀ f ≤
      ∫⁻ ξ, ∫⁻ η,
        ENNReal.ofReal ρ_min⁻¹ * ENNReal.ofReal (‖f ξ‖ ^ 2) * ENNReal.ofReal (‖f η‖ ^ 2)
        ∂Γ.surfaceMeasure ∂Γ.surfaceMeasure := by
    rw [generalEnergy_def]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_mem_carrier_surfaceMeasure Γ] with ξ hξ
    refine lintegral_mono_ae ?_
    filter_upwards [ae_mem_carrier_surfaceMeasure Γ] with η _
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hden_ge : ρ_min ≤ ‖Γ.gaussMap ξ - Γ.gaussMap η‖ +
        max (Γ.terminalCutoff R₀ ξ) (Γ.terminalCutoff R₀ η) :=
      (Γ.terminalCutoff_ge hR₀ hξ).trans
        ((le_max_left _ _).trans (le_add_of_nonneg_left (norm_nonneg _)))
    rw [div_eq_mul_inv, mul_comm _ (_⁻¹), mul_assoc]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hρ_pos hden_ge) (by positivity)
  calc Γ.generalEnergy R₀ f
      ≤ ∫⁻ ξ, ∫⁻ η,
          (ENNReal.ofReal ρ_min⁻¹ * ENNReal.ofReal (‖f ξ‖ ^ 2)) * ENNReal.ofReal (‖f η‖ ^ 2)
          ∂Γ.surfaceMeasure ∂Γ.surfaceMeasure := h1
    _ = ∫⁻ ξ, (ENNReal.ofReal ρ_min⁻¹ * ENNReal.ofReal (‖f ξ‖ ^ 2)) *
          (∫⁻ η, ENNReal.ofReal (‖f η‖ ^ 2) ∂Γ.surfaceMeasure) ∂Γ.surfaceMeasure := by
        refine lintegral_congr fun ξ ↦ ?_
        exact lintegral_const_mul'' _ hfm
    _ = ENNReal.ofReal (Γ.structuralRadius * R₀) *
          (∫⁻ ξ, ENNReal.ofReal (‖f ξ‖ ^ 2) ∂Γ.surfaceMeasure) ^ 2 := by
        simp_rw [mul_assoc]
        rw [lintegral_const_mul'' _ (hfm.mul_const _), lintegral_mul_const'' _ hfm, sq, hinv_eq]

/-- Proposition `prop:weighted-threshold-necessary` (One-sided local form,
`30_direct_general_RGM-EN.tex:654-750`): if on one side of $t_0 \in [0, L]$ the curvature satisfies
$\kappa(t_0 \pm u) \le C_\kappa u^m$ for $0 \le u \le u_0$ ($m \ge 0$), then for every $R_0 > 0$,
every center $x_0 \in \mathbb{R}^2$, every $\iota < \frac{m + 1}{m + 2}$, every candidate constant
$C > 0$, and every arbitrarily small support radius $r_{\mathrm{supp}} > 0$, there exists an
integrable test function $f$ supported in $B_\Gamma(\gamma(t_0), r_{\mathrm{supp}})$ with
$\|f\|_{L^2(\sigma)} = 1$ and finite energy $\mathcal{E}_{R_0}^\Gamma(f) < \infty$ violating
$\int_{\mathbb{R}^2} |E_\Gamma f(x)|^4 (1 + |x - x_0| / R_0)^{-\iota}\,dx \le
C\,\mathcal{E}_{R_0}^\Gamma(f)$. -/
theorem weighted_threshold_necessary (Γ : ConvexPlanarCurve)
    {t₀ u₀ m C_κ R₀ ι : ℝ}
    (ht₀ : t₀ ∈ Set.Icc 0 Γ.length) (hu₀ : 0 < u₀) (hm : 0 ≤ m) (hC_κ : 0 < C_κ)
    (hside : (t₀ + u₀ ≤ Γ.length ∧ ∀ u ∈ Set.Icc 0 u₀, Γ.curvature (t₀ + u) ≤ C_κ * u ^ m) ∨
      (0 ≤ t₀ - u₀ ∧ ∀ u ∈ Set.Icc 0 u₀, Γ.curvature (t₀ - u) ≤ C_κ * u ^ m))
    (hR₀ : 0 < R₀) (x₀ : EuclideanSpace ℝ (Fin 2))
    (hι : ι < (m + 1) / (m + 2)) :
    ∀ (C r_supp : ℝ), 0 < C → 0 < r_supp →
      ∃ f : EuclideanSpace ℝ (Fin 2) → ℂ,
        Integrable f Γ.surfaceMeasure ∧
        (∀ ξ, ξ ∉ Γ.intrinsicBall (Γ.pos t₀) r_supp → f ξ = 0) ∧
        (∫⁻ ξ, ENNReal.ofReal (‖f ξ‖ ^ 2) ∂Γ.surfaceMeasure = 1) ∧
        Γ.generalEnergy R₀ f ≤ ENNReal.ofReal (Γ.structuralRadius * R₀) ∧
        ENNReal.ofReal C * Γ.generalEnergy R₀ f <
          ∫⁻ x, ENNReal.ofReal (‖Γ.extensionOp f x‖ ^ 4) *
            ENNReal.ofReal ((1 + ‖x - x₀‖ / R₀) ^ (-ι)) := by
  intro C r_supp hC hr_supp
  set A := max 1 (C_κ / 2)
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set c₁ := (24 * A)⁻¹
  set c₂ := (48 * A)⁻¹
  have hc₁_pos : 0 < c₁ := by positivity
  have hc₂_pos : 0 < c₂ := by positivity
  set ι_pos := max 0 ι
  have hι_pos_nn : 0 ≤ ι_pos := le_max_left _ _
  have hm2_pos : 0 < m + 2 := by linarith
  have hι_pos_lt : ι_pos < (m + 1) / (m + 2) :=
    max_lt (div_pos (by linarith) hm2_pos) hι
  set p_exp := (m + 1) - (m + 2) * ι_pos
  have hp_pos : 0 < p_exp := by
    have := (lt_div_iff₀ hm2_pos).mp hι_pos_lt
    dsimp [p_exp]; linarith
  set M₀ := 1 + ‖x₀‖ / R₀ + (c₁ + 2 * c₂) / R₀
  have hM₀_pos : 0 < M₀ := by dsimp [M₀]; positivity
  set K_low := (c₁ * c₂ / 8) * M₀ ^ (-ι_pos)
  have hK_low_pos : 0 < K_low := mul_pos (by positivity) (Real.rpow_pos_of_pos hM₀_pos _)
  set target := C * (Γ.structuralRadius * R₀) + 1
  have htarget_pos : 0 < target := by
    have := mul_pos hC (mul_pos Γ.structuralRadius_pos hR₀)
    dsimp [target]; linarith
  set B := max 2 ((target / K_low) ^ (1 / p_exp) + 1)
  have hB_pos : 0 < B := lt_of_lt_of_le two_pos (le_max_left _ _)
  set ε := min (min u₀ 1) (min (r_supp / 2) B⁻¹)
  have hε_pos : 0 < ε :=
    lt_min (lt_min hu₀ zero_lt_one) (lt_min (half_pos hr_supp) (inv_pos.mpr hB_pos))
  have hε_le_u₀ : ε ≤ u₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hε_le1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hε_lt_supp : ε < r_supp :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hr_supp)
  have hε_le_Binv : ε ≤ B⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  have hsubarc : ∃ a b : ℝ, b - a = ε ∧ Set.Icc a b ⊆ Set.Icc 0 Γ.length ∧
      (∀ s ∈ Set.Icc a b, |s - t₀| ≤ ε) ∧
      (∀ s ∈ Set.Icc a b, Γ.curvature s ≤ C_κ * ε ^ m) := by
    rcases hside with ⟨hL, hc⟩ | ⟨h0, hc⟩
    · refine ⟨t₀, t₀ + ε, by ring,
        fun s hs ↦ ⟨ht₀.1.trans hs.1, hs.2.trans (by linarith)⟩,
        fun s hs ↦ abs_sub_le_iff.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩,
        fun s hs ↦ ?_⟩
      have hu_mem : s - t₀ ∈ Set.Icc 0 u₀ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have h1 := hc (s - t₀) hu_mem
      rw [add_sub_cancel] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hu_mem.1 (by linarith [hs.2]) hm) hC_κ.le)
    · refine ⟨t₀ - ε, t₀, by ring,
        fun s hs ↦ ⟨(by linarith : 0 ≤ t₀ - ε).trans hs.1, hs.2.trans ht₀.2⟩,
        fun s hs ↦ abs_sub_le_iff.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩,
        fun s hs ↦ ?_⟩
      have hu_mem : t₀ - s ∈ Set.Icc 0 u₀ := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have h1 := hc (t₀ - s) hu_mem
      rw [sub_sub_cancel] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hu_mem.1 (by linarith [hs.1]) hm) hC_κ.le)
  obtain ⟨a, b, hba_eq, hIcc, hdist_ab, hcurv_ab⟩ := hsubarc
  have hab : a < b := sub_pos.mp (hba_eq.symm ▸ hε_pos)
  have hang_le : (b - a) * (Γ.angle b - Γ.angle a) ≤ C_κ * ε ^ (m + 2) := by
    have htm : ENNReal.ofReal (Γ.angle b - Γ.angle a) ≤
        ENNReal.ofReal (C_κ * ε ^ m * (b - a)) := by
      rw [← Γ.paramTurningMeasure_Icc (hIcc ⟨le_rfl, hab.le⟩).1 hab.le (hIcc ⟨hab.le, le_rfl⟩).2,
        paramTurningMeasure_def, arcLengthMeasure_def, withDensity_apply _ measurableSet_Icc,
        Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_left.mpr hIcc]
      calc ∫⁻ s in Set.Icc a b, ENNReal.ofReal (Γ.curvature s)
          ≤ ∫⁻ _s in Set.Icc a b, ENNReal.ofReal (C_κ * ε ^ m) :=
            setLIntegral_mono' measurableSet_Icc fun s hs ↦ ENNReal.ofReal_le_ofReal (hcurv_ab s hs)
        _ = ENNReal.ofReal (C_κ * ε ^ m * (b - a)) := by
            rw [setLIntegral_const, Real.volume_Icc,
              ← ENNReal.ofReal_mul (mul_nonneg hC_κ.le (Real.rpow_nonneg hε_pos.le _))]
    have hang_real : Γ.angle b - Γ.angle a ≤ C_κ * ε ^ m * (b - a) :=
      (ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (mul_nonneg hC_κ.le (Real.rpow_nonneg hε_pos.le _)) (sub_pos.mpr hab).le)).mp
        htm
    have hm_mul := mul_le_mul_of_nonneg_left hang_real (sub_pos.mpr hab).le
    rw [hba_eq] at hm_mul ⊢
    calc ε * (Γ.angle b - Γ.angle a) ≤ ε * (C_κ * ε ^ m * ε) := hm_mul
      _ = C_κ * (ε ^ m * ε ^ (2 : ℝ)) := by rw [Real.rpow_two]; ring
      _ = C_κ * ε ^ (m + 2) := by rw [← Real.rpow_add hε_pos]
  obtain ⟨hf_int, hf_supp_ab, hf_mass, hf_pt⟩ :=
    Γ.subarc_constant_test_lower_bound hab hIcc (Real.rpow_pos_of_pos hε_pos (m + 2))
      hC_κ.le zero_le_one hang_le
  set f_ε := Γ.subarcTestFn a b 1
  have hf_supp_ball : ∀ ξ, ξ ∉ Γ.intrinsicBall (Γ.pos t₀) r_supp → f_ε ξ = 0 := by
    intro ξ hnot_ball
    refine hf_supp_ab ξ fun hmem ↦ hnot_ball ?_
    rcases hmem with ⟨s, hs, rfl⟩
    rw [intrinsicBall_def, Set.mem_ofPred_eq, Γ.intrinsicDist_comm]
    refine ⟨by rw [carrier_def]; exact ⟨s, hIcc hs, rfl⟩, ?_⟩
    exact lt_of_le_of_lt
      ((Γ.intrinsicDist_pos_le_abs (Γ.Icc_subset_paramDomain (hIcc hs))
        (Γ.Icc_subset_paramDomain ht₀)).trans (hdist_ab s hs))
      hε_lt_supp
  have hf_mass1 : ∫⁻ ξ, ENNReal.ofReal (‖f_ε ξ‖ ^ 2) ∂Γ.surfaceMeasure = 1 := by
    simpa using hf_mass
  have hf_energy : Γ.generalEnergy R₀ f_ε ≤ ENNReal.ofReal (Γ.structuralRadius * R₀) := by
    have h := Γ.generalEnergy_le_mass_sq_mul hR₀ hf_int.aestronglyMeasurable
    rwa [hf_mass1, one_pow, mul_one] at h
  set θ_ε := Γ.angle ((a + b) / 2)
  let Rect := rotatedRect θ_ε
    (Set.Icc (-(c₁ * ε⁻¹)) (c₁ * ε⁻¹))
    (Set.Icc (c₂ * ε ^ (-(m + 2))) (2 * c₂ * ε ^ (-(m + 2))))
  have hRect_meas : MeasurableSet Rect :=
    measurableSet_rotatedRect _ measurableSet_Icc measurableSet_Icc
  have hRect_vol : volume Rect = ENNReal.ofReal (2 * c₁ * c₂ * ε ^ (-(m + 3))) := by
    rw [volume_rotatedRect_eq, Real.volume_Icc, Real.volume_Icc]
    have h1 : c₁ * ε⁻¹ - -(c₁ * ε⁻¹) = 2 * c₁ * ε⁻¹ := by ring
    have h2 : 2 * c₂ * ε ^ (-(m + 2)) - c₂ * ε ^ (-(m + 2)) = c₂ * ε ^ (-(m + 2)) := by ring
    have hexp : ε⁻¹ * ε ^ (-(m + 2)) = ε ^ (-(m + 3)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hε_pos]
      congr 1; ring
    rw [h1, h2, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    calc (2 * c₁ * ε⁻¹) * (c₂ * ε ^ (-(m + 2)))
        = 2 * c₁ * c₂ * (ε⁻¹ * ε ^ (-(m + 2))) := by ring
      _ = 2 * c₁ * c₂ * ε ^ (-(m + 3)) := by rw [hexp]
  have hpw_rect : ∀ x ∈ Rect,
      ENNReal.ofReal ((ε ^ 2 / 16) * (M₀ ^ (-ι_pos) * ε ^ ((m + 2) * ι_pos))) ≤
        ENNReal.ofReal (‖Γ.extensionOp f_ε x‖ ^ 4) *
          ENNReal.ofReal ((1 + ‖x - x₀‖ / R₀) ^ (-ι)) := by
    intro x hx
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_rotatedRect_elim hx
    rw [← ENNReal.ofReal_mul (pow_nonneg (norm_nonneg _) 4)]
    apply ENNReal.ofReal_le_ofReal
    have hu_abs : |u| ≤ (24 * A)⁻¹ * (b - a)⁻¹ := by
      rw [hba_eq]; exact abs_le.mpr hu
    have hv_pos : 0 ≤ v := le_trans (by positivity) hv.1
    have hv_abs : |v| ≤ (24 * A)⁻¹ * (ε ^ (m + 2))⁻¹ := by
      rw [abs_of_nonneg hv_pos, ← Real.rpow_neg hε_pos.le]
      exact hv.2.trans_eq (by dsimp [c₂]; ring)
    have hE_lo : ε ^ 2 / 16 ≤
        ‖Γ.extensionOp f_ε (rotatedLinMap θ_ε (planeVec u v))‖ ^ 4 := by
      have h1 := hf_pt u v hu_abs hv_abs
      rwa [hba_eq, mul_one] at h1
    have h1_le_em2 : 1 ≤ ε ^ (-(m + 2)) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hε_pos hε_le1 (by linarith : -(m + 2) ≤ 0)
    have heinv_le_em2 : ε⁻¹ ≤ ε ^ (-(m + 2)) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge hε_pos hε_le1 (by linarith : -(m + 2) ≤ -1)
    have hnorm_uv : ‖rotatedLinMap θ_ε (planeVec u v)‖ ≤ (c₁ + 2 * c₂) * ε ^ (-(m + 2)) := by
      rw [norm_rotatedLinMap_apply]
      have htri : ‖planeVec u v‖ ≤ |u| + |v| := by
        have hsq : ‖planeVec u v‖ ^ 2 ≤ (|u| + |v|) ^ 2 := by
          rw [norm_sq_fin2, planeVec_zero, planeVec_one]
          nlinarith [sq_abs u, sq_abs v, mul_nonneg (abs_nonneg u) (abs_nonneg v)]
        exact (sq_le_sq₀ (norm_nonneg _) (add_nonneg (abs_nonneg u) (abs_nonneg v))).mp hsq
      have hu' : |u| ≤ c₁ * ε ^ (-(m + 2)) :=
        (abs_le.mpr hu).trans (mul_le_mul_of_nonneg_left heinv_le_em2 hc₁_pos.le)
      have hv' : |v| ≤ 2 * c₂ * ε ^ (-(m + 2)) := by
        rw [abs_of_nonneg hv_pos]; exact hv.2
      linarith
    have hbase_hi : 1 + ‖rotatedLinMap θ_ε (planeVec u v) - x₀‖ / R₀ ≤
        M₀ * ε ^ (-(m + 2)) := by
      have htr : ‖rotatedLinMap θ_ε (planeVec u v) - x₀‖ ≤
          ‖rotatedLinMap θ_ε (planeVec u v)‖ + ‖x₀‖ := norm_sub_le _ _
      have hdiv : ‖rotatedLinMap θ_ε (planeVec u v) - x₀‖ / R₀ ≤
          (c₁ + 2 * c₂) / R₀ * ε ^ (-(m + 2)) + ‖x₀‖ / R₀ := by
        calc ‖rotatedLinMap θ_ε (planeVec u v) - x₀‖ / R₀
            ≤ ((c₁ + 2 * c₂) * ε ^ (-(m + 2)) + ‖x₀‖) / R₀ :=
              div_le_div_of_nonneg_right (htr.trans (by linarith)) hR₀.le
          _ = (c₁ + 2 * c₂) / R₀ * ε ^ (-(m + 2)) + ‖x₀‖ / R₀ := by ring
      have h1x : 1 + ‖x₀‖ / R₀ ≤ (1 + ‖x₀‖ / R₀) * ε ^ (-(m + 2)) :=
        le_mul_of_one_le_right (by positivity) h1_le_em2
      dsimp [M₀]; linarith
    have hw_lo : M₀ ^ (-ι_pos) * ε ^ ((m + 2) * ι_pos) ≤
        (1 + ‖rotatedLinMap θ_ε (planeVec u v) - x₀‖ / R₀) ^ (-ι) := by
      have hb_ge1 : 1 ≤ 1 + ‖rotatedLinMap θ_ε (planeVec u v) - x₀‖ / R₀ :=
        le_add_of_nonneg_right (div_nonneg (norm_nonneg _) hR₀.le)
      have hw1 : (M₀ * ε ^ (-(m + 2))) ^ (-ι_pos) ≤
          (1 + ‖rotatedLinMap θ_ε (planeVec u v) - x₀‖ / R₀) ^ (-ι_pos) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hbase_hi (neg_nonpos.mpr hι_pos_nn)
      have hw2 : (1 + ‖rotatedLinMap θ_ε (planeVec u v) - x₀‖ / R₀) ^ (-ι_pos) ≤
          (1 + ‖rotatedLinMap θ_ε (planeVec u v) - x₀‖ / R₀) ^ (-ι) :=
        Real.rpow_le_rpow_of_exponent_le hb_ge1 (neg_le_neg (le_max_right 0 ι))
      rw [Real.mul_rpow hM₀_pos.le (Real.rpow_nonneg hε_pos.le _),
        ← Real.rpow_mul hε_pos.le, show -(m + 2) * -ι_pos = (m + 2) * ι_pos by ring] at hw1
      exact hw1.trans hw2
    exact mul_le_mul hE_lo hw_lo (by positivity) (pow_nonneg (norm_nonneg _) 4)
  have hint_lo : ENNReal.ofReal (K_low * (ε⁻¹) ^ p_exp) ≤
      ∫⁻ x, ENNReal.ofReal (‖Γ.extensionOp f_ε x‖ ^ 4) *
        ENNReal.ofReal ((1 + ‖x - x₀‖ / R₀) ^ (-ι)) := by
    have hexp_prod : ((ε ^ 2 / 16) * (M₀ ^ (-ι_pos) * ε ^ ((m + 2) * ι_pos))) *
        (2 * c₁ * c₂ * ε ^ (-(m + 3))) = K_low * (ε⁻¹) ^ p_exp := by
      have he1 : ε ^ 2 * ε ^ ((m + 2) * ι_pos) * ε ^ (-(m + 3)) = (ε⁻¹) ^ p_exp := by
        rw [← Real.rpow_two, ← Real.rpow_add hε_pos, ← Real.rpow_add hε_pos,
          Real.inv_rpow hε_pos.le, ← Real.rpow_neg hε_pos.le]
        congr 1; dsimp [p_exp]; ring
      dsimp [K_low]
      calc ((ε ^ 2 / 16) * (M₀ ^ (-ι_pos) * ε ^ ((m + 2) * ι_pos))) *
            (2 * c₁ * c₂ * ε ^ (-(m + 3)))
          = (c₁ * c₂ / 8) * M₀ ^ (-ι_pos) *
              (ε ^ 2 * ε ^ ((m + 2) * ι_pos) * ε ^ (-(m + 3))) := by ring
        _ = (c₁ * c₂ / 8) * M₀ ^ (-ι_pos) * (ε⁻¹) ^ p_exp := by rw [he1]
    calc ENNReal.ofReal (K_low * (ε⁻¹) ^ p_exp)
        = ENNReal.ofReal ((ε ^ 2 / 16) * (M₀ ^ (-ι_pos) * ε ^ ((m + 2) * ι_pos))) *
            volume Rect := by
          rw [hRect_vol, ← ENNReal.ofReal_mul (by positivity), hexp_prod]
      _ = ∫⁻ _x in Rect,
            ENNReal.ofReal ((ε ^ 2 / 16) * (M₀ ^ (-ι_pos) * ε ^ ((m + 2) * ι_pos))) := by
          rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ x in Rect, ENNReal.ofReal (‖Γ.extensionOp f_ε x‖ ^ 4) *
            ENNReal.ofReal ((1 + ‖x - x₀‖ / R₀) ^ (-ι)) :=
          setLIntegral_mono' hRect_meas hpw_rect
      _ ≤ ∫⁻ x, ENNReal.ofReal (‖Γ.extensionOp f_ε x‖ ^ 4) *
            ENNReal.ofReal ((1 + ‖x - x₀‖ / R₀) ^ (-ι)) :=
          setLIntegral_le_lintegral _ _
  have hstrict_gt : C * (Γ.structuralRadius * R₀) < K_low * (ε⁻¹) ^ p_exp := by
    have hB_le : B ≤ ε⁻¹ := by
      simpa using inv_anti₀ hε_pos hε_le_Binv
    have hB_gt : (target / K_low) ^ (1 / p_exp) < B :=
      lt_of_lt_of_le (by linarith) (le_max_right 2 _)
    have hp_B : target / K_low < B ^ p_exp := by
      have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) hB_gt hp_pos
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one] at h1
    have hp_e : B ^ p_exp ≤ (ε⁻¹) ^ p_exp := Real.rpow_le_rpow hB_pos.le hB_le hp_pos.le
    have hmul := mul_lt_mul_of_pos_left (lt_of_lt_of_le hp_B hp_e) hK_low_pos
    rw [mul_div_cancel₀ _ hK_low_pos.ne'] at hmul
    dsimp [target] at hmul; linarith
  refine ⟨f_ε, hf_int, hf_supp_ball, hf_mass1, hf_energy, ?_⟩
  calc ENNReal.ofReal C * Γ.generalEnergy R₀ f_ε
      ≤ ENNReal.ofReal C * ENNReal.ofReal (Γ.structuralRadius * R₀) :=
        mul_le_mul_of_nonneg_left hf_energy zero_le
    _ = ENNReal.ofReal (C * (Γ.structuralRadius * R₀)) := (ENNReal.ofReal_mul hC.le).symm
    _ < ENNReal.ofReal (K_low * (ε⁻¹) ^ p_exp) :=
        ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr hstrict_gt
    _ ≤ ∫⁻ x, ENNReal.ofReal (‖Γ.extensionOp f_ε x‖ ^ 4) *
          ENNReal.ofReal ((1 + ‖x - x₀‖ / R₀) ^ (-ι)) := hint_lo

/-- Proposition `prop:weighted-threshold-necessary` (Finite-type curve form,
`30_direct_general_RGM-EN.tex:669-679`): for a curve `Γ` equipped with `T :
Γ.QuantitativeFiniteTypeData`, if $\iota < \beta_{\max}(\Gamma) = \frac{m_{\max}(\Gamma) + 1}
{m_{\max}(\Gamma) + 2}$, then for every $R_0 > 0$, every center $x_0 \in \mathbb{R}^2$, and every
$C > 0$, there exists an integrable test function $f$ on $\Gamma$ with $\|f\|_{L^2(\sigma)} = 1$
violating the global weighted inequality at scale $R_0$. -/
theorem weighted_threshold_necessary_maxOrder (Γ : ConvexPlanarCurve)
    (T : Γ.QuantitativeFiniteTypeData) {R₀ ι : ℝ} (hR₀ : 0 < R₀)
    (x₀ : EuclideanSpace ℝ (Fin 2))
    (hι : ι < ((T.maxOrder : ℝ) + 1) / ((T.maxOrder : ℝ) + 2)) :
    ∀ C > 0, ∃ f : EuclideanSpace ℝ (Fin 2) → ℂ,
      Integrable f Γ.surfaceMeasure ∧
      (∫⁻ ξ, ENNReal.ofReal (‖f ξ‖ ^ 2) ∂Γ.surfaceMeasure = 1) ∧
      ENNReal.ofReal C * Γ.generalEnergy R₀ f <
        ∫⁻ x, ENNReal.ofReal (‖Γ.extensionOp f x‖ ^ 4) *
          ENNReal.ofReal ((1 + ‖x - x₀‖ / R₀) ^ (-ι)) := by
  intro C hC
  rcases Nat.eq_zero_or_pos T.nFlat with h0 | hpos_flat
  · have hm0 : T.maxOrder = 0 := T.maxOrder_eq_zero_of_isEmpty h0
    rw [hm0] at hι
    push_cast at hι
    have hside : 0 + Γ.length ≤ Γ.length ∧
        ∀ u ∈ Set.Icc 0 Γ.length, Γ.curvature (0 + u) ≤ T.aFt * u ^ (0 : ℝ) := by
      refine ⟨by ring_nf; exact le_rfl, fun u hu ↦ ?_⟩
      rw [zero_add, Real.rpow_zero, mul_one, ← Γ.curvatureAt_pos hu]
      exact (T.curvature_away (Γ.pos u) (by rw [carrier_def]; exact ⟨u, hu, rfl⟩)
        fun j ↦ Fin.elim0 (h0 ▸ j)).2
    obtain ⟨f, hf_int, _, hf_m, _, hviol⟩ :=
      Γ.weighted_threshold_necessary ⟨le_rfl, Γ.length_pos.le⟩ Γ.length_pos le_rfl T.aFt_pos
        (Or.inl hside) hR₀ x₀ hι C 1 hC zero_lt_one
    exact ⟨f, hf_int, hf_m, hviol⟩
  · have hne : (Finset.univ : Finset (Fin T.nFlat)).Nonempty :=
      ⟨⟨0, hpos_flat⟩, Finset.mem_univ _⟩
    obtain ⟨j₀, _, hj₀_eq⟩ := Finset.exists_mem_eq_sup Finset.univ hne T.order
    have hmax_eq : T.order j₀ = T.maxOrder := by
      rw [QuantitativeFiniteTypeData.maxOrder_def, hj₀_eq]
    set ζ := T.flatPoint j₀
    have hζ : ζ ∈ Γ.carrier := T.flatPoint_mem j₀
    set t₀ := Γ.paramOf ζ
    have ht₀ : t₀ ∈ Set.Icc 0 Γ.length := Γ.paramOf_mem_Icc hζ
    have hpos_t₀ : Γ.pos t₀ = ζ := Γ.pos_paramOf hζ
    set u₀ := T.rFt
    have hu₀ : 0 < u₀ := T.rFt_pos
    have h8u₀ : 8 * u₀ ≤ Γ.length := T.eight_mul_rFt_le
    have hcurv_at : ∀ s ∈ Set.Icc 0 Γ.length, |s - t₀| ≤ u₀ →
        Γ.curvature s ≤ T.aFt * |s - t₀| ^ (T.maxOrder : ℝ) := by
      intro s hs hdist
      have hd_le : Γ.intrinsicDist (Γ.pos s) ζ ≤ |s - t₀| := by
        rw [← hpos_t₀]
        exact Γ.intrinsicDist_pos_le_abs (Γ.Icc_subset_paramDomain hs)
          (Γ.Icc_subset_paramDomain ht₀)
      have hmem_ball : Γ.pos s ∈ Γ.intrinsicBall ζ (4 * T.rFt) := by
        rw [intrinsicBall_def, Set.mem_ofPred_eq, Γ.intrinsicDist_comm]
        exact ⟨by rw [carrier_def]; exact ⟨s, hs, rfl⟩, by linarith⟩
      rw [← Γ.curvatureAt_pos hs, ← hmax_eq, Real.rpow_natCast]
      exact (T.curvature_near_flat j₀ (Γ.pos s) hmem_ball).2.trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by rw [intrinsicDist_def]; exact Γ.paramDist_nonneg _ _) hd_le _)
          T.aFt_pos.le)
    have hside : (t₀ + u₀ ≤ Γ.length ∧
        ∀ u ∈ Set.Icc 0 u₀, Γ.curvature (t₀ + u) ≤ T.aFt * u ^ (T.maxOrder : ℝ)) ∨
      (0 ≤ t₀ - u₀ ∧
        ∀ u ∈ Set.Icc 0 u₀, Γ.curvature (t₀ - u) ≤ T.aFt * u ^ (T.maxOrder : ℝ)) := by
      rcases le_or_gt t₀ (Γ.length / 2) with hleft | hright
      · left
        refine ⟨by linarith, fun u hu ↦ ?_⟩
        have hs : t₀ + u ∈ Set.Icc 0 Γ.length := ⟨by linarith [ht₀.1, hu.1], by linarith [hu.2]⟩
        have h := hcurv_at (t₀ + u) hs (by rw [add_sub_cancel_left, abs_of_nonneg hu.1]; exact hu.2)
        rwa [add_sub_cancel_left, abs_of_nonneg hu.1] at h
      · right
        refine ⟨by linarith, fun u hu ↦ ?_⟩
        have hs : t₀ - u ∈ Set.Icc 0 Γ.length := ⟨by linarith [hu.2], by linarith [ht₀.2, hu.1]⟩
        have habs : |(t₀ - u) - t₀| = u := by
          rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hu.1]
        have h := hcurv_at (t₀ - u) hs (habs.le.trans hu.2)
        rwa [habs] at h
    obtain ⟨f, hf_int, _, hf_m, _, hviol⟩ :=
      Γ.weighted_threshold_necessary ht₀ hu₀ (Nat.cast_nonneg _) T.aFt_pos hside hR₀ x₀ hι
        C 1 hC zero_lt_one
    exact ⟨f, hf_int, hf_m, hviol⟩

/-! ### 4. Headline Theorem `thm:intro-direct-general` -/

/-- Theorem `thm:intro-direct-general` (`10_intro_RGM-EN.tex:88-105`, General $L^4$ estimate and
weighted threshold): for any compact convex $C^2$ curve $\Gamma$ with no affine subarcs and locally
doubling turning measure with constant $D$:
1. Local ball $L^4$ estimate (`thm:direct-general-ball`):
   $\int_{B(x_0, R)} |E_\Gamma f|^4 \lesssim_{\Gamma, D} \mathcal{E}_R^\Gamma(f)$ for $R \ge 1$;
2. Doubling weighted estimate (`cor:weighted-doubling`): holds for every
   $\iota > \beta_D = \frac{\log_2 D}{\log_2 D + 1}$;
3. Quantitative finite-type weighted estimate (`cor:weighted-general`): under
   `T : Γ.QuantitativeFiniteTypeData`, holds for every $\iota > \beta_* = \frac{m_* + 1}{m_* + 2}$;
4. Sharp fixed-curve threshold (`cor:weighted-general` + `prop:weighted-threshold-necessary`): with
   $\beta_{\max}(\Gamma) = \frac{m_{\max}(\Gamma) + 1}{m_{\max}(\Gamma) + 2}$, the global weighted
   inequality holds for every $\iota > \beta_{\max}(\Gamma)$ and fails for every
   $\iota < \beta_{\max}(\Gamma)$. -/
theorem intro_direct_general (Γ : ConvexPlanarCurve) {D : ℝ} (hD : Γ.IsLocallyDoubling D) :
    (∃ C_ball > 0, ∀ {R : ℝ}, 1 ≤ R → ∀ (x₀ : EuclideanSpace ℝ (Fin 2))
      {f : EuclideanSpace ℝ (Fin 2) → ℂ},
      AEStronglyMeasurable f Γ.surfaceMeasure →
      ∫⁻ x in Metric.ball x₀ R, ENNReal.ofReal (‖Γ.extensionOp f x‖ ^ 4) ≤
        ENNReal.ofReal C_ball * Γ.generalEnergy R f) ∧
    (∀ {ι : ℝ}, Real.logb 2 D / (Real.logb 2 D + 1) < ι →
      ∃ C_wt > 0, ∀ {R : ℝ}, 1 ≤ R → ∀ (x₀ : EuclideanSpace ℝ (Fin 2))
        {f : EuclideanSpace ℝ (Fin 2) → ℂ},
        AEStronglyMeasurable f Γ.surfaceMeasure →
        ∫⁻ x, ENNReal.ofReal (‖Γ.extensionOp f x‖ ^ 4) *
            ENNReal.ofReal ((1 + ‖x - x₀‖ / R) ^ (-ι)) ≤
          ENNReal.ofReal C_wt * Γ.generalEnergy R f) ∧
    (∀ (T : Γ.QuantitativeFiniteTypeData),
      (∀ {ι : ℝ}, ((T.mStar : ℝ) + 1) / ((T.mStar : ℝ) + 2) < ι →
        ∃ C_wt > 0, ∀ {R : ℝ}, 1 ≤ R → ∀ (x₀ : EuclideanSpace ℝ (Fin 2))
          {f : EuclideanSpace ℝ (Fin 2) → ℂ},
          AEStronglyMeasurable f Γ.surfaceMeasure →
          ∫⁻ x, ENNReal.ofReal (‖Γ.extensionOp f x‖ ^ 4) *
              ENNReal.ofReal ((1 + ‖x - x₀‖ / R) ^ (-ι)) ≤
            ENNReal.ofReal C_wt * Γ.generalEnergy R f) ∧
      (∀ {ι : ℝ}, ((T.maxOrder : ℝ) + 1) / ((T.maxOrder : ℝ) + 2) < ι →
        ∃ C_wt > 0, ∀ {R : ℝ}, 1 ≤ R → ∀ (x₀ : EuclideanSpace ℝ (Fin 2))
          {f : EuclideanSpace ℝ (Fin 2) → ℂ},
          AEStronglyMeasurable f Γ.surfaceMeasure →
          ∫⁻ x, ENNReal.ofReal (‖Γ.extensionOp f x‖ ^ 4) *
              ENNReal.ofReal ((1 + ‖x - x₀‖ / R) ^ (-ι)) ≤
            ENNReal.ofReal C_wt * Γ.generalEnergy R f) ∧
      (∀ {R₀ ι : ℝ}, 1 ≤ R₀ → (x₀ : EuclideanSpace ℝ (Fin 2)) →
        ι < ((T.maxOrder : ℝ) + 1) / ((T.maxOrder : ℝ) + 2) →
        ∀ C > 0, ∃ f : EuclideanSpace ℝ (Fin 2) → ℂ,
          Integrable f Γ.surfaceMeasure ∧
          (∫⁻ ξ, ENNReal.ofReal (‖f ξ‖ ^ 2) ∂Γ.surfaceMeasure = 1) ∧
          ENNReal.ofReal C * Γ.generalEnergy R₀ f <
            ∫⁻ x, ENNReal.ofReal (‖Γ.extensionOp f x‖ ^ 4) *
              ENNReal.ofReal ((1 + ‖x - x₀‖ / R₀) ^ (-ι)))) := by
  refine ⟨Γ.direct_general_ball hD, fun hι ↦ Γ.weighted_doubling hD hι, fun T ↦ ⟨?_, ?_, ?_⟩⟩
  · intro ι hι; exact Γ.weighted_general T hι
  · intro ι hι; exact Γ.weighted_general T.withTightMaxOrder hι
  · intro R₀ ι hR₀ x₀ hι
    exact Γ.weighted_threshold_necessary_maxOrder T (by linarith) x₀ hι

end ConvexPlanarCurve

end Papers.arxiv_2609_20643
