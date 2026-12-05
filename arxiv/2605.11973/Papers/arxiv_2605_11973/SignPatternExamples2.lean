module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Z. Derbazi, "Stochastic Ordering under
   Weaker Likelihood-Ratio Shape Conditions", arXiv:2605.11973,
   https://arxiv.org/abs/2605.11973. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2605_11973.SignPatternCriteria
public import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Example 2.10 (Cases (D)--(F)): Multi-Zero, Discrete, and Flat-Plateau Comparisons

Formalizes Cases `(D)`, `(E)`, and `(F)` of Example 2.10 in
Section 2.2 of Zakaria Derbazi, *"Stochastic Ordering under Weaker Likelihood-Ratio Shape
Conditions"* (`arXiv:2605.11973`):

* **Case (D)** (`ex_ylp_caseD_three_zeros_uniform`): piecewise-quadratic density on `[0, 1]`
  with `ε = 3` against `Q = U[0, 1]` (`TauCeti.Probability.uniformMeasure 0 1`). `log ℓ` has
  three zeros `{1/6, 1/2, 23/30}` so the two-root YLP condition fails, `P ≤_lr Q` fails, and
  Proposition 2.8 (`prop_ylp_kernel_real`) yields `P ≤_st Q` and `P ≤_hr Q`.
* **Case (E)** (`ex_ylp_caseE_zero_inflated_poisson`): discrete zero-inflated Poisson law `P`
  against `Q = Poi(r)` (`(ProbabilityTheory.poissonMeasure r).map Nat.cast`) on `ℤ≥0`, where
  `{k ≥ 0 | ℓ(k) ≥ 1} = {0}` and Proposition 2.9 (`prop_ylp_one_sided_score_int`) applies
  directly.
* **Case (F)** (`ex_ylp_caseF_flat_plateau_uniform`): nonincreasing piecewise-quadratic density
  on `[0, 1]` (`0 < ε < 1`) with `ℓ ≡ 1` on `[1/4, 3/4]` against `Q = U[0, 1]`. Both
  `P ≤_lr Q` and Proposition 2.8 (`prop_ylp_kernel_real`) yield `P ≤_st Q` and `P ≤_hr Q`,
  while the two-root YLP condition fails because `log ℓ` vanishes on `[1/4, 3/4]`.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Interval

namespace Papers.arxiv_2605_11973

/-! ### Canonical `ℝ≥0` density on `[0, 1]` for `TauCeti.Probability.uniformMeasure 0 1` -/

section Uniform01Density

/-- `ℝ≥0`-valued density of `U[0, 1]` supported on `[0, 1]` (`Set.Icc 0 1`). -/
noncomputable def uniform01DensityNNReal (x : ℝ) : ℝ≥0 :=
  if x ∈ Set.Icc (0 : ℝ) 1 then 1 else 0

lemma measurable_uniform01DensityNNReal : Measurable uniform01DensityNNReal :=
  Measurable.ite measurableSet_Icc measurable_const measurable_const

lemma uniform01DensityNNReal_eq_zero_of_not_mem {x : ℝ} (hx : x ∉ Set.Icc (0 : ℝ) 1) :
    uniform01DensityNNReal x = 0 :=
  ite_eq_right hx

lemma uniform01DensityNNReal_pos {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < uniform01DensityNNReal x := by
  simp [uniform01DensityNNReal, hx]

lemma uniform01DensityNNReal_coe_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (uniform01DensityNNReal x : ℝ) = 1 := by
  simp [uniform01DensityNNReal, hx]

lemma withDensity_uniform01DensityNNReal_eq :
    (volume.withDensity fun x ↦ (uniform01DensityNNReal x : ℝ≥0∞)) =
      TauCeti.Probability.uniformMeasure 0 1 := by
  rw [TauCeti.Probability.uniformMeasure_eq_withDensity]
  refine withDensity_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := (0 : ℝ)))] with x hx
  simp only [mem_compl_iff] at hx
  by_cases hx0 : x = 0
  · exact False.elim (hx hx0)
  · by_cases hx_mem : x ∈ Set.Ioc (0 : ℝ) 1
    · have hcc : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hx_mem
      simp [uniform01DensityNNReal, hcc, pdf.uniformPDF, hx_mem, Real.volume_Ioc]
    · have hcc : x ∉ Set.Icc (0 : ℝ) 1 := fun h ↦
        hx_mem ⟨lt_of_le_of_ne h.1 (Ne.symm hx0), h.2⟩
      simp [uniform01DensityNNReal, hcc, pdf.uniformPDF, hx_mem]

end Uniform01Density

/-! ### Case (D): Three Zeros of `log ℓ` on `[0, 1]` -/

section CaseD

/-- Piecewise-quadratic probability density on `[0, 1]` whose log-ratio with `U[0, 1]` has
three zeros `{1/6, 1/2, 23/30}`. -/
noncomputable def caseDDensityNNReal (x : ℝ) : ℝ≥0 :=
  if x < 0 ∨ 1 < x then 0
  else if x ≤ 1 / 3 then Real.toNNReal (1 + 3 * (x - 1 / 6) ^ 2)
  else if x ≤ 2 / 3 then Real.toNNReal (1 + 3 * (x - 1 / 2) ^ 2)
  else Real.toNNReal (1 + 1 / 12 - 5 / 6 * (x - 2 / 3))

lemma measurable_caseDDensityNNReal : Measurable caseDDensityNNReal := by
  unfold caseDDensityNNReal
  refine Measurable.ite (measurableSet_Iio.union measurableSet_Ioi) measurable_const ?_
  refine Measurable.ite measurableSet_Iic (by fun_prop : Measurable fun x : ℝ ↦ _).real_toNNReal ?_
  refine Measurable.ite measurableSet_Iic (by fun_prop : Measurable fun x : ℝ ↦ _).real_toNNReal ?_
  exact (by fun_prop : Measurable fun x : ℝ ↦ _).real_toNNReal

lemma caseDDensityNNReal_eq_zero_of_not_mem {x : ℝ} (hx : x ∉ Set.Icc (0 : ℝ) 1) :
    caseDDensityNNReal x = 0 := by
  simp only [mem_Icc, not_and_or, not_le] at hx
  unfold caseDDensityNNReal
  exact ite_eq_left hx

lemma caseDDensityNNReal_coe_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (caseDDensityNNReal x : ℝ) =
      if x ≤ 1 / 3 then 1 + 3 * (x - 1 / 6) ^ 2
      else if x ≤ 2 / 3 then 1 + 3 * (x - 1 / 2) ^ 2
      else 1 + 1 / 12 - 5 / 6 * (x - 2 / 3) := by
  have hnot : ¬ (x < 0 ∨ 1 < x) := by
    simp only [not_or, not_lt]
    exact hx
  unfold caseDDensityNNReal
  rw [ite_eq_right hnot]
  split_ifs with h1 h2
  · exact Real.coe_toNNReal _ (by positivity)
  · exact Real.coe_toNNReal _ (by positivity)
  · exact Real.coe_toNNReal _ (by linarith [hx.2])

lemma caseDDensityNNReal_pos {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < caseDDensityNNReal x := by
  rw [← NNReal.coe_pos, caseDDensityNNReal_coe_of_mem hx]
  split_ifs with h1 h2
  · positivity
  · positivity
  · linarith [hx.2]

lemma isProbabilityMeasure_caseDDensityNNReal :
    IsProbabilityMeasure (volume.withDensity fun x ↦ (caseDDensityNNReal x : ℝ≥0∞)) := by
  have hint_piece : IntegrableOn
      (fun x : ℝ ↦
        if x ≤ 1 / 3 then 1 + 3 * (x - 1 / 6) ^ 2
        else if x ≤ 2 / 3 then 1 + 3 * (x - 1 / 2) ^ 2
        else 1 + 1 / 12 - 5 / 6 * (x - 2 / 3))
      (Set.Icc (0 : ℝ) 1) volume := by
    have heq1 :
        (fun x : ℝ ↦
          if x ≤ 1 / 3 then 1 + 3 * (x - 1 / 6) ^ 2
          else if x ≤ 2 / 3 then 1 + 3 * (x - 1 / 2) ^ 2
          else 1 + 1 / 12 - 5 / 6 * (x - 2 / 3)) =
        (Set.Iic (1 / 3 : ℝ)).indicator (fun x : ℝ ↦ 1 + 3 * (x - 1 / 6) ^ 2) +
          (Set.Iic (1 / 3 : ℝ))ᶜ.indicator
            ((Set.Iic (2 / 3 : ℝ)).indicator (fun x : ℝ ↦ 1 + 3 * (x - 1 / 2) ^ 2) +
              (Set.Iic (2 / 3 : ℝ))ᶜ.indicator (fun x : ℝ ↦ 1 + 1 / 12 - 5 / 6 * (x - 2 / 3))) := by
      ext x
      simp only [Pi.add_apply, Set.indicator, Set.mem_Iic, Set.mem_compl_iff]
      split_ifs <;> linarith
    rw [heq1]
    refine ((by fun_prop : Continuous fun x : ℝ ↦ _).integrableOn_Icc.indicator
        measurableSet_Iic).add
      ((((by fun_prop : Continuous fun x : ℝ ↦ _).integrableOn_Icc.indicator
          measurableSet_Iic).add
        ((by fun_prop : Continuous fun x : ℝ ↦ _).integrableOn_Icc.indicator
          measurableSet_Iic.compl)).indicator measurableSet_Iic.compl)
  have hfun_ind : (fun x ↦ (caseDDensityNNReal x : ℝ)) =
      (Set.Icc (0 : ℝ) 1).indicator
        (fun x : ℝ ↦
          if x ≤ 1 / 3 then 1 + 3 * (x - 1 / 6) ^ 2
          else if x ≤ 2 / 3 then 1 + 3 * (x - 1 / 2) ^ 2
          else 1 + 1 / 12 - 5 / 6 * (x - 2 / 3)) := by
    ext x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · simp [hx, caseDDensityNNReal_coe_of_mem hx]
    · simp [hx, caseDDensityNNReal_eq_zero_of_not_mem hx]
  have hint : Integrable (fun x ↦ (caseDDensityNNReal x : ℝ)) volume := by
    rw [hfun_ind, integrable_indicator_iff measurableSet_Icc]
    exact hint_piece
  have h01 : ∫ x in (0 : ℝ)..(1 / 3), (caseDDensityNNReal x : ℝ) = 1 / 3 + 1 / 108 := by
    have hcongr : Set.EqOn (fun x ↦ (caseDDensityNNReal x : ℝ))
        (fun x ↦ 1 + 3 * (x - 1 / 6) ^ 2) (Set.uIcc 0 (1 / 3)) := by
      intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      dsimp only
      rw [caseDDensityNNReal_coe_of_mem ⟨hx.1, hx.2.trans (by norm_num)⟩, ite_eq_left hx.2]
    rw [intervalIntegral.integral_congr hcongr]
    have hanti : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t + (t - 1 / 6) ^ 3)
        (1 + 3 * (x - 1 / 6) ^ 2) x := fun x ↦ by
      have hd : HasDerivAt (fun t : ℝ ↦ (t - 1 / 6) ^ 3) (3 * (x - 1 / 6) ^ 2 * 1) x :=
        ((hasDerivAt_id' x).sub_const (1 / 6 : ℝ)).pow 3
      exact ((hasDerivAt_id' x).add hd).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hanti x)
      ((by fun_prop : Continuous fun x : ℝ ↦ 1 + 3 * (x - 1 / 6) ^ 2).intervalIntegrable _ _)]
    norm_num
  have h12 : ∫ x in (1 / 3 : ℝ)..(2 / 3), (caseDDensityNNReal x : ℝ) = 1 / 3 + 1 / 108 := by
    have hcongr : Set.EqOn (fun x ↦ (caseDDensityNNReal x : ℝ))
        (fun x ↦ 1 + 3 * (x - 1 / 2) ^ 2) (Set.uIcc (1 / 3) (2 / 3)) := by
      intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      rcases eq_or_lt_of_le hx.1 with rfl | hgt
      · dsimp only
        rw [caseDDensityNNReal_coe_of_mem (by norm_num), ite_eq_left le_rfl]
        norm_num
      · dsimp only
        rw [caseDDensityNNReal_coe_of_mem ⟨(by norm_num : (0 : ℝ) ≤ 1 / 3).trans hgt.le,
          hx.2.trans (by norm_num)⟩, ite_eq_right (not_le.mpr hgt), ite_eq_left hx.2]
    rw [intervalIntegral.integral_congr hcongr]
    have hanti : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t + (t - 1 / 2) ^ 3)
        (1 + 3 * (x - 1 / 2) ^ 2) x := fun x ↦ by
      have hd : HasDerivAt (fun t : ℝ ↦ (t - 1 / 2) ^ 3) (3 * (x - 1 / 2) ^ 2 * 1) x :=
        ((hasDerivAt_id' x).sub_const (1 / 2 : ℝ)).pow 3
      exact ((hasDerivAt_id' x).add hd).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hanti x)
      ((by fun_prop : Continuous fun x : ℝ ↦ 1 + 3 * (x - 1 / 2) ^ 2).intervalIntegrable _ _)]
    norm_num
  have h23 : ∫ x in (2 / 3 : ℝ)..1, (caseDDensityNNReal x : ℝ) = 1 / 3 - 2 / 108 := by
    have hcongr : Set.EqOn (fun x ↦ (caseDDensityNNReal x : ℝ))
        (fun x ↦ 1 + 1 / 12 - 5 / 6 * (x - 2 / 3)) (Set.uIcc (2 / 3) 1) := by
      intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      rcases eq_or_lt_of_le hx.1 with rfl | hgt
      · dsimp only
        rw [caseDDensityNNReal_coe_of_mem (by norm_num),
          ite_eq_right (by norm_num), ite_eq_left le_rfl]
        norm_num
      · dsimp only
        rw [caseDDensityNNReal_coe_of_mem ⟨(by norm_num : (0 : ℝ) ≤ 2 / 3).trans hgt.le, hx.2⟩,
          ite_eq_right (not_le.mpr ((by norm_num : (1 : ℝ) / 3 < 2 / 3).trans hgt)),
          ite_eq_right (not_le.mpr hgt)]
    rw [intervalIntegral.integral_congr hcongr]
    have hanti : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ (1 + 1 / 12) * t - 5 / 12 * (t - 2 / 3) ^ 2)
        (1 + 1 / 12 - 5 / 6 * (x - 2 / 3)) x := fun x ↦ by
      have hd1 : HasDerivAt (fun t : ℝ ↦ (1 + 1 / 12) * t) (1 + 1 / 12) x := by
        simpa using (hasDerivAt_id' x).const_mul (1 + 1 / 12 : ℝ)
      have hd2 : HasDerivAt (fun t : ℝ ↦ 5 / 12 * (t - 2 / 3) ^ 2)
          (5 / 12 * (2 * (x - 2 / 3) * 1)) x := by
        simpa using (((hasDerivAt_id' x).sub_const (2 / 3 : ℝ)).pow 2).const_mul (5 / 12)
      exact (hd1.sub hd2).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hanti x)
      ((by fun_prop : Continuous fun x : ℝ ↦ 1 + 1 / 12 - 5 / 6 * (x - 2 / 3)).intervalIntegrable
        _ _)]
    norm_num
  have htot : ∫ x, (caseDDensityNNReal x : ℝ) = 1 := by
    have hsupp : ∫ x, (caseDDensityNNReal x : ℝ) =
        ∫ x in (0 : ℝ)..1, (caseDDensityNNReal x : ℝ) := by
      conv_lhs => rw [hfun_ind]
      rw [integral_indicator measurableSet_Icc, ← setIntegral_congr_set Ioc_ae_eq_Icc,
        ← intervalIntegral.integral_of_le zero_le_one]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hx
      exact (caseDDensityNNReal_coe_of_mem hx).symm
    rw [hsupp,
      ← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 3)
        (hint.intervalIntegrable) (hint.intervalIntegrable),
      ← intervalIntegral.integral_add_adjacent_intervals (a := 1 / 3) (b := 2 / 3) (c := 1)
        (hint.intervalIntegrable) (hint.intervalIntegrable),
      h01, h12, h23]
    norm_num
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hlint : (∫⁻ x, (caseDDensityNNReal x : ℝ≥0∞)) =
      ENNReal.ofReal (∫ x, (caseDDensityNNReal x : ℝ)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _)]
    refine lintegral_congr fun x ↦ ?_
    simp [ENNReal.ofReal]
  rw [hlint, htot, ENNReal.ofReal_one]

private lemma caseD_le_one_iff {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    (caseDDensityNNReal z : ℝ) ≤ 1 ↔ z = 1 / 6 ∨ z = 1 / 2 ∨ 23 / 30 ≤ z := by
  rw [caseDDensityNNReal_coe_of_mem hz]
  split_ifs with h1 h2
  · constructor
    · intro hle
      left
      nlinarith [sq_nonneg (z - 1 / 6)]
    · rintro (rfl | rfl | hge)
      · norm_num
      · norm_num at h1
      · linarith
  · constructor
    · intro hle
      right; left
      nlinarith [sq_nonneg (z - 1 / 2)]
    · rintro (rfl | rfl | hge)
      · norm_num at h1
      · norm_num
      · linarith
  · constructor
    · intro hle
      right; right
      linarith
    · rintro (rfl | rfl | hge)
      · norm_num at h1
      · norm_num at h2
      · linarith

/-- **Piecewise-quadratic density with three zeros of `log ℓ` versus `U[0, 1]`**: for
`Q = U[0, 1]` (`TauCeti.Probability.uniformMeasure 0 1`) and `P` with density
`caseDDensityNNReal`, `log ℓ` touches `0` at `x = 1/6` and `x = 1/2` and crosses `0` at
`x = 23/30`, so `HasTwoRootsNegTail` and `P ≤_lr Q` both fail while `P ≤_st Q` and `P ≤_hr Q`
hold. -/
theorem ex_ylp_caseD_three_zeros_uniform :
    ¬ HasTwoRootsNegTail
        (densityRatio caseDDensityNNReal uniform01DensityNNReal) (Set.Icc 0 1) ∧
      ¬ LikelihoodRatioOrderLe caseDDensityNNReal uniform01DensityNNReal ∧
      StochLe
        (volume.withDensity fun x ↦ (caseDDensityNNReal x : ℝ≥0∞))
        (TauCeti.Probability.uniformMeasure 0 1) ∧
      HazardRateOrderLe
        (volume.withDensity fun x ↦ (caseDDensityNNReal x : ℝ≥0∞))
        (TauCeti.Probability.uniformMeasure 0 1) := by
  have hQ_eq : (volume.withDensity fun x ↦ (uniform01DensityNNReal x : ℝ≥0∞)) =
      TauCeti.Probability.uniformMeasure 0 1 :=
    withDensity_uniform01DensityNNReal_eq
  have : IsProbabilityMeasure (volume.withDensity fun x ↦ (caseDDensityNNReal x : ℝ≥0∞)) :=
    isProbabilityMeasure_caseDDensityNNReal
  have : IsProbabilityMeasure (volume.withDensity fun x ↦ (uniform01DensityNNReal x : ℝ≥0∞)) := by
    rw [hQ_eq]
    exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  have hval_1_6 : (caseDDensityNNReal (1 / 6) : ℝ) = 1 := by
    rw [caseDDensityNNReal_coe_of_mem (by norm_num)]
    norm_num
  have hval_1_2 : (caseDDensityNNReal (1 / 2) : ℝ) = 1 := by
    rw [caseDDensityNNReal_coe_of_mem (by norm_num)]
    norm_num
  have hval_23_30 : (caseDDensityNNReal (23 / 30) : ℝ) = 1 := by
    rw [caseDDensityNNReal_coe_of_mem (by norm_num)]
    norm_num
  have hnot_ylp : ¬ HasTwoRootsNegTail
      (densityRatio caseDDensityNNReal uniform01DensityNNReal) (Set.Icc 0 1) := by
    rintro ⟨r₁, r₂, _, h1, h2, h3⟩
    have hrat1 : densityRatio caseDDensityNNReal uniform01DensityNNReal (1 / 6) = 1 := by
      rw [densityRatio_of_pos (uniform01DensityNNReal_pos (by norm_num)),
        hval_1_6, uniform01DensityNNReal_coe_of_mem (by norm_num), div_one, ENNReal.ofReal_one]
    have hrat2 : densityRatio caseDDensityNNReal uniform01DensityNNReal (1 / 2) = 1 := by
      rw [densityRatio_of_pos (uniform01DensityNNReal_pos (by norm_num)),
        hval_1_2, uniform01DensityNNReal_coe_of_mem (by norm_num), div_one, ENNReal.ofReal_one]
    have hrat3 : densityRatio caseDDensityNNReal uniform01DensityNNReal (23 / 30) = 1 := by
      rw [densityRatio_of_pos (uniform01DensityNNReal_pos (by norm_num)),
        hval_23_30, uniform01DensityNNReal_coe_of_mem (by norm_num), div_one, ENNReal.ofReal_one]
    have hroot : ∀ z : ℝ, z ∈ Set.Icc (0 : ℝ) 1 →
        densityRatio caseDDensityNNReal uniform01DensityNNReal z = 1 → z = r₁ ∨ z = r₂ := by
      intro z hz hrat
      rcases lt_trichotomy z r₁ with hlt | rfl | hgt
      · exact False.elim ((h1 z hz hlt).ne hrat)
      · exact Or.inl rfl
      · rcases lt_trichotomy z r₂ with hlt2 | rfl | hgt2
        · exact False.elim ((h3 z hz hgt hlt2).ne' hrat)
        · exact Or.inr rfl
        · exact False.elim ((h2 z hz hgt2).ne hrat)
    rcases hroot (1 / 6) (by norm_num) hrat1 with h | h <;>
      rcases hroot (1 / 2) (by norm_num) hrat2 with h' | h' <;>
      rcases hroot (23 / 30) (by norm_num) hrat3 with h'' | h'' <;>
      linarith
  have hnot_lr : ¬ LikelihoodRatioOrderLe caseDDensityNNReal uniform01DensityNNReal := by
    intro hlr
    have hsupp : supportUnion caseDDensityNNReal uniform01DensityNNReal = Set.Icc 0 1 := by
      ext x
      simp only [mem_supportUnion_iff]
      refine ⟨fun h ↦ ?_, fun hx ↦ Or.inl (caseDDensityNNReal_pos hx)⟩
      by_contra hnot
      simp [caseDDensityNNReal_eq_zero_of_not_mem hnot,
        uniform01DensityNNReal_eq_zero_of_not_mem hnot] at h
    rw [likelihoodRatioOrderLe_def, hsupp] at hlr
    have hle := hlr (show (1 / 6 : ℝ) ∈ Set.Icc 0 1 from by norm_num)
      (show (1 / 3 : ℝ) ∈ Set.Icc 0 1 from by norm_num) (by norm_num)
    rw [densityRatio_of_pos (uniform01DensityNNReal_pos (by norm_num)),
      densityRatio_of_pos (uniform01DensityNNReal_pos (by norm_num)),
      ENNReal.ofReal_le_ofReal_iff (by positivity),
      hval_1_6, uniform01DensityNNReal_coe_of_mem (by norm_num),
      uniform01DensityNNReal_coe_of_mem (by norm_num),
      caseDDensityNNReal_coe_of_mem (by norm_num)] at hle
    norm_num at hle
  have hcont : ContinuousWithinAt
      (fun x ↦ (caseDDensityNNReal x : ℝ) / (uniform01DensityNNReal x : ℝ) - 1)
      (Set.Icc 0 1) 0 := by
    have hcont_lin : Continuous (fun x : ℝ ↦ 1 + 3 * (x - 1 / 6) ^ 2 - 1) := by fun_prop
    refine hcont_lin.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3)),
        self_mem_nhdsWithin] with x hx13 hx
      rw [caseDDensityNNReal_coe_of_mem hx, ite_eq_left (Set.mem_Iio.mp hx13).le,
        uniform01DensityNNReal_coe_of_mem hx, div_one]
    · rw [caseDDensityNNReal_coe_of_mem (by norm_num), ite_eq_left (by norm_num),
        uniform01DensityNNReal_coe_of_mem (by norm_num), div_one]
  have hsign : HasTwoSignChangesNonposTail
      (fun x ↦ (caseDDensityNNReal x : ℝ) / (uniform01DensityNNReal x : ℝ) - 1)
      (Set.Icc 0 1) := by
    refine ⟨0, 23 / 30, by norm_num, fun x hx hlt ↦ False.elim (not_lt_of_ge hx.1 hlt), ?_, ?_⟩
    · intro x hx _ hxr
      dsimp only
      rw [caseDDensityNNReal_coe_of_mem hx, uniform01DensityNNReal_coe_of_mem hx, div_one]
      split_ifs with h1 h2
      · nlinarith [sq_nonneg (x - 1 / 6)]
      · nlinarith [sq_nonneg (x - 1 / 2)]
      · linarith
    · intro x hx hrx
      dsimp only
      rw [caseDDensityNNReal_coe_of_mem hx, uniform01DensityNNReal_coe_of_mem hx, div_one]
      have hgt1 : ¬ x ≤ 1 / 3 := by linarith
      have hgt2 : ¬ x ≤ 2 / 3 := by linarith
      rw [ite_eq_right hgt1, ite_eq_right hgt2]
      linarith
  have h1 : 1 ≤ densityRatio caseDDensityNNReal uniform01DensityNNReal 0 := by
    rw [densityRatio_of_pos (uniform01DensityNNReal_pos (by norm_num)), ← ENNReal.ofReal_one,
      ENNReal.ofReal_le_ofReal_iff (by positivity),
      caseDDensityNNReal_coe_of_mem (by norm_num), ite_eq_left (by norm_num),
      uniform01DensityNNReal_coe_of_mem (by norm_num), div_one]
    norm_num
  have hanti_tail : AntitoneOn (densityRatio caseDDensityNNReal uniform01DensityNNReal)
      {x ∈ Set.Icc (0 : ℝ) 1 |
        (caseDDensityNNReal x : ℝ) / (uniform01DensityNNReal x : ℝ) - 1 ≤ 0} := by
    intro x hx y hy hxy
    rw [densityRatio_of_pos (uniform01DensityNNReal_pos hy.1),
      densityRatio_of_pos (uniform01DensityNNReal_pos hx.1),
      ENNReal.ofReal_le_ofReal_iff (by positivity),
      uniform01DensityNNReal_coe_of_mem hx.1, uniform01DensityNNReal_coe_of_mem hy.1,
      div_one, div_one]
    have hx_le1 : (caseDDensityNNReal x : ℝ) ≤ 1 := by
      have h := hx.2
      rw [uniform01DensityNNReal_coe_of_mem hx.1, div_one] at h
      linarith
    have hy_le1 : (caseDDensityNNReal y : ℝ) ≤ 1 := by
      have h := hy.2
      rw [uniform01DensityNNReal_coe_of_mem hy.1, div_one] at h
      linarith
    have hy_cases := (caseD_le_one_iff hy.1).mp hy_le1
    have hx_cases := (caseD_le_one_iff hx.1).mp hx_le1
    rcases hy_cases with rfl | rfl | hy23
    · rcases hx_cases with rfl | rfl | hx23
      · exact le_rfl
      · linarith
      · linarith
    · rcases hx_cases with rfl | rfl | hx23
      · rw [hval_1_2, hval_1_6]
      · exact le_rfl
      · linarith
    · have hy_val : (caseDDensityNNReal y : ℝ) ≤ 1 := hy_le1
      rcases hx_cases with rfl | rfl | hx23
      · rw [hval_1_6]
        exact hy_val
      · rw [hval_1_2]
        exact hy_val
      · rw [caseDDensityNNReal_coe_of_mem hy.1, caseDDensityNNReal_coe_of_mem hx.1,
          ite_eq_right (by linarith), ite_eq_right (by linarith),
          ite_eq_right (by linarith), ite_eq_right (by linarith)]
        linarith
  obtain ⟨hsto, hhr⟩ := prop_ylp_kernel_real (J := Set.Icc 0 1)
    measurable_caseDDensityNNReal measurable_uniform01DensityNNReal
    (fun x hx ↦ ⟨caseDDensityNNReal_eq_zero_of_not_mem hx,
      uniform01DensityNNReal_eq_zero_of_not_mem hx⟩)
    (fun x hx ↦ ⟨caseDDensityNNReal_pos hx, uniform01DensityNNReal_pos hx⟩)
    (x₀ := 0) (by norm_num) (fun _ hx ↦ hx.1) zero_lt_one
    (fun _ hx ↦ ⟨hx.1.le, hx.2.le.trans (by norm_num)⟩)
    hcont hsign (fun h0 ↦ False.elim (by
      rw [caseDDensityNNReal_coe_of_mem (by norm_num), ite_eq_left (by norm_num),
        uniform01DensityNNReal_coe_of_mem (by norm_num), div_one] at h0
      norm_num at h0))
  rw [hQ_eq] at hsto hhr
  exact ⟨hnot_ylp, hnot_lr, hsto.mpr h1, (hhr hanti_tail).mpr h1⟩

end CaseD

/-! ### Case (E): Discrete Zero-Inflated Poisson vs Poisson -/

section CaseE

/-- Poisson PMF `exp(-r) * r^k / k!` embedded onto `ℤ≥0` (`Set.Ici 0`). -/
noncomputable def poissonIntDensityNNReal (r : ℝ≥0) (k : ℤ) : ℝ≥0 :=
  if 0 ≤ k then Real.toNNReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k.toNat / Nat.factorial k.toNat)
  else 0

/-- Zero-inflated Poisson PMF `f_P(0) = π + (1 - π) exp(-r)`,
`f_P(k) = (1 - π) exp(-r) r^k / k!` (`k ≥ 1`) embedded onto `ℤ≥0`. -/
noncomputable def zipIntDensityNNReal (r : ℝ≥0) (π : ℝ) (k : ℤ) : ℝ≥0 :=
  if k < 0 then 0
  else if k = 0 then Real.toNNReal (π + (1 - π) * Real.exp (-(r : ℝ)))
  else Real.toNNReal ((1 - π) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k.toNat / Nat.factorial k.toNat))

lemma poissonIntDensityNNReal_eq_zero_of_neg {r : ℝ≥0} {k : ℤ} (hk : k < 0) :
    poissonIntDensityNNReal r k = 0 :=
  ite_eq_right (not_le.mpr hk)

lemma zipIntDensityNNReal_eq_zero_of_neg {r : ℝ≥0} {π : ℝ} {k : ℤ} (hk : k < 0) :
    zipIntDensityNNReal r π k = 0 :=
  ite_eq_left hk

lemma poissonIntDensityNNReal_pos {r : ℝ≥0} (hr : 0 < r) {k : ℤ} (hk : 0 ≤ k) :
    0 < poissonIntDensityNNReal r k := by
  simp only [poissonIntDensityNNReal, ite_eq_left hk, Real.toNNReal_pos]
  have hr' : (0 : ℝ) < r := hr
  have hfac : (0 : ℝ) < Nat.factorial k.toNat := Nat.cast_pos.mpr (Nat.factorial_pos _)
  positivity

lemma zipIntDensityNNReal_pos {r : ℝ≥0} (hr : 0 < r) {π : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1)
    {k : ℤ} (hk : 0 ≤ k) : 0 < zipIntDensityNNReal r π k := by
  unfold zipIntDensityNNReal
  rw [ite_eq_right (not_lt.mpr hk)]
  split_ifs with h0
  · exact Real.toNNReal_pos.mpr (by have := Real.exp_pos (-(r : ℝ)); nlinarith)
  · rw [Real.toNNReal_pos]
    have hr' : (0 : ℝ) < r := hr
    have h1π : 0 < 1 - π := sub_pos.mpr hπ1
    have hfac : (0 : ℝ) < Nat.factorial k.toNat := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity

private lemma tsum_int_eq_tsum_nat_of_neg_eq_zero {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (f : ℤ → α) (hf : ∀ k : ℤ, k < 0 → f k = 0) :
    (∑' k : ℤ, f k) = ∑' n : ℕ, f (n : ℤ) := by
  have hsub : (∑' k : ℤ, f k) = ∑' k : Set.Ici (0 : ℤ), f k :=
    (tsum_subtype_eq_of_support_subset fun k hk ↦ by
      by_contra hlt
      exact hk (hf k (not_le.mp hlt))).symm
  rw [hsub]
  let e : ℕ ≃ Set.Ici (0 : ℤ) :=
    { toFun := fun n ↦ ⟨(n : ℤ), Int.natCast_nonneg n⟩
      invFun := fun k ↦ k.1.toNat
      left_inv := fun n ↦ Int.toNat_natCast n
      right_inv := fun k ↦ Subtype.ext (Int.toNat_of_nonneg k.2) }
  exact (e.tsum_eq fun k : Set.Ici (0 : ℤ) ↦ f k).symm

lemma withDensity_poissonIntDensityNNReal_eq (r : ℝ≥0) :
    (Measure.count.withDensity fun k ↦ (poissonIntDensityNNReal r k : ℝ≥0∞)) =
      (poissonMeasure r).map Nat.cast := by
  refine Measure.ext_iff_singleton.mpr fun k ↦ ?_
  rw [withDensity_apply _ (measurableSet_singleton k),
    Measure.restrict_singleton, Measure.count_singleton, one_smul,
    lintegral_dirac, Measure.map_apply Measurable.of_discrete (measurableSet_singleton k)]
  by_cases hk : k < 0
  · have hemp : (Nat.cast ⁻¹' ({k} : Set ℤ) : Set ℕ) = ∅ := by
      ext n
      simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      omega
    rw [hemp, measure_empty, poissonIntDensityNNReal_eq_zero_of_neg hk, ENNReal.coe_zero]
  · push Not at hk
    have hsing : (Nat.cast ⁻¹' ({k} : Set ℤ) : Set ℕ) = {k.toNat} := by
      ext n
      simp only [mem_preimage, mem_singleton_iff]
      omega
    rw [hsing, poissonMeasure_singleton, poissonIntDensityNNReal, ite_eq_left hk]
    simp [ENNReal.ofReal]

lemma isProbabilityMeasure_zipIntDensityNNReal {r : ℝ≥0} {π : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) :
    IsProbabilityMeasure
      (Measure.count.withDensity fun k ↦ (zipIntDensityNNReal r π k : ℝ≥0∞)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count]
  have hsplit : (∑' k : ℤ, (zipIntDensityNNReal r π k : ℝ≥0∞)) =
      ∑' n : ℕ, (zipIntDensityNNReal r π (n : ℤ) : ℝ≥0∞) :=
    tsum_int_eq_tsum_nat_of_neg_eq_zero _ fun k hk ↦ by
      simp [zipIntDensityNNReal, hk]
  rw [hsplit]
  have hsum_po := hasSum_one_poissonMeasure r
  have hsum_real : HasSum
      (fun n : ℕ ↦ (zipIntDensityNNReal r π (n : ℤ) : ℝ)) 1 := by
    have h0 : (zipIntDensityNNReal r π ((0 : ℕ) : ℤ) : ℝ) =
        π + (1 - π) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ 0 / Nat.factorial 0) := by
      simp only [Nat.cast_zero, zipIntDensityNNReal, lt_self_iff_false, ↓reduceIte, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      exact Real.coe_toNNReal _ (by have := Real.exp_pos (-(r : ℝ)); nlinarith)
    have hsucc : ∀ n : ℕ, (zipIntDensityNNReal r π ((n + 1 : ℕ) : ℤ) : ℝ) =
        (1 - π) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (n + 1) / Nat.factorial (n + 1)) := fun n ↦ by
      unfold zipIntDensityNNReal
      have hlt : ¬ (((n + 1 : ℕ) : ℤ) < 0) := by omega
      have hne : ¬ (((n + 1 : ℕ) : ℤ) = 0) := by omega
      have htonat : (((n + 1 : ℕ) : ℤ)).toNat = n + 1 := Int.toNat_natCast (n + 1)
      rw [ite_eq_right hlt, ite_eq_right hne, htonat]
      refine Real.coe_toNNReal _ ?_
      have := Real.exp_pos (-(r : ℝ))
      have : 0 ≤ 1 - π := sub_nonneg.mpr hπ1
      have : (0 : ℝ) < Nat.factorial (n + 1) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      positivity
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, h0]
    have hsum_scaled : HasSum
        (fun n : ℕ ↦ (1 - π) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / Nat.factorial n))
        ((1 - π) * 1) :=
      hsum_po.mul_left (1 - π)
    have htail := (hasSum_nat_add_iff' 1
      (f := fun n : ℕ ↦
        (1 - π) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / Nat.factorial n))).mpr hsum_scaled
    simp only [Finset.sum_range_one] at htail
    have heq : (fun n : ℕ ↦ (zipIntDensityNNReal r π ((n + 1 : ℕ) : ℤ) : ℝ)) =
        fun n : ℕ ↦ (1 - π) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (n + 1) / Nat.factorial (n + 1)) :=
      funext hsucc
    rw [heq]
    have hlin : 1 - (π + (1 - π) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ 0 / Nat.factorial 0)) =
        (1 - π) * 1 - (1 - π) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ 0 / Nat.factorial 0) := by ring
    rw [hlin]
    exact htail
  have htot_real : (∑' n : ℕ, (zipIntDensityNNReal r π (n : ℤ) : ℝ)) = 1 := hsum_real.tsum_eq
  have hconv : ENNReal.ofReal (∑' n : ℕ, (zipIntDensityNNReal r π (n : ℤ) : ℝ)) =
      ∑' n : ℕ, (zipIntDensityNNReal r π (n : ℤ) : ℝ≥0∞) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ NNReal.coe_nonneg _) hsum_real.summable]
    refine tsum_congr fun _ ↦ ?_
    simp [ENNReal.ofReal]
  rw [← hconv, htot_real, ENNReal.ofReal_one]

/-- **Discrete zero-inflated Poisson versus Poisson comparison**: for `0 < r` and `0 < π < 1`,
comparing the zero-inflated Poisson law `P` (`zipIntDensityNNReal r π`) against `Q = Poi(r)`
(`(poissonMeasure r).map Nat.cast`) gives `ℓ(0) = 1 - π + π exp(r) > 1` and `ℓ(k) = 1 - π < 1`
for `k ≥ 1`, so `{k ≥ 0 | ℓ(k) ≥ 1} = {0}` and both `P ≤_st Q` and `P ≤_hr Q` hold. -/
theorem ex_ylp_caseE_zero_inflated_poisson {r : ℝ≥0} (hr : 0 < r)
    {π : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1) :
    {k ∈ Set.Ici (0 : ℤ) | 1 ≤ densityRatio (zipIntDensityNNReal r π)
        (poissonIntDensityNNReal r) k} = {0} ∧
      StochLe
        (Measure.count.withDensity fun k ↦ (zipIntDensityNNReal r π k : ℝ≥0∞))
        ((poissonMeasure r).map Nat.cast) ∧
      HazardRateOrderLe
        (Measure.count.withDensity fun k ↦ (zipIntDensityNNReal r π k : ℝ≥0∞))
        ((poissonMeasure r).map Nat.cast) := by
  let fP := zipIntDensityNNReal r π
  let fQ := poissonIntDensityNNReal r
  have hQ_eq : (Measure.count.withDensity fun k ↦ (fQ k : ℝ≥0∞)) =
      (poissonMeasure r).map Nat.cast :=
    withDensity_poissonIntDensityNNReal_eq r
  have : IsProbabilityMeasure (Measure.count.withDensity fun k ↦ (fP k : ℝ≥0∞)) :=
    isProbabilityMeasure_zipIntDensityNNReal hπ0.le hπ1.le
  have : IsProbabilityMeasure (Measure.count.withDensity fun k ↦ (fQ k : ℝ≥0∞)) := by
    refine ⟨?_⟩
    rw [hQ_eq, Measure.map_apply Measurable.of_discrete MeasurableSet.univ,
      Set.preimage_univ, measure_univ]
  have hrat0 : (fP 0 : ℝ) / (fQ 0 : ℝ) = 1 - π + π * Real.exp (r : ℝ) := by
    dsimp only [fP, fQ, zipIntDensityNNReal, poissonIntDensityNNReal]
    simp only [lt_self_iff_false, ↓reduceIte, le_rfl, Int.toNat_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, mul_one]
    rw [Real.coe_toNNReal _ (by have := Real.exp_pos (-(r : ℝ)); nlinarith),
      Real.coe_toNNReal _ (Real.exp_pos _).le]
    have hexp_inv : (Real.exp (-(r : ℝ)))⁻¹ = Real.exp (r : ℝ) := by
      rw [Real.exp_neg, inv_inv]
    rw [div_eq_mul_inv, hexp_inv, add_mul, mul_assoc (1 - π)]
    have hexp_cancel : Real.exp (-(r : ℝ)) * Real.exp (r : ℝ) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [hexp_cancel, mul_one]
    ring
  have hrat_pos : ∀ k : ℤ, 0 < k → (fP k : ℝ) / (fQ k : ℝ) = 1 - π := fun k hk ↦ by
    dsimp only [fP, fQ, zipIntDensityNNReal, poissonIntDensityNNReal]
    rw [ite_eq_right (not_lt.mpr hk.le), ite_eq_right hk.ne', ite_eq_left hk.le]
    have hr' : (0 : ℝ) < r := hr
    have h1π : 0 < 1 - π := sub_pos.mpr hπ1
    have hfac : (0 : ℝ) < Nat.factorial k.toNat := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hpo_pos : 0 < Real.exp (-(r : ℝ)) * (r : ℝ) ^ k.toNat / Nat.factorial k.toNat := by
      positivity
    rw [Real.coe_toNNReal _ (mul_nonneg h1π.le hpo_pos.le), Real.coe_toNNReal _ hpo_pos.le]
    exact mul_div_cancel_right₀ _ hpo_pos.ne'
  have hsuper_eq : {k ∈ Set.Ici (0 : ℤ) | 1 ≤ densityRatio fP fQ k} = {0} := by
    ext k
    simp only [mem_ofPred_eq, mem_Ici, mem_singleton_iff]
    refine ⟨fun ⟨hk0, h1⟩ ↦ ?_, fun h0 ↦ ?_⟩
    · by_contra hk_ne
      have hk_pos : 0 < k := lt_of_le_of_ne hk0 (Ne.symm hk_ne)
      rw [densityRatio_of_pos (poissonIntDensityNNReal_pos hr hk0), ← ENNReal.ofReal_one,
        ENNReal.ofReal_le_ofReal_iff (by positivity), hrat_pos k hk_pos] at h1
      linarith
    · subst h0
      refine ⟨le_rfl, ?_⟩
      rw [densityRatio_of_pos (poissonIntDensityNNReal_pos hr le_rfl), ← ENNReal.ofReal_one,
        ENNReal.ofReal_le_ofReal_iff (by positivity), hrat0]
      have hexp1 : 1 < Real.exp (r : ℝ) := Real.one_lt_exp_iff.mpr hr
      nlinarith
  have hA_ord : {k ∈ Set.Ici (0 : ℤ) | 1 ≤ densityRatio fP fQ k}.OrdConnected := by
    rw [hsuper_eq]
    exact Set.ordConnected_singleton
  have h1_0 : 1 ≤ densityRatio fP fQ 0 := by
    have : (0 : ℤ) ∈ ({0} : Set ℤ) := rfl
    rw [← hsuper_eq] at this
    exact this.2
  have hanti_tail : AntitoneOn (densityRatio fP fQ)
      (Set.Ici (0 : ℤ) \ {k ∈ Set.Ici (0 : ℤ) | 1 ≤ densityRatio fP fQ k}) := by
    rw [hsuper_eq]
    intro k hk m hm _
    have hk_pos : 0 < k := lt_of_le_of_ne hk.1 (Ne.symm hk.2)
    have hm_pos : 0 < m := lt_of_le_of_ne hm.1 (Ne.symm hm.2)
    rw [densityRatio_of_pos (poissonIntDensityNNReal_pos hr hm.1),
      densityRatio_of_pos (poissonIntDensityNNReal_pos hr hk.1),
      ENNReal.ofReal_le_ofReal_iff (by positivity),
      hrat_pos k hk_pos, hrat_pos m hm_pos]
  obtain ⟨hsto, hhr⟩ := prop_ylp_one_sided_score_int _ _ (J := Set.Ici 0)
    (fun k hk ↦ ⟨zipIntDensityNNReal_eq_zero_of_neg (not_le.mp hk),
      poissonIntDensityNNReal_eq_zero_of_neg (not_le.mp hk)⟩)
    (fun k hk ↦ ⟨zipIntDensityNNReal_pos hr hπ0 hπ1 hk, poissonIntDensityNNReal_pos hr hk⟩)
    (x₀ := 0) (Set.mem_Ici.mpr le_rfl) (fun _ hk ↦ hk) h1_0 hA_ord
  rw [hQ_eq] at hsto hhr
  exact ⟨hsuper_eq, hsto, hhr hanti_tail⟩

end CaseE

/-! ### Case (F): Nonincreasing Likelihood Ratio with Flat Plateau `[1/4, 3/4]` -/

section CaseF

/-- Nonincreasing piecewise-quadratic density on `[0, 1]` (`0 < ε < 1`) equal to `1` on the
central plateau `[1/4, 3/4]`. -/
noncomputable def caseFDensityNNReal (ε x : ℝ) : ℝ≥0 :=
  if x < 0 ∨ 1 < x then 0
  else if x ≤ 1 / 4 then Real.toNNReal (1 + ε * (1 - 4 * x) ^ 2)
  else if x ≤ 3 / 4 then 1
  else Real.toNNReal (1 - ε * (4 * x - 3) ^ 2)

lemma measurable_caseFDensityNNReal (ε : ℝ) : Measurable (caseFDensityNNReal ε) := by
  unfold caseFDensityNNReal
  refine Measurable.ite (measurableSet_Iio.union measurableSet_Ioi) measurable_const ?_
  refine Measurable.ite measurableSet_Iic (by fun_prop : Measurable fun x : ℝ ↦ _).real_toNNReal ?_
  refine Measurable.ite measurableSet_Iic measurable_const ?_
  exact (by fun_prop : Measurable fun x : ℝ ↦ _).real_toNNReal

lemma caseFDensityNNReal_eq_zero_of_not_mem {ε x : ℝ} (hx : x ∉ Set.Icc (0 : ℝ) 1) :
    caseFDensityNNReal ε x = 0 := by
  simp only [mem_Icc, not_and_or, not_le] at hx
  unfold caseFDensityNNReal
  exact ite_eq_left hx

lemma caseFDensityNNReal_coe_of_mem {ε x : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (caseFDensityNNReal ε x : ℝ) =
      if x ≤ 1 / 4 then 1 + ε * (1 - 4 * x) ^ 2
      else if x ≤ 3 / 4 then 1
      else 1 - ε * (4 * x - 3) ^ 2 := by
  have hnot : ¬ (x < 0 ∨ 1 < x) := by
    simp only [not_or, not_lt]
    exact hx
  unfold caseFDensityNNReal
  rw [ite_eq_right hnot]
  split_ifs with h1 h2
  · exact Real.coe_toNNReal _ (by positivity)
  · rfl
  · refine Real.coe_toNNReal _ ?_
    have hsq : (4 * x - 3) ^ 2 ≤ 1 := by nlinarith [hx.2, show 3 / 4 < x from lt_of_not_ge h2]
    nlinarith

lemma caseFDensityNNReal_pos {ε x : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < caseFDensityNNReal ε x := by
  rw [← NNReal.coe_pos, caseFDensityNNReal_coe_of_mem hε0 hε1 hx]
  split_ifs with h1 h2
  · positivity
  · exact zero_lt_one
  · have hsq : (4 * x - 3) ^ 2 ≤ 1 := by nlinarith [hx.2, show 3 / 4 < x from lt_of_not_ge h2]
    nlinarith

lemma isProbabilityMeasure_caseFDensityNNReal {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsProbabilityMeasure (volume.withDensity fun x ↦ (caseFDensityNNReal ε x : ℝ≥0∞)) := by
  have hint_piece : IntegrableOn
      (fun x : ℝ ↦
        if x ≤ 1 / 4 then 1 + ε * (1 - 4 * x) ^ 2
        else if x ≤ 3 / 4 then 1
        else 1 - ε * (4 * x - 3) ^ 2)
      (Set.Icc (0 : ℝ) 1) volume := by
    have heq1 :
        (fun x : ℝ ↦
          if x ≤ 1 / 4 then 1 + ε * (1 - 4 * x) ^ 2
          else if x ≤ 3 / 4 then 1
          else 1 - ε * (4 * x - 3) ^ 2) =
        (Set.Iic (1 / 4 : ℝ)).indicator (fun x : ℝ ↦ 1 + ε * (1 - 4 * x) ^ 2) +
          (Set.Iic (1 / 4 : ℝ))ᶜ.indicator
            ((Set.Iic (3 / 4 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) +
              (Set.Iic (3 / 4 : ℝ))ᶜ.indicator (fun x : ℝ ↦ 1 - ε * (4 * x - 3) ^ 2)) := by
      ext x
      simp only [Pi.add_apply, Set.indicator, Set.mem_Iic, Set.mem_compl_iff]
      split_ifs <;> linarith
    rw [heq1]
    refine ((by fun_prop : Continuous fun x : ℝ ↦ _).integrableOn_Icc.indicator
        measurableSet_Iic).add
      ((((continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ)).integrableOn_Icc.indicator
          measurableSet_Iic).add
        ((by fun_prop : Continuous fun x : ℝ ↦ _).integrableOn_Icc.indicator
          measurableSet_Iic.compl)).indicator measurableSet_Iic.compl)
  have hfun_ind : (fun x ↦ (caseFDensityNNReal ε x : ℝ)) =
      (Set.Icc (0 : ℝ) 1).indicator
        (fun x : ℝ ↦
          if x ≤ 1 / 4 then 1 + ε * (1 - 4 * x) ^ 2
          else if x ≤ 3 / 4 then 1
          else 1 - ε * (4 * x - 3) ^ 2) := by
    ext x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · simp [hx, caseFDensityNNReal_coe_of_mem hε0 hε1 hx]
    · simp [hx, caseFDensityNNReal_eq_zero_of_not_mem hx]
  have hint : Integrable (fun x ↦ (caseFDensityNNReal ε x : ℝ)) volume := by
    rw [hfun_ind, integrable_indicator_iff measurableSet_Icc]
    exact hint_piece
  have h01 : ∫ x in (0 : ℝ)..(1 / 4), (caseFDensityNNReal ε x : ℝ) = 1 / 4 + ε / 12 := by
    have hcongr : Set.EqOn (fun x ↦ (caseFDensityNNReal ε x : ℝ))
        (fun x ↦ 1 + ε * (1 - 4 * x) ^ 2) (Set.uIcc 0 (1 / 4)) := by
      intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      dsimp only
      rw [caseFDensityNNReal_coe_of_mem hε0 hε1 ⟨hx.1, hx.2.trans (by norm_num)⟩,
        ite_eq_left hx.2]
    rw [intervalIntegral.integral_congr hcongr]
    have hanti : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t - ε / 12 * (1 - 4 * t) ^ 3)
        (1 + ε * (1 - 4 * x) ^ 2) x := fun x ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 - 4 * t) (-4) x := by
        simpa [sub_eq_add_neg] using ((hasDerivAt_id' x).const_mul (-4 : ℝ)).add_const 1
      have hd : HasDerivAt (fun t : ℝ ↦ ε / 12 * (1 - 4 * t) ^ 3)
          (ε / 12 * (3 * (1 - 4 * x) ^ 2 * (-4))) x :=
        (hlin.pow 3).const_mul (ε / 12)
      exact ((hasDerivAt_id' x).sub hd).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hanti x)
      ((by fun_prop : Continuous fun x : ℝ ↦ 1 + ε * (1 - 4 * x) ^ 2).intervalIntegrable _ _)]
    ring
  have h12 : ∫ x in (1 / 4 : ℝ)..(3 / 4), (caseFDensityNNReal ε x : ℝ) = 1 / 2 := by
    have hcongr : Set.EqOn (fun x ↦ (caseFDensityNNReal ε x : ℝ))
        (fun _ ↦ (1 : ℝ)) (Set.uIcc (1 / 4) (3 / 4)) := by
      intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      rcases eq_or_lt_of_le hx.1 with rfl | hgt
      · dsimp only
        rw [caseFDensityNNReal_coe_of_mem hε0 hε1 (by norm_num), ite_eq_left le_rfl]
        ring
      · dsimp only
        rw [caseFDensityNNReal_coe_of_mem hε0 hε1 ⟨(by norm_num : (0 : ℝ) ≤ 1 / 4).trans hgt.le,
          hx.2.trans (by norm_num)⟩, ite_eq_right (not_le.mpr hgt), ite_eq_left hx.2]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]
    norm_num
  have h23 : ∫ x in (3 / 4 : ℝ)..1, (caseFDensityNNReal ε x : ℝ) = 1 / 4 - ε / 12 := by
    have hcongr : Set.EqOn (fun x ↦ (caseFDensityNNReal ε x : ℝ))
        (fun x ↦ 1 - ε * (4 * x - 3) ^ 2) (Set.uIcc (3 / 4) 1) := by
      intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      rcases eq_or_lt_of_le hx.1 with rfl | hgt
      · dsimp only
        rw [caseFDensityNNReal_coe_of_mem hε0 hε1 (by norm_num),
          ite_eq_right (by norm_num), ite_eq_left le_rfl]
        ring
      · dsimp only
        rw [caseFDensityNNReal_coe_of_mem hε0 hε1
            ⟨(by norm_num : (0 : ℝ) ≤ 3 / 4).trans hgt.le, hx.2⟩,
          ite_eq_right (not_le.mpr ((by norm_num : (1 : ℝ) / 4 < 3 / 4).trans hgt)),
          ite_eq_right (not_le.mpr hgt)]
    rw [intervalIntegral.integral_congr hcongr]
    have hanti : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t - ε / 12 * (4 * t - 3) ^ 3)
        (1 - ε * (4 * x - 3) ^ 2) x := fun x ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ 4 * t - 3) 4 x := by
        simpa using ((hasDerivAt_id' x).const_mul 4).sub_const 3
      have hd : HasDerivAt (fun t : ℝ ↦ ε / 12 * (4 * t - 3) ^ 3)
          (ε / 12 * (3 * (4 * x - 3) ^ 2 * 4)) x :=
        (hlin.pow 3).const_mul (ε / 12)
      exact ((hasDerivAt_id' x).sub hd).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hanti x)
      ((by fun_prop : Continuous fun x : ℝ ↦ 1 - ε * (4 * x - 3) ^ 2).intervalIntegrable _ _)]
    ring
  have htot : ∫ x, (caseFDensityNNReal ε x : ℝ) = 1 := by
    have hsupp : ∫ x, (caseFDensityNNReal ε x : ℝ) =
        ∫ x in (0 : ℝ)..1, (caseFDensityNNReal ε x : ℝ) := by
      conv_lhs => rw [hfun_ind]
      rw [integral_indicator measurableSet_Icc, ← setIntegral_congr_set Ioc_ae_eq_Icc,
        ← intervalIntegral.integral_of_le zero_le_one]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hx
      exact (caseFDensityNNReal_coe_of_mem hε0 hε1 hx).symm
    rw [hsupp,
      ← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 4)
        (hint.intervalIntegrable) (hint.intervalIntegrable),
      ← intervalIntegral.integral_add_adjacent_intervals (a := 1 / 4) (b := 3 / 4) (c := 1)
        (hint.intervalIntegrable) (hint.intervalIntegrable),
      h01, h12, h23]
    ring
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hlint : (∫⁻ x, (caseFDensityNNReal ε x : ℝ≥0∞)) =
      ENNReal.ofReal (∫ x, (caseFDensityNNReal ε x : ℝ)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _)]
    refine lintegral_congr fun x ↦ ?_
    simp [ENNReal.ofReal]
  rw [hlint, htot, ENNReal.ofReal_one]

/-- **Nonincreasing flat-plateau density versus `U[0, 1]`**: for `0 < ε < 1`, `Q = U[0, 1]`,
and `P` with flat-plateau density `caseFDensityNNReal ε`, `ℓ = f_P` is nonincreasing on `[0, 1]` so
`P ≤_lr Q` (and hence `P ≤_hr Q` and `P ≤_st Q`), while `log ℓ` vanishes identically on
`[1/4, 3/4]` so `HasTwoRootsNegTail` fails. -/
theorem ex_ylp_caseF_flat_plateau_uniform {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    LikelihoodRatioOrderLe (caseFDensityNNReal ε) uniform01DensityNNReal ∧
      ¬ HasTwoRootsNegTail
        (densityRatio (caseFDensityNNReal ε) uniform01DensityNNReal) (Set.Icc 0 1) ∧
      StochLe
        (volume.withDensity fun x ↦ (caseFDensityNNReal ε x : ℝ≥0∞))
        (TauCeti.Probability.uniformMeasure 0 1) ∧
      HazardRateOrderLe
        (volume.withDensity fun x ↦ (caseFDensityNNReal ε x : ℝ≥0∞))
        (TauCeti.Probability.uniformMeasure 0 1) := by
  have hQ_eq : (volume.withDensity fun x ↦ (uniform01DensityNNReal x : ℝ≥0∞)) =
      TauCeti.Probability.uniformMeasure 0 1 :=
    withDensity_uniform01DensityNNReal_eq
  have : IsProbabilityMeasure (volume.withDensity fun x ↦ (caseFDensityNNReal ε x : ℝ≥0∞)) :=
    isProbabilityMeasure_caseFDensityNNReal hε0 hε1
  have : IsProbabilityMeasure (volume.withDensity fun x ↦ (uniform01DensityNNReal x : ℝ≥0∞)) := by
    rw [hQ_eq]
    exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  have hanti_all : AntitoneOn (densityRatio (caseFDensityNNReal ε) uniform01DensityNNReal)
      (Set.Icc 0 1) := by
    intro x hx y hy hxy
    rw [densityRatio_of_pos (uniform01DensityNNReal_pos hy),
      densityRatio_of_pos (uniform01DensityNNReal_pos hx),
      ENNReal.ofReal_le_ofReal_iff (by positivity),
      uniform01DensityNNReal_coe_of_mem hx, uniform01DensityNNReal_coe_of_mem hy,
      div_one, div_one, caseFDensityNNReal_coe_of_mem hε0 hε1 hy,
      caseFDensityNNReal_coe_of_mem hε0 hε1 hx]
    split_ifs with hy1 hx1 hx2 hy2 hx1' hx2' hy2' hx1''
    · have h1 : 0 ≤ 1 - 4 * y := by linarith
      have h2 : 1 - 4 * y ≤ 1 - 4 * x := by linarith
      have hsq : (1 - 4 * y) ^ 2 ≤ (1 - 4 * x) ^ 2 := by nlinarith
      nlinarith [hε0]
    · linarith
    · linarith
    · nlinarith [hε0, sq_nonneg (1 - 4 * x)]
    · exact le_rfl
    · linarith
    · nlinarith [hε0, sq_nonneg (1 - 4 * x), sq_nonneg (4 * y - 3)]
    · nlinarith [hε0, sq_nonneg (4 * y - 3)]
    · have h1 : 0 ≤ 4 * x - 3 := by linarith
      have h2 : 4 * x - 3 ≤ 4 * y - 3 := by linarith
      have hsq : (4 * x - 3) ^ 2 ≤ (4 * y - 3) ^ 2 := by nlinarith
      nlinarith [hε0]
  have hlr : LikelihoodRatioOrderLe (caseFDensityNNReal ε) uniform01DensityNNReal := by
    have hsupp : supportUnion (caseFDensityNNReal ε) uniform01DensityNNReal = Set.Icc 0 1 := by
      ext x
      simp only [mem_supportUnion_iff]
      refine ⟨fun h ↦ ?_, fun hx ↦ Or.inl (caseFDensityNNReal_pos hε0 hε1 hx)⟩
      by_contra hnot
      simp [caseFDensityNNReal_eq_zero_of_not_mem hnot,
        uniform01DensityNNReal_eq_zero_of_not_mem hnot] at h
    rw [likelihoodRatioOrderLe_def, hsupp]
    exact hanti_all
  have hnot_ylp : ¬ HasTwoRootsNegTail
      (densityRatio (caseFDensityNNReal ε) uniform01DensityNNReal) (Set.Icc 0 1) := by
    rintro ⟨r₁, r₂, _, h1, h2, h3⟩
    have hrat_mid : ∀ z : ℝ, 1 / 4 < z → z ≤ 3 / 4 →
        densityRatio (caseFDensityNNReal ε) uniform01DensityNNReal z = 1 :=
      fun z hz1 hz2 ↦ by
        have hcc : z ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        rw [densityRatio_of_pos (uniform01DensityNNReal_pos hcc),
          caseFDensityNNReal_coe_of_mem hε0 hε1 hcc, ite_eq_right (not_le.mpr hz1),
          ite_eq_left hz2, uniform01DensityNNReal_coe_of_mem hcc, div_one, ENNReal.ofReal_one]
    have hroot : ∀ z : ℝ, z ∈ Set.Icc (0 : ℝ) 1 →
        densityRatio (caseFDensityNNReal ε) uniform01DensityNNReal z = 1 → z = r₁ ∨ z = r₂ := by
      intro z hz hrat
      rcases lt_trichotomy z r₁ with hlt | rfl | hgt
      · exact False.elim ((h1 z hz hlt).ne hrat)
      · exact Or.inl rfl
      · rcases lt_trichotomy z r₂ with hlt2 | rfl | hgt2
        · exact False.elim ((h3 z hz hgt hlt2).ne' hrat)
        · exact Or.inr rfl
        · exact False.elim ((h2 z hz hgt2).ne hrat)
    rcases hroot (1 / 3) (by norm_num)
        (hrat_mid (1 / 3) (by norm_num) (by norm_num)) with h | h <;>
      rcases hroot (1 / 2) (by norm_num)
        (hrat_mid (1 / 2) (by norm_num) (by norm_num)) with h' | h' <;>
      rcases hroot (2 / 3) (by norm_num)
        (hrat_mid (2 / 3) (by norm_num) (by norm_num)) with h'' | h'' <;>
      linarith
  have hcont : ContinuousWithinAt
      (fun x ↦ (caseFDensityNNReal ε x : ℝ) / (uniform01DensityNNReal x : ℝ) - 1)
      (Set.Icc 0 1) 0 := by
    have hcont_lin : Continuous (fun x : ℝ ↦ 1 + ε * (1 - 4 * x) ^ 2 - 1) := by fun_prop
    refine hcont_lin.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
        self_mem_nhdsWithin] with x hx14 hx
      rw [caseFDensityNNReal_coe_of_mem hε0 hε1 hx, ite_eq_left (Set.mem_Iio.mp hx14).le,
        uniform01DensityNNReal_coe_of_mem hx, div_one]
    · rw [caseFDensityNNReal_coe_of_mem hε0 hε1 (by norm_num), ite_eq_left (by norm_num),
        uniform01DensityNNReal_coe_of_mem (by norm_num), div_one]
  have hsign : HasTwoSignChangesNonposTail
      (fun x ↦ (caseFDensityNNReal ε x : ℝ) / (uniform01DensityNNReal x : ℝ) - 1)
      (Set.Icc 0 1) := by
    refine ⟨0, 3 / 4, by norm_num, fun x hx hlt ↦ False.elim (not_lt_of_ge hx.1 hlt), ?_, ?_⟩
    · intro x hx _ hxr
      dsimp only
      rw [caseFDensityNNReal_coe_of_mem hε0 hε1 hx, uniform01DensityNNReal_coe_of_mem hx, div_one]
      split_ifs with h1 h2
      · nlinarith [hε0, sq_nonneg (1 - 4 * x)]
      · norm_num
      · exact False.elim (not_lt_of_ge hxr.le (lt_of_not_ge h2))
    · intro x hx hrx
      dsimp only
      rw [caseFDensityNNReal_coe_of_mem hε0 hε1 hx, uniform01DensityNNReal_coe_of_mem hx, div_one,
        ite_eq_right (by linarith), ite_eq_right (not_le.mpr hrx)]
      nlinarith [hε0, sq_nonneg (4 * x - 3)]
  have h1 : 1 ≤ densityRatio (caseFDensityNNReal ε) uniform01DensityNNReal 0 := by
    rw [densityRatio_of_pos (uniform01DensityNNReal_pos (by norm_num)), ← ENNReal.ofReal_one,
      ENNReal.ofReal_le_ofReal_iff (by positivity),
      caseFDensityNNReal_coe_of_mem hε0 hε1 (by norm_num), ite_eq_left (by norm_num),
      uniform01DensityNNReal_coe_of_mem (by norm_num), div_one]
    nlinarith
  obtain ⟨hsto, hhr⟩ := prop_ylp_kernel_real (J := Set.Icc 0 1)
    (measurable_caseFDensityNNReal ε) measurable_uniform01DensityNNReal
    (fun x hx ↦ ⟨caseFDensityNNReal_eq_zero_of_not_mem hx,
      uniform01DensityNNReal_eq_zero_of_not_mem hx⟩)
    (fun x hx ↦ ⟨caseFDensityNNReal_pos hε0 hε1 hx, uniform01DensityNNReal_pos hx⟩)
    (x₀ := 0) (by norm_num) (fun _ hx ↦ hx.1) zero_lt_one
    (fun _ hx ↦ ⟨hx.1.le, hx.2.le.trans (by norm_num)⟩)
    hcont hsign (fun h0 ↦ False.elim (by
      rw [caseFDensityNNReal_coe_of_mem hε0 hε1 (by norm_num), ite_eq_left (by norm_num),
        uniform01DensityNNReal_coe_of_mem (by norm_num), div_one] at h0
      nlinarith))
  rw [hQ_eq] at hsto hhr
  exact ⟨hlr, hnot_ylp, hsto.mpr h1, (hhr (hanti_all.mono fun _ hx ↦ hx.1)).mpr h1⟩

end CaseF

end Papers.arxiv_2605_11973
