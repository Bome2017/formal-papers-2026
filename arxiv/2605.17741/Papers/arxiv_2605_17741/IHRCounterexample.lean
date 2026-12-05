module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shumin Ma, Daniel Zhuoyu Long, Lijian Lu,
   "From Optimization to Satisficing: Robust Screening under Distributional Ambiguity",
   arXiv:2605.17741, https://arxiv.org/abs/2605.17741. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_17741/README.md.
-/

public import Papers.arxiv_2605_17741.RSRoDominance
public import Papers.arxiv_2605_17741.BuyerSurplusPP

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Explicit IHR Counterexample to Appendix Lemma A-2 and Theorem 5

Formalizes `ihrCounterexampleDist`, an explicit Myerson-regular increasing-hazard-rate (IHR)
valuation distribution on `[0, 1]` whose hazard rate fails convexity across `x = 7 / 100`,
refuting both the sign-corrected iso-revenue sensitivity inequality (Appendix Lemma A-2
`lem-ifr-sensitivity`) and the universal `RsRoDominance` claim (Theorem 5
`thm_universal-dominance-rs-ro`) when convexity is omitted, under standard Lean axioms.

## Main declarations

- `ihrDensity`, `ihrCounterexampleDist`, `hasIncreasingHazardRate_ihrCounterexampleDist`: explicit
  continuous-density IHR distribution on `[0, 1]`.
- `lem_ifr_sensitivity_ihr_counterexample`: refutes
  $\mathcal{R}'(u(c)) \le -\vartheta(w(c)/u(c)) \mathcal{R}'(w(c))$ at $c = 141 / 2500$.
- `thm_rs_ro_dominance_ihr_counterexample`: refutes universal `RsRoDominance` under mere
  increasing hazard rate (`M_RO.m 1 < M_RS.m 1` and `M_RS.buyerSurplus 1 < M_RO.buyerSurplus 1`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal BigOperators

namespace Papers.arxiv_2605_17741

private lemma unitDist_of_density {f : ℝ → ℝ} (F : ℝ → ℝ) (hf_cont : ContinuousOn f (Icc 0 1))
    (hf_nn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x) (hF1 : F 1 = 1)
    (hF_int : ∀ t ∈ Icc (0 : ℝ) 1, ∫ x in (0 : ℝ)..t, f x = F t) :
    let μ := volume.withDensity fun x ↦ ENNReal.ofReal (if x ∈ Icc (0 : ℝ) 1 then f x else 0)
    IsUnitDist μ ∧ NullSingletonClass μ ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ProbabilityTheory.cdf μ x = F x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ccdf μ x = 1 - F x) := by
  intro μ
  have hIcc : ∀ t ∈ Icc (0 : ℝ) 1, μ (Icc 0 t) = ENNReal.ofReal (F t) := fun t ht ↦ by
    have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp
      ((hf_cont.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
        (μ := volume))
    rw [withDensity_apply _ measurableSet_Icc]
    refine (show (∫⁻ x in Icc 0 t, ENNReal.ofReal (if x ∈ Icc 0 1 then f x else 0)) =
        ∫⁻ x in Icc 0 t, ENNReal.ofReal (f x) from
      setLIntegral_congr_fun measurableSet_Icc fun x hx ↦ by
        simp only [Icc_subset_Icc_right ht.2 hx, ↓reduceIte]).trans ?_
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, ← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ hf_nn x ⟨hx.1.le, hx.2.trans ht.2⟩),
      ← intervalIntegral.integral_of_le ht.1, hF_int t ht]
  have hcompl : μ (Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [withDensity_apply _ measurableSet_Icc.compl]
    exact (setLIntegral_congr_fun measurableSet_Icc.compl fun x hx ↦ by
      simp only [show x ∉ Icc (0 : ℝ) 1 from hx, ↓reduceIte, ENNReal.ofReal_zero]).trans
      lintegral_zero
  have hprob : IsProbabilityMeasure μ := ⟨by
    rw [← union_compl_self (Icc (0 : ℝ) 1), measure_union disjoint_compl_right
      measurableSet_Icc.compl, hcompl, add_zero, hIcc 1 ⟨zero_le_one, le_rfl⟩, hF1,
      ENNReal.ofReal_one]⟩
  have hno : NullSingletonClass μ := ⟨fun x ↦ by
    rw [withDensity_apply _ (measurableSet_singleton x), setLIntegral_measure_zero _ _ (by simp)]⟩
  have hcdf : ∀ x ∈ Icc (0 : ℝ) 1, ProbabilityTheory.cdf μ x = F x := fun x hx ↦ by
    have hsplit : Iic x = Iio 0 ∪ Icc 0 x := Set.ext fun y ↦ by
      simp only [mem_Iic, mem_union, mem_Iio, mem_Icc]
      exact ⟨fun hy ↦ (lt_or_ge y 0).imp id fun h0 ↦ ⟨h0, hy⟩,
        fun h ↦ h.elim (fun h0 ↦ h0.le.trans hx.1) And.right⟩
    rw [cdf_eq_real, measureReal_def, hsplit,
      measure_union (disjoint_left.mpr fun _ h1 (h2 : _ ∈ Icc 0 x) ↦ not_lt_of_ge h2.1 h1)
        measurableSet_Icc,
      measure_mono_null (show Iio (0 : ℝ) ⊆ (Icc 0 1)ᶜ from fun _ hy h ↦ not_lt_of_ge h.1 hy)
        hcompl, zero_add, hIcc x hx, ENNReal.toReal_ofReal (hF_int x hx ▸
          intervalIntegral.integral_nonneg hx.1 fun y hy ↦ hf_nn y ⟨hy.1, hy.2.trans hx.2⟩)]
  exact ⟨⟨hprob, hcompl⟩, hno, hcdf, fun x hx ↦ by rw [ccdf_def, hcdf x hx]⟩

private noncomputable def ihrExtraHaz (x : ℝ) : ℝ :=
  if x ≤ 3 / 50 then 0 else if x ≤ 7 / 100 then 1000 * (x - 3 / 50) else 10

private noncomputable def ihrCumHaz (x : ℝ) : ℝ :=
  if x ≤ 3 / 50 then 0
  else if x ≤ 7 / 100 then 500 * (x - 3 / 50) ^ 2
  else 10 * (x - 13 / 200)

private noncomputable def ihrCDF (x : ℝ) : ℝ :=
  1 - (1 - x) * Real.exp (-ihrCumHaz x)

/-- Continuous positive density for the explicit IHR counterexample `ihrCounterexampleDist`:
$f(x) = \exp(-H_1(x)) \bigl(1 + (1 - x) h_1(x)\bigr)$ where $h_1$ ramps linearly from `0` to `10`
on `[3/50, 7/100]`. -/
noncomputable def ihrDensity (x : ℝ) : ℝ :=
  Real.exp (-ihrCumHaz x) * (1 + (1 - x) * ihrExtraHaz x)

/-- Explicit distribution on `[0, 1]` having monotone (non-convex) hazard rate
$h(x) = (1 - x)^{-1} + h_1(x)$ on `(0, 1)`. -/
noncomputable def ihrCounterexampleDist : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (if x ∈ Icc (0 : ℝ) 1 then ihrDensity x else 0)

/-- Definitional unfolding of `ihrCounterexampleDist`. -/
theorem ihrCounterexampleDist_def :
    ihrCounterexampleDist =
      volume.withDensity fun x ↦ ENNReal.ofReal (if x ∈ Icc (0 : ℝ) 1 then ihrDensity x else 0) :=
  by rfl

private lemma ihrExtraHaz_eq_clamp (x : ℝ) :
    ihrExtraHaz x = 10 * max 0 (min 1 (100 * (x - 3 / 50))) := by
  dsimp only [ihrExtraHaz]; split_ifs with h1 h2
  · rw [min_eq_right (by linarith), max_eq_left (by linarith), mul_zero]
  · rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
  · rw [min_eq_left (by linarith), max_eq_right (by norm_num)]; ring

private lemma ihrExtraHaz_nonneg (x : ℝ) : 0 ≤ ihrExtraHaz x := by
  rw [ihrExtraHaz_eq_clamp]; exact mul_nonneg (by norm_num) (le_max_left _ _)

private lemma monotone_ihrExtraHaz : Monotone ihrExtraHaz := fun _ _ hxy ↦ by
  simp only [ihrExtraHaz_eq_clamp]
  exact mul_le_mul_of_nonneg_left
    (max_le_max le_rfl (min_le_min le_rfl (by linarith))) (by norm_num)

private lemma continuous_ihrExtraHaz : Continuous ihrExtraHaz := by
  rw [show ihrExtraHaz = fun x ↦ 10 * max 0 (min 1 (100 * (x - 3 / 50))) from
    funext ihrExtraHaz_eq_clamp]
  fun_prop

private lemma ihrExtraHaz_le {x : ℝ} (h : x ≤ 3 / 50) : ihrExtraHaz x = 0 := by
  dsimp only [ihrExtraHaz]; split_ifs <;> linarith

private lemma ihrExtraHaz_mid {x : ℝ} (h1 : 3 / 50 < x) (h2 : x ≤ 7 / 100) :
    ihrExtraHaz x = 1000 * (x - 3 / 50) := by
  dsimp only [ihrExtraHaz]; split_ifs <;> linarith

private lemma ihrExtraHaz_ge {x : ℝ} (h : 7 / 100 < x) : ihrExtraHaz x = 10 := by
  dsimp only [ihrExtraHaz]; split_ifs <;> linarith

private lemma ihrCumHaz_le {x : ℝ} (h : x ≤ 3 / 50) : ihrCumHaz x = 0 := by
  dsimp only [ihrCumHaz]; split_ifs <;> linarith

private lemma ihrCumHaz_mid {x : ℝ} (h1 : 3 / 50 < x) (h2 : x ≤ 7 / 100) :
    ihrCumHaz x = 500 * (x - 3 / 50) ^ 2 := by
  dsimp only [ihrCumHaz]; split_ifs <;> linarith

private lemma ihrCumHaz_ge {x : ℝ} (h : 7 / 100 ≤ x) :
    ihrCumHaz x = 10 * (x - 13 / 200) := by
  dsimp only [ihrCumHaz]
  split_ifs with h1 h2
  · linarith
  · rw [le_antisymm h2 h]; norm_num
  · rfl

private lemma hasDerivAt_ihrCumHaz (x : ℝ) : HasDerivAt ihrCumHaz (ihrExtraHaz x) x := by
  have hd_mid : ∀ t : ℝ, HasDerivAt (fun y ↦ 500 * (y - 3 / 50) ^ 2) (1000 * (t - 3 / 50)) t :=
    fun t ↦ ((((hasDerivAt_id' t).sub_const _).pow 2).const_mul 500).congr_deriv (by ring)
  have hd_hi : ∀ t : ℝ, HasDerivAt (fun y ↦ 10 * (y - 13 / 200)) 10 t := fun t ↦
    (((hasDerivAt_id' t).sub_const _).const_mul 10).congr_deriv (by ring)
  rcases lt_trichotomy x (3 / 50) with hx1 | rfl | hx1
  · rw [ihrExtraHaz_le hx1.le]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds hx1) fun t ht ↦ ihrCumHaz_le ht.out.le)
  · rw [ihrExtraHaz_le le_rfl, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (3 / 50 : ℝ))]
    refine ((hasDerivWithinAt_const (3 / 50 : ℝ) (Iic (3 / 50)) (0 : ℝ)).congr_of_eventuallyEq
      (eventually_of_mem self_mem_nhdsWithin fun t (ht : t ≤ 3 / 50) ↦ ihrCumHaz_le ht)
      (ihrCumHaz_le le_rfl)).union ?_
    have hmem : Ici (3 / 50 : ℝ) ∩ Iio (7 / 100) ∈ 𝓝[Ici (3 / 50)] (3 / 50) :=
      inter_mem_nhdsWithin _ (Iio_mem_nhds (by norm_num : (3 / 50 : ℝ) < 7 / 100))
    exact ((hd_mid (3 / 50)).congr_deriv (by ring)).hasDerivWithinAt.congr_of_eventuallyEq
      (eventually_of_mem hmem fun t ⟨ht3, ht7⟩ ↦ by
        rcases eq_or_lt_of_le (ht3 : 3 / 50 ≤ t) with rfl | hgt
        · change ihrCumHaz (3 / 50) = 500 * (3 / 50 - 3 / 50) ^ 2
          rw [ihrCumHaz_le le_rfl]; ring
        · exact ihrCumHaz_mid hgt (ht7 : t < 7 / 100).le)
      (by rw [ihrCumHaz_le le_rfl]; ring)
  · rcases lt_trichotomy x (7 / 100) with hx2 | rfl | hx2
    · rw [ihrExtraHaz_mid hx1 hx2.le]
      exact (hd_mid x).congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhds hx1 hx2)
        fun t ht ↦ ihrCumHaz_mid ht.1 ht.2.le)
    · rw [ihrExtraHaz_mid hx1 le_rfl, ← hasDerivWithinAt_univ,
        ← Set.Iic_union_Ici (a := (7 / 100 : ℝ))]
      have hleft : Iic (7 / 100 : ℝ) ∩ Ioi (3 / 50) ∈ 𝓝[Iic (7 / 100)] (7 / 100) :=
        inter_mem_nhdsWithin _ (Ioi_mem_nhds (by norm_num : (3 / 50 : ℝ) < 7 / 100))
      refine (((hd_mid (7 / 100)).congr_deriv (by ring)).hasDerivWithinAt.congr_of_eventuallyEq
        (eventually_of_mem hleft fun t ⟨ht7, ht3⟩ ↦ ihrCumHaz_mid ht3 ht7)
        (ihrCumHaz_mid hx1 le_rfl)).union ?_
      exact ((((hd_hi (7 / 100)).congr_deriv (by ring)).hasDerivWithinAt
          (s := Ici (7 / 100 : ℝ))).congr_of_eventuallyEq
        (eventually_of_mem self_mem_nhdsWithin fun t (ht7 : 7 / 100 ≤ t) ↦ ihrCumHaz_ge ht7)
        (by rw [ihrCumHaz_ge le_rfl]))
    · rw [ihrExtraHaz_ge hx2]
      exact (hd_hi x).congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds hx2) fun t ht ↦
        ihrCumHaz_ge (ht.out : 7 / 100 < t).le)

private lemma hasDerivAt_ihrCDF (x : ℝ) : HasDerivAt ihrCDF (ihrDensity x) x :=
  ((hasDerivAt_const x (1 : ℝ)).sub (((hasDerivAt_id' x).const_sub 1).mul
    (hasDerivAt_ihrCumHaz x).neg.exp)).congr_deriv
      (by dsimp only [ihrDensity, Pi.neg_apply]; ring)

private lemma continuous_ihrDensity : Continuous ihrDensity := by
  have hc : Continuous ihrCumHaz :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_ihrCumHaz x).continuousAt
  exact (Real.continuous_exp.comp hc.neg).mul (continuous_const.add
    ((continuous_const.sub continuous_id).mul continuous_ihrExtraHaz))

private lemma ihrCounterexampleDist_props :
    IsUnitDist ihrCounterexampleDist ∧ NullSingletonClass ihrCounterexampleDist ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ProbabilityTheory.cdf ihrCounterexampleDist x = ihrCDF x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ccdf ihrCounterexampleDist x = (1 - x) * Real.exp (-ihrCumHaz x)) := by
  have hF0 : ihrCDF 0 = 0 := by simp [ihrCDF, ihrCumHaz]; norm_num
  have hF1 : ihrCDF 1 = 1 := by simp [ihrCDF]
  have hpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ ihrDensity x := fun x hx ↦ mul_nonneg (Real.exp_pos _).le
    (by linarith [mul_nonneg (sub_nonneg.mpr hx.2) (ihrExtraHaz_nonneg x)])
  have hint : ∀ t ∈ Icc (0 : ℝ) 1, ∫ x in (0 : ℝ)..t, ihrDensity x = ihrCDF t := fun t _ ↦ by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_ihrCDF x)
      (continuous_ihrDensity.intervalIntegrable (μ := volume) 0 t), hF0, sub_zero]
  simpa only [ihrCounterexampleDist, ihrCDF, sub_sub_cancel] using
    unitDist_of_density ihrCDF continuous_ihrDensity.continuousOn hpos hF1 hint

/-- `ihrCounterexampleDist` has increasing hazard rate on `(0, 1)` (hence is Myerson-regular),
while its hazard rate fails convexity across `x = 7 / 100`. -/
theorem hasIncreasingHazardRate_ihrCounterexampleDist :
    HasIncreasingHazardRate ihrCounterexampleDist ihrDensity := by
  obtain ⟨hP₀, hno, hcdf, hccdf⟩ := ihrCounterexampleDist_props
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (ProbabilityTheory.cdf ihrCounterexampleDist) (ihrDensity x) x :=
    fun x hx ↦ (hasDerivAt_ihrCDF x).congr_of_eventuallyEq
      (eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun t ht ↦ hcdf t ⟨ht.1.le, ht.2.le⟩)
  have hf_pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < ihrDensity x := fun x hx ↦ mul_pos (Real.exp_pos _)
    (by linarith [mul_nonneg (sub_nonneg.mpr hx.2.le) (ihrExtraHaz_nonneg x)])
  have hhaz_eq : ∀ x ∈ Ioo (0 : ℝ) 1,
      ihrDensity x / ccdf ihrCounterexampleDist x = ihrExtraHaz x + (1 - x)⁻¹ := fun x hx ↦ by
    rw [hccdf x ⟨hx.1.le, hx.2.le⟩, ihrDensity]
    field_simp [(Real.exp_pos (-ihrCumHaz x)).ne', (sub_pos.mpr hx.2).ne']; ring
  have hmono_haz : MonotoneOn (fun x ↦ ihrDensity x / ccdf ihrCounterexampleDist x) (Ioo 0 1) :=
    fun x hx y hy hxy ↦ by
      dsimp only; rw [hhaz_eq x hx, hhaz_eq y hy]
      exact add_le_add (monotone_ihrExtraHaz hxy)
        (inv_anti₀ (sub_pos.mpr hy.2) (sub_le_sub_left hxy 1))
  exact ⟨hasRegularDensity_of_monotoneOn_hazardRate hP₀ hderiv hf_pos hmono_haz,
    continuous_ihrDensity.continuousOn, hmono_haz⟩

private noncomputable def taylor6 (y : ℝ) : ℝ :=
  1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120

private lemma exp_lo_6 {x : ℝ} (hx : 0 ≤ x) : (taylor6 (x / 2)) ^ 2 ≤ Real.exp x := by
  have hsum := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ x / 2) 6
  rw [show (∑ m ∈ Finset.range 6, (x / 2) ^ m / (m.factorial : ℝ)) = taylor6 (x / 2) by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial, taylor6]
    norm_num] at hsum
  have hsq := pow_le_pow_left₀ (by dsimp [taylor6]; positivity) hsum 2
  rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero] at hsq

private lemma exp_hi_6 {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    Real.exp x ≤ (taylor6 (x / 2) + 7 * (x / 2) ^ 6 / 4320) ^ 2 := by
  have hbd := Real.exp_bound' (by linarith : 0 ≤ x / 2) (by linarith : x / 2 ≤ 1)
    (by norm_num : 0 < 6)
  rw [show (∑ m ∈ Finset.range 6, (x / 2) ^ m / (m.factorial : ℝ)) +
      (x / 2) ^ 6 * ((6 : ℕ) + 1) / (((6 : ℕ).factorial : ℝ) * (6 : ℕ)) =
      taylor6 (x / 2) + 7 * (x / 2) ^ 6 / 4320 by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial, taylor6]
    norm_num; ring] at hbd
  have hsq := pow_le_pow_left₀ (Real.exp_pos _).le hbd 2
  rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero] at hsq

private lemma rat_lt_exp_neg {x q : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) (hq : 0 < q)
    (h : (taylor6 (x / 2) + 7 * (x / 2) ^ 6 / 4320) ^ 2 < q⁻¹) : q < Real.exp (-x) := by
  rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos x), ← lt_div_iff₀' hq, div_eq_mul_inv,
    one_mul]; exact (exp_hi_6 hx0 hx2).trans_lt h

private lemma exp_neg_lt_rat {x q : ℝ} (hx0 : 0 ≤ x) (hq : 0 < q)
    (h : q⁻¹ < (taylor6 (x / 2)) ^ 2) : Real.exp (-x) < q := by
  rw [Real.exp_neg, ← one_div, div_lt_iff₀ (Real.exp_pos x), ← div_lt_iff₀' hq, div_eq_mul_inv,
    one_mul]; exact h.trans_le (exp_lo_6 hx0)

private lemma rat_lt_log {a b : ℝ} (ha0 : 0 ≤ a) (ha2 : a ≤ 2) (hb : 0 < b)
    (h : (taylor6 (a / 2) + 7 * (a / 2) ^ 6 / 4320) ^ 2 < b) : a < Real.log b := by
  rw [Real.lt_log_iff_exp_lt hb]; exact (exp_hi_6 ha0 ha2).trans_lt h

private lemma log_lt_rat {a b : ℝ} (ha0 : 0 ≤ a) (hb : 0 < b)
    (h : b < (taylor6 (a / 2)) ^ 2) : Real.log b < a := by
  rw [Real.log_lt_iff_lt_exp hb]; exact h.trans_le (exp_lo_6 ha0)

private lemma ihr_ccdf_le_006 {x : ℝ} (hx0 : 0 ≤ x) (hx6 : x ≤ 3 / 50) :
    ccdf ihrCounterexampleDist x = 1 - x := by
  rw [ihrCounterexampleDist_props.2.2.2 x ⟨hx0, hx6.trans (by norm_num)⟩, ihrCumHaz_le hx6,
    neg_zero, Real.exp_zero, mul_one]

private lemma ihr_ccdf_ge_007 {x : ℝ} (hx7 : 7 / 100 ≤ x) (hx1 : x ≤ 1) :
    ccdf ihrCounterexampleDist x = (1 - x) * Real.exp (-10 * (x - 13 / 200)) := by
  rw [ihrCounterexampleDist_props.2.2.2 x ⟨(by linarith : (0 : ℝ) ≤ x), hx1⟩, ihrCumHaz_ge hx7]
  congr 2; ring

private lemma ihr_postedRev_le_006 {x : ℝ} (hx0 : 0 ≤ x) (hx6 : x ≤ 3 / 50) :
    postedRevenue ihrCounterexampleDist x = x * (1 - x) := by
  have := ihrCounterexampleDist_props.1.isProbabilityMeasure
  have := ihrCounterexampleDist_props.2.1
  rw [postedRevenue_def, leftCcdf_eq_ccdf_of_noAtoms, ihr_ccdf_le_006 hx0 hx6]

private lemma ihr_postedRev_ge_007 {x : ℝ} (hx7 : 7 / 100 ≤ x) (hx1 : x ≤ 1) :
    postedRevenue ihrCounterexampleDist x = x * (1 - x) * Real.exp (-10 * (x - 13 / 200)) := by
  have := ihrCounterexampleDist_props.1.isProbabilityMeasure
  have := ihrCounterexampleDist_props.2.1
  rw [postedRevenue_def, leftCcdf_eq_ccdf_of_noAtoms, ihr_ccdf_ge_007 hx7 hx1, mul_assoc]

private lemma ihr_postedRev_ge_007_gt {x c : ℝ} (hx7 : 7 / 100 ≤ x) (hx1 : x < 1)
    (hx_ub : 10 * (x - 13 / 200) ≤ 2) (hx0 : 0 < x) (hc : 0 < c)
    (h : (taylor6 ((10 * (x - 13 / 200)) / 2) + 7 * (10 * (x - 13 / 200) / 2) ^ 6 / 4320) ^ 2 <
      (c / (x * (1 - x)))⁻¹) :
    c < postedRevenue ihrCounterexampleDist x := by
  rw [ihr_postedRev_ge_007 hx7 hx1.le]
  have hden : 0 < x * (1 - x) := mul_pos hx0 (sub_pos.mpr hx1)
  have he := rat_lt_exp_neg (by linarith) hx_ub (div_pos hc hden) h
  rw [show -(10 * (x - 13 / 200)) = -10 * (x - 13 / 200) by ring, div_lt_iff₀ hden] at he
  linarith

private lemma ihr_postedRev_ge_007_lt {x c : ℝ} (hx7 : 7 / 100 ≤ x) (hx1 : x < 1)
    (hx0 : 0 < x) (hc : 0 < c)
    (h : (c / (x * (1 - x)))⁻¹ < (taylor6 ((10 * (x - 13 / 200)) / 2)) ^ 2) :
    postedRevenue ihrCounterexampleDist x < c := by
  rw [ihr_postedRev_ge_007 hx7 hx1.le]
  have hden : 0 < x * (1 - x) := mul_pos hx0 (sub_pos.mpr hx1)
  have he := exp_neg_lt_rat (by linarith) (div_pos hc hden) h
  rw [show -(10 * (x - 13 / 200)) = -10 * (x - 13 / 200) by ring, lt_div_iff₀ hden] at he
  linarith

private lemma ihr_peak_bounds :
    ∀ {p₀ : ℝ}, p₀ ∈ Ioo (0 : ℝ) 1 →
      postedRevenue ihrCounterexampleDist p₀ = maxPostedRevenue ihrCounterexampleDist →
      3 / 50 < p₀ ∧ p₀ < 1 / 10 ∧
      (141 / 2500 : ℝ) ∈ Ioo 0 (maxPostedRevenue ihrCounterexampleDist) ∧
      isoRevLower ihrCounterexampleDist (141 / 2500) = 3 / 50 := by
  intro p₀ hp₀ hp₀_eq
  have hihr := hasIncreasingHazardRate_ihrCounterexampleDist
  have := hihr.isUnitDist.isProbabilityMeasure
  have hreg : IsRegularDist ihrCounterexampleDist := ⟨ihrDensity, hihr.toHasRegularDensity⟩
  obtain ⟨p₁, hp₁, hp₁_eq, hmono, hanti, _, _, hcc, _⟩ := isoRev_endpoints_interior_and_mono hreg
  have hp_eq : p₀ = p₁ := by
    rcases lt_trichotomy p₀ p₁ with h | rfl | h
    · exact absurd (hp₀_eq ▸ hp₁_eq ▸ hmono ⟨hp₀.1.le, h.le⟩ ⟨hp₁.1.le, le_rfl⟩ h) (lt_irrefl _)
    · rfl
    · exact absurd (hp₀_eq ▸ hp₁_eq ▸ hanti ⟨le_rfl, hp₁.2.le⟩ ⟨h.le, hp₀.2.le⟩ h) (lt_irrefl _)
  subst hp_eq
  have hd_350 : 0 < deriv (postedRevenue ihrCounterexampleDist) (3 / 50) := by
    rw [(hasDerivAt_postedRevenue_of_hasRegularDensity hihr.toHasRegularDensity
      (x := 3 / 50) (by norm_num)).deriv, ihr_ccdf_le_006 (by norm_num) le_rfl, ihrDensity,
      ihrCumHaz_le le_rfl, ihrExtraHaz_le le_rfl]
    norm_num
  have hp0_gt : 3 / 50 < p₀ := by
    by_contra hle; rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hlt
    · have hmax : IsLocalMax (postedRevenue ihrCounterexampleDist) (3 / 50) :=
        Filter.eventually_of_mem (Ioo_mem_nhds (by norm_num) (by norm_num)) fun x hx ↦
          hp₀_eq.symm ▸ le_maxPostedRevenue _ ⟨hx.1.le, hx.2.le⟩
      have hd := hasDerivAt_postedRevenue_of_hasRegularDensity hihr.toHasRegularDensity
        (x := 3 / 50) (by norm_num)
      have hz := hmax.hasDerivAt_eq_zero hd; rw [← hd.deriv] at hz; linarith
    · linarith [(deriv_postedRevenue_sign_around_peak hihr.toHasRegularDensity hp₀ hp₀_eq).2
        (3 / 50) ⟨hlt, by norm_num⟩]
  have hd_110 : deriv (postedRevenue ihrCounterexampleDist) (1 / 10) < 0 := by
    rw [(hasDerivAt_postedRevenue_of_hasRegularDensity hihr.toHasRegularDensity
      (x := 1 / 10) (by norm_num)).deriv, ihr_ccdf_ge_007 (by norm_num) (by norm_num), ihrDensity,
      ihrCumHaz_ge (by norm_num), ihrExtraHaz_ge (by norm_num)]
    have hexp : 0 < Real.exp (-10 * (1 / 10 - 13 / 200 : ℝ)) := Real.exp_pos _
    nlinarith [show -(10 * (1 / 10 - 13 / 200 : ℝ)) = -10 * (1 / 10 - 13 / 200) by ring]
  have hp0_lt : p₀ < 1 / 10 := by
    by_contra hle; rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hlt
    · have hmax : IsLocalMax (postedRevenue ihrCounterexampleDist) (1 / 10) :=
        Filter.eventually_of_mem (Ioo_mem_nhds (by norm_num) (by norm_num)) fun x hx ↦
          hp₀_eq.symm ▸ le_maxPostedRevenue _ ⟨hx.1.le, hx.2.le⟩
      have hd := hasDerivAt_postedRevenue_of_hasRegularDensity hihr.toHasRegularDensity
        (x := 1 / 10) (by norm_num)
      have hz := hmax.hasDerivAt_eq_zero hd; rw [← hd.deriv] at hz; linarith
    · linarith [(deriv_postedRevenue_sign_around_peak hihr.toHasRegularDensity hp₀ hp₀_eq).1
        (1 / 10) ⟨by norm_num, hlt⟩]
  have hR_350 : postedRevenue ihrCounterexampleDist (3 / 50) = 141 / 2500 := by
    rw [ihr_postedRev_le_006 (by norm_num) le_rfl]; norm_num
  have htau : (141 / 2500 : ℝ) ∈ Ioo 0 (maxPostedRevenue ihrCounterexampleDist) :=
    ⟨by norm_num, hR_350 ▸ hp₀_eq ▸ hmono ⟨by norm_num, hp0_gt.le⟩ ⟨hp₀.1.le, le_rfl⟩ hp0_gt⟩
  have hu_eq : isoRevLower ihrCounterexampleDist (141 / 2500) = 3 / 50 :=
    hmono.injOn (hcc _ ⟨htau.1.le, htau.2.le⟩).1 ⟨by norm_num, hp0_gt.le⟩
      ((hcc _ ⟨htau.1.le, htau.2.le⟩).2.2.1.trans hR_350.symm)
  exact ⟨hp0_gt, hp0_lt, htau, hu_eq⟩

private lemma ihr_upper_sandwich {c a b : ℝ}
    (hc : c ∈ Ioo 0 (maxPostedRevenue ihrCounterexampleDist))
    (ha : 1 / 10 ≤ a) (hab : a < b) (hb1 : b ≤ 1)
    (hRa : c < postedRevenue ihrCounterexampleDist a)
    (hRb : postedRevenue ihrCounterexampleDist b < c) :
    isoRevUpper ihrCounterexampleDist c ∈ Ioo a b := by
  have hihr := hasIncreasingHazardRate_ihrCounterexampleDist
  have hreg : IsRegularDist ihrCounterexampleDist := ⟨ihrDensity, hihr.toHasRegularDensity⟩
  obtain ⟨p₀, hp₀, hp₀_eq, _, hanti, _, _, hcc, _⟩ := isoRev_endpoints_interior_and_mono hreg
  have hp0_lt : p₀ < 1 / 10 := (ihr_peak_bounds hp₀ hp₀_eq).2.1
  have hwc := hcc c ⟨hc.1.le, hc.2.le⟩
  have ha_cc : a ∈ Icc p₀ 1 := ⟨hp0_lt.le.trans ha, hab.le.trans hb1⟩
  have hb_cc : b ∈ Icc p₀ 1 := ⟨hp0_lt.le.trans (ha.trans hab.le), hb1⟩
  exact ⟨lt_of_not_ge fun hle ↦ (hanti.antitoneOn hwc.2.1 ha_cc hle).not_gt (hwc.2.2.2.symm ▸ hRa),
    lt_of_not_ge fun hle ↦ (hanti.antitoneOn hb_cc hwc.2.1 hle).not_gt (hwc.2.2.2.symm ▸ hRb)⟩

private lemma ihr_wRO_mem :
    isoRevUpper ihrCounterexampleDist (141 / 2500) ∈ Ioo (141 / 1000 : ℝ) (143 / 1000) := by
  have hreg : IsRegularDist ihrCounterexampleDist :=
    ⟨ihrDensity, hasIncreasingHazardRate_ihrCounterexampleDist.toHasRegularDensity⟩
  obtain ⟨p₀, hp₀, hp₀_eq, _, _, _, _, _, _⟩ := isoRev_endpoints_interior_and_mono hreg
  have htau := (ihr_peak_bounds hp₀ hp₀_eq).2.2.1
  refine ihr_upper_sandwich htau (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · exact ihr_postedRev_ge_007_gt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [taylor6])
  · exact ihr_postedRev_ge_007_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [taylor6])

/-- `ihrCounterexampleDist` satisfies canonical `ProbabilityTheory.IsIFR`. -/
theorem isIFR_ihrCounterexampleDist : ProbabilityTheory.IsIFR ihrCounterexampleDist :=
  hasIncreasingHazardRate_ihrCounterexampleDist.isIFR

/-- **Explicit IHR counterexample to sign-corrected Appendix Lemma A-2 (`lem-ifr-sensitivity`)**:
`ihrCounterexampleDist` satisfies `HasIncreasingHazardRate` and canonical `ProbabilityTheory.IsIFR`,
yet violates $\mathcal{R}'(u(c)) \le -\vartheta(w(c) / u(c)) \mathcal{R}'(w(c))$ at
$c = 141 / 2500$. -/
theorem lem_ifr_sensitivity_ihr_counterexample :
    ∃ (P₀ : Measure ℝ) (f : ℝ → ℝ) (c : ℝ),
      HasIncreasingHazardRate P₀ f ∧
      ProbabilityTheory.IsIFR P₀ ∧
      c ∈ Ioo (0 : ℝ) (maxPostedRevenue P₀) ∧
      ¬ (deriv (postedRevenue P₀) (isoRevLower P₀ c) ≤
        -sensitivityTheta (isoRevUpper P₀ c / isoRevLower P₀ c) *
          deriv (postedRevenue P₀) (isoRevUpper P₀ c)) := by
  have hihr := hasIncreasingHazardRate_ihrCounterexampleDist
  have hreg : IsRegularDist ihrCounterexampleDist := ⟨ihrDensity, hihr.toHasRegularDensity⟩
  obtain ⟨p₀, hp₀, hp₀_eq, _, _, _, _, _, _⟩ := isoRev_endpoints_interior_and_mono hreg
  obtain ⟨_, _, htau, hu_eq⟩ := ihr_peak_bounds hp₀ hp₀_eq
  let P₀ := ihrCounterexampleDist; let τ : ℝ := 141 / 2500
  have hw_mem := ihr_wRO_mem
  set w := isoRevUpper P₀ τ; set κ := w / (3 / 50)
  have hκ_lo : (235 / 100 : ℝ) < κ := by dsimp [κ]; linarith [hw_mem.1]
  have hκ_hi : κ < 239 / 100 := by dsimp [κ]; linarith [hw_mem.2]
  have hlog_lo : (854 / 1000 : ℝ) < Real.log κ :=
    (rat_lt_log (by norm_num) (by norm_num) (by norm_num) (by norm_num [taylor6])).trans
      (Real.log_lt_log (by norm_num) hκ_lo)
  have htheta_le : sensitivityTheta κ ≤ 2 := by
    rw [sensitivityTheta_def, div_le_iff₀ (sensitivityTheta_den_pos (by linarith))]
    have hinv : (100 / 239 : ℝ) ≤ 1 / κ :=
      (by norm_num : (100 / 239 : ℝ) = 1 / (239 / 100)) ▸
        one_div_le_one_div_of_le (by linarith) hκ_hi.le
    linarith
  have hderiv_u : deriv (postedRevenue P₀) (3 / 50) = 22 / 25 := by
    rw [(hasDerivAt_postedRevenue_of_hasRegularDensity hihr.toHasRegularDensity
      (x := 3 / 50) (by norm_num)).deriv, ihr_ccdf_le_006 (by norm_num) le_rfl, ihrDensity,
      ihrCumHaz_le le_rfl, ihrExtraHaz_le le_rfl]
    norm_num
  have hderiv_w : -deriv (postedRevenue P₀) w ≤ 1 / 4 := by
    have hw01 : w ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hw_mem.1], by linarith [hw_mem.2]⟩
    rw [(hasDerivAt_postedRevenue_of_hasRegularDensity hihr.toHasRegularDensity hw01).deriv,
      ihr_ccdf_ge_007 (by linarith [hw_mem.1]) hw01.2.le, ihrDensity,
      ihrCumHaz_ge (by linarith [hw_mem.1]), ihrExtraHaz_ge (by linarith [hw_mem.1])]
    have hexp_le : Real.exp (-10 * (w - 13 / 200)) ≤ 47 / 100 := by
      have hexp1 : Real.exp (-10 * (w - 13 / 200)) ≤
          Real.exp (-(10 * (141 / 1000 - 13 / 200))) :=
        Real.exp_le_exp.mpr (by linarith [hw_mem.1])
      have hexp2 := exp_neg_lt_rat (x := 10 * (141 / 1000 - 13 / 200)) (q := 47 / 100)
        (by norm_num) (by norm_num) (by norm_num [taylor6])
      linarith
    have hcoeff : (1 - w) * (10 * w - 1) + w ≤ 52 / 100 := by nlinarith [hw_mem.1, hw_mem.2]
    have hrew : -((1 - w) * Real.exp (-10 * (w - 13 / 200)) -
        w * (Real.exp (-(10 * (w - 13 / 200))) * (1 + (1 - w) * 10))) =
        Real.exp (-10 * (w - 13 / 200)) * ((1 - w) * (10 * w - 1) + w) := by
      rw [show -(10 * (w - 13 / 200 : ℝ)) = -10 * (w - 13 / 200) by ring]; ring
    rw [hrew]; nlinarith [Real.exp_pos (-10 * (w - 13 / 200))]
  refine ⟨P₀, ihrDensity, τ, hihr, hihr.isIFR, htau, fun hle ↦ ?_⟩
  rw [hu_eq] at hle
  have hdw : deriv (postedRevenue P₀) w < 0 :=
    deriv_postedRevenue_isoRevUpper_neg hihr.toHasRegularDensity htau
  have hneg : -sensitivityTheta κ * deriv (postedRevenue P₀) w ≤ 1 / 2 := by
    have : sensitivityTheta κ * (-deriv (postedRevenue P₀) w) ≤ 2 * (1 / 4) :=
      mul_le_mul htheta_le hderiv_w (by linarith) (by norm_num)
    linarith
  change deriv (postedRevenue P₀) (3 / 50) ≤ -sensitivityTheta κ * deriv (postedRevenue P₀) w at hle
  linarith [hderiv_u, hle, hneg]

private lemma strictMonoOn_logMean_left {w : ℝ} (hw : 0 < w) :
    StrictMonoOn (fun u ↦ (w - u) / Real.log (w / u)) (Ioo 0 w) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 w) ?_ fun u hu ↦ ?_
  · have hden : ContinuousOn (fun x ↦ Real.log (w / x)) (Ioo 0 w) :=
      (continuousOn_const.div continuousOn_id fun _ (hx : _ ∈ Ioo 0 w) ↦ hx.1.ne').log
        fun _ (hx : _ ∈ Ioo 0 w) ↦ (div_pos hw hx.1).ne'
    exact (continuous_const.sub continuous_id).continuousOn.div hden fun _ (hx : _ ∈ Ioo 0 w) ↦
      (Real.log_pos ((one_lt_div hx.1).mpr hx.2)).ne'
  · rw [interior_Ioo] at hu
    have hlog_pos : 0 < Real.log (w / u) := Real.log_pos ((one_lt_div hu.1).mpr hu.2)
    have hlog : Real.log (w / u) ≠ 0 := hlog_pos.ne'
    have hdl : HasDerivAt (fun x ↦ Real.log (w / x)) (-u⁻¹) u := by
      have h1 : ∀ᶠ x in 𝓝 u, Real.log (w / x) = Real.log w - Real.log x :=
        Filter.eventually_of_mem (Ioi_mem_nhds hu.1) fun x hx ↦
          Real.log_div hw.ne' (ne_of_gt hx)
      exact ((hasDerivAt_const u (Real.log w)).sub
        (Real.hasDerivAt_log hu.1.ne')).congr_of_eventuallyEq h1 |>.congr_deriv (by ring)
    have hd : HasDerivAt (fun x ↦ (w - x) / Real.log (w / x))
        ((-1 * Real.log (w / u) - (w - u) * -u⁻¹) / Real.log (w / u) ^ 2) u :=
      ((hasDerivAt_id' u).const_sub w).div hdl hlog
    rw [hd.deriv, show ((-1 * Real.log (w / u) - (w - u) * -u⁻¹) / Real.log (w / u) ^ 2) =
        (w / u - 1 - Real.log (w / u)) / Real.log (w / u) ^ 2 by
      field_simp [hu.1.ne', hlog]; ring]
    have hsub := Real.log_lt_sub_one_of_pos (div_pos hw hu.1) ((one_lt_div hu.1).mpr hu.2).ne'
    exact div_pos (by linarith) (sq_pos_of_pos hlog_pos)

private lemma strictMonoOn_logMean_right {u : ℝ} (hu : 0 < u) :
    StrictMonoOn (fun w ↦ (w - u) / Real.log (w / u)) (Ioi u) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi u) ?_ fun w hw ↦ ?_
  · have hden : ContinuousOn (fun x ↦ Real.log (x / u)) (Ioi u) :=
      (continuousOn_id.div_const u).log fun _ (hx : _ ∈ Ioi u) ↦ (div_pos (hu.trans hx) hu).ne'
    exact (continuous_id.sub continuous_const).continuousOn.div hden fun _ hx ↦
      (Real.log_pos ((one_lt_div hu).mpr hx)).ne'
  · rw [interior_Ioi] at hw
    have hw0 : 0 < w := hu.trans hw
    have hlog_pos : 0 < Real.log (w / u) := Real.log_pos ((one_lt_div hu).mpr hw)
    have hlog : Real.log (w / u) ≠ 0 := hlog_pos.ne'
    have hdl : HasDerivAt (fun x ↦ Real.log (x / u)) w⁻¹ w :=
      ((hasDerivAt_id' w).div_const u).log (div_pos hw0 hu).ne' |>.congr_deriv
        (by field_simp [hw0.ne', hu.ne'])
    have hd : HasDerivAt (fun x ↦ (x - u) / Real.log (x / u))
        ((1 * Real.log (w / u) - (w - u) * w⁻¹) / Real.log (w / u) ^ 2) w :=
      ((hasDerivAt_id' w).sub_const u).div hdl hlog
    rw [hd.deriv]
    have hnum : 1 * Real.log (w / u) - (w - u) * w⁻¹ = (u / w - 1) - Real.log (u / w) := by
      rw [← inv_div w u, Real.log_inv]; field_simp [hw0.ne']; ring
    rw [hnum]
    have hsub := Real.log_lt_sub_one_of_pos (div_pos hu hw0) ((div_lt_one hw0).mpr hw).ne
    exact div_pos (by linarith) (sq_pos_of_pos hlog_pos)

private lemma ihr_integral_ccdf_bounds {u w : ℝ} (hu0 : 0 ≤ u) (hu6 : u ≤ 3 / 50)
    (hw7 : 7 / 100 ≤ w) (hw1 : w ≤ 1) :
    let base := (3 / 50 - (3 / 50) ^ 2 / 2) - (u - u ^ 2 / 2)
    let tail := (1 / 10 : ℝ) * ((83 / 100) * Real.exp (-(1 / 20)) -
      (9 / 10 - w) * Real.exp (-10 * (w - 13 / 200)))
    base + (1 / 100) * (93 / 100) * Real.exp (-(1 / 20)) + tail ≤
      ∫ x in u..w, ccdf ihrCounterexampleDist x ∧
    ∫ x in u..w, ccdf ihrCounterexampleDist x ≤
      base + (1 / 100) * (47 / 50) + tail := by
  have hc : Continuous (ccdf ihrCounterexampleDist) := continuous_ccdf_of_hasRegularDensity
    hasIncreasingHazardRate_ihrCounterexampleDist.toHasRegularDensity
  have hci : ∀ a b, IntervalIntegrable (ccdf ihrCounterexampleDist) volume a b :=
    fun a b ↦ hc.intervalIntegrable a b
  have h1 : ∫ x in u..(3 / 50 : ℝ), ccdf ihrCounterexampleDist x =
      (3 / 50 - (3 / 50) ^ 2 / 2) - (u - u ^ 2 / 2) := by
    have hd : ∀ x ∈ uIcc u (3 / 50), HasDerivAt (fun t ↦ t - t ^ 2 / 2)
        (ccdf ihrCounterexampleDist x) x := fun x hx ↦ by
      rw [uIcc_of_le hu6] at hx
      rw [ihr_ccdf_le_006 (hu0.trans hx.1) hx.2]
      exact ((hasDerivAt_id' x).sub (((hasDerivAt_id' x).pow 2).div_const 2)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hci u (3 / 50))]
  have h2_lo : (1 / 100 : ℝ) * (93 / 100) * Real.exp (-(1 / 20)) ≤
      ∫ x in (3 / 50 : ℝ)..(7 / 100), ccdf ihrCounterexampleDist x := by
    have hcc7 : ccdf ihrCounterexampleDist (7 / 100) = (93 / 100) * Real.exp (-(1 / 20)) := by
      rw [ihr_ccdf_ge_007 le_rfl (by norm_num)]; norm_num
    have hm := intervalIntegral.integral_mono_on (by norm_num : (3 / 50 : ℝ) ≤ 7 / 100)
      intervalIntegrable_const (hci (3 / 50) (7 / 100)) fun x hx ↦
        antitone_ccdf ihrCounterexampleDist hx.2
    rw [intervalIntegral.integral_const, smul_eq_mul, hcc7] at hm; linarith
  have h2_hi : ∫ x in (3 / 50 : ℝ)..(7 / 100), ccdf ihrCounterexampleDist x ≤
      (1 / 100 : ℝ) * (47 / 50) := by
    have hcc6 : ccdf ihrCounterexampleDist (3 / 50) = 47 / 50 := by
      rw [ihr_ccdf_le_006 (by norm_num) le_rfl]; norm_num
    have hm := intervalIntegral.integral_mono_on (by norm_num : (3 / 50 : ℝ) ≤ 7 / 100)
      (hci (3 / 50) (7 / 100)) intervalIntegrable_const fun x hx ↦
        antitone_ccdf ihrCounterexampleDist hx.1
    rw [intervalIntegral.integral_const, smul_eq_mul, hcc6] at hm; linarith
  have h3 : ∫ x in (7 / 100 : ℝ)..w, ccdf ihrCounterexampleDist x =
      (1 / 10 : ℝ) * ((83 / 100) * Real.exp (-(1 / 20)) -
        (9 / 10 - w) * Real.exp (-10 * (w - 13 / 200))) := by
    let F : ℝ → ℝ := fun t ↦ -(1 / 10) * (9 / 10 - t) * Real.exp (-10 * (t - 13 / 200))
    have hd : ∀ x ∈ uIcc (7 / 100) w, HasDerivAt F (ccdf ihrCounterexampleDist x) x := fun x hx ↦ by
      rw [uIcc_of_le hw7] at hx
      rw [ihr_ccdf_ge_007 hx.1 (hx.2.trans hw1)]
      have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-10 * (t - 13 / 200)))
          (-10 * Real.exp (-10 * (x - 13 / 200))) x := by
        have he0 := (Real.hasDerivAt_exp (-10 * (x - 13 / 200))).comp x
          (((hasDerivAt_id' x).sub_const (13 / 200)).const_mul (-10))
        exact he0.congr_deriv (by ring)
      exact ((((hasDerivAt_id' x).const_sub (9 / 10 : ℝ)).const_mul
        (-(1 / 10 : ℝ))).mul he).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hci (7 / 100) w)]
    dsimp [F]; norm_num
    rw [show -(10 * (w - 13 / 200)) = -10 * (w - 13 / 200) by ring]; ring
  have hsplit : ∫ x in u..w, ccdf ihrCounterexampleDist x =
      (∫ x in u..(3 / 50 : ℝ), ccdf ihrCounterexampleDist x) +
      (∫ x in (3 / 50 : ℝ)..(7 / 100), ccdf ihrCounterexampleDist x) +
      (∫ x in (7 / 100 : ℝ)..w, ccdf ihrCounterexampleDist x) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hci u (3 / 50)) (hci (3 / 50) (7 / 100)),
      intervalIntegral.integral_add_adjacent_intervals (hci u (7 / 100)) (hci (7 / 100) w)]
  rw [hsplit, h1, h3]; exact ⟨by linarith, by linarith⟩

private lemma ihr_pi_of_u {u : ℝ} (hu0 : 0 < u) (hu6 : u < 3 / 50) :
    u * (1 - u) ∈ Ioo 0 (maxPostedRevenue ihrCounterexampleDist) ∧
      isoRevLower ihrCounterexampleDist (u * (1 - u)) = u := by
  have hihr := hasIncreasingHazardRate_ihrCounterexampleDist
  have := hihr.isUnitDist.isProbabilityMeasure
  have hreg : IsRegularDist ihrCounterexampleDist := ⟨ihrDensity, hihr.toHasRegularDensity⟩
  obtain ⟨p₀, hp₀, hp₀_eq, hmono, _, _, _, hcc, _⟩ := isoRev_endpoints_interior_and_mono hreg
  obtain ⟨hp0_gt, _, htau, _⟩ := ihr_peak_bounds hp₀ hp₀_eq
  have hR_u : postedRevenue ihrCounterexampleDist u = u * (1 - u) :=
    ihr_postedRev_le_006 hu0.le hu6.le
  have hpi_mem : u * (1 - u) ∈ Ioo 0 (maxPostedRevenue ihrCounterexampleDist) := by
    refine ⟨mul_pos hu0 (by linarith), ?_⟩
    rw [← hR_u]
    exact (hmono ⟨hu0.le, (hu6.trans hp0_gt).le⟩ ⟨by norm_num, hp0_gt.le⟩ hu6).trans
      (by rw [ihr_postedRev_le_006 (by norm_num) le_rfl]; linarith [htau.2])
  exact ⟨hpi_mem, hmono.injOn (hcc _ ⟨hpi_mem.1.le, hpi_mem.2.le⟩).1
    ⟨hu0.le, (hu6.trans hp0_gt).le⟩ ((hcc _ ⟨hpi_mem.1.le, hpi_mem.2.le⟩).2.2.1.trans hR_u.symm)⟩

private lemma sum_fin_eq_one {n : ℕ} (hn : n = 1) (f : Fin n → ℝ) :
    ∑ i, f i = f ⟨0, by omega⟩ := by
  subst hn; simp

private lemma ihr_piStar_and_rho {u w : ℝ} (hu0 : 0 < u) (hu6 : u < 3 / 50)
    (hw1 : u < w) (hw_eq : w = isoRevUpper ihrCounterexampleDist (u * (1 - u))) :
    let pi := u * (1 - u); let k := 1 / Real.log (w / u)
    0 < k ∧ pi ∈ Ioo 0 (maxPostedRevenue ihrCounterexampleDist) ∧
      pi = piStar ihrCounterexampleDist k ∧
      minFragilityAdjRev ihrCounterexampleDist k =
        (∫ x in u..w, ccdf ihrCounterexampleDist x) / Real.log (w / u) := by
  have hihr := hasIncreasingHazardRate_ihrCounterexampleDist
  have hreg : IsRegularDist ihrCounterexampleDist := ⟨ihrDensity, hihr.toHasRegularDensity⟩
  obtain ⟨p₀, hp₀, hp₀_eq, _, _, _, _, _, _⟩ := isoRev_endpoints_interior_and_mono hreg
  have htau := (ihr_peak_bounds hp₀ hp₀_eq).2.2.1
  obtain ⟨hpi_mem, hu_eq⟩ := ihr_pi_of_u hu0 hu6
  have hk_pos : 0 < 1 / Real.log (w / u) :=
    one_div_pos.mpr (Real.log_pos ((one_lt_div hu0).mpr hw1))
  let D := regularDisjointIsoIntervals hreg hpi_mem
  have hD_sum : ∑ j, Real.log (D.w j / D.u j) = Real.log (w / u) := by
    rw [sum_fin_eq_one (regularDisjointIsoIntervals_J hreg hpi_mem)]
    simp only [D, regularDisjointIsoIntervals_u, regularDisjointIsoIntervals_w, hu_eq, ← hw_eq]
  have hpiStar : u * (1 - u) = piStar ihrCounterexampleDist (1 / Real.log (w / u)) :=
    eq_piStar_of_disjointIsoIntervals_log_sum hihr.isUnitDist hk_pos hpi_mem.1 hpi_mem.2.le D
      (by rw [hD_sum, one_div_one_div])
  have hm := (prop_optimalPi_closed_form hihr.isUnitDist hk_pos (htau.1.trans htau.2)
    (regularDisjointIsoIntervals hreg (hpiStar ▸ hpi_mem))).2
  rw [sum_fin_eq_one (regularDisjointIsoIntervals_J hreg (hpiStar ▸ hpi_mem))] at hm
  simp only [regularDisjointIsoIntervals_u, regularDisjointIsoIntervals_w] at hm
  rw [← hpiStar, hu_eq, ← hw_eq] at hm
  exact ⟨hk_pos, hpi_mem, hpiStar, by rw [hm]; ring⟩

private lemma ihr_int_ccdf_mono {a b c : ℝ} (hbc : b ≤ c) :
    ∫ x in a..b, ccdf ihrCounterexampleDist x ≤ ∫ x in a..c, ccdf ihrCounterexampleDist x := by
  have hc := (continuous_ccdf_of_hasRegularDensity
    hasIncreasingHazardRate_ihrCounterexampleDist.toHasRegularDensity).intervalIntegrable
      (μ := volume)
  have hseg : 0 ≤ ∫ x in b..c, ccdf ihrCounterexampleDist x :=
    intervalIntegral.integral_nonneg hbc fun x _ ↦ ccdf_nonneg _ x
  linarith [intervalIntegral.integral_add_adjacent_intervals (hc a b) (hc b c)]

/-- **Explicit IHR counterexample to Theorem 5 (`thm_universal-dominance-rs-ro`)**:
under `ihrCounterexampleDist` (which satisfies `HasIncreasingHazardRate` and canonical
`ProbabilityTheory.IsIFR`), at the risk budget
`r = isoRevDist ihrCounterexampleDist (141 / 2500) ∈ (0, distMean P₀)`, the optimal RO mechanism
achieves a strictly **smaller** top payment (`M_RO.m 1 < M_RS.m 1`) and strictly **higher** top
buyer surplus (`M_RS.buyerSurplus 1 < M_RO.buyerSurplus 1`), violating `RsRoDominance P₀ r`. -/
theorem thm_rs_ro_dominance_ihr_counterexample :
    ∃ (P₀ : Measure ℝ) (f : ℝ → ℝ) (r : ℝ),
      HasIncreasingHazardRate P₀ f ∧
      ProbabilityTheory.IsIFR P₀ ∧
      0 < r ∧ r < distMean P₀ ∧
      (roOptimalMech P₀ r).m 1 <
        (optimalDirectMech P₀ (rsOptimalFragility P₀ (roOptimalRev P₀ r))).m 1 ∧
      (optimalDirectMech P₀ (rsOptimalFragility P₀ (roOptimalRev P₀ r))).buyerSurplus 1 <
        (roOptimalMech P₀ r).buyerSurplus 1 ∧
      ¬ RsRoDominance P₀ r := by
  have hihr := hasIncreasingHazardRate_ihrCounterexampleDist
  have hreg : IsRegularDist ihrCounterexampleDist := ⟨ihrDensity, hihr.toHasRegularDensity⟩
  have hP₀ := hihr.isUnitDist
  have := hP₀.isProbabilityMeasure
  obtain ⟨p₀, hp₀, hp₀_eq, _, _, hmono_u, hanti_w, _, _⟩ := isoRev_endpoints_interior_and_mono hreg
  obtain ⟨_, _, htau, hu_RO_eq⟩ := ihr_peak_bounds hp₀ hp₀_eq
  let P₀ := ihrCounterexampleDist; let τ : ℝ := 141 / 2500; let r := isoRevDist P₀ τ
  have hr0 : 0 < r := isoRevDist_pos_of_lt_maxPostedRevenue hP₀ htau.1.le htau.2
  have hrmu : r < distMean P₀ := by
    rw [← isoRevDist_zero hP₀]
    exact strictAntiOn_isoRevDist hP₀ ⟨le_rfl, maxPostedRevenue_nonneg _⟩
      ⟨htau.1.le, htau.2.le⟩ htau.1
  have hτ_eq : roOptimalRev P₀ r = τ := by
    rw [(roOptimalRev_eq_roMaxPostedRev hP₀ hr0 hrmu).2.2.1]
    exact (eq_roMaxPostedRev_of_isoRevDist_eq hP₀ hr0.le hrmu ⟨htau.1.le, htau.2.le⟩ rfl).symm
  obtain ⟨_, _, _, huRS, hu_lt_uRO, huRO_lt_wRO, hwRO_lt_wRS, hwRS_lt1, hkRS, _,
    hkRS_log, hα_log, hRS_form, hRO_form⟩ := regular_rs_ro_setup hreg hr0 hrmu
  rw [hτ_eq] at huRS hu_lt_uRO huRO_lt_wRO hwRO_lt_wRS hwRS_lt1 hkRS hkRS_log hRS_form
  set kRS := rsOptimalFragility P₀ τ; set wRO := isoRevUpper P₀ τ
  set uRS := isoRevLower P₀ (piStar P₀ kRS); set wRS := isoRevUpper P₀ (piStar P₀ kRS)
  have hwRO_lt : wRO < 143 / 1000 := ihr_wRO_mem.2
  let pi_lo : ℝ := (21 / 500 : ℝ) * (1 - 21 / 500)
  have hpi_lo_mem := (ihr_pi_of_u (u := 21 / 500) (by norm_num) (by norm_num)).1
  have hw_lo_mem : isoRevUpper P₀ pi_lo ∈ Ioo (204 / 1000 : ℝ) (206 / 1000) :=
    ihr_upper_sandwich hpi_lo_mem (by norm_num) (by norm_num) (by norm_num)
      (ihr_postedRev_ge_007_gt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [pi_lo]) (by norm_num [pi_lo, taylor6]))
      (ihr_postedRev_ge_007_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num [pi_lo])
        (by norm_num [pi_lo, taylor6]))
  set w_lo := isoRevUpper P₀ pi_lo; let k_lo := 1 / Real.log (w_lo / (21 / 500))
  obtain ⟨hk_lo_pos, _, hpiStar_lo, hrho_lo_eq⟩ :=
    ihr_piStar_and_rho (u := 21 / 500) (by norm_num) (by norm_num)
      (by dsimp [w_lo, pi_lo] at hw_lo_mem; linarith [hw_lo_mem.1]) rfl
  have hrho_lo : minFragilityAdjRev P₀ k_lo < τ := by
    have hlog_gt : (158 / 100 : ℝ) < Real.log (w_lo / (21 / 500)) :=
      (rat_lt_log (a := 158 / 100) (b := (204 / 1000) / (21 / 500))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [taylor6])).trans
          (Real.log_lt_log (by norm_num) (div_lt_div_of_pos_right
            (by dsimp only [w_lo, pi_lo] at hw_lo_mem ⊢; exact hw_lo_mem.1) (by norm_num)))
    have hlog_pos : 0 < Real.log (w_lo / (21 / 500)) := by linarith [hlog_gt]
    have hint_up := (ihr_integral_ccdf_bounds (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) : _ ∧ ∫ x in (21 / 500 : ℝ)..(206 / 1000), ccdf P₀ x ≤ _).2
    have he1 := exp_neg_lt_rat (x := 1 / 20) (q := 191 / 200) (by norm_num) (by norm_num)
      (by norm_num [taylor6])
    have he2 : (244 / 1000 : ℝ) < Real.exp (-10 * (206 / 1000 - 13 / 200)) := by
      rw [show (-10 * (206 / 1000 - 13 / 200 : ℝ)) = -(10 * (206 / 1000 - 13 / 200)) by ring]
      exact rat_lt_exp_neg (by norm_num) (by norm_num) (by norm_num) (by norm_num [taylor6])
    have hint_bd : ∫ x in (21 / 500 : ℝ)..w_lo, ccdf P₀ x ≤
        ∫ x in (21 / 500 : ℝ)..(206 / 1000), ccdf P₀ x :=
      ihr_int_ccdf_mono (a := 21 / 500) hw_lo_mem.2.le
    dsimp only [k_lo, w_lo, pi_lo, P₀, τ] at hlog_pos hlog_gt hint_bd ⊢
    rw [hrho_lo_eq, div_lt_iff₀ hlog_pos]
    have hmul : (141 / 2500 : ℝ) * (158 / 100) <
        (141 / 2500) * Real.log (isoRevUpper ihrCounterexampleDist
          (21 / 500 * (1 - 21 / 500)) / (21 / 500)) :=
      mul_lt_mul_of_pos_left hlog_gt (by norm_num)
    linarith [hint_up, hint_bd, he1, he2, hmul]
  let pi_hi : ℝ := (47 / 1000 : ℝ) * (1 - 47 / 1000)
  have hpi_hi_mem := (ihr_pi_of_u (u := 47 / 1000) (by norm_num) (by norm_num)).1
  have hw_hi_mem : isoRevUpper P₀ pi_hi ∈ Ioo (187 / 1000 : ℝ) (189 / 1000) :=
    ihr_upper_sandwich hpi_hi_mem (by norm_num) (by norm_num) (by norm_num)
      (ihr_postedRev_ge_007_gt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [pi_hi]) (by norm_num [pi_hi, taylor6]))
      (ihr_postedRev_ge_007_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num [pi_hi])
        (by norm_num [pi_hi, taylor6]))
  set w_hi := isoRevUpper P₀ pi_hi; let k_hi := 1 / Real.log (w_hi / (47 / 1000))
  obtain ⟨hk_hi_pos, _, hpiStar_hi, hrho_hi_eq⟩ :=
    ihr_piStar_and_rho (u := 47 / 1000) (by norm_num) (by norm_num)
      (by dsimp [w_hi, pi_hi] at hw_hi_mem; linarith [hw_hi_mem.1]) rfl
  have hrho_hi : τ < minFragilityAdjRev P₀ k_hi := by
    have hlog_pos : 0 < Real.log (w_hi / (47 / 1000)) :=
      Real.log_pos ((one_lt_div (by norm_num)).mpr
        (by dsimp only [w_hi, pi_hi] at hw_hi_mem ⊢; linarith [hw_hi_mem.1]))
    have hlog_lt : Real.log (w_hi / (47 / 1000)) < 1392 / 1000 :=
      (Real.log_lt_log
        (div_pos (by dsimp only [w_hi, pi_hi] at hw_hi_mem ⊢; linarith [hw_hi_mem.1]) (by norm_num))
        (by dsimp only [w_hi, pi_hi] at hw_hi_mem ⊢; linarith [hw_hi_mem.2])).trans
          (log_lt_rat (a := 1392 / 1000) (b := (189 / 1000) / (47 / 1000))
            (by norm_num) (by norm_num) (by norm_num [taylor6]))
    have hint_lo := (ihr_integral_ccdf_bounds (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) : _ ≤ ∫ x in (47 / 1000 : ℝ)..(187 / 1000), ccdf P₀ x ∧ _).1
    have he1 := rat_lt_exp_neg (x := 1 / 20) (q := 951 / 1000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [taylor6])
    have he2 : Real.exp (-10 * (187 / 1000 - 13 / 200)) < 296 / 1000 := by
      rw [show (-10 * (187 / 1000 - 13 / 200 : ℝ)) = -(10 * (187 / 1000 - 13 / 200)) by ring]
      exact exp_neg_lt_rat (by norm_num) (by norm_num) (by norm_num [taylor6])
    have hint_bd : ∫ x in (47 / 1000 : ℝ)..(187 / 1000), ccdf P₀ x ≤
        ∫ x in (47 / 1000 : ℝ)..w_hi, ccdf P₀ x :=
      ihr_int_ccdf_mono (a := 47 / 1000) hw_hi_mem.1.le
    dsimp only [k_hi, w_hi, pi_hi, P₀, τ] at hlog_pos hlog_lt hint_bd ⊢
    rw [hrho_hi_eq, lt_div_iff₀ hlog_pos]
    have hmul : (141 / 2500 : ℝ) * Real.log (isoRevUpper ihrCounterexampleDist
        (47 / 1000 * (1 - 47 / 1000)) / (47 / 1000)) < (141 / 2500) * (1392 / 1000) :=
      mul_lt_mul_of_pos_left hlog_lt (by norm_num)
    linarith [hint_lo, hint_bd, he1, he2, hmul]
  have hk_lo_pos' : 0 < k_lo := hk_lo_pos
  have hk_hi_pos' : 0 < k_hi := hk_hi_pos
  have hpiStar_lo' : pi_lo = piStar P₀ k_lo := hpiStar_lo
  have hpiStar_hi' : pi_hi = piStar P₀ k_hi := hpiStar_hi
  have hrho_kRS : minFragilityAdjRev P₀ kRS = τ :=
    (minFragilityAdjRev_rsOptimalFragility hP₀ htau.1 htau.2).2.1
  have hk_lo_lt : k_lo < kRS := by_contra fun hle ↦ by
    linarith [monotoneOn_minFragilityAdjRev hP₀ hkRS.le hk_lo_pos'.le (not_lt.mp hle)]
  have hk_lt_hi : kRS < k_hi := by_contra fun hle ↦ by
    linarith [monotoneOn_minFragilityAdjRev hP₀ hk_hi_pos'.le hkRS.le (not_lt.mp hle)]
  have hpi_le : pi_lo ≤ piStar P₀ kRS :=
    hpiStar_lo' ▸ monotoneOn_piStar hP₀ hk_lo_pos' hkRS hk_lo_lt.le
  have hu_le : (21 / 500 : ℝ) ≤ uRS :=
    (ihr_pi_of_u (u := 21 / 500) (by norm_num) (by norm_num)).2 ▸
      hmono_u.monotoneOn ⟨hpi_lo_mem.1.le, hpi_lo_mem.2.le⟩
        ⟨(piStar_pos_and_subdiff hP₀ hkRS (htau.1.trans htau.2)).1.le,
          (piStar_mem_Icc hP₀ kRS).2⟩ hpi_le
  have hw_ge : w_hi ≤ wRS := hanti_w.antitoneOn
    ⟨(piStar_pos_and_subdiff hP₀ hkRS (htau.1.trans htau.2)).1.le, (piStar_mem_Icc hP₀ kRS).2⟩
    ⟨hpi_hi_mem.1.le, hpi_hi_mem.2.le⟩
    (hpiStar_hi' ▸ monotoneOn_piStar hP₀ hkRS hk_hi_pos' hk_lt_hi.le)
  have hm_RO_eq : (roOptimalMech P₀ r).m 1 = (wRO - 3 / 50) / Real.log (wRO / (3 / 50)) := by
    have hlog := (Real.log_pos ((one_lt_div (by norm_num)).mpr
      (hu_RO_eq ▸ huRO_lt_wRO))).ne'
    have hα' : roOptimalAlpha P₀ r * Real.log (wRO / (3 / 50)) = 1 := by
      have h := hα_log; rw [hτ_eq, hu_RO_eq] at h; exact h
    rw [(hRO_form 1).2, hτ_eq, hu_RO_eq, max_eq_right (by norm_num),
      min_eq_left (by linarith [ihr_wRO_mem.2]), eq_div_iff hlog]
    linear_combination (wRO - 3 / 50) * hα'
  have hm_RS_eq : (optimalDirectMech P₀ kRS).m 1 = (wRS - uRS) / Real.log (wRS / uRS) := by
    have hlog := (Real.log_pos ((one_lt_div huRS).mpr
      (hu_lt_uRO.trans (huRO_lt_wRO.trans hwRO_lt_wRS)))).ne'
    have hm1' : (optimalDirectMech P₀ kRS).m 1 = kRS * (wRS - uRS) := by
      have h := (hRS_form 1).2
      rwa [max_eq_right (by linarith [hu_lt_uRO, huRO_lt_wRO, hwRO_lt_wRS, hwRS_lt1]),
        min_eq_left hwRS_lt1.le] at h
    rw [hm1', eq_div_iff hlog]; linear_combination (wRS - uRS) * hkRS_log
  have hL_mid : (143 / 1000 - 3 / 50 : ℝ) / Real.log ((143 / 1000) / (3 / 50)) <
      (187 / 1000 - 21 / 500) / Real.log ((187 / 1000) / (21 / 500)) := by
    have h1 : (143 / 1000 - 3 / 50 : ℝ) / Real.log ((143 / 1000) / (3 / 50)) <
        (143 / 1000 - 3 / 50 : ℝ) / (868 / 1000) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num)
        (rat_lt_log (a := 868 / 1000) (b := (143 / 1000) / (3 / 50))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num [taylor6]))
    have h2 : (187 / 1000 - 21 / 500 : ℝ) / (1494 / 1000) <
        (187 / 1000 - 21 / 500 : ℝ) / Real.log ((187 / 1000) / (21 / 500)) :=
      div_lt_div_of_pos_left (by norm_num)
        (Real.log_pos (by norm_num : (1 : ℝ) < (187 / 1000) / (21 / 500)))
        (log_lt_rat (a := 1494 / 1000) (b := (187 / 1000) / (21 / 500))
          (by norm_num) (by norm_num) (by norm_num [taylor6]))
    linarith
  have huRS_lt_187 : uRS < 187 / 1000 := by
    dsimp only [P₀, τ] at hu_lt_uRO; linarith [hu_lt_uRO, hu_RO_eq]
  have hm_lt : (roOptimalMech P₀ r).m 1 < (optimalDirectMech P₀ kRS).m 1 := by
    rw [hm_RO_eq, hm_RS_eq]
    have hwRO_gt : (3 / 50 : ℝ) < wRO := hu_RO_eq ▸ huRO_lt_wRO
    have h1 := strictMonoOn_logMean_right (by norm_num : (0 : ℝ) < 3 / 50) hwRO_gt
      (by norm_num) hwRO_lt
    have h2 := (strictMonoOn_logMean_left (by norm_num : (0 : ℝ) < 187 / 1000)).monotoneOn
      ⟨by norm_num, by norm_num⟩ ⟨huRS, huRS_lt_187⟩ hu_le
    have h3 := strictMonoOn_logMean_right huRS huRS_lt_187
      (huRS_lt_187.trans_le (hw_hi_mem.1.le.trans hw_ge)) (lt_of_lt_of_le hw_hi_mem.1 hw_ge)
    exact h1.trans (hL_mid.trans (h2.trans_lt h3))
  have hqRO1 : (roOptimalMech P₀ r).q 1 = 1 := by
    have hα' : roOptimalAlpha P₀ r * Real.log (wRO / (3 / 50)) = 1 := by
      have h := hα_log; rw [hτ_eq, hu_RO_eq] at h; exact h
    rw [(hRO_form 1).1, hτ_eq, hu_RO_eq, max_eq_right (by norm_num),
      min_eq_left (by linarith [ihr_wRO_mem.2])]
    exact hα'
  have hqRS1 : (optimalDirectMech P₀ kRS).q 1 = 1 := by
    rw [(hRS_form 1).1,
      max_eq_right (by linarith [hu_lt_uRO, huRO_lt_wRO, hwRO_lt_wRS, hwRS_lt1]),
      min_eq_left hwRS_lt1.le]
    exact hkRS_log
  have hsurp_lt :
      (optimalDirectMech P₀ kRS).buyerSurplus 1 < (roOptimalMech P₀ r).buyerSurplus 1 := by
    rw [DirectMechanism.buyerSurplus_def, DirectMechanism.buyerSurplus_def, hqRS1, hqRO1]; linarith
  exact ⟨P₀, ihrDensity, r, hihr, hihr.isIFR, hr0, hrmu, by simpa [hτ_eq] using hm_lt,
    by simpa [hτ_eq] using hsurp_lt, fun hdom ↦ by
      rw [rsRoDominance_def] at hdom
      exact hm_lt.not_ge (by simpa [hτ_eq] using hdom.1)⟩

end Papers.arxiv_2605_17741
