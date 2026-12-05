module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Yashunsky, Dmitrii Tabalin, "Value
   distributions for read-once polynomials on finite fields", arXiv:2608.00081v1
   (arXiv:2608.00081), https://arxiv.org/abs/2608.00081. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00081.VolumeSaddle
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Probability.Distributions.IrwinHall.Cdf

/-!
# Scaled Clipped-Cube Representation and Sharp Volume Asymptotics (`arXiv:2608.00081v1`)

This module re-exports `Papers.«arxiv-2608.00081».VolumeSaddle` and proves the scaled
clipped-cube representation, Stirling prefactor asymptotic, and sharp logarithmic and
root-exponential asymptotics for the exact relative volume integral in Alexey Yashunsky and
Dmitrii Tabalin, *Value distributions for read-once polynomials on finite fields*
(`arXiv:2608.00081v1`), under standard Lean axioms.

## Main Declarations

* `tendsto_log_volumePrefactor_div`: Stirling asymptotic `(log P_k) / k → -1` for the chamber
  prefactor `P_k = (k - 1) * (k - 1)! / (k - 1) ^ (k - 2)`.
* `eventually_exactVolumeIntegral_pos`, `tendsto_log_exactVolumeIntegral_div`, and
  `tendsto_rpow_exactVolumeIntegral`: eventual positivity and sharp logarithmic and
  root-exponential asymptotics for `exactVolumeIntegral` at the unique volume saddle point.
* `tendsto_rpow_of_tendsto_log_div`, `tendsto_log_of_eventually_eq_exactVolumeIntegral`, and
  `tendsto_rpow_of_eventually_eq_exactVolumeIntegral`: transfer of the logarithmic and root
  asymptotics to any sequence agreeing with `exactVolumeIntegral` for `2 ≤ m`.

## Source Correspondence

* `prop:B-volume-exact`, `eq:B-volume-asymptotic` (`all_q_standalone.tex:2205-2210, 2341-2392`):
  `tendsto_log_volumePrefactor_div`, `tendsto_log_exactVolumeIntegral_div`,
  `tendsto_rpow_exactVolumeIntegral`, `tendsto_log_of_eventually_eq_exactVolumeIntegral`,
  `tendsto_rpow_of_eventually_eq_exactVolumeIntegral`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_00081

open MeasureTheory
open scoped BigOperators Interval Pointwise

/-! ## Clipped-cube Irwin-Hall identity, scaled volume integral, and Stirling prefactor -/

private noncomputable def volumePrefactor (m : ℕ) : ℝ :=
  ((m + 1 : ℕ) : ℝ) * (Nat.factorial (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ m

private noncomputable def scaledPower (m : ℕ) (c : ℝ) : ℝ :=
  (1 - c / ((m + 2 : ℕ) : ℝ)) ^ (m + 2)

private noncomputable def scaledWidth (m : ℕ) (c : ℝ) : ℝ := c - 1 + scaledPower m c

private noncomputable def scaledAlpha (m : ℕ) (c : ℝ) : ℝ :=
  scaledPower m c - (c - 1) / (m : ℝ)

private lemma volumeReal_clippedCube_unit {m : ℕ} (hm : 0 < m) (u : ℝ) :
    volume.real (clippedCube m 1 u) =
      (∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ j * (m.choose j : ℝ) * positivePart (u - j) ^ m) /
          (m.factorial : ℝ) := by
  let μ : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1
  have hsum_meas : AEMeasurable (fun y : Fin m → ℝ ↦ ∑ i, y i) μ :=
    (by fun_prop : Continuous (fun y : Fin m → ℝ ↦ ∑ i, y i)).aemeasurable
  have hmap := TauCeti.Probability.map_sum_pi_uniformMeasure_zero_one (ι := Fin m)
  rw [Fintype.card_fin] at hmap
  have hcdf : ProbabilityTheory.cdf (TauCeti.Probability.irwinHallMeasure m) u =
      μ.real {y : Fin m → ℝ | ∑ i, y i ≤ u} := by
    rw [← hmap, Measure.cdf_map μ _ hsum_meas u]; rfl
  have hunif : TauCeti.Probability.uniformMeasure 0 1 = volume.restrict (Set.Icc 0 1) := by
    rw [TauCeti.Probability.uniformMeasure_eq_smul]; norm_num
    exact Measure.restrict_congr_set MeasureTheory.Ioc_ae_eq_Icc
  have hμ : μ = volume.restrict (Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) := by
    dsimp [μ]; simp_rw [hunif]
    exact (Measure.restrict_pi_pi (μ := fun _ : Fin m ↦ (volume : Measure ℝ))
      (fun _ ↦ Set.Icc (0 : ℝ) 1)).symm
  have hS_meas : MeasurableSet {y : Fin m → ℝ | ∑ i, y i ≤ u} :=
    measurableSet_le (by fun_prop) measurable_const
  have hset : {y : Fin m → ℝ | ∑ i, y i ≤ u} ∩
      (Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) = clippedCube m 1 u := by
    ext y; rw [Set.mem_inter_iff, mem_clippedCube_iff]
    exact ⟨fun ⟨hy1, hy2⟩ ↦ ⟨fun i ↦ hy2 i trivial, hy1⟩,
      fun ⟨hy1, hy2⟩ ↦ ⟨hy2, fun i _ ↦ hy1 i⟩⟩
  have hreal : μ.real {y : Fin m → ℝ | ∑ i, y i ≤ u} = volume.real (clippedCube m 1 u) := by
    rw [hμ, measureReal_restrict_apply hS_meas, hset]
  rw [← hreal, ← hcdf, TauCeti.Probability.cdf_irwinHallMeasure_eq hm u]
  simp only [positivePart_apply]

private lemma volumeReal_clippedCube {m : ℕ} (hm : 0 < m) {w : ℝ} (hw : 0 ≤ w) (L : ℝ) :
    volume.real (clippedCube m w L) =
      (∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ j * (m.choose j : ℝ) * positivePart (L - (j : ℝ) * w) ^ m) /
          (m.factorial : ℝ) := by
  rcases eq_or_lt_of_le hw with rfl | hw_pos
  · have hsub : clippedCube m 0 L ⊆ Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 0 :=
      fun x hx i _ ↦ (mem_clippedCube_iff.mp hx).1 i
    have hbox0 : volume (Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 0) = 0 := by
      rw [volume_pi_pi]
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hm⟩) (by simp)
    have hvol0 : volume.real (clippedCube m 0 L) = 0 := by
      simp [Measure.real, measure_mono_null hsub hbox0]
    have hsum0 : ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * (m.choose j : ℝ) = 0 := by
      have hpow : (-1 + (1 : ℝ)) ^ m = 0 := by simp [zero_pow hm.ne']
      rw [add_pow] at hpow; simpa using hpow
    rw [hvol0]
    simp only [mul_zero, sub_zero, ← Finset.sum_mul, hsum0, zero_mul, zero_div]
  · have hsmul_set : w • clippedCube m 1 (L / w) = clippedCube m w L := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩
        rcases mem_clippedCube_iff.mp hy with ⟨hy_box, hy_sum⟩
        rw [mem_clippedCube_iff]
        refine ⟨fun i ↦ ⟨mul_nonneg hw_pos.le (hy_box i).1,
          by simpa using mul_le_mul_of_nonneg_left (hy_box i).2 hw_pos.le⟩, ?_⟩
        have hmul := mul_le_mul_of_nonneg_left hy_sum hw_pos.le
        simpa [Pi.smul_apply, Finset.mul_sum, mul_div_cancel₀ L hw_pos.ne'] using hmul
      · intro hx
        rcases mem_clippedCube_iff.mp hx with ⟨hx_box, hx_sum⟩
        refine ⟨w⁻¹ • x, mem_clippedCube_iff.mpr ⟨fun i ↦
          ⟨mul_nonneg (inv_nonneg.mpr hw_pos.le) (hx_box i).1,
            (inv_mul_le_iff₀' hw_pos).mpr (by simpa using (hx_box i).2)⟩, ?_⟩,
          smul_inv_smul₀ hw_pos.ne' x⟩
        rw [le_div_iff₀' hw_pos]
        simpa [Pi.smul_apply, Finset.mul_sum, mul_inv_cancel_left₀ hw_pos.ne'] using hx_sum
    have hsmul_vol : volume.real (clippedCube m w L) =
        w ^ m * volume.real (clippedCube m 1 (L / w)) := by
      rw [← hsmul_set, Measure.real,
        Measure.addHaar_smul_of_nonneg volume hw_pos.le (clippedCube m 1 (L / w)),
        Module.finrank_fin_fun ℝ, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg hw_pos.le m)]
      rfl
    rw [hsmul_vol, volumeReal_clippedCube_unit hm (L / w), mul_div_assoc', Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc
      w ^ m * ((-1 : ℝ) ^ j * (m.choose j : ℝ) * positivePart (L / w - (j : ℝ)) ^ m) =
          (-1 : ℝ) ^ j * (m.choose j : ℝ) *
            (w ^ m * positivePart (L / w - (j : ℝ)) ^ m) := by ring
      _ = (-1 : ℝ) ^ j * (m.choose j : ℝ) * positivePart (L - (j : ℝ) * w) ^ m := by
        rw [← mul_pow, positivePart_apply, positivePart_apply,
          mul_max_of_nonneg _ _ hw_pos.le, mul_zero]
        congr 3; field_simp [hw_pos.ne']

private lemma scaledWidth_eq_mul_delta (m : ℕ) (c : ℝ) :
    scaledWidth m c = ((m + 1 : ℕ) : ℝ) * delta (m + 2) (c / ((m + 2 : ℕ) : ℝ)) := by
  set k : ℝ := ((m + 2 : ℕ) : ℝ)
  set n : ℝ := ((m + 1 : ℕ) : ℝ)
  have hk_ne : k ≠ 0 := by positivity
  have hn_ne : n ≠ 0 := by positivity
  have hk_eq : k = n + 1 := by dsimp [k, n]; push_cast; ring
  have hk1_eq : k - 1 = n := by linarith
  unfold scaledWidth scaledPower
  rw [delta_eq, psi_eq]
  change c - 1 + (1 - c / k) ^ (m + 2) =
    n * (c / k - (1 - c / k - (1 - c / k) ^ (m + 2)) / (k - 1))
  set S : ℝ := (1 - c / k) ^ (m + 2)
  rw [hk1_eq]; field_simp [hk_ne, hn_ne]; rw [hk_eq]; ring

private lemma scaledWidth_nonneg {m : ℕ} (hm : 2 ≤ m) {c : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) (((m + 2 : ℕ) : ℝ) / 2)) :
    0 ≤ scaledWidth m c := by
  rw [scaledWidth_eq_mul_delta m c]
  have hk_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
  exact mul_nonneg (by positivity)
    (delta_nonneg (by omega) ⟨div_nonneg hc.1 hk_pos.le,
      (div_le_one hk_pos).mpr (by linarith [hc.2])⟩)

private lemma scaledBoxVol_eq_integrand {m : ℕ} (hm : 2 ≤ m) {c : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) (((m + 2 : ℕ) : ℝ) / 2)) :
    scaledBoxVol m (scaledWidth m c) (scaledAlpha m c) =
      (((m + 1 : ℕ) : ℝ) ^ m / (m.factorial : ℝ)) *
        exactVolumeIntegrand m (c / ((m + 2 : ℕ) : ℝ)) := by
  have hm_pos : 0 < m := by omega
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  set k : ℝ := ((m + 2 : ℕ) : ℝ)
  set n : ℝ := ((m + 1 : ℕ) : ℝ)
  have hk_ne : k ≠ 0 := by positivity
  have hn_pos : 0 < n := by positivity
  have hn_eq : n = (m : ℝ) + 1 := by dsimp [n]; push_cast; ring
  have hk_eq : k = (m : ℝ) + 2 := by dsimp [k]; push_cast; ring
  have hk1_eq : k - 1 = n := by linarith
  rw [scaledBoxVol_eq, volumeReal_clippedCube hm_pos (scaledWidth_nonneg hm hc),
    exactVolumeIntegrand_eq, div_mul_eq_mul_div, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hslice : n * volumeSliceTerm m j (c / k) =
      (m : ℝ) * scaledAlpha m c - (j : ℝ) * scaledWidth m c := by
    rw [volumeSliceTerm_eq, psi_eq, Nat.cast_sub hj_le]
    unfold scaledAlpha scaledWidth scaledPower
    change n * (1 - ((j + 2 : ℕ) : ℝ) * (c / k) - ((m : ℝ) - (j : ℝ)) *
      ((1 - c / k - (1 - c / k) ^ (m + 2)) / (k - 1))) =
      (m : ℝ) * ((1 - c / k) ^ (m + 2) - (c - 1) / (m : ℝ)) -
        (j : ℝ) * (c - 1 + (1 - c / k) ^ (m + 2))
    set S : ℝ := (1 - c / k) ^ (m + 2)
    have hj2 : ((j + 2 : ℕ) : ℝ) = (j : ℝ) + 2 := by push_cast; ring
    rw [hj2, hk1_eq]; field_simp [hm_ne, hk_ne, hn_pos.ne']; rw [hn_eq, hk_eq]; ring
  have hpos_pow : n ^ m * positivePart (volumeSliceTerm m j (c / k)) ^ m =
      positivePart ((m : ℝ) * scaledAlpha m c - (j : ℝ) * scaledWidth m c) ^ m := by
    rw [← mul_pow, positivePart_apply, positivePart_apply,
      mul_max_of_nonneg _ _ hn_pos.le, mul_zero, hslice]
  rw [← hpos_pow]; ring

private lemma continuousOn_scaledBoxVol {m : ℕ} (hm : 2 ≤ m) :
    ContinuousOn (fun c : ℝ ↦ scaledBoxVol m (scaledWidth m c) (scaledAlpha m c))
      (Set.Icc 0 (((m + 2 : ℕ) : ℝ) / 2)) := by
  have hcont : Continuous (fun c : ℝ ↦
      (((m + 1 : ℕ) : ℝ) ^ m / (m.factorial : ℝ)) *
        exactVolumeIntegrand m (c / ((m + 2 : ℕ) : ℝ))) := by
    simp only [exactVolumeIntegrand_eq, volumeSliceTerm_eq, positivePart_apply]
    have hpsi := continuous_psi (m + 2)
    fun_prop
  exact hcont.continuousOn.congr fun c hc ↦ scaledBoxVol_eq_integrand hm hc

private lemma exactVolumeIntegral_eq_scaled {m : ℕ} (hm : 2 ≤ m) :
    exactVolumeIntegral m =
      volumePrefactor m *
        ∫ c in (0 : ℝ)..(((m + 2 : ℕ) : ℝ) / 2),
          scaledBoxVol m (scaledWidth m c) (scaledAlpha m c) := by
  set k : ℝ := ((m + 2 : ℕ) : ℝ)
  have hk_pos : 0 < k := by positivity
  have hk1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hm_fac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hcongr : ∫ c in (0 : ℝ)..(k / 2), scaledBoxVol m (scaledWidth m c) (scaledAlpha m c) =
      ∫ c in (0 : ℝ)..(k / 2),
        (((m + 1 : ℕ) : ℝ) ^ m / (m.factorial : ℝ)) * exactVolumeIntegrand m (c / k) := by
    refine intervalIntegral.integral_congr fun c hc ↦ ?_
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ k / 2)] at hc
    exact scaledBoxVol_eq_integrand hm hc
  have hdiv := intervalIntegral.integral_comp_div (f := exactVolumeIntegrand m)
    (a := (0 : ℝ)) (b := k / 2) hk_pos.ne'
  have h0 : (0 : ℝ) / k = 0 := zero_div k
  have hhalf : (k / 2) / k = 1 / 2 := by field_simp [hk_pos.ne']
  rw [h0, hhalf, smul_eq_mul] at hdiv
  rw [hcongr, intervalIntegral.integral_const_mul, hdiv, exactVolumeIntegral_def]
  unfold volumePrefactor
  rw [Nat.factorial_succ, Nat.cast_mul]
  dsimp [k]; field_simp [hk1_pos.ne', hm_fac_ne]

/-- Stirling asymptotic for the scaled chamber prefactor `(m + 1) * (m + 1)! / (m + 1) ^ m`. -/
theorem tendsto_log_volumePrefactor_div :
    Filter.Tendsto
      (fun m : ℕ ↦
        Real.log (((m + 1 : ℕ) : ℝ) * (Nat.factorial (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ m) /
          ((m + 2 : ℕ) : ℝ))
      Filter.atTop (nhds (-1)) := by
  have hform : ∀ m : ℕ,
      Real.log (((m + 1 : ℕ) : ℝ) * (Nat.factorial (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ m) /
          ((m + 2 : ℕ) : ℝ) =
        Real.log (Stirling.stirlingSeq (m + 1)) / ((m + 2 : ℕ) : ℝ) +
          (Real.log 2 / 2) / ((m + 2 : ℕ) : ℝ) +
          (5 / 2 : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) *
            (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) -
          (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) := fun m ↦ by
    set n : ℝ := ((m + 1 : ℕ) : ℝ)
    set k : ℝ := ((m + 2 : ℕ) : ℝ)
    have hn_pos : 0 < n := by positivity
    have hk_pos : 0 < k := by positivity
    have hfac_pos : (0 : ℝ) < (Nat.factorial (m + 1) : ℝ) := by positivity
    have hstir : Real.log (Stirling.stirlingSeq (m + 1)) =
        Real.log (Nat.factorial (m + 1) : ℝ) - 1 / 2 * Real.log (2 * n) -
          n * Real.log (n / Real.exp 1) := Stirling.log_stirlingSeq_formula (m + 1)
    rw [Real.log_mul two_ne_zero hn_pos.ne',
      Real.log_div hn_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hstir
    have hm_eq : (m : ℝ) = n - 1 := by dsimp [n]; push_cast; ring
    have hnum : Real.log (n * (Nat.factorial (m + 1) : ℝ) / n ^ m) =
        Real.log (Stirling.stirlingSeq (m + 1)) + Real.log 2 / 2 +
          (5 / 2 : ℝ) * Real.log n - n := by
      rw [Real.log_div (mul_pos hn_pos hfac_pos).ne' (pow_pos hn_pos m).ne',
        Real.log_mul hn_pos.ne' hfac_pos.ne', Real.log_pow, hm_eq]
      linarith
    rw [hnum]; field_simp [hn_pos.ne', hk_pos.ne']
  simp_rw [hform]
  have hk_top : Filter.Tendsto (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 2)
  have hn_top : Filter.Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)
  have h1 : Filter.Tendsto
      (fun m : ℕ ↦ Real.log (Stirling.stirlingSeq (m + 1)) / ((m + 2 : ℕ) : ℝ))
      Filter.atTop (nhds 0) :=
    ((Real.continuousAt_log (Real.sqrt_pos.mpr Real.pi_pos).ne').tendsto.comp
      (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (Filter.tendsto_add_atTop_nat 1))).div_atTop
      hk_top
  have h2 : Filter.Tendsto (fun m : ℕ ↦ (Real.log 2 / 2) / ((m + 2 : ℕ) : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hk_top
  have hrat : Filter.Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ))
      Filter.atTop (nhds 1) := by
    have hrew : (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) =
        fun m : ℕ ↦ (1 : ℝ) - (1 : ℝ) / ((m + 2 : ℕ) : ℝ) := by
      ext m; have hk_ne : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hk_ne]; push_cast; ring
    rw [hrew]
    have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hk_top)
    rwa [sub_zero] at hsub
  have hlog_x : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h3 : Filter.Tendsto
      (fun m : ℕ ↦ (5 / 2 : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) *
        (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using ((tendsto_const_nhds (x := (5 / 2 : ℝ))).mul (hlog_x.comp hn_top)).mul hrat
  simpa using ((h1.add h2).add h3).sub hrat

/-! ## Scaled integral upper bound and uniform saddle-neighborhood lower bound -/

private lemma scaledPower_le_exp_neg (m : ℕ) {c : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) (((m + 2 : ℕ) : ℝ) / 2)) :
    scaledPower m c ≤ Real.exp (-c) := by
  set k : ℝ := ((m + 2 : ℕ) : ℝ)
  have hk_pos : 0 < k := by positivity
  have h1sub_nn : 0 ≤ 1 - c / k := sub_nonneg.mpr ((div_le_one hk_pos).mpr (by linarith [hc.2]))
  have hbase : 1 - c / k ≤ Real.exp (-(c / k)) := by linarith [Real.add_one_le_exp (-(c / k))]
  unfold scaledPower
  calc
    (1 - c / k) ^ (m + 2) ≤ (Real.exp (-(c / k))) ^ (m + 2) :=
      pow_le_pow_left₀ h1sub_nn hbase (m + 2)
    _ = Real.exp (k * (-(c / k))) := by rw [← Real.exp_nat_mul]
    _ = Real.exp (-c) := by congr 1; field_simp [hk_pos.ne']

private lemma integral_scaledBoxVol_le {m : ℕ} (hm : 2 ≤ m) {cStar : ℝ}
    (hcStar : IsVolumeSaddle cStar) :
    let lamStar := cStar / saddleLimitWidth cStar
    ∫ c in (0 : ℝ)..(((m + 2 : ℕ) : ℝ) / 2),
        scaledBoxVol m (scaledWidth m c) (scaledAlpha m c) ≤
      (((m + 2 : ℕ) : ℝ) / 2) * Real.exp lamStar *
        Real.exp ((m : ℝ) * saddleObjective lamStar cStar) := by
  dsimp only
  set lamStar := cStar / saddleLimitWidth cStar
  set k : ℝ := ((m + 2 : ℕ) : ℝ)
  have hcStar_pos : 0 < cStar := (isVolumeSaddle_iff.mp hcStar).1
  have hlam_pos : 0 < lamStar := div_pos hcStar_pos (saddleLimitWidth_pos hcStar_pos)
  have hk_half_nn : 0 ≤ k / 2 := by positivity
  let B : ℝ := Real.exp lamStar * Real.exp ((m : ℝ) * saddleObjective lamStar cStar)
  have hpt : ∀ c ∈ Set.Ioc (0 : ℝ) (k / 2),
      scaledBoxVol m (scaledWidth m c) (scaledAlpha m c) ≤ B := fun c hcIoc ↦ by
    have hcIcc : c ∈ Set.Icc (0 : ℝ) (k / 2) := ⟨hcIoc.1.le, hcIoc.2⟩
    have hmarkov := scaledBoxVol_le_exp_mul_tiltedNorm_pow m (scaledWidth_nonneg hm hcIcc)
      (scaledAlpha m c) hlam_pos
    have hsk : scaledPower m c ≤ Real.exp (-c) := scaledPower_le_exp_neg m hcIcc
    have hw_le : scaledWidth m c ≤ saddleLimitWidth c := by
      unfold scaledWidth; rw [saddleLimitWidth_eq]; linarith
    have hZ_nn : 0 ≤ tiltedNorm lamStar (scaledWidth m c) :=
      tiltedNorm_nonneg hlam_pos (scaledWidth_nonneg hm hcIcc)
    have hZ_pos : 0 < tiltedNorm lamStar (saddleLimitWidth c) :=
      tiltedNorm_pos hlam_pos (saddleLimitWidth_pos hcIoc.1)
    have hZpow : tiltedNorm lamStar (scaledWidth m c) ^ m ≤
        Real.exp ((m : ℝ) * Real.log (tiltedNorm lamStar (saddleLimitWidth c))) := by
      calc
        tiltedNorm lamStar (scaledWidth m c) ^ m ≤ tiltedNorm lamStar (saddleLimitWidth c) ^ m :=
          pow_le_pow_left₀ hZ_nn (monotone_tiltedNorm hlam_pos hw_le) m
        _ = Real.exp ((m : ℝ) * Real.log (tiltedNorm lamStar (saddleLimitWidth c))) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hZ_pos, mul_comm]
    have halpha : (m : ℝ) * scaledAlpha m c ≤ (m : ℝ) * Real.exp (-c) + 1 := by
      have hm_ne : (m : ℝ) ≠ 0 := by positivity
      have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hm_mul : (m : ℝ) * scaledAlpha m c = (m : ℝ) * scaledPower m c - (c - 1) := by
        unfold scaledAlpha; field_simp [hm_ne]
      rw [hm_mul]; nlinarith [hcIoc.1]
    have hexp_le : Real.exp (lamStar * ((m : ℝ) * scaledAlpha m c)) ≤
        Real.exp (lamStar + (m : ℝ) * (lamStar * Real.exp (-c))) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc
      scaledBoxVol m (scaledWidth m c) (scaledAlpha m c) ≤
          Real.exp (lamStar + (m : ℝ) * (lamStar * Real.exp (-c))) *
            Real.exp ((m : ℝ) * Real.log (tiltedNorm lamStar (saddleLimitWidth c))) :=
        hmarkov.trans (mul_le_mul hexp_le hZpow (pow_nonneg hZ_nn m) (Real.exp_pos _).le)
      _ = Real.exp lamStar * Real.exp ((m : ℝ) * saddleObjective lamStar c) := by
        rw [saddleObjective_eq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ B := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (saddleObjective_le_at_saddle hcStar hcIoc.1) (Nat.cast_nonneg m)))
        (Real.exp_pos lamStar).le
  have hint_lhs : IntervalIntegrable
      (fun c : ℝ ↦ scaledBoxVol m (scaledWidth m c) (scaledAlpha m c)) volume 0 (k / 2) :=
    (continuousOn_scaledBoxVol hm).intervalIntegrable_of_Icc hk_half_nn
  rw [intervalIntegral.integral_of_le hk_half_nn]
  calc
    ∫ c in Set.Ioc 0 (k / 2), scaledBoxVol m (scaledWidth m c) (scaledAlpha m c) ≤
        ∫ _ in Set.Ioc 0 (k / 2), B :=
      setIntegral_mono_on hint_lhs.1 (integrableOn_const (hs := by simp)) measurableSet_Ioc hpt
    _ = (k / 2) * Real.exp lamStar * Real.exp ((m : ℝ) * saddleObjective lamStar cStar) := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal hk_half_nn, smul_eq_mul]
      dsimp [B]; ring

private lemma exp_neg_sub_le_scaledPower {m : ℕ} (hm : 2 ≤ m) {c : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 2) :
    Real.exp (-c) - 4 / (m : ℝ) ≤ scaledPower m c := by
  set k : ℝ := ((m + 2 : ℕ) : ℝ)
  have hk_ge4 : 4 ≤ k := by dsimp [k]; exact_mod_cast Nat.add_le_add_right hm 2
  have hk_pos : 0 < k := by linarith
  have hkc_pos : 0 < k - c := by linarith [hc.2]
  have hm_pos : (0 : ℝ) < m := by positivity
  have hkc_ge_m : (m : ℝ) ≤ k - c := by dsimp [k]; push_cast; linarith [hc.2]
  have hstep1 : Real.exp (-c / (k - c)) ≤ 1 - c / k := by
    have h1 : 1 + c / (k - c) ≤ Real.exp (c / (k - c)) := by
      linarith [Real.add_one_le_exp (c / (k - c))]
    have hprod : (1 - c / k) * (1 + c / (k - c)) = 1 := by
      field_simp [hk_pos.ne', hkc_pos.ne']; ring
    have h1sub_nn : 0 ≤ 1 - c / k :=
      sub_nonneg.mpr ((div_le_one hk_pos).mpr (by linarith [hc.2, hk_ge4]))
    have hmul := mul_le_mul_of_nonneg_left h1
      (mul_nonneg h1sub_nn (Real.exp_pos (-c / (k - c))).le)
    have hrhs : (1 - c / k) * Real.exp (-c / (k - c)) * Real.exp (c / (k - c)) = 1 - c / k := by
      rw [mul_assoc, ← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero, mul_one]
    have hlhs : (1 - c / k) * Real.exp (-c / (k - c)) * (1 + c / (k - c)) =
        Real.exp (-c / (k - c)) := by linear_combination Real.exp (-c / (k - c)) * hprod
    rwa [hlhs, hrhs] at hmul
  have hstep2 : Real.exp (-(k * c / (k - c))) ≤ scaledPower m c := by
    unfold scaledPower
    calc
      Real.exp (-(k * c / (k - c))) = (Real.exp (-c / (k - c))) ^ (m + 2) := by
        rw [← Real.exp_nat_mul]; congr 1; dsimp [k]; ring
      _ ≤ (1 - c / k) ^ (m + 2) := pow_le_pow_left₀ (Real.exp_pos _).le hstep1 (m + 2)
  have hexp_arg : -c - 4 / (m : ℝ) ≤ -(k * c / (k - c)) := by
    have hsplit : -(k * c / (k - c)) = -c - c ^ 2 / (k - c) := by
      field_simp [hkc_pos.ne']; ring
    rw [hsplit]
    have hdiv : c ^ 2 / (k - c) ≤ 4 / (m : ℝ) :=
      (div_le_div_of_nonneg_right (by nlinarith [hc.1, hc.2]) hkc_pos.le).trans
        (div_le_div_of_nonneg_left (by norm_num) hm_pos hkc_ge_m)
    linarith
  have hexp_low : Real.exp (-c) - 4 / (m : ℝ) ≤ Real.exp (-c - 4 / (m : ℝ)) := by
    rw [sub_eq_add_neg (-c), Real.exp_add]
    have h1 : 1 - 4 / (m : ℝ) ≤ Real.exp (-(4 / (m : ℝ))) := by
      linarith [Real.add_one_le_exp (-(4 / (m : ℝ)))]
    have he_le1 : Real.exp (-c) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hc.1])
    have he_pos : 0 < Real.exp (-c) := Real.exp_pos (-c)
    nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hm_pos.le]
  exact hexp_low.trans ((Real.exp_le_exp.mpr hexp_arg).trans hstep2)

private lemma eventually_lower_bound_exactVolumeIntegral {cStar w₀ ε : ℝ}
    (hcStar : IsVolumeSaddle cStar) (hw₀ : w₀ ∈ Set.Ioo 0 (saddleLimitWidth cStar))
    (hε : 0 < ε) (hμε : tiltedMean (cStar / saddleLimitWidth cStar) w₀ + ε < Real.exp (-cStar)) :
    let lamStar := cStar / saddleLimitWidth cStar
    let Z₀ := tiltedNorm lamStar w₀
    let μ₀ := tiltedMean lamStar w₀
    ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ m : ℕ in Filter.atTop,
        0 < exactVolumeIntegral m ∧
          volumePrefactor m * (δ * (Z₀ * Real.exp (lamStar * (μ₀ - ε))) ^ m) ≤
            exactVolumeIntegral m := by
  dsimp only
  set wStar := saddleLimitWidth cStar
  set lamStar := cStar / wStar
  set Z₀ := tiltedNorm lamStar w₀
  set μ₀ := tiltedMean lamStar w₀
  have hcIoo : cStar ∈ Set.Ioo 1 2 := mem_Ioo_one_two_of_isVolumeSaddle hcStar
  have hlam_pos : 0 < lamStar := div_pos (zero_lt_one.trans hcIoo.1) (hw₀.1.trans hw₀.2)
  let η₁ : ℝ := (wStar - w₀) / 2
  let η₂ : ℝ := (Real.exp (-cStar) - (μ₀ + ε)) / 2
  have hη₁_pos : 0 < η₁ := half_pos (sub_pos.mpr hw₀.2)
  have hη₂_pos : 0 < η₂ := half_pos (sub_pos.mpr hμε)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp
    (continuous_saddleLimitWidth.continuousAt (x := cStar)) η₁ hη₁_pos
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp
    (by fun_prop : Continuous fun c : ℝ ↦ Real.exp (-c)).continuousAt η₂ hη₂_pos
  let δ : ℝ := min (min (δ₁ / 2) (δ₂ / 2)) (min ((cStar - 1) / 2) ((2 - cStar) / 2))
  have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos))
    (lt_min (half_pos (sub_pos.mpr hcIoo.1)) (half_pos (sub_pos.mpr hcIoo.2)))
  refine ⟨δ, hδ_pos, ?_⟩
  have hδ_lt₁ : δ < δ₁ :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hδ₁_pos)
  have hδ_lt₂ : δ < δ₂ :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self hδ₂_pos)
  have hδ_c1 : 1 ≤ cStar - δ := by
    linarith [(min_le_right (min (δ₁ / 2) (δ₂ / 2)) _).trans
      (min_le_left ((cStar - 1) / 2) ((2 - cStar) / 2)), hcIoo.1]
  have hδ_c2 : cStar + δ ≤ 2 := by
    linarith [(min_le_right (min (δ₁ / 2) (δ₂ / 2)) _).trans
      (min_le_right ((cStar - 1) / 2) ((2 - cStar) / 2)), hcIoo.2]
  obtain ⟨M, hM⟩ := exists_nat_gt (max (max 2 (2 * w₀ ^ 2 / ε ^ 2)) (max (4 / η₁) (5 / η₂)))
  refine Filter.eventually_atTop.mpr ⟨M, fun m hmM ↦ ?_⟩
  have hm_gt : max (max 2 (2 * w₀ ^ 2 / ε ^ 2)) (max (4 / η₁) (5 / η₂)) < (m : ℝ) :=
    lt_of_lt_of_le hM (Nat.cast_le.mpr hmM)
  have hm2 : 2 ≤ m := by
    exact_mod_cast (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hm_gt).le
  have hm_pos : 0 < m := by omega
  have hm_cheb : 2 * w₀ ^ 2 / ε ^ 2 ≤ (m : ℝ) :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hm_gt.le
  have hm_η₁ : 4 / (m : ℝ) ≤ η₁ := by
    have hlt := (div_lt_iff₀ hη₁_pos).mp
      (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hm_gt)
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hm_η₂ : 5 / (m : ℝ) ≤ η₂ := by
    have hlt := (div_lt_iff₀ hη₂_pos).mp
      (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hm_gt)
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  set k : ℝ := ((m + 2 : ℕ) : ℝ)
  have hk_half_ge2 : 2 ≤ k / 2 := by
    have : (4 : ℝ) ≤ k := by dsimp [k]; exact_mod_cast Nat.add_le_add_right hm2 2
    linarith
  have hsub_Icc : Set.Icc (cStar - δ) (cStar + δ) ⊆ Set.Icc 0 (k / 2) :=
    fun c hc ↦ ⟨by linarith [hc.1, hδ_c1], by linarith [hc.2, hδ_c2, hk_half_ge2]⟩
  let r : ℝ := Z₀ * Real.exp (lamStar * (μ₀ - ε))
  have hr_pos : 0 < r := mul_pos (tiltedNorm_pos hlam_pos hw₀.1) (Real.exp_pos _)
  have hpt_J : ∀ c ∈ Set.Icc (cStar - δ) (cStar + δ),
      (1 / 2 : ℝ) * r ^ m ≤ scaledBoxVol m (scaledWidth m c) (scaledAlpha m c) := fun c hcJ ↦ by
    have hc12 : c ∈ Set.Icc (1 : ℝ) 2 := ⟨hδ_c1.trans hcJ.1, hcJ.2.trans hδ_c2⟩
    have hdist : dist c cStar ≤ δ :=
      (Real.dist_eq c cStar).trans_le (abs_le.mpr ⟨by linarith [hcJ.1], by linarith [hcJ.2]⟩)
    have hw_near : w₀ + η₁ ≤ saddleLimitWidth c := by
      have h := hδ₁ (lt_of_le_of_lt hdist hδ_lt₁)
      rw [Real.dist_eq, abs_lt] at h; dsimp [η₁, wStar] at h ⊢; linarith [h.1]
    have he_near : μ₀ + ε + η₂ ≤ Real.exp (-c) := by
      have h := hδ₂ (lt_of_le_of_lt hdist hδ_lt₂)
      rw [Real.dist_eq, abs_lt] at h; dsimp [η₂] at h ⊢; linarith [h.1]
    have hsk_low := exp_neg_sub_le_scaledPower hm2 ⟨by linarith [hc12.1], hc12.2⟩
    have hw_ge : w₀ ≤ scaledWidth m c := by
      have : scaledWidth m c = saddleLimitWidth c + (scaledPower m c - Real.exp (-c)) := by
        unfold scaledWidth; rw [saddleLimitWidth_eq]; ring
      linarith
    have halpha_ge : μ₀ + ε ≤ scaledAlpha m c := by
      have hc_sub : (c - 1) / (m : ℝ) ≤ 1 / (m : ℝ) :=
        div_le_div_of_nonneg_right (by linarith [hc12.2]) (Nat.cast_nonneg m)
      have h41 : 4 / (m : ℝ) + 1 / (m : ℝ) = 5 / (m : ℝ) := by ring
      unfold scaledAlpha; linarith
    exact (scaledBoxVol_chebyshev_lower hm_pos hlam_pos hw₀.1 hε hm_cheb).trans
      (scaledBoxVol_mono hw_ge halpha_ge)
  let F : ℝ → ℝ := fun c ↦ scaledBoxVol m (scaledWidth m c) (scaledAlpha m c)
  have hF_cont : ContinuousOn F (Set.Icc 0 (k / 2)) := continuousOn_scaledBoxVol hm2
  have hint_0_a : IntervalIntegrable F volume 0 (cStar - δ) :=
    (hF_cont.mono (Set.Icc_subset_Icc_right
      (by linarith [hδ_c2, hk_half_ge2]))).intervalIntegrable_of_Icc (by linarith [hδ_c1])
  have hint_a_b : IntervalIntegrable F volume (cStar - δ) (cStar + δ) :=
    (hF_cont.mono hsub_Icc).intervalIntegrable_of_Icc (by linarith [hδ_pos])
  have hint_b_k : IntervalIntegrable F volume (cStar + δ) (k / 2) :=
    (hF_cont.mono (Set.Icc_subset_Icc_left
      (by linarith [hδ_c1, hδ_pos]))).intervalIntegrable_of_Icc
      (by linarith [hδ_c2, hk_half_ge2])
  have h0_a_nn : 0 ≤ ∫ c in (0 : ℝ)..(cStar - δ), F c :=
    intervalIntegral.integral_nonneg (by linarith [hδ_c1]) fun _ _ ↦ by
      dsimp [F]; rw [scaledBoxVol_eq]; exact measureReal_nonneg
  have hb_k_nn : 0 ≤ ∫ c in (cStar + δ)..(k / 2), F c :=
    intervalIntegral.integral_nonneg (by linarith [hδ_c2, hk_half_ge2]) fun _ _ ↦ by
      dsimp [F]; rw [scaledBoxVol_eq]; exact measureReal_nonneg
  have ha_b_ge : δ * r ^ m ≤ ∫ c in (cStar - δ)..(cStar + δ), F c := by
    calc
      δ * r ^ m = ((cStar + δ) - (cStar - δ)) * ((1 / 2 : ℝ) * r ^ m) := by ring
      _ = ∫ _ in (cStar - δ)..(cStar + δ), (1 / 2 : ℝ) * r ^ m := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ ∫ c in (cStar - δ)..(cStar + δ), F c :=
        intervalIntegral.integral_mono_on (by linarith [hδ_pos]) intervalIntegrable_const
          hint_a_b hpt_J
  have hint_tot_ge : δ * r ^ m ≤ ∫ c in (0 : ℝ)..(k / 2), F c := by
    linarith [intervalIntegral.integral_add_adjacent_intervals (hint_0_a.trans hint_a_b) hint_b_k,
      intervalIntegral.integral_add_adjacent_intervals hint_0_a hint_a_b]
  have hpref_pos : 0 < volumePrefactor m := by unfold volumePrefactor; positivity
  have hlow_prod : volumePrefactor m * (δ * r ^ m) ≤ exactVolumeIntegral m := by
    rw [exactVolumeIntegral_eq_scaled hm2]
    exact mul_le_mul_of_nonneg_left hint_tot_ge hpref_pos.le
  exact ⟨lt_of_lt_of_le (mul_pos hpref_pos (mul_pos hδ_pos (pow_pos hr_pos m))) hlow_prod,
    hlow_prod⟩

/-! ## Sharp logarithmic and root-exponential volume asymptotics -/

/-- For all sufficiently large `m`, the exact one-dimensional volume integral is strictly
positive. -/
theorem eventually_exactVolumeIntegral_pos :
    ∀ᶠ m : ℕ in Filter.atTop, 0 < exactVolumeIntegral m := by
  obtain ⟨cStar, hcStar, _⟩ := existsUnique_isVolumeSaddle
  have hwStar_pos : 0 < saddleLimitWidth cStar :=
    saddleLimitWidth_pos (isVolumeSaddle_iff.mp hcStar).1
  let w₀ : ℝ := saddleLimitWidth cStar / 2
  have hw₀ : w₀ ∈ Set.Ioo 0 (saddleLimitWidth cStar) :=
    ⟨half_pos hwStar_pos, half_lt_self hwStar_pos⟩
  have hμ_lt := tiltedMean_lt_exp_neg_saddle hcStar hw₀
  obtain ⟨_, _, hev⟩ := eventually_lower_bound_exactVolumeIntegral hcStar hw₀
    (half_pos (sub_pos.mpr hμ_lt)) (by linarith)
  exact hev.mono fun _ hm ↦ hm.1

/-- Sharp logarithmic asymptotic for `exactVolumeIntegral` at the unique volume saddle point. -/
theorem tendsto_log_exactVolumeIntegral_div {c : ℝ} (hc : IsVolumeSaddle c) :
    Filter.Tendsto
      (fun m : ℕ ↦ Real.log (exactVolumeIntegral m) / ((m + 2 : ℕ) : ℝ))
      Filter.atTop (nhds (volumeLogRate c)) := by
  set wStar := saddleLimitWidth c
  set lamStar := c / wStar
  have hc_pos : 0 < c := (isVolumeSaddle_iff.mp hc).1
  have hwStar_pos : 0 < wStar := saddleLimitWidth_pos hc_pos
  have hlam_pos : 0 < lamStar := div_pos hc_pos hwStar_pos
  have hsad_id := saddle_identities hc
  have hF_eq : saddleObjective lamStar c = volumeLogRate c + 1 := hsad_id.2.2.2
  have hk_top : Filter.Tendsto (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 2)
  have hrat_m : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) / ((m + 2 : ℕ) : ℝ))
      Filter.atTop (nhds 1) := by
    have hrew : (fun m : ℕ ↦ (m : ℝ) / ((m + 2 : ℕ) : ℝ)) =
        fun m : ℕ ↦ (1 : ℝ) - (2 : ℝ) / ((m + 2 : ℕ) : ℝ) := by
      ext m; have hk_ne : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hk_ne]; push_cast; ring
    rw [hrew]
    have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hk_top)
    rwa [sub_zero] at hsub
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · let rateAux : ℝ → ℝ := fun w₀ ↦
      Real.log (tiltedNorm lamStar w₀) +
        lamStar * (tiltedMean lamStar w₀ - (Real.exp (-c) - tiltedMean lamStar w₀) / 2) - 1
    have hcont_rate : ContinuousAt rateAux wStar := by
      have hZ_cont := continuousAt_tiltedNorm (w := wStar) hlam_pos
      have hμ_cont := continuousAt_tiltedMean hlam_pos hwStar_pos
      exact ((hZ_cont.log (tiltedNorm_pos hlam_pos hwStar_pos).ne').add
        (continuousAt_const.mul (hμ_cont.sub
          ((continuousAt_const.sub hμ_cont).div_const 2)))).sub continuousAt_const
    have hrate_wStar : rateAux wStar = volumeLogRate c := by
      dsimp only [rateAux]
      have hid1 : tiltedMean lamStar wStar = Real.exp (-c) := hsad_id.1
      rw [hid1, sub_self, zero_div, sub_zero]
      linarith [hF_eq, saddleObjective_eq lamStar c]
    obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hcont_rate
      ((volumeLogRate c - a) / 2) (half_pos (sub_pos.mpr ha))
    let w₀ : ℝ := wStar - min (wStar / 2) (η / 2)
    have hw₀_min_pos : 0 < min (wStar / 2) (η / 2) := lt_min (half_pos hwStar_pos) (half_pos hη_pos)
    have hw₀ : w₀ ∈ Set.Ioo 0 wStar :=
      ⟨by have := min_le_left (wStar / 2) (η / 2); dsimp [w₀]; linarith,
        by dsimp [w₀]; linarith⟩
    have hw₀_dist : dist w₀ wStar < η := by
      have hle : min (wStar / 2) (η / 2) ≤ η / 2 := min_le_right _ _
      rw [Real.dist_eq, show w₀ - wStar = -min (wStar / 2) (η / 2) by dsimp [w₀]; ring,
        abs_neg, abs_of_pos hw₀_min_pos]
      linarith
    have ha_lt_rate : a < rateAux w₀ := by
      have h := hη hw₀_dist; rw [hrate_wStar, Real.dist_eq, abs_lt] at h; linarith [h.1]
    set μ₀ := tiltedMean lamStar w₀
    set ε := (Real.exp (-c) - μ₀) / 2
    have hμ_lt : μ₀ < Real.exp (-c) := tiltedMean_lt_exp_neg_saddle hc hw₀
    obtain ⟨δ, hδ_pos, hev_low⟩ := eventually_lower_bound_exactVolumeIntegral hc hw₀
      (half_pos (sub_pos.mpr hμ_lt)) (by change μ₀ + ε < Real.exp (-c); dsimp [ε]; linarith)
    let r : ℝ := tiltedNorm lamStar w₀ * Real.exp (lamStar * (μ₀ - ε))
    have hZ₀_pos : 0 < tiltedNorm lamStar w₀ := tiltedNorm_pos hlam_pos hw₀.1
    have hr_pos : 0 < r := mul_pos hZ₀_pos (Real.exp_pos _)
    have hlog_r : Real.log r = Real.log (tiltedNorm lamStar w₀) + lamStar * (μ₀ - ε) := by
      dsimp [r]; rw [Real.log_mul hZ₀_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
    let Lseq : ℕ → ℝ := fun m ↦
      Real.log (volumePrefactor m) / ((m + 2 : ℕ) : ℝ) + Real.log δ / ((m + 2 : ℕ) : ℝ) +
        ((m : ℝ) / ((m + 2 : ℕ) : ℝ)) * Real.log r
    have hL_tendsto : Filter.Tendsto Lseq Filter.atTop (nhds (rateAux w₀)) := by
      have hpref : Filter.Tendsto
          (fun m : ℕ ↦ Real.log (volumePrefactor m) / ((m + 2 : ℕ) : ℝ))
          Filter.atTop (nhds (-1)) := tendsto_log_volumePrefactor_div
      convert (hpref.add ((tendsto_const_nhds (x := Real.log δ)).div_atTop hk_top)).add
        (hrat_m.mul_const (Real.log r)) using 1
      congr 1; rw [hlog_r]; dsimp only [rateAux, μ₀, ε]; ring
    filter_upwards [hev_low, (tendsto_order.mp hL_tendsto).1 a ha_lt_rate]
      with m ⟨_, hm_le⟩ hm_a
    have hpref_pos : 0 < volumePrefactor m := by unfold volumePrefactor; positivity
    have hk_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_log (mul_pos hpref_pos (mul_pos hδ_pos (pow_pos hr_pos m))) hm_le
    rw [Real.log_mul hpref_pos.ne' (mul_pos hδ_pos (pow_pos hr_pos m)).ne',
      Real.log_mul hδ_pos.ne' (pow_pos hr_pos m).ne', Real.log_pow] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog hk_pos.le
    have hsplit : (Real.log (volumePrefactor m) + (Real.log δ + (m : ℝ) * Real.log r)) /
        ((m + 2 : ℕ) : ℝ) = Lseq m := by dsimp only [Lseq]; ring
    exact lt_of_lt_of_le hm_a (hsplit ▸ hdiv)
  · let Useq : ℕ → ℝ := fun m ↦
      Real.log (volumePrefactor m) / ((m + 2 : ℕ) : ℝ) +
        Real.log (((m + 2 : ℕ) : ℝ) / 2) / ((m + 2 : ℕ) : ℝ) + lamStar / ((m + 2 : ℕ) : ℝ) +
        ((m : ℝ) / ((m + 2 : ℕ) : ℝ)) * (volumeLogRate c + 1)
    have hlog_k_half : Filter.Tendsto
        (fun m : ℕ ↦ Real.log (((m + 2 : ℕ) : ℝ) / 2) / ((m + 2 : ℕ) : ℝ))
        Filter.atTop (nhds 0) := by
      have hrew : (fun m : ℕ ↦ Real.log (((m + 2 : ℕ) : ℝ) / 2) / ((m + 2 : ℕ) : ℝ)) =
          fun m : ℕ ↦ Real.log ((m + 2 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) -
            Real.log 2 / ((m + 2 : ℕ) : ℝ) := by
        ext m; rw [Real.log_div (by positivity) two_ne_zero, sub_div]
      rw [hrew]
      have hlog_x : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (nhds 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      simpa using (hlog_x.comp hk_top).sub (tendsto_const_nhds.div_atTop hk_top)
    have hU_tendsto : Filter.Tendsto Useq Filter.atTop (nhds (volumeLogRate c)) := by
      have hpref : Filter.Tendsto
          (fun m : ℕ ↦ Real.log (volumePrefactor m) / ((m + 2 : ℕ) : ℝ))
          Filter.atTop (nhds (-1)) := tendsto_log_volumePrefactor_div
      convert ((hpref.add hlog_k_half).add
        ((tendsto_const_nhds (x := lamStar)).div_atTop hk_top)).add
        (hrat_m.mul_const (volumeLogRate c + 1)) using 1
      congr 1; ring
    filter_upwards [Filter.eventually_ge_atTop 2, eventually_exactVolumeIntegral_pos,
      (tendsto_order.mp hU_tendsto).2 b hb] with m hm2 hm_pos hm_b
    have hpref_pos : 0 < volumePrefactor m := by unfold volumePrefactor; positivity
    have hk_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    have hup : exactVolumeIntegral m ≤ volumePrefactor m *
        ((((m + 2 : ℕ) : ℝ) / 2) * Real.exp lamStar *
          Real.exp ((m : ℝ) * (volumeLogRate c + 1))) := by
      rw [exactVolumeIntegral_eq_scaled hm2, ← hF_eq]
      exact mul_le_mul_of_nonneg_left (integral_scaledBoxVol_le hm2 hc) hpref_pos.le
    have hlog := Real.log_le_log hm_pos hup
    have hkhalf_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) / 2 := by positivity
    rw [Real.log_mul hpref_pos.ne' (by positivity),
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul hkhalf_pos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog hk_pos.le
    have hsplit : (Real.log (volumePrefactor m) +
        (Real.log (((m + 2 : ℕ) : ℝ) / 2) + lamStar + (m : ℝ) * (volumeLogRate c + 1))) /
        ((m + 2 : ℕ) : ℝ) = Useq m := by dsimp only [Useq]; ring
    exact lt_of_le_of_lt (hsplit ▸ hdiv) hm_b

/-- Any positive sequence whose normalized logarithms tend to `volumeLogRate c` satisfies the
root-exponential limit `v m ^ (1 / (m + 2)) → volumeRootRate c`. -/
theorem tendsto_rpow_of_tendsto_log_div {v : ℕ → ℝ} {c : ℝ}
    (hpos : ∀ m : ℕ, 2 ≤ m → 0 < v m)
    (hlog : Filter.Tendsto (fun m : ℕ ↦ Real.log (v m) / ((m + 2 : ℕ) : ℝ))
      Filter.atTop (nhds (volumeLogRate c))) :
    Filter.Tendsto (fun m : ℕ ↦ Real.rpow (v m) (1 / ((m + 2 : ℕ) : ℝ)))
      Filter.atTop (nhds (volumeRootRate c)) := by
  rw [volumeRootRate_eq]
  refine ((Real.continuous_exp.tendsto (volumeLogRate c)).comp hlog).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with m hm2
  dsimp only [Function.comp_apply]
  rw [Real.rpow_eq_pow, Real.rpow_def_of_pos (hpos m hm2), mul_one_div]

/-- Sharp root-exponential asymptotic for `exactVolumeIntegral` at the volume saddle point. -/
theorem tendsto_rpow_exactVolumeIntegral {c : ℝ} (hc : IsVolumeSaddle c) :
    Filter.Tendsto
      (fun m : ℕ ↦ Real.rpow (exactVolumeIntegral m) (1 / ((m + 2 : ℕ) : ℝ)))
      Filter.atTop (nhds (volumeRootRate c)) := by
  rw [volumeRootRate_eq]
  refine ((Real.continuous_exp.tendsto (volumeLogRate c)).comp
    (tendsto_log_exactVolumeIntegral_div hc)).congr' ?_
  filter_upwards [eventually_exactVolumeIntegral_pos] with m hm_pos
  dsimp only [Function.comp_apply]
  rw [Real.rpow_eq_pow, Real.rpow_def_of_pos hm_pos, mul_one_div]

/-- Logarithmic exponential asymptotic for any sequence agreeing with `exactVolumeIntegral` for
all `2 ≤ m`. -/
theorem tendsto_log_of_eventually_eq_exactVolumeIntegral {v : ℕ → ℝ} {c : ℝ}
    (hv : ∀ m : ℕ, 2 ≤ m → v m = exactVolumeIntegral m) (hc : IsVolumeSaddle c) :
    Filter.Tendsto
      (fun m : ℕ ↦ Real.log (v m) / ((m + 2 : ℕ) : ℝ))
      Filter.atTop (nhds (volumeLogRate c)) := by
  refine (tendsto_log_exactVolumeIntegral_div hc).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with m hm2
  rw [hv m hm2]

/-- Root-exponential asymptotic for any sequence agreeing with `exactVolumeIntegral` for all
`2 ≤ m`. -/
theorem tendsto_rpow_of_eventually_eq_exactVolumeIntegral {v : ℕ → ℝ} {c : ℝ}
    (hv : ∀ m : ℕ, 2 ≤ m → v m = exactVolumeIntegral m) (hc : IsVolumeSaddle c) :
    Filter.Tendsto
      (fun m : ℕ ↦ Real.rpow (v m) (1 / ((m + 2 : ℕ) : ℝ)))
      Filter.atTop (nhds (volumeRootRate c)) := by
  refine (tendsto_rpow_exactVolumeIntegral hc).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with m hm2
  rw [hv m hm2]

end Papers.arxiv_2608_00081

end
