module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. E. Chorfi, A. Habbal, M. Jahid, L.
   Maniar, A. Ratnani, "Backward problem for a degenerate viscous Hamilton-Jacobi equation:
   stability and numerical identification", arXiv:2603.09509v1, https://arxiv.org/abs/2603.09509v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_09509.WeightedSpaces
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Degenerate Diffusion Weights and Admissible Data for Paper Models

Verifies Assumption I (`IsDegenerateWeight`) and weighted/bounded data admissibility
(`MemLp ... 2 (invWeightMeasure a)` and `MemLp ... ⊤`) for the models in `arXiv:2603.09509`:

1. Wright–Fisher diffusion `a(x) = x^μ (1 - x)^ν` (`μ, ν > 0`, `Identication_HJ.tex:134`).
2. Example 1 (`L942-945`): `a(x) = sin(π x)` and `f(x) = β(x) = √(x(1-x))`.
3. Example 2 (`L992-999`): `a(x) = x^4 (1 - x)^4`, `f = 1_{[0.2, 0.8]}`, and
   `β(x) = (1 - cos x)^2 (e^{1-x} - 1)^2`.
4. Example 3 (`L1138-1145`): `a(x) = (x(1-x))^4`, `f(x) = (x(1-x))^2 sin(π x)`, and
   `b(x, t) = (x(1-x))^2 ∈ L^∞`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_09509

open MeasureTheory Set Filter
open scoped ENNReal

section ModelsAndAdmissibleData

/-- General sufficient condition for `f ∈ L²_{1/a}(0,1)`: uniform boundedness of `f(x)^2 / a(x)`
almost everywhere on `(0, 1)`. -/
theorem IsDegenerateWeight.memLp_two_invWeight_of_div_le {a f : ℝ → ℝ}
    (ha : IsDegenerateWeight a) (hf : AEStronglyMeasurable f (volume.restrict (Set.Ioo 0 1)))
    {C : ℝ} (hC : ∀ᵐ x ∂volume.restrict (Set.Ioo 0 1), (f x) ^ 2 / a x ≤ C) :
    MemLp f 2 (invWeightMeasure a) := by
  have hmeas_inv := hf.mono_ac (invWeightMeasure_absolutelyContinuous a)
  refine (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
    hmeas_inv).mpr ?_
  have hm_inv : AEMeasurable (fun x ↦ ENNReal.ofReal (a x)⁻¹) (volume.restrict (Set.Ioo 0 1)) :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable ha.aemeasurable_inv
  rw [invWeightMeasure_def, lintegral_withDensity_eq_lintegral_mul₀ hm_inv (hf.eNorm.pow_const _)]
  have hle : (fun x ↦ ENNReal.ofReal (a x)⁻¹ * ‖f x‖ₑ ^ (2 : ℝ≥0∞).toReal) ≤ᵐ[volume.restrict
      (Set.Ioo 0 1)] fun _ ↦ ENNReal.ofReal (max C 0) := by
    filter_upwards [hC, ae_restrict_mem measurableSet_Ioo] with x hx hmem
    rw [show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num, Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two,
      ← ENNReal.ofReal_pow (abs_nonneg (f x)) 2, sq_abs,
      ← ENNReal.ofReal_mul (inv_pos.mpr (ha.pos x hmem)).le, ← div_eq_inv_mul]
    exact ENNReal.ofReal_le_ofReal (hx.trans (le_max_left C 0))
  refine (lintegral_mono_ae hle).trans_lt ?_
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one,
    mul_one]
  exact ENNReal.ofReal_lt_top

/-- Wright–Fisher diffusion coefficient `x^μ (1 - x)^ν` (`μ, ν > 0`, `Identication_HJ.tex:134`)
satisfies Assumption I (`IsDegenerateWeight`). -/
theorem wrightFisher_isDegenerateWeight_rpow {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) :
    IsDegenerateWeight (fun x ↦ x ^ μ * (1 - x) ^ ν) where
  continuousOn := ((Real.continuous_rpow_const hμ.le).mul
    ((Real.continuous_rpow_const hν.le).comp (continuous_const.sub continuous_id))).continuousOn
  pos x hx := mul_pos (Real.rpow_pos_of_pos hx.1 μ) (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) ν)
  zero_left := by simp [Real.zero_rpow hμ.ne']
  zero_right := by simp [Real.zero_rpow hν.ne']

/-- Indicator-restricted Wright–Fisher diffusion coefficient on `[0, 1]` satisfies
Assumption I. -/
theorem wrightFisher_isDegenerateWeight {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) :
    IsDegenerateWeight (fun x ↦ if x ∈ Set.Icc 0 1 then x ^ μ * (1 - x) ^ ν else 0) := by
  have hbase := wrightFisher_isDegenerateWeight_rpow hμ hν
  refine ⟨hbase.continuousOn.congr fun x hx ↦ ite_eq_left_iff.mpr fun hn ↦ absurd hx hn,
    fun x hx ↦ ?_, ?_, ?_⟩
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd (Set.Ioo_subset_Icc_self hx) hn]; exact hbase.pos x hx
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd ⟨le_rfl, zero_le_one⟩ hn]; exact hbase.zero_left
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd ⟨zero_le_one, le_rfl⟩ hn]; exact hbase.zero_right

/-- Example 1 (`Identication_HJ.tex:942-945`): `a(x) = sin(π x)` satisfies Assumption I. -/
theorem example1_isDegenerateWeight : IsDegenerateWeight (fun x ↦ Real.sin (Real.pi * x)) where
  continuousOn := (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
  pos x hx :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1) (by nlinarith [Real.pi_pos, hx.2])
  zero_left := by simp
  zero_right := by simp

/-- Example 1 (`Identication_HJ.tex:942-945`): both the initial datum `f(x) = √(x(1-x))` and
noise profile `β(x) = √(x(1-x))` belong to `L²_{1/a}(0,1)` for `a(x) = sin(π x)`. -/
theorem example1_data_memLp :
    MemLp (fun x ↦ Real.sqrt (x * (1 - x))) 2
      (invWeightMeasure (fun x ↦ Real.sin (Real.pi * x))) := by
  have hcont : Continuous (fun x : ℝ ↦ Real.sqrt (x * (1 - x))) :=
    Real.continuous_sqrt.comp (continuous_id.mul (continuous_const.sub continuous_id))
  refine example1_isDegenerateWeight.memLp_two_invWeight_of_div_le hcont.aestronglyMeasurable
    (C := 1 / 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.sq_sqrt (mul_nonneg hx.1.le (sub_nonneg.mpr hx.2.le)),
    div_le_iff₀ (example1_isDegenerateWeight.pos x hx)]
  rcases le_total x (1 / 2) with hx_le | hx_ge
  · have hJ := Real.mul_le_sin (mul_nonneg Real.pi_pos.le hx.1.le)
      (by nlinarith [Real.pi_pos, hx_le])
    have hsin_ge : 2 * x ≤ Real.sin (Real.pi * x) := by
      calc 2 * x = 2 / Real.pi * (Real.pi * x) := by field_simp [Real.pi_ne_zero]
        _ ≤ Real.sin (Real.pi * x) := hJ
    nlinarith [mul_le_of_le_one_right hx.1.le (by linarith [hx.1] : 1 - x ≤ 1)]
  · have hy : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
    have hJ := Real.mul_le_sin (mul_nonneg Real.pi_pos.le hy) (by nlinarith [Real.pi_pos, hx_ge])
    have hpi : Real.sin (Real.pi * x) = Real.sin (Real.pi * (1 - x)) := by
      rw [show Real.pi * x = Real.pi - Real.pi * (1 - x) by ring, Real.sin_pi_sub]
    have hsin_ge : 2 * (1 - x) ≤ Real.sin (Real.pi * x) := by
      rw [hpi]
      calc 2 * (1 - x) = 2 / Real.pi * (Real.pi * (1 - x)) := by field_simp [Real.pi_ne_zero]
        _ ≤ Real.sin (Real.pi * (1 - x)) := hJ
    nlinarith [mul_le_of_le_one_left hy hx.2.le]

/-- Example 2 (`Identication_HJ.tex:992-999`): `a(x) = x^4 (1 - x)^4` satisfies Assumption I. -/
theorem example2_isDegenerateWeight : IsDegenerateWeight (fun x ↦ x ^ 4 * (1 - x) ^ 4) where
  continuousOn := ((continuous_pow 4).mul
    ((continuous_pow 4).comp (continuous_const.sub continuous_id))).continuousOn
  pos x hx := mul_pos (pow_pos hx.1 4) (pow_pos (sub_pos.mpr hx.2) 4)
  zero_left := by simp
  zero_right := by simp

/-- Example 2 (`Identication_HJ.tex:994-999`): the discontinuous datum `f = 1_{[0.2, 0.8]}`
belongs to `L²_{1/a}(0,1)` for `a(x) = x^4 (1 - x)^4`. -/
theorem example2_initial_memLp :
    MemLp (Set.indicator (Set.Icc (0.2 : ℝ) 0.8) (fun _ ↦ (1 : ℝ))) 2
      (invWeightMeasure (fun x ↦ x ^ 4 * (1 - x) ^ 4)) := by
  have haes : AEStronglyMeasurable (Set.indicator (Set.Icc (0.2 : ℝ) 0.8) (fun _ ↦ (1 : ℝ)))
      (volume.restrict (Set.Ioo 0 1)) :=
    (measurable_const.indicator measurableSet_Icc).aestronglyMeasurable
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  have hmem_vol := (memLp_top_of_bound haes 1 (Eventually.of_forall fun x ↦ by
    by_cases hx : x ∈ Set.Icc (0.2 : ℝ) 0.8 <;> simp [hx])).mono_exponent
    (le_top : (2 : ℝ≥0∞) ≤ ⊤)
  have htsup : tsupport (Set.indicator (Set.Icc (0.2 : ℝ) 0.8) (fun _ ↦ (1 : ℝ))) ⊆
      Set.Icc (0.2 : ℝ) 0.8 := closure_minimal Set.support_indicator_subset isClosed_Icc
  exact example2_isDegenerateWeight.memLp_two_invWeight_of_tsupport_subset hmem_vol
    (isCompact_Icc.of_isClosed_subset isClosed_closure htsup)
    (htsup.trans (Set.Icc_subset_Ioo (by norm_num) (by norm_num)))

/-- Example 2 (`Identication_HJ.tex:999`): the noise profile
`β(x) = (1 - cos x)^2 (e^{1-x} - 1)^2` belongs to `L²_{1/a}(0,1)` for `a(x) = x^4 (1 - x)^4`. -/
theorem example2_noise_memLp :
    MemLp (fun x ↦ (1 - Real.cos x) ^ 2 * (Real.exp (1 - x) - 1) ^ 2) 2
      (invWeightMeasure (fun x ↦ x ^ 4 * (1 - x) ^ 4)) := by
  have hcont : Continuous (fun x ↦ (1 - Real.cos x) ^ 2 * (Real.exp (1 - x) - 1) ^ 2) :=
    ((continuous_const.sub Real.continuous_cos).pow 2).mul
      (((Real.continuous_exp.comp
        (continuous_const.sub continuous_id)).sub continuous_const).pow 2)
  refine example2_isDegenerateWeight.memLp_two_invWeight_of_div_le hcont.aestronglyMeasurable
    (C := 16) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hx0 : 0 < x := hx.1
  have h1x0 : 0 < 1 - x := sub_pos.mpr hx.2
  have hcos0 : 0 ≤ 1 - Real.cos x := sub_nonneg.mpr (Real.cos_le_one x)
  have hcos_le : 1 - Real.cos x ≤ x := by
    have hsin : Real.sin (x / 2) ^ 2 = 1 / 2 - Real.cos x / 2 := by
      simpa [mul_div_cancel₀] using Real.sin_sq_eq_half_sub (x / 2)
    have hsq : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (x / 2)), ← sq_abs (x / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
    nlinarith [hx.1, hx.2]
  have hexp0 : 0 ≤ Real.exp (1 - x) - 1 := sub_nonneg.mpr (Real.one_le_exp h1x0.le)
  have hexp_le : Real.exp (1 - x) - 1 ≤ 2 * (1 - x) := by
    have hb := Real.exp_bound (x := 1 - x) (by rw [abs_of_pos h1x0]; linarith [hx.1]) (n := 1)
      zero_lt_one
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, pow_one, Nat.succ_eq_add_one, Nat.factorial_one, mul_one] at hb
    rw [abs_of_nonneg hexp0, abs_of_pos h1x0] at hb; norm_num at hb; linarith
  have hq1 : ((1 - Real.cos x) / x) ^ 4 ≤ 1 := by
    simpa using pow_le_pow_left₀ (div_nonneg hcos0 hx0.le) ((div_le_one hx0).mpr hcos_le) 4
  have hq2 : ((Real.exp (1 - x) - 1) / (1 - x)) ^ 4 ≤ 16 := by
    have := pow_le_pow_left₀ (div_nonneg hexp0 h1x0.le) ((div_le_iff₀ h1x0).mpr hexp_le) 4
    linarith [show (2 : ℝ) ^ 4 = 16 by norm_num]
  rw [show ((1 - Real.cos x) ^ 2 * (Real.exp (1 - x) - 1) ^ 2) ^ 2 / (x ^ 4 * (1 - x) ^ 4) =
      ((1 - Real.cos x) / x) ^ 4 * ((Real.exp (1 - x) - 1) / (1 - x)) ^ 4 by
    field_simp [hx0.ne', h1x0.ne']]
  exact (mul_le_mul hq1 hq2 (pow_nonneg (div_nonneg hexp0 h1x0.le) 4) zero_le_one).trans_eq
    (one_mul 16)

/-- Example 3 (`Identication_HJ.tex:1138-1145`): `a(x) = (x(1-x))^4` satisfies Assumption I. -/
theorem example3_isDegenerateWeight : IsDegenerateWeight (fun x ↦ (x * (1 - x)) ^ 4) where
  continuousOn := ((continuous_id.mul (continuous_const.sub continuous_id)).pow 4).continuousOn
  pos x hx := pow_pos (mul_pos hx.1 (sub_pos.mpr hx.2)) 4
  zero_left := by simp
  zero_right := by simp

/-- Example 3 (`Identication_HJ.tex:1142-1143`): `f(x) = (x(1-x))^2 sin(π x)` belongs to
`L²_{1/a}(0,1)` for `a(x) = (x(1-x))^4`. -/
theorem example3_initial_memLp :
    MemLp (fun x ↦ (x * (1 - x)) ^ 2 * Real.sin (Real.pi * x)) 2
      (invWeightMeasure (fun x ↦ (x * (1 - x)) ^ 4)) := by
  have hcont : Continuous (fun x ↦ (x * (1 - x)) ^ 2 * Real.sin (Real.pi * x)) :=
    ((continuous_id.mul (continuous_const.sub continuous_id)).pow 2).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  refine example3_isDegenerateWeight.memLp_two_invWeight_of_div_le hcont.aestronglyMeasurable
    (C := 1) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hpos : x * (1 - x) ≠ 0 := (mul_pos hx.1 (sub_pos.mpr hx.2)).ne'
  rw [show ((x * (1 - x)) ^ 2 * Real.sin (Real.pi * x)) ^ 2 / (x * (1 - x)) ^ 4 =
      Real.sin (Real.pi * x) ^ 2 by
    rw [show ((x * (1 - x)) ^ 2 * Real.sin (Real.pi * x)) ^ 2 =
        (x * (1 - x)) ^ 4 * Real.sin (Real.pi * x) ^ 2 by ring,
      mul_div_cancel_left₀ _ (pow_ne_zero 4 hpos)]]
  exact Real.sin_sq_le_one _

private lemma norm_mul_one_sub_sq_le_one {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ‖(x * (1 - x)) ^ 2‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h01 : 0 ≤ x * (1 - x) := mul_nonneg hx.1.le (sub_nonneg.mpr hx.2.le)
  have hle1 : x * (1 - x) ≤ 1 := by nlinarith [hx.1, hx.2]
  nlinarith [pow_le_pow_left₀ h01 hle1 2]

/-- Example 3 (`Identication_HJ.tex:1144-1145`): `b(x) = (x(1-x))^2` belongs to `L^∞(0, 1)`. -/
theorem example3_hamiltonian_memLp_top :
    MemLp (fun x ↦ (x * (1 - x)) ^ 2) ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have hcont : Continuous (fun x : ℝ ↦ (x * (1 - x)) ^ 2) :=
    (continuous_id.mul (continuous_const.sub continuous_id)).pow 2
  refine memLp_top_of_bound hcont.aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact norm_mul_one_sub_sq_le_one hx

/-- Example 3 (`Identication_HJ.tex:1062, 1144-1145`): space-time Hamiltonian coefficient
`b(x, t) = (x(1-x))^2` belongs to `L^∞(Q)` on `Q = (0, 1) × (0, T)`. -/
theorem example3_hamiltonian_memLp_top_prod (T : ℝ) :
    MemLp (fun p : ℝ × ℝ ↦ (p.1 * (1 - p.1)) ^ 2) ⊤
      (volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) T)) := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦ (p.1 * (1 - p.1)) ^ 2) :=
    (continuous_fst.mul (continuous_const.sub continuous_fst)).pow 2
  refine memLp_top_of_bound hcont.aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
  exact norm_mul_one_sub_sq_le_one hp.1

end ModelsAndAdmissibleData

end Papers.arxiv_2603_09509
