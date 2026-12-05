module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Hindov, Evgeniy Lokharu, "On a class
   of sharp Sobolev type estimates with weights", arXiv:2605.25637,
   https://arxiv.org/abs/2605.25637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_25637.HardyGeneral

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz

/-!
# Optimal Hardy Constants and Sharp `k = 1` Estimate (`u(x) = -x ln x`)

This module defines the optimal Hardy constant `C(k)` for `ρ(x) = 1 / x^k`, proves its positivity
and sharpness for all `k ≥ 1`, and establishes the exact `k = 1` constant `C(1) = 1` realized by
`u(x) = -x ln x`.

## Main declarations

* `Papers.arxiv_2605_25637.hardyOptimalConstant`,
  `Papers.arxiv_2605_25637.hardyOptimalConstant_le`,
  `Papers.arxiv_2605_25637.hardyOptimalConstant_ineq`,
  `Papers.arxiv_2605_25637.hardyOptimalConstant_pos`, and
  `Papers.arxiv_2605_25637.hardyOptimalConstant_sharp`: optimal Hardy constant `C(k)` for
  `ρ(x) = 1 / x^k`, upper bound `√2 / (k - 1)!`, inequality, positivity, and sharpness.
* `Papers.arxiv_2605_25637.hardyMinimizer`, `hardyMinimizer_inH1k0`,
  `hardyMinimizer_weighted_integral`, and `hardyMinimizer_energy`: `u(x) = -x ln x ∈ H^1_0(0, 1)`
  satisfying `∫_0^1 |u(x)| / x dx = 1` and `∫_0^1 (u'(x))^2 dx = 1`.
* `Papers.arxiv_2605_25637.hardy_inequality_k1` and
  `Papers.arxiv_2605_25637.example4_hardy_k1`: sharp `k = 1` Hardy inequality `C(1) = 1`,
  saturated by `hardyMinimizer`.

## Source correspondence

* `Final_arxiv_valid.tex` (`arXiv:2605.25637`):
  - Section 1, Example 4 (lines 243–248), optimal Hardy constants `C(k)`, sharpness of the general
    bound, and sharp `k = 1` constant `C(1) = 1` attained by `u(x) = -x ln x`.

## Formalization Notes

* Line 247 of `Final_arxiv_valid.tex` contains a minor typographical slip writing `C(k) = 1` when
  specializing to `k = 1`, meaning `C(1) = 1`.
-/

@[expose] public section

namespace Papers.arxiv_2605_25637

open MeasureTheory Set Filter Topology
open scoped ContDiff Topology

local instance instIsFiniteMeasureIooHardy :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := by
  exact ⟨by simp⟩

private lemma zero_le_one_he : (0 : ℝ) ≤ 1 := zero_le_one

private lemma zero_mem_uIcc_he : (0 : ℝ) ∈ uIcc (0 : ℝ) 1 := by
  rw [uIcc_of_le zero_le_one_he]
  exact left_mem_Icc.mpr zero_le_one_he

private lemma mem_uIcc_he {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : x ∈ uIcc (0 : ℝ) 1 := by
  rw [uIcc_of_le zero_le_one_he]
  exact hx

/-! ### Optimal Hardy constant `C(k)` for `k ≥ 1` -/

/-- Optimal Hardy-type constant `C(k)` in
`∫_0^1 |u(x)| / x^k dx ≤ C(k) (∫_0^1 (u^{(k)}(x))^2 dx)^{1/2}` for `u ∈ H^k_0(0, 1)`. -/
noncomputable def hardyOptimalConstant (k : ℕ) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ ∀ u : ℝ → ℝ, InH1k0 k u →
    ∫ x in (0 : ℝ)..1, |u x| / x ^ k ≤
      C * Real.sqrt (∫ x in (0 : ℝ)..1, (iteratedDerivWithin k u (Icc (0 : ℝ) 1) x) ^ 2)}

private lemma hardyConstantSet_nonempty {k : ℕ} (_hk : 1 ≤ k) :
    (Real.sqrt 2 / ((k - 1).factorial : ℝ)) ∈
      {C : ℝ | 0 ≤ C ∧ ∀ u : ℝ → ℝ, InH1k0 k u →
        ∫ x in (0 : ℝ)..1, |u x| / x ^ k ≤
          C * Real.sqrt (∫ x in (0 : ℝ)..1, (iteratedDerivWithin k u (Icc (0 : ℝ) 1) x) ^ 2)} :=
  ⟨by positivity, fun _ hu => hardy_inequality_general hu⟩

private lemma hardyConstantSet_bddBelow (k : ℕ) :
    BddBelow {C : ℝ | 0 ≤ C ∧ ∀ u : ℝ → ℝ, InH1k0 k u →
      ∫ x in (0 : ℝ)..1, |u x| / x ^ k ≤
        C * Real.sqrt (∫ x in (0 : ℝ)..1, (iteratedDerivWithin k u (Icc (0 : ℝ) 1) x) ^ 2)} :=
  ⟨0, fun _ hC => hC.1⟩

/-- Upper bound `hardyOptimalConstant k ≤ √2 / (k - 1)!` for all `k ≥ 1`. -/
theorem hardyOptimalConstant_le {k : ℕ} (hk : 1 ≤ k) :
    hardyOptimalConstant k ≤ Real.sqrt 2 / ((k - 1).factorial : ℝ) :=
  csInf_le (hardyConstantSet_bddBelow k) (hardyConstantSet_nonempty hk)

/-- The sharp Hardy inequality holds with `C = hardyOptimalConstant k` for all `u ∈ H^k_0(0, 1)`. -/
theorem hardyOptimalConstant_ineq {k : ℕ} (hk : 1 ≤ k) {u : ℝ → ℝ} (hu : InH1k0 k u) :
    ∫ x in (0 : ℝ)..1, |u x| / x ^ k ≤
      hardyOptimalConstant k *
        Real.sqrt (∫ x in (0 : ℝ)..1, (iteratedDerivWithin k u (Icc (0 : ℝ) 1) x) ^ 2) := by
  let L := ∫ x in (0 : ℝ)..1, |u x| / x ^ k
  let E := Real.sqrt (∫ x in (0 : ℝ)..1, (iteratedDerivWithin k u (Icc (0 : ℝ) 1) x) ^ 2)
  change L ≤ hardyOptimalConstant k * E
  by_cases hE0 : E = 0
  · have hbd := hardy_inequality_general hu
    have hL_le0 : L ≤ 0 := by
      calc
        L ≤ (Real.sqrt 2 / ((k - 1).factorial : ℝ)) * E := hbd
        _ = 0 := by rw [hE0, mul_zero]
    rw [hE0, mul_zero]
    exact hL_le0
  · have hE_pos : 0 < E := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hE0)
    have h_div_le : L / E ≤ hardyOptimalConstant k := by
      refine le_csInf ⟨_, hardyConstantSet_nonempty hk⟩ fun C hC => ?_
      exact (div_le_iff₀ hE_pos).mpr (hC.2 u hu)
    exact (div_le_iff₀ hE_pos).mp h_div_le

private lemma ex1Eigenfunction_hardy_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < ∫ x in (0 : ℝ)..1, |ex1Eigenfunction k x| / x ^ k := by
  obtain ⟨heig, hv_pos, _, _, _⟩ := example1_constant_weight hk
  have h_int := hardy_weight_integrableOn heig.bvp.inH1k0
  have h_pos_ioo : 0 < ∫ x in Ioo (0 : ℝ) 1, |ex1Eigenfunction k x| / x ^ k := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ h_int).mpr ?_
    · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
      filter_upwards with x hx
      exact div_nonneg (abs_nonneg _) (pow_nonneg hx.1.le k)
    · have hsup : Function.support (fun x => |ex1Eigenfunction k x| / x ^ k) ∩ Ioo (0 : ℝ) 1 =
          Ioo (0 : ℝ) 1 := by
        ext x
        refine ⟨fun h => h.2, fun hx => ⟨?_, hx⟩⟩
        simp only [Function.mem_support]
        exact ne_of_gt (div_pos (abs_pos.mpr (hv_pos x hx).ne') (pow_pos hx.1 k))
      rw [hsup, Real.volume_Ioo]
      norm_num
  simpa only [intervalIntegral.integral_of_le zero_le_one_he, integral_Ioc_eq_integral_Ioo]
    using h_pos_ioo

/-- Positivity `0 < hardyOptimalConstant k` for all `k ≥ 1`, witnessed by `ex1Eigenfunction k`. -/
theorem hardyOptimalConstant_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < hardyOptimalConstant k := by
  obtain ⟨heig, _, _, _, _⟩ := example1_constant_weight hk
  let v := ex1Eigenfunction k
  have hv_in : InH1k0 k v := heig.bvp.inH1k0
  have hv_energy : 0 < Real.sqrt
      (∫ x in (0 : ℝ)..1, (iteratedDerivWithin k v (Icc (0 : ℝ) 1) x) ^ 2) := by
    rw [integral_iteratedDeriv_sq_of_eigenpair heig]
    refine Real.sqrt_pos.mpr ?_
    rw [show ex1Eigenvalue k =
      (((2 * k).factorial : ℝ) * ((2 * k + 1).factorial : ℝ)) / ((k.factorial : ℝ) ^ 2) from rfl]
    positivity
  have hlb : (∫ x in (0 : ℝ)..1, |v x| / x ^ k) /
      Real.sqrt (∫ x in (0 : ℝ)..1, (iteratedDerivWithin k v (Icc (0 : ℝ) 1) x) ^ 2) ≤
      hardyOptimalConstant k := by
    refine le_csInf ⟨_, hardyConstantSet_nonempty hk⟩ fun C hC => ?_
    exact (div_le_iff₀ hv_energy).mpr (hC.2 v hv_in)
  exact lt_of_lt_of_le (div_pos (ex1Eigenfunction_hardy_pos hk) hv_energy) hlb

/-- Sharpness of `hardyOptimalConstant k`: no strictly smaller constant works for all
`u ∈ H^k_0(0, 1)`. -/
theorem hardyOptimalConstant_sharp {k : ℕ} (hk : 1 ≤ k) {C : ℝ}
    (hC : C < hardyOptimalConstant k) :
    ∃ u : ℝ → ℝ, InH1k0 k u ∧
      C * Real.sqrt (∫ x in (0 : ℝ)..1, (iteratedDerivWithin k u (Icc (0 : ℝ) 1) x) ^ 2) <
        ∫ x in (0 : ℝ)..1, |u x| / x ^ k := by
  by_cases hC0 : C < 0
  · obtain ⟨heig, _, _, _, _⟩ := example1_constant_weight hk
    refine ⟨ex1Eigenfunction k, heig.bvp.inH1k0, ?_⟩
    have hnn_rhs : C * Real.sqrt (∫ x in (0 : ℝ)..1,
        (iteratedDerivWithin k (ex1Eigenfunction k) (Icc (0 : ℝ) 1) x) ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hC0.le (Real.sqrt_nonneg _)
    exact hnn_rhs.trans_lt (ex1Eigenfunction_hardy_pos hk)
  · have hC_nn : 0 ≤ C := not_lt.mp hC0
    have hnot : ¬ (0 ≤ C ∧ ∀ u : ℝ → ℝ, InH1k0 k u →
        ∫ x in (0 : ℝ)..1, |u x| / x ^ k ≤
          C * Real.sqrt (∫ x in (0 : ℝ)..1, (iteratedDerivWithin k u (Icc (0 : ℝ) 1) x) ^ 2)) :=
      notMem_of_lt_csInf hC (hardyConstantSet_bddBelow k)
    push Not at hnot
    exact hnot hC_nn

/-! ### Sharp `k = 1` Hardy estimate and minimizer `u(x) = -x ln x` -/

/-- Extremizer `u(x) = -x ln x` for the sharp `k = 1` Hardy inequality with weight `1 / x`. -/
noncomputable def hardyMinimizer (x : ℝ) : ℝ := -x * Real.log x

private lemma hardyMinimizer_eq_negMulLog : hardyMinimizer = Real.negMulLog := by
  ext x
  simp [hardyMinimizer, Real.negMulLog_def]

private lemma hardyMinimizer_iteratedDerivWithin_ae :
    iteratedDerivWithin 1 hardyMinimizer (Icc (0 : ℝ) 1)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x => -Real.log x - 1 := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards with x hx
  rw [iteratedDerivWithin_Icc_eq_iteratedDeriv hx, iteratedDeriv_one, hardyMinimizer_eq_negMulLog]
  exact (Real.hasDerivAt_negMulLog hx.1.ne').deriv

/-- `hardyMinimizer x = -x ln x` belongs to `H^1_0(0, 1)`. -/
theorem hardyMinimizer_inH1k0 : InH1k0 1 hardyMinimizer where
  hk := le_rfl
  memLp_top := by
    have hmem : MemLp (fun x : ℝ => -Real.log x - 1) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
      memLp_neg_log_zero_one.sub (memLp_const 1)
    exact hmem.ae_eq hardyMinimizer_iteratedDerivWithin_ae.symm
  integral_iteratedDeriv j hj x hx := by
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    rw [iteratedDerivWithin_zero, zero_add]
    have hae : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) x →
        iteratedDerivWithin 1 hardyMinimizer (Icc (0 : ℝ) 1) t = -Real.log t - 1 := by
      have hae' := (ae_restrict_iff' measurableSet_Ioo).mp hardyMinimizer_iteratedDerivWithin_ae
      filter_upwards [hae', volume.ae_ne 0, volume.ae_ne 1] with t ht ht0 ht1 hmem
      rw [uIoc_of_le hx.1] at hmem
      exact ht ⟨lt_of_le_of_ne hmem.1.le ht0.symm, lt_of_le_of_ne (hmem.2.trans hx.2) ht1⟩
    have hint_log : IntervalIntegrable Real.log volume 0 x := by
      have hi1 : IntervalIntegrable Real.log volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one_he]
        exact ((memLp_neg_log_zero_one.integrable (by norm_num)).neg).congr
          (Filter.Eventually.of_forall fun t => by simp)
      exact hi1.mono_set (uIcc_subset_uIcc zero_mem_uIcc_he (mem_uIcc_he hx))
    have hneg : IntervalIntegrable (fun t => -Real.log t) volume 0 x := hint_log.neg
    rw [intervalIntegral.integral_congr_ae hae,
      intervalIntegral.integral_sub hneg intervalIntegrable_const,
      intervalIntegral.integral_neg, integral_log_from_zero, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_one]
    dsimp only [hardyMinimizer]
    ring
  right_zero j hj := by
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    simp [iteratedDerivWithin_zero, hardyMinimizer]

/-- Weighted `L¹` integral of `hardyMinimizer`: `∫_0^1 |-x ln x| / x dx = 1`. -/
theorem hardyMinimizer_weighted_integral :
    ∫ x in (0 : ℝ)..1, |hardyMinimizer x| / x ^ 1 = 1 := by
  have hae : ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) 1 →
      |hardyMinimizer x| / x ^ 1 = -Real.log x := by
    filter_upwards [volume.ae_ne 0] with x hx0 hmem
    rw [uIoc_of_le zero_le_one_he] at hmem
    have hpos : 0 < x := lt_of_le_of_ne hmem.1.le hx0.symm
    have hnn : 0 ≤ hardyMinimizer x := by
      rw [hardyMinimizer_eq_negMulLog]
      exact Real.negMulLog_nonneg hpos.le hmem.2
    rw [pow_one, abs_of_nonneg hnn]
    dsimp only [hardyMinimizer]
    field_simp [hpos.ne']
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_neg,
    integral_log_from_zero, Real.log_one, mul_zero, zero_sub, neg_neg]

/-- `L²` energy of `hardyMinimizer`: `∫_0^1 (hardyMinimizer' x)^2 dx = 1`. -/
theorem hardyMinimizer_energy :
    ∫ x in (0 : ℝ)..1,
      (iteratedDerivWithin 1 hardyMinimizer (Icc (0 : ℝ) 1) x) ^ 2 = 1 := by
  have hae : ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) 1 →
      (iteratedDerivWithin 1 hardyMinimizer (Icc (0 : ℝ) 1) x) ^ 2 = (-Real.log x - 1) ^ 2 := by
    have hae' := (ae_restrict_iff' measurableSet_Ioo).mp hardyMinimizer_iteratedDerivWithin_ae
    filter_upwards [hae', volume.ae_ne 1] with x hx hx1 hmem
    rw [uIoc_of_le zero_le_one_he] at hmem
    exact congrArg (· ^ 2) (hx ⟨hmem.1, lt_of_le_of_ne hmem.2 hx1⟩)
  rw [intervalIntegral.integral_congr_ae hae, integral_neg_log_sub_one_sq_zero_one]

private lemma countable_isolated_zeros {u u' : ℝ → ℝ} :
    {x ∈ Ioo (0 : ℝ) 1 | u x = 0 ∧ u' x ≠ 0 ∧ HasDerivAt u (u' x) x}.Countable := by
  let S := {x ∈ Ioo (0 : ℝ) 1 | u x = 0 ∧ u' x ≠ 0 ∧ HasDerivAt u (u' x) x}
  have h_open_nbhd : ∀ x ∈ S, ∃ p q : ℚ,
      (p : ℝ) < x ∧ x < (q : ℝ) ∧ ∀ y ∈ Ioo (p : ℝ) q, y ≠ x → u y ≠ 0 := by
    intro x hx
    obtain ⟨_, hux, hu'x, hdu⟩ := hx
    have hslope := hasDerivAt_iff_tendsto_slope.mp hdu
    have hball : Metric.ball (u' x) (|u' x|) ∈ 𝓝 (u' x) :=
      Metric.ball_mem_nhds _ (abs_pos.mpr hu'x)
    obtain ⟨r, hr_pos, hr⟩ :=
      Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hslope.eventually hball))
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (sub_lt_self x hr_pos)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right x hr_pos)
    refine ⟨p, q, hp2, hq1, fun y hy hyx => ?_⟩
    have hdist : dist y x < r := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [hy.1, hy.2, hp1, hq2]
    have hmem_s := hr hdist hyx
    rw [slope_def_field, hux, sub_zero, Real.dist_eq] at hmem_s
    intro huy
    rw [huy, zero_div, zero_sub, abs_neg] at hmem_s
    exact lt_irrefl _ hmem_s
  choose fp fq hfp using h_open_nbhd
  let φ : S → ℚ × ℚ := fun x => (fp x.1 x.2, fq x.1 x.2)
  have hinj : Function.Injective φ := by
    rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ h_eq
    have hp_eq : fp x₁ hx₁ = fp x₂ hx₂ := congrArg Prod.fst h_eq
    have hq_eq : fq x₁ hx₁ = fq x₂ hx₂ := congrArg Prod.snd h_eq
    have hx₂_in : x₂ ∈ Ioo ((fp x₁ hx₁ : ℝ)) (fq x₁ hx₁) := by
      rw [hp_eq, hq_eq]
      exact ⟨(hfp x₂ hx₂).1, (hfp x₂ hx₂).2.1⟩
    by_contra hne
    have hx_ne : x₂ ≠ x₁ := fun h => hne (Subtype.ext h.symm)
    exact (hfp x₁ hx₁).2.2 x₂ hx₂_in hx_ne hx₂.2.1
  exact Set.countable_coe_iff.mp hinj.countable

private lemma ae_hasDerivAt_abs_of_inH1k0 {u : ℝ → ℝ} (hu : InH1k0 1 u) :
    ∀ᵐ x ∂volume, x ∈ Ioo (0 : ℝ) 1 →
      HasDerivAt (fun t => |u t|)
        (Real.sign (u x) * iteratedDerivWithin 1 u (Icc (0 : ℝ) 1) x) x := by
  let u' := iteratedDerivWithin 1 u (Icc (0 : ℝ) 1)
  have hS0 : volume {x ∈ Ioo (0 : ℝ) 1 | u x = 0 ∧ u' x ≠ 0 ∧ HasDerivAt u (u' x) x} = 0 :=
    countable_isolated_zeros.measure_zero volume
  have hae_notS : ∀ᵐ x ∂volume,
      x ∉ {x ∈ Ioo (0 : ℝ) 1 | u x = 0 ∧ u' x ≠ 0 ∧ HasDerivAt u (u' x) x} := by
    rw [ae_iff]
    convert hS0 using 2
    ext a
    dsimp
    tauto
  have hae_du := hu.ae_hasDerivAt_iteratedDeriv (j := 0) zero_lt_one
  filter_upwards [hae_du, hae_notS] with x hdx hnotS hx_oo
  have hx_uoc : x ∈ uIoc (0 : ℝ) 1 := by
    rw [uIoc_of_le zero_le_one_he]
    exact ⟨hx_oo.1, hx_oo.2.le⟩
  have hdu : HasDerivAt u (u' x) x := by
    simpa only [iteratedDerivWithin_zero, zero_add] using hdx hx_uoc
  rcases lt_trichotomy (u x) 0 with hneg | hzero | hpos
  · have hev : (fun t => |u t|) =ᶠ[𝓝 x] fun t => -u t := by
      have hlt : ∀ᶠ t in 𝓝 x, u t < 0 := hdu.continuousAt.tendsto.eventually (Iio_mem_nhds hneg)
      filter_upwards [hlt] with t ht
      exact abs_of_neg ht
    rw [Real.sign_of_neg hneg, neg_one_mul]
    exact hdu.neg.congr_of_eventuallyEq hev
  · have hu'0 : u' x = 0 := by
      by_contra hne
      exact hnotS ⟨hx_oo, hzero, hne, hdu⟩
    rw [hzero, Real.sign_zero, zero_mul]
    rw [hu'0] at hdu
    rw [hasDerivAt_iff_isLittleO_nhds_zero] at hdu ⊢
    rw [Asymptotics.isLittleO_iff] at hdu ⊢
    intro c hc
    filter_upwards [hdu hc] with h hh
    simpa only [hzero, abs_zero, sub_zero, zero_add, smul_eq_mul, mul_zero,
      Real.norm_eq_abs, abs_abs] using hh
  · have hev : (fun t => |u t|) =ᶠ[𝓝 x] u := by
      have hlt : ∀ᶠ t in 𝓝 x, 0 < u t := hdu.continuousAt.tendsto.eventually (Ioi_mem_nhds hpos)
      filter_upwards [hlt] with t ht
      exact abs_of_pos ht
    rw [Real.sign_of_pos hpos, one_mul]
    exact hdu.congr_of_eventuallyEq hev

/-- Sharp `k = 1` Hardy inequality on `H^1_0(0, 1)`:
`∫_0^1 |u(x)| / x dx ≤ (∫_0^1 (u'(x))^2 dx)^{1/2}`. -/
theorem hardy_inequality_k1 {u : ℝ → ℝ} (hu : InH1k0 1 u) :
    ∫ x in (0 : ℝ)..1, |u x| / x ^ 1 ≤
      Real.sqrt (∫ x in (0 : ℝ)..1, (iteratedDerivWithin 1 u (Icc (0 : ℝ) 1) x) ^ 2) := by
  let u' := iteratedDerivWithin 1 u (Icc (0 : ℝ) 1)
  let E := Real.sqrt (∫ x in (0 : ℝ)..1, u' x ^ 2)
  let eps : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  have heps_pos : ∀ n, 0 < eps n := fun n => by dsimp [eps]; positivity
  have heps_lt1 : ∀ n, eps n < 1 := fun n => by
    dsimp [eps]
    rw [div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hac_abs : AbsolutelyContinuousOnInterval (fun x => |u x|) 0 1 := by
    have hac_u := hu.absolutelyContinuousOnInterval_iteratedDeriv (j := 0) zero_lt_one
    simp only [iteratedDerivWithin_zero] at hac_u
    have h_abs_lip : LipschitzWith 1 (abs : ℝ → ℝ) :=
      lipschitzWith_iff_dist_le_mul.mpr fun x y => by
        simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y
    exact h_abs_lip.comp_absolutelyContinuousOnInterval hac_u
  have hae_abs := ae_hasDerivAt_abs_of_inH1k0 hu
  let g : ℝ → ℝ := fun x => -Real.log x - 1
  have hm_sign_top : AEStronglyMeasurable (fun x => Real.sign (u x) * u' x)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hu_cont : ContinuousOn u (Ioo (0 : ℝ) 1) := by
      have hc := hu.continuousOn_iteratedDeriv zero_lt_one
      simp only [iteratedDerivWithin_zero] at hc
      exact hc.mono Ioo_subset_Icc_self
    have hm_sign : Measurable Real.sign := by
      have heq : Real.sign = fun r : ℝ => if r < 0 then (-1 : ℝ) else if 0 < r then 1 else 0 := by
        ext r; rfl
      rw [heq]
      exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
        (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
          measurable_const)
    exact ((hm_sign.comp_aemeasurable
      (hu_cont.aestronglyMeasurable measurableSet_Ioo).aemeasurable).aestronglyMeasurable).mul
      hu.memLp_top.aestronglyMeasurable
  have hs_mem : MemLp (fun x => Real.sign (u x) * u' x) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine hu.memLp_top.mono hm_sign_top ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    have hs1 : |Real.sign (u x)| ≤ 1 := by
      rcases Real.sign_apply_eq (u x) with h | h | h <;> rw [h] <;> norm_num
    exact mul_le_of_le_one_left (abs_nonneg _) hs1
  have hg_mem : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    memLp_neg_log_zero_one.sub (memLp_const 1)
  have hint_sign_sq : IntervalIntegrable (fun x => (Real.sign (u x) * u' x) ^ 2) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one_he]
    exact (memLp_two_iff_integrable_sq hm_sign_top).mp hs_mem
  have hint_fg : IntervalIntegrable (fun x => (Real.sign (u x) * u' x) * g x) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one_he]
    exact hs_mem.integrable_mul hg_mem
  have hint_abs_fg :
      IntervalIntegrable (fun x => |Real.sign (u x) * u' x| * |g x|) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one_he]
    exact hs_mem.abs.integrable_mul hg_mem.abs
  have h_eps_bound : ∀ n,
      ∫ x in (eps n)..1, |u x| / x ^ 1 ≤
        E * (Real.sqrt (eps n) * |g (eps n)|) + E := fun n => by
    let e := eps n
    have he0 : 0 < e := heps_pos n
    have he1 : e ≤ 1 := (heps_lt1 n).le
    have hac_v : AbsolutelyContinuousOnInterval (fun x => |u x|) e 1 :=
      hac_abs.mono (uIcc_subset_uIcc (mem_uIcc_he ⟨he0.le, he1⟩)
        (mem_uIcc_he (right_mem_Icc.mpr zero_le_one_he)))
    have hac_g : AbsolutelyContinuousOnInterval g e 1 := by
      have hg_cd : ContDiffOn ℝ 1 g (uIcc e 1) := by
        rw [uIcc_of_le he1]
        have hlog_cd : ContDiffOn ℝ 1 Real.log (Icc e 1) :=
          ContDiffOn.log contDiffOn_id fun x hx => (he0.trans_le hx.1).ne'
        exact hlog_cd.neg.sub contDiffOn_const
      exact hg_cd.absolutelyContinuousOnInterval
    have hdv : ∀ᵐ x ∂volume, x ∈ uIoc e 1 →
        HasDerivAt (fun t => |u t|) (Real.sign (u x) * u' x) x := by
      filter_upwards [hae_abs, volume.ae_ne 1] with x hx hx1 hmem
      rw [uIoc_of_le he1] at hmem
      exact hx ⟨lt_trans he0 hmem.1, lt_of_le_of_ne hmem.2 hx1⟩
    have hdg : ∀ᵐ x ∂volume, x ∈ uIoc e 1 → HasDerivAt g (-x⁻¹) x := by
      refine Filter.Eventually.of_forall fun x hmem => ?_
      rw [uIoc_of_le he1] at hmem
      exact (Real.hasDerivAt_log (lt_trans he0 hmem.1).ne').neg.sub_const 1
    have hibp := hac_v.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hac_g hdv hdg
    have hu1 : u 1 = 0 := by
      simpa only [iteratedDerivWithin_zero] using hu.right_zero 0 zero_lt_one
    have hlhs_eq : ∫ x in e..1, |u x| * (-x⁻¹) = -(∫ x in e..1, |u x| / x ^ 1) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [pow_one, div_eq_mul_inv]
      ring
    have h_eq : ∫ x in e..1, |u x| / x ^ 1 =
        |u e| * g e + ∫ x in e..1, (Real.sign (u x) * u' x) * g x := by
      rw [hu1, abs_zero, zero_mul, zero_sub, hlhs_eq] at hibp
      linarith
    have h_sub_interval : uIcc e 1 ⊆ uIcc (0 : ℝ) 1 :=
      uIcc_subset_uIcc (mem_uIcc_he ⟨he0.le, he1⟩) (mem_uIcc_he (right_mem_Icc.mpr zero_le_one_he))
    have h1 : ∫ x in e..1, (Real.sign (u x) * u' x) * g x ≤
        ∫ x in e..1, |Real.sign (u x) * u' x| * |g x| := by
      refine intervalIntegral.integral_mono_on he1 (hint_fg.mono_set h_sub_interval)
        (hint_abs_fg.mono_set h_sub_interval) fun x _ => ?_
      simpa only [abs_mul] using le_abs_self ((Real.sign (u x) * u' x) * g x)
    have h2 : ∫ x in e..1, |Real.sign (u x) * u' x| * |g x| ≤
        ∫ x in (0 : ℝ)..1, |Real.sign (u x) * u' x| * |g x| :=
      intervalIntegral.integral_mono_interval he0.le he1 le_rfl
        (Filter.Eventually.of_forall fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
        hint_abs_fg
    have h3 := l2_cauchy_schwarz_unit hint_sign_sq intervalIntegrable_neg_log_sub_one_sq_zero_one
      hint_abs_fg
    have h4 : ∫ x in (0 : ℝ)..1, (Real.sign (u x) * u' x) ^ 2 ≤ ∫ x in (0 : ℝ)..1, u' x ^ 2 := by
      refine intervalIntegral.integral_mono_on zero_le_one_he hint_sign_sq
        hu.intervalIntegrable_top_sq fun x _ => ?_
      have hs1 : |Real.sign (u x)| ≤ 1 := by
        rcases Real.sign_apply_eq (u x) with h | h | h <;> rw [h] <;> norm_num
      have hs_sq : (Real.sign (u x)) ^ 2 ≤ 1 := by
        simpa only [sq_abs, one_pow] using
          sq_le_sq' (by linarith [abs_nonneg (Real.sign (u x))]) hs1
      calc
        (Real.sign (u x) * u' x) ^ 2 = (Real.sign (u x)) ^ 2 * u' x ^ 2 := by ring
        _ ≤ 1 * u' x ^ 2 := mul_le_mul_of_nonneg_right hs_sq (sq_nonneg _)
        _ = u' x ^ 2 := one_mul _
    have h5 : Real.sqrt (∫ x in (0 : ℝ)..1, (Real.sign (u x) * u' x) ^ 2) *
        Real.sqrt (∫ x in (0 : ℝ)..1, g x ^ 2) ≤ E := by
      rw [show (fun x => g x ^ 2) = fun x => (-Real.log x - 1) ^ 2 from rfl,
        integral_neg_log_sub_one_sq_zero_one, Real.sqrt_one, mul_one]
      exact Real.sqrt_le_sqrt h4
    have hu_e : |u e| ≤ Real.sqrt e * E := by
      have hue : u e = ∫ t in (0 : ℝ)..e, u' t := by
        simpa only [iteratedDerivWithin_zero, zero_add] using
          hu.integral_iteratedDeriv 0 zero_lt_one e ⟨he0.le, he1⟩
      have hsq_e := hu.intervalIntegrable_top_sq.mono_set
        (uIcc_subset_uIcc zero_mem_uIcc_he (mem_uIcc_he ⟨he0.le, he1⟩))
      have hcs_e := TauCeti.integral_le_sqrt_mul_sqrt_integral_sq
        (g := fun t => |u' t|) he0.le (by simpa only [sq_abs] using hsq_e)
      have hmono : ∫ t in (0 : ℝ)..e, u' t ^ 2 ≤ ∫ t in (0 : ℝ)..1, u' t ^ 2 :=
        intervalIntegral.integral_mono_interval le_rfl he0.le he1
          (Filter.Eventually.of_forall fun _ => sq_nonneg _) hu.intervalIntegrable_top_sq
      rw [sub_zero] at hcs_e
      simp only [sq_abs] at hcs_e
      calc
        |u e| = |∫ t in (0 : ℝ)..e, u' t| := by rw [hue]
        _ ≤ ∫ t in (0 : ℝ)..e, |u' t| := intervalIntegral.abs_integral_le_integral_abs he0.le
        _ ≤ Real.sqrt e * Real.sqrt (∫ t in (0 : ℝ)..e, u' t ^ 2) := hcs_e
        _ ≤ Real.sqrt e * E :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmono) (Real.sqrt_nonneg _)
    have hbd_e : |u e| * g e ≤ E * (Real.sqrt e * |g e|) := by
      calc
        |u e| * g e ≤ |u e| * |g e| := mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)
        _ ≤ (Real.sqrt e * E) * |g e| := mul_le_mul_of_nonneg_right hu_e (abs_nonneg _)
        _ = E * (Real.sqrt e * |g e|) := by ring
    linarith [h_eq, h1, h2, h3, h5, hbd_e]
  have h_rhs_lim :
      Tendsto (fun n => E * (Real.sqrt (eps n) * |g (eps n)|) + E) atTop (𝓝 E) := by
    have h_gt0 : Tendsto (fun x : ℝ => Real.sqrt x * |g x|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => Real.log x * x ^ (1 / 2 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 1 / 2)
      have h2 : Tendsto (fun x : ℝ => Real.sqrt x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa only [Real.sqrt_zero] using
          (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
      have h3 : Tendsto (fun x : ℝ => -(Real.log x * x ^ (1 / 2 : ℝ)) - Real.sqrt x)
          (𝓝[>] (0 : ℝ)) (𝓝 (-0 - 0)) := h1.neg.sub h2
      rw [neg_zero, sub_zero] at h3
      have h4 : Tendsto (fun x : ℝ => |-(Real.log x * x ^ (1 / 2 : ℝ)) - Real.sqrt x|)
          (𝓝[>] (0 : ℝ)) (𝓝 |0|) := h3.abs
      rw [abs_zero] at h4
      refine h4.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      change x ∈ Ioi (0 : ℝ) at hx
      rw [← Real.sqrt_eq_rpow]
      dsimp only [g]
      have hid : -(Real.log x * Real.sqrt x) - Real.sqrt x = Real.sqrt x * (-Real.log x - 1) := by
        ring
      rw [hid, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have heps_gt0 : Tendsto eps atTop (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp
            (tendsto_add_atTop_nat 1)).congr fun n => ?_
        dsimp only [eps, Function.comp_def]
        push_cast
        ring
      · exact Filter.Eventually.of_forall fun n => heps_pos n
    have hlim0 : Tendsto (fun n => Real.sqrt (eps n) * |g (eps n)|) atTop (𝓝 0) :=
      h_gt0.comp heps_gt0
    simpa only [mul_zero, zero_add] using (hlim0.const_mul E).add_const E
  exact le_of_tendsto_of_tendsto (tendsto_hardy_truncated_integral hu) h_rhs_lim
    (Filter.Eventually.of_forall h_eps_bound)

/-- Sharp `k = 1` Hardy estimate with weight `ρ(x) = 1 / x`: the optimal constant is
`C(1) = 1`, `∫_0^1 |u(x)| / x dx ≤ (∫_0^1 (u'(x))^2 dx)^{1/2}` for all `u ∈ H^1_0(0, 1)`, and
`hardyMinimizer x = -x ln x` belongs to `H^1_0(0, 1)` and attains equality with both sides equal
to `1`. -/
theorem example4_hardy_k1 :
    hardyOptimalConstant 1 = 1 ∧
      InH1k0 1 hardyMinimizer ∧
      (∫ x in (0 : ℝ)..1, |hardyMinimizer x| / x ^ 1 = 1) ∧
      (∫ x in (0 : ℝ)..1, (iteratedDerivWithin 1 hardyMinimizer (Icc (0 : ℝ) 1) x) ^ 2 = 1) ∧
      (∀ u : ℝ → ℝ, InH1k0 1 u →
        ∫ x in (0 : ℝ)..1, |u x| / x ^ 1 ≤
          Real.sqrt (∫ x in (0 : ℝ)..1, (iteratedDerivWithin 1 u (Icc (0 : ℝ) 1) x) ^ 2)) := by
  refine ⟨?_, hardyMinimizer_inH1k0, hardyMinimizer_weighted_integral, hardyMinimizer_energy,
    fun _ hu => hardy_inequality_k1 hu⟩
  refine le_antisymm ?_ ?_
  · refine csInf_le (hardyConstantSet_bddBelow 1) ⟨zero_le_one, fun _ hu => ?_⟩
    simpa only [one_mul] using hardy_inequality_k1 hu
  · refine le_csInf ⟨_, hardyConstantSet_nonempty le_rfl⟩ fun C hC => ?_
    have hm := hC.2 hardyMinimizer hardyMinimizer_inH1k0
    rw [hardyMinimizer_weighted_integral, hardyMinimizer_energy, Real.sqrt_one, mul_one] at hm
    exact hm

end Papers.arxiv_2605_25637
