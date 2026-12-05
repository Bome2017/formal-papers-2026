module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satya N. Majumdar, Sanjib Sabhapandit,
   Gregory Schehr, "Emergence of Correlations Between Records and Maximum in Random Time
   Series", arXiv:2610.23217 (v1), https://arxiv.org/abs/2610.23217. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_23217.Defs
public import Papers.arxiv_2610_23217.ContinuousIID
public import Papers.arxiv_2610_23217.DryDayModel

import Papers.arxiv_2610_23217.DryDayDoubleGF
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.RingTheory.Binomial

/-!
# Wet-Day Density Marginals, Generating Functions, and Logarithmic Record Growth

This module formalizes the basic wet-day density measure properties, marginal distributions and
generating functions of `M_n` and `K_n` in the dry-day model (`0 ≤ q < 1`), and logarithmic
growth `E[K_n] / ln n → 1` for both continuous i.i.d. (`q = 0`) and dry-day (`0 ≤ q < 1`)
time series in Majumdar, Sabhapandit, and Schehr (`arXiv:2610.23217v1`, `Draft_prl_sub.tex`).

## Main declarations

- `Papers.«arxiv-2610.23217».isProbabilityMeasure_wetDensityMeasure`,
  `Papers.«arxiv-2610.23217».wetDensityMeasure_Iic_zero`,
  `Papers.«arxiv-2610.23217».nullSingletonClass_wetDensityMeasure`,
  `Papers.«arxiv-2610.23217».wetDensityMeasure_real_Ioc_zero`,
  `Papers.«arxiv-2610.23217».wetCdf_nonneg_of_pdf`,
  `Papers.«arxiv-2610.23217».wetCdf_le_one_of_pdf`: probability-measure, atomless, and CDF bounds
  for `wetDensityMeasure f`.
- `Papers.«arxiv-2610.23217».tendsto_integral_recordCount_div_log`: logarithmic growth
  `E[K_n] / ln n → 1` for continuous i.i.d. series.
- `Papers.«arxiv-2610.23217».probReal_prefixMax_le_mixedCdf`,
  `Papers.«arxiv-2610.23217».hasSum_prefixMax_le_mixedCdf_gf`: marginal CDF `P(M_n ≤ M) = g(M)^n`
  and its generating function `(1 - v g(M))⁻¹`.
- `Papers.«arxiv-2610.23217».hasSum_wetRecordCount_gf`,
  `Papers.«arxiv-2610.23217».integral_wetRecordCount_eq`,
  `Papers.«arxiv-2610.23217».tendsto_integral_wetRecordCount_div_log`: marginal generating function
  `(1 - q v)^{u - 1} / (1 - v)^u`, exact binomial harmonic formula for `E[K_n]`, and logarithmic
  growth `E[K_n] / ln n → 1` for `0 ≤ q < 1`.

## Source correspondence

- `Draft_prl_sub.tex`, Introduction & Results (lines 101–113) and Dry-day model (lines 138–156).

-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2610_23217

/-! ### 1. Wet-Day Density Measure and CDF Bounds -/

/-- When `f ≥ 0` a.e. on `(0, ∞)`, integrable on `(0, ∞)`, and normalized (`∫_0^∞ f = 1`),
`wetDensityMeasure f` is a probability measure. -/
theorem isProbabilityMeasure_wetDensityMeasure {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1) :
    IsProbabilityMeasure (wetDensityMeasure f) := by
  refine ⟨?_⟩
  rw [wetDensityMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf_int hf_nonneg, hf_norm, ENNReal.ofReal_one]

/-- `wetDensityMeasure f` assigns measure zero to `(-∞, 0]`. -/
theorem wetDensityMeasure_Iic_zero (f : ℝ → ℝ) :
    wetDensityMeasure f (Set.Iic 0) = 0 := by
  rw [wetDensityMeasure_def, withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict
    measurableSet_Iic, Set.Iic_inter_Ioi, Set.Ioc_eq_empty_of_le le_rfl, Measure.restrict_empty,
    lintegral_zero_measure]

/-- `wetDensityMeasure f` is atomless (`NullSingletonClass`). -/
theorem nullSingletonClass_wetDensityMeasure (f : ℝ → ℝ) :
    NullSingletonClass (wetDensityMeasure f) := by
  refine ⟨fun x ↦ ?_⟩
  rw [wetDensityMeasure_def, withDensity_apply _ (measurableSet_singleton x),
    Measure.restrict_restrict (measurableSet_singleton x)]
  have hzero : volume ({x} ∩ Set.Ioi (0 : ℝ)) = 0 :=
    measure_mono_null Set.inter_subset_left Real.volume_singleton
  rw [Measure.restrict_eq_zero.mpr hzero, lintegral_zero_measure]

/-- On `(0, M]`, `(wetDensityMeasure f).real (Set.Ioc 0 M) = wetCdf f M`. -/
theorem wetDensityMeasure_real_Ioc_zero {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (M : ℝ) :
    (wetDensityMeasure f).real (Set.Ioc 0 M) = wetCdf f M := by
  have hae : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 M)] f :=
    ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Ioi_self hf_nonneg
  rw [measureReal_def, wetDensityMeasure_def, withDensity_apply _ measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self,
    ← ofReal_integral_eq_lintegral_ofReal (hf_int.mono_set Set.Ioc_subset_Ioi_self) hae,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hae), wetCdf_def]

/-- Nonnegativity of `wetCdf f M` for any valid wet-day density `f`. -/
theorem wetCdf_nonneg_of_pdf {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (M : ℝ) :
    0 ≤ wetCdf f M := by
  rw [← wetDensityMeasure_real_Ioc_zero hf_nonneg hf_int M]
  exact measureReal_nonneg

/-- Upper bound `wetCdf f M ≤ 1` for any valid wet-day density `f`. -/
theorem wetCdf_le_one_of_pdf {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1) (M : ℝ) :
    wetCdf f M ≤ 1 := by
  have : IsProbabilityMeasure (wetDensityMeasure f) :=
    isProbabilityMeasure_wetDensityMeasure hf_nonneg hf_int hf_norm
  rw [← wetDensityMeasure_real_Ioc_zero hf_nonneg hf_int M]
  exact measureReal_le_one

/-! ### 2. Continuous IID and Dry-Day Marginals, Generating Functions, and Logarithmic Growth -/

/-- Logarithmic growth of the expected record count `E[K_n] / ln n → 1` for continuous i.i.d.
random variables (`Draft_prl_sub.tex`, line 102). -/
theorem tendsto_integral_recordCount_div_log
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    [NullSingletonClass (P.map (X 0))] :
    Tendsto (fun n : ℕ ↦ (∫ ω, (recordCount (fun j ↦ X j ω) n : ℝ) ∂P) / Real.log (n : ℝ))
      atTop (nhds 1) := by
  have heq : (fun n : ℕ ↦ (∫ ω, (recordCount (fun j ↦ X j ω) n : ℝ) ∂P) / Real.log (n : ℝ)) =
      fun n : ℕ ↦ (harmonic n : ℝ) / Real.log (n : ℝ) := by
    funext n
    rw [integral_recordCount_eq_harmonic hind hid n]
  rw [heq]
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsub : Tendsto (fun n : ℕ ↦ ((harmonic n : ℝ) - Real.log (n : ℝ)) / Real.log (n : ℝ))
      atTop (nhds 0) :=
    Real.tendsto_harmonic_sub_log.div_atTop hlog_top
  have h1 : Tendsto
      (fun n : ℕ ↦ (1 : ℝ) + ((harmonic n : ℝ) - Real.log (n : ℝ)) / Real.log (n : ℝ))
      atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add hsub
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hlog0 : Real.log (n : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
  field_simp [hlog0]
  ring

private lemma dryDayMixture_real_Iic {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    {M : ℝ} (hM : 0 ≤ M) :
    (dryDayMixture q (wetDensityMeasure f)).real (Set.Iic M) = mixedCdf q f M := by
  let μf := wetDensityMeasure f
  have : IsProbabilityMeasure μf := isProbabilityMeasure_wetDensityMeasure hf_nonneg hf_int hf_norm
  have : IsProbabilityMeasure (dryDayMixture q μf) := isProbabilityMeasure_dryDayMixture hq0 hq1 μf
  have hμf0 : μf (Set.Iic 0) = 0 := wetDensityMeasure_Iic_zero f
  have hsplit : Set.Iic M = Set.Iic 0 ∪ Set.Ioc 0 M := (Set.Iic_union_Ioc_eq_Iic hM).symm
  have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc 0 M) := Set.Iic_disjoint_Ioc le_rfl
  have h0_notMem : (0 : ℝ) ∉ Set.Ioc 0 M := fun h ↦ lt_irrefl 0 h.1
  have hIic0_eq : (dryDayMixture q μf).real (Set.Iic 0) = q := by
    rw [measureReal_def, dryDayMixture_def, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ measurableSet_Iic,
      Set.indicator_of_mem (Set.mem_Iic.mpr le_rfl), Pi.one_apply, smul_eq_mul, mul_one,
      hμf0, smul_zero, add_zero, ENNReal.toReal_ofReal hq0]
  have hIoc_eq : (dryDayMixture q μf).real (Set.Ioc 0 M) = (1 - q) * wetCdf f M := by
    rw [measureReal_def, dryDayMixture_def, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ measurableSet_Ioc,
      Set.indicator_of_notMem h0_notMem, smul_zero, zero_add, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hq1), ← measureReal_def,
      wetDensityMeasure_real_Ioc_zero hf_nonneg hf_int M]
  rw [hsplit, measureReal_union hdisj measurableSet_Ioc, hIic0_eq, hIoc_eq, mixedCdf_def]

/-- Exact marginal CDF of the prefix maximum in the dry-day model:
`P(M_n ≤ M) = g(M)^n` for `0 ≤ q ≤ 1`, `0 ≤ M`, and all `n : ℕ`
(`Draft_prl_sub.tex`, line 155). -/
theorem probReal_prefixMax_le_mixedCdf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = dryDayMixture q (wetDensityMeasure f))
    {M : ℝ} (hM : 0 ≤ M) (n : ℕ) :
    P.real {ω | prefixMax (fun j ↦ X j ω) n ≤ M} = (mixedCdf q f M) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [prefixMax_zero, hM]
  · let X' : ℕ → Ω → ℝ := fun j ↦ (hid j).aemeasurable_fst.mk (X j)
    have hX'meas (j : ℕ) : Measurable (X' j) := (hid j).aemeasurable_fst.measurable_mk
    have hae : ∀ᵐ ω ∂P, ∀ j, X j ω = X' j ω :=
      ae_all_iff.mpr fun j ↦ (hid j).aemeasurable_fst.ae_eq_mk
    have hindX' : iIndepFun X' P := hind.congr fun j ↦ (hid j).aemeasurable_fst.ae_eq_mk
    have hmapX' (j : ℕ) : P.map (X' j) = dryDayMixture q (wetDensityMeasure f) := by
      rw [← Measure.map_congr (hid j).aemeasurable_fst.ae_eq_mk, (hid j).map_eq, hmap]
    have hset_ae : {ω | prefixMax (fun j ↦ X j ω) n ≤ M} =ᵐ[P]
        {ω | prefixMax (fun j ↦ X' j ω) n ≤ M} := by
      filter_upwards [hae] with ω hω
      simp [hω]
    have hIic : {ω | prefixMax (fun j ↦ X' j ω) n ≤ M} =
        ⋂ j ∈ Finset.range n, X' j ⁻¹' Set.Iic M := by
      ext ω
      simp only [prefixMax_le_iff hn, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range,
        Set.mem_preimage, Set.mem_Iic]
    rw [measureReal_congr hset_ae, measureReal_def, hIic,
      iIndepFun_iff_measure_inter_preimage_eq_mul.mp hindX' (Finset.range n)
        (sets := fun _ ↦ Set.Iic M) (fun _ _ ↦ measurableSet_Iic),
      ENNReal.toReal_prod]
    have hterm (j : ℕ) (_hj : j ∈ Finset.range n) :
        (P (X' j ⁻¹' Set.Iic M)).toReal = mixedCdf q f M := by
      rw [← Measure.map_apply (hX'meas j) measurableSet_Iic, hmapX' j, ← measureReal_def,
        dryDayMixture_real_Iic hq0 hq1 hf_nonneg hf_int hf_norm hM]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]

/-- Generating function of the marginal prefix-maximum CDF in the dry-day model:
`∑_{n=0}^∞ v^n P(M_n ≤ M) = (1 - v g(M))⁻¹` (`Draft_prl_sub.tex`, line 155). -/
theorem hasSum_prefixMax_le_mixedCdf_gf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = dryDayMixture q (wetDensityMeasure f))
    {M v : ℝ} (hM : 0 ≤ M) (hv : |v| < 1) :
    HasSum (fun n : ℕ ↦ v ^ n * P.real {ω | prefixMax (fun j ↦ X j ω) n ≤ M})
      (1 - v * mixedCdf q f M)⁻¹ := by
  have hF0 : 0 ≤ wetCdf f M := wetCdf_nonneg_of_pdf hf_nonneg hf_int M
  have hF1 : wetCdf f M ≤ 1 := wetCdf_le_one_of_pdf hf_nonneg hf_int hf_norm M
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have hg0 : 0 ≤ mixedCdf q f M := by rw [mixedCdf_def]; positivity
  have hg1 : mixedCdf q f M ≤ 1 := by rw [mixedCdf_def]; nlinarith
  have hvg : |v * mixedCdf q f M| < 1 := by
    rw [abs_mul, abs_of_nonneg hg0]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg v) hg1) hv
  have heq : (fun n : ℕ ↦ v ^ n * P.real {ω | prefixMax (fun j ↦ X j ω) n ≤ M}) =
      fun n : ℕ ↦ (v * mixedCdf q f M) ^ n := by
    funext n
    rw [probReal_prefixMax_le_mixedCdf hq0 hq1 hf_nonneg hf_int hf_norm hind hid hmap hM n,
      mul_pow]
  rw [heq]
  exact hasSum_geometric_of_abs_lt_one hvg

private lemma prod_range_one_add_sub_div_rec (m : ℕ) (u : ℝ) :
    ∏ j ∈ Finset.range m, (1 + (u - 1) / ((j : ℝ) + 1)) = Ring.multichoose u m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hmul : ((k + 1 : ℕ) : ℝ) * Ring.multichoose u (k + 1) =
        Ring.multichoose u k * (u + (k : ℝ)) := by
      simpa [nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using
        TauCeti.Ring.add_one_nsmul_multichoose_add_one u k
    have halg : 1 + (u - 1) / ((k : ℝ) + 1) = (u + (k : ℝ)) / ((k : ℝ) + 1) := by
      field_simp [hk1]; ring
    rw [halg, ← mul_div_assoc, ← hmul]
    push_cast
    field_simp [hk1]

private lemma natCast_choose_add_eq_multichoose_rec (m r : ℕ) :
    (Nat.choose (m + r) m : ℝ) = Ring.multichoose ((m : ℝ) + 1) r := by
  induction m generalizing r with
  | zero => simp [Ring.multichoose_one]
  | succ k ih =>
    induction r with
    | zero => simp
    | succ s ihr =>
      have hk1 : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 1 + 1 := by push_cast; ring
      have ihr' : (Nat.choose (k + 1 + s) (k + 1) : ℝ) =
          Ring.multichoose ((k : ℝ) + 1 + 1) s := by
        simpa [Nat.cast_add, Nat.cast_one] using ihr
      rw [hk1, Ring.multichoose_succ_succ, ← ih (s + 1), ← ihr']
      have hnat : Nat.choose (k + 1 + (s + 1)) (k + 1) =
          Nat.choose (k + (s + 1)) k + Nat.choose (k + 1 + s) (k + 1) := by
        rw [show k + 1 + (s + 1) = (k + 1 + s) + 1 by omega,
          show k + (s + 1) = k + 1 + s by omega, Nat.choose_succ_succ]
      exact_mod_cast hnat

private lemma abs_multichoose_le_multichoose_abs_rec (u : ℝ) (m : ℕ) :
    |Ring.multichoose u m| ≤ Ring.multichoose |u| m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h1 : Ring.multichoose u (k + 1) =
        Ring.multichoose u k * (u + (k : ℝ)) / ((k : ℝ) + 1) := by
      have hmul : ((k : ℝ) + 1) * Ring.multichoose u (k + 1) =
          Ring.multichoose u k * (u + (k : ℝ)) := by
        simpa [nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using
          TauCeti.Ring.add_one_nsmul_multichoose_add_one u k
      rw [eq_div_iff (ne_of_gt hk1), mul_comm, hmul]
    have h2 : Ring.multichoose |u| (k + 1) =
        Ring.multichoose |u| k * (|u| + (k : ℝ)) / ((k : ℝ) + 1) := by
      have hmul : ((k : ℝ) + 1) * Ring.multichoose |u| (k + 1) =
          Ring.multichoose |u| k * (|u| + (k : ℝ)) := by
        simpa [nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using
          TauCeti.Ring.add_one_nsmul_multichoose_add_one |u| k
      rw [eq_div_iff (ne_of_gt hk1), mul_comm, hmul]
    rw [h1, h2, abs_div, abs_mul, abs_of_pos hk1]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hk1)
    have htri : |u + (k : ℝ)| ≤ |u| + (k : ℝ) := by
      calc |u + (k : ℝ)| ≤ |u| + |(k : ℝ)| := abs_add_le u (k : ℝ)
        _ = |u| + (k : ℝ) := by congr 1; exact abs_of_nonneg (Nat.cast_nonneg k)
    exact mul_le_mul ih htri (abs_nonneg _)
      (le_trans (abs_nonneg (Ring.multichoose u k)) ih)

private lemma hasSum_choose_mul_pow_row_rec {a b c : ℝ} (ha : |a| < 1) (m : ℕ) :
    HasSum (fun r : ℕ ↦ (Nat.choose (m + r) m : ℝ) * a ^ r * (b * c ^ m))
      ((b * (c / (1 - a)) ^ m) * (1 - a)⁻¹) := by
  have h1a_pos : 0 < 1 - a := sub_pos.mpr (abs_lt.mp ha).2
  have hbin := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := (m : ℝ) + 1) ha
  have hpow : 1 / (1 - a) ^ ((m : ℝ) + 1) = (1 - a) ^ (-((m : ℝ) + 1)) := by
    rw [one_div, Real.rpow_neg (le_of_lt h1a_pos)]
  have heq : (fun r : ℕ ↦ (Nat.choose (m + r) m : ℝ) * a ^ r) =
      fun r : ℕ ↦ Ring.multichoose ((m : ℝ) + 1) r * a ^ r := by
    funext r; rw [natCast_choose_add_eq_multichoose_rec]
  have hbin' : HasSum (fun r : ℕ ↦ (Nat.choose (m + r) m : ℝ) * a ^ r)
      ((1 - a) ^ (-((m : ℝ) + 1))) := by
    rw [heq, ← hpow]; exact hbin
  have hmul := hbin'.mul_right (b * c ^ m)
  have hrhs : (1 - a) ^ (-((m : ℝ) + 1)) * (b * c ^ m) =
      (b * (c / (1 - a)) ^ m) * (1 - a)⁻¹ := by
    have hr : (1 - a) ^ (-((m : ℝ) + 1)) = ((1 - a)⁻¹) ^ m * (1 - a)⁻¹ := by
      rw [Real.rpow_neg (le_of_lt h1a_pos), Real.rpow_add h1a_pos, Real.rpow_natCast,
        Real.rpow_one, mul_inv, inv_pow]
    rw [hr, div_pow, inv_pow]; ring
  rwa [hrhs] at hmul

private lemma proj_measurePreserving_rec (μf : Measure ℝ) [IsProbabilityMeasure μf] (m : ℕ) :
    MeasurePreserving (fun (z : ℕ → ℝ) (i : Fin m) ↦ z i.1)
      (Measure.infinitePi fun _ : ℕ ↦ μf) (Measure.pi fun _ : Fin m ↦ μf) := by
  let proj : (ℕ → ℝ) → (Fin m → ℝ) := fun z i ↦ z i.1
  have hproj_meas : Measurable proj := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  refine ⟨hproj_meas, (Measure.pi_eq fun A hA ↦ ?_).symm⟩
  rw [Measure.map_apply hproj_meas (MeasurableSet.univ_pi hA)]
  let idxSet : Finset ℕ := (Finset.univ : Finset (Fin m)).image Fin.val
  have hpre : proj ⁻¹' Set.univ.pi A =
      (idxSet : Set ℕ).pi (fun k ↦ if hk : k < m then A ⟨k, hk⟩ else Set.univ) := by
    ext z
    simp only [proj, idxSet, Set.mem_preimage, Set.mem_pi, Finset.coe_image,
      Finset.coe_univ, Set.image_univ, Set.mem_range]
    refine ⟨fun h k ⟨i, hi⟩ ↦ ?_, fun h i _ ↦ ?_⟩
    · subst hi; rw [dite_eq_left i.2]; exact h i (Set.mem_univ i)
    · have hk := h i.1 ⟨i, rfl⟩; rwa [dite_eq_left i.2] at hk
  rw [hpre, Measure.infinitePi_pi _ (fun k _ ↦ by
      split_ifs with hk
      · exact hA ⟨k, hk⟩
      · exact MeasurableSet.univ),
    Finset.prod_image (fun a _ b _ h ↦ Fin.ext h)]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [dite_eq_left i.2]

private lemma measurable_recordCount_trunc (m : ℕ) :
    Measurable (fun y : Fin m → ℝ ↦
      recordCount (fun k ↦ if hk : k < m then y ⟨k, hk⟩ else 0) m) := by
  classical
  simp only [recordCount_def]
  refine Finset.measurable_sum _ fun j hj ↦ ?_
  have hjlt : j < m := Finset.mem_range.mp hj
  have hset : MeasurableSet {y : Fin m → ℝ |
      IsStrictRecord (fun k ↦ if hk : k < m then y ⟨k, hk⟩ else 0) j} := by
    have heq : {y : Fin m → ℝ |
        IsStrictRecord (fun k ↦ if hk : k < m then y ⟨k, hk⟩ else 0) j} =
        ⋂ r : {r : ℕ // r < j},
          {y : Fin m → ℝ | y ⟨r.1, lt_trans r.2 hjlt⟩ < y ⟨j, hjlt⟩} := by
      ext y
      simp only [Set.mem_ofPred_eq, ProbabilityTheory.isStrictRecord_iff, Set.mem_iInter,
        Subtype.forall]
      refine ⟨fun h r hr ↦ ?_, fun h r hr ↦ ?_⟩
      · have h1 := h r hr
        rwa [dite_eq_left (lt_trans hr hjlt), dite_eq_left hjlt] at h1
      · rw [dite_eq_left (lt_trans hr hjlt), dite_eq_left hjlt]
        exact h r hr
    rw [heq]
    exact MeasurableSet.iInter fun r ↦
      measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
  have hite : (fun y : Fin m → ℝ ↦
      ProbabilityTheory.recordIndicator (fun k ↦ if hk : k < m then y ⟨k, hk⟩ else 0) j) =
      fun y ↦ if IsStrictRecord (fun k ↦ if hk : k < m then y ⟨k, hk⟩ else 0) j
        then 1 else 0 := by
    ext y; rw [ProbabilityTheory.recordIndicator_def]
  rw [hite]
  exact Measurable.ite hset measurable_const measurable_const

private lemma measurable_wetRecordCount_of_meas {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hmeas : ∀ j, Measurable (X j)) (n : ℕ) :
    Measurable (fun ω ↦ wetRecordCount (fun j ↦ X j ω) n) := by
  classical
  simp only [wetRecordCount_def]
  refine Finset.measurable_sum _ fun j _ ↦ ?_
  have hset : MeasurableSet {ω | IsWetRecord (fun r ↦ X r ω) j} := by
    have heq : {ω | IsWetRecord (fun r ↦ X r ω) j} =
        {ω | 0 < X j ω} ∩ ⋂ r : {r : ℕ // r < j}, {ω | X r.1 ω < X j ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, isWetRecord_iff, ProbabilityTheory.isStrictRecord_iff,
        Set.mem_inter_iff, Set.mem_iInter, Subtype.forall]
    rw [heq]
    exact (measurableSet_lt measurable_const (hmeas j)).inter
      (MeasurableSet.iInter fun r ↦ measurableSet_lt (hmeas r.1) (hmeas j))
  have hite : (fun ω ↦ wetRecordIndicator (fun r ↦ X r ω) j) =
      fun ω ↦ if IsWetRecord (fun r ↦ X r ω) j then 1 else 0 := by
    ext ω; rw [wetRecordIndicator_def]
  rw [hite]
  exact Measurable.ite hset measurable_const measurable_const

private lemma measurable_prefixMax_of_meas {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hmeas : ∀ j, Measurable (X j)) (n : ℕ) :
    Measurable (fun ω ↦ prefixMax (fun j ↦ X j ω) n) := by
  by_cases hn : 0 < n
  · have heq : (fun ω ↦ prefixMax (fun j ↦ X j ω) n) =
        (Finset.range n).sup' (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hn))
          (fun j ω ↦ X j ω) :=
      funext fun ω ↦ by rw [prefixMax_of_pos _ hn, Finset.sup'_apply]
    rw [heq]
    exact Finset.measurable_sup' _ fun j _ ↦ hmeas j
  · have heq : (fun ω ↦ prefixMax (fun j ↦ X j ω) n) = fun _ ↦ 0 := by
      ext ω; rw [prefixMax_def, dite_eq_right hn]
    rw [heq]
    exact measurable_const

private lemma integral_pow_recordCount_pi (μf : Measure ℝ) [IsProbabilityMeasure μf]
    [NullSingletonClass μf] (u : ℝ) (m : ℕ) :
    ∫ y : Fin m → ℝ,
        u ^ recordCount (fun k ↦ if hk : k < m then y ⟨k, hk⟩ else 0) m
        ∂(Measure.pi fun _ : Fin m ↦ μf) =
      Ring.multichoose u m := by
  let ρinf : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μf
  have hindInf : iIndepFun (fun (k : ℕ) (z : ℕ → ℝ) ↦ z k) ρinf :=
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μf)
  have hidInf (j : ℕ) : IdentDistrib (fun z : ℕ → ℝ ↦ z j) (fun z : ℕ → ℝ ↦ z 0) ρinf ρinf :=
    Measure.identDistrib_eval_infinitePi μf j 0
  have hmap0 : ρinf.map (fun z : ℕ → ℝ ↦ z 0) = μf :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μf) 0).map_eq
  have : NullSingletonClass (ρinf.map (fun z : ℕ → ℝ ↦ z 0)) := by rwa [hmap0]
  let proj : (ℕ → ℝ) → (Fin m → ℝ) := fun z i ↦ z i.1
  have hproj := proj_measurePreserving_rec μf m
  have hmeas : Measurable (fun y : Fin m → ℝ ↦
      u ^ recordCount (fun k ↦ if hk : k < m then y ⟨k, hk⟩ else 0) m) :=
    Measurable.of_discrete.comp (measurable_recordCount_trunc m)
  rw [← hproj.map_eq, integral_map hproj.measurable.aemeasurable hmeas.aestronglyMeasurable]
  have hcongr : (fun z : ℕ → ℝ ↦
        u ^ recordCount (fun k ↦ if hk : k < m then (proj z) ⟨k, hk⟩ else 0) m) =
      fun z ↦ u ^ ∑ j ∈ Finset.range m, ProbabilityTheory.recordIndicator (fun k ↦ z k) j := by
    funext z
    congr 1
    rw [recordCount_def]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < m := Finset.mem_range.mp hj
    have hiff : ProbabilityTheory.IsStrictRecord
          (fun r ↦ if hk : r < m then (proj z) ⟨r, hk⟩ else 0) j ↔
        ProbabilityTheory.IsStrictRecord (fun k ↦ z k) j := by
      rw [ProbabilityTheory.isStrictRecord_iff, ProbabilityTheory.isStrictRecord_iff]
      refine ⟨fun h r hr ↦ ?_, fun h r hr ↦ ?_⟩
      · have h1 := h r hr
        rwa [dite_eq_left (lt_trans hr hjlt), dite_eq_left hjlt] at h1
      · rw [dite_eq_left (lt_trans hr hjlt), dite_eq_left hjlt]
        exact h r hr
    by_cases hrec : ProbabilityTheory.IsStrictRecord (fun k ↦ z k) j
    · rw [(ProbabilityTheory.recordIndicator_eq_one_iff _ j).mpr (hiff.mpr hrec),
        (ProbabilityTheory.recordIndicator_eq_one_iff _ j).mpr hrec]
    · rw [(ProbabilityTheory.recordIndicator_eq_zero_iff _ j).mpr (mt hiff.mp hrec),
        (ProbabilityTheory.recordIndicator_eq_zero_iff _ j).mpr hrec]
  rw [hcongr, ProbabilityTheory.integral_pow_recordCount_of_iIndepFun_noAtoms hindInf hidInf m u,
    prod_range_one_add_sub_div_rec]

/-- Marginal generating function of the wet-day record count (`Draft_prl_sub.tex`, line 155):
`∑_{n=0}^∞ v^n 𝔼[u^{K_n}] = (1 - q v)^{u - 1} / (1 - v)^u` for `0 ≤ q < 1` and `|v| < 1`. -/
theorem hasSum_wetRecordCount_gf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {μf : Measure ℝ} [IsProbabilityMeasure μf] (hμf0 : μf (Set.Iic 0) = 0)
    [NullSingletonClass μf]
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = dryDayMixture q μf) {u v : ℝ} (hv : |v| < 1) :
    HasSum (fun n : ℕ ↦ v ^ n * ∫ ω, u ^ wetRecordCount (fun j ↦ X j ω) n ∂P)
      ((1 - q * v) ^ (u - 1) / (1 - v) ^ u) := by
  rcases eq_or_lt_of_le hq0 with rfl | hq0_pos
  · have hmix0 : dryDayMixture 0 μf = μf := by
      rw [dryDayMixture_def, ENNReal.ofReal_zero, zero_smul, zero_add, sub_zero,
        ENNReal.ofReal_one, one_smul]
    have hmap0 : P.map (X 0) = μf := hmap.trans hmix0
    have : NullSingletonClass (P.map (X 0)) := by rwa [hmap0]
    have hterm (n : ℕ) :
        v ^ n * ∫ ω, u ^ wetRecordCount (fun j ↦ X j ω) n ∂P = Ring.multichoose u n * v ^ n := by
      have hpos : ∀ᵐ ω ∂P, ∀ j < n, 0 < X j ω := by
        rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro _
        rw [ae_iff]
        have hset : {a | ¬(0 < X j a)} = X j ⁻¹' Set.Iic 0 := by ext a; simp
        rw [hset, ← Measure.map_apply_of_aemeasurable (hid j).aemeasurable_fst measurableSet_Iic,
          (hid j).map_eq, hmap0, hμf0]
      have hae : (fun ω ↦ u ^ wetRecordCount (fun j ↦ X j ω) n) =ᵐ[P]
          fun ω ↦ u ^ ∑ j ∈ Finset.range n,
            ProbabilityTheory.recordIndicator (fun j ↦ X j ω) j := by
        filter_upwards [hpos] with ω hω
        rw [wetRecordCount_eq_recordCount_of_pos hω, recordCount_def]
      rw [integral_congr_ae hae,
        ProbabilityTheory.integral_pow_recordCount_of_iIndepFun_noAtoms hind hid n u,
        prod_range_one_add_sub_div_rec, mul_comm]
    simp only [hterm, zero_mul, sub_zero, Real.one_rpow, one_div]
    simpa [one_div] using TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := u) hv
  · let term : ℕ × ℕ → ℝ := fun p ↦
      (Nat.choose (p.1 + p.2) p.1 : ℝ) * (q * v) ^ p.2 *
        (Ring.multichoose u p.1 * ((1 - q) * v) ^ p.1)
    have hcoeff (n : ℕ) :
        v ^ n * ∫ ω, u ^ wetRecordCount (fun j ↦ X j ω) n ∂P =
          ∑ p ∈ Finset.antidiagonal n, term p := by
      let φ : ℕ × ℝ → ℝ := fun p ↦ u ^ p.1
      have hφ_meas : Measurable φ := Measurable.of_discrete.comp measurable_fst
      let X' : ℕ → Ω → ℝ := fun j ↦ (hid j).aemeasurable_fst.mk (X j)
      have hX'meas (j : ℕ) : Measurable (X' j) := (hid j).aemeasurable_fst.measurable_mk
      have hae : ∀ᵐ ω ∂P, ∀ j, X j ω = X' j ω :=
        ae_all_iff.mpr fun j ↦ (hid j).aemeasurable_fst.ae_eq_mk
      have hφ_ae :
          (fun ω ↦ φ (wetRecordCount (fun j ↦ X j ω) n, prefixMax (fun j ↦ X j ω) n)) =ᵐ[P]
            fun ω ↦ φ (wetRecordCount (fun j ↦ X' j ω) n, prefixMax (fun j ↦ X' j ω) n) := by
        filter_upwards [hae] with ω hω
        simp [hω]
      have hφ_aem : AEStronglyMeasurable
          (fun ω ↦ φ (wetRecordCount (fun j ↦ X j ω) n, prefixMax (fun j ↦ X j ω) n)) P :=
        (hφ_meas.comp ((measurable_wetRecordCount_of_meas hX'meas n).prodMk
          (measurable_prefixMax_of_meas hX'meas n))).aestronglyMeasurable.congr hφ_ae.symm
      have hKbound (x : ℕ → ℝ) : wetRecordCount x n ≤ n := by
        classical
        rw [wetRecordCount_def]
        calc ∑ j ∈ Finset.range n, wetRecordIndicator x j
            ≤ ∑ _j ∈ Finset.range n, 1 := Finset.sum_le_sum fun j _ ↦ by
              rw [wetRecordIndicator_def]; split_ifs <;> norm_num
          _ = n := by simp
      have hφ_int : Integrable
          (fun ω ↦ φ (wetRecordCount (fun j ↦ X j ω) n, prefixMax (fun j ↦ X j ω) n)) P := by
        refine (integrable_const (∑ k ∈ Finset.range (n + 1), |u| ^ k)).mono' hφ_aem ?_
        filter_upwards with ω
        dsimp only [φ]
        rw [Real.norm_eq_abs, abs_pow]
        exact Finset.single_le_sum (fun k _ ↦ pow_nonneg (abs_nonneg u) k)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le (hKbound _)))
      have hcomp := integral_comp_wetRecordCount_prefixMax hq0_pos hq1 hμf0 hind hid hmap n
        hφ_meas hφ_int
      dsimp only [φ] at hcomp
      have h0_val : u ^ 0 = 1 := pow_zero u
      have hm_val (m : ℕ) (hm : m ∈ Finset.Icc 1 n) :
          ∫ ω, u ^ wetRecordCount (fun j ↦ X j ω) n
              ∂(P[| {ω | wetDayCount (fun j ↦ X j ω) n = m}]) =
            Ring.multichoose u m := by
        have hm' := Finset.mem_Icc.mp hm
        have hlaw := hasLaw_wetRecordCount_prefixMax_cond_wetDayCount hq0_pos hq1 hμf0 hind hid hmap
          hm'.1 hm'.2
        have hcomp_law := (hasLaw_map hφ_meas.aemeasurable).comp hlaw
        change ∫ ω, id ((φ ∘ fun ω ↦
            (wetRecordCount (fun j ↦ X j ω) n, prefixMax (fun j ↦ X j ω) n)) ω)
            ∂(P[| {ω | wetDayCount (fun j ↦ X j ω) n = m}]) = _
        rw [← integral_map hcomp_law.aemeasurable measurable_id.aestronglyMeasurable,
          hcomp_law.map_eq, integral_map hφ_meas.aemeasurable measurable_id.aestronglyMeasurable]
        simp only [id_eq]
        let pairFn : (Fin m → ℝ) → ℕ × ℝ := fun y ↦
          (recordCount (fun k ↦ if hk : k < m then y ⟨k, hk⟩ else 0) m,
           prefixMax (fun k ↦ if hk : k < m then y ⟨k, hk⟩ else 0) m)
        have hpair_meas : Measurable pairFn :=
          (measurable_recordCount_trunc m).prodMk (by
            by_cases hm0 : 0 < m
            · have heq : (fun y : Fin m → ℝ ↦
                  prefixMax (fun k ↦ if hk : k < m then y ⟨k, hk⟩ else 0) m) =
                  (Finset.range m).sup' (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hm0))
                    (fun j y ↦ if hk : j < m then y ⟨j, hk⟩ else 0) := by
                ext y; rw [prefixMax_of_pos _ hm0]; simp
              rw [heq]
              refine Finset.measurable_sup' _ fun j hj ↦ ?_
              have hjlt : j < m := Finset.mem_range.mp hj
              have heqj : (fun y : Fin m → ℝ ↦ if hk : j < m then y ⟨j, hk⟩ else 0) =
                  fun y ↦ y ⟨j, hjlt⟩ := by ext y; rw [dite_eq_left hjlt]
              rw [heqj]
              exact measurable_pi_apply (X := fun _ : Fin m ↦ ℝ) ⟨j, hjlt⟩
            · have heq : (fun y : Fin m → ℝ ↦
                  prefixMax (fun k ↦ if hk : k < m then y ⟨k, hk⟩ else 0) m) = fun _ ↦ 0 := by
                ext y; rw [prefixMax_def, dite_eq_right hm0]
              rw [heq]; exact measurable_const)
        change ∫ x : ℕ × ℝ, φ x ∂((Measure.pi fun _ : Fin m ↦ μf).map pairFn) = _
        rw [integral_map hpair_meas.aemeasurable hφ_meas.aestronglyMeasurable]
        exact integral_pow_recordCount_pi μf u m
      rw [hcomp, h0_val, mul_one, Finset.sum_congr rfl fun m hm ↦ by rw [hm_val m hm]]
      have hsum_range :
          q ^ n + ∑ m ∈ Finset.Icc 1 n, (Nat.choose n m : ℝ) * (1 - q) ^ m * q ^ (n - m) *
              Ring.multichoose u m =
            ∑ m ∈ Finset.range (n + 1),
              (Nat.choose n m : ℝ) * (1 - q) ^ m * q ^ (n - m) * Ring.multichoose u m := by
        rw [Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero,
          Ring.multichoose_zero_right, mul_one]
        have hIcc : Finset.Icc 1 n = (Finset.range n).image (· + 1) := by
          ext m
          simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨m - 1, by omega, by omega⟩, fun ⟨k, hk, heq⟩ ↦ by omega⟩
        rw [hIcc, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h), add_comm]
      rw [hsum_range, Finset.mul_sum,
        Nat.sum_antidiagonal_eq_sum_range_succ (fun m r ↦ term (m, r)) n]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      dsimp only [term]
      rw [Nat.add_sub_cancel' hmn, mul_pow, mul_pow]
      have hvpow : v ^ n = v ^ (n - m) * v ^ m := by
        rw [← pow_add, Nat.sub_add_cancel hmn]
      rw [hvpow]
      ring
    have hqv_abs : |q * v| < 1 := by
      rw [abs_mul, abs_of_pos hq0_pos]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg v) (le_of_lt hq1)) hv
    have h1qv_pos : 0 < 1 - q * v := sub_pos.mpr (abs_lt.mp hqv_abs).2
    have h1qva_pos : 0 < 1 - q * |v| := by
      have : q * |v| < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg v) (le_of_lt hq1)) hv
      linarith
    let y : ℝ := (1 - q) * v / (1 - q * v)
    have hy_abs : |y| < 1 := by
      have h1q : 0 < 1 - q := sub_pos.mpr hq1
      have hle : (1 - q) * |v| < 1 - q * |v| := by linarith
      have hden : 1 - q * |v| ≤ 1 - q * v := by
        have : q * v ≤ q * |v| := mul_le_mul_of_nonneg_left (le_abs_self v) (le_of_lt hq0_pos)
        linarith
      dsimp only [y]
      rw [abs_div, abs_of_pos h1qv_pos, abs_mul, abs_of_pos h1q, div_lt_one h1qv_pos]
      exact lt_of_lt_of_le hle hden
    have hinner (m : ℕ) :
        HasSum (fun r : ℕ ↦ term (m, r))
          ((Ring.multichoose u m * y ^ m) * (1 - q * v)⁻¹) :=
      hasSum_choose_mul_pow_row_rec hqv_abs m
    have hs_term : Summable term := by
      let ya : ℝ := (1 - q) * |v| / (1 - q * |v|)
      let B : ℕ × ℕ → ℝ := fun p ↦
        (Nat.choose (p.1 + p.2) p.1 : ℝ) * (q * |v|) ^ p.2 *
          (Ring.multichoose |u| p.1 * ((1 - q) * |v|) ^ p.1)
      have hB_nonneg : ∀ p : ℕ × ℕ, 0 ≤ B p := fun p ↦ by
        have h1 : 0 ≤ Ring.multichoose |u| p.1 :=
          le_trans (abs_nonneg (Ring.multichoose u p.1))
            (abs_multichoose_le_multichoose_abs_rec u p.1)
        have h1q : 0 ≤ 1 - q := le_of_lt (sub_pos.mpr hq1)
        have hq' : 0 ≤ q := le_of_lt hq0_pos
        positivity
      have hqva : |(q * |v|)| < 1 := by
        rw [abs_of_nonneg (mul_nonneg (le_of_lt hq0_pos) (abs_nonneg v))]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg v) (le_of_lt hq1)) hv
      have hB_inner (m : ℕ) :
          HasSum (fun r : ℕ ↦ B (m, r))
            ((Ring.multichoose |u| m * ya ^ m) * (1 - q * |v|)⁻¹) :=
        hasSum_choose_mul_pow_row_rec hqva m
      have hB_outer : Summable fun m : ℕ ↦ ∑' r : ℕ, B (m, r) := by
        have heq : (fun m : ℕ ↦ ∑' r : ℕ, B (m, r)) =
            fun m : ℕ ↦ (Ring.multichoose |u| m * ya ^ m) * (1 - q * |v|)⁻¹ := by
          funext m; exact (hB_inner m).tsum_eq
        rw [heq]
        have hya : |ya| < 1 := by
          have h1q : 0 < 1 - q := sub_pos.mpr hq1
          have hya0 : 0 ≤ ya := div_nonneg (mul_nonneg h1q.le (abs_nonneg v)) h1qva_pos.le
          rw [abs_of_nonneg hya0]
          dsimp only [ya]; rw [div_lt_one h1qva_pos]; linarith
        exact (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one hya).summable.mul_right _
      have hB_sum : Summable B :=
        (summable_prod_of_nonneg hB_nonneg).mpr ⟨fun m ↦ (hB_inner m).summable, hB_outer⟩
      refine Summable.of_norm_bounded hB_sum fun p ↦ ?_
      dsimp only [term, B]
      have hC : |(Nat.choose (p.1 + p.2) p.1 : ℝ)| = (Nat.choose (p.1 + p.2) p.1 : ℝ) :=
        abs_of_nonneg (Nat.cast_nonneg _)
      rw [Real.norm_eq_abs]
      simp only [abs_mul, abs_pow, hC, abs_of_pos hq0_pos, abs_of_pos (sub_pos.mpr hq1)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact mul_le_mul_of_nonneg_right
        (abs_multichoose_le_multichoose_abs_rec u p.1) (by positivity)
    have houter :
        HasSum (fun m : ℕ ↦ (Ring.multichoose u m * y ^ m) * (1 - q * v)⁻¹)
          ((1 - q * v) ^ (u - 1) / (1 - v) ^ u) := by
      have hbin :=
        (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := u) hy_abs).mul_right
          ((1 - q * v)⁻¹)
      have hrhs : (1 / (1 - y) ^ u) * (1 - q * v)⁻¹ = (1 - q * v) ^ (u - 1) / (1 - v) ^ u := by
        have h1y_eq : 1 - y = (1 - v) / (1 - q * v) := by
          dsimp only [y]; field_simp [ne_of_gt h1qv_pos]; ring
        have h1v_pos : 0 < 1 - v := sub_pos.mpr (abs_lt.mp hv).2
        rw [h1y_eq, Real.div_rpow h1v_pos.le h1qv_pos.le]
        have hpow_sub : (1 - q * v) ^ (u - 1) = (1 - q * v) ^ u * (1 - q * v)⁻¹ := by
          rw [Real.rpow_sub h1qv_pos, Real.rpow_one, div_eq_mul_inv]
        rw [hpow_sub]
        have ha : (1 - q * v) ^ u ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos h1qv_pos u)
        have hb : (1 - v) ^ u ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos h1v_pos u)
        field_simp [ha, hb]
      rwa [hrhs] at hbin
    have hfib := hs_term.hasSum.prod_fiberwise hinner
    have hsum_eq : ∑' p : ℕ × ℕ, term p = (1 - q * v) ^ (u - 1) / (1 - v) ^ u :=
      hfib.unique houter
    have hterm_sum : HasSum term ((1 - q * v) ^ (u - 1) / (1 - v) ^ u) := by
      rw [← hsum_eq]; exact hs_term.hasSum
    have hanti :
        HasSum (fun n : ℕ ↦ ∑ p ∈ Finset.antidiagonal n, term p)
          ((1 - q * v) ^ (u - 1) / (1 - v) ^ u) := by
      refine ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd).hasSum_iff.mpr hterm_sum).sigma
        fun n ↦ ?_
      change HasSum (fun x : ↥(Finset.antidiagonal n) ↦ term x.1)
        (∑ p ∈ Finset.antidiagonal n, term p)
      rw [← Finset.sum_finset_coe]
      exact hasSum_fintype _
    simpa only [hcoeff] using hanti

/-- Exact binomial harmonic formula for the expected wet-day record count `𝔼[K_n]` for any
`0 ≤ q < 1` (`Draft_prl_sub.tex`, lines 112, 138–146). -/
theorem integral_wetRecordCount_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {μf : Measure ℝ} [IsProbabilityMeasure μf] (hμf0 : μf (Set.Iic 0) = 0)
    [NullSingletonClass μf]
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = dryDayMixture q μf) (n : ℕ) :
    ∫ ω, (wetRecordCount (fun j ↦ X j ω) n : ℝ) ∂P =
      ∑ m ∈ Finset.range (n + 1),
        (Nat.choose n m : ℝ) * (1 - q) ^ m * q ^ (n - m) * (harmonic m : ℝ) := by
  rcases eq_or_lt_of_le hq0 with rfl | hq0_pos
  · have hmix0 : dryDayMixture 0 μf = μf := by
      rw [dryDayMixture_def, ENNReal.ofReal_zero, zero_smul, zero_add, sub_zero,
        ENNReal.ofReal_one, one_smul]
    have hmap0 : P.map (X 0) = μf := hmap.trans hmix0
    have : NullSingletonClass (P.map (X 0)) := by rwa [hmap0]
    have hpos : ∀ᵐ ω ∂P, ∀ j < n, 0 < X j ω := by
      rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro _
      rw [ae_iff]
      have hset : {a | ¬(0 < X j a)} = X j ⁻¹' Set.Iic 0 := by ext a; simp
      rw [hset, ← Measure.map_apply_of_aemeasurable (hid j).aemeasurable_fst measurableSet_Iic,
        (hid j).map_eq, hmap0, hμf0]
    have hae : (fun ω ↦ (wetRecordCount (fun j ↦ X j ω) n : ℝ)) =ᵐ[P]
        fun ω ↦ (recordCount (fun j ↦ X j ω) n : ℝ) := by
      filter_upwards [hpos] with ω hω
      rw [wetRecordCount_eq_recordCount_of_pos hω]
    rw [integral_congr_ae hae, integral_recordCount_eq_harmonic hind hid n]
    symm
    rw [Finset.sum_eq_single n]
    · simp
    · intro m hm hmn
      have hm_lt : m < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hmn
      simp [zero_pow (by omega : n - m ≠ 0)]
    · intro hn; exact (hn (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim
  · let X' : ℕ → Ω → ℝ := fun j ↦ (hid j).aemeasurable_fst.mk (X j)
    have hX'meas (j : ℕ) : Measurable (X' j) := (hid j).aemeasurable_fst.measurable_mk
    have hae : ∀ᵐ ω ∂P, ∀ j, X j ω = X' j ω :=
      ae_all_iff.mpr fun j ↦ (hid j).aemeasurable_fst.ae_eq_mk
    have hK_aem : AEStronglyMeasurable (fun ω ↦ (wetRecordCount (fun j ↦ X j ω) n : ℝ)) P := by
      have hae' : (fun ω ↦ (wetRecordCount (fun j ↦ X j ω) n : ℝ)) =ᵐ[P]
          fun ω ↦ (wetRecordCount (fun j ↦ X' j ω) n : ℝ) := by
        filter_upwards [hae] with ω hω; simp [hω]
      exact (Measurable.of_discrete.comp
        (measurable_wetRecordCount_of_meas hX'meas n)).aestronglyMeasurable.congr hae'.symm
    have hKbound (x : ℕ → ℝ) : wetRecordCount x n ≤ n := by
      classical
      rw [wetRecordCount_def]
      calc ∑ j ∈ Finset.range n, wetRecordIndicator x j
          ≤ ∑ _j ∈ Finset.range n, 1 := Finset.sum_le_sum fun j _ ↦ by
            rw [wetRecordIndicator_def]; split_ifs <;> norm_num
        _ = n := by simp
    have hK_int : Integrable (fun ω ↦ (wetRecordCount (fun j ↦ X j ω) n : ℝ)) P := by
      refine (integrable_const (n : ℝ)).mono' hK_aem ?_
      filter_upwards with ω
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast hKbound _
    let φ : ℕ × ℝ → ℝ := fun p ↦ (p.1 : ℝ)
    have hφ_meas : Measurable φ := Measurable.of_discrete.comp measurable_fst
    have hcomp := integral_comp_wetRecordCount_prefixMax hq0_pos hq1 hμf0 hind hid hmap n
      hφ_meas hK_int
    dsimp only [φ] at hcomp
    rw [hcomp]
    simp only [Nat.cast_zero, mul_zero, zero_add]
    rw [Finset.sum_range_succ']
    simp only [harmonic_zero, Rat.cast_zero, mul_zero, add_zero]
    have hIcc : Finset.Icc 1 n = (Finset.range n).image (· + 1) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨m - 1, by omega, by omega⟩, fun ⟨k, hk, heq⟩ ↦ by omega⟩
    rw [hIcc, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    rw [condExp_wetRecordCount_eq_harmonic hq0_pos hq1 hμf0 hind hid hmap (Nat.succ_pos k) hk']

private lemma harmonic_mono : Monotone (fun m : ℕ ↦ (harmonic m : ℝ)) := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  rw [harmonic_succ]
  push_cast
  linarith [inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]

private lemma log_add_one_le_harmonic (m : ℕ) : Real.log ((m : ℝ) + 1) ≤ (harmonic m : ℝ) := by
  induction m with
  | zero => simp [harmonic_zero]
  | succ k ih =>
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hstep : Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1) ≤ ((k : ℝ) + 1)⁻¹ := by
      rw [← Real.log_div hk2.ne' hk1.ne']
      calc
        Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1))
          ≤ (((k : ℝ) + 2) / ((k : ℝ) + 1)) - 1 := Real.log_le_sub_one_of_pos (div_pos hk2 hk1)
        _ = ((k : ℝ) + 1)⁻¹ := by field_simp [hk1.ne']; ring
    have hk12 : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
    rw [harmonic_succ, hk12]
    push_cast
    linarith

private lemma binomial_sum_one (p q : ℝ) (hpq : p + q = 1) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), (Nat.choose n m : ℝ) * p ^ m * q ^ (n - m) = 1 := by
  calc
    ∑ m ∈ Finset.range (n + 1), (Nat.choose n m : ℝ) * p ^ m * q ^ (n - m)
      = ∑ m ∈ Finset.range (n + 1), p ^ m * q ^ (n - m) * (Nat.choose n m : ℝ) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (p + q) ^ n := (add_pow p q n).symm
    _ = 1 := by rw [hpq, one_pow]

private lemma binomial_sum_first (p q : ℝ) (hpq : p + q = 1) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), (m : ℝ) * ((Nat.choose n m : ℝ) * p ^ m * q ^ (n - m)) =
      (n : ℝ) * p := by
  rcases n with _ | n
  · simp
  · have hsum :
        ∑ k ∈ Finset.range (n + 1),
            ((k + 1 : ℕ) : ℝ) * ((Nat.choose (n + 1) (k + 1) : ℝ) * p ^ (k + 1) * q ^ (n - k)) =
          ((n + 1 : ℕ) : ℝ) * p *
            ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * p ^ k * q ^ (n - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hch : (Nat.choose (n + 1) (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
          ((n + 1 : ℕ) : ℝ) * (Nat.choose n k : ℝ) := by
        exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm
      rw [pow_succ']
      linear_combination (p ^ k * q ^ (n - k) * p) * hch
    have hadd := binomial_sum_one p q hpq n
    calc
      ∑ m ∈ Finset.range (n + 1 + 1),
          (m : ℝ) * ((Nat.choose (n + 1) m : ℝ) * p ^ m * q ^ (n + 1 - m))
        = ∑ k ∈ Finset.range (n + 1),
            ((k + 1 : ℕ) : ℝ) *
              ((Nat.choose (n + 1) (k + 1) : ℝ) * p ^ (k + 1) * q ^ (n - k)) := by
            rw [Finset.sum_range_succ']
            simp only [Nat.cast_zero, zero_mul, add_zero]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Nat.succ_sub_succ]
      _ = ((n + 1 : ℕ) : ℝ) * p *
            ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * p ^ k * q ^ (n - k) := hsum
      _ = ((n + 1 : ℕ) : ℝ) * p := by rw [hadd, mul_one]

private lemma binomial_sum_sq_sub_mean (p q : ℝ) (hpq : p + q = 1) {n : ℕ} (hn : 2 ≤ n) :
    ∑ m ∈ Finset.range (n + 1),
        ((m : ℝ) - (n : ℝ) * p) ^ 2 * ((Nat.choose n m : ℝ) * p ^ m * q ^ (n - m)) =
      (n : ℝ) * p * q := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 := binomial_sum_one p q hpq (r + 2)
  have h2 := binomial_sum_first p q hpq (r + 2)
  have h3 :
      ∑ m ∈ Finset.range (r + 2 + 1),
          (m : ℝ) * ((m : ℝ) - 1) * ((Nat.choose (r + 2) m : ℝ) * p ^ m * q ^ (r + 2 - m)) =
        ((r + 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) * p ^ 2 := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hz0 : ((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) - 1) *
        ((Nat.choose (r + 2) 0 : ℝ) * p ^ 0 * q ^ (r + 2 - 0)) = 0 := by simp
    have hz1 : (((0 + 1 : ℕ) : ℝ) * (((0 + 1 : ℕ) : ℝ) - 1) *
        ((Nat.choose (r + 2) (0 + 1) : ℝ) * p ^ (0 + 1) * q ^ (r + 2 - (0 + 1)))) = 0 := by
      simp
    rw [hz0, hz1, add_zero, add_zero]
    have hsum :
        ∑ k ∈ Finset.range (r + 1),
            ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) *
              ((Nat.choose (r + 2) (k + 2) : ℝ) * p ^ (k + 2) * q ^ (r - k)) =
          ((r + 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) * p ^ 2 *
            ∑ k ∈ Finset.range (r + 1), (Nat.choose r k : ℝ) * p ^ k * q ^ (r - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hch1 : (Nat.choose (r + 2) (k + 2) : ℝ) * ((k + 2 : ℕ) : ℝ) =
          ((r + 2 : ℕ) : ℝ) * (Nat.choose (r + 1) (k + 1) : ℝ) := by
        exact_mod_cast (Nat.add_one_mul_choose_eq (r + 1) (k + 1)).symm
      have hch2 : (Nat.choose (r + 1) (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
          ((r + 1 : ℕ) : ℝ) * (Nat.choose r k : ℝ) := by
        exact_mod_cast (Nat.add_one_mul_choose_eq r k).symm
      have hk1 : (((k + 2 : ℕ) : ℝ) - 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      have hp2 : p ^ (k + 2) = p ^ k * p ^ 2 := by ring
      rw [hk1, hp2]
      calc
        ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) *
            ((Nat.choose (r + 2) (k + 2) : ℝ) * (p ^ k * p ^ 2) * q ^ (r - k))
          = (((Nat.choose (r + 2) (k + 2) : ℝ) * ((k + 2 : ℕ) : ℝ)) * ((k + 1 : ℕ) : ℝ)) *
              (p ^ k * p ^ 2 * q ^ (r - k)) := by ring
        _ = ((r + 2 : ℕ) : ℝ) * ((Nat.choose (r + 1) (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) *
              (p ^ k * p ^ 2 * q ^ (r - k)) := by rw [hch1]; ring
        _ = ((r + 2 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * (Nat.choose r k : ℝ)) *
              (p ^ k * p ^ 2 * q ^ (r - k)) := by rw [hch2]
        _ = ((r + 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) * p ^ 2 *
              ((Nat.choose r k : ℝ) * p ^ k * q ^ (r - k)) := by ring
    have hadd := binomial_sum_one p q hpq r
    have hrew : ∑ k ∈ Finset.range (r + 1),
          ((k + 1 + 1 : ℕ) : ℝ) * (((k + 1 + 1 : ℕ) : ℝ) - 1) *
            ((Nat.choose (r + 2) (k + 1 + 1) : ℝ) * p ^ (k + 1 + 1) * q ^ (r + 2 - (k + 1 + 1))) =
        ∑ k ∈ Finset.range (r + 1),
          ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) *
            ((Nat.choose (r + 2) (k + 2) : ℝ) * p ^ (k + 2) * q ^ (r - k)) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [show r + 2 - (k + 1 + 1) = r - k by omega]
    rw [hrew, hsum, hadd, mul_one]
  have hcomb :
      ∑ m ∈ Finset.range (r + 2 + 1),
          ((m : ℝ) - ((r + 2 : ℕ) : ℝ) * p) ^ 2 *
            ((Nat.choose (r + 2) m : ℝ) * p ^ m * q ^ (r + 2 - m)) =
        (∑ m ∈ Finset.range (r + 2 + 1),
            (m : ℝ) * ((m : ℝ) - 1) * ((Nat.choose (r + 2) m : ℝ) * p ^ m * q ^ (r + 2 - m))) +
          (1 - 2 * ((r + 2 : ℕ) : ℝ) * p) *
            (∑ m ∈ Finset.range (r + 2 + 1),
              (m : ℝ) * ((Nat.choose (r + 2) m : ℝ) * p ^ m * q ^ (r + 2 - m))) +
          (((r + 2 : ℕ) : ℝ) * p) ^ 2 *
            ∑ m ∈ Finset.range (r + 2 + 1),
              (Nat.choose (r + 2) m : ℝ) * p ^ m * q ^ (r + 2 - m) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [hcomb, h3, h2, h1]
  have hq : q = 1 - p := by linarith
  rw [hq]
  push_cast
  ring

/-- Logarithmic growth of the expected wet-day record count `E[K_n] / ln n → 1` for any dry-day
probability `0 ≤ q < 1` (`Draft_prl_sub.tex`, line 112). -/
theorem tendsto_integral_wetRecordCount_div_log
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {μf : Measure ℝ} [IsProbabilityMeasure μf] (hμf0 : μf (Set.Iic 0) = 0)
    [NullSingletonClass μf]
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = dryDayMixture q μf) :
    Tendsto (fun n : ℕ ↦ (∫ ω, (wetRecordCount (fun j ↦ X j ω) n : ℝ) ∂P) / Real.log (n : ℝ))
      atTop (nhds 1) := by
  let p : ℝ := 1 - q
  have hp : 0 < p := sub_pos.mpr hq1
  have hpq : p + q = 1 := sub_add_cancel 1 q
  let E : ℕ → ℝ := fun n ↦
    ∑ m ∈ Finset.range (n + 1),
      (Nat.choose n m : ℝ) * p ^ m * q ^ (n - m) * (harmonic m : ℝ)
  have heq : (fun n : ℕ ↦ (∫ ω, (wetRecordCount (fun j ↦ X j ω) n : ℝ) ∂P) / Real.log (n : ℝ)) =
      fun n : ℕ ↦ E n / Real.log (n : ℝ) := by
    funext n
    rw [integral_wetRecordCount_eq hq0 hq1 hμf0 hind hid hmap n]
  rw [heq]
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hharm_lim : Tendsto (fun n : ℕ ↦ (harmonic n : ℝ) / Real.log (n : ℝ)) atTop (nhds 1) := by
    have hsub : Tendsto (fun n : ℕ ↦ ((harmonic n : ℝ) - Real.log (n : ℝ)) / Real.log (n : ℝ))
        atTop (nhds 0) :=
      Real.tendsto_harmonic_sub_log.div_atTop hlog_top
    have h1 : Tendsto
        (fun n : ℕ ↦ (1 : ℝ) + ((harmonic n : ℝ) - Real.log (n : ℝ)) / Real.log (n : ℝ))
        atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add hsub
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hlog0 : Real.log (n : ℝ) ≠ 0 :=
      ne_of_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
    field_simp [hlog0]; ring
  let N₀ : ℕ := max 2 (Nat.ceil (2 / p))
  let lo : ℕ → ℝ := fun n ↦
    (1 - 4 * q / (p * (n : ℝ))) * (Real.log (p / 2) + Real.log (n : ℝ)) / Real.log (n : ℝ)
  have hlo_lim : Tendsto lo atTop (nhds 1) := by
    have hq_lim : Tendsto (fun n : ℕ ↦ 1 - 4 * q / (p * (n : ℝ))) atTop (nhds 1) := by
      have hden : Tendsto (fun n : ℕ ↦ p * (n : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.const_mul_atTop hp
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hden)
    have hlog_lim : Tendsto (fun n : ℕ ↦ (Real.log (p / 2) + Real.log (n : ℝ)) / Real.log (n : ℝ))
        atTop (nhds 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ Real.log (p / 2) / Real.log (n : ℝ) + 1) atTop (nhds 1) := by
        simpa using (tendsto_const_nhds.div_atTop hlog_top).add tendsto_const_nhds
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hlog0 : Real.log (n : ℝ) ≠ 0 :=
        ne_of_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
      field_simp [hlog0]
    simpa [lo, mul_div_assoc] using hq_lim.mul hlog_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hharm_lim ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop N₀,
        Filter.eventually_atTop.mpr ⟨Nat.ceil (4 * q / p) + 1, fun _ h ↦ h⟩] with n hn hn_q
    have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
    have hnp_ge1 : 1 ≤ (n : ℝ) * (p / 2) := by
      have hceil : 2 / p ≤ (n : ℝ) :=
        (Nat.le_ceil (2 / p)).trans (by exact_mod_cast le_trans (le_max_right _ _) hn)
      calc
        1 = (2 / p) * (p / 2) := by field_simp [hp.ne']
        _ ≤ (n : ℝ) * (p / 2) := by gcongr
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    let w : ℕ → ℝ := fun m ↦ (Nat.choose n m : ℝ) * p ^ m * q ^ (n - m)
    have hw_nn (m : ℕ) : 0 ≤ w m := by positivity
    have hw_sum : ∑ m ∈ Finset.range (n + 1), w m = 1 := binomial_sum_one p q hpq n
    let S_lo : Finset ℕ := (Finset.range (n + 1)).filter fun m ↦ (m : ℝ) < (n : ℝ) * (p / 2)
    let S_hi : Finset ℕ := (Finset.range (n + 1)).filter fun m ↦ (n : ℝ) * (p / 2) ≤ (m : ℝ)
    have hpart : ∀ g : ℕ → ℝ,
        ∑ m ∈ Finset.range (n + 1), g m = (∑ m ∈ S_lo, g m) + ∑ m ∈ S_hi, g m := fun g ↦ by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1))
        (fun m ↦ (m : ℝ) < (n : ℝ) * (p / 2)) g]
      congr 1; refine Finset.sum_congr (by ext m; simp [S_hi, not_lt]) fun _ _ ↦ rfl
    have hSlo_le : ∑ m ∈ S_lo, w m ≤ 4 * q / (p * (n : ℝ)) := by
      have hhalf_pos : 0 < ((n : ℝ) * (p / 2)) ^ 2 := by positivity
      have hcheb : ∑ m ∈ S_lo, w m * ((n : ℝ) * (p / 2)) ^ 2 ≤ (n : ℝ) * p * q := by
        calc
          ∑ m ∈ S_lo, w m * ((n : ℝ) * (p / 2)) ^ 2
            ≤ ∑ m ∈ S_lo, ((m : ℝ) - (n : ℝ) * p) ^ 2 * w m := by
              refine Finset.sum_le_sum fun m hm ↦ ?_
              have hm' : (m : ℝ) < (n : ℝ) * (p / 2) := (Finset.mem_filter.mp hm).2
              have hdiff : (n : ℝ) * (p / 2) < (n : ℝ) * p - (m : ℝ) := by linarith
              have hsq : ((n : ℝ) * (p / 2)) ^ 2 ≤ ((m : ℝ) - (n : ℝ) * p) ^ 2 := by nlinarith
              rw [mul_comm (w m)]; exact mul_le_mul_of_nonneg_right hsq (hw_nn m)
          _ ≤ ∑ m ∈ Finset.range (n + 1), ((m : ℝ) - (n : ℝ) * p) ^ 2 * w m :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
                mul_nonneg (sq_nonneg _) (hw_nn _)
          _ = (n : ℝ) * p * q := binomial_sum_sq_sub_mean p q hpq hn2
      rw [← Finset.sum_mul] at hcheb
      have hdiv := (le_div_iff₀ hhalf_pos).mpr hcheb
      refine hdiv.trans_eq ?_
      field_simp [hp.ne', hn_pos.ne']
      ring
    have hShi_ge : 1 - 4 * q / (p * (n : ℝ)) ≤ ∑ m ∈ S_hi, w m := by
      have h1 := hpart w
      linarith
    have hlog_eq : Real.log ((n : ℝ) * (p / 2)) = Real.log (p / 2) + Real.log (n : ℝ) := by
      rw [mul_comm, Real.log_mul (by positivity) hn_pos.ne']
    have hE_ge : (1 - 4 * q / (p * (n : ℝ))) * (Real.log (p / 2) + Real.log (n : ℝ)) ≤ E n := by
      have h1 : ∑ m ∈ S_hi, w m * Real.log ((n : ℝ) * (p / 2)) ≤
          ∑ m ∈ S_hi, w m * (harmonic m : ℝ) := by
        refine Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left ?_ (hw_nn m)
        have hm' : (n : ℝ) * (p / 2) ≤ (m : ℝ) := (Finset.mem_filter.mp hm).2
        have hm1 : (n : ℝ) * (p / 2) ≤ (m : ℝ) + 1 := by linarith
        exact le_trans (Real.log_le_log (by linarith) hm1) (log_add_one_le_harmonic m)
      have h2 : ∑ m ∈ S_hi, w m * (harmonic m : ℝ) ≤ E n := by
        dsimp only [E]
        rw [hpart fun m ↦ w m * (harmonic m : ℝ)]
        have hnn : 0 ≤ ∑ m ∈ S_lo, w m * (harmonic m : ℝ) :=
          Finset.sum_nonneg fun m _ ↦
            mul_nonneg (hw_nn m) (by simpa using harmonic_mono (Nat.zero_le m))
        linarith
      rw [← Finset.sum_mul, hlog_eq] at h1
      have hlog_nn : 0 ≤ Real.log (p / 2) + Real.log (n : ℝ) := by
        rw [← hlog_eq]
        exact Real.log_nonneg hnp_ge1
      calc
        (1 - 4 * q / (p * (n : ℝ))) * (Real.log (p / 2) + Real.log (n : ℝ))
          ≤ (∑ m ∈ S_hi, w m) * (Real.log (p / 2) + Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hShi_ge hlog_nn
        _ ≤ E n := le_trans h1 h2
    exact (div_le_div_iff_of_pos_right hlog_pos).mpr hE_ge
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hlog_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    refine div_le_div_of_nonneg_right ?_ hlog_pos.le
    calc
      E n ≤ ∑ m ∈ Finset.range (n + 1),
            (Nat.choose n m : ℝ) * p ^ m * q ^ (n - m) * (harmonic n : ℝ) := by
          refine Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left
            (harmonic_mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))) (by positivity)
      _ = (harmonic n : ℝ) := by
          rw [← Finset.sum_mul, binomial_sum_one p q hpq n, one_mul]

end Papers.arxiv_2610_23217
