module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Brutsche, Lukas Riepl, "Sharp
   adaptive nonparametric testing for constant volatility", arXiv:2604.25668,
   https://arxiv.org/abs/2604.25668. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25668.Defs
public import Mathlib.Probability.BrownianMotion.Basic
public import PaperLib.Probability.StochasticIntegration.WienerIntegral.Basic
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Basic
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Observation Law, Wiener Realization, and Likelihood Ratios

Distributional properties of `obsMeasure z₀ σ n` for `dZ_t = σ(t) dW_t`: variance positivity,
continuous-time Wiener realization, increment independence and chi-squared laws, constant-volatility
moments, null scale/shift invariance, and likelihood ratios.

## Main declarations

* `Papers.«arxiv-2604.25668».IsValidVolatility.unitL2Sq_pos`, `intervalVar_pos`, `sum_intervalVar`,
  `Papers.«arxiv-2604.25668».isProbabilityMeasure_obsMeasure`.
* `Papers.«arxiv-2604.25668».gridPointNNReal`, `wienerIntegrand`,
  `hasLaw_discreteGrid_wienerIntegral`, `hasLaw_discreteGrid_wienerIntegral_const`.
* `Papers.«arxiv-2604.25668».hasLaw_discreteIncrement_obsMeasure`, `stdIncrement`,
  `hasLaw_stdIncrement_obsMeasure`, `hasLaw_estConstVarSq_const`, `integral_estConstVarSq_const`,
  `integral_estConstVarSq_sub_sq_const`, `integral_pow_four_discreteIncrement_const`.
* `Papers.«arxiv-2604.25668».map_localStat_estConstVarSq_const`,
  `obsMeasure_map_localStat_const`, `obsMeasure_map_multiscaleStat_const`.
* `Papers.«arxiv-2604.25668».cellAvgSq`, `weightedEstConstVarSq`, `obsMeasure_map_sqIncrements_eq`,
  `likRatio`, `obsMeasure_eq_withDensity_likRatio`,
  `integral_likRatio_mul_of_depends_on_increments`.

## Source correspondence

* `arXiv:2604.25668` (`Volatility_testing.tex`, L200–265, L528–555, L694–710, L827–845).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal ENNReal Real InnerProductSpace

namespace Papers.arxiv_2604_25668

/-! ### Grid interval variances and probability measure instance -/

private lemma gridPoint_zero (n : ℕ) : gridPoint n 0 = 0 := by simp [gridPoint_def]
private lemma gridPoint_nonneg (n k : ℕ) : 0 ≤ gridPoint n k := by rw [gridPoint_def]; positivity
private lemma gridPoint_mono {n a b : ℕ} (h : a ≤ b) : gridPoint n a ≤ gridPoint n b := by
  rw [gridPoint_def, gridPoint_def]; gcongr
private lemma gridPoint_le_one {n k : ℕ} (hk : k ≤ n) : gridPoint n k ≤ 1 := by
  rw [gridPoint_def]; exact div_le_one_of_le₀ (by exact_mod_cast hk) (Nat.cast_nonneg n)
private lemma Ioc_gridPoint_subset_Ioc_zero_one {n : ℕ} (k : Fin n) :
    Ioc (gridPoint n k) (gridPoint n (k + 1)) ⊆ Ioc (0 : ℝ) 1 := fun _ hs ↦
  ⟨(gridPoint_nonneg n k).trans_lt hs.1, hs.2.trans (gridPoint_le_one k.isLt)⟩

/-- Real-valued expression for the grid cell variance `intervalVar σ n k`. -/
theorem coe_intervalVar (σ : ℝ → ℝ) (n : ℕ) (k : Fin n) :
    (intervalVar σ n k : ℝ) = ∫ s in Ioc (gridPoint n k) (gridPoint n (k + 1)), (σ s) ^ 2 :=
  intervalVar_def σ n k ▸
    Real.coe_toNNReal _ (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _)

/-- On a constant volatility function `c`, each grid interval variance equals `c ^ 2 / n`. -/
theorem intervalVar_const (c : ℝ) (n : ℕ) (k : Fin n) :
    (intervalVar (fun _ ↦ c) n k : ℝ) = c ^ 2 / (n : ℝ) := by
  rw [coe_intervalVar, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (gridPoint_mono (Nat.le_succ k))),
    gridPoint_def, gridPoint_def]; push_cast; ring

/-- Every strictly positive constant volatility function is valid. -/
theorem IsValidVolatility.const {c : ℝ} (hc : 0 < c) : IsValidVolatility (fun _ ↦ c) :=
  isValidVolatility_iff.mpr
    ⟨measurable_const, fun _ _ ↦ hc, integrableOn_const (hs := measure_Ioc_lt_top.ne)⟩

private lemma setIntegral_sq_pos_of_Ioc {σ : ℝ → ℝ} (hσ : IsValidVolatility σ) {a b : ℝ}
    (hab : a < b) (hsub : Ioc a b ⊆ Ioc (0 : ℝ) 1) : 0 < ∫ s in Ioc a b, (σ s) ^ 2 := by
  rw [isValidVolatility_iff] at hσ
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
    (hσ.2.2.mono_set hsub)]
  exact lt_of_lt_of_le (by rw [Real.volume_Ioc, ENNReal.ofReal_pos, sub_pos]; exact hab)
    (measure_mono fun s hs ↦ ⟨pow_ne_zero 2 (hσ.2.1 s (Ioc_subset_Icc_self (hsub hs))).ne', hs⟩)

/-- For valid `σ`, the total `L²([0, 1])` energy `unitL2Sq σ` is strictly positive. -/
theorem IsValidVolatility.unitL2Sq_pos {σ : ℝ → ℝ} (hσ : IsValidVolatility σ) : 0 < unitL2Sq σ :=
  unitL2Sq_def σ ▸ setIntegral_sq_pos_of_Ioc hσ zero_lt_one Subset.rfl

/-- For valid `σ` and `k : Fin n`, `intervalVar σ n k` is strictly positive. -/
theorem IsValidVolatility.intervalVar_pos {σ : ℝ → ℝ} (hσ : IsValidVolatility σ)
    {n : ℕ} (k : Fin n) : 0 < intervalVar σ n k := by
  have _ := Nat.zero_lt_of_lt k.isLt; rw [← NNReal.coe_pos, coe_intervalVar]
  refine setIntegral_sq_pos_of_Ioc hσ ?_ (Ioc_gridPoint_subset_Ioc_zero_one k)
  rw [gridPoint_def, gridPoint_def]
  exact div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self (k : ℕ)) (by positivity)

/-- For valid `σ` and `n ≥ 1`, the cell variances sum to `unitL2Sq σ`. -/
theorem IsValidVolatility.sum_intervalVar {σ : ℝ → ℝ} (hσ : IsValidVolatility σ)
    {n : ℕ} (hn : 1 ≤ n) : ∑ k : Fin n, (intervalVar σ n k : ℝ) = unitL2Sq σ := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [isValidVolatility_iff] at hσ; simp_rw [coe_intervalVar]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ ∫ s in Ioc (gridPoint n k) (gridPoint n (k + 1)),
      (σ s) ^ 2), Finset.sum_congr rfl fun k _ ↦
      (intervalIntegral.integral_of_le (gridPoint_mono (Nat.le_succ k))).symm,
    intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (gridPoint_mono (Nat.le_succ k))).mpr
        (hσ.2.2.mono_set (Ioc_gridPoint_subset_Ioc_zero_one ⟨k, hk⟩)),
    gridPoint_zero, show gridPoint n n = 1 by simp [gridPoint_def, hn0],
    intervalIntegral.integral_of_le zero_le_one, unitL2Sq_def]

/-- The discrete observation law `obsMeasure z₀ σ n` is a probability measure. -/
@[instance] theorem isProbabilityMeasure_obsMeasure (z₀ : ℝ) (σ : ℝ → ℝ) (n : ℕ) :
    IsProbabilityMeasure (obsMeasure z₀ σ n) :=
  obsMeasure_def z₀ σ n ▸ (Measure.isProbabilityMeasure_map_iff
    (gridPartialSumEquiv n).measurable.aemeasurable).mpr inferInstance

/-! ### Continuous-time Wiener realization -/

/-- The `k`-th grid point `k / n` as a nonnegative real `ℝ≥0`. -/
def gridPointNNReal (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) / (n : ℝ≥0)
lemma gridPointNNReal_def (n k : ℕ) : gridPointNNReal n k = (k : ℝ≥0) / (n : ℝ≥0) := (rfl)
@[simp] theorem coe_gridPointNNReal (n k : ℕ) : (gridPointNNReal n k : ℝ) = gridPoint n k := by
  rw [gridPointNNReal_def, gridPoint_def]; simp

private lemma measurePreserving_coe_timeMeasure_one :
    MeasurePreserving ((↑) : ℝ≥0 → ℝ) (timeMeasure 1) (volume.restrict (Ioc (0 : ℝ) 1)) :=
  ⟨by fun_prop, by
    ext s hs; rw [Measure.map_apply (by fun_prop) hs,
      timeMeasure_apply 1 (hs.preimage NNReal.continuous_coe.measurable), Measure.restrict_apply hs]
    congr 1; ext x; simp only [mem_image, mem_inter_iff, mem_preimage, mem_Ioc]
    exact ⟨by rintro ⟨_, h, rfl⟩; exact h, fun ⟨hx1, hx2⟩ ↦ ⟨⟨x, hx2.1.le⟩, ⟨hx1, hx2⟩, rfl⟩⟩⟩

/-- The `L²(timeMeasure 1)` integrand `s ↦ 1_{(0, t]}(s) σ(s)` for the Wiener realization. -/
def wienerIntegrand (σ : ℝ → ℝ) (t : ℝ) : Lp ℝ 2 (timeMeasure 1) :=
  @dite _ (MemLp (fun s : ℝ≥0 ↦ (Ioc (0 : ℝ) t).indicator σ (s : ℝ)) 2 (timeMeasure 1))
    (Classical.propDecidable _) (fun h ↦ h.toLp _) (fun _ ↦ 0)

section Wiener
variable {σ : ℝ → ℝ} (hσm : AEStronglyMeasurable σ (volume.restrict (Ioc (0 : ℝ) 1)))
  (hσ2 : IntegrableOn (fun s ↦ (σ s) ^ 2) (Ioc (0 : ℝ) 1) volume)
include hσm hσ2

private lemma memLp_indicator_timeMeasure (t : ℝ) :
    MemLp (fun s : ℝ≥0 ↦ (Ioc (0 : ℝ) t).indicator σ (s : ℝ)) 2 (timeMeasure 1) :=
  (((memLp_two_iff_integrable_sq (hσm.indicator measurableSet_Ioc)).mpr
    (hσ2.mono' ((hσm.indicator measurableSet_Ioc).pow 2) <| ae_of_all _ fun s ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      by_cases hs : s ∈ Ioc (0 : ℝ) t <;> simp [hs, sq_nonneg]))).comp_measurePreserving
    measurePreserving_coe_timeMeasure_one

private lemma wienerIntegrand_coeFn (t : ℝ) :
    ⇑(wienerIntegrand σ t) =ᵐ[timeMeasure 1] fun s : ℝ≥0 ↦ (Ioc (0 : ℝ) t).indicator σ (s : ℝ) :=
  let hm := memLp_indicator_timeMeasure hσm hσ2 t
  (show wienerIntegrand σ t = hm.toLp _ by simp [wienerIntegrand, hm]) ▸ hm.coeFn_toLp

private lemma wienerIntegrand_sub_coeFn {n : ℕ} (k : Fin n) :
    ⇑(wienerIntegrand σ (gridPoint n k.succ) - wienerIntegrand σ (gridPoint n k.castSucc))
      =ᵐ[timeMeasure 1]
        fun s : ℝ≥0 ↦ (Ioc (gridPoint n k) (gridPoint n (k + 1))).indicator σ (s : ℝ) := by
  filter_upwards [Lp.coeFn_sub (wienerIntegrand σ (gridPoint n k.succ)) _,
    wienerIntegrand_coeFn hσm hσ2 (gridPoint n k.succ),
    wienerIntegrand_coeFn hσm hσ2 (gridPoint n k.castSucc)] with s hs h1 h0
  rw [hs, Pi.sub_apply, h1, h0]; simp only [Fin.val_succ, Fin.val_castSucc]
  have _ := gridPoint_nonneg n k; have _ := gridPoint_mono (n := n) (Nat.le_succ k)
  by_cases h1' : 0 < (s : ℝ) <;> by_cases h2' : (s : ℝ) ≤ gridPoint n k <;>
    by_cases h3' : (s : ℝ) ≤ gridPoint n (k + 1) <;> simp_all [indicator, mem_Ioc]; linarith

private lemma inner_wienerIntegrand_sub_eq_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ⟪wienerIntegrand σ (gridPoint n i.succ) - wienerIntegrand σ (gridPoint n i.castSucc),
      wienerIntegrand σ (gridPoint n j.succ) -
        wienerIntegrand σ (gridPoint n j.castSucc)⟫_ℝ = 0 := by
  have hdisj : Disjoint (Ioc (gridPoint n i) (gridPoint n (i + 1)))
      (Ioc (gridPoint n j) (gridPoint n (j + 1))) :=
    (lt_or_gt_of_ne (Fin.val_ne_of_ne hij)).elim
      (fun h ↦ disjoint_left.mpr fun _ h1 h2 ↦ h2.1.not_ge (h1.2.trans (gridPoint_mono h)))
      fun h ↦ disjoint_left.mpr fun _ h1 h2 ↦ h1.1.not_ge (h2.2.trans (gridPoint_mono h))
  rw [L2.inner_def]; refine (integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_).trans (by simp)
  filter_upwards [wienerIntegrand_sub_coeFn hσm hσ2 i,
    wienerIntegrand_sub_coeFn hσm hσ2 j] with s hi hj
  rw [hi, hj]; simp only [RCLike.inner_apply, conj_trivial]
  by_cases hsi : (s : ℝ) ∈ Ioc (gridPoint n i) (gridPoint n (i + 1))
  · simp [disjoint_left.mp hdisj hsi]
  · simp [hsi]

private lemma nnnorm_sq_wienerIntegrand_sub {n : ℕ} (k : Fin n) :
    ‖wienerIntegrand σ (gridPoint n k.succ) - wienerIntegrand σ (gridPoint n k.castSucc)‖₊ ^ 2 =
      intervalVar σ n k := by
  ext; rw [NNReal.coe_pow, coe_nnNorm, ← real_inner_self_eq_norm_sq, L2.inner_def, coe_intervalVar]
  refine (integral_congr_ae (g := fun s : ℝ≥0 ↦
      (Ioc (gridPoint n k) (gridPoint n (k + 1))).indicator (fun x ↦ (σ x) ^ 2) (s : ℝ)) ?_).trans
    (by rw [measurePreserving_coe_timeMeasure_one.integral_comp
        NNReal.isClosedEmbedding_coe.measurableEmbedding _,
      setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_gridPoint_subset_Ioc_zero_one k)])
  filter_upwards [wienerIntegrand_sub_coeFn hσm hσ2 k] with s hk
  rw [hk]; simp only [RCLike.inner_apply, conj_trivial, ← sq]
  by_cases hs : (s : ℝ) ∈ Ioc (gridPoint n k) (gridPoint n (k + 1)) <;> simp [hs]
end Wiener

private lemma hasGaussianLaw_pi_wienerIntegralL2 {Ω : Type*} [MeasurableSpace Ω]
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsPreBrownianReal W P) {n : ℕ}
    (f : Fin n → Lp ℝ 2 (timeMeasure 1)) :
    HasGaussianLaw (fun ω k ↦ hW.wienerIntegralL2 1 (f k) ω) P := by
  have _ := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hae : AEMeasurable (fun ω k ↦ hW.wienerIntegralL2 1 (f k) ω) P :=
    .of_eval fun k ↦ (Lp.stronglyMeasurable _).aemeasurable
  refine ⟨hae, isGaussian_of_map_eq_gaussianReal fun L ↦ ?_⟩
  let g : Lp ℝ 2 (timeMeasure 1) := ∑ k : Fin n, L (Pi.single k 1) • f k; refine ⟨0, ‖g‖₊ ^ 2, ?_⟩
  have hL_ae : L ∘ (fun ω k ↦ hW.wienerIntegralL2 1 (f k) ω) =ᵐ[P] ⇑(hW.wienerIntegralL2 1 g) := by
    rw [show hW.wienerIntegralL2 1 g = ∑ k : Fin n, L (Pi.single k 1) • hW.wienerIntegralL2 1 (f k)
      from by simp [g, map_sum, map_smul]]
    filter_upwards [Lp.coeFn_finsetSum (s := Finset.univ)
      (fun k ↦ L (Pi.single k 1) • hW.wienerIntegralL2 1 (f k)), Filter.eventually_all.2 fun k ↦
        Lp.coeFn_smul (L (Pi.single k 1)) (hW.wienerIntegralL2 1 (f k))] with ω h1 h2
    rw [Function.comp_apply, h1, Finset.sum_apply, show (fun k ↦ hW.wienerIntegralL2 1 (f k) ω) =
      ∑ k : Fin n, (hW.wienerIntegralL2 1 (f k) ω) • Pi.single k (1 : ℝ) from by
        ext j; simp [Finset.sum_apply, Pi.single_apply], map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [h2 k, mul_comm]
  rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hae,
    Measure.map_congr hL_ae, (hW.hasLaw_wienerIntegralL2 1 g).map_eq]

/-- **Continuous-time Wiener realization** of `obsMeasure z₀ σ n` via `j ↦ z₀ + ∫_0^{j/n} σ dW`. -/
theorem hasLaw_discreteGrid_wienerIntegral {Ω : Type*} [MeasurableSpace Ω]
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsPreBrownianReal W P) (z₀ : ℝ) {σ : ℝ → ℝ}
    (hσm : AEStronglyMeasurable σ (volume.restrict (Ioc (0 : ℝ) 1)))
    (hσ2 : IntegrableOn (fun s ↦ (σ s) ^ 2) (Ioc (0 : ℝ) 1) volume) (n : ℕ) :
    HasLaw (fun ω (j : Fin (n + 1)) ↦
        z₀ + hW.wienerIntegralL2 1 (wienerIntegrand σ (gridPoint n j)) ω)
      (obsMeasure z₀ σ n) P := by
  have _ := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Y : Ω → Fin (n + 1) → ℝ :=
    fun ω j ↦ z₀ + hW.wienerIntegralL2 1 (wienerIntegrand σ (gridPoint n j)) ω
  let d : Fin n → Lp ℝ 2 (timeMeasure 1) :=
    fun k ↦ wienerIntegrand σ (gridPoint n k.succ) - wienerIntegrand σ (gridPoint n k.castSucc)
  have hz0 : wienerIntegrand σ (gridPoint n 0) = 0 := by
    rw [gridPoint_zero]; refine Lp.ext ?_; filter_upwards
      [wienerIntegrand_coeFn hσm hσ2 0, Lp.coeFn_zero ℝ 2 (timeMeasure 1)] with s h1 h2
    rw [h1, h2]; simp
  have hY0 : HasLaw (fun ω ↦ Y ω 0) (Measure.dirac z₀) P := hasLaw_dirac_of_ae_eq <| by
    filter_upwards [(congrArg (hW.wienerIntegralL2 1) hz0).trans (map_zero _) ▸
      Lp.coeFn_zero ℝ 2 P] with ω hω; simp [Y, hω]
  have hinc : ∀ k : Fin n,
      (fun ω ↦ discreteIncrement (Y ω) k) =ᵐ[P] ⇑(hW.wienerIntegralL2 1 (d k)) := fun k ↦ by
    filter_upwards [Lp.coeFn_sub (hW.wienerIntegralL2 1 (wienerIntegrand σ (gridPoint n k.succ)))
      _] with ω hω; dsimp only [d]; rw [map_sub, hω, Pi.sub_apply]; simp [Y, discreteIncrement_def]
  have hlaw_d : ∀ k : Fin n,
      HasLaw (fun ω ↦ discreteIncrement (Y ω) k) (gaussianReal 0 (intervalVar σ n k)) P := fun k ↦
    ((nnnorm_sq_wienerIntegrand_sub hσm hσ2 k) ▸ hW.hasLaw_wienerIntegralL2 1 (d k)).congr (hinc k)
  have hindep_d : iIndepFun (fun (k : Fin n) ω ↦ discreteIncrement (Y ω) k) P :=
    ((hasGaussianLaw_pi_wienerIntegralL2 hW d).iIndepFun_of_covariance_eq_zero fun i j hij ↦ by
      rw [hW.covariance_wienerIntegralL2 1 (d i) (d j)]
      exact inner_wienerIntegrand_sub_eq_zero hσm hσ2 hij).congr fun k ↦ (hinc k).symm
  have hpair : HasLaw (fun ω ↦ (gridPartialSumEquiv n).symm (Y ω)) ((Measure.dirac z₀).prod
      (Measure.pi fun k : Fin n ↦ gaussianReal 0 (intervalVar σ n k))) P := by
    simpa only [gridPartialSumEquiv_symm_apply] using ((indepFun_const_left z₀ _).congr
      hY0.ae_eq_of_dirac.symm .rfl).hasLaw_prod hY0 (hindep_d.hasLaw_pi hlaw_d)
  change HasLaw Y (obsMeasure z₀ σ n) P
  rw [show Y = (gridPartialSumEquiv n) ∘ (fun ω ↦ (gridPartialSumEquiv n).symm (Y ω)) from by
      ext ω j; simp only [Function.comp_apply, MeasurableEquiv.apply_symm_apply], obsMeasure_def]
  exact HasLaw.comp ⟨(gridPartialSumEquiv n).measurable.aemeasurable, rfl⟩ hpair

/-- Constant-volatility realization: `j ↦ z₀ + c * W (j / n)` has law `obsMeasure z₀ c n`. -/
theorem hasLaw_discreteGrid_wienerIntegral_const {Ω : Type*} [MeasurableSpace Ω]
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsPreBrownianReal W P) (z₀ c : ℝ) (n : ℕ) :
    HasLaw (fun ω (j : Fin (n + 1)) ↦ z₀ + c * W (gridPointNNReal n j) ω)
      (obsMeasure z₀ (fun _ ↦ c) n) P := by
  refine (hasLaw_discreteGrid_wienerIntegral hW z₀ (σ := fun _ ↦ c)
    aestronglyMeasurable_const (integrableOn_const (hs := measure_Ioc_lt_top.ne)) n).congr ?_
  have hcoord : ∀ j : Fin (n + 1), (fun ω ↦ z₀ +
      hW.wienerIntegralL2 1 (wienerIntegrand (fun _ ↦ c) (gridPoint n j)) ω) =ᵐ[P]
        fun ω ↦ z₀ + c * W (gridPointNNReal n j) ω := fun j ↦ by
    have h1 : wienerIntegrand (fun _ ↦ c) (gridPoint n j) = indicatorConstLp 2
        (s := Ioc 0 (gridPointNNReal n j)) measurableSet_Ioc (measure_ne_top _ _) c := by
      refine Lp.ext ?_; filter_upwards [wienerIntegrand_coeFn (σ := fun _ ↦ c)
          aestronglyMeasurable_const (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          (gridPoint n j), indicatorConstLp_coeFn (μ := timeMeasure 1) (p := 2)
          (hs := measurableSet_Ioc) (hμs := measure_ne_top _ _) (c := c)] with s h1 h2
      rw [h1, h2]; by_cases hs : (0 : ℝ≥0) < s ∧ s ≤ gridPointNNReal n j <;>
        simp [hs, mem_Ioc, NNReal.coe_pos, ← coe_gridPointNNReal, NNReal.coe_le_coe]
    have hle1 : gridPointNNReal n j ≤ 1 := NNReal.coe_le_coe.mp <|
      coe_gridPointNNReal n j ▸ gridPoint_le_one (Nat.lt_succ_iff.mp j.isLt)
    rw [show hW.wienerIntegralL2 1 (wienerIntegrand (fun _ ↦ c) (gridPoint n j)) =
        c • hW.toL2 (gridPointNNReal n j) from by
      rw [h1, hW.wienerIntegralL2_indicatorConstLp_Ioc_of_le 1 (zero_le : (0 : ℝ≥0) ≤ _),
        min_eq_left hle1, min_eq_left (zero_le : (0 : ℝ≥0) ≤ 1), hW.toL2_zero, sub_zero]]
    filter_upwards [Lp.coeFn_smul c (hW.toL2 (gridPointNNReal n j)),
      hW.coeFn_toL2 (gridPointNNReal n j)] with ω hs1 hs2
    simp only [Pi.smul_apply, smul_eq_mul] at hs1; rw [hs1, hs2]
  filter_upwards [Filter.eventually_all.2 hcoord] with ω hω; funext j; exact (hω j).symm

/-! ### Discrete increments, standardization, chi-squared laws, and moments -/

/-- `discreteIncrement` is measurable on `Fin (n + 1) → ℝ`. -/
@[fun_prop] theorem measurable_discreteIncrement {n : ℕ} :
    Measurable (discreteIncrement (n := n)) := Measurable.of_eval fun k ↦ by
  simp only [discreteIncrement_def]; exact (measurable_pi_apply k.succ).sub (measurable_pi_apply _)

/-- Under `obsMeasure z₀ σ n`, `discreteIncrement` has centered product Gaussian law. -/
theorem hasLaw_discreteIncrement_obsMeasure (z₀ : ℝ) (σ : ℝ → ℝ) (n : ℕ) :
    HasLaw discreteIncrement
      (Measure.pi fun k : Fin n ↦ gaussianReal 0 (intervalVar σ n k)) (obsMeasure z₀ σ n) :=
  ⟨measurable_discreteIncrement.aemeasurable, by
    rw [obsMeasure_def, Measure.map_map measurable_discreteIncrement
        (gridPartialSumEquiv n).measurable,
      show discreteIncrement ∘ (gridPartialSumEquiv n) = Prod.snd from by
        ext p k; exact discreteIncrement_gridPartialSumEquiv n p.1 p.2 k, Measure.map_snd_prod]
    simp⟩

/-- Each `discreteIncrement · k` has law `gaussianReal 0 (intervalVar σ n k)`. -/
theorem hasLaw_discreteIncrement_eval_obsMeasure (z₀ : ℝ) (σ : ℝ → ℝ) (n : ℕ) (k : Fin n) :
    HasLaw (fun z ↦ discreteIncrement z k)
      (gaussianReal 0 (intervalVar σ n k)) (obsMeasure z₀ σ n) :=
  (measurePreserving_eval _ k).hasLaw.comp (hasLaw_discreteIncrement_obsMeasure z₀ σ n)

/-- The discrete increments are mutually independent under `obsMeasure z₀ σ n`. -/
theorem iIndepFun_discreteIncrement_obsMeasure (z₀ : ℝ) (σ : ℝ → ℝ) (n : ℕ) :
    iIndepFun (fun (k : Fin n) z ↦ discreteIncrement z k) (obsMeasure z₀ σ n) :=
  (iIndepFun_iff_hasLaw_pi_pi (hasLaw_discreteIncrement_eval_obsMeasure z₀ σ n)).mpr
    (hasLaw_discreteIncrement_obsMeasure z₀ σ n)

private lemma hasLaw_comp_discreteIncrement_pi {z₀ : ℝ} {σ : ℝ → ℝ} {n : ℕ}
    (g : Fin n → ℝ → ℝ) (hg : ∀ k, Measurable (g k)) :
    HasLaw (fun z (k : Fin n) ↦ g k (discreteIncrement z k))
      (Measure.pi fun k : Fin n ↦ (gaussianReal 0 (intervalVar σ n k)).map (g k))
      (obsMeasure z₀ σ n) :=
  HasLaw.comp ⟨(Measurable.of_eval fun k ↦ (hg k).comp (measurable_pi_apply k)).aemeasurable,
    Measure.pi_map_pi (f := g) fun k ↦ (hg k).aemeasurable⟩
    (hasLaw_discreteIncrement_obsMeasure z₀ σ n)

private lemma hasLaw_mul_discreteIncrement {z₀ : ℝ} {σ : ℝ → ℝ} {n : ℕ} (a : Fin n → ℝ)
    (ha : ∀ k : Fin n, a k ^ 2 * (intervalVar σ n k : ℝ) = 1) :
    HasLaw (fun z (k : Fin n) ↦ a k * discreteIncrement z k)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) (obsMeasure z₀ σ n) := by
  have hl := hasLaw_comp_discreteIncrement_pi (z₀ := z₀) (σ := σ) (n := n)
    (fun k x ↦ a k * x) (fun k ↦ measurable_const_mul _)
  convert hl using 2; funext k; rw [gaussianReal_map_const_mul, mul_zero]; congr 1; ext
  simpa [NNReal.coe_mul, NNReal.coe_mk] using (ha k).symm

/-- Standardized increment `ΔZ_k / √(intervalVar σ n k)` on the discrete grid. -/
def stdIncrement (σ : ℝ → ℝ) (n : ℕ) (z : Fin (n + 1) → ℝ) (k : Fin n) : ℝ :=
  discreteIncrement z k / √(intervalVar σ n k)
lemma stdIncrement_def (σ : ℝ → ℝ) (n : ℕ) (z : Fin (n + 1) → ℝ) (k : Fin n) :
    stdIncrement σ n z k = discreteIncrement z k / √(intervalVar σ n k) := (rfl)

/-- `stdIncrement σ n` is measurable. -/
@[fun_prop] theorem measurable_stdIncrement (σ : ℝ → ℝ) (n : ℕ) : Measurable (stdIncrement σ n) :=
  Measurable.of_eval fun k ↦ by
    simp only [stdIncrement_def]
    exact ((measurable_pi_apply k).comp measurable_discreteIncrement).div_const _

/-- For valid `σ`, `stdIncrement σ n` has law `Measure.pi fun _ ↦ gaussianReal 0 1`. -/
theorem hasLaw_stdIncrement_obsMeasure {σ : ℝ → ℝ} (hσ : IsValidVolatility σ) (z₀ : ℝ) (n : ℕ) :
    HasLaw (stdIncrement σ n)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) (obsMeasure z₀ σ n) := by
  rw [show stdIncrement σ n = fun z (k : Fin n) ↦ (√(intervalVar σ n k))⁻¹ * discreteIncrement z k
    from by ext z k; rw [stdIncrement_def, div_eq_inv_mul]]
  refine hasLaw_mul_discreteIncrement _ fun k ↦ ?_
  have hpos : 0 < (intervalVar σ n k : ℝ) := hσ.intervalVar_pos k
  rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-- For valid `σ`, the standardized increments are mutually independent. -/
theorem iIndepFun_stdIncrement_obsMeasure {σ : ℝ → ℝ} (hσ : IsValidVolatility σ)
    (z₀ : ℝ) (n : ℕ) :
    iIndepFun (fun (k : Fin n) z ↦ stdIncrement σ n z k) (obsMeasure z₀ σ n) :=
  (iIndepFun_iff_hasLaw_pi_pi fun k ↦ (measurePreserving_eval _ k).hasLaw.comp
    (hasLaw_stdIncrement_obsMeasure hσ z₀ n)).mpr (hasLaw_stdIncrement_obsMeasure hσ z₀ n)

/-- Under constant `c ≠ 0`, `k ↦ (√n / c) * ΔZ_k` has law `Measure.pi (gaussianReal 0 1)`. -/
theorem hasLaw_pi_scaledIncrement_const (z₀ : ℝ) {c : ℝ} (hc : c ≠ 0) (n : ℕ) :
    HasLaw (fun z (k : Fin n) ↦ (√(n : ℝ) / c) * discreteIncrement z k)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) (obsMeasure z₀ (fun _ ↦ c) n) := by
  refine hasLaw_mul_discreteIncrement (fun _ ↦ √(n : ℝ) / c) fun k ↦ ?_
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt k.isLt).ne'
  rw [intervalVar_const, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; field_simp

/-- Under constant `c ≠ 0`, `k ↦ (√n / c) * ΔZ_k` are mutually independent. -/
theorem iIndepFun_scaledIncrement_const (z₀ : ℝ) {c : ℝ} (hc : c ≠ 0) (n : ℕ) :
    iIndepFun (fun (k : Fin n) z ↦ (√(n : ℝ) / c) * discreteIncrement z k)
      (obsMeasure z₀ (fun _ ↦ c) n) :=
  (iIndepFun_iff_hasLaw_pi_pi fun k ↦ (measurePreserving_eval _ k).hasLaw.comp
    (hasLaw_pi_scaledIncrement_const z₀ hc n)).mpr (hasLaw_pi_scaledIncrement_const z₀ hc n)

/-- Under constant `c ≠ 0`, `n * (ΔZ_k)^2 / c^2` are i.i.d. `chiSquaredMeasure 1`. -/
theorem hasLaw_pi_scaledSqIncrement_const (z₀ : ℝ) {c : ℝ} (hc : c ≠ 0) (n : ℕ) :
    HasLaw (fun z (k : Fin n) ↦ (n : ℝ) * (discreteIncrement z k) ^ 2 / c ^ 2)
      (Measure.pi fun _ : Fin n ↦ chiSquaredMeasure 1) (obsMeasure z₀ (fun _ ↦ c) n) := by
  rw [show (fun z (k : Fin n) ↦ (n : ℝ) * (discreteIncrement z k) ^ 2 / c ^ 2) = (fun x k ↦
      x k ^ 2) ∘ fun z (k : Fin n) ↦ (√(n : ℝ) / c) * discreteIncrement z k from by
    ext z k; simp only [Function.comp_apply, mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    ring]
  refine HasLaw.comp ⟨(Measurable.of_eval fun k ↦ (measurable_pi_apply k).pow_const 2).aemeasurable,
    ?_⟩ (hasLaw_pi_scaledIncrement_const z₀ hc n)
  rw [Measure.pi_map_pi (f := fun (_ : Fin n) (x : ℝ) ↦ x ^ 2)
    fun _ ↦ (measurable_id.pow_const 2).aemeasurable]; simp_rw [gaussianReal_map_sq]

/-- Under constant `c ≠ 0`, each `n * (ΔZ_k)^2 / c^2` has law `chiSquaredMeasure 1`. -/
theorem hasLaw_scaledSqIncrement_const (z₀ : ℝ) {c : ℝ} (hc : c ≠ 0) (n : ℕ) (k : Fin n) :
    HasLaw (fun z ↦ (n : ℝ) * (discreteIncrement z k) ^ 2 / c ^ 2)
      (chiSquaredMeasure 1) (obsMeasure z₀ (fun _ ↦ c) n) :=
  have _ := isProbabilityMeasure_chiSquaredMeasure zero_le_one
  (measurePreserving_eval _ k).hasLaw.comp (hasLaw_pi_scaledSqIncrement_const z₀ hc n)

/-- Under constant `c ≠ 0`, `k ↦ n * (ΔZ_k)^2 / c^2` are mutually independent. -/
theorem iIndepFun_scaledSqIncrement_const (z₀ : ℝ) {c : ℝ} (hc : c ≠ 0) (n : ℕ) :
    iIndepFun (fun (k : Fin n) z ↦ (n : ℝ) * (discreteIncrement z k) ^ 2 / c ^ 2)
      (obsMeasure z₀ (fun _ ↦ c) n) :=
  have _ := isProbabilityMeasure_chiSquaredMeasure zero_le_one
  (iIndepFun_iff_hasLaw_pi_pi (hasLaw_scaledSqIncrement_const z₀ hc n)).mpr
    (hasLaw_pi_scaledSqIncrement_const z₀ hc n)

/-- Under constant `c ≠ 0`, `(n / c^2) * estConstVarSq n z` has law `chiSquaredMeasure n`. -/
theorem hasLaw_estConstVarSq_const (z₀ : ℝ) {c : ℝ} (hc : c ≠ 0) (n : ℕ) :
    HasLaw (fun z ↦ ((n : ℝ) / c ^ 2) * estConstVarSq n z)
      (chiSquaredMeasure n) (obsMeasure z₀ (fun _ ↦ c) n) := by
  rw [show (fun z ↦ ((n : ℝ) / c ^ 2) * estConstVarSq n z) = fun z ↦
      ∑ k : Fin n, (n : ℝ) * (discreteIncrement z k) ^ 2 / c ^ 2 from by
    ext z; rw [estConstVarSq_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring]
  simpa using TauCeti.Probability.iIndepFun.hasLaw_sum_chiSquared
    (iIndepFun_scaledSqIncrement_const z₀ hc n) (hasLaw_scaledSqIncrement_const z₀ hc n)

private lemma integral_pow_four_gaussianReal_zero_one : ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1 = 3 := by
  have h4 : ∫ y : ℝ, y ^ 2 ∂chiSquaredMeasure 1 = 3 := by
    rw [integral_congr_ae ((ae_nonneg_chiSquaredMeasure 1).mono fun y _ ↦ (Real.rpow_two y).symm),
      integral_rpow_chiSquaredMeasure zero_lt_one (by norm_num),
      show (1 / 2 + 2 : ℝ) = (3 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    field_simp [(Real.Gamma_one_half_eq ▸ Real.sqrt_pos.mpr Real.pi_pos).ne']; norm_num
  rw [← gaussianReal_map_sq, integral_map (by fun_prop) (by fun_prop)] at h4
  simpa [show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 from fun x ↦ by ring] using h4
private lemma ae_pow_discreteIncrement_zero (z₀ : ℝ) (n : ℕ) (k : Fin n) {m : ℕ} (hm : m ≠ 0) :
    (fun z ↦ (discreteIncrement z k) ^ m) =ᵐ[obsMeasure z₀ (fun _ ↦ 0) n] fun _ ↦ (0 : ℝ) := by
  have hl := hasLaw_discreteIncrement_eval_obsMeasure z₀ (fun _ ↦ 0) n k
  rw [show intervalVar (fun _ ↦ 0) n k = 0 from by ext; simp [intervalVar_const],
    gaussianReal_zero_var] at hl; exact hl.ae_eq_of_dirac.mono fun z hz ↦ by simp [hz, hm]
private lemma ae_estConstVarSq_zero (z₀ : ℝ) (n : ℕ) :
    estConstVarSq n =ᵐ[obsMeasure z₀ (fun _ ↦ 0) n] fun _ ↦ (0 : ℝ) :=
  (Filter.eventually_all.2 fun k ↦ ae_pow_discreteIncrement_zero z₀ n k (m := 2)
    two_ne_zero).mono fun z hz ↦ by simp [estConstVarSq_def, hz]
private lemma integrable_id_chiSquared {n : ℕ} (hn : 0 < n) :
    Integrable (id : ℝ → ℝ) (chiSquaredMeasure n) :=
  ((integrable_rpow_chiSquaredMeasure_iff (Nat.cast_pos.mpr hn) 1).mpr
    (by linarith [Nat.cast_pos (α := ℝ).mpr hn])).congr
      ((ae_nonneg_chiSquaredMeasure n).mono fun x _ ↦ by simp)

/-- `estConstVarSq n` is integrable under `obsMeasure z₀ (fun _ ↦ c) n`. -/
theorem integrable_estConstVarSq_const (z₀ c : ℝ) (n : ℕ) :
    Integrable (estConstVarSq n) (obsMeasure z₀ (fun _ ↦ c) n) := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact (integrable_zero _ _ _).congr (ae_estConstVarSq_zero z₀ n).symm
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact (show estConstVarSq 0 = 0 from by ext z; simp [estConstVarSq_def]) ▸
        integrable_zero _ _ _
    · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      rw [show estConstVarSq n = fun z ↦ (c ^ 2 / (n : ℝ)) *
          (((n : ℝ) / c ^ 2) * estConstVarSq n z) from by ext z; field_simp]
      exact ((hasLaw_estConstVarSq_const z₀ hc n).integrable_comp
        (integrable_id_chiSquared hn)).const_mul _

/-- Under constant `c`, `E_c[estConstVarSq n] = c^2` for `n ≥ 1`. -/
theorem integral_estConstVarSq_const (z₀ c : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ z, estConstVarSq n z ∂obsMeasure z₀ (fun _ ↦ c) n = c ^ 2 := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [integral_congr_ae (ae_estConstVarSq_zero z₀ n), integral_zero]; ring
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show estConstVarSq n = fun z ↦ (c ^ 2 / (n : ℝ)) *
        (((n : ℝ) / c ^ 2) * estConstVarSq n z) from by ext z; field_simp, integral_const_mul,
      (hasLaw_estConstVarSq_const z₀ hc n).integral_eq,
      integral_id_chiSquaredMeasure (Nat.cast_nonneg n)]; field_simp

/-- Under constant `c`, `E_c[(estConstVarSq n - c^2)^2] = 2 * c^4 / n` for `n ≥ 1`. -/
theorem integral_estConstVarSq_sub_sq_const (z₀ c : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ z, (estConstVarSq n z - c ^ 2) ^ 2 ∂obsMeasure z₀ (fun _ ↦ c) n = 2 * c ^ 4 / (n : ℝ) := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [integral_congr_ae ((ae_estConstVarSq_zero z₀ n).mono fun z hz ↦
        show (estConstVarSq n z - 0 ^ 2) ^ 2 = 0 by simp [hz]), integral_zero]; ring
  · have hl := hasLaw_estConstVarSq_const z₀ hc n
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hvar : ∫ y : ℝ, (y - (n : ℝ)) ^ 2 ∂chiSquaredMeasure n = 2 * (n : ℝ) := by
      simpa [variance_id_chiSquaredMeasure (Nat.cast_nonneg n),
        integral_id_chiSquaredMeasure (Nat.cast_nonneg n)] using
        (variance_eq_integral (μ := chiSquaredMeasure n) (X := id) aemeasurable_id).symm
    rw [← hl.map_eq, integral_map hl.aemeasurable (by fun_prop)] at hvar
    rw [show (fun z ↦ (estConstVarSq n z - c ^ 2) ^ 2) = fun z ↦ (c ^ 4 / (n : ℝ) ^ 2) *
        (((n : ℝ) / c ^ 2) * estConstVarSq n z - n) ^ 2 from by ext z; field_simp,
      integral_const_mul, hvar]; field_simp

private lemma discreteIncrement_pow_four_eq {n : ℕ} (k : Fin n) {c : ℝ} (hc : c ≠ 0) :
    (fun z ↦ (discreteIncrement z k) ^ 4) =
      fun z ↦ (c ^ 4 / (n : ℝ) ^ 2) * ((√(n : ℝ) / c) * discreteIncrement z k) ^ 4 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt k.isLt).ne'
  ext z; rw [mul_pow, div_pow, show √(n : ℝ) ^ 4 = (n : ℝ) ^ 2 from by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Nat.cast_nonneg n)]]; field_simp

/-- The fourth power of a discrete increment is integrable under constant volatility `c`. -/
theorem integrable_pow_four_discreteIncrement_const (z₀ c : ℝ) (n : ℕ) (k : Fin n) :
    Integrable (fun z ↦ (discreteIncrement z k) ^ 4) (obsMeasure z₀ (fun _ ↦ c) n) := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact (integrable_zero _ _ _).congr (ae_pow_discreteIncrement_zero z₀ n k (by norm_num)).symm
  · have hl := (measurePreserving_eval _ k).hasLaw.comp (hasLaw_pi_scaledIncrement_const z₀ hc n)
    have hint_g : Integrable (fun x : ℝ ↦ x ^ 4) (gaussianReal 0 1) := by
      have h2 := ((integrable_rpow_chiSquaredMeasure_iff zero_lt_one 2).mpr (by norm_num)).congr
        ((ae_nonneg_chiSquaredMeasure 1).mono fun y _ ↦ Real.rpow_two y)
      rw [← gaussianReal_map_sq, integrable_map_measure (by fun_prop) (by fun_prop)] at h2
      exact h2.congr (ae_of_all _ fun x ↦ by simp only [Function.comp_apply]; ring)
    rw [discreteIncrement_pow_four_eq k hc]; exact (hl.integrable_comp hint_g).const_mul _

/-- Under constant `c`, `E_c[(ΔZ_k)^4] = 3 * c^4 / n^2`. -/
theorem integral_pow_four_discreteIncrement_const (z₀ c : ℝ) (n : ℕ) (k : Fin n) :
    ∫ z, (discreteIncrement z k) ^ 4 ∂obsMeasure z₀ (fun _ ↦ c) n = 3 * c ^ 4 / (n : ℝ) ^ 2 := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [integral_congr_ae (ae_pow_discreteIncrement_zero z₀ n k (by norm_num)), integral_zero]; ring
  · have hl := (measurePreserving_eval _ k).hasLaw.comp (hasLaw_pi_scaledIncrement_const z₀ hc n)
    have h4 := integral_pow_four_gaussianReal_zero_one
    rw [← hl.map_eq, integral_map hl.aemeasurable (by fun_prop)] at h4
    rw [discreteIncrement_pow_four_eq k hc, integral_const_mul]
    simpa [Function.comp_apply] using congrArg ((c ^ 4 / (n : ℝ) ^ 2) * ·) h4 |>.trans (by ring)

/-- Under constant `c`, `E_c[(ΔZ_k)^2] = c^2 / n`. -/
theorem integral_sq_discreteIncrement_const (z₀ c : ℝ) (n : ℕ) (k : Fin n) :
    ∫ z, (discreteIncrement z k) ^ 2 ∂obsMeasure z₀ (fun _ ↦ c) n = c ^ 2 / (n : ℝ) := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [integral_congr_ae (ae_pow_discreteIncrement_zero z₀ n k (by norm_num)), integral_zero]; ring
  · have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt k.isLt).ne'
    rw [show (fun z ↦ (discreteIncrement z k) ^ 2) = fun z ↦ (c ^ 2 / (n : ℝ)) *
        ((n : ℝ) * (discreteIncrement z k) ^ 2 / c ^ 2) from by ext z; field_simp,
      integral_const_mul, (hasLaw_scaledSqIncrement_const z₀ hc n k).integral_eq,
      integral_id_chiSquaredMeasure zero_le_one]; ring

/-! ### Scale and shift invariance under `H₀` -/

/-- Under `ℙ_{z₀, c}` (`c > 0`), `(n / c^2) * (ΔZ_k)^2` matches `n * (ΔZ_k)^2` under `ℙ_{0, 1}`. -/
theorem map_localStat_estConstVarSq_const (z₀ : ℝ) {c : ℝ} (hc : 0 < c) (n : ℕ) :
    (obsMeasure z₀ (fun _ ↦ c) n).map
        (fun z (k : Fin n) ↦ ((n : ℝ) / c ^ 2) * (discreteIncrement z k) ^ 2) =
      (obsMeasure 0 (fun _ ↦ 1) n).map
        (fun z (k : Fin n) ↦ (n : ℝ) * (discreteIncrement z k) ^ 2) := by
  rw [show (fun z (k : Fin n) ↦ ((n : ℝ) / c ^ 2) * (discreteIncrement z k) ^ 2) =
      fun z (k : Fin n) ↦ (n : ℝ) * (discreteIncrement z k) ^ 2 / c ^ 2 from by ext z k; ring,
    (hasLaw_pi_scaledSqIncrement_const z₀ hc.ne' n).map_eq,
    ← (hasLaw_pi_scaledSqIncrement_const 0 one_ne_zero n).map_eq]; simp

private def centeredRatioOfScaledSq {n : ℕ} (u : Fin n → ℝ) (k : Fin n) : ℝ :=
  (u k - (∑ j : Fin n, u j) / (n : ℝ)) / ((∑ j : Fin n, u j) / (n : ℝ))
private def localStatWeight (ψ : ℝ → ℝ) (n : ℕ) (p : ℝ × ℝ) (k : Fin n) : ℝ :=
  (1 / √2) * lambdaCoeff ψ n p.1 p.2 k / bigLambda ψ n p.1 p.2
private def localStatOfRatio (ψ : ℝ → ℝ) (n : ℕ) (t h : ℝ) (v : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, localStatWeight ψ n (t, h) k * v k
private def multiscaleStatOfRatio (ψ : ℝ → ℝ) (K : ℝ) (n : ℕ) (v : Fin n → ℝ) : ℝ :=
  sSup ((fun p : ℝ × ℝ ↦ |localStatOfRatio ψ n p.1 p.2 v| -
    corrTerm n (2 * Real.log (1 / bigLambda ψ n p.1 p.2)) (bigLambda ψ n p.1 p.2)) ''
      indexSet n K)
private lemma measurable_scaledSqIncrements (n : ℕ) (a : ℝ) :
    Measurable (fun z (k : Fin n) ↦ a * (discreteIncrement z k) ^ 2) :=
  Measurable.of_eval fun k ↦ by fun_prop

private lemma localStat_estConstVarSq_eq_ofRatio (ψ : ℝ → ℝ) (n : ℕ) (t h : ℝ) {c : ℝ}
    (hc : c ≠ 0) (z : Fin (n + 1) → ℝ) :
    localStat ψ n t h (estConstVarSq n z) z = localStatOfRatio ψ n t h
      (centeredRatioOfScaledSq (fun k ↦ ((n : ℝ) / c ^ 2) * (discreteIncrement z k) ^ 2)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp [localStat_def, localStatOfRatio]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum : (∑ j : Fin n, ((n : ℝ) / c ^ 2) * (discreteIncrement z j) ^ 2) / (n : ℝ) =
      estConstVarSq n z / c ^ 2 := by rw [← Finset.mul_sum, estConstVarSq_def]; field_simp
  rw [localStat_def, localStatOfRatio]
  by_cases hcov : estConstVarSq n z = 0; · simp [hcov, hsum, centeredRatioOfScaledSq]
  rw [Finset.mul_sum, Finset.sum_div]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [localStatWeight, centeredRatioOfScaledSq, hsum]
  by_cases hL : bigLambda ψ n t h = 0 <;> first | (simp [hL]; done) | field_simp

private lemma multiscaleStat_eq_ofRatio (ψ : ℝ → ℝ) (K : ℝ) (n : ℕ) {c : ℝ} (hc : c ≠ 0)
    (z : Fin (n + 1) → ℝ) :
    multiscaleStat ψ K n z = multiscaleStatOfRatio ψ K n
      (centeredRatioOfScaledSq (fun k ↦ ((n : ℝ) / c ^ 2) * (discreteIncrement z k) ^ 2)) := by
  simp_rw [multiscaleStat_def, multiscaleStatOfRatio, localCorrectedStat_def,
    localStat_estConstVarSq_eq_ofRatio ψ n _ _ hc z]

private lemma measurable_centeredRatioOfScaledSq (n : ℕ) :
    Measurable (centeredRatioOfScaledSq (n := n)) :=
  Measurable.of_eval fun k ↦
    let hsum : Measurable (fun u : Fin n → ℝ ↦ (∑ j : Fin n, u j) / (n : ℝ)) :=
      (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j).div_const _
    ((measurable_pi_apply k).sub hsum).div hsum
private lemma measurable_localStatOfRatio (ψ : ℝ → ℝ) (n : ℕ) (t h : ℝ) :
    Measurable (localStatOfRatio ψ n t h) :=
  Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (measurable_pi_apply k)

private lemma abs_localStatOfRatio_sub_le (ψ : ℝ → ℝ) (n : ℕ) (p : ℝ × ℝ) (v w : Fin n → ℝ) :
    |localStatOfRatio ψ n p.1 p.2 v - localStatOfRatio ψ n p.1 p.2 w| ≤ (n : ℝ) * dist v w := by
  have hw : ∀ k : Fin n, |localStatWeight ψ n p k| ≤ 1 := fun k ↦ by
    simp only [localStatWeight]; by_cases hL : bigLambda ψ n p.1 p.2 = 0; · simp [hL]
    have hLpos : 0 < bigLambda ψ n p.1 p.2 :=
      lt_of_le_of_ne (by rw [bigLambda_def]; exact Real.sqrt_nonneg _) (Ne.symm hL)
    have hle : |lambdaCoeff ψ n p.1 p.2 k| ≤ bigLambda ψ n p.1 p.2 := abs_le_of_sq_le_sq
      (by rw [bigLambda_def, Real.sq_sqrt (by rw [bigLambdaSq_def]; positivity), bigLambdaSq_def]
          exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)) hLpos.le
    rw [abs_div, abs_mul, abs_of_pos hLpos, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / √2)]
    exact (div_le_one hLpos).mpr <| (mul_le_of_le_one_left (abs_nonneg _)
      (div_le_one_of_le₀ (Real.one_le_sqrt.mpr (by norm_num)) (by positivity))).trans hle
  simp only [localStatOfRatio, ← Finset.sum_sub_distrib, ← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum (g := fun _ ↦ dist v w) fun k _ ↦ ?_).trans_eq (by simp)
  rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (hw k)).trans
    ((dist_le_pi_dist v w k).trans_eq' (Real.dist_eq _ _))

private lemma continuous_multiscaleStatOfRatio (ψ : ℝ → ℝ) (K : ℝ) (n : ℕ) :
    Continuous (multiscaleStatOfRatio ψ K n) := by
  let F : ℝ × ℝ → (Fin n → ℝ) → ℝ := fun p v ↦ |localStatOfRatio ψ n p.1 p.2 v| -
    corrTerm n (2 * Real.log (1 / bigLambda ψ n p.1 p.2)) (bigLambda ψ n p.1 p.2)
  have hlip : ∀ p v w, |F p v - F p w| ≤ (n : ℝ) * dist v w := fun p v w ↦ by
    simpa [F] using (abs_abs_sub_abs_le_abs_sub _ _).trans (abs_localStatOfRatio_sub_le ψ n p v w)
  by_cases hne : (indexSet n K).Nonempty
  · by_cases hbdd : BddAbove ((fun p ↦ F p 0) '' indexSet n K)
    · have hbdd_all : ∀ v, BddAbove ((fun p ↦ F p v) '' indexSet n K) := fun v ↦
        let ⟨M, hM⟩ := hbdd; ⟨M + (n : ℝ) * dist v 0, by
          rintro _ ⟨p, hp, rfl⟩; linarith [hM ⟨p, hp, rfl⟩, (abs_le.mp (hlip p v 0)).2]⟩
      refine (LipschitzWith.of_le_add_mul' (n : ℝ) fun x y ↦ csSup_le (hne.image _) ?_).continuous
      rintro _ ⟨p, hp, rfl⟩
      exact (by linarith [(abs_le.mp (hlip p x y)).2] : F p x ≤ F p y + (n : ℝ) * dist x y).trans
        (add_le_add (le_csSup (hbdd_all y) ⟨p, hp, rfl⟩) le_rfl)
    · exact (show multiscaleStatOfRatio ψ K n = 0 from funext fun v ↦
        Real.sSup_of_not_bddAbove fun ⟨M, hM⟩ ↦ hbdd ⟨M + (n : ℝ) * dist 0 v, by
          rintro _ ⟨p, hp, rfl⟩; linarith [hM ⟨p, hp, rfl⟩, (abs_le.mp (hlip p 0 v)).2]⟩) ▸
        continuous_zero
  · exact (show multiscaleStatOfRatio ψ K n = 0 from funext fun v ↦ by
      simp [multiscaleStatOfRatio, Set.not_nonempty_iff_eq_empty.mp hne]) ▸ continuous_zero

/-- The plugged-in local statistic `z ↦ localStat ψ n t h (estConstVarSq n z) z` is measurable. -/
@[fun_prop] theorem measurable_localStat_estConstVarSq (ψ : ℝ → ℝ) (n : ℕ) (t h : ℝ) :
    Measurable (fun z ↦ localStat ψ n t h (estConstVarSq n z) z) := by
  rw [show (fun z ↦ localStat ψ n t h (estConstVarSq n z) z) =
      (localStatOfRatio ψ n t h ∘ centeredRatioOfScaledSq) ∘ fun z (k : Fin n) ↦
        (n : ℝ) * (discreteIncrement z k) ^ 2 from by
    ext z; simpa [one_pow, div_one] using localStat_estConstVarSq_eq_ofRatio ψ n t h one_ne_zero z]
  exact ((measurable_localStatOfRatio ψ n t h).comp (measurable_centeredRatioOfScaledSq n)).comp
    (measurable_scaledSqIncrements n n)

/-- Unconditional measurability of `multiscaleStat ψ K n` (without assuming `Continuous ψ`). -/
@[fun_prop] theorem measurable_multiscaleStat_uncond (ψ : ℝ → ℝ) (K : ℝ) (n : ℕ) :
    Measurable (multiscaleStat ψ K n) := by
  rw [show multiscaleStat ψ K n = (multiscaleStatOfRatio ψ K n ∘ centeredRatioOfScaledSq) ∘
      fun z (k : Fin n) ↦ (n : ℝ) * (discreteIncrement z k) ^ 2 from by
    ext z; simpa [one_pow, div_one] using multiscaleStat_eq_ofRatio ψ K n one_ne_zero z]
  exact ((continuous_multiscaleStatOfRatio ψ K n).measurable.comp
    (measurable_centeredRatioOfScaledSq n)).comp (measurable_scaledSqIncrements n n)

private lemma obsMeasure_map_comp_scaledSq_const {n : ℕ} (z₀ : ℝ) {c : ℝ} (hc : 0 < c)
    {g : (Fin n → ℝ) → ℝ} (hg : Measurable g) {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : ∀ {a : ℝ}, a ≠ 0 →
      f = g ∘ fun z (k : Fin n) ↦ ((n : ℝ) / a ^ 2) * (discreteIncrement z k) ^ 2) :
    (obsMeasure z₀ (fun _ ↦ c) n).map f = (obsMeasure 0 (fun _ ↦ 1) n).map f := by
  conv_lhs =>
    rw [hf hc.ne', ← Measure.map_map hg (measurable_scaledSqIncrements n ((n : ℝ) / c ^ 2)),
      map_localStat_estConstVarSq_const z₀ hc n,
      Measure.map_map hg (measurable_scaledSqIncrements n n)]
  congr 1; ext z; simp [hf one_ne_zero]

/-- Shift and scale invariance of `localStat ψ n t h (estConstVarSq n z) z` under `H₀`. -/
theorem obsMeasure_map_localStat_const (ψ : ℝ → ℝ) (n : ℕ) (t h z₀ : ℝ) {c : ℝ} (hc : 0 < c) :
    (obsMeasure z₀ (fun _ ↦ c) n).map (fun z ↦ localStat ψ n t h (estConstVarSq n z) z) =
      (obsMeasure 0 (fun _ ↦ 1) n).map (fun z ↦ localStat ψ n t h (estConstVarSq n z) z) :=
  obsMeasure_map_comp_scaledSq_const z₀ hc ((measurable_localStatOfRatio ψ n t h).comp
    (measurable_centeredRatioOfScaledSq n)) fun h0 ↦
      funext (localStat_estConstVarSq_eq_ofRatio ψ n t h h0)

/-- **Null shift and scale invariance of the multiscale test statistic** under `ℙ_{z₀, c}`. -/
theorem obsMeasure_map_multiscaleStat_const (ψ : ℝ → ℝ) (K : ℝ) (n : ℕ) (z₀ : ℝ)
    {c : ℝ} (hc : 0 < c) :
    (obsMeasure z₀ (fun _ ↦ c) n).map (multiscaleStat ψ K n) =
      (obsMeasure 0 (fun _ ↦ 1) n).map (multiscaleStat ψ K n) :=
  obsMeasure_map_comp_scaledSq_const z₀ hc ((continuous_multiscaleStatOfRatio ψ K n).measurable.comp
    (measurable_centeredRatioOfScaledSq n)) fun h0 ↦ funext (multiscaleStat_eq_ofRatio ψ K n h0)

/-! ### Change of measure and likelihood ratio -/

/-- Cell-averaged squared volatility `I_k(σ) = n ∫_{k/n}^{(k+1)/n} σ(s)^2 ds`. -/
def cellAvgSq (σ : ℝ → ℝ) (n : ℕ) (k : Fin n) : ℝ :=
  (n : ℝ) * ∫ s in Ioc (gridPoint n k) (gridPoint n (k + 1)), (σ s) ^ 2
lemma cellAvgSq_def (σ : ℝ → ℝ) (n : ℕ) (k : Fin n) :
    cellAvgSq σ n k = (n : ℝ) * ∫ s in Ioc (gridPoint n k) (gridPoint n (k + 1)), (σ s) ^ 2 :=
  (rfl)

/-- Every cell average `cellAvgSq σ n k` is nonnegative. -/
theorem cellAvgSq_nonneg (σ : ℝ → ℝ) (n : ℕ) (k : Fin n) : 0 ≤ cellAvgSq σ n k :=
  cellAvgSq_def σ n k ▸
    mul_nonneg (Nat.cast_nonneg n) (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _)

/-- Relation `cellAvgSq σ n k = n * (intervalVar σ n k : ℝ)`. -/
theorem cellAvgSq_eq_mul_intervalVar (σ : ℝ → ℝ) (n : ℕ) (k : Fin n) :
    cellAvgSq σ n k = (n : ℝ) * (intervalVar σ n k : ℝ) := by rw [cellAvgSq_def, coe_intervalVar]

/-- For valid `σ`, every cell average `cellAvgSq σ n k` is strictly positive. -/
theorem IsValidVolatility.cellAvgSq_pos {σ : ℝ → ℝ} (hσ : IsValidVolatility σ) {n : ℕ}
    (k : Fin n) : 0 < cellAvgSq σ n k :=
  (cellAvgSq_eq_mul_intervalVar σ n k).symm ▸
    mul_pos (Nat.cast_pos.mpr (Nat.zero_lt_of_lt k.isLt)) (hσ.intervalVar_pos k)

/-- For valid `σ` and `n ≥ 1`, `∑ k, cellAvgSq σ n k = n * unitL2Sq σ`. -/
theorem IsValidVolatility.sum_cellAvgSq {σ : ℝ → ℝ} (hσ : IsValidVolatility σ) {n : ℕ}
    (hn : 1 ≤ n) : ∑ k : Fin n, cellAvgSq σ n k = (n : ℝ) * unitL2Sq σ := by
  simp_rw [cellAvgSq_eq_mul_intervalVar, ← Finset.mul_sum, hσ.sum_intervalVar hn]

/-- On constant volatility `c`, `cellAvgSq (fun _ ↦ c) n k = c ^ 2`. -/
theorem cellAvgSq_const (c : ℝ) (n : ℕ) (k : Fin n) : cellAvgSq (fun _ ↦ c) n k = c ^ 2 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt k.isLt).ne'
  rw [cellAvgSq_eq_mul_intervalVar, intervalVar_const]; field_simp

/-- Weighted quadratic variation `\hat{c}_{n,σ}^2 = ∑_{k=0}^{n-1} I_k(σ) (ΔZ_k)^2`. -/
def weightedEstConstVarSq (σ : ℝ → ℝ) (n : ℕ) (z : Fin (n + 1) → ℝ) : ℝ :=
  ∑ k : Fin n, cellAvgSq σ n k * (discreteIncrement z k) ^ 2
lemma weightedEstConstVarSq_def (σ : ℝ → ℝ) (n : ℕ) (z : Fin (n + 1) → ℝ) :
    weightedEstConstVarSq σ n z = ∑ k : Fin n, cellAvgSq σ n k * (discreteIncrement z k) ^ 2 :=
  (rfl)

/-- `weightedEstConstVarSq σ n` is measurable. -/
@[fun_prop] theorem measurable_weightedEstConstVarSq (σ : ℝ → ℝ) (n : ℕ) :
    Measurable (weightedEstConstVarSq σ n) :=
  (funext (weightedEstConstVarSq_def σ n)).symm ▸ Finset.measurable_sum _ fun k _ ↦ by fun_prop

/-- Under `ℙ₁` and for valid `σ`, `E_1[\hat{c}_{n,σ}^2] = unitL2Sq σ` for `n ≥ 1`. -/
theorem IsValidVolatility.integral_weightedEstConstVarSq_one {σ : ℝ → ℝ}
    (hσ : IsValidVolatility σ) (z₀ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ z, weightedEstConstVarSq σ n z ∂obsMeasure z₀ (fun _ ↦ 1) n = unitL2Sq σ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hint_k : ∀ k ∈ (Finset.univ : Finset (Fin n)), Integrable
      (fun z ↦ cellAvgSq σ n k * (discreteIncrement z k) ^ 2) (obsMeasure z₀ (fun _ ↦ 1) n) :=
    fun k _ ↦ (((hasLaw_scaledSqIncrement_const z₀ one_ne_zero n k).integrable_comp
      (by simpa using integrable_id_chiSquared one_pos)).const_mul
        (cellAvgSq σ n k / (n : ℝ))).congr (ae_of_all _ fun z ↦ by dsimp; field_simp)
  simp_rw [weightedEstConstVarSq_def]; rw [integral_finsetSum _ hint_k]
  simp_rw [integral_const_mul, integral_sq_discreteIncrement_const, one_pow, ← Finset.sum_mul,
    hσ.sum_cellAvgSq hn]; field_simp

/-- **Change of measure for squared increments**: `(ΔZ_k^2)_k` under `obsMeasure z₀ σ n`
has the same law as `(I_k(σ) * ΔZ_k^2)_k` under `obsMeasure 0 (fun _ ↦ 1) n`. -/
theorem obsMeasure_map_sqIncrements_eq (z₀ : ℝ) (σ : ℝ → ℝ) (n : ℕ) :
    (obsMeasure z₀ σ n).map (fun z (k : Fin n) ↦ (discreteIncrement z k) ^ 2) =
      (obsMeasure 0 (fun _ ↦ 1) n).map
        (fun z (k : Fin n) ↦ cellAvgSq σ n k * (discreteIncrement z k) ^ 2) := by
  rw [(hasLaw_comp_discreteIncrement_pi (z₀ := z₀) (σ := σ) (n := n)
      (fun _ x ↦ x ^ 2) (fun _ ↦ measurable_id.pow_const 2)).map_eq,
    (hasLaw_comp_discreteIncrement_pi (z₀ := 0) (σ := fun _ ↦ 1) (n := n)
      (fun k x ↦ cellAvgSq σ n k * x ^ 2)
      (fun _ ↦ (measurable_const_mul _).comp (measurable_id.pow_const 2))).map_eq]
  congr 1; funext k
  rw [show (fun x : ℝ ↦ cellAvgSq σ n k * x ^ 2) = (fun y : ℝ ↦ y ^ 2) ∘
      fun x : ℝ ↦ √(cellAvgSq σ n k) * x from by
        ext x; simp [mul_pow, Real.sq_sqrt (cellAvgSq_nonneg σ n k)],
    ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul, mul_zero]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt k.isLt).ne'
  congr 2; ext; simp only [NNReal.coe_mul, NNReal.coe_mk, intervalVar_const, one_pow]
  rw [Real.sq_sqrt (cellAvgSq_nonneg σ n k), cellAvgSq_eq_mul_intervalVar]; field_simp

/-- Any measurable map of squared increments under `obsMeasure z₀ σ n` matches its rescaled
counterpart under `obsMeasure 0 (fun _ ↦ 1) n`. -/
theorem obsMeasure_map_comp_sqIncrements {α : Type*} [MeasurableSpace α] (z₀ : ℝ) (σ : ℝ → ℝ)
    (n : ℕ) {f : (Fin n → ℝ) → α} (hf : Measurable f) :
    (obsMeasure z₀ σ n).map (fun z ↦ f (fun k ↦ (discreteIncrement z k) ^ 2)) =
      (obsMeasure 0 (fun _ ↦ 1) n).map
        (fun z ↦ f (fun k ↦ cellAvgSq σ n k * (discreteIncrement z k) ^ 2)) :=
  (Measure.map_map hf (by simpa using measurable_scaledSqIncrements n 1)).symm.trans <|
    (congrArg (·.map f) (obsMeasure_map_sqIncrements_eq z₀ σ n)).trans
      (Measure.map_map hf (Measurable.of_eval fun k ↦ by fun_prop))

private def likRatioWeight (σ : ℝ → ℝ) (n : ℕ) (k : Fin n) (x : ℝ) : ℝ :=
  (cellAvgSq σ n k) ^ (-1 / 2 : ℝ) *
    Real.exp ((1 / 2 : ℝ) * ((n : ℝ) * x ^ 2) * (1 - 1 / cellAvgSq σ n k))
private lemma measurable_likRatioWeight (σ : ℝ → ℝ) (n : ℕ) (k : Fin n) :
    Measurable (likRatioWeight σ n k) := by unfold likRatioWeight; fun_prop

/-- Likelihood ratio `(dℙ_σ / dℙ_1)(Z_n)` on the discrete grid `Fin (n + 1) → ℝ`. -/
def likRatio (σ : ℝ → ℝ) (n : ℕ) (z : Fin (n + 1) → ℝ) : ℝ :=
  ∏ k : Fin n, (cellAvgSq σ n k) ^ (-1 / 2 : ℝ) *
    Real.exp ((1 / 2 : ℝ) * ((n : ℝ) * (discreteIncrement z k) ^ 2) * (1 - 1 / cellAvgSq σ n k))
lemma likRatio_def (σ : ℝ → ℝ) (n : ℕ) (z : Fin (n + 1) → ℝ) :
    likRatio σ n z = ∏ k : Fin n, (cellAvgSq σ n k) ^ (-1 / 2 : ℝ) *
      Real.exp ((1 / 2 : ℝ) * ((n : ℝ) * (discreteIncrement z k) ^ 2) *
        (1 - 1 / cellAvgSq σ n k)) := (rfl)

/-- The likelihood ratio `likRatio σ n z` is everywhere nonnegative. -/
theorem likRatio_nonneg (σ : ℝ → ℝ) (n : ℕ) (z : Fin (n + 1) → ℝ) : 0 ≤ likRatio σ n z :=
  likRatio_def σ n z ▸ Finset.prod_nonneg fun k _ ↦
    mul_nonneg (Real.rpow_nonneg (cellAvgSq_nonneg σ n k) _) (Real.exp_pos _).le

/-- `likRatio σ n` is measurable on `Fin (n + 1) → ℝ`. -/
@[fun_prop] theorem measurable_likRatio (σ : ℝ → ℝ) (n : ℕ) : Measurable (likRatio σ n) :=
  (funext (likRatio_def σ n)).symm ▸ Finset.measurable_prod _ fun k _ ↦ by fun_prop

private lemma gaussianReal_eq_withDensity_likRatio_coord {σ : ℝ → ℝ} (hσ : IsValidVolatility σ)
    {n : ℕ} (k : Fin n) :
    gaussianReal 0 (intervalVar σ n k) = (gaussianReal 0 (intervalVar (fun _ ↦ 1) n k)).withDensity
      (fun x ↦ ENNReal.ofReal (likRatioWeight σ n k x)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt k.isLt)
  have hca : 0 < cellAvgSq σ n k := hσ.cellAvgSq_pos k
  rw [gaussianReal_of_var_ne_zero _ (hσ.intervalVar_pos k).ne', gaussianReal_of_var_ne_zero _
      (by rw [← NNReal.coe_ne_zero, intervalVar_const]; positivity), ← withDensity_mul _
      (measurable_gaussianPDF 0 _) (measurable_likRatioWeight σ n k).ennreal_ofReal]
  congr 1; ext x; rw [Pi.mul_apply, gaussianPDF_def, gaussianPDF_def,
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  refine congrArg ENNReal.ofReal ?_
  simp only [likRatioWeight, gaussianPDFReal_def, sub_zero, intervalVar_const, one_pow,
    show (intervalVar σ n k : ℝ) = cellAvgSq σ n k / (n : ℝ) from by
      rw [cellAvgSq_eq_mul_intervalVar]; field_simp [hn_pos.ne']]
  rw [← show -(x ^ 2) / (2 * (1 / (n : ℝ))) +
      (1 / 2 : ℝ) * ((n : ℝ) * x ^ 2) * (1 - 1 / cellAvgSq σ n k) =
      -(x ^ 2) / (2 * (cellAvgSq σ n k / (n : ℝ))) from by field_simp [hca.ne', hn_pos.ne']; ring,
    Real.exp_add, ← show (√(2 * Real.pi * (1 / (n : ℝ))))⁻¹ * (cellAvgSq σ n k) ^ (-1 / 2 : ℝ) =
      (√(2 * Real.pi * (cellAvgSq σ n k / (n : ℝ))))⁻¹ from by
        rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hca.le,
          ← Real.sqrt_eq_rpow, ← mul_inv, ← Real.sqrt_mul (by positivity)]; congr 2; ring]; ring

/-- **Explicit Radon–Nikodym likelihood ratio formula**: for valid `σ`,
`obsMeasure z₀ σ n = (obsMeasure z₀ (fun _ ↦ 1) n).withDensity (ENNReal.ofReal ∘ likRatio σ n)`. -/
theorem obsMeasure_eq_withDensity_likRatio (z₀ : ℝ) {σ : ℝ → ℝ} (hσ : IsValidVolatility σ)
    (n : ℕ) : obsMeasure z₀ σ n =
      (obsMeasure z₀ (fun _ ↦ 1) n).withDensity (fun z ↦ ENNReal.ofReal (likRatio σ n z)) := by
  have hpi_coord := fun k : Fin n ↦ gaussianReal_eq_withDensity_likRatio_coord hσ k
  have _ (k : Fin n) : SigmaFinite ((gaussianReal 0 (intervalVar (fun _ ↦ 1) n k)).withDensity
      (fun x ↦ ENNReal.ofReal (likRatioWeight σ n k x))) := hpi_coord k ▸ inferInstance
  have hpi := TauCeti.pi_withDensity (fun k : Fin n ↦ gaussianReal 0 (intervalVar (fun _ ↦ 1) n k))
    fun k ↦ (measurable_likRatioWeight σ n k).ennreal_ofReal
  simp_rw [← hpi_coord] at hpi
  have hprod := prod_withDensity_right (μ := Measure.dirac z₀)
    (ν := Measure.pi fun k : Fin n ↦ gaussianReal 0 (intervalVar (fun _ ↦ 1) n k))
    (g := fun p : Fin n → ℝ ↦ ∏ k : Fin n, ENNReal.ofReal (likRatioWeight σ n k (p k)))
    (Finset.measurable_prod Finset.univ fun k _ ↦
      ((measurable_likRatioWeight σ n k).comp (measurable_pi_apply k)).ennreal_ofReal)
  rw [← hpi] at hprod; rw [obsMeasure_def, obsMeasure_def, hprod, MeasurableEquiv.map_withDensity]
  congr 1; ext z; simp only [gridPartialSumEquiv_symm_apply, likRatioWeight]
  rw [← ENNReal.ofReal_prod_of_nonneg fun k _ ↦ mul_nonneg
    (Real.rpow_nonneg (cellAvgSq_nonneg σ n k) _) (Real.exp_pos _).le, likRatio_def]

private def shiftObsEquiv (z₀ : ℝ) (n : ℕ) : (Fin (n + 1) → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
  (Homeomorph.addLeft (fun _ : Fin (n + 1) ↦ z₀)).toMeasurableEquiv
private lemma discreteIncrement_shiftObsEquiv (z₀ : ℝ) (n : ℕ) (z : Fin (n + 1) → ℝ) :
    discreteIncrement (shiftObsEquiv z₀ n z) = discreteIncrement z := by
  ext k; simp [discreteIncrement_def, shiftObsEquiv]
private lemma map_shiftObsEquiv_obsMeasure (z₀ : ℝ) (σ : ℝ → ℝ) (n : ℕ) :
    (obsMeasure 0 σ n).map (shiftObsEquiv z₀ n) = obsMeasure z₀ σ n := by
  rw [obsMeasure_def, obsMeasure_def,
    Measure.map_map (shiftObsEquiv z₀ n).measurable (gridPartialSumEquiv n).measurable,
    show (shiftObsEquiv z₀ n) ∘ (gridPartialSumEquiv n) =
        (gridPartialSumEquiv n) ∘ Prod.map (z₀ + ·) id from by
      ext ⟨x, d⟩ j; simp [shiftObsEquiv, gridPartialSumEquiv_apply, add_assoc],
    ← Measure.map_map (gridPartialSumEquiv n).measurable
      ((measurable_const_add z₀).prodMap measurable_id),
    ← Measure.map_prod_map _ _ (measurable_const_add z₀) measurable_id]; simp

/-- Any measurable map depending only on `discreteIncrement` has the same law under
`obsMeasure z₀ σ n` and `obsMeasure 0 σ n`. -/
theorem obsMeasure_map_of_depends_on_increments {α : Type*} [MeasurableSpace α] (z₀ : ℝ)
    (σ : ℝ → ℝ) (n : ℕ) {f : (Fin (n + 1) → ℝ) → α} (hfm : Measurable f)
    (hf : ∀ z₁ z₂, discreteIncrement z₁ = discreteIncrement z₂ → f z₁ = f z₂) :
    (obsMeasure z₀ σ n).map f = (obsMeasure 0 σ n).map f := by
  rw [← map_shiftObsEquiv_obsMeasure z₀ σ n, Measure.map_map hfm (shiftObsEquiv z₀ n).measurable]
  congr 1; ext z; exact hf _ z (discreteIncrement_shiftObsEquiv z₀ n z)

/-- **Change-of-measure integral with likelihood ratio**: for valid `σ` and any `f` depending
only on `discreteIncrement`, `∫ z, f z ∂ℙ_{z₀, σ} = ∫ z, likRatio σ n z * f z ∂ℙ_{0, 1}`. -/
theorem integral_likRatio_mul_of_depends_on_increments {z₀ : ℝ} {σ : ℝ → ℝ}
    (hσ : IsValidVolatility σ) (n : ℕ) {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : ∀ z₁ z₂, discreteIncrement z₁ = discreteIncrement z₂ → f z₁ = f z₂) :
    ∫ z, f z ∂obsMeasure z₀ σ n = ∫ z, likRatio σ n z * f z ∂obsMeasure 0 (fun _ ↦ 1) n := by
  rw [← map_shiftObsEquiv_obsMeasure z₀ σ n, integral_map_equiv,
    show (fun z ↦ f (shiftObsEquiv z₀ n z)) = f from
      funext fun z ↦ hf _ z (discreteIncrement_shiftObsEquiv z₀ n z),
    obsMeasure_eq_withDensity_likRatio 0 hσ n, integral_withDensity_eq_integral_toReal_smul
      (measurable_likRatio σ n).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by
    simp [ENNReal.toReal_ofReal (likRatio_nonneg σ n z)])

end Papers.arxiv_2604_25668
end
end
