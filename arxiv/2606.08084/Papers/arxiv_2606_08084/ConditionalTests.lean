module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Selim Gatti, "Assessing model calibration
   with boosting trees", arXiv:2606.08084v2, https://arxiv.org/abs/2606.08084. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08084.Calibration
public import Papers.arxiv_2606_08084.AutoCalibration
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Variance

import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.StrongLaw
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Conditional Studentized Central Limit Theorems for Fixed Test Functions

This module establishes the single-function (conditional / frozen) asymptotic normality core for
the Studentized strong calibration and auto-calibration test statistics from §§3.3–3.4 and
Appendix A of Selim Gatti, *Assessing model calibration with boosting trees*
(`arXiv:2606.08084v2`, 2026), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_08084.pos_variance_iff_pos_evariance_lt_top`,
  `Papers.arxiv_2606_08084.memLp_two_of_pos_variance`: equivalence between positive real
  variance and `0 < eVar < ⊤`, and `L²` regularity extraction.
* `Papers.arxiv_2606_08084.tendsto_ae_sampleMean`,
  `Papers.arxiv_2606_08084.tendsto_ae_besselSampleVar`,
  `Papers.arxiv_2606_08084.tendstoInMeasure_sqrt_besselSampleVar`: strong law of large numbers
  for `sampleMean` and `besselSampleVar`, and convergence in measure of `√(besselSampleVar)`.
* `Papers.arxiv_2606_08084.tendstoInDistribution_testStat_of_iid`,
  `Papers.arxiv_2606_08084.tendsto_integral_bcl_testStat_of_iid`: Studentized CLT for centered
  i.i.d. sequences with positive finite variance.
* `Papers.arxiv_2606_08084.tendstoInDistribution_testStat_of_isCalibrated`,
  `Papers.arxiv_2606_08084.tendstoInDistribution_testStat_of_isAutoCalibrated`: fixed-function
  Studentized CLT specializations under strong calibration and auto-calibration.
* `Papers.arxiv_2606_08084.tendstoInDistribution_testStat_of_isCalibrated_of_map_eq`,
  `Papers.arxiv_2606_08084.tendstoInDistribution_testStat_of_isAutoCalibrated_of_map_eq`:
  reference-pair variants under equal pushforward laws.

## Source correspondence

* Appendix A (`Manuscript.tex:1939-1969`): `tendsto_ae_besselSampleVar`,
  `tendstoInMeasure_sqrt_besselSampleVar`, `tendstoInDistribution_testStat_of_iid`.
* Proposition 3.1 (`\label{prop theory cal}`, `Manuscript.tex:594-611`):
  `tendstoInDistribution_testStat_of_isCalibrated`.
* Section 3.4 (`\label{convergence auto cal}`, `Manuscript.tex:671-681`):
  `tendstoInDistribution_testStat_of_isAutoCalibrated`.

## Formalization notes

None in this module.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set BoundedContinuousFunction
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2606_08084

/-! ### Variance and `L²` regularity guards -/

section VarianceGuards

variable {Ω : Type*} [MeasurableSpace Ω] {μ₀ : Measure Ω}

/-- For an `AEStronglyMeasurable` real random variable on a finite measure space, positive real
variance `0 < Var[Z; μ₀]` is equivalent to `0 < eVar[Z; μ₀] ∧ eVar[Z; μ₀] < ⊤`. -/
theorem pos_variance_iff_pos_evariance_lt_top [IsFiniteMeasure μ₀] {Z : Ω → ℝ}
    (hZ : AEStronglyMeasurable Z μ₀) :
    0 < Var[Z; μ₀] ↔ 0 < eVar[Z; μ₀] ∧ eVar[Z; μ₀] < ⊤ := by
  constructor
  · intro hpos
    have hmem : MemLp Z 2 μ₀ := memLp_two_of_variance_ne_zero hZ hpos.ne'
    have hlt : eVar[Z; μ₀] < ⊤ := evariance_lt_top hmem
    have hofReal : ENNReal.ofReal Var[Z; μ₀] = eVar[Z; μ₀] := ofReal_variance hmem
    exact ⟨hofReal ▸ ENNReal.ofReal_pos.mpr hpos, hlt⟩
  · rintro ⟨hpos, hlt⟩
    have hmem : MemLp Z 2 μ₀ := (evariance_lt_top_iff_memLp hZ).mp hlt
    have hofReal : ENNReal.ofReal Var[Z; μ₀] = eVar[Z; μ₀] := ofReal_variance hmem
    rwa [← hofReal, ENNReal.ofReal_pos] at hpos

/-- Positive real variance `0 < Var[Z; μ₀]` of an `AEStronglyMeasurable` random variable on a
finite measure space implies `MemLp Z 2 μ₀`. -/
theorem memLp_two_of_pos_variance [IsFiniteMeasure μ₀] {Z : Ω → ℝ}
    (hZ : AEStronglyMeasurable Z μ₀) (hvar : 0 < Var[Z; μ₀]) :
    MemLp Z 2 μ₀ :=
  memLp_two_of_variance_ne_zero hZ hvar.ne'

end VarianceGuards

/-! ### Strong Law of Large Numbers for `sampleMean` and `besselSampleVar` -/

section StrongLawVariance

variable {Ω : Type*} [MeasurableSpace Ω] {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀]
  {Z : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure μ₀] in
/-- Strong Law of Large Numbers for `sampleMean` of an i.i.d. integrable sequence. -/
theorem tendsto_ae_sampleMean (hZ_int : Integrable (Z 0) μ₀) (hindep : iIndepFun Z μ₀)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ₀ μ₀) :
    ∀ᵐ ω ∂μ₀, Tendsto (fun n ↦ sampleMean (fun i ↦ Z i ω) n) atTop (𝓝 μ₀[Z 0]) := by
  simpa only [sampleMean_apply] using
    strong_law_ae_real Z hZ_int (fun _ _ hij ↦ hindep.indepFun hij) hident

private lemma tendsto_natCast_div_natCast_sub_one :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n - 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ ↦ (1 - (n : ℝ)⁻¹)⁻¹) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (n : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [sub_zero] at h1
    simpa only [inv_one] using h1.inv₀ one_ne_zero
  refine hinv.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1))
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  field_simp [hn0, hn1]

private lemma besselSampleVar_eq_mul_sub {z : ℕ → ℝ} {n : ℕ} (hn : 2 ≤ n) :
    besselSampleVar z n =
      ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) *
        ((∑ i ∈ Finset.range n, z i ^ 2) / (n : ℝ) - sampleMean z n ^ 2) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [besselSampleVar_apply, sum_sq_sub_sampleMean z (by omega)]
  field_simp [hn0]

/-- Strong Law of Large Numbers for `besselSampleVar`: for an i.i.d. sequence in `L²(μ₀)`,
`besselSampleVar (fun i ↦ Z i ω) n → Var[Z 0; μ₀]` `μ₀`-almost surely. -/
theorem tendsto_ae_besselSampleVar (hZ_mem : MemLp (Z 0) 2 μ₀) (hindep : iIndepFun Z μ₀)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ₀ μ₀) :
    ∀ᵐ ω ∂μ₀, Tendsto (fun n ↦ besselSampleVar (fun i ↦ Z i ω) n) atTop (𝓝 Var[Z 0; μ₀]) := by
  let Z_sq : ℕ → Ω → ℝ := fun i ω ↦ Z i ω ^ 2
  have hsq_int : Integrable (Z_sq 0) μ₀ := hZ_mem.integrable_sq
  have hsq_indep : iIndepFun Z_sq μ₀ :=
    hindep.comp (fun _ x ↦ x ^ 2) (fun _ ↦ measurable_id.pow_const 2)
  have hsq_ident : ∀ i, IdentDistrib (Z_sq i) (Z_sq 0) μ₀ μ₀ :=
    fun i ↦ (hident i).comp (measurable_id.pow_const 2)
  have hsq_ae :
      ∀ᵐ ω ∂μ₀, Tendsto (fun n ↦ (∑ i ∈ Finset.range n, Z i ω ^ 2) / (n : ℝ))
        atTop (𝓝 μ₀[fun ω ↦ Z 0 ω ^ 2]) :=
    strong_law_ae_real Z_sq hsq_int (fun _ _ hij ↦ hsq_indep.indepFun hij) hsq_ident
  have hmean_ae := tendsto_ae_sampleMean (hZ_mem.integrable one_le_two) hindep hident
  have hvar : Var[Z 0; μ₀] = μ₀[fun ω' ↦ Z 0 ω' ^ 2] - μ₀[Z 0] ^ 2 := variance_eq_sub hZ_mem
  filter_upwards [hmean_ae, hsq_ae] with ω hmean hsq
  have hlim :
      Tendsto
        (fun n : ℕ ↦ ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) *
          ((∑ i ∈ Finset.range n, Z i ω ^ 2) / (n : ℝ) - sampleMean (fun i ↦ Z i ω) n ^ 2))
        atTop (𝓝 (1 * (μ₀[fun ω' ↦ Z 0 ω' ^ 2] - μ₀[Z 0] ^ 2))) :=
    tendsto_natCast_div_natCast_sub_one.mul (hsq.sub (hmean.pow 2))
  rw [one_mul, ← hvar] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (besselSampleVar_eq_mul_sub hn).symm

omit [IsProbabilityMeasure μ₀] in
private lemma aemeasurable_sampleMean (hZ : ∀ i, AEMeasurable (Z i) μ₀) (n : ℕ) :
    AEMeasurable (fun ω ↦ sampleMean (fun i ↦ Z i ω) n) μ₀ := by
  simp_rw [sampleMean_apply]
  exact (Finset.aemeasurable_fun_sum _ fun i _ ↦ hZ i).div_const _

omit [IsProbabilityMeasure μ₀] in
private lemma aemeasurable_besselSampleVar (hZ : ∀ i, AEMeasurable (Z i) μ₀) (n : ℕ) :
    AEMeasurable (fun ω ↦ besselSampleVar (fun i ↦ Z i ω) n) μ₀ := by
  simp_rw [besselSampleVar_apply]
  refine (Finset.aemeasurable_fun_sum _ fun i _ ↦ ?_).div_const _
  exact ((hZ i).sub (aemeasurable_sampleMean hZ n)).pow_const 2

/-- Convergence in probability of the sample standard deviation `√(besselSampleVar)` to
`√Var[Z 0; μ₀]` for an i.i.d. `L²(μ₀)` sequence. -/
theorem tendstoInMeasure_sqrt_besselSampleVar (hZ_mem : MemLp (Z 0) 2 μ₀)
    (hindep : iIndepFun Z μ₀) (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ₀ μ₀) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto
        (fun n ↦ μ₀.real {ω | ε ≤ |√(besselSampleVar (fun i ↦ Z i ω) n) - √Var[Z 0; μ₀]|})
        atTop (𝓝 0) := by
  have hZ_aem : ∀ i, AEMeasurable (Z i) μ₀ := fun i ↦ (hident i).aemeasurable_fst
  have hs_asm : ∀ n, AEStronglyMeasurable (fun ω ↦ √(besselSampleVar (fun i ↦ Z i ω) n)) μ₀ :=
    fun n ↦ ((aemeasurable_besselSampleVar hZ_aem n).sqrt).aestronglyMeasurable
  have hs_ae :
      ∀ᵐ ω ∂μ₀, Tendsto (fun n ↦ √(besselSampleVar (fun i ↦ Z i ω) n))
        atTop (𝓝 √Var[Z 0; μ₀]) := by
    filter_upwards [tendsto_ae_besselSampleVar hZ_mem hindep hident] with ω hω
    exact (Real.continuous_sqrt.continuousAt.tendsto).comp hω
  have hmeas := tendstoInMeasure_of_tendsto_ae hs_asm hs_ae
  intro ε hε
  simpa only [Real.dist_eq] using tendstoInMeasure_iff_measureReal_dist.mp hmeas ε hε

end StrongLawVariance

/-! ### Core Studentized CLT for Fixed Test Functions -/

section StudentizedCLT

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
  {Z : ℕ → Ω → ℝ} {W : Ω' → ℝ}

private lemma testStat_eq_inv_sqrt_mul_sum_div (z : ℕ → ℝ) (n : ℕ) :
    testStat z n =
      ((√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, z i) / √(besselSampleVar z n) := by
  cases n with
  | zero => simp [testStat_apply, sampleMean_apply]
  | succ m =>
    rw [testStat_eq_sqrt_mul_div (Nat.succ_pos m), sqrt_mul_sampleMean_eq (Nat.succ_pos m)]

private lemma tendstoInDistribution_div_gaussianReal_std_aux
    {X S : ℕ → Ω → ℝ} {c : ℝ} (hc : 0 < c)
    (hclt : TendstoInDistribution X atTop (fun ω ↦ c * W ω) (fun _ ↦ μ₀) μ')
    (hcW : HasLaw (fun ω ↦ c * W ω) (gaussianReal 0 ⟨c ^ 2, sq_nonneg c⟩) μ')
    (hW : HasLaw W (gaussianReal 0 1) μ')
    (hs_aem : ∀ n, AEMeasurable (S n) μ₀)
    (hs_meas : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ μ₀.real {ω | ε ≤ |S n ω - c|}) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω ↦ X n ω / S n ω) atTop W (fun _ ↦ μ₀) μ' := by
  have hX_aem : ∀ n, AEMeasurable (X n) μ₀ := hclt.forall_aemeasurable
  have h_div_aem : ∀ n, AEMeasurable (fun ω ↦ X n ω / S n ω) μ₀ :=
    fun n ↦ (hX_aem n).div (hs_aem n)
  have h_nullW : NullSingletonClass (μ'.map W) := by
    rw [hW.map_eq]
    exact nullSingletonClass_gaussianReal one_ne_zero
  have hv_ne : (⟨c ^ 2, sq_nonneg c⟩ : ℝ≥0) ≠ 0 := by
    intro h
    have : c ^ 2 = 0 := congrArg NNReal.toReal h
    exact hc.ne' (sq_eq_zero_iff.mp this)
  have h_nullcW : NullSingletonClass (μ'.map (fun ω ↦ c * W ω)) := by
    rw [hcW.map_eq]
    exact nullSingletonClass_gaussianReal hv_ne
  rw [tendstoInDistribution_iff_tendsto_cdf h_div_aem hW.aemeasurable]
  intro x
  rw [hW.map_eq]
  let Φ : ℝ → ℝ := cdf (gaussianReal 0 1)
  have hΦ_cont : ContinuousAt Φ x :=
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
  have h_cdf_scaled : ∀ y : ℝ, Tendsto (fun n ↦ μ₀.real {ω | X n ω ≤ c * y}) atTop (𝓝 (Φ y)) := by
    intro y
    have ht := hclt.tendsto_cdf (c * y)
    have h_lhs : ∀ n, cdf (μ₀.map (X n)) (c * y) = μ₀.real {ω | X n ω ≤ c * y} := fun n ↦ by
      rw [cdf_eq_real, Measure.real_def, Measure.map_apply_of_aemeasurable (hX_aem n)
        measurableSet_Iic]
      rfl
    have h_rhs : cdf (μ'.map (fun ω ↦ c * W ω)) (c * y) = Φ y := by
      rw [hcW.map_eq, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv_ne (c * y),
        sub_zero]
      change Φ (c * y / √(c ^ 2)) = Φ y
      rw [Real.sqrt_sq hc.le, mul_div_cancel_left₀ _ hc.ne']
    simpa only [h_lhs, h_rhs] using ht
  have h_cdf_div : ∀ n, cdf (μ₀.map (fun ω ↦ X n ω / S n ω)) x =
      μ₀.real {ω | X n ω / S n ω ≤ x} := fun n ↦ by
    rw [cdf_eq_real, Measure.real_def, Measure.map_apply_of_aemeasurable (h_div_aem n)
      measurableSet_Iic]
    rfl
  simp_rw [h_cdf_div]
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨η', hη', hΦη'⟩ := Metric.continuousAt_iff.mp hΦ_cont (δ / 3) (by positivity)
  let η : ℝ := η' / 2
  have hη : 0 < η := half_pos hη'
  have hΦ_lo : |Φ (x - η) - Φ x| < δ / 3 := by
    refine hΦη' ?_
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hη]
    dsimp [η]; linarith
  have hΦ_hi : |Φ (x + η) - Φ x| < δ / 3 := by
    refine hΦη' ?_
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hη]
    dsimp [η]; linarith
  let ε : ℝ := min (c / 2) ((c * η) / (2 * (|x| + 1)))
  have hε : 0 < ε := lt_min (half_pos hc) (div_pos (mul_pos hc hη) (by positivity))
  have hε_c : ε ≤ c / 2 := min_le_left _ _
  have hε_x : |x| * ε < c * η := by
    have h1 : ε ≤ (c * η) / (2 * (|x| + 1)) := min_le_right _ _
    have h2 : |x| * ε ≤ |x| * ((c * η) / (2 * (|x| + 1))) :=
      mul_le_mul_of_nonneg_left h1 (abs_nonneg x)
    have h3 : |x| < 2 * (|x| + 1) := by linarith [abs_nonneg x]
    have h4 : |x| / (2 * (|x| + 1)) < 1 := (div_lt_one (by positivity)).mpr h3
    calc |x| * ε ≤ (|x| / (2 * (|x| + 1))) * (c * η) := by
          simpa only [mul_div_assoc', div_mul_eq_mul_div] using h2
      _ < 1 * (c * η) := mul_lt_mul_of_pos_right h4 (mul_pos hc hη)
      _ = c * η := one_mul _
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (h_cdf_scaled (x - η)) (δ / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (h_cdf_scaled (x + η)) (δ / 3) (by positivity)
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp (hs_meas ε hε) (δ / 3) (by positivity)
  refine ⟨max N₁ (max N₂ N₃), fun n hn ↦ ?_⟩
  have hn₁ := hN₁ n (le_trans (le_max_left _ _) hn)
  have hn₂ := hN₂ n (le_trans (le_max_left _ _ |>.trans (le_max_right _ _)) hn)
  have hn₃ := hN₃ n (le_trans (le_max_right _ _ |>.trans (le_max_right _ _)) hn)
  rw [Real.dist_eq] at hn₁ hn₂ hn₃ ⊢
  rw [sub_zero, abs_of_nonneg measureReal_nonneg] at hn₃
  have hS_pos : ∀ ω, |S n ω - c| < ε → 0 < S n ω := fun ω hω ↦ by
    linarith [(abs_lt.mp hω).1]
  have h_mul_lo : ∀ ω, |S n ω - c| < ε → c * (x - η) ≤ x * S n ω := fun ω hω ↦ by
    have hxb : |x * (S n ω - c)| < c * η := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hω.le (abs_nonneg x)).trans_lt hε_x
    linarith [(abs_lt.mp hxb).1]
  have h_mul_hi : ∀ ω, |S n ω - c| < ε → x * S n ω ≤ c * (x + η) := fun ω hω ↦ by
    have hxb : |x * (S n ω - c)| < c * η := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hω.le (abs_nonneg x)).trans_lt hε_x
    linarith [(abs_lt.mp hxb).2]
  have h_sub_lo : {ω | X n ω ≤ c * (x - η)} ⊆
      {ω | X n ω / S n ω ≤ x} ∪ {ω | ε ≤ |S n ω - c|} := by
    intro ω hω
    by_cases hS : ε ≤ |S n ω - c|
    · exact Or.inr hS
    · refine Or.inl ?_
      have hS' : |S n ω - c| < ε := lt_of_not_ge hS
      exact (div_le_iff₀ (hS_pos ω hS')).mpr (le_trans hω (h_mul_lo ω hS'))
  have h_sub_hi : {ω | X n ω / S n ω ≤ x} ⊆
      {ω | X n ω ≤ c * (x + η)} ∪ {ω | ε ≤ |S n ω - c|} := by
    intro ω hω
    by_cases hS : ε ≤ |S n ω - c|
    · exact Or.inr hS
    · refine Or.inl ?_
      have hS' : |S n ω - c| < ε := lt_of_not_ge hS
      exact ((div_le_iff₀ (hS_pos ω hS')).mp hω).trans (h_mul_hi ω hS')
  have h_lo_meas : μ₀.real {ω | X n ω ≤ c * (x - η)} ≤
      μ₀.real {ω | X n ω / S n ω ≤ x} + μ₀.real {ω | ε ≤ |S n ω - c|} :=
    (measureReal_mono h_sub_lo (measure_ne_top μ₀ _)).trans
      (measureReal_union_le _ _)
  have h_hi_meas : μ₀.real {ω | X n ω / S n ω ≤ x} ≤
      μ₀.real {ω | X n ω ≤ c * (x + η)} + μ₀.real {ω | ε ≤ |S n ω - c|} :=
    (measureReal_mono h_sub_hi (measure_ne_top μ₀ _)).trans
      (measureReal_union_le _ _)
  exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hn₁).1, (abs_lt.mp hΦ_lo).1],
    by linarith [(abs_lt.mp hn₂).2, (abs_lt.mp hΦ_hi).2]⟩

/-- Studentized central limit theorem for a centered i.i.d. sequence `Z` with positive finite
variance (`0 < Var[Z 0; μ₀]` and `MemLp (Z 0) 2 μ₀`): `testStat (fun i ↦ Z i ω) n` converges in
distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_testStat_of_iid (hW : HasLaw W (gaussianReal 0 1) μ')
    (hZ_mem : MemLp (Z 0) 2 μ₀) (hZ_var : 0 < Var[Z 0; μ₀]) (hZ_mean : μ₀[Z 0] = 0)
    (hindep : iIndepFun Z μ₀) (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ₀ μ₀) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ testStat (fun i ↦ Z i ω) n) atTop W
      (fun _ ↦ μ₀) μ' := by
  let c : ℝ := √Var[Z 0; μ₀]
  have hc : 0 < c := Real.sqrt_pos.mpr hZ_var
  have hv : (⟨c ^ 2, sq_nonneg c⟩ : ℝ≥0) = Var[Z 0; μ₀].toNNReal := by
    ext
    simp [c, Real.sq_sqrt hZ_var.le, Real.coe_toNNReal _ (variance_nonneg _ _)]
  have hcW_law : HasLaw (fun ω ↦ c * W ω) (gaussianReal 0 ⟨c ^ 2, sq_nonneg c⟩) μ' := by
    have h := gaussianReal_const_mul hW c
    rwa [mul_zero, mul_one] at h
  have hcW_law' : HasLaw (fun ω ↦ c * W ω) (gaussianReal 0 Var[Z 0; μ₀].toNNReal) μ' :=
    hv ▸ hcW_law
  have hclt :
      TendstoInDistribution (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, Z i ω)
        atTop (fun ω ↦ c * W ω) (fun _ ↦ μ₀) μ' := by
    simpa only [hZ_mean, mul_zero, sub_zero] using
      tendstoInDistribution_inv_sqrt_mul_sum_sub hcW_law' hZ_mem hindep hident
  have hZ_aem : ∀ i, AEMeasurable (Z i) μ₀ := fun i ↦ (hident i).aemeasurable_fst
  have hs_aem : ∀ n, AEMeasurable (fun ω ↦ √(besselSampleVar (fun i ↦ Z i ω) n)) μ₀ :=
    fun n ↦ (aemeasurable_besselSampleVar hZ_aem n).sqrt
  have hslutsky := tendstoInDistribution_div_gaussianReal_std_aux hc hclt hcW_law hW hs_aem
    (tendstoInMeasure_sqrt_besselSampleVar hZ_mem hindep hident)
  simpa only [← testStat_eq_inv_sqrt_mul_sum_div] using hslutsky

/-- Bounded-continuous-test-function integral convergence corollary of the Studentized CLT for a
centered i.i.d. sequence with positive finite variance. -/
theorem tendsto_integral_bcl_testStat_of_iid (hW : HasLaw W (gaussianReal 0 1) μ')
    (hZ_mem : MemLp (Z 0) 2 μ₀) (hZ_var : 0 < Var[Z 0; μ₀]) (hZ_mean : μ₀[Z 0] = 0)
    (hindep : iIndepFun Z μ₀) (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ₀ μ₀)
    (f : ℝ →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ ω, f (testStat (fun i ↦ Z i ω) n) ∂μ₀) atTop
      (𝓝 (∫ ω, f (W ω) ∂μ')) := by
  have hdist := tendstoInDistribution_testStat_of_iid hW hZ_mem hZ_var hZ_mean hindep hident
  exact (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hdist.forall_aemeasurable hW.aemeasurable).mp hdist f

end StudentizedCLT

/-! ### Strong Calibration and Auto-Calibration Specializations -/

section CalibrationSpecializations

variable {Ω Ω' 𝓧 : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace 𝓧]
  {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
  {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → 𝓧} {μhat : 𝓧 → ℝ} {W : Ω' → ℝ}

/-- Fixed-function Studentized CLT under strong calibration (conditioned on a fixed test function
`g : 𝓧 → ℝ`): if `(Y i, X i)` are i.i.d., `μhat` is strongly calibrated for `(Y 0, X 0)`, and
`Z i = (Y i - μhat(X i)) * g(X i)` has positive finite variance, then `testStat Z n` converges in
distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_testStat_of_isCalibrated (hW : HasLaw W (gaussianReal 0 1) μ')
    (hY : ∀ i, Measurable (Y i)) (hX : ∀ i, Measurable (X i)) (hY_int : Integrable (Y 0) μ₀)
    (hcal : IsCalibrated μ₀ (X 0) (Y 0) μhat) {g : 𝓧 → ℝ} (hg : Measurable g)
    (hindep : iIndepFun (fun i ω ↦ (Y i ω, X i ω)) μ₀)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Y i ω, X i ω)) (fun ω ↦ (Y 0 ω, X 0 ω)) μ₀ μ₀)
    (hvar_pos : 0 < Var[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * g (X 0 ω); μ₀])
    (hevar_lt : eVar[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * g (X 0 ω); μ₀] < ⊤) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ testStat (fun i ↦ (Y i ω - μhat (X i ω)) * g (X i ω)) n)
      atTop W (fun _ ↦ μ₀) μ' := by
  let φ : ℝ × 𝓧 → ℝ := fun p ↦ (p.1 - μhat p.2) * g p.2
  have hφ : Measurable φ :=
    (measurable_fst.sub (hcal.measurable.comp measurable_snd)).mul (hg.comp measurable_snd)
  let Z : ℕ → Ω → ℝ := fun i ω ↦ (Y i ω - μhat (X i ω)) * g (X i ω)
  have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦ hφ.comp ((hY i).prodMk (hX i))
  have hZ_mem : MemLp (Z 0) 2 μ₀ :=
    (evariance_lt_top_iff_memLp (hZ_meas 0).aestronglyMeasurable).mp hevar_lt
  have hZ_mean : μ₀[Z 0] = 0 :=
    integral_sub_mul_eq_zero_of_isCalibrated (hX 0) hY_int hcal hg (hZ_mem.integrable one_le_two)
  have hZ_indep : iIndepFun Z μ₀ := hindep.comp (fun _ ↦ φ) (fun _ ↦ hφ)
  have hZ_ident : ∀ i, IdentDistrib (Z i) (Z 0) μ₀ μ₀ := fun i ↦ (hident i).comp hφ
  exact tendstoInDistribution_testStat_of_iid hW hZ_mem hvar_pos hZ_mean hZ_indep hZ_ident

/-- Fixed-function Studentized CLT under auto-calibration (conditioned on a fixed test function
`h : ℝ → ℝ`): if `(Y i, X i)` are i.i.d., `μhat` is auto-calibrated for `(Y 0, X 0)`, and
`Z i = (Y i - μhat(X i)) * h(μhat(X i))` has positive finite variance, then `testStat Z n`
converges in distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_testStat_of_isAutoCalibrated (hW : HasLaw W (gaussianReal 0 1) μ')
    (hY : ∀ i, Measurable (Y i)) (hX : ∀ i, Measurable (X i)) (hY_int : Integrable (Y 0) μ₀)
    (hauto : IsAutoCalibrated μ₀ (X 0) (Y 0) μhat) {h : ℝ → ℝ} (hh : Measurable h)
    (hindep : iIndepFun (fun i ω ↦ (Y i ω, X i ω)) μ₀)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Y i ω, X i ω)) (fun ω ↦ (Y 0 ω, X 0 ω)) μ₀ μ₀)
    (hvar_pos : 0 < Var[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * h (μhat (X 0 ω)); μ₀])
    (hevar_lt : eVar[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * h (μhat (X 0 ω)); μ₀] < ⊤) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ testStat (fun i ↦ (Y i ω - μhat (X i ω)) * h (μhat (X i ω))) n)
      atTop W (fun _ ↦ μ₀) μ' := by
  let φ : ℝ × 𝓧 → ℝ := fun p ↦ (p.1 - μhat p.2) * h (μhat p.2)
  have hφ : Measurable φ :=
    (measurable_fst.sub (hauto.measurable.comp measurable_snd)).mul
      ((hh.comp hauto.measurable).comp measurable_snd)
  let Z : ℕ → Ω → ℝ := fun i ω ↦ (Y i ω - μhat (X i ω)) * h (μhat (X i ω))
  have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦ hφ.comp ((hY i).prodMk (hX i))
  have hZ_mem : MemLp (Z 0) 2 μ₀ :=
    (evariance_lt_top_iff_memLp (hZ_meas 0).aestronglyMeasurable).mp hevar_lt
  have hZ_mean : μ₀[Z 0] = 0 :=
    integral_sub_mul_eq_zero_of_isAutoCalibrated (hX 0) hY_int hauto hh
      (hZ_mem.integrable one_le_two)
  have hZ_indep : iIndepFun Z μ₀ := hindep.comp (fun _ ↦ φ) (fun _ ↦ hφ)
  have hZ_ident : ∀ i, IdentDistrib (Z i) (Z 0) μ₀ μ₀ := fun i ↦ (hident i).comp hφ
  exact tendstoInDistribution_testStat_of_iid hW hZ_mem hvar_pos hZ_mean hZ_indep hZ_ident

omit [IsProbabilityMeasure μ₀] in
private lemma integrable_fst_of_map_eq {Ω_ref : Type*} [MeasurableSpace Ω_ref]
    {P_ref : Measure Ω_ref} {Y_ref : Ω_ref → ℝ} {X_ref : Ω_ref → 𝓧}
    (hX_ref : Measurable X_ref) (hY_ref_int : Integrable Y_ref P_ref)
    (hX0 : Measurable (X 0)) (hY0 : Measurable (Y 0))
    (hmap : P_ref.map (fun ω ↦ (Y_ref ω, X_ref ω)) = μ₀.map (fun ω ↦ (Y 0 ω, X 0 ω))) :
    Integrable (Y 0) μ₀ := by
  have hΦ_ref : AEMeasurable (fun ω ↦ (Y_ref ω, X_ref ω)) P_ref :=
    hY_ref_int.aemeasurable.prodMk hX_ref.aemeasurable
  have hΦ_0 : Measurable (fun ω ↦ (Y 0 ω, X 0 ω)) := hY0.prodMk hX0
  have hmapY : P_ref.map Y_ref = μ₀.map (Y 0) := by
    calc
      P_ref.map Y_ref = P_ref.map (Prod.fst ∘ fun ω ↦ (Y_ref ω, X_ref ω)) := rfl
      _ = (P_ref.map (fun ω ↦ (Y_ref ω, X_ref ω))).map Prod.fst :=
            (AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hΦ_ref).symm
      _ = (μ₀.map (fun ω ↦ (Y 0 ω, X 0 ω))).map Prod.fst := by rw [hmap]
      _ = μ₀.map (Y 0) := (Measure.map_map measurable_fst hΦ_0)
  have hid : Integrable id (P_ref.map Y_ref) :=
    (integrable_map_measure aestronglyMeasurable_id hY_ref_int.aemeasurable).mpr hY_ref_int
  rw [hmapY] at hid
  exact (integrable_map_measure aestronglyMeasurable_id hY0.aemeasurable).mp hid

/-- Reference-pair law-invariant variant of `tendstoInDistribution_testStat_of_isCalibrated`:
strong calibration on an independent reference copy `(Y_ref, X_ref)` under `P_ref` with the same
pushforward law as `(Y 0, X 0)` under `μ₀` yields the fixed-function Studentized CLT under `μ₀`. -/
theorem tendstoInDistribution_testStat_of_isCalibrated_of_map_eq
    {Ω_ref : Type*} [MeasurableSpace Ω_ref] {P_ref : Measure Ω_ref} [IsFiniteMeasure P_ref]
    {Y_ref : Ω_ref → ℝ} {X_ref : Ω_ref → 𝓧}
    (hW : HasLaw W (gaussianReal 0 1) μ')
    (hY : ∀ i, Measurable (Y i)) (hX : ∀ i, Measurable (X i))
    (hX_ref : Measurable X_ref) (hY_ref_int : Integrable Y_ref P_ref)
    (hmap : P_ref.map (fun ω ↦ (Y_ref ω, X_ref ω)) = μ₀.map (fun ω ↦ (Y 0 ω, X 0 ω)))
    (hcal : IsCalibrated P_ref X_ref Y_ref μhat) {g : 𝓧 → ℝ} (hg : Measurable g)
    (hindep : iIndepFun (fun i ω ↦ (Y i ω, X i ω)) μ₀)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Y i ω, X i ω)) (fun ω ↦ (Y 0 ω, X 0 ω)) μ₀ μ₀)
    (hvar_pos : 0 < Var[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * g (X 0 ω); μ₀])
    (hevar_lt : eVar[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * g (X 0 ω); μ₀] < ⊤) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ testStat (fun i ↦ (Y i ω - μhat (X i ω)) * g (X i ω)) n)
      atTop W (fun _ ↦ μ₀) μ' := by
  have hY0_int : Integrable (Y 0) μ₀ :=
    integrable_fst_of_map_eq hX_ref hY_ref_int (hX 0) (hY 0) hmap
  have hcal0 : IsCalibrated μ₀ (X 0) (Y 0) μhat :=
    (isCalibrated_iff_of_map_eq hX_ref (hX 0) hY_ref_int (hY 0).aemeasurable hmap).mp hcal
  exact tendstoInDistribution_testStat_of_isCalibrated hW hY hX hY0_int hcal0 hg hindep hident
    hvar_pos hevar_lt

/-- Reference-pair law-invariant variant of `tendstoInDistribution_testStat_of_isAutoCalibrated`:
auto-calibration on an independent reference copy `(Y_ref, X_ref)` under `P_ref` with the same
pushforward law as `(Y 0, X 0)` under `μ₀` yields the fixed-function Studentized CLT under `μ₀`. -/
theorem tendstoInDistribution_testStat_of_isAutoCalibrated_of_map_eq
    {Ω_ref : Type*} [MeasurableSpace Ω_ref] {P_ref : Measure Ω_ref} [IsFiniteMeasure P_ref]
    {Y_ref : Ω_ref → ℝ} {X_ref : Ω_ref → 𝓧}
    (hW : HasLaw W (gaussianReal 0 1) μ')
    (hY : ∀ i, Measurable (Y i)) (hX : ∀ i, Measurable (X i))
    (hX_ref : Measurable X_ref) (hY_ref : Measurable Y_ref) (hY_ref_int : Integrable Y_ref P_ref)
    (hmap : P_ref.map (fun ω ↦ (Y_ref ω, X_ref ω)) = μ₀.map (fun ω ↦ (Y 0 ω, X 0 ω)))
    (hauto : IsAutoCalibrated P_ref X_ref Y_ref μhat) {h : ℝ → ℝ} (hh : Measurable h)
    (hindep : iIndepFun (fun i ω ↦ (Y i ω, X i ω)) μ₀)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Y i ω, X i ω)) (fun ω ↦ (Y 0 ω, X 0 ω)) μ₀ μ₀)
    (hvar_pos : 0 < Var[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * h (μhat (X 0 ω)); μ₀])
    (hevar_lt : eVar[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * h (μhat (X 0 ω)); μ₀] < ⊤) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ testStat (fun i ↦ (Y i ω - μhat (X i ω)) * h (μhat (X i ω))) n)
      atTop W (fun _ ↦ μ₀) μ' := by
  have hY0_int : Integrable (Y 0) μ₀ :=
    integrable_fst_of_map_eq hX_ref hY_ref_int (hX 0) (hY 0) hmap
  have hauto0 : IsAutoCalibrated μ₀ (X 0) (Y 0) μhat :=
    (isAutoCalibrated_iff_of_map_eq hX_ref (hX 0) hY_ref (hY 0) hmap).mp hauto
  exact tendstoInDistribution_testStat_of_isAutoCalibrated hW hY hX hY0_int hauto0 hh hindep hident
    hvar_pos hevar_lt

end CalibrationSpecializations

end Papers.arxiv_2606_08084
