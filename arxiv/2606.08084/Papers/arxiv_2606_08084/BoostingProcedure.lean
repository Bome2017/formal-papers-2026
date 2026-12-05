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

public import Papers.arxiv_2606_08084.AsymptoticTests
public import TauCeti.Probability.Process.EmpiricalMeasure
public import TauCeti.Probability.Quantile

import Papers.arxiv_2606_08084.ErrataCounterexamples
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Boosting-Tree Calibration and Auto-Calibration Testing Procedures

Procedural theory from Sections 3.1–3.4 of Selim Gatti, *Assessing model calibration with
boosting trees* (`arXiv:2606.08084v2`, 2026), proved under standard Lean axioms.

## Main declarations

* `IsCalTestWeight`, `isCalTestWeight_signTestWeight`, `IsCalTestWeight.eq_const_of_eq`,
  `IsCalTestWeight.ae_eq_const_of_ae_eq`: Section 3.3 strong-calibration test-weight conditions
  and constant reduction.
* `abs_testStat_const_mul_twoSided`, `abs_testStat_eq_of_isCalTestWeight_eq`: sharp two-sided
  scale invariance of `|T_n^{\mathrm{sc}}|` (`rem theory cal`).
* `twoSidedNormalCrit`, `tendsto_prob_twoSided_rejection_level`,
  `tendsto_prob_twoSided_rejection_cal`, `tendsto_prob_twoSided_rejection_auto_cal`,
  `prop_theory_cal_fixed_boosting_size`: two-sided asymptotic level-`α` rejection and Remark 3.2.
* `measurable_boostingIterate`, `measurable_uncurry_boostingIterate`,
  `measurable_uncurry_signTestWeight_boostingIterate`,
  `isCalTestWeight_signTestWeight_boostingIterate`,
  `signTestWeight_boostingIterate_eq_one_of_pos`,
  `signTestWeight_boostingIterate_eq_neg_one_of_neg`,
  `signTestWeight_boostingIterate_eq_c_of_zero`, `prop_theory_cal_of_boostingIterate`,
  `exists_boostingIterate_signTestWeight_witness`: wiring of `boostingIterate` to
  `signTestWeight`, `IsCalTestWeight`, `prop_theory_cal_of_boostingSample`, and concrete witness.
* `existsUnique_factorOnRange`, `exists_measurable_factor_of_comap`,
  `exists_measurable_boosting_factor_of_comap`, `exists_conflicting_biases_on_levelSet`:
  auto-calibration factorization on the mean estimate space and level-set obstruction
  (`Section 3.4`).
* `condBoostMean`, `measurable_condBoostMean`, `condBoostMean_ae_eq_condExp`: conditional
  boosted mean `m ↦ 𝔼[μ̂^boost_{ℓ,B}(X) | μ̂_ℓ(X) = m]` on the mean estimate space (`Section 3.4`).
* `recalMean`, `measurable_recalMean`, `recalMean_ae_eq_condExp`,
  `isAutoCalibrated_iff_ae_eq_recalMean`: recalibration map `m ↦ 𝔼[Y | μ̂_ℓ(X) = m]` and its
  characterization of auto-calibration (`Section 3.4`).
* `IsAutoCalTestWeight`, `isAutoCalTestWeight_iff_isCalTestWeight`,
  `isAutoCalTestWeight_signTestWeight`, `IsAutoCalTestWeight.eq_const_of_eq`,
  `IsAutoCalTestWeight.ae_eq_const_of_ae_eq`, `abs_testStat_eq_of_isAutoCalTestWeight_eq`:
  Section 3.4 auto-calibration test-weight conditions and constant reduction.
* `accumCurve`, `denuitSupStat`: Denuit et al.'s accumulation curve and supremum statistic.
* `joint_boosting_asymptotic_witness`: joint `[StandardBorelSpace Ω]` non-vacuity witness for
  Proposition 3.1 (`prop_theory_cal`) and Section 3.4 (`prop_theory_auto_cal`).

## Source correspondence

* Section 3.2–3.3 (`Manuscript.tex:521-527, 631-637`):
  `isCalTestWeight_signTestWeight_boostingIterate`, `signTestWeight_boostingIterate_eq_one_of_pos`,
  `signTestWeight_boostingIterate_eq_neg_one_of_neg`, `signTestWeight_boostingIterate_eq_c_of_zero`,
  `measurable_boostingIterate`, `measurable_uncurry_boostingIterate`,
  `measurable_uncurry_signTestWeight_boostingIterate`, `prop_theory_cal_of_boostingIterate`,
  `exists_boostingIterate_signTestWeight_witness`.
* Section 3.3, Remark 3.2 (`\label{rem prop calibration}`, `Manuscript.tex:613-616`):
  `prop_theory_cal_fixed_boosting_size`.
* Section 3.3 & `rem theory cal` (`Manuscript.tex:621-653`, `T_n^{\mathrm{sc}}`):
  `IsCalTestWeight`, `isCalTestWeight_signTestWeight`, `IsCalTestWeight.eq_const_of_eq`,
  `IsCalTestWeight.ae_eq_const_of_ae_eq`, `abs_testStat_const_mul_twoSided`,
  `abs_testStat_eq_of_isCalTestWeight_eq`, `twoSidedNormalCrit`,
  `tendsto_prob_twoSided_rejection_level`, `tendsto_prob_twoSided_rejection_cal`.
* Section 3.4 (`Manuscript.tex:663-776`, `\label{convergence auto cal}` at lines `671-681`, and
  `Eq. (accumaltion Denuit)` at lines `760-767`): `tendsto_prob_twoSided_rejection_auto_cal`,
  `existsUnique_factorOnRange`, `exists_measurable_factor_of_comap`,
  `exists_measurable_boosting_factor_of_comap`, `exists_conflicting_biases_on_levelSet`,
  `condBoostMean`, `recalMean`, `IsAutoCalTestWeight`, `accumCurve`, `denuitSupStat`.
* Proposition 3.1 (`\label{prop theory cal}`, `Manuscript.tex:594-611`) and Section 3.4
  (`\label{convergence auto cal}`, `Manuscript.tex:671-681`) non-vacuity witness:
  `joint_boosting_asymptotic_witness`.

## Formalization notes

See `Papers.arxiv_2606_08084.ErrataCounterexamples` (`ErrataCounterexamples.lean`) and
`Papers/arxiv_2606_08084/README.md` (`## Formalization Notes`) for the sign dependence of
`T_n^{\mathrm{sc}}` in `rem theory cal` (`Manuscript.tex:650-653`) under constant test functions
`g ≡ c < 0` and the sharp two-sided resolution proved in `abs_testStat_const_mul_twoSided`,
`abs_testStat_eq_of_isCalTestWeight_eq`, and `abs_testStat_eq_of_isAutoCalTestWeight_eq`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2606_08084

/-! ### Calibration test weight conditions and two-sided scale invariance -/

section TestWeightConditions

/-- Calibration test-weight conditions: for nonzero tie constant `c`, `g` is strictly positive
where `μhat x < μboost x`, equals `c` where `μboost x = μhat x`, and is strictly negative where
`μboost x < μhat x`. -/
def IsCalTestWeight {𝓧 : Type*} (μboost μhat : 𝓧 → ℝ) (c : ℝ) (g : 𝓧 → ℝ) : Prop :=
  c ≠ 0 ∧ (∀ x, μhat x < μboost x → 0 < g x) ∧
    (∀ x, μboost x = μhat x → g x = c) ∧ (∀ x, μboost x < μhat x → g x < 0)

/-- Definitional unfolding of `IsCalTestWeight`. -/
theorem isCalTestWeight_def {𝓧 : Type*} (μboost μhat : 𝓧 → ℝ) (c : ℝ) (g : 𝓧 → ℝ) :
    IsCalTestWeight μboost μhat c g =
      (c ≠ 0 ∧ (∀ x, μhat x < μboost x → 0 < g x) ∧
        (∀ x, μboost x = μhat x → g x = c) ∧ (∀ x, μboost x < μhat x → g x < 0)) := by rfl

/-- Simp normal form for `IsCalTestWeight`. -/
@[simp, grind =]
theorem isCalTestWeight_iff {𝓧 : Type*} {μboost μhat : 𝓧 → ℝ} {c : ℝ} {g : 𝓧 → ℝ} :
    IsCalTestWeight μboost μhat c g ↔
      c ≠ 0 ∧ (∀ x, μhat x < μboost x → 0 < g x) ∧
        (∀ x, μboost x = μhat x → g x = c) ∧ (∀ x, μboost x < μhat x → g x < 0) := by
  exact Iff.rfl

/-- For `c ≠ 0`, `signTestWeight c μboost μhat` satisfies `IsCalTestWeight`. -/
theorem isCalTestWeight_signTestWeight {𝓧 : Type*} (μboost μhat : 𝓧 → ℝ) {c : ℝ}
    (hc : c ≠ 0) : IsCalTestWeight μboost μhat c (signTestWeight c μboost μhat) := by
  refine isCalTestWeight_iff.mpr ⟨hc, ?_, ?_, ?_⟩
  · intro x hx; simp only [signTestWeight_apply, hx, ↓reduceIte]; norm_num
  · intro x hx; simp only [signTestWeight_apply, hx, lt_self_iff_false, ↓reduceIte]
  · intro x hx; simp only [signTestWeight_apply, not_lt.mpr hx.le, hx.ne, ↓reduceIte]; norm_num

/-- Constant-function non-degeneracy: if `μboost = μhat` everywhere, any calibration test weight
`g` reduces to the nonzero constant `c`. -/
theorem IsCalTestWeight.eq_const_of_eq {𝓧 : Type*} {μboost μhat g : 𝓧 → ℝ} {c : ℝ}
    (hg : IsCalTestWeight μboost μhat c g) (heq : ∀ x, μboost x = μhat x) : g = fun _ ↦ c := by
  ext x; exact (isCalTestWeight_iff.mp hg).2.2.1 x (heq x)

/-- Almost-everywhere constant reduction: if `μboost (X ω) = μhat (X ω)` `P`-a.e., then
`g (X ω) = c` `P`-a.e. -/
theorem IsCalTestWeight.ae_eq_const_of_ae_eq {Ω 𝓧 : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → 𝓧} {μboost μhat g : 𝓧 → ℝ} {c : ℝ}
    (hg : IsCalTestWeight μboost μhat c g)
    (hae : (fun ω ↦ μboost (X ω)) =ᵐ[P] fun ω ↦ μhat (X ω)) :
    (fun ω ↦ g (X ω)) =ᵐ[P] fun _ ↦ c := by
  filter_upwards [hae] with ω hω; exact (isCalTestWeight_iff.mp hg).2.2.1 (X ω) hω

/-- Sharp two-sided scale invariance: for every nonzero constant `c`, rejecting
`|T_n^{\mathrm{sc}}| > z` is invariant under multiplying residuals by `c`. -/
theorem abs_testStat_const_mul_twoSided {c : ℝ} (hc : c ≠ 0) (R : ℕ → ℝ) (n : ℕ) (z : ℝ) :
    z < |testStat (fun i ↦ c * R i) n| ↔ z < |testStat R n| := by
  rw [abs_testStat_const_mul hc R n]

/-- When `μboost = μhat` everywhere and `g` satisfies `IsCalTestWeight μboost μhat c g`, the
absolute Studentized statistic `|T_n^{\mathrm{sc}}|` equals the unweighted residual statistic,
independent of the nonzero constant `c`. -/
theorem abs_testStat_eq_of_isCalTestWeight_eq {𝓧 : Type*} {μboost μhat g : 𝓧 → ℝ} {c : ℝ}
    (hg : IsCalTestWeight μboost μhat c g) (heq : ∀ x, μboost x = μhat x)
    (Y : ℕ → ℝ) (X : ℕ → 𝓧) (n : ℕ) :
    |testStat (fun i ↦ (Y i - μhat (X i)) * g (X i)) n| =
      |testStat (fun i ↦ Y i - μhat (X i)) n| := by
  have hmul : (fun i ↦ (Y i - μhat (X i)) * g (X i)) = fun i ↦ c * (Y i - μhat (X i)) := by
    ext i; rw [hg.eq_const_of_eq heq, mul_comm]
  rw [hmul, abs_testStat_const_mul (isCalTestWeight_iff.mp hg).1]

end TestWeightConditions

/-! ### Two-sided Gaussian critical value and asymptotic rejection level -/

section TwoSidedRejection

/-- Two-sided standard Gaussian critical value `Φ⁻¹(1 - α / 2)`. -/
noncomputable def twoSidedNormalCrit (α : ℝ) : ℝ :=
  (gaussianReal 0 1).quantile (1 - α / 2)

/-- Function-level unfolding of `twoSidedNormalCrit`. -/
theorem twoSidedNormalCrit_def :
    twoSidedNormalCrit = fun α ↦ (gaussianReal 0 1).quantile (1 - α / 2) := by rfl

/-- Pointwise evaluation of `twoSidedNormalCrit`. -/
@[simp, grind =]
theorem twoSidedNormalCrit_apply (α : ℝ) :
    twoSidedNormalCrit α = (gaussianReal 0 1).quantile (1 - α / 2) := by rfl

/-- For `α ∈ (0, 1)`, the two-sided standard normal critical value `twoSidedNormalCrit α` is
strictly positive. -/
theorem twoSidedNormalCrit_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < twoSidedNormalCrit α := by
  have : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hq_half : (gaussianReal 0 1).quantile (1 / 2) = 0 := by
    have hcdf0 : cdf (gaussianReal 0 1) 0 = 1 / 2 :=
      TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
    rw [← hcdf0]
    exact Measure.quantile_cdf (gaussianReal 0 1)
      ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _)
      (by rw [hcdf0]; exact ⟨by norm_num, by norm_num⟩)
  rw [twoSidedNormalCrit_apply]
  calc
    (0 : ℝ) = (gaussianReal 0 1).quantile (1 / 2) := hq_half.symm
    _ < (gaussianReal 0 1).quantile (1 - α / 2) :=
      Measure.strictMonoOn_quantile_of_noAtoms (gaussianReal 0 1)
        ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith)

private lemma measurable_testStat_of_measurable {Ω : Type*} [MeasurableSpace Ω]
    {Z : ℕ → Ω → ℝ} (hZ : ∀ i, Measurable (Z i)) (n : ℕ) :
    Measurable fun ω ↦ testStat (fun i ↦ Z i ω) n := by
  simp only [testStat_apply, sampleMean_apply, besselSampleVar_apply]
  have hm : Measurable fun ω ↦ (∑ i ∈ Finset.range n, Z i ω) / (n : ℝ) :=
    (Finset.measurable_sum _ fun i _ ↦ hZ i).div_const _
  exact hm.div
    (((Finset.measurable_sum _ fun i _ ↦ ((hZ i).sub hm).pow_const 2).div_const _).div_const
      _).sqrt

/-- Asymptotic level-`α` rejection for any sequence `T n` converging in distribution to
`𝓝(0, 1)`. -/
theorem tendsto_prob_twoSided_rejection_level
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {T : ℕ → Ω → ℝ} {W : Ω' → ℝ}
    (hT : ∀ n, Measurable (T n)) (hW : HasLaw W (gaussianReal 0 1) P')
    (htend : TendstoInDistribution T atTop W (fun _ ↦ P) P')
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n ↦ P.real {ω | twoSidedNormalCrit α < |T n ω|}) atTop (𝓝 α) := by
  let z : ℝ := twoSidedNormalCrit α
  let Φ : ℝ → ℝ := cdf (gaussianReal 0 1)
  have hz_pos : 0 < z := twoSidedNormalCrit_pos hα0 hα1
  have : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hΦ_z : Φ z = 1 - α / 2 :=
    Measure.cdf_quantile_of_noAtoms (gaussianReal 0 1) (by linarith) (by linarith)
  have hΦ_neg_z : Φ (-z) = 1 - Φ z := TauCeti.Probability.cdf_gaussianReal_zero_one_neg z
  have hdiff_eq : Φ z - Φ (-z) = 1 - α := by rw [hΦ_neg_z, hΦ_z]; ring
  have hpoint : ∀ x : ℝ, Tendsto (fun n ↦ P.real {ω | T n ω ≤ x}) atTop (𝓝 (Φ x)) := by
    have : NullSingletonClass (P'.map W) := by
      rw [hW.map_eq]; exact nullSingletonClass_gaussianReal one_ne_zero
    intro x
    have hcdf := htend.tendsto_cdf x
    rw [hW.map_eq] at hcdf
    refine hcdf.congr fun n ↦ ?_
    have : IsProbabilityMeasure (P.map (T n)) :=
      (Measure.isProbabilityMeasure_map_iff (hT n).aemeasurable).mpr inferInstance
    rw [cdf_eq_real, Measure.real_def, Measure.map_apply (hT n) measurableSet_Iic,
      ← Measure.real_def]
    rfl
  have hle_tend : Tendsto (fun n ↦ P.real {ω | |T n ω| ≤ z}) atTop (𝓝 (1 - α)) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hcont : ContinuousAt Φ (-z) :=
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (-z)).continuousAt
    obtain ⟨ε, hε, hΦε⟩ := Metric.continuousAt_iff.mp hcont (δ / 2) (by positivity)
    let ε' : ℝ := ε / 2
    have hε' : 0 < ε' := by positivity
    have hΦ_close : |Φ (-z - ε') - Φ (-z)| < δ / 2 := by
      refine hΦε ?_
      rw [Real.dist_eq, sub_neg_eq_add, show -z - ε' + z = -ε' by ring, abs_neg, abs_of_pos hε']
      dsimp only [ε']; linarith
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (show
      Tendsto (fun n ↦ P.real {ω | T n ω ≤ z} - P.real {ω | T n ω ≤ -z}) atTop (𝓝 (1 - α))
      from by simpa [hdiff_eq] using (hpoint z).sub (hpoint (-z))) (δ / 2) (by positivity)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp
      ((hpoint z).sub (hpoint (-z - ε'))) (δ / 2) (by positivity)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have hn1 := hN₁ n (le_trans (le_max_left _ _) hn)
    have hn2 := hN₂ n (le_trans (le_max_right _ _) hn)
    rw [Real.dist_eq] at hn1 hn2 ⊢
    have h_sand_low :
        P.real {ω | T n ω ≤ z} - P.real {ω | T n ω ≤ -z} ≤ P.real {ω | |T n ω| ≤ z} := by
      rw [← measureReal_sdiff (fun ω hω ↦ (Set.mem_ofPred_eq.mp hω).trans (by linarith))
        (measurableSet_le (hT n) measurable_const) (measure_ne_top P _)]
      refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)
      rw [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_le] at hω
      exact abs_le.mpr ⟨hω.2.le, hω.1⟩
    have h_sand_hi :
        P.real {ω | |T n ω| ≤ z} ≤ P.real {ω | T n ω ≤ z} - P.real {ω | T n ω ≤ -z - ε'} := by
      rw [← measureReal_sdiff (fun ω hω ↦ (Set.mem_ofPred_eq.mp hω).trans (by linarith))
        (measurableSet_le (hT n) measurable_const) (measure_ne_top P _)]
      refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)
      have hω' := abs_le.mp (Set.mem_ofPred_eq.mp hω)
      rw [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_le]
      exact ⟨hω'.2, by linarith⟩
    exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hn1).1],
      by linarith [(abs_lt.mp hn2).2, (abs_lt.mp hΦ_close).1]⟩
  have hcomp_eq : ∀ n, P.real {ω | twoSidedNormalCrit α < |T n ω|} =
      1 - P.real {ω | |T n ω| ≤ z} := fun n ↦ by
    have hset : {ω | twoSidedNormalCrit α < |T n ω|} = ({ω | |T n ω| ≤ z})ᶜ := by
      ext ω; simp [z, not_le]
    have hm_abs : Measurable fun ω ↦ |T n ω| := continuous_abs.measurable.comp (hT n)
    rw [hset, measureReal_compl (measurableSet_le hm_abs measurable_const), probReal_univ]
  simpa only [hcomp_eq, sub_sub_cancel] using (tendsto_const_nhds (x := (1 : ℝ))).sub hle_tend

/-- Asymptotic level-`α` rejection for the strong calibration boosting test `T_n^{\mathrm{sc}}`
under `prop_theory_cal`. -/
theorem tendsto_prob_twoSided_rejection_cal
    {Ω Ω' 𝓧 β : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace 𝓧] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → 𝓧} {B : Ω → β} {μhat : 𝓧 → ℝ} {g : β → 𝓧 → ℝ}
    {W : Ω' → ℝ} (hW : HasLaw W (gaussianReal 0 1) P')
    (hY : ∀ i, Measurable (Y i)) (hX : ∀ i, Measurable (X i)) (hB : Measurable B)
    (hg : Measurable (Function.uncurry g)) (hY_int : Integrable (Y 0) P)
    (hcal : IsCalibrated P (X 0) (Y 0) μhat)
    (hindep_T : iIndepFun (fun i ω ↦ (Y i ω, X i ω)) P)
    (hident_T : ∀ i, IdentDistrib (fun ω ↦ (Y i ω, X i ω)) (fun ω ↦ (Y 0 ω, X 0 ω)) P P)
    (hTB_indep : IndepFun (fun ω i ↦ (Y i ω, X i ω)) B P)
    (hvar :
      ∀ᵐ ω₀ ∂P,
        0 < Var[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * g (B ω) (X 0 ω);
          condExpKernel P (MeasurableSpace.comap B inferInstance) ω₀] ∧
        eVar[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * g (B ω) (X 0 ω);
          condExpKernel P (MeasurableSpace.comap B inferInstance) ω₀] < ⊤)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto
      (fun n ↦ P.real {ω | twoSidedNormalCrit α <
        |testStat (fun i ↦ (Y i ω - μhat (X i ω)) * g (B ω) (X i ω)) n|})
      atTop (𝓝 α) := by
  have hprop := prop_theory_cal hW hY hX hB hg hY_int hcal hindep_T hident_T hTB_indep hvar
  exact tendsto_prob_twoSided_rejection_level
    (measurable_testStat_of_measurable fun i ↦
      ((hY i).sub (hcal.measurable.comp (hX i))).mul (hg.comp (hB.prodMk (hX i))))
    hW hprop.2.2.2 hα0 hα1

/-- Asymptotic level-`α` rejection for the auto-calibration boosting test `T_n^{\mathrm{ac}}`
under `prop_theory_auto_cal`. -/
theorem tendsto_prob_twoSided_rejection_auto_cal
    {Ω Ω' 𝓧 β : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace 𝓧] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → 𝓧} {B : Ω → β} {μhat : 𝓧 → ℝ} {h : β → ℝ → ℝ}
    {W : Ω' → ℝ} (hW : HasLaw W (gaussianReal 0 1) P')
    (hY : ∀ i, Measurable (Y i)) (hX : ∀ i, Measurable (X i)) (hB : Measurable B)
    (hh : Measurable (Function.uncurry h)) (hY_int : Integrable (Y 0) P)
    (hauto : IsAutoCalibrated P (X 0) (Y 0) μhat)
    (hindep_T : iIndepFun (fun i ω ↦ (Y i ω, X i ω)) P)
    (hident_T : ∀ i, IdentDistrib (fun ω ↦ (Y i ω, X i ω)) (fun ω ↦ (Y 0 ω, X 0 ω)) P P)
    (hTB_indep : IndepFun (fun ω i ↦ (Y i ω, X i ω)) B P)
    (hvar :
      ∀ᵐ ω₀ ∂P,
        0 < Var[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * h (B ω) (μhat (X 0 ω));
          condExpKernel P (MeasurableSpace.comap B inferInstance) ω₀] ∧
        eVar[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * h (B ω) (μhat (X 0 ω));
          condExpKernel P (MeasurableSpace.comap B inferInstance) ω₀] < ⊤)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto
      (fun n ↦ P.real {ω | twoSidedNormalCrit α <
        |testStat (fun i ↦ (Y i ω - μhat (X i ω)) * h (B ω) (μhat (X i ω))) n|})
      atTop (𝓝 α) := by
  have hprop := prop_theory_auto_cal hW hY hX hB hh hY_int hauto hindep_T hident_T hTB_indep hvar
  exact tendsto_prob_twoSided_rejection_level
    (measurable_testStat_of_measurable fun i ↦
      ((hY i).sub (hauto.measurable.comp (hX i))).mul
        (hh.comp (hB.prodMk (hauto.measurable.comp (hX i)))))
    hW hprop.2.2.2 hα0 hα1

/-- For any fixed boosting sample size `m : ℕ`, the strong calibration test statistic
`T_n^{\mathrm{sc}}` converges conditionally and unconditionally in distribution to `𝓝(0, 1)` as
the test-set size `n → ∞`, and achieves asymptotic two-sided rejection level `α`. -/
theorem prop_theory_cal_fixed_boosting_size
    {Ω Ω' 𝓧 : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace 𝓧]
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {m : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → 𝓧} {Y_B : Fin m → Ω → ℝ} {X_B : Fin m → Ω → 𝓧}
    {μhat : 𝓧 → ℝ} {g_B : (Fin m → ℝ × 𝓧) → 𝓧 → ℝ} {W : Ω' → ℝ}
    (hW : HasLaw W (gaussianReal 0 1) P')
    (hY : ∀ i, Measurable (Y i)) (hX : ∀ i, Measurable (X i))
    (hYB : ∀ j, Measurable (Y_B j)) (hXB : ∀ j, Measurable (X_B j))
    (hg_B : Measurable (Function.uncurry g_B)) (hY_int : Integrable (Y 0) P)
    (hcal : IsCalibrated P (X 0) (Y 0) μhat)
    (hindep_T : iIndepFun (fun i ω ↦ (Y i ω, X i ω)) P)
    (hident_T : ∀ i, IdentDistrib (fun ω ↦ (Y i ω, X i ω)) (fun ω ↦ (Y 0 ω, X 0 ω)) P P)
    (hTB_indep :
      IndepFun (fun ω i ↦ (Y i ω, X i ω)) (fun ω (j : Fin m) ↦ (Y_B j ω, X_B j ω)) P)
    (hvar :
      ∀ᵐ ω₀ ∂P,
        0 < Var[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * g_B (fun j ↦ (Y_B j ω, X_B j ω)) (X 0 ω);
          condExpKernel P (MeasurableSpace.comap
            (fun ω (j : Fin m) ↦ (Y_B j ω, X_B j ω)) inferInstance) ω₀] ∧
        eVar[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * g_B (fun j ↦ (Y_B j ω, X_B j ω)) (X 0 ω);
          condExpKernel P (MeasurableSpace.comap
            (fun ω (j : Fin m) ↦ (Y_B j ω, X_B j ω)) inferInstance) ω₀] < ⊤) :
    let B' : Ω → (Fin m → ℝ × 𝓧) := fun ω j ↦ (Y_B j ω, X_B j ω)
    (∀ᵐ ω₀ ∂P, @TendstoInDistribution _ _ _ _ _ _ _ _ _
      (fun (n : ℕ) ω ↦ testStat (fun i ↦ (Y i ω - μhat (X i ω)) * g_B (B' ω) (X i ω)) n)
      atTop W (fun _ ↦ condExpKernel P (MeasurableSpace.comap B' inferInstance) ω₀)
      (fun _ ↦ inferInstance) P' inferInstance) ∧
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ testStat (fun i ↦ (Y i ω - μhat (X i ω)) * g_B (B' ω) (X i ω)) n)
      atTop W (fun _ ↦ P) P' ∧
    ∀ {α : ℝ}, 0 < α → α < 1 →
      Tendsto (fun n ↦ P.real {ω | twoSidedNormalCrit α <
        |testStat (fun i ↦ (Y i ω - μhat (X i ω)) * g_B (B' ω) (X i ω)) n|})
        atTop (𝓝 α) := by
  intro B'
  have hprop := prop_theory_cal_of_boostingSample hW hY hX hYB hXB hg_B hY_int hcal
    hindep_T hident_T hTB_indep hvar
  exact ⟨hprop.2.2.1, hprop.2.2.2, fun hα0 hα1 ↦ tendsto_prob_twoSided_rejection_cal hW hY hX
    (Measurable.of_eval fun j ↦ (hYB j).prodMk (hXB j)) hg_B hY_int hcal
    hindep_T hident_T hTB_indep hvar hα0 hα1⟩

end TwoSidedRejection

/-! ### Additive boosting iterates, sign weights, and finite-sample CLT specialization -/

section BoostingIterateProcedure

/-- Measurability of the `M`-step boosting iterate `boostingIterate μ₀ β t M`. -/
@[fun_prop]
theorem measurable_boostingIterate {𝓧 : Type*} [MeasurableSpace 𝓧]
    {μ₀ : 𝓧 → ℝ} {β : ℕ → ℝ} {t : ℕ → 𝓧 → ℝ}
    (hμ₀ : Measurable μ₀) (ht : ∀ k, Measurable (t k)) (M : ℕ) :
    Measurable (boostingIterate μ₀ β t M) := by
  have heq : boostingIterate μ₀ β t M =
      fun x ↦ μ₀ x + ∑ k ∈ Finset.range M, β (k + 1) * t (k + 1) x :=
    funext (boostingIterate_eq_sum μ₀ β t M)
  rw [heq]
  exact hμ₀.add (Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (ht (k + 1)))

/-- Joint measurability of `(s, x) ↦ boostingIterate μ₀ (β s) (t s) M x` on `S × 𝓧`. -/
theorem measurable_uncurry_boostingIterate {S 𝓧 : Type*} [MeasurableSpace S] [MeasurableSpace 𝓧]
    {μ₀ : 𝓧 → ℝ} {β : S → ℕ → ℝ} {t : S → ℕ → 𝓧 → ℝ}
    (hμ₀ : Measurable μ₀) (hβ : ∀ k, Measurable fun s ↦ β s k)
    (ht : ∀ k, Measurable fun p : S × 𝓧 ↦ t p.1 k p.2) (M : ℕ) :
    Measurable fun p : S × 𝓧 ↦ boostingIterate μ₀ (β p.1) (t p.1) M p.2 := by
  have heq : (fun p : S × 𝓧 ↦ boostingIterate μ₀ (β p.1) (t p.1) M p.2) =
      fun p ↦ μ₀ p.2 + ∑ k ∈ Finset.range M, β p.1 (k + 1) * t p.1 (k + 1) p.2 :=
    funext fun p ↦ boostingIterate_eq_sum μ₀ (β p.1) (t p.1) M p.2
  rw [heq]
  exact (hμ₀.comp measurable_snd).add (Finset.measurable_sum _ fun k _ ↦
    ((hβ (k + 1)).comp measurable_fst).mul (ht (k + 1)))

/-- Joint measurability of `(s, x) ↦ signTestWeight c (boostingIterate μ₀ (β s) (t s) M) μhat x`
on `S × 𝓧`. -/
theorem measurable_uncurry_signTestWeight_boostingIterate {S 𝓧 : Type*}
    [MeasurableSpace S] [MeasurableSpace 𝓧]
    (c : ℝ) {μ₀ μhat : 𝓧 → ℝ} {β : S → ℕ → ℝ} {t : S → ℕ → 𝓧 → ℝ}
    (hμ₀ : Measurable μ₀) (hμhat : Measurable μhat)
    (hβ : ∀ k, Measurable fun s ↦ β s k)
    (ht : ∀ k, Measurable fun p : S × 𝓧 ↦ t p.1 k p.2) (M : ℕ) :
    Measurable fun p : S × 𝓧 ↦
      signTestWeight c (boostingIterate μ₀ (β p.1) (t p.1) M) μhat p.2 := by
  have heq : (fun p : S × 𝓧 ↦
      signTestWeight c (boostingIterate μ₀ (β p.1) (t p.1) M) μhat p.2) =
      signTestWeight c (fun p : S × 𝓧 ↦ boostingIterate μ₀ (β p.1) (t p.1) M p.2)
        (fun p : S × 𝓧 ↦ μhat p.2) := by
    ext p; simp only [signTestWeight_apply]
  rw [heq]
  exact measurable_signTestWeight c (measurable_uncurry_boostingIterate hμ₀ hβ ht M)
    (hμhat.comp measurable_snd)

/-- For `c ≠ 0`, `signTestWeight c (boostingIterate μ₀ β t M) μhat` satisfies `IsCalTestWeight`. -/
theorem isCalTestWeight_signTestWeight_boostingIterate {𝓧 : Type*}
    (μ₀ μhat : 𝓧 → ℝ) (β : ℕ → ℝ) (t : ℕ → 𝓧 → ℝ) (M : ℕ) {c : ℝ} (hc : c ≠ 0) :
    IsCalTestWeight (boostingIterate μ₀ β t M) μhat c
      (signTestWeight c (boostingIterate μ₀ β t M) μhat) :=
  isCalTestWeight_signTestWeight (boostingIterate μ₀ β t M) μhat hc

/-- When the `M`-step boosting increment sum is strictly positive at `x`, `signTestWeight`
comparing `boostingIterate μhat β t M` to `μhat` evaluates to `1`. -/
theorem signTestWeight_boostingIterate_eq_one_of_pos {𝓧 : Type*} (c : ℝ)
    (μhat : 𝓧 → ℝ) (β : ℕ → ℝ) (t : ℕ → 𝓧 → ℝ) (M : ℕ) {x : 𝓧}
    (hpos : 0 < ∑ k ∈ Finset.range M, β (k + 1) * t (k + 1) x) :
    signTestWeight c (boostingIterate μhat β t M) μhat x = 1 := by
  rw [signTestWeight_apply, boostingIterate_eq_sum]
  simp only [lt_add_of_pos_right (μhat x) hpos, ↓reduceIte]

/-- When the `M`-step boosting increment sum is strictly negative at `x`, `signTestWeight`
comparing `boostingIterate μhat β t M` to `μhat` evaluates to `-1`. -/
theorem signTestWeight_boostingIterate_eq_neg_one_of_neg {𝓧 : Type*} (c : ℝ)
    (μhat : 𝓧 → ℝ) (β : ℕ → ℝ) (t : ℕ → 𝓧 → ℝ) (M : ℕ) {x : 𝓧}
    (hneg : ∑ k ∈ Finset.range M, β (k + 1) * t (k + 1) x < 0) :
    signTestWeight c (boostingIterate μhat β t M) μhat x = -1 := by
  rw [signTestWeight_apply, boostingIterate_eq_sum]
  have hlt : μhat x + ∑ k ∈ Finset.range M, β (k + 1) * t (k + 1) x < μhat x := by linarith
  simp only [not_lt.mpr hlt.le, hlt.ne, ↓reduceIte]

/-- When the `M`-step boosting increment sum vanishes at `x`, `signTestWeight` comparing
`boostingIterate μhat β t M` to `μhat` evaluates to `c`. -/
theorem signTestWeight_boostingIterate_eq_c_of_zero {𝓧 : Type*} (c : ℝ)
    (μhat : 𝓧 → ℝ) (β : ℕ → ℝ) (t : ℕ → 𝓧 → ℝ) (M : ℕ) {x : 𝓧}
    (hzero : ∑ k ∈ Finset.range M, β (k + 1) * t (k + 1) x = 0) :
    signTestWeight c (boostingIterate μhat β t M) μhat x = c := by
  rw [signTestWeight_apply, boostingIterate_eq_sum, hzero, add_zero]
  simp only [lt_self_iff_false, ↓reduceIte]

/-- Finite-boosting-sample specialization of `prop_theory_cal_of_boostingSample` using the
`M`-step additive boosting iterate `boostingIterate μhat (β s) (t s) M` and its induced sign test
weight `g_B s x := signTestWeight c (boostingIterate μhat (β s) (t s) M) μhat x`. -/
theorem prop_theory_cal_of_boostingIterate
    {Ω Ω' 𝓧 : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace 𝓧]
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {m M : ℕ} {c : ℝ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → 𝓧}
    {Y_B : Fin m → Ω → ℝ} {X_B : Fin m → Ω → 𝓧} {μhat : 𝓧 → ℝ}
    {β : (Fin m → ℝ × 𝓧) → ℕ → ℝ} {t : (Fin m → ℝ × 𝓧) → ℕ → 𝓧 → ℝ} {W : Ω' → ℝ}
    (hc : c ≠ 0) (hW : HasLaw W (gaussianReal 0 1) P')
    (hY : ∀ i, Measurable (Y i)) (hX : ∀ i, Measurable (X i))
    (hYB : ∀ j, Measurable (Y_B j)) (hXB : ∀ j, Measurable (X_B j))
    (hμhat : Measurable μhat)
    (hβ : ∀ k, Measurable fun s : Fin m → ℝ × 𝓧 ↦ β s k)
    (ht : ∀ k, Measurable fun p : (Fin m → ℝ × 𝓧) × 𝓧 ↦ t p.1 k p.2)
    (hY_int : Integrable (Y 0) P)
    (hcal : IsCalibrated P (X 0) (Y 0) μhat)
    (hindep_T : iIndepFun (fun i ω ↦ (Y i ω, X i ω)) P)
    (hident_T : ∀ i, IdentDistrib (fun ω ↦ (Y i ω, X i ω)) (fun ω ↦ (Y 0 ω, X 0 ω)) P P)
    (hTB_indep :
      IndepFun (fun ω i ↦ (Y i ω, X i ω)) (fun ω (j : Fin m) ↦ (Y_B j ω, X_B j ω)) P)
    (hvar :
      ∀ᵐ ω₀ ∂P,
        0 < Var[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) *
            signTestWeight c
              (boostingIterate μhat (β (fun j ↦ (Y_B j ω, X_B j ω)))
                (t (fun j ↦ (Y_B j ω, X_B j ω))) M)
              μhat (X 0 ω);
          condExpKernel P
            (MeasurableSpace.comap (fun ω (j : Fin m) ↦ (Y_B j ω, X_B j ω)) inferInstance) ω₀] ∧
        eVar[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) *
            signTestWeight c
              (boostingIterate μhat (β (fun j ↦ (Y_B j ω, X_B j ω)))
                (t (fun j ↦ (Y_B j ω, X_B j ω))) M)
              μhat (X 0 ω);
          condExpKernel P
            (MeasurableSpace.comap (fun ω (j : Fin m) ↦ (Y_B j ω, X_B j ω)) inferInstance) ω₀] <
          ⊤) :
    let B' : Ω → (Fin m → ℝ × 𝓧) := fun ω j ↦ (Y_B j ω, X_B j ω)
    let g_B : (Fin m → ℝ × 𝓧) → 𝓧 → ℝ :=
      fun s x ↦ signTestWeight c (boostingIterate μhat (β s) (t s) M) μhat x
    (∀ s, IsCalTestWeight (boostingIterate μhat (β s) (t s) M) μhat c (g_B s)) ∧
      iCondIndepFun (MeasurableSpace.comap B' inferInstance)
          (Measurable.of_eval fun j ↦ (hYB j).prodMk (hXB j)).comap_le
          (fun i ω ↦ (Y i ω - μhat (X i ω)) * g_B (B' ω) (X i ω)) P ∧
        (∀ᵐ ω₀ ∂P,
          iIndepFun (fun i ω ↦ (Y i ω - μhat (X i ω)) * g_B (B' ω) (X i ω))
            (condExpKernel P (MeasurableSpace.comap B' inferInstance) ω₀) ∧
          ∀ i : ℕ, IdentDistrib
            (fun ω ↦ (Y i ω - μhat (X i ω)) * g_B (B' ω) (X i ω))
            (fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * g_B (B' ω) (X 0 ω))
            (condExpKernel P (MeasurableSpace.comap B' inferInstance) ω₀)
            (condExpKernel P (MeasurableSpace.comap B' inferInstance) ω₀)) ∧
        (∀ᵐ ω₀ ∂P,
          @TendstoInDistribution _ _ _ _ _ _ _ _ _
            (fun (n : ℕ) ω ↦ testStat (fun i ↦ (Y i ω - μhat (X i ω)) * g_B (B' ω) (X i ω)) n)
            atTop W (fun _ ↦ condExpKernel P (MeasurableSpace.comap B' inferInstance) ω₀)
            (fun _ ↦ inferInstance) P' inferInstance) ∧
        TendstoInDistribution
          (fun (n : ℕ) ω ↦ testStat (fun i ↦ (Y i ω - μhat (X i ω)) * g_B (B' ω) (X i ω)) n)
          atTop W (fun _ ↦ P) P' := by
  intro B' g_B
  have hg_B : Measurable (Function.uncurry g_B) :=
    measurable_uncurry_signTestWeight_boostingIterate c hμhat hμhat hβ ht M
  exact ⟨fun s ↦ isCalTestWeight_signTestWeight_boostingIterate μhat μhat (β s) (t s) M hc,
    prop_theory_cal_of_boostingSample hW hY hX hYB hXB hg_B hY_int hcal
      hindep_T hident_T hTB_indep hvar⟩

/-- Concrete 1-step `boostingIterate` witness on `Bool`: `boostingIterate μ₀ β t 1 ≠ μ₀`,
`signTestWeight 0.01 (boostingIterate μ₀ β t 1) μ₀` satisfies `IsCalTestWeight`, and separates
`true` (`1`) from `false` (`-1`). -/
theorem exists_boostingIterate_signTestWeight_witness :
    ∃ (μ₀ : Bool → ℝ) (β : ℕ → ℝ) (t : ℕ → Bool → ℝ),
      boostingIterate μ₀ β t 1 ≠ μ₀ ∧
      IsCalTestWeight (boostingIterate μ₀ β t 1) μ₀ 0.01
        (signTestWeight 0.01 (boostingIterate μ₀ β t 1) μ₀) ∧
      signTestWeight 0.01 (boostingIterate μ₀ β t 1) μ₀ true = 1 ∧
      signTestWeight 0.01 (boostingIterate μ₀ β t 1) μ₀ false = -1 := by
  let μ₀ : Bool → ℝ := fun x ↦ if x then 1 else 0
  let β : ℕ → ℝ := fun _ ↦ 1
  let t : ℕ → Bool → ℝ := fun _ x ↦ if x then 1 else -1
  refine ⟨μ₀, β, t, ?_, ?_, ?_, ?_⟩
  · intro heq
    have htrue := congrFun heq true
    rw [boostingIterate_eq_sum] at htrue
    norm_num [μ₀, β, t] at htrue
  · exact isCalTestWeight_signTestWeight_boostingIterate μ₀ μ₀ β t 1 (by norm_num)
  · exact signTestWeight_boostingIterate_eq_one_of_pos 0.01 μ₀ β t 1 (by norm_num [β, t])
  · exact signTestWeight_boostingIterate_eq_neg_one_of_neg 0.01 μ₀ β t 1 (by norm_num [β, t])

end BoostingIterateProcedure

/-! ### Auto-calibration factorization and level-set obstruction -/

section AutoCalFactorization

/-- Pointwise factorization: if `gtilde` is constant on level sets of `μhat`, there exists a
unique map `h` on the mean estimate space `Set.range μhat` satisfying `gtilde = h ∘ μhat`. -/
theorem existsUnique_factorOnRange {𝓧 : Type*} {μhat gtilde : 𝓧 → ℝ}
    (hfac : gtilde.FactorsThrough μhat) :
    ∃! h : Set.range μhat → ℝ, ∀ x, gtilde x = h ⟨μhat x, Set.mem_range_self x⟩ := by
  classical
  refine ⟨fun y ↦ gtilde y.2.choose,
    fun x ↦ (hfac (Set.mem_range_self x).choose_spec).symm, fun h' hh' ↦ ?_⟩
  ext ⟨_, x, rfl⟩
  exact (hh' x).symm.trans (hfac (Set.mem_range_self x).choose_spec).symm

/-- Measurable factorization: if `gtilde : 𝓧 → ℝ` is measurable with respect to the `σ`-algebra
generated by `μhat : 𝓧 → ℝ`, then `gtilde = h ∘ μhat` for a Borel measurable `h : ℝ → ℝ`
directly usable in `prop_theory_auto_cal`. -/
theorem exists_measurable_factor_of_comap {𝓧 : Type*} {μhat gtilde : 𝓧 → ℝ}
    (hg : Measurable[MeasurableSpace.comap μhat inferInstance] gtilde) :
    ∃ h : ℝ → ℝ, Measurable h ∧ gtilde = h ∘ μhat :=
  hg.exists_eq_measurable_comp

/-- Boosting-indexed measurable factorization: if `gtilde : β → 𝓧 → ℝ` is measurable for the
pullback `σ`-algebra along `(b, x) ↦ (b, μhat x)`, it factors as `gtilde b x = h b (μhat x)` with
`Measurable (Function.uncurry h)`. -/
theorem exists_measurable_boosting_factor_of_comap {β 𝓧 : Type*} [MeasurableSpace β]
    {μhat : 𝓧 → ℝ} {gtilde : β → 𝓧 → ℝ}
    (hg :
      Measurable[MeasurableSpace.comap (fun p : β × 𝓧 ↦ (p.1, μhat p.2)) inferInstance]
        (Function.uncurry gtilde)) :
    ∃ h : β → ℝ → ℝ, Measurable (Function.uncurry h) ∧ ∀ b x, gtilde b x = h b (μhat x) := by
  obtain ⟨h', hh', heq⟩ := hg.exists_eq_measurable_comp
  refine ⟨Function.curry h', by simpa only [Function.uncurry_curry] using hh', fun b x ↦ ?_⟩
  simpa [Function.uncurry] using congrFun heq (b, x)

/-- Conflicting biases on a level set: there exist `μhat, μboost` on `Bool` with
`μboost true < μhat true = μhat false < μboost false`, so `signTestWeight c μboost μhat` (and any
`g` satisfying `IsCalTestWeight μboost μhat c g`) cannot factor through `μhat`, motivating the
mean-estimate-space reduction. -/
theorem exists_conflicting_biases_on_levelSet :
    ∃ (μhat μboost : Bool → ℝ),
      μboost true < μhat true ∧ μhat true = μhat false ∧ μhat false < μboost false ∧
      (∀ c : ℝ, ¬ (signTestWeight c μboost μhat).FactorsThrough μhat) ∧
      (∀ (c : ℝ) (g : Bool → ℝ), IsCalTestWeight μboost μhat c g → ¬ g.FactorsThrough μhat) := by
  let μhat : Bool → ℝ := fun _ ↦ 0
  let μboost : Bool → ℝ := fun b ↦ if b then -1 else 1
  refine ⟨μhat, μboost, by norm_num [μhat, μboost], rfl, by norm_num [μhat, μboost], ?_, ?_⟩
  · intro c hfac
    have hEq := hfac (a := true) (b := false) rfl
    simp [signTestWeight_apply, μhat, μboost] at hEq
    norm_num at hEq
  · intro c g hg hfac
    have hEq := hfac (a := true) (b := false) rfl
    linarith [(isCalTestWeight_iff.mp hg).2.2.2 true (by norm_num [μhat, μboost]),
      (isCalTestWeight_iff.mp hg).2.1 false (by norm_num [μhat, μboost])]

end AutoCalFactorization

/-! ### Conditional boosting map, recalibration map, and auto-calibration weights -/

section AutoCalMapsAndWeights

/-- Conditional boosted regression map on the mean estimate space:
`m ↦ 𝔼[μboost(X) | μhat(X) = m]`. -/
noncomputable def condBoostMean {Ω 𝓧 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝓧) (μhat μboost : 𝓧 → ℝ) (m : ℝ) : ℝ :=
  trueCondMean P (μhat ∘ X) (μboost ∘ X) m

/-- Function-level unfolding of `condBoostMean`. -/
theorem condBoostMean_def {Ω 𝓧 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝓧) (μhat μboost : 𝓧 → ℝ) :
    condBoostMean P X μhat μboost = fun m ↦ trueCondMean P (μhat ∘ X) (μboost ∘ X) m := by
  rfl

/-- Pointwise evaluation of `condBoostMean`. -/
@[simp, grind =]
theorem condBoostMean_apply {Ω 𝓧 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝓧) (μhat μboost : 𝓧 → ℝ) (m : ℝ) :
    condBoostMean P X μhat μboost m = trueCondMean P (μhat ∘ X) (μboost ∘ X) m := by
  rfl

/-- Measurability of `condBoostMean P X μhat μboost`. -/
@[fun_prop]
theorem measurable_condBoostMean {Ω 𝓧 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝓧) (μhat μboost : 𝓧 → ℝ) :
    Measurable (condBoostMean P X μhat μboost) := by
  rw [condBoostMean_def]
  exact measurable_trueCondMean P (μhat ∘ X) (μboost ∘ X)

/-- Under measurable `X`, `μhat` and integrable `μboost ∘ X`, evaluating `condBoostMean` at
`μhat (X ω)` agrees `P`-almost surely with `P[μboost ∘ X | σ(μhat ∘ X)]`. -/
theorem condBoostMean_ae_eq_condExp {Ω 𝓧 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝓧} {μhat μboost : 𝓧 → ℝ}
    (hX : Measurable X) (hμ : Measurable μhat) (hμb_int : Integrable (μboost ∘ X) P) :
    (fun ω ↦ condBoostMean P X μhat μboost (μhat (X ω))) =ᵐ[P]
      P[μboost ∘ X | MeasurableSpace.comap (μhat ∘ X) inferInstance] := by
  rw [condBoostMean_def]
  exact trueCondMean_ae_eq_condExp (P := P) (hμ.comp hX) hμb_int

/-- Recalibration map on the mean estimate space: `m ↦ 𝔼[Y | μhat(X) = m]`. -/
noncomputable def recalMean {Ω 𝓧 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝓧) (Y : Ω → ℝ) (μhat : 𝓧 → ℝ) (m : ℝ) : ℝ :=
  trueCondMean P (μhat ∘ X) Y m

/-- Function-level unfolding of `recalMean`. -/
theorem recalMean_def {Ω 𝓧 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝓧) (Y : Ω → ℝ) (μhat : 𝓧 → ℝ) :
    recalMean P X Y μhat = fun m ↦ trueCondMean P (μhat ∘ X) Y m := by
  rfl

/-- Pointwise evaluation of `recalMean`. -/
@[simp, grind =]
theorem recalMean_apply {Ω 𝓧 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝓧) (Y : Ω → ℝ) (μhat : 𝓧 → ℝ) (m : ℝ) :
    recalMean P X Y μhat m = trueCondMean P (μhat ∘ X) Y m := by
  rfl

/-- Measurability of `recalMean P X Y μhat`. -/
@[fun_prop]
theorem measurable_recalMean {Ω 𝓧 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝓧) (Y : Ω → ℝ) (μhat : 𝓧 → ℝ) :
    Measurable (recalMean P X Y μhat) := by
  rw [recalMean_def]
  exact measurable_trueCondMean P (μhat ∘ X) Y

/-- Under measurable `X`, `μhat` and integrable `Y`, evaluating `recalMean` at `μhat (X ω)`
agrees `P`-almost surely with `P[Y | σ(μhat ∘ X)]`. -/
theorem recalMean_ae_eq_condExp {Ω 𝓧 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝓧} {Y : Ω → ℝ} {μhat : 𝓧 → ℝ}
    (hX : Measurable X) (hμ : Measurable μhat) (hY : Integrable Y P) :
    (fun ω ↦ recalMean P X Y μhat (μhat (X ω))) =ᵐ[P]
      P[Y | MeasurableSpace.comap (μhat ∘ X) inferInstance] := by
  rw [recalMean_def]
  exact trueCondMean_ae_eq_condExp (P := P) (hμ.comp hX) hY

/-- Auto-calibration of `μhat` is equivalent to measurability of `μhat` together with `P`-almost
sure equality `μhat (X ω) = recalMean P X Y μhat (μhat (X ω))`. -/
theorem isAutoCalibrated_iff_ae_eq_recalMean
    {Ω 𝓧 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝓧} {Y : Ω → ℝ} {μhat : 𝓧 → ℝ}
    (hX : Measurable X) (hY : Integrable Y P) :
    IsAutoCalibrated P X Y μhat ↔
      Measurable μhat ∧
        (fun ω ↦ μhat (X ω)) =ᵐ[P] fun ω ↦ recalMean P X Y μhat (μhat (X ω)) := by
  rw [isAutoCalibrated_iff]
  exact ⟨fun ⟨_, _, _, hμ, hauto⟩ ↦
      ⟨hμ, hauto.trans (recalMean_ae_eq_condExp (P := P) hX hμ hY).symm⟩,
    fun ⟨hμ, hae⟩ ↦
      ⟨inferInstance, hX, hY, hμ, hae.trans (recalMean_ae_eq_condExp (P := P) hX hμ hY)⟩⟩

/-- Auto-calibration test-weight conditions: for nonzero tie constant `c`, `h` on the mean
estimate space is strictly positive where `m < muTilde m`, equals `c` where `muTilde m = m`, and
is strictly negative where `muTilde m < m`. -/
def IsAutoCalTestWeight (muTilde : ℝ → ℝ) (c : ℝ) (h : ℝ → ℝ) : Prop :=
  c ≠ 0 ∧ (∀ m, m < muTilde m → 0 < h m) ∧
    (∀ m, muTilde m = m → h m = c) ∧ (∀ m, muTilde m < m → h m < 0)

/-- Definitional unfolding of `IsAutoCalTestWeight`. -/
theorem isAutoCalTestWeight_def (muTilde : ℝ → ℝ) (c : ℝ) (h : ℝ → ℝ) :
    IsAutoCalTestWeight muTilde c h =
      (c ≠ 0 ∧ (∀ m, m < muTilde m → 0 < h m) ∧
        (∀ m, muTilde m = m → h m = c) ∧ (∀ m, muTilde m < m → h m < 0)) := by
  rfl

/-- Simp normal form for `IsAutoCalTestWeight`. -/
@[simp, grind =]
theorem isAutoCalTestWeight_iff {muTilde : ℝ → ℝ} {c : ℝ} {h : ℝ → ℝ} :
    IsAutoCalTestWeight muTilde c h ↔
      c ≠ 0 ∧ (∀ m, m < muTilde m → 0 < h m) ∧
        (∀ m, muTilde m = m → h m = c) ∧ (∀ m, muTilde m < m → h m < 0) := by
  exact Iff.rfl

/-- `IsAutoCalTestWeight muTilde c h` coincides with `IsCalTestWeight muTilde id c h`. -/
theorem isAutoCalTestWeight_iff_isCalTestWeight {muTilde : ℝ → ℝ} {c : ℝ} {h : ℝ → ℝ} :
    IsAutoCalTestWeight muTilde c h ↔ IsCalTestWeight muTilde id c h := by
  exact Iff.rfl

/-- For `c ≠ 0`, `signTestWeight c muTilde id` satisfies `IsAutoCalTestWeight`. -/
theorem isAutoCalTestWeight_signTestWeight (muTilde : ℝ → ℝ) {c : ℝ} (hc : c ≠ 0) :
    IsAutoCalTestWeight muTilde c (signTestWeight c muTilde id) :=
  isAutoCalTestWeight_iff_isCalTestWeight.mpr (isCalTestWeight_signTestWeight muTilde id hc)

/-- Constant-function non-degeneracy for auto-calibration weights: if `muTilde m = m` everywhere,
any auto-calibration test weight `h` reduces to the nonzero constant `c`. -/
theorem IsAutoCalTestWeight.eq_const_of_eq {muTilde h : ℝ → ℝ} {c : ℝ}
    (hh : IsAutoCalTestWeight muTilde c h) (heq : ∀ m, muTilde m = m) : h = fun _ ↦ c :=
  (isAutoCalTestWeight_iff_isCalTestWeight.mp hh).eq_const_of_eq heq

/-- Almost-everywhere constant reduction for auto-calibration weights: if
`muTilde (μhat (X ω)) = μhat (X ω)` `P`-a.e., then `h (μhat (X ω)) = c` `P`-a.e. -/
theorem IsAutoCalTestWeight.ae_eq_const_of_ae_eq {Ω 𝓧 : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → 𝓧} {μhat : 𝓧 → ℝ} {muTilde h : ℝ → ℝ} {c : ℝ}
    (hh : IsAutoCalTestWeight muTilde c h)
    (hae : (fun ω ↦ muTilde (μhat (X ω))) =ᵐ[P] fun ω ↦ μhat (X ω)) :
    (fun ω ↦ h (μhat (X ω))) =ᵐ[P] fun _ ↦ c :=
  (isAutoCalTestWeight_iff_isCalTestWeight.mp hh).ae_eq_const_of_ae_eq (X := μhat ∘ X) hae

/-- When `muTilde m = m` everywhere and `h` satisfies `IsAutoCalTestWeight muTilde c h`, the
absolute auto-calibration Studentized statistic `|T_n^{\mathrm{ac}}|` equals the unweighted
residual statistic, independent of the nonzero constant `c`. -/
theorem abs_testStat_eq_of_isAutoCalTestWeight_eq {𝓧 : Type*} {μhat : 𝓧 → ℝ}
    {muTilde h : ℝ → ℝ} {c : ℝ} (hh : IsAutoCalTestWeight muTilde c h)
    (heq : ∀ m, muTilde m = m) (Y : ℕ → ℝ) (X : ℕ → 𝓧) (n : ℕ) :
    |testStat (fun i ↦ (Y i - μhat (X i)) * h (μhat (X i))) n| =
      |testStat (fun i ↦ Y i - μhat (X i)) n| := by
  have hmul : (fun i ↦ (Y i - μhat (X i)) * h (μhat (X i))) =
      fun i ↦ c * (Y i - μhat (X i)) := by
    ext i; rw [hh.eq_const_of_eq heq, mul_comm]
  rw [hmul, abs_testStat_const_mul (isAutoCalTestWeight_iff.mp hh).1]

end AutoCalMapsAndWeights

/-! ### Denuit et al. empirical accumulation curve -/

section DenuitAccumulation

/-- Denuit et al.'s empirical accumulation curve `A_n(α)` evaluated at level `α` on test
observations `(Y, X)` and model `μhat`. -/
noncomputable def accumCurve {κ 𝓧 : Type*} [Fintype κ] [Nonempty κ]
    (Y : κ → ℝ) (X : κ → 𝓧) (μhat : 𝓧 → ℝ) (α : ℝ) : ℝ :=
  (√(Fintype.card κ : ℝ))⁻¹ * ∑ i : κ, if μhat (X i) ≤
    (TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ μhat (X j)) : Measure ℝ).quantile α
    then Y i - μhat (X i) else 0

/-- Function-level unfolding of `accumCurve`. -/
theorem accumCurve_def {κ 𝓧 : Type*} [Fintype κ] [Nonempty κ]
    (Y : κ → ℝ) (X : κ → 𝓧) (μhat : 𝓧 → ℝ) :
    accumCurve Y X μhat = fun α ↦ (√(Fintype.card κ : ℝ))⁻¹ * ∑ i : κ, if μhat (X i) ≤
      (TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ μhat (X j)) : Measure ℝ).quantile α
      then Y i - μhat (X i) else 0 := by rfl

/-- Pointwise evaluation of `accumCurve`. -/
@[simp, grind =]
theorem accumCurve_apply {κ 𝓧 : Type*} [Fintype κ] [Nonempty κ]
    (Y : κ → ℝ) (X : κ → 𝓧) (μhat : 𝓧 → ℝ) (α : ℝ) :
    accumCurve Y X μhat α = (√(Fintype.card κ : ℝ))⁻¹ * ∑ i : κ, if μhat (X i) ≤
      (TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ μhat (X j)) : Measure ℝ).quantile α
      then Y i - μhat (X i) else 0 := by rfl

/-- Uniform envelope bound `|A_n(α)| ≤ (√(#κ))⁻¹ * ∑ i, |Y i - μhat (X i)|`. -/
theorem abs_accumCurve_le {κ 𝓧 : Type*} [Fintype κ] [Nonempty κ]
    (Y : κ → ℝ) (X : κ → 𝓧) (μhat : 𝓧 → ℝ) (α : ℝ) :
    |accumCurve Y X μhat α| ≤ (√(Fintype.card κ : ℝ))⁻¹ * ∑ i : κ, |Y i - μhat (X i)| := by
  rw [accumCurve_apply, abs_mul, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  split_ifs <;> simp [abs_nonneg]

private lemma empiricalQuantile_one_eq_sup' {κ : Type*} [Fintype κ] [Nonempty κ] (v : κ → ℝ) :
    (TauCeti.Probability.empiricalMeasureOfFintype v : Measure ℝ).quantile 1 =
      Finset.univ.sup' Finset.univ_nonempty v := by
  classical
  let μ : Measure ℝ := (TauCeti.Probability.empiricalMeasureOfFintype v : Measure ℝ)
  have hset : {x : ℝ | 1 ≤ cdf μ x} = Ici (Finset.univ.sup' Finset.univ_nonempty v) := by
    ext x
    have hle_iff : 1 ≤ cdf μ x ↔ cdf μ x = 1 :=
      ⟨fun h ↦ le_antisymm (cdf_le_one μ x) h, fun h ↦ h.ge⟩
    have hprob1 : μ.real (Iic x) = 1 ↔ μ (Iic x) = 1 := by
      rw [Measure.real_def, ENNReal.toReal_eq_one_iff]
    rw [mem_ofPred_eq, mem_Ici, Finset.sup'_le_iff, hle_iff, cdf_eq_real, hprob1,
      ← compl_compl (Iic x), prob_compl_eq_one_iff measurableSet_Iic.compl, compl_Iic]
    change (TauCeti.Probability.empiricalMeasureOfFintype v : Measure ℝ) (Ioi x) = 0 ↔
      ∀ b ∈ Finset.univ, v b ≤ x
    have hinv_ne : ((Fintype.card κ : ℕ) : ℝ≥0∞)⁻¹ ≠ 0 := by
      have : (Fintype.card κ : ℕ) ≠ 0 := Fintype.card_ne_zero
      exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
    rw [TauCeti.Probability.empiricalMeasureOfFintype_apply measurableSet_Ioi, mul_eq_zero]
    simp only [hinv_ne, false_or, Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left,
      Set.indicator_apply_eq_zero, Pi.one_apply, one_ne_zero, imp_false, Set.mem_Ioi, not_lt]
  change μ.quantile 1 = _; rw [Measure.quantile_def, hset, csInf_Ici]

private lemma measurable_finset_sup' {Ω κ : Type*} [MeasurableSpace Ω] (s : Finset κ)
    (hs : s.Nonempty) (f : κ → Ω → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω ↦ s.sup' hs (fun i ↦ f i ω)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t ha ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf a (Finset.mem_singleton_self a)
    · have h_eq : (fun ω ↦ (insert a t).sup' (Finset.insert_nonempty a t) (fun i ↦ f i ω)) =
          fun ω ↦ max (f a ω) (t.sup' ht (fun i ↦ f i ω)) := by
        ext ω; exact Finset.sup'_insert ht (fun i ↦ f i ω)
      rw [h_eq]
      exact (hf a (Finset.mem_insert_self a t)).max
        (ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- For every level `α : ℝ`, `ω ↦ accumCurve (fun i ↦ Y i ω) (fun i ↦ X i ω) μhat α` is
measurable whenever `Y`, `X`, and `μhat` are measurable. -/
theorem measurable_accumCurve {Ω κ 𝓧 : Type*} [MeasurableSpace Ω] [Fintype κ] [Nonempty κ]
    [MeasurableSpace 𝓧] {Y : κ → Ω → ℝ} {X : κ → Ω → 𝓧} {μhat : 𝓧 → ℝ}
    (hY : ∀ i, Measurable (Y i)) (hX : ∀ i, Measurable (X i)) (hμ : Measurable μhat)
    (α : ℝ) : Measurable (fun ω ↦ accumCurve (fun i ↦ Y i ω) (fun i ↦ X i ω) μhat α) := by
  classical
  simp only [accumCurve_def]
  have hq : Measurable fun ω ↦
      (TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ μhat (X j ω)) :
        Measure ℝ).quantile α := by
    rcases le_or_gt α 0 with h0 | h0
    · simp only [Measure.quantile_of_nonpos _ h0]; exact measurable_const
    · rcases lt_trichotomy α 1 with h1 | rfl | h1
      · exact Measure.measurable_quantile_probabilityMeasure.comp
          ((TauCeti.Probability.measurable_empiricalMeasureOfFintype.comp
            (Measurable.of_eval fun j ↦ hμ.comp (hX j))).prodMk
            (measurable_const : Measurable fun _ : Ω ↦ (⟨α, ⟨h0, h1⟩⟩ : Set.Ioo (0 : ℝ) 1)))
      · simp_rw [empiricalQuantile_one_eq_sup']
        exact measurable_finset_sup' Finset.univ Finset.univ_nonempty
          (fun i ω ↦ μhat (X i ω)) fun i _ ↦ hμ.comp (hX i)
      · simp only [Measure.quantile_of_one_lt _ h1]; exact measurable_const
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
    Measurable.ite (measurableSet_le (hμ.comp (hX i)) hq)
      ((hY i).sub (hμ.comp (hX i))) measurable_const)

/-- Denuit et al.'s supremum test statistic `T_n = sup_{α ∈ (0, 1)} |A_n(α)|`. -/
noncomputable def denuitSupStat {κ 𝓧 : Type*} [Fintype κ] [Nonempty κ]
    (Y : κ → ℝ) (X : κ → 𝓧) (μhat : 𝓧 → ℝ) : ℝ :=
  sSup (Set.range fun α : Set.Ioo (0 : ℝ) 1 ↦ |accumCurve Y X μhat α.1|)

/-- Function-level unfolding of `denuitSupStat`. -/
theorem denuitSupStat_def {κ 𝓧 : Type*} [Fintype κ] [Nonempty κ] (Y : κ → ℝ) (X : κ → 𝓧) :
    denuitSupStat Y X = fun μhat ↦
      sSup (Set.range fun α : Set.Ioo (0 : ℝ) 1 ↦ |accumCurve Y X μhat α.1|) := by rfl

/-- Pointwise evaluation of `denuitSupStat`. -/
@[simp, grind =]
theorem denuitSupStat_apply {κ 𝓧 : Type*} [Fintype κ] [Nonempty κ]
    (Y : κ → ℝ) (X : κ → 𝓧) (μhat : 𝓧 → ℝ) :
    denuitSupStat Y X μhat =
      sSup (Set.range fun α : Set.Ioo (0 : ℝ) 1 ↦ |accumCurve Y X μhat α.1|) := by rfl

/-- Boundedness above of `{ |accumCurve Y X μhat α| : α ∈ (0, 1) }`. -/
theorem bddAbove_range_abs_accumCurve {κ 𝓧 : Type*} [Fintype κ] [Nonempty κ]
    (Y : κ → ℝ) (X : κ → 𝓧) (μhat : 𝓧 → ℝ) :
    BddAbove (Set.range fun α : Set.Ioo (0 : ℝ) 1 ↦ |accumCurve Y X μhat α.1|) :=
  ⟨(√(Fintype.card κ : ℝ))⁻¹ * ∑ i : κ, |Y i - μhat (X i)|,
    by rintro _ ⟨α, rfl⟩; exact abs_accumCurve_le Y X μhat α.1⟩

/-- `denuitSupStat Y X μhat` is always nonnegative. -/
theorem denuitSupStat_nonneg {κ 𝓧 : Type*} [Fintype κ] [Nonempty κ]
    (Y : κ → ℝ) (X : κ → 𝓧) (μhat : 𝓧 → ℝ) : 0 ≤ denuitSupStat Y X μhat := by
  rw [denuitSupStat_apply]
  exact (abs_nonneg _).trans (le_csSup (bddAbove_range_abs_accumCurve Y X μhat)
    ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩, rfl⟩)

/-- Upper bound `denuitSupStat Y X μhat ≤ (√(#κ))⁻¹ * ∑ i, |Y i - μhat (X i)|`. -/
theorem denuitSupStat_le {κ 𝓧 : Type*} [Fintype κ] [Nonempty κ]
    (Y : κ → ℝ) (X : κ → 𝓧) (μhat : 𝓧 → ℝ) :
    denuitSupStat Y X μhat ≤ (√(Fintype.card κ : ℝ))⁻¹ * ∑ i : κ, |Y i - μhat (X i)| := by
  rw [denuitSupStat_apply]
  refine csSup_le ⟨|accumCurve Y X μhat (1 / 2)|, ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩, rfl⟩⟩ ?_
  rintro _ ⟨α, rfl⟩; exact abs_accumCurve_le Y X μhat α.1

end DenuitAccumulation

/-! ### Joint standing-hypothesis non-vacuity witness -/

section NonVacuityWitness

private noncomputable def boostBernoulliHalf : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

private instance : IsProbabilityMeasure boostBernoulliHalf := by
  dsimp [boostBernoulliHalf]; infer_instance

private lemma integral_boostBernoulliHalf (f : Bool → ℝ) :
    ∫ b, f b ∂boostBernoulliHalf = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  rw [boostBernoulliHalf, integral_bernoulliMeasure]; simp only [smul_eq_mul]; norm_num

private lemma integral_boolPair_eval0 {P : Measure (Bool × (ℕ → Bool × Bool))}
    (hmp : MeasurePreserving (fun ω : Bool × (ℕ → Bool × Bool) ↦ ω.2 0) P
      (boostBernoulliHalf.prod boostBernoulliHalf)) (f : Bool × Bool → ℝ) :
    ∫ ω, f (ω.2 0) ∂P =
      (1 / 4 : ℝ) * f (true, true) + (1 / 4 : ℝ) * f (true, false) +
      (1 / 4 : ℝ) * f (false, true) + (1 / 4 : ℝ) * f (false, false) := by
  rw [← integral_map hmp.measurable.aemeasurable
    (Measurable.of_discrete (f := f)).aestronglyMeasurable, hmp.map_eq]
  change ∫ p, f p ∂(boostBernoulliHalf.prod boostBernoulliHalf) = _
  rw [integral_prod _ Integrable.of_finite]; simp only [integral_boostBernoulliHalf]; ring

/-- Joint standing-hypothesis non-vacuity witness on a canonical `[StandardBorelSpace Ω]`
product probability space `Bool × (ℕ → Bool × Bool)` simultaneously satisfying all hypotheses of
`prop_theory_cal` and `prop_theory_auto_cal`. -/
theorem joint_boosting_asymptotic_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (B : Ω → Bool) (X : ℕ → Ω → Bool) (Y : ℕ → Ω → ℝ)
      (μhat : Bool → ℝ) (g : Bool → Bool → ℝ) (h : Bool → ℝ → ℝ),
      Measurable B ∧ (∀ i, Measurable (X i) ∧ Measurable (Y i)) ∧
      Measurable (Function.uncurry g) ∧ Measurable (Function.uncurry h) ∧
      Integrable (Y 0) P ∧ IsCalibrated P (X 0) (Y 0) μhat ∧
      IsAutoCalibrated P (X 0) (Y 0) μhat ∧ iIndepFun (fun i ω ↦ (Y i ω, X i ω)) P ∧
      (∀ i, IdentDistrib (fun ω ↦ (Y i ω, X i ω)) (fun ω ↦ (Y 0 ω, X 0 ω)) P P) ∧
      IndepFun (fun ω i ↦ (Y i ω, X i ω)) B P ∧
      (∀ᵐ ω₀ ∂P,
        0 < Var[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * g (B ω) (X 0 ω);
          condExpKernel P (MeasurableSpace.comap B inferInstance) ω₀] ∧
        eVar[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * g (B ω) (X 0 ω);
          condExpKernel P (MeasurableSpace.comap B inferInstance) ω₀] < ⊤) ∧
      (∀ᵐ ω₀ ∂P,
        0 < Var[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * h (B ω) (μhat (X 0 ω));
          condExpKernel P (MeasurableSpace.comap B inferInstance) ω₀] ∧
        eVar[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * h (B ω) (μhat (X 0 ω));
          condExpKernel P (MeasurableSpace.comap B inferInstance) ω₀] < ⊤) := by
  let Ω := Bool × (ℕ → Bool × Bool)
  let μpair : Measure (Bool × Bool) := boostBernoulliHalf.prod boostBernoulliHalf
  let ν : Measure (ℕ → Bool × Bool) := Measure.infinitePi (fun _ : ℕ ↦ μpair)
  let P : Measure Ω := boostBernoulliHalf.prod ν
  let B : Ω → Bool := Prod.fst
  let X : ℕ → Ω → Bool := fun i ω ↦ (ω.2 i).1
  let μhat : Bool → ℝ := fun x ↦ if x then 1 else 0
  let Y : ℕ → Ω → ℝ := fun i ω ↦ μhat (X i ω) + if (ω.2 i).2 then 1 else -1
  let g : Bool → Bool → ℝ := fun b _ ↦ if b then 1 else 2
  let h : Bool → ℝ → ℝ := fun b _ ↦ if b then 1 else 2
  have hB : Measurable B := measurable_fst
  have hX : ∀ i, Measurable (X i) := fun i ↦
    measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)
  have hY : ∀ i, Measurable (Y i) := fun i ↦
    ((Measurable.of_discrete (f := μhat)).comp (hX i)).add
      ((Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
        (measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd)))
  have hg : Measurable (Function.uncurry g) := Measurable.of_discrete
  have hh : Measurable (Function.uncurry h) :=
    (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else 2)).comp measurable_fst
  have hY0_int : Integrable (Y 0) P :=
    Integrable.of_bound (hY 0).aestronglyMeasurable 2 (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; dsimp only [Y, μhat]; split_ifs <;> norm_num)
  have hmp_snd : MeasurePreserving Prod.snd P ν := measurePreserving_snd
  have hmp_eval : ∀ i, MeasurePreserving (fun ω : Ω ↦ ω.2 i) P μpair := fun i ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μpair) i).comp hmp_snd
  have hnoise_indep : IndepFun (fun ω : Ω ↦ (ω.2 0).2) (X 0) P := by
    have h1 : IndepFun (fun p : Bool × Bool ↦ p.2) (fun p : Bool × Bool ↦ p.1) μpair :=
      (indepFun_prod (μ := boostBernoulliHalf) (ν := boostBernoulliHalf)
        measurable_id measurable_id).symm
    have hmp0 := hmp_eval 0
    refine (indepFun_iff_map_prod_eq_prod_map_map
      (measurable_snd.comp hmp0.measurable).aemeasurable (hX 0).aemeasurable).mpr ?_
    have hmap1 : Measure.map (Prod.snd ∘ fun ω : Ω ↦ ω.2 0) P = μpair.map Prod.snd := by
      rw [← Measure.map_map measurable_snd hmp0.measurable, hmp0.map_eq]
    have hmap2 : Measure.map (X 0) P = μpair.map Prod.fst := by
      change Measure.map (Prod.fst ∘ fun ω : Ω ↦ ω.2 0) P = μpair.map Prod.fst
      rw [← Measure.map_map measurable_fst hmp0.measurable, hmp0.map_eq]
    have hmap0 : Measure.map (fun ω : Ω ↦ ((Prod.snd ∘ fun ω ↦ ω.2 0) ω, X 0 ω)) P =
        μpair.map (fun p : Bool × Bool ↦ (p.2, p.1)) := by
      rw [show (fun ω : Ω ↦ ((Prod.snd ∘ fun ω ↦ ω.2 0) ω, X 0 ω)) =
          (fun p : Bool × Bool ↦ (p.2, p.1)) ∘ (fun ω ↦ ω.2 0) from rfl,
        ← Measure.map_map (Measurable.of_discrete (f := fun p : Bool × Bool ↦ (p.2, p.1)))
          hmp0.measurable, hmp0.map_eq]
    rw [hmap0, hmap1, hmap2]
    exact (indepFun_iff_map_prod_eq_prod_map_map measurable_snd.aemeasurable
      measurable_fst.aemeasurable).mp h1
  have hcal : IsCalibrated P (X 0) (Y 0) μhat := by
    refine isCalibrated_iff.mpr ⟨inferInstance, hX 0, hY0_int, Measurable.of_discrete, ?_⟩
    let eps : Ω → ℝ := fun ω ↦ if (ω.2 0).2 then 1 else -1
    let epsB : Bool → ℝ := fun b ↦ if b then 1 else -1
    have hmμ_int : Integrable (fun ω ↦ μhat (X 0 ω)) P :=
      Integrable.of_bound ((Measurable.of_discrete (f := μhat)).comp (hX 0)).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; dsimp [μhat]; split_ifs <;> norm_num)
    have heps_int : Integrable eps P :=
      Integrable.of_bound ((Measurable.of_discrete (f := epsB)).comp
        (measurable_snd.comp (hmp_eval 0).measurable)).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; dsimp [eps]; split_ifs <;> norm_num)
    have hce_eps : P[eps | MeasurableSpace.comap (X 0) inferInstance] =ᵐ[P] fun _ ↦ ∫ ω, eps ω ∂P :=
      condExp_indep_eq ((Measurable.of_discrete (f := epsB)).comp
          (measurable_snd.comp (hmp_eval 0).measurable)).comap_le (hX 0).comap_le
        (Measurable.of_comap_le le_rfl).stronglyMeasurable
        ((IndepFun_iff_Indep _ _ _).mp
          (hnoise_indep.comp (Measurable.of_discrete (f := epsB)) measurable_id))
    have heps_zero : ∫ ω, eps ω ∂P = 0 := by
      change ∫ ω, epsB (ω.2 0).2 ∂P = 0
      rw [integral_boolPair_eval0 (hmp_eval 0) (fun p ↦ epsB p.2)]; norm_num [epsB]
    have hce_mu : P[fun ω ↦ μhat (X 0 ω) | MeasurableSpace.comap (X 0) inferInstance] =
        fun ω ↦ μhat (X 0 ω) :=
      condExp_of_stronglyMeasurable (hX 0).comap_le
        ((Measurable.of_discrete (f := μhat)).comp
          (Measurable.of_comap_le le_rfl)).stronglyMeasurable hmμ_int
    filter_upwards [condExp_add hmμ_int heps_int (MeasurableSpace.comap (X 0) inferInstance),
      hce_eps] with ω hadd hepsω
    change μhat (X 0 ω) =
      P[(fun ω ↦ μhat (X 0 ω)) + eps | MeasurableSpace.comap (X 0) inferInstance] ω
    rw [hadd]; simp only [Pi.add_apply, hce_mu, hepsω, heps_zero, add_zero]
  have hauto : IsAutoCalibrated P (X 0) (Y 0) μhat := hcal.isAutoCalibrated (hX 0)
  let φ : Bool × Bool → ℝ × Bool := fun p ↦ (μhat p.1 + (if p.2 then 1 else -1), p.1)
  have hφ : Measurable φ := Measurable.of_discrete
  have hindep_T : iIndepFun (fun i ω ↦ (Y i ω, X i ω)) P := by
    have hν := iIndepFun_infinitePi (P := fun _ : ℕ ↦ μpair) (fun _ ↦ hφ)
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hν ⊢
    intro S sets hsets
    have hm_i (i : ℕ) (hi : i ∈ S) :
        MeasurableSet ((fun f : ℕ → Bool × Bool ↦ φ (f i)) ⁻¹' sets i) :=
      (hφ.comp (measurable_pi_apply i)) (hsets i hi)
    have h_lhs : ⋂ i ∈ S, (fun ω : Ω ↦ φ (ω.2 i)) ⁻¹' sets i =
        Prod.snd ⁻¹' (⋂ i ∈ S, (fun f : ℕ → Bool × Bool ↦ φ (f i)) ⁻¹' sets i) := by
      ext ω; simp
    change P (⋂ i ∈ S, (fun ω : Ω ↦ φ (ω.2 i)) ⁻¹' sets i) =
      ∏ i ∈ S, P ((fun ω : Ω ↦ φ (ω.2 i)) ⁻¹' sets i)
    rw [h_lhs, hmp_snd.measure_preimage (Finset.measurableSet_biInter S hm_i).nullMeasurableSet,
      hν S hsets]
    exact Finset.prod_congr rfl fun i hi ↦
      (hmp_snd.measure_preimage (hm_i i hi).nullMeasurableSet).symm
  have hident_T : ∀ i, IdentDistrib (fun ω ↦ (Y i ω, X i ω)) (fun ω ↦ (Y 0 ω, X 0 ω)) P P :=
    fun i ↦ ((hmp_eval i).hasLaw.identDistrib (hmp_eval 0).hasLaw).comp hφ
  have hTB_indep : IndepFun (fun ω i ↦ (Y i ω, X i ω)) B P :=
    (indepFun_prod (μ := boostBernoulliHalf) (ν := ν) measurable_id
      (Measurable.of_eval fun i ↦ hφ.comp (measurable_pi_apply i))).symm
  have hvar_g :
      ∀ᵐ ω₀ ∂P,
        0 < Var[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * g (B ω) (X 0 ω);
          condExpKernel P (MeasurableSpace.comap B inferInstance) ω₀] ∧
        eVar[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * g (B ω) (X 0 ω);
          condExpKernel P (MeasurableSpace.comap B inferInstance) ω₀] < ⊤ := by
    filter_upwards [ae_condExpKernel_variance_eq_frozen hY hX hB
      (Measurable.of_discrete (f := μhat)) hg hTB_indep] with ω₀ ⟨hveq, heveq⟩
    rw [hveq, heveq]
    let c₀ : ℝ := if B ω₀ then 1 else 2
    have hc₀ : 1 ≤ c₀ := by dsimp [c₀]; split_ifs <;> norm_num
    let ψ : Bool × Bool → ℝ := fun p ↦ (if p.2 then 1 else -1) * c₀
    have hZf_eq : (fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * g (B ω₀) (X 0 ω)) = fun ω ↦ ψ (ω.2 0) := by
      ext ω; dsimp only [Y, g, ψ, c₀]; ring
    have hZf_mem : MemLp (fun ω ↦ ψ (ω.2 0)) 2 P :=
      MemLp.of_bound
        ((Measurable.of_discrete (f := ψ)).comp (hmp_eval 0).measurable).aestronglyMeasurable 2
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; dsimp [ψ, c₀]; split_ifs <;> norm_num)
    have hE1 : ∫ ω, ψ (ω.2 0) ∂P = 0 := by
      rw [integral_boolPair_eval0 (hmp_eval 0) ψ]
      simp only [ψ, ↓reduceIte, Bool.false_eq_true]; ring
    have hE2 : ∫ ω, (ψ (ω.2 0)) ^ 2 ∂P = c₀ ^ 2 := by
      change ∫ ω, (fun p : Bool × Bool ↦ (ψ p) ^ 2) (ω.2 0) ∂P = c₀ ^ 2
      rw [integral_boolPair_eval0 (hmp_eval 0) (fun p ↦ (ψ p) ^ 2)]
      simp only [ψ, ↓reduceIte, Bool.false_eq_true]; ring
    have hvar_eq : Var[fun ω ↦ ψ (ω.2 0); P] = c₀ ^ 2 := by
      rw [variance_eq_sub hZf_mem, Pi.pow_def]
      change (∫ ω, (ψ (ω.2 0)) ^ 2 ∂P) - (∫ ω, ψ (ω.2 0) ∂P) ^ 2 = c₀ ^ 2
      rw [hE1, hE2]; ring
    rw [hZf_eq]; refine ⟨?_, evariance_lt_top hZf_mem⟩; rw [hvar_eq]; nlinarith
  have hvar_h :
      ∀ᵐ ω₀ ∂P,
        0 < Var[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * h (B ω) (μhat (X 0 ω));
          condExpKernel P (MeasurableSpace.comap B inferInstance) ω₀] ∧
        eVar[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * h (B ω) (μhat (X 0 ω));
          condExpKernel P (MeasurableSpace.comap B inferInstance) ω₀] < ⊤ :=
    by simpa only [show (fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * h (B ω) (μhat (X 0 ω))) =
      fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * g (B ω) (X 0 ω) from rfl] using hvar_g
  exact ⟨Ω, inferInstance, inferInstance, P, inferInstance, B, X, Y, μhat, g, h, hB,
    fun i ↦ ⟨hX i, hY i⟩, hg, hh, hY0_int, hcal, hauto, hindep_T, hident_T, hTB_indep,
    hvar_g, hvar_h⟩

end NonVacuityWitness

end Papers.arxiv_2606_08084
