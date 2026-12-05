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
public import Papers.arxiv_2610_23217.DryDayModel
public import Papers.arxiv_2610_23217.WetRecordMarginals
public import Papers.arxiv_2610_23217.DryDayCovariance
public import Papers.arxiv_2610_23217.ShapeTransition
public import Papers.arxiv_2610_23217.ShapeMonotonicity
public import Papers.arxiv_2610_23217.TailDecay
public import Papers.arxiv_2610_23217.GeneralTailDecay
public import Papers.arxiv_2610_23217.StretchedExpTailDecay
public import Papers.arxiv_2610_23217.RandomRecordLimit
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Distributions.Weibull.Basic
public import TauCeti.Probability.Distributions.GeneralizedPareto.PDF

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Independence.InfinitePi

/-!
# Probabilistic Corollaries, Compact Support, and Concrete Process Instantiations

This module completes the probabilistic formalization of Majumdar, Sabhapandit, and Schehr
(`arXiv:2610.23217v1`, `Draft_prl_sub.tex`) by:

1. Verifying tail-moment positivity (`0 < μ_2 ≤ μ_1`) and `0 < q_c < 1` for arbitrary
   integrable-survival wet-day densities, along with concrete validity proofs for
   `ProbabilityTheory.exponentialPDFReal 1`, `TauCeti.Probability.uniformPDFReal 0 1`,
   `TauCeti.Probability.weibullPDFReal γ 1` (`γ > 0`), and
   `TauCeti.Probability.generalizedParetoPDFReal (1 / μ) (1 / μ)` (`μ > 1`), and constructing the
   canonical i.i.d. product probability space `dryDayProcessMeasure q f` on `ℕ → ℝ`.
2. Proving compact-support `[0, x^*]` integral truncations for `wetSurvival`, `firstTailMoment`,
   `secondTailMoment`, `explicitRecordMaxCov`, `randomRecordCov`, and `laplace_randomRecordCov`.
3. Lifting small-`n` exact formulas, strict positivity `0 < recordMaxCov P X n` (`n ≥ 1`), the
   `q_c` shape-transition regimes, large-`n` power-law decay asymptotics (both for general Pareto
   and stretched-exponential tails and for canonical exponential, Weibull, and generalized Pareto
   densities), and the random-record scaling limit directly to `recordMaxCov P X n`.

## Main declarations

- `Papers.«arxiv-2610.23217».dryDayProcessMeasure`,
  `Papers.«arxiv-2610.23217».exists_dryDayMixture_iid_process`: canonical i.i.d. dry-day
  probability process and joint non-vacuity theorem.
- `Papers.«arxiv-2610.23217».secondTailMoment_pos_of_pdf`,
  `Papers.«arxiv-2610.23217».criticalDryProb_mem_Ioo_of_pdf`: positivity `0 < μ_2 ≤ μ_1` and
  `0 < q_c < 1` for arbitrary valid wet-day densities.
- `Papers.«arxiv-2610.23217».exponentialPDFReal_isWetDensity`,
  `Papers.«arxiv-2610.23217».uniformPDFReal_isWetDensity`,
  `Papers.«arxiv-2610.23217».weibullPDFReal_isWetDensity`,
  `Papers.«arxiv-2610.23217».generalizedParetoPDFReal_isWetDensity`: concrete wet-day density
  validations.
- `Papers.«arxiv-2610.23217».wetSurvival_eq_zero_of_support`,
  `Papers.«arxiv-2610.23217».explicitRecordMaxCov_eq_Ioc_of_support`,
  `Papers.«arxiv-2610.23217».laplace_randomRecordCov_eq_Ioc_of_support`: compact-support `[0, x^*]`
  integral truncations.
- `Papers.«arxiv-2610.23217».recordMaxCov_one`, `Papers.«arxiv-2610.23217».recordMaxCov_two`,
  `Papers.«arxiv-2610.23217».recordMaxCov_pos`, `Papers.«arxiv-2610.23217».recordMaxCov_one_pos`,
  `Papers.«arxiv-2610.23217».recordMaxCov_one_lt_two_iff`,
  `Papers.«arxiv-2610.23217».recordMaxCov_strictAntiOn_of_lt_criticalDryProb`,
  `Papers.«arxiv-2610.23217».recordMaxCov_unimodal_of_gt_criticalDryProb`,
  `Papers.«arxiv-2610.23217».tendsto_recordMaxCov_randomRecordCov`: probabilistic small-`n`,
  positivity, shape-transition, and random-record limit lifts.
- `Papers.«arxiv-2610.23217».recordMaxCov_exponentialPDFReal`,
  `Papers.«arxiv-2610.23217».tendsto_nat_mul_recordMaxCov_exponentialPDFReal`,
  `Papers.«arxiv-2610.23217».tendsto_log_recordMaxCov_weibullPDFReal_div_log`,
  `Papers.«arxiv-2610.23217».tendsto_rpow_mul_recordMaxCov_generalizedParetoPDFReal`,
  `Papers.«arxiv-2610.23217».tendsto_log_recordMaxCov_generalizedParetoPDFReal_div_log`:
  probabilistic closed form and large-`n` asymptotics for canonical densities.
- `Papers.«arxiv-2610.23217».tendsto_rpow_mul_recordMaxCov_paretoTail`,
  `Papers.«arxiv-2610.23217».tendsto_log_recordMaxCov_paretoTail_div_log`,
  `Papers.«arxiv-2610.23217».tendsto_log_recordMaxCov_stretchedExp_div_log`: probabilistic
  large-`n` asymptotics for general Pareto-tailed and stretched-exponential densities.

## Source correspondence

- `Draft_prl_sub.tex`, Introduction & Results (lines 58–64, 101–122), Dry-day model
  (lines 148–172), Random record limit (lines 184–188), and End Matter (lines 228–231, 386–446).

-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2610_23217

/-! ### 1. Survival Bounds, Tail-Moment Positivity, Concrete PDFs, and Canonical Process -/

/-- Identity `wetCdf f M + wetSurvival f M = 1` for `M ≥ 0` and any valid wet-day density `f`. -/
theorem wetCdf_add_wetSurvival_eq_one_of_pdf {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    {M : ℝ} (hM : 0 ≤ M) :
    wetCdf f M + wetSurvival f M = 1 := by
  rw [wetCdf_def, wetSurvival_def,
    ← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hf_int.mono_set Set.Ioc_subset_Ioi_self)
      (hf_int.mono_set (Set.Ioi_subset_Ioi hM)),
    Set.Ioc_union_Ioi_eq_Ioi hM, hf_norm]

/-- Nonnegativity of `wetSurvival f M` for `M ≥ 0`. -/
theorem wetSurvival_nonneg_of_pdf {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ wetSurvival f M := by
  rw [wetSurvival_def]
  exact integral_nonneg_of_ae
    (ae_restrict_of_ae_restrict_of_subset (Set.Ioi_subset_Ioi hM) hf_nonneg)

/-- Upper bound `wetSurvival f M ≤ 1` for `M ≥ 0` and any valid wet-day density `f`. -/
theorem wetSurvival_le_one_of_pdf {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    {M : ℝ} (hM : 0 ≤ M) :
    wetSurvival f M ≤ 1 := by
  have h1 := wetCdf_nonneg_of_pdf hf_nonneg hf_int M
  have h2 := wetCdf_add_wetSurvival_eq_one_of_pdf hf_int hf_norm hM
  linarith

private lemma integrableOn_wetSurvival_sq_of_pdf {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    (hsurv_int : IntegrableOn (wetSurvival f) (Set.Ioi 0)) :
    IntegrableOn (fun M ↦ (wetSurvival f M) ^ 2) (Set.Ioi 0) := by
  refine hsurv_int.mono' (hsurv_int.aestronglyMeasurable.pow 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with M hM
  have hs0 := wetSurvival_nonneg_of_pdf hf_nonneg (le_of_lt hM)
  have hs1 := wetSurvival_le_one_of_pdf hf_nonneg hf_int hf_norm (le_of_lt hM)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith

/-- Ordering `μ_2 ≤ μ_1` between the second and first tail moments of any valid wet-day density. -/
theorem secondTailMoment_le_firstTailMoment_of_pdf {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    (hsurv_int : IntegrableOn (wetSurvival f) (Set.Ioi 0)) :
    secondTailMoment f ≤ firstTailMoment f := by
  rw [secondTailMoment_def, firstTailMoment_def]
  refine setIntegral_mono_on
    (integrableOn_wetSurvival_sq_of_pdf hf_nonneg hf_int hf_norm hsurv_int)
    hsurv_int measurableSet_Ioi fun M hM ↦ ?_
  have hs0 := wetSurvival_nonneg_of_pdf hf_nonneg (le_of_lt hM)
  have hs1 := wetSurvival_le_one_of_pdf hf_nonneg hf_int hf_norm (le_of_lt hM)
  nlinarith

/-- Strict positivity `0 < μ_2` of the second tail moment for any valid wet-day density `f`
with integrable survival function (`∫_{0}^{∞} f = 1`). -/
theorem secondTailMoment_pos_of_pdf {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    (hsurv_int : IntegrableOn (wetSurvival f) (Set.Ioi 0)) :
    0 < secondTailMoment f := by
  let g : ℕ → ℝ → ℝ := fun k x ↦ Set.indicator (Set.Ioc 0 (1 / ((k : ℝ) + 1))) f x
  have hcdf_eq (k : ℕ) : wetCdf f (1 / ((k : ℝ) + 1)) = ∫ x in Set.Ioi (0 : ℝ), g k x := by
    rw [wetCdf_def, MeasureTheory.integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, Set.Ioc_inter_Ioi, max_self]
  have hlim_cdf : Tendsto (fun k : ℕ ↦ wetCdf f (1 / ((k : ℝ) + 1))) atTop (nhds 0) := by
    simp_rw [hcdf_eq]
    have hdom : Tendsto (fun k : ℕ ↦ ∫ x in Set.Ioi (0 : ℝ), g k x) atTop
        (nhds (∫ _ in Set.Ioi (0 : ℝ), (0 : ℝ))) :=
      MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun x ↦ ‖f x‖) (fun k ↦ hf_int.aestronglyMeasurable.indicator measurableSet_Ioc)
        hf_int.norm
        (fun k ↦ by
          filter_upwards with x
          dsimp only [g]
          by_cases hx : x ∈ Set.Ioc (0 : ℝ) (1 / ((k : ℝ) + 1))
          · rw [Real.norm_eq_abs, Set.indicator_of_mem hx, Real.norm_eq_abs]
          · rw [Real.norm_eq_abs, Set.indicator_of_notMem hx, abs_zero]
            exact norm_nonneg _)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
          have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (nhds 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          refine tendsto_const_nhds.congr' ((hinv.eventually (Iio_mem_nhds hx)).mono fun k hk ↦ ?_)
          have hnmem : x ∉ Set.Ioc (0 : ℝ) (1 / ((k : ℝ) + 1)) := fun h ↦ not_lt.mpr h.2 hk
          dsimp only [g]
          rw [Set.indicator_of_notMem hnmem])
    simpa using hdom
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    (hlim_cdf.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let δ : ℝ := 1 / ((K : ℝ) + 1)
  have hδ0 : 0 < δ := by positivity
  have hcdf_le : wetCdf f δ ≤ 1 / 2 := le_of_lt (hK K le_rfl)
  have hpt : ∀ M ∈ Set.Ioc (0 : ℝ) δ, (1 / 4 : ℝ) ≤ (wetSurvival f M) ^ 2 := by
    intro M hM
    have hM_le : wetCdf f M ≤ wetCdf f δ := by
      rw [wetCdf_def, wetCdf_def]
      exact setIntegral_mono_set (hf_int.mono_set Set.Ioc_subset_Ioi_self)
        (ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Ioi_self hf_nonneg)
        (Filter.Eventually.of_forall fun x hx ↦ ⟨hx.1, hx.2.trans hM.2⟩)
    have hsum := wetCdf_add_wetSurvival_eq_one_of_pdf hf_int hf_norm (le_of_lt hM.1)
    have hs_ge : (1 / 2 : ℝ) ≤ wetSurvival f M := by linarith
    nlinarith
  have hint_sq := integrableOn_wetSurvival_sq_of_pdf hf_nonneg hf_int hf_norm hsurv_int
  have hconst_le : ∫ _ in Set.Ioc (0 : ℝ) δ, (1 / 4 : ℝ) ≤
      ∫ M in Set.Ioc (0 : ℝ) δ, (wetSurvival f M) ^ 2 :=
    setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (hint_sq.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc hpt
  have hsub_le : ∫ M in Set.Ioc (0 : ℝ) δ, (wetSurvival f M) ^ 2 ≤ secondTailMoment f := by
    rw [secondTailMoment_def]
    exact setIntegral_mono_set hint_sq
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ _ ↦ sq_nonneg _)
      (Filter.Eventually.of_forall fun _ hM ↦ hM.1)
  rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal (le_of_lt hδ0), smul_eq_mul] at hconst_le
  linarith [mul_pos hδ0 (by norm_num : (0 : ℝ) < 1 / 4)]

/-- Strict positivity `0 < μ_1` of the first tail moment for any valid wet-day density. -/
theorem firstTailMoment_pos_of_pdf {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    (hsurv_int : IntegrableOn (wetSurvival f) (Set.Ioi 0)) :
    0 < firstTailMoment f :=
  lt_of_lt_of_le (secondTailMoment_pos_of_pdf hf_nonneg hf_int hf_norm hsurv_int)
    (secondTailMoment_le_firstTailMoment_of_pdf hf_nonneg hf_int hf_norm hsurv_int)

/-- For every valid wet-day density `f` with integrable survival function, `0 < q_c < 1`. -/
theorem criticalDryProb_mem_Ioo_of_pdf {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    (hsurv_int : IntegrableOn (wetSurvival f) (Set.Ioi 0)) :
    0 < criticalDryProb f ∧ criticalDryProb f < 1 :=
  criticalDryProb_mem_Ioo (secondTailMoment_pos_of_pdf hf_nonneg hf_int hf_norm hsurv_int)
    (secondTailMoment_le_firstTailMoment_of_pdf hf_nonneg hf_int hf_norm hsurv_int)

/-- `ProbabilityTheory.exponentialPDFReal 1` is nonnegative a.e. on `(0, ∞)`, integrable,
integrates to `1`, and has integrable survival function. -/
theorem exponentialPDFReal_isWetDensity :
    (∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ ProbabilityTheory.exponentialPDFReal 1 x) ∧
      IntegrableOn (ProbabilityTheory.exponentialPDFReal 1) (Set.Ioi 0) ∧
      (∫ x in Set.Ioi 0, ProbabilityTheory.exponentialPDFReal 1 x = 1) ∧
      IntegrableOn (wetSurvival (ProbabilityTheory.exponentialPDFReal 1)) (Set.Ioi 0) := by
  refine ⟨Filter.Eventually.of_forall (ProbabilityTheory.exponentialPDFReal_nonneg zero_lt_one),
    integrableOn_exponentialPDFReal_Ioi, ?_, integrableOn_wetSurvival_exponentialPDFReal⟩
  simpa [wetSurvival_def] using wetSurvival_exponentialPDFReal le_rfl

/-- `TauCeti.Probability.uniformPDFReal 0 1` is nonnegative a.e. on `(0, ∞)`, integrable,
integrates to `1`, and has integrable survival function. -/
theorem uniformPDFReal_isWetDensity :
    (∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ TauCeti.Probability.uniformPDFReal 0 1 x) ∧
      IntegrableOn (TauCeti.Probability.uniformPDFReal 0 1) (Set.Ioi 0) ∧
      (∫ x in Set.Ioi 0, TauCeti.Probability.uniformPDFReal 0 1 x = 1) ∧
      IntegrableOn (wetSurvival (TauCeti.Probability.uniformPDFReal 0 1)) (Set.Ioi 0) := by
  refine ⟨Filter.Eventually.of_forall fun x ↦ ?_, integrableOn_uniformPDFReal_Ioi, ?_,
    integrableOn_wetSurvival_uniformPDFReal⟩
  · by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
    · rw [TauCeti.Probability.uniformPDFReal_of_mem hx]; norm_num
    · rw [TauCeti.Probability.uniformPDFReal_of_notMem hx]
  · simpa [wetSurvival_def] using wetSurvival_uniformPDFReal le_rfl

/-- `TauCeti.Probability.weibullPDFReal γ 1` (`γ > 0`) is nonnegative a.e. on `(0, ∞)`,
integrable, integrates to `1`, and has integrable survival function. -/
theorem weibullPDFReal_isWetDensity {γ : ℝ} (hγ : 0 < γ) :
    (∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ TauCeti.Probability.weibullPDFReal γ 1 x) ∧
      IntegrableOn (TauCeti.Probability.weibullPDFReal γ 1) (Set.Ioi 0) ∧
      (∫ x in Set.Ioi 0, TauCeti.Probability.weibullPDFReal γ 1 x = 1) ∧
      IntegrableOn (wetSurvival (TauCeti.Probability.weibullPDFReal γ 1)) (Set.Ioi 0) :=
  ⟨Filter.Eventually.of_forall (TauCeti.Probability.weibullPDFReal_nonneg γ 1),
    integrableOn_weibullPDFReal_Ioi γ, integral_weibullPDFReal_Ioi_eq_one hγ,
    integrableOn_wetSurvival_weibullPDFReal hγ⟩

/-- `TauCeti.Probability.generalizedParetoPDFReal (1 / μ) (1 / μ)` (`μ > 1`) is nonnegative a.e.
on `(0, ∞)`, integrable, integrates to `1`, and has integrable survival function. -/
theorem generalizedParetoPDFReal_isWetDensity {μ : ℝ} (hμ : 1 < μ) :
    (∀ᵐ x ∂volume.restrict (Set.Ioi 0),
        0 ≤ TauCeti.Probability.generalizedParetoPDFReal (1 / μ) (1 / μ) x) ∧
      IntegrableOn (TauCeti.Probability.generalizedParetoPDFReal (1 / μ) (1 / μ)) (Set.Ioi 0) ∧
      (∫ x in Set.Ioi 0,
        TauCeti.Probability.generalizedParetoPDFReal (1 / μ) (1 / μ) x = 1) ∧
      IntegrableOn
        (wetSurvival (TauCeti.Probability.generalizedParetoPDFReal (1 / μ) (1 / μ)))
        (Set.Ioi 0) :=
  ⟨Filter.Eventually.of_forall
      (TauCeti.Probability.generalizedParetoPDFReal_nonneg (1 / μ) (1 / μ)),
    integrableOn_generalizedParetoPDFReal_Ioi μ,
    integral_generalizedParetoPDFReal_Ioi_eq_one (lt_trans zero_lt_one hμ),
    integrableOn_wetSurvival_generalizedParetoPDFReal hμ⟩

/-- Canonical infinite product probability measure for i.i.d. entries distributed as
`dryDayMixture q (wetDensityMeasure f)` on `ℕ → ℝ`. -/
def dryDayProcessMeasure (q : ℝ) (f : ℝ → ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ dryDayMixture q (wetDensityMeasure f)

/-- Definitional unfolding of `dryDayProcessMeasure`. -/
theorem dryDayProcessMeasure_def (q : ℝ) (f : ℝ → ℝ) :
    dryDayProcessMeasure q f =
      Measure.infinitePi fun _ : ℕ ↦ dryDayMixture q (wetDensityMeasure f) := by
  rw [dryDayProcessMeasure]

/-- For `0 ≤ q ≤ 1` and a valid wet-day density `f`, `dryDayProcessMeasure q f` is a probability
measure on `ℕ → ℝ`. -/
theorem isProbabilityMeasure_dryDayProcessMeasure {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {f : ℝ → ℝ} (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1) :
    IsProbabilityMeasure (dryDayProcessMeasure q f) := by
  have : IsProbabilityMeasure (wetDensityMeasure f) :=
    isProbabilityMeasure_wetDensityMeasure hf_nonneg hf_int hf_norm
  have : IsProbabilityMeasure (dryDayMixture q (wetDensityMeasure f)) :=
    isProbabilityMeasure_dryDayMixture hq0 hq1 (wetDensityMeasure f)
  rw [dryDayProcessMeasure_def]
  infer_instance

/-- **Joint non-vacuity and process existence (`\label{eq:mixed}`):** for any `0 ≤ q ≤ 1` and any
valid wet-day density `f`, the coordinate process `X n ω = ω n` under `dryDayProcessMeasure q f`
is a genuine i.i.d. probability process with single-step marginal `dryDayMixture q
(wetDensityMeasure f)`. -/
theorem exists_dryDayMixture_iid_process {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1) :
    let P := dryDayProcessMeasure q f
    let X : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
    IsProbabilityMeasure P ∧ iIndepFun X P ∧
      (∀ j, IdentDistrib (X j) (X 0) P P) ∧
      P.map (X 0) = dryDayMixture q (wetDensityMeasure f) := by
  have : IsProbabilityMeasure (wetDensityMeasure f) :=
    isProbabilityMeasure_wetDensityMeasure hf_nonneg hf_int hf_norm
  have : IsProbabilityMeasure (dryDayMixture q (wetDensityMeasure f)) :=
    isProbabilityMeasure_dryDayMixture hq0 hq1 (wetDensityMeasure f)
  refine ⟨isProbabilityMeasure_dryDayProcessMeasure hq0 hq1 hf_nonneg hf_int hf_norm,
    TauCeti.Probability.iIndepFun_eval_infinitePi _, fun j ↦
      Measure.identDistrib_eval_infinitePi (dryDayMixture q (wetDensityMeasure f)) j 0, ?_⟩
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ dryDayMixture q (wetDensityMeasure f))
    0).map_eq

/-! ### 2. Compact-Support `[0, x^*]` Integral Truncations -/

private lemma setIntegral_Ioi_eq_Ioc_of_eq_zero {g : ℝ → ℝ} {xstar : ℝ}
    (hg : ∀ M, xstar < M → g M = 0) :
    ∫ M in Set.Ioi (0 : ℝ), g M = ∫ M in Set.Ioc 0 xstar, g M := by
  rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
    ← MeasureTheory.integral_indicator measurableSet_Ioc]
  congr 1
  ext M
  by_cases hM0 : 0 < M
  · by_cases hMx : M ≤ xstar
    · have h1 : M ∈ Set.Ioi (0 : ℝ) := hM0
      have h2 : M ∈ Set.Ioc (0 : ℝ) xstar := ⟨hM0, hMx⟩
      simp [h1, h2]
    · have h1 : M ∈ Set.Ioi (0 : ℝ) := hM0
      have h2 : M ∉ Set.Ioc (0 : ℝ) xstar := fun h ↦ hMx h.2
      simp [h1, h2, hg M (lt_of_not_ge hMx)]
  · have h1 : M ∉ Set.Ioi (0 : ℝ) := hM0
    have h2 : M ∉ Set.Ioc (0 : ℝ) xstar := fun h ↦ hM0 h.1
    simp [h1, h2]

/-- Compactly supported wet-day densities on `[0, x*]` have vanishing survival `F̄(M) = 0` for
all `M ≥ x*` (`Draft_prl_sub.tex`, lines 403, 442). -/
theorem wetSurvival_eq_zero_of_support {f : ℝ → ℝ} {xstar M : ℝ}
    (hsupp : ∀ x, xstar < x → f x = 0) (hM : xstar ≤ M) :
    wetSurvival f M = 0 := by
  rw [wetSurvival_def]
  exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ hsupp x (lt_of_le_of_lt hM hx)

/-- First tail moment truncation `μ_1 = ∫_0^{x*} F̄(M) dM` for compactly supported densities on
`[0, x*]` (`Draft_prl_sub.tex`, line 403). -/
theorem firstTailMoment_eq_Ioc_of_support {f : ℝ → ℝ} {xstar : ℝ}
    (hsupp : ∀ x, xstar < x → f x = 0) :
    firstTailMoment f = ∫ M in Set.Ioc 0 xstar, wetSurvival f M := by
  rw [firstTailMoment_def]
  exact setIntegral_Ioi_eq_Ioc_of_eq_zero fun M hM ↦
    wetSurvival_eq_zero_of_support hsupp hM.le

/-- Second tail moment truncation `μ_2 = ∫_0^{x*} F̄(M)^2 dM` for compactly supported densities
on `[0, x*]` (`Draft_prl_sub.tex`, line 403). -/
theorem secondTailMoment_eq_Ioc_of_support {f : ℝ → ℝ} {xstar : ℝ}
    (hsupp : ∀ x, xstar < x → f x = 0) :
    secondTailMoment f = ∫ M in Set.Ioc 0 xstar, (wetSurvival f M) ^ 2 := by
  rw [secondTailMoment_def]
  exact setIntegral_Ioi_eq_Ioc_of_eq_zero fun M hM ↦ by
    rw [wetSurvival_eq_zero_of_support hsupp hM.le, sq, mul_zero]

/-- Covariance formula truncation to `[0, x*]` for compactly supported normalized densities on
`[0, x*]` (`Draft_prl_sub.tex`, line 403). -/
theorem explicitRecordMaxCov_eq_Ioc_of_support {q : ℝ} {f : ℝ → ℝ} {xstar : ℝ} (hx : 0 ≤ xstar)
    (hsupp : ∀ x, xstar < x → f x = 0)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1) (n : ℕ) :
    explicitRecordMaxCov q f n =
      ∑ k ∈ Finset.Icc 1 n, (q ^ k / (k : ℝ)) *
        ∫ M in Set.Ioc 0 xstar, (mixedCdf q f M ^ (n - k) - mixedCdf q f M ^ n) := by
  rw [explicitRecordMaxCov_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  refine setIntegral_Ioi_eq_Ioc_of_eq_zero fun M hM ↦ ?_
  have hsum := wetCdf_add_wetSurvival_eq_one_of_pdf hf_int hf_norm (hx.trans hM.le)
  have hsurv := wetSurvival_eq_zero_of_support hsupp hM.le
  have hcdf1 : wetCdf f M = 1 := by linarith
  have hmix1 : mixedCdf q f M = 1 := by rw [mixedCdf_def, hcdf1]; ring
  rw [hmix1, one_pow, one_pow, sub_self]

/-- Random-record covariance truncation to `[0, x*]` for compactly supported densities on
`[0, x*]` (`Draft_prl_sub.tex`, line 442). -/
theorem randomRecordCov_eq_Ioc_of_support {f : ℝ → ℝ} {xstar : ℝ}
    (hsupp : ∀ x, xstar < x → f x = 0) (t : ℝ) :
    randomRecordCov f t =
      ∫ M in Set.Ioc 0 xstar,
        Real.exp (-t * wetSurvival f M) * (einFunc t - einFunc ((1 - wetSurvival f M) * t)) := by
  rw [randomRecordCov_def]
  exact setIntegral_Ioi_eq_Ioc_of_eq_zero fun M hM ↦ by
    rw [wetSurvival_eq_zero_of_support hsupp hM.le]
    simp

/-- Laplace transform truncation to `[0, x*]` for compactly supported densities on `[0, x*]`
(`Draft_prl_sub.tex`, line 442, `\label{Laplace_C}`). -/
theorem laplace_randomRecordCov_eq_Ioc_of_support {s : ℝ} (hs : 0 < s) {f : ℝ → ℝ}
    {xstar : ℝ} (hx : 0 ≤ xstar) (hsupp : ∀ x, xstar < x → f x = 0)
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1) :
    ∫ t in Set.Ioi (0 : ℝ), randomRecordCov f t * Real.exp (-s * t) =
      ∫ M in Set.Ioc 0 xstar,
        (1 / (s + wetSurvival f M)) * Real.log (1 + wetSurvival f M / (s + 1)) := by
  have hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M := fun M hM ↦
    wetSurvival_nonneg_of_pdf hf_nonneg (le_of_lt hM)
  have hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1 := fun M hM ↦
    wetSurvival_le_one_of_pdf hf_nonneg hf_int hf_norm (le_of_lt hM)
  have hcdf_mono : Monotone (wetCdf f) := by
    intro M₁ M₂ hM
    rw [wetCdf_def, wetCdf_def]
    exact setIntegral_mono_set (hf_int.mono_set Set.Ioc_subset_Ioi_self)
      (ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Ioi_self hf_nonneg)
      (Filter.Eventually.of_forall fun x hx' ↦ ⟨hx'.1, hx'.2.trans hM⟩)
  have hmeas : AEStronglyMeasurable (wetSurvival f) (volume.restrict (Set.Ioi 0)) := by
    have hae : wetSurvival f =ᵐ[volume.restrict (Set.Ioi 0)] fun M ↦ 1 - wetCdf f M := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with M hM
      linarith [wetCdf_add_wetSurvival_eq_one_of_pdf hf_int hf_norm (le_of_lt hM)]
    exact (measurable_const.sub hcdf_mono.measurable).aestronglyMeasurable.congr hae.symm
  have hsurv_int : IntegrableOn (wetSurvival f) (Set.Ioi 0) := by
    rw [(Set.Ioc_union_Ioi_eq_Ioi hx).symm]
    refine IntegrableOn.union ?_ ?_
    · refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
        (hmeas.mono_set Set.Ioc_subset_Ioi_self) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with M hM
      rw [Real.norm_of_nonneg (hnonneg M hM.1)]
      exact hle1 M hM.1
    · exact integrableOn_zero.congr_fun
        (fun M (hM : xstar < M) ↦ (wetSurvival_eq_zero_of_support hsupp hM.le).symm)
        measurableSet_Ioi
  rw [laplace_randomRecordCov hs hnonneg hle1 hmeas hsurv_int]
  exact setIntegral_Ioi_eq_Ioc_of_eq_zero fun M hM ↦ by
    rw [wetSurvival_eq_zero_of_support hsupp hM.le]
    simp

/-! ### 3. Probabilistic `recordMaxCov P X n` Lifts -/

/-- Probabilistic exact covariance at `n = 1`: `C_q(1) = q (1 - q) μ_1` (`\label{Cq1}`). -/
theorem recordMaxCov_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    (hsurv_int : IntegrableOn (wetSurvival f) (Set.Ioi 0))
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = dryDayMixture q (wetDensityMeasure f)) :
    recordMaxCov P X 1 = q * (1 - q) * firstTailMoment f := by
  rw [recordMaxCov_eq_explicitRecordMaxCov hq0 hq1 hf_nonneg hf_int hf_norm hsurv_int
      hind hid hmap 1,
    explicitRecordMaxCov_one q f fun M hM ↦
      wetCdf_add_wetSurvival_eq_one_of_pdf hf_int hf_norm (le_of_lt hM)]

/-- Probabilistic integral decomposition of `C_q(2)` (`\label{Cq_2_1}`). -/
theorem recordMaxCov_two_integral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    (hsurv_int : IntegrableOn (wetSurvival f) (Set.Ioi 0))
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = dryDayMixture q (wetDensityMeasure f)) :
    recordMaxCov P X 2 =
      q * (∫ M in Set.Ioi 0, mixedCdf q f M * (1 - mixedCdf q f M)) +
        (q ^ 2 / 2) * (∫ M in Set.Ioi 0, (1 - mixedCdf q f M ^ 2)) := by
  rw [recordMaxCov_eq_explicitRecordMaxCov hq0 hq1 hf_nonneg hf_int hf_norm hsurv_int
      hind hid hmap 2,
    explicitRecordMaxCov_two_integral]

/-- Probabilistic exact covariance at `n = 2` in terms of `μ_1` and `μ_2` (`\label{Cq_2_2}`). -/
theorem recordMaxCov_two
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    (hsurv_int : IntegrableOn (wetSurvival f) (Set.Ioi 0))
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = dryDayMixture q (wetDensityMeasure f)) :
    recordMaxCov P X 2 =
      q * (1 - q) *
        ((1 + q) * firstTailMoment f - (1 - q) * (1 + q / 2) * secondTailMoment f) := by
  rw [recordMaxCov_eq_explicitRecordMaxCov hq0 hq1 hf_nonneg hf_int hf_norm hsurv_int
      hind hid hmap 2,
    explicitRecordMaxCov_two q f
      (fun M hM ↦ wetCdf_add_wetSurvival_eq_one_of_pdf hf_int hf_norm (le_of_lt hM))
      (fun M hM ↦ wetSurvival_nonneg_of_pdf hf_nonneg (le_of_lt hM))
      (fun M hM ↦ wetSurvival_le_one_of_pdf hf_nonneg hf_int hf_norm (le_of_lt hM))
      hsurv_int]

/-- Probabilistic difference `C_q(2) - C_q(1)` in terms of `μ_1` and `μ_2` (`\label{Cq_diff}`). -/
theorem recordMaxCov_two_sub_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    (hsurv_int : IntegrableOn (wetSurvival f) (Set.Ioi 0))
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = dryDayMixture q (wetDensityMeasure f)) :
    recordMaxCov P X 2 - recordMaxCov P X 1 =
      q * (1 - q) * (q * firstTailMoment f - (1 - q) * (1 + q / 2) * secondTailMoment f) := by
  rw [recordMaxCov_two hq0 hq1 hf_nonneg hf_int hf_norm hsurv_int hind hid hmap,
    recordMaxCov_one hq0 hq1 hf_nonneg hf_int hf_norm hsurv_int hind hid hmap]
  ring

/-- Strict positivity `C_q(n) > 0` for all `n ≥ 1`, `0 < q < 1`, and any valid wet-day density
`f` (`Draft_prl_sub.tex`, lines 59, 231). -/
theorem recordMaxCov_pos
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    (hsurv_int : IntegrableOn (wetSurvival f) (Set.Ioi 0))
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = dryDayMixture q (wetDensityMeasure f)) {n : ℕ} (hn : 1 ≤ n) :
    0 < recordMaxCov P X n := by
  rw [recordMaxCov_eq_explicitRecordMaxCov hq0.le hq1.le hf_nonneg hf_int hf_norm hsurv_int
      hind hid hmap n]
  exact explicitRecordMaxCov_pos hq0 hq1
    (fun M hM ↦ wetCdf_add_wetSurvival_eq_one_of_pdf hf_int hf_norm (le_of_lt hM))
    (fun M hM ↦ wetSurvival_nonneg_of_pdf hf_nonneg (le_of_lt hM))
    (fun M hM ↦ wetSurvival_le_one_of_pdf hf_nonneg hf_int hf_norm (le_of_lt hM))
    hsurv_int (firstTailMoment_pos_of_pdf hf_nonneg hf_int hf_norm hsurv_int) hn

/-- Strict positivity `C_q(1) > 0` for any `0 < q < 1` and valid wet-day density `f`. -/
theorem recordMaxCov_one_pos
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    (hsurv_int : IntegrableOn (wetSurvival f) (Set.Ioi 0))
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = dryDayMixture q (wetDensityMeasure f)) :
    0 < recordMaxCov P X 1 :=
  recordMaxCov_pos hq0 hq1 hf_nonneg hf_int hf_norm hsurv_int hind hid hmap le_rfl

/-- Above `q_c`, the probabilistic covariance increases from `n = 1` to `n = 2`
(`\label{cond_qc}`). -/
theorem recordMaxCov_one_lt_two_iff
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    (hsurv_int : IntegrableOn (wetSurvival f) (Set.Ioi 0))
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = dryDayMixture q (wetDensityMeasure f)) :
    recordMaxCov P X 1 < recordMaxCov P X 2 ↔ criticalDryProb f < q := by
  rw [recordMaxCov_eq_explicitRecordMaxCov hq0.le hq1.le hf_nonneg hf_int hf_norm hsurv_int
      hind hid hmap 1,
    recordMaxCov_eq_explicitRecordMaxCov hq0.le hq1.le hf_nonneg hf_int hf_norm hsurv_int
      hind hid hmap 2]
  exact explicitRecordMaxCov_one_lt_two_iff hq0 hq1
    (fun M hM ↦ wetCdf_add_wetSurvival_eq_one_of_pdf hf_int hf_norm (le_of_lt hM))
    (fun M hM ↦ wetSurvival_nonneg_of_pdf hf_nonneg (le_of_lt hM))
    (fun M hM ↦ wetSurvival_le_one_of_pdf hf_nonneg hf_int hf_norm (le_of_lt hM))
    hsurv_int (secondTailMoment_pos_of_pdf hf_nonneg hf_int hf_norm hsurv_int)

/-- At `q = q_c`, the probabilistic covariance satisfies `C_q(2) = C_q(1)` (`\label{cond_qc}`). -/
theorem recordMaxCov_two_eq_one_iff
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    (hsurv_int : IntegrableOn (wetSurvival f) (Set.Ioi 0))
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = dryDayMixture q (wetDensityMeasure f)) :
    recordMaxCov P X 2 = recordMaxCov P X 1 ↔ q = criticalDryProb f := by
  rw [recordMaxCov_eq_explicitRecordMaxCov hq0.le hq1.le hf_nonneg hf_int hf_norm hsurv_int
      hind hid hmap 2,
    recordMaxCov_eq_explicitRecordMaxCov hq0.le hq1.le hf_nonneg hf_int hf_norm hsurv_int
      hind hid hmap 1]
  exact explicitRecordMaxCov_two_eq_one_iff hq0 hq1
    (fun M hM ↦ wetCdf_add_wetSurvival_eq_one_of_pdf hf_int hf_norm (le_of_lt hM))
    (fun M hM ↦ wetSurvival_nonneg_of_pdf hf_nonneg (le_of_lt hM))
    (fun M hM ↦ wetSurvival_le_one_of_pdf hf_nonneg hf_int hf_norm (le_of_lt hM))
    hsurv_int (secondTailMoment_pos_of_pdf hf_nonneg hf_int hf_norm hsurv_int)

/-- Below `q_c`, the probabilistic covariance decreases from `n = 1` to `n = 2`
(`\label{cond_qc}`). -/
theorem recordMaxCov_two_lt_one_iff
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    (hsurv_int : IntegrableOn (wetSurvival f) (Set.Ioi 0))
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = dryDayMixture q (wetDensityMeasure f)) :
    recordMaxCov P X 2 < recordMaxCov P X 1 ↔ q < criticalDryProb f := by
  rw [recordMaxCov_eq_explicitRecordMaxCov hq0.le hq1.le hf_nonneg hf_int hf_norm hsurv_int
      hind hid hmap 2,
    recordMaxCov_eq_explicitRecordMaxCov hq0.le hq1.le hf_nonneg hf_int hf_norm hsurv_int
      hind hid hmap 1]
  exact explicitRecordMaxCov_two_lt_one_iff hq0 hq1
    (fun M hM ↦ wetCdf_add_wetSurvival_eq_one_of_pdf hf_int hf_norm (le_of_lt hM))
    (fun M hM ↦ wetSurvival_nonneg_of_pdf hf_nonneg (le_of_lt hM))
    (fun M hM ↦ wetSurvival_le_one_of_pdf hf_nonneg hf_int hf_norm (le_of_lt hM))
    hsurv_int (secondTailMoment_pos_of_pdf hf_nonneg hf_int hf_norm hsurv_int)

/-- Decay `recordMaxCov P X n → 0` as `n → ∞` for `0 < q < 1`. -/
theorem tendsto_recordMaxCov_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    (hsurv_int : IntegrableOn (wetSurvival f) (Set.Ioi 0))
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = dryDayMixture q (wetDensityMeasure f)) :
    Tendsto (recordMaxCov P X) atTop (nhds 0) := by
  have heq : recordMaxCov P X = explicitRecordMaxCov q f := funext fun n ↦
    recordMaxCov_eq_explicitRecordMaxCov hq0.le hq1.le hf_nonneg hf_int hf_norm hsurv_int
      hind hid hmap n
  rw [heq]
  exact tendsto_explicitRecordMaxCov_zero hq0 hq1
    (fun M hM ↦ wetCdf_add_wetSurvival_eq_one_of_pdf hf_int hf_norm (le_of_lt hM))
    (fun M hM ↦ wetSurvival_nonneg_of_pdf hf_nonneg (le_of_lt hM))
    (fun M hM ↦ wetSurvival_le_one_of_pdf hf_nonneg hf_int hf_norm (le_of_lt hM))
    hsurv_int

/-- Probabilistic monotone decay regime (`0 < q < q_c`): `recordMaxCov P X` is strictly decreasing
on `{n : ℕ | 1 ≤ n}` (`\label{cond_qc}`). -/
theorem recordMaxCov_strictAntiOn_of_lt_criticalDryProb
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {q : ℝ} (hq0 : 0 < q) {f : ℝ → ℝ}
    (hq_crit : q < criticalDryProb f)
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    (hsurv_int : IntegrableOn (wetSurvival f) (Set.Ioi 0))
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = dryDayMixture q (wetDensityMeasure f)) :
    StrictAntiOn (recordMaxCov P X) {n : ℕ | 1 ≤ n} := by
  have hq1 : q < 1 :=
    lt_trans hq_crit (criticalDryProb_mem_Ioo_of_pdf hf_nonneg hf_int hf_norm hsurv_int).2
  have heq : recordMaxCov P X = explicitRecordMaxCov q f := funext fun n ↦
    recordMaxCov_eq_explicitRecordMaxCov hq0.le hq1.le hf_nonneg hf_int hf_norm hsurv_int
      hind hid hmap n
  rw [heq]
  exact explicitRecordMaxCov_strictAntiOn_of_lt_criticalDryProb hq0 hq_crit
    (fun M hM ↦ wetCdf_add_wetSurvival_eq_one_of_pdf hf_int hf_norm (le_of_lt hM))
    (fun M hM ↦ wetSurvival_nonneg_of_pdf hf_nonneg (le_of_lt hM))
    (fun M hM ↦ wetSurvival_le_one_of_pdf hf_nonneg hf_int hf_norm (le_of_lt hM))
    hsurv_int (secondTailMoment_pos_of_pdf hf_nonneg hf_int hf_norm hsurv_int)

/-- Probabilistic critical boundary shape (`q = q_c`): `C_q(2) = C_q(1)` and `recordMaxCov P X`
is strictly decreasing on `{n : ℕ | 2 ≤ n}`. -/
theorem recordMaxCov_criticalDryProb_shape
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {q : ℝ} {f : ℝ → ℝ} (hq_eq : q = criticalDryProb f)
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    (hsurv_int : IntegrableOn (wetSurvival f) (Set.Ioi 0))
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = dryDayMixture q (wetDensityMeasure f)) :
    recordMaxCov P X 2 = recordMaxCov P X 1 ∧
      StrictAntiOn (recordMaxCov P X) {n : ℕ | 2 ≤ n} := by
  have hqc := criticalDryProb_mem_Ioo_of_pdf hf_nonneg hf_int hf_norm hsurv_int
  have hq0 : 0 ≤ q := hq_eq ▸ hqc.1.le
  have hq1 : q ≤ 1 := hq_eq ▸ hqc.2.le
  have heq : recordMaxCov P X = explicitRecordMaxCov q f := funext fun n ↦
    recordMaxCov_eq_explicitRecordMaxCov hq0 hq1 hf_nonneg hf_int hf_norm hsurv_int
      hind hid hmap n
  rw [heq]
  exact explicitRecordMaxCov_criticalDryProb_shape hq_eq
    (fun M hM ↦ wetCdf_add_wetSurvival_eq_one_of_pdf hf_int hf_norm (le_of_lt hM))
    (fun M hM ↦ wetSurvival_nonneg_of_pdf hf_nonneg (le_of_lt hM))
    (fun M hM ↦ wetSurvival_le_one_of_pdf hf_nonneg hf_int hf_norm (le_of_lt hM))
    hsurv_int (secondTailMoment_pos_of_pdf hf_nonneg hf_int hf_norm hsurv_int)

/-- Probabilistic unimodal regime (`q_c < q < 1`): `recordMaxCov P X` rises strictly up to a
finite peak `n_star ≥ 2`, attains its global maximum over `n ≥ 1` at `n_star`, and strictly
decreases for `n ≥ n_star + 1` (`\label{cond_qc}`). -/
theorem recordMaxCov_unimodal_of_gt_criticalDryProb
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {q : ℝ} {f : ℝ → ℝ}
    (hq_crit : criticalDryProb f < q) (hq1 : q < 1)
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    (hsurv_int : IntegrableOn (wetSurvival f) (Set.Ioi 0))
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = dryDayMixture q (wetDensityMeasure f)) :
    ∃ n_star : ℕ, 2 ≤ n_star ∧
      (∀ m n, 1 ≤ m → m < n → n ≤ n_star → recordMaxCov P X m < recordMaxCov P X n) ∧
      recordMaxCov P X (n_star + 1) ≤ recordMaxCov P X n_star ∧
      (∀ n, n_star + 1 ≤ n → recordMaxCov P X (n + 1) < recordMaxCov P X n) ∧
      StrictAntiOn (recordMaxCov P X) {n : ℕ | n_star + 1 ≤ n} ∧
      (∀ n, 1 ≤ n → recordMaxCov P X n ≤ recordMaxCov P X n_star) ∧
      (∀ n, 1 ≤ n → (n < n_star ∨ n_star + 1 < n) →
        recordMaxCov P X n < recordMaxCov P X n_star) := by
  have hq0 : 0 ≤ q := (lt_trans (criticalDryProb_pos f) hq_crit).le
  have heq : recordMaxCov P X = explicitRecordMaxCov q f := funext fun n ↦
    recordMaxCov_eq_explicitRecordMaxCov hq0 hq1.le hf_nonneg hf_int hf_norm hsurv_int
      hind hid hmap n
  rw [heq]
  exact explicitRecordMaxCov_unimodal_of_gt_criticalDryProb hq_crit hq1
    (fun M hM ↦ wetCdf_add_wetSurvival_eq_one_of_pdf hf_int hf_norm (le_of_lt hM))
    (fun M hM ↦ wetSurvival_nonneg_of_pdf hf_nonneg (le_of_lt hM))
    (fun M hM ↦ wetSurvival_le_one_of_pdf hf_nonneg hf_int hf_norm (le_of_lt hM))
    hsurv_int (secondTailMoment_pos_of_pdf hf_nonneg hf_int hf_norm hsurv_int)

/-- Closed-form probabilistic covariance for the exponential wet-day distribution
`ProbabilityTheory.exponentialPDFReal 1`. -/
theorem recordMaxCov_exponentialPDFReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap :
      P.map (X 0) = dryDayMixture q (wetDensityMeasure (ProbabilityTheory.exponentialPDFReal 1)))
    (n : ℕ) :
    recordMaxCov P X n =
      ∑ k ∈ Finset.Icc 1 n,
        (q ^ k / (k : ℝ)) * ∑ j ∈ Finset.Icc (n - k + 1) n, (1 - q ^ j) / (j : ℝ) := by
  obtain ⟨h1, h2, h3, h4⟩ := exponentialPDFReal_isWetDensity
  rw [recordMaxCov_eq_explicitRecordMaxCov hq0 hq1 h1 h2 h3 h4 hind hid hmap n,
    explicitRecordMaxCov_exponentialPDFReal]

/-- Probabilistic large-`n` `1 / n` asymptotic decay (`ν = 1`) for the exponential distribution
`ProbabilityTheory.exponentialPDFReal 1` (`Draft_prl_sub.tex`, line 122). -/
theorem tendsto_nat_mul_recordMaxCov_exponentialPDFReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap :
      P.map (X 0) =
        dryDayMixture q (wetDensityMeasure (ProbabilityTheory.exponentialPDFReal 1))) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * recordMaxCov P X n) atTop (nhds (q / (1 - q))) := by
  obtain ⟨h1, h2, h3, h4⟩ := exponentialPDFReal_isWetDensity
  have heq : (fun n : ℕ ↦ (n : ℝ) * recordMaxCov P X n) =
      fun n : ℕ ↦
        (n : ℝ) * explicitRecordMaxCov q (ProbabilityTheory.exponentialPDFReal 1) n := by
    funext n
    rw [recordMaxCov_eq_explicitRecordMaxCov hq0.le hq1.le h1 h2 h3 h4 hind hid hmap n]
  rw [heq]
  exact tendsto_nat_mul_explicitRecordMaxCov_exponentialPDFReal hq0 hq1

/-- Probabilistic large-`n` decay exponent `ν = 1` (up to logarithmic corrections) for Weibull
distributions `TauCeti.Probability.weibullPDFReal γ 1` (`γ > 0`, `Draft_prl_sub.tex`,
line 122). -/
theorem tendsto_log_recordMaxCov_weibullPDFReal_div_log
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {γ : ℝ} (hγ : 0 < γ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap :
      P.map (X 0) = dryDayMixture q (wetDensityMeasure (TauCeti.Probability.weibullPDFReal γ 1))) :
    Tendsto (fun n : ℕ ↦ Real.log (recordMaxCov P X n) / Real.log (n : ℝ))
      atTop (nhds (-1)) := by
  obtain ⟨h1, h2, h3, h4⟩ := weibullPDFReal_isWetDensity hγ
  have heq : (fun n : ℕ ↦ Real.log (recordMaxCov P X n) / Real.log (n : ℝ)) =
      fun n : ℕ ↦
        Real.log (explicitRecordMaxCov q (TauCeti.Probability.weibullPDFReal γ 1) n) /
          Real.log (n : ℝ) := by
    funext n
    rw [recordMaxCov_eq_explicitRecordMaxCov hq0.le hq1.le h1 h2 h3 h4 hind hid hmap n]
  rw [heq]
  exact tendsto_log_explicitRecordMaxCov_weibullPDFReal_div_log hγ hq0 hq1

/-- Probabilistic large-`n` asymptotic scaling
`n^{1 - 1 / μ} C_q(n) → (q / (1 - q)^{1 - 1 / μ}) (1 / μ) Γ(1 - 1 / μ)` for generalized Pareto /
Lomax distributions `TauCeti.Probability.generalizedParetoPDFReal (1 / μ) (1 / μ)` (`μ > 1`,
`Draft_prl_sub.tex`, line 122). -/
theorem tendsto_rpow_mul_recordMaxCov_generalizedParetoPDFReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {μ : ℝ} (hμ : 1 < μ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap :
      P.map (X 0) =
        dryDayMixture q
          (wetDensityMeasure (TauCeti.Probability.generalizedParetoPDFReal (1 / μ) (1 / μ)))) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - 1 / μ) * recordMaxCov P X n)
      atTop (nhds ((q / (1 - q) ^ (1 - 1 / μ)) * ((1 / μ) * Real.Gamma (1 - 1 / μ)))) := by
  obtain ⟨h1, h2, h3, h4⟩ := generalizedParetoPDFReal_isWetDensity hμ
  have heq : (fun n : ℕ ↦ (n : ℝ) ^ (1 - 1 / μ) * recordMaxCov P X n) =
      fun n : ℕ ↦
        (n : ℝ) ^ (1 - 1 / μ) *
          explicitRecordMaxCov q
            (TauCeti.Probability.generalizedParetoPDFReal (1 / μ) (1 / μ)) n := by
    funext n
    rw [recordMaxCov_eq_explicitRecordMaxCov hq0.le hq1.le h1 h2 h3 h4 hind hid hmap n]
  rw [heq]
  exact tendsto_rpow_mul_explicitRecordMaxCov_generalizedParetoPDFReal hμ hq0 hq1

/-- Probabilistic large-`n` power-law decay exponent `ν = 1 - 1 / μ` for generalized Pareto / Lomax
distributions `TauCeti.Probability.generalizedParetoPDFReal (1 / μ) (1 / μ)` (`μ > 1`,
`Draft_prl_sub.tex`, line 122). -/
theorem tendsto_log_recordMaxCov_generalizedParetoPDFReal_div_log
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {μ : ℝ} (hμ : 1 < μ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap :
      P.map (X 0) =
        dryDayMixture q
          (wetDensityMeasure (TauCeti.Probability.generalizedParetoPDFReal (1 / μ) (1 / μ)))) :
    Tendsto (fun n : ℕ ↦ Real.log (recordMaxCov P X n) / Real.log (n : ℝ))
      atTop (nhds (-(1 - 1 / μ))) := by
  obtain ⟨h1, h2, h3, h4⟩ := generalizedParetoPDFReal_isWetDensity hμ
  have heq : (fun n : ℕ ↦ Real.log (recordMaxCov P X n) / Real.log (n : ℝ)) =
      fun n : ℕ ↦
        Real.log
            (explicitRecordMaxCov q
              (TauCeti.Probability.generalizedParetoPDFReal (1 / μ) (1 / μ)) n) /
          Real.log (n : ℝ) := by
    funext n
    rw [recordMaxCov_eq_explicitRecordMaxCov hq0.le hq1.le h1 h2 h3 h4 hind hid hmap n]
  rw [heq]
  exact tendsto_log_explicitRecordMaxCov_generalizedParetoPDFReal_div_log hμ hq0 hq1

/-- Probabilistic large-`n` asymptotic scaling
`n^{1 - 1 / μ} C_q(n) → (q / (1 - q)^{1 - 1 / μ}) (c / μ)^{1 / μ} (1 / μ) Γ(1 - 1 / μ)`
for general Pareto-tailed wet-day densities `f(x) * x^{μ + 1} → c` (`μ > 1`, `c > 0`, `0 < q < 1`,
`Draft_prl_sub.tex`, line 122). -/
theorem tendsto_rpow_mul_recordMaxCov_paretoTail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    {μ c : ℝ} (hμ : 1 < μ) (hc : 0 < c)
    (hf_tail : Tendsto (fun x : ℝ ↦ f x * x ^ (μ + 1)) atTop (nhds c))
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = dryDayMixture q (wetDensityMeasure f)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - 1 / μ) * recordMaxCov P X n)
      atTop (nhds ((q / (1 - q) ^ (1 - 1 / μ)) * (c / μ) ^ (1 / μ) *
        ((1 / μ) * Real.Gamma (1 - 1 / μ)))) := by
  have hsurv_int := integrableOn_wetSurvival_of_paretoTail hf_nonneg hf_int hμ hc hf_tail
  have heq : (fun n : ℕ ↦ (n : ℝ) ^ (1 - 1 / μ) * recordMaxCov P X n) =
      fun n : ℕ ↦ (n : ℝ) ^ (1 - 1 / μ) * explicitRecordMaxCov q f n := by
    funext n
    rw [recordMaxCov_eq_explicitRecordMaxCov hq0.le hq1.le hf_nonneg hf_int hf_norm hsurv_int
      hind hid hmap n]
  rw [heq]
  exact tendsto_rpow_mul_explicitRecordMaxCov_paretoTail hf_nonneg hf_int hf_norm hμ hc hf_tail
    hq0 hq1

/-- Probabilistic large-`n` logarithmic power-law decay exponent
`log C_q(n) / log n → -(1 - 1 / μ)` (`ν = 1 - 1 / μ`) for general Pareto-tailed wet-day densities
`f(x) * x^{μ + 1} → c` (`μ > 1`, `c > 0`, `0 < q < 1`, `Draft_prl_sub.tex`, line 122). -/
theorem tendsto_log_recordMaxCov_paretoTail_div_log
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    {μ c : ℝ} (hμ : 1 < μ) (hc : 0 < c)
    (hf_tail : Tendsto (fun x : ℝ ↦ f x * x ^ (μ + 1)) atTop (nhds c))
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = dryDayMixture q (wetDensityMeasure f)) :
    Tendsto (fun n : ℕ ↦ Real.log (recordMaxCov P X n) / Real.log (n : ℝ))
      atTop (nhds (-(1 - 1 / μ))) := by
  have hsurv_int := integrableOn_wetSurvival_of_paretoTail hf_nonneg hf_int hμ hc hf_tail
  have heq : (fun n : ℕ ↦ Real.log (recordMaxCov P X n) / Real.log (n : ℝ)) =
      fun n : ℕ ↦ Real.log (explicitRecordMaxCov q f n) / Real.log (n : ℝ) := by
    funext n
    rw [recordMaxCov_eq_explicitRecordMaxCov hq0.le hq1.le hf_nonneg hf_int hf_norm hsurv_int
      hind hid hmap n]
  rw [heq]
  exact tendsto_log_explicitRecordMaxCov_paretoTail_div_log hf_nonneg hf_int hf_norm hμ hc hf_tail
    hq0 hq1

/-- Probabilistic universal large-`n` logarithmic power-law decay exponent
`log C_q(n) / log n → -1` (`ν = 1`) for general stretched-exponential wet-day densities
`-log f(x) / x^γ → a` (`γ > 0`, `a > 0`, `0 < q < 1`, `Draft_prl_sub.tex`, lines 63–64, 122,
165–167, 228). -/
theorem tendsto_log_recordMaxCov_stretchedExp_div_log
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    {γ a : ℝ} (hγ : 0 < γ) (ha : 0 < a)
    (hf_pos : ∀ᶠ x in atTop, 0 < f x)
    (hf_tail : Tendsto (fun x : ℝ ↦ -Real.log (f x) / x ^ γ) atTop (nhds a))
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = dryDayMixture q (wetDensityMeasure f)) :
    Tendsto (fun n : ℕ ↦ Real.log (recordMaxCov P X n) / Real.log (n : ℝ))
      atTop (nhds (-1)) := by
  have hsurv_int :=
    integrableOn_wetSurvival_of_stretchedExpTail hf_nonneg hf_int hγ ha hf_pos hf_tail
  have heq : (fun n : ℕ ↦ Real.log (recordMaxCov P X n) / Real.log (n : ℝ)) =
      fun n : ℕ ↦ Real.log (explicitRecordMaxCov q f n) / Real.log (n : ℝ) := by
    funext n
    rw [recordMaxCov_eq_explicitRecordMaxCov hq0.le hq1.le hf_nonneg hf_int hf_norm hsurv_int
      hind hid hmap n]
  rw [heq]
  exact tendsto_log_explicitRecordMaxCov_stretchedExp_div_log hf_nonneg hf_int hf_norm hγ ha
    hf_pos hf_tail hq0 hq1

/-- Probabilistic random-record scaling limit (`\label{Ct_H}`, `Draft_prl_sub.tex`, lines 186–187):
for any family of i.i.d. dry-day processes with `q_k → 1⁻`, `n_k → ∞`, and `n_k (1 - q_k) → t ≥ 0`,
`recordMaxCov (P k) (X k) (n k) → randomRecordCov f t`. -/
theorem tendsto_recordMaxCov_randomRecordCov
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {X : ∀ k, ℕ → Ω k → ℝ} {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    (hsurv_int : IntegrableOn (wetSurvival f) (Set.Ioi 0))
    (hind : ∀ k, iIndepFun (X k) (P k))
    (hid : ∀ k j, IdentDistrib (X k j) (X k 0) (P k) (P k))
    {q : ℕ → ℝ} (hq_mem : ∀ᶠ k in atTop, q k ∈ Set.Ioo (0 : ℝ) 1)
    (hmap : ∀ᶠ k in atTop, (P k).map (X k 0) = dryDayMixture (q k) (wetDensityMeasure f))
    {t : ℝ} (ht : 0 ≤ t)
    {n : ℕ → ℕ} (hn_top : Tendsto n atTop atTop)
    (hnt : Tendsto (fun k ↦ (n k : ℝ) * (1 - q k)) atTop (nhds t)) :
    Tendsto (fun k ↦ recordMaxCov (P k) (X k) (n k)) atTop (nhds (randomRecordCov f t)) := by
  have hev : ∀ᶠ k in atTop,
      recordMaxCov (P k) (X k) (n k) = explicitRecordMaxCov (q k) f (n k) := by
    filter_upwards [hq_mem, hmap] with k hk hmapk
    exact recordMaxCov_eq_explicitRecordMaxCov hk.1.le hk.2.le hf_nonneg hf_int hf_norm
      hsurv_int (hind k) (hid k) hmapk (n k)
  refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  exact tendsto_explicitRecordMaxCov_randomRecordCov
    (fun M hM ↦ wetCdf_add_wetSurvival_eq_one_of_pdf hf_int hf_norm (le_of_lt hM))
    (fun M hM ↦ wetSurvival_nonneg_of_pdf hf_nonneg (le_of_lt hM))
    (fun M hM ↦ wetSurvival_le_one_of_pdf hf_nonneg hf_int hf_norm (le_of_lt hM))
    hsurv_int ht hq_mem hn_top hnt

end Papers.arxiv_2610_23217
