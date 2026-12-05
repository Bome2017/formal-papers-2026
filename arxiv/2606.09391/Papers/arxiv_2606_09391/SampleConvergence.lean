module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristos Tyralis, Georgia Papacharalampous,
   "Kling-Gupta linear regression", arXiv:2606.09391, https://arxiv.org/abs/2606.09391. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09391.KlingGuptaLoss
public import Papers.arxiv_2606_09391.LinearModelOLS
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Probability.StrongLaw
import TauCeti.Topology.Instances.Matrix

/-!
# Population Moment Functionals, Strong-Law Sample Convergence, and OLS Asymptotics

Population moment functionals, finite-prefix sample design builders, strong-law almost-sure
convergence of empirical moments and OLS estimators, and the Gaussian population illustration for
Kling--Gupta linear regression (`arXiv:2606.09391`).

All population functionals build directly on `MeasureTheory.integral`,
`ProbabilityTheory.variance`, `ProbabilityTheory.covariance`, and
`ProbabilityTheory.gaussianReal`, and all finite-sample estimators come from
`Papers.arxiv_2606_09391.LinearModelOLS` and `PaperLib.Statistics.LinearModel.SimpleOLS`,
proved strictly under standard Lean axioms.

## Main declarations

- `popMeanVec`, `popCovMatrix`, `popCrossCovVec`, `popCorr`, `popCorrVec`: componentwise
  expectation vector, variance--covariance matrix (with symmetry, integral/raw-moment identities,
  quadratic-form variance identity, and positive semidefiniteness), predictor--response
  cross-covariance vector, scalar Pearson correlation, and predictor--response correlation vector.
- `sampleDesign`, `sampleVec`, `ae_tendsto_sampleMean_vec`, `ae_tendsto_raw_second_moment_y`,
  `ae_tendsto_sampleVariance_vec`, `ae_tendsto_sampleStdDev_vec`, `ae_tendsto_colSampleMean`,
  `ae_tendsto_raw_cross_moment`, `ae_tendsto_raw_gram_matrix`, `ae_tendsto_sampleCovMatrix`,
  `ae_tendsto_sampleCrossCovVec`, `ae_tendsto_sampleCovariance_vec`,
  `ae_tendsto_empiricalCorrelation_vec`, `ae_eventually_fullRank_of_posDef`,
  `ae_eventually_posDef_sampleCovMatrix`: almost-sure convergence of finite-prefix sample moments
  under pairwise i.i.d. square-integrable observations and eventual full column rank when
  `popCovMatrix` is positive definite.
- `popOlsSlopeVec`, `popOlsInterceptVal`, `popOlsStdDev`, `popOlsCorr`, `popOlsCorrZero`,
  `popOlsStdDev_sq`, `popOlsStdDev_sq_eq_quadForm`, `popOlsStdDev_pos_iff`,
  `popOlsCorrZero_eq_div`, `popOlsStdDev_le_sqrt_variance`, `popOlsCorrZero_nonneg`,
  `popOlsCorrZero_le_one`, `ae_tendsto_olsSlopeVec`, `ae_tendsto_olsInterceptVal`,
  `ae_tendsto_olsStdDev`, `ae_tendsto_olsCorr`, `ae_tendsto_olsCorrZero`, `ae_tendsto_olsSlope`,
  `ae_tendsto_olsIntercept`: population multiple- and single-predictor OLS functionals and
  almost-sure convergence in both zero and nonzero cross-covariance regimes.
- `gaussianPDFReal_eq_normal_pdf`, `section313_gaussian_model_moments`: standard-deviation
  parametrization bridge for `gaussianPDFReal` and exact population moments for the Gaussian
  linear-regression benchmark.

## Source correspondence

From `main.tex` (`arXiv:2606.09391`):

- Appendix A: `eq:component_wise_mean` (`popMeanVec`),
  `eq:variance_covariance_matrix` (`popCovMatrix`, `popCovMatrix_isSymm`,
  `popCovMatrix_apply_eq_integral`, `popCovMatrix_apply_eq_sub`, `popCovMatrix_posSemidef`),
  `eq:covariances_vector` (`popCrossCovVec`, `popCrossCovVec_apply_eq_sub`), scalar and vector
  correlations (`popCorr`, `popCorr_eq_div_sqrt_mul_sqrt`, `popCorrVec`),
  `eq:sample_mean_convergence` (`ae_tendsto_sampleMean_vec`),
  `eq:sample_standard_deviation_convergence` (`ae_tendsto_sampleVariance_vec`,
  `ae_tendsto_sampleStdDev_vec`), `eq:sample_Pearson_correlation_convergence`
  (`ae_tendsto_sampleCovariance_vec`, `ae_tendsto_empiricalCorrelation_vec`),
  `eq:matrix_sample_mean_convergence` (`ae_tendsto_colSampleMean`),
  `eq:sample_covariance_matrix_convergence` (`ae_tendsto_sampleCovMatrix`),
  `eq:sample_cross_covariance_vector_convergence` (`ae_tendsto_sampleCrossCovVec`), and
  `eq:normal_pdf` (`gaussianPDFReal_eq_normal_pdf`).
- Proof B.4: `eq:lim_y2` (`ae_tendsto_raw_second_moment_y`), `eq:lim_yX`
  (`ae_tendsto_raw_cross_moment`), `eq:lim_XTX` (`ae_tendsto_raw_gram_matrix`), `eq:lim_y1`
  (`ae_tendsto_sampleMean_vec`), and `eq:lim_means` (`ae_tendsto_colSampleMean`).
- Section 3.2: `eq:sigma_OLS_asymptotic` (`popOlsStdDev`,
  `ae_tendsto_olsStdDev`), `eq:rho_OLS_asymptotic` (`popOlsCorr`, `ae_tendsto_olsCorr`),
  `eq:rho_OLS_0_asymptotic` (`popOlsCorrZero`, `ae_tendsto_olsCorrZero`),
  `eq:OLS_asymptotic_coefficient_estimate` (`popOlsSlopeVec`, `ae_tendsto_olsSlopeVec`),
  `eq:OLS_asymptotic_intercept_estimate` (`popOlsInterceptVal`, `ae_tendsto_olsInterceptVal`), and
  single-predictor OLS limits (`ae_tendsto_olsSlope`, `ae_tendsto_olsIntercept`).
- Section 3.1.3:
  `section313_gaussian_model_moments`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_09391

open MeasureTheory ProbabilityTheory
open scoped Matrix Topology

/-! ### Population Functionals on Canonical `ProbabilityTheory` Carriers -/

section PopulationFunctionals

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Type*}

/-- Componentwise expectation vector of a random vector `X : Ω → κ → ℝ` under measure `P`. -/
noncomputable def popMeanVec (X : Ω → κ → ℝ) (P : Measure Ω) : κ → ℝ :=
  fun j ↦ ∫ ω, X ω j ∂P

lemma popMeanVec_def (X : Ω → κ → ℝ) (P : Measure Ω) :
    popMeanVec X P = fun j ↦ ∫ ω, X ω j ∂P := by rfl

@[simp, grind =]
lemma popMeanVec_apply (X : Ω → κ → ℝ) (P : Measure Ω) (j : κ) :
    popMeanVec X P j = ∫ ω, X ω j ∂P := by rfl

/-- Variance--covariance matrix of a random vector `X : Ω → κ → ℝ` under measure `P`, with
`(j, l)` entry equal to `cov[fun ω ↦ X ω j, fun ω ↦ X ω l; P]`. -/
noncomputable def popCovMatrix (X : Ω → κ → ℝ) (P : Measure Ω) : Matrix κ κ ℝ :=
  Matrix.of fun j l ↦ cov[fun ω ↦ X ω j, fun ω ↦ X ω l; P]

lemma popCovMatrix_def (X : Ω → κ → ℝ) (P : Measure Ω) :
    popCovMatrix X P = Matrix.of fun j l ↦ cov[fun ω ↦ X ω j, fun ω ↦ X ω l; P] := by rfl

@[simp, grind =]
lemma popCovMatrix_apply (X : Ω → κ → ℝ) (P : Measure Ω) (j l : κ) :
    popCovMatrix X P j l = cov[fun ω ↦ X ω j, fun ω ↦ X ω l; P] := by rfl

/-- The population variance--covariance matrix is symmetric. -/
@[simp, grind =]
theorem popCovMatrix_transpose (X : Ω → κ → ℝ) (P : Measure Ω) :
    (popCovMatrix X P)ᵀ = popCovMatrix X P := by
  ext j l
  rw [Matrix.transpose_apply, popCovMatrix_apply, popCovMatrix_apply, covariance_comm]

/-- Symmetry predicate `(popCovMatrix X P).IsSymm`. -/
theorem popCovMatrix_isSymm (X : Ω → κ → ℝ) (P : Measure Ω) :
    (popCovMatrix X P).IsSymm :=
  popCovMatrix_transpose X P

/-- Integral representation of entry `(j, l)` of `popCovMatrix X P`. -/
theorem popCovMatrix_apply_eq_integral (X : Ω → κ → ℝ) (P : Measure Ω) (j l : κ) :
    popCovMatrix X P j l =
      ∫ ω, (X ω j - ∫ ω', X ω' j ∂P) * (X ω l - ∫ ω', X ω' l ∂P) ∂P := by
  rw [popCovMatrix_apply, covariance]

/-- Raw-moment expansion of entry `(j, l)` of `popCovMatrix X P` under a probability measure and
square-integrable coordinates. -/
theorem popCovMatrix_apply_eq_sub {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → κ → ℝ}
    {j l : κ} (hj : MemLp (fun ω ↦ X ω j) 2 P) (hl : MemLp (fun ω ↦ X ω l) 2 P) :
    popCovMatrix X P j l =
      (∫ ω, X ω j * X ω l ∂P) - popMeanVec X P j * popMeanVec X P l := by
  rw [popCovMatrix_apply, covariance_eq_sub hj hl, popMeanVec_apply, popMeanVec_apply]
  rfl

/-- Diagonal entry `(j, j)` of `popCovMatrix X P` equals `Var[fun ω ↦ X ω j; P]` for an
a.e.-measurable coordinate `X · j`. -/
theorem popCovMatrix_diag {P : Measure Ω} {X : Ω → κ → ℝ} {j : κ}
    (hj : AEMeasurable (fun ω ↦ X ω j) P) :
    popCovMatrix X P j j = Var[fun ω ↦ X ω j; P] := by
  rw [popCovMatrix_apply, covariance_self hj]

/-- Quadratic-form variance identity `v ⬝ᵥ (popCovMatrix X P *ᵥ v) = Var[ω ↦ ∑ j, v j * X ω j; P]`
for square-integrable coordinates under a finite measure. -/
theorem popCovMatrix_quadForm [Fintype κ] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → κ → ℝ}
    (hX : ∀ j, MemLp (fun ω ↦ X ω j) 2 P) (v : κ → ℝ) :
    v ⬝ᵥ (popCovMatrix X P *ᵥ v) = Var[fun ω ↦ ∑ j : κ, v j * X ω j; P] := by
  rw [variance_fun_sum fun j ↦ (hX j).const_mul (v j), dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [popCovMatrix_apply, covariance_const_mul_left, covariance_const_mul_right]
  ring

/-- The population variance--covariance matrix is positive semidefinite for square-integrable
coordinates under a probability measure. -/
theorem popCovMatrix_posSemidef [Finite κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → κ → ℝ} (hX : ∀ j, MemLp (fun ω ↦ X ω j) 2 P) :
    (popCovMatrix X P).PosSemidef := by
  have : Fintype κ := Fintype.ofFinite κ
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact popCovMatrix_transpose X P
  · rw [star_trivial, popCovMatrix_quadForm hX v]
    exact variance_nonneg _ P

/-- Population cross-covariance vector between coordinates of `X : Ω → κ → ℝ` and scalar response
`Y : Ω → ℝ` under measure `P`. -/
noncomputable def popCrossCovVec (X : Ω → κ → ℝ) (Y : Ω → ℝ) (P : Measure Ω) : κ → ℝ :=
  fun j ↦ cov[fun ω ↦ X ω j, Y; P]

lemma popCrossCovVec_def (X : Ω → κ → ℝ) (Y : Ω → ℝ) (P : Measure Ω) :
    popCrossCovVec X Y P = fun j ↦ cov[fun ω ↦ X ω j, Y; P] := by rfl

@[simp, grind =]
lemma popCrossCovVec_apply (X : Ω → κ → ℝ) (Y : Ω → ℝ) (P : Measure Ω) (j : κ) :
    popCrossCovVec X Y P j = cov[fun ω ↦ X ω j, Y; P] := by rfl

/-- Raw-moment expansion of coordinate `j` of `popCrossCovVec X Y P`. -/
theorem popCrossCovVec_apply_eq_sub {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → κ → ℝ}
    {Y : Ω → ℝ} {j : κ} (hj : MemLp (fun ω ↦ X ω j) 2 P) (hY : MemLp Y 2 P) :
    popCrossCovVec X Y P j =
      (∫ ω, X ω j * Y ω ∂P) - popMeanVec X P j * ∫ ω, Y ω ∂P := by
  rw [popCrossCovVec_apply, covariance_eq_sub hj hY, popMeanVec_apply]
  rfl

/-- Population Pearson correlation between scalar random variables `X` and `Y` under `P`. -/
noncomputable def popCorr (X Y : Ω → ℝ) (P : Measure Ω) : ℝ :=
  cov[X, Y; P] / √(Var[X; P] * Var[Y; P])

lemma popCorr_def (X Y : Ω → ℝ) (P : Measure Ω) :
    popCorr X Y P = cov[X, Y; P] / √(Var[X; P] * Var[Y; P]) := by rfl

/-- Factored standard-deviation form of `popCorr`. -/
theorem popCorr_eq_div_sqrt_mul_sqrt (X Y : Ω → ℝ) (P : Measure Ω) :
    popCorr X Y P = cov[X, Y; P] / (√(Var[X; P]) * √(Var[Y; P])) := by
  rw [popCorr_def, Real.sqrt_mul (variance_nonneg X P)]

/-- Symmetry of population Pearson correlation `popCorr X Y P = popCorr Y X P`. -/
theorem popCorr_comm (X Y : Ω → ℝ) (P : Measure Ω) :
    popCorr X Y P = popCorr Y X P := by
  rw [popCorr_def, popCorr_def, covariance_comm, mul_comm]

/-- Componentwise population Pearson correlation vector between coordinates of `X : Ω → κ → ℝ`
and scalar response `Y : Ω → ℝ` under measure `P`. -/
noncomputable def popCorrVec (X : Ω → κ → ℝ) (Y : Ω → ℝ) (P : Measure Ω) : κ → ℝ :=
  fun j ↦ popCorr (fun ω ↦ X ω j) Y P

lemma popCorrVec_def (X : Ω → κ → ℝ) (Y : Ω → ℝ) (P : Measure Ω) :
    popCorrVec X Y P = fun j ↦ popCorr (fun ω ↦ X ω j) Y P := by rfl

@[simp, grind =]
lemma popCorrVec_apply (X : Ω → κ → ℝ) (Y : Ω → ℝ) (P : Measure Ω) (j : κ) :
    popCorrVec X Y P j = popCorr (fun ω ↦ X ω j) Y P := by rfl

end PopulationFunctionals

/-! ### Sample Prefix Builders and Strong-Law Convergence -/

section SamplePrefixes

variable {Ω κ : Type*}

/-- Finite-prefix `n × κ` predictor design matrix extracted from `X : ℕ → Ω → κ → ℝ`. -/
def sampleDesign (X : ℕ → Ω → κ → ℝ) (n : ℕ) (ω : Ω) : Matrix (Fin n) κ ℝ :=
  Matrix.of fun i j ↦ X i ω j

lemma sampleDesign_def (X : ℕ → Ω → κ → ℝ) (n : ℕ) (ω : Ω) :
    sampleDesign X n ω = Matrix.of fun (i : Fin n) j ↦ X i ω j := by rfl

@[simp, grind =]
lemma sampleDesign_apply (X : ℕ → Ω → κ → ℝ) (n : ℕ) (ω : Ω) (i : Fin n) (j : κ) :
    sampleDesign X n ω i j = X i ω j := by rfl

/-- Finite-prefix `n`-vector extracted from a real-valued sequence `Y : ℕ → Ω → ℝ`. -/
def sampleVec (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : Fin n → ℝ :=
  fun i ↦ Y i ω

lemma sampleVec_def (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    sampleVec Y n ω = fun (i : Fin n) ↦ Y i ω := by rfl

@[simp, grind =]
lemma sampleVec_apply (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (i : Fin n) :
    sampleVec Y n ω i = Y i ω := by rfl

end SamplePrefixes

section SampleConvergence

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Type*}

private lemma pairwise_indep_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} {X : ℕ → Ω → α} {Y : ℕ → Ω → β}
    (h : Pairwise fun i j ↦ IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) P) :
    Pairwise fun i j ↦ IndepFun (X i) (X j) P :=
  fun _ _ hij ↦ (h hij).comp measurable_fst measurable_fst

private lemma pairwise_indep_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} {X : ℕ → Ω → α} {Y : ℕ → Ω → β}
    (h : Pairwise fun i j ↦ IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) P) :
    Pairwise fun i j ↦ IndepFun (Y i) (Y j) P :=
  fun _ _ hij ↦ (h hij).comp measurable_snd measurable_snd

private lemma ident_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} {X : ℕ → Ω → α} {Y : ℕ → Ω → β}
    (h : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P) (i : ℕ) :
    IdentDistrib (X i) (X 0) P P :=
  (h i).comp measurable_fst

private lemma ident_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} {X : ℕ → Ω → α} {Y : ℕ → Ω → β}
    (h : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P) (i : ℕ) :
    IdentDistrib (Y i) (Y 0) P P :=
  (h i).comp measurable_snd

private lemma tendsto_matrix_of_entries {α : Type*} {l : Filter α}
    {A : α → Matrix κ κ ℝ} {B : Matrix κ κ ℝ}
    (h : ∀ j l', Filter.Tendsto (fun n ↦ A n j l') l (nhds (B j l'))) :
    Filter.Tendsto A l (nhds B) :=
  tendsto_pi_nhds.mpr fun j ↦ tendsto_pi_nhds.mpr (h j)

private lemma ae_tendsto_iid_comp_avg {α : Type*} [MeasurableSpace α]
    {P : Measure Ω} {Z : ℕ → Ω → α}
    (hindep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) P)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    {g : α → ℝ} (hg : Measurable g) (hint : Integrable (fun ω ↦ g (Z 0 ω)) P) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n : ℕ ↦ (∑ i : Fin n, g (Z i ω)) / (n : ℝ))
      Filter.atTop (nhds (∫ ω, g (Z 0 ω) ∂P)) := by
  have hindep' : Pairwise fun i j ↦ IndepFun (fun ω ↦ g (Z i ω)) (fun ω ↦ g (Z j ω)) P :=
    fun _ _ hij ↦ (hindep hij).comp hg hg
  have hident' : ∀ i, IdentDistrib (fun ω ↦ g (Z i ω)) (fun ω ↦ g (Z 0 ω)) P P :=
    fun i ↦ (hident i).comp hg
  filter_upwards [strong_law_ae_real (fun i ω ↦ g (Z i ω)) hint hindep' hident'] with ω hω
  exact hω.congr fun n ↦ by rw [Fin.sum_univ_eq_sum_range (fun i ↦ g (Z i ω)) n]

private lemma sampleCovariance_eq_avg_mul_sub {ι : Type*} [Fintype ι] [Nonempty ι]
    (u v : ι → ℝ) :
    sampleCovariance u v =
      (∑ i : ι, u i * v i) / (Fintype.card ι : ℝ) - sampleMean u * sampleMean v := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hu : ∑ i : ι, u i = (Fintype.card ι : ℝ) * sampleMean u := by
    rw [sampleMean_apply, mul_div_cancel₀ _ hn]
  have hv : ∑ i : ι, v i = (Fintype.card ι : ℝ) * sampleMean v := by
    rw [sampleMean_apply, mul_div_cancel₀ _ hn]
  rw [sampleCovariance_def]
  have hexp : ∑ i : ι, (u i - sampleMean u) * (v i - sampleMean v) =
      (∑ i : ι, u i * v i) - sampleMean u * (∑ i : ι, v i) -
        sampleMean v * (∑ i : ι, u i) + (Fintype.card ι : ℝ) * (sampleMean u * sampleMean v) := by
    have hpt : ∀ i : ι, (u i - sampleMean u) * (v i - sampleMean v) =
        u i * v i - sampleMean u * v i - sampleMean v * u i +
          sampleMean u * sampleMean v := fun _ ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hexp, hu, hv]
  field_simp [hn]
  ring

/-- Almost-sure convergence of the prefix sample mean `sampleMean (sampleVec Y n ω)` to
`∫ ω, Y 0 ω ∂P`. -/
theorem ae_tendsto_sampleMean_vec {P : Measure Ω} {Y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (Y i) (Y j) P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hint : Integrable (Y 0) P) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n ↦ sampleMean (sampleVec Y n ω)) Filter.atTop
      (nhds (∫ ω, Y 0 ω ∂P)) :=
  ae_tendsto_sampleMean_of_iid hindep hident hint

/-- Almost-sure convergence of the empirical raw second moment `n⁻¹ ∑_{i < n} Y_i²` to
`Var[Y 0; P] + (∫ ω, Y 0 ω ∂P) ^ 2`. -/
theorem ae_tendsto_raw_second_moment_y {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (Y i) (Y j) P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hY2 : MemLp (Y 0) 2 P) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n : ℕ ↦ (∑ i : Fin n, Y i ω ^ 2) / (n : ℝ)) Filter.atTop
      (nhds (Var[Y 0; P] + (∫ ω, Y 0 ω ∂P) ^ 2)) := by
  have hlim : ∫ ω, Y 0 ω ^ 2 ∂P = Var[Y 0; P] + (∫ ω, Y 0 ω ∂P) ^ 2 := by
    have hv := variance_eq_sub hY2
    change Var[Y 0; P] = (∫ ω, Y 0 ω ^ 2 ∂P) - (∫ ω, Y 0 ω ∂P) ^ 2 at hv
    linarith
  rw [← hlim]
  exact ae_tendsto_iid_comp_avg hindep hident (g := fun x : ℝ ↦ x ^ 2)
    (measurable_id.pow_const 2) hY2.integrable_sq

/-- Almost-sure convergence of `sampleVariance (sampleVec Y n ω)` to `Var[Y 0; P]`. -/
theorem ae_tendsto_sampleVariance_vec {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (Y i) (Y j) P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hY2 : MemLp (Y 0) 2 P) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n ↦ sampleVariance (sampleVec Y n ω)) Filter.atTop
      (nhds Var[Y 0; P]) := by
  have h1 := ae_tendsto_sampleMean_vec hindep hident (hY2.integrable one_le_two)
  have h2 := ae_tendsto_raw_second_moment_y hindep hident hY2
  filter_upwards [h1, h2] with ω hμ hsq
  have hsub := hsq.sub (hμ.pow 2)
  have heq : Var[Y 0; P] + (∫ ω, Y 0 ω ∂P) ^ 2 - (∫ ω, Y 0 ω ∂P) ^ 2 = Var[Y 0; P] := by ring
  rw [heq] at hsub
  refine hsub.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hpyth := sum_sq_eq_card_mul_sampleMean_sq_add_sampleVariance (sampleVec Y n ω)
  simp only [Fintype.card_fin, sampleVec_apply] at hpyth
  rw [hpyth, mul_div_cancel_left₀ _ hnpos.ne']
  ring

/-- Almost-sure convergence of `sampleStdDev (sampleVec Y n ω)` to `√Var[Y 0; P]`. -/
theorem ae_tendsto_sampleStdDev_vec {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (Y i) (Y j) P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hY2 : MemLp (Y 0) 2 P) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n ↦ sampleStdDev (sampleVec Y n ω)) Filter.atTop
      (nhds √Var[Y 0; P]) := by
  filter_upwards [ae_tendsto_sampleVariance_vec hindep hident hY2] with ω hω
  exact ((Real.continuous_sqrt.tendsto Var[Y 0; P]).comp hω).congr fun n ↦ by
    rw [Function.comp_apply, sampleStdDev_def]

/-- Almost-sure convergence of the column sample-mean vector `colSampleMean (sampleDesign X n ω)`
to `popMeanVec (X 0) P`. -/
theorem ae_tendsto_colSampleMean [Finite κ] {P : Measure Ω} {X : ℕ → Ω → κ → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hint : ∀ j, Integrable (fun ω ↦ X 0 ω j) P) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n ↦ colSampleMean (sampleDesign X n ω)) Filter.atTop
      (nhds (popMeanVec (X 0) P)) := by
  have hcoord : ∀ j : κ, ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n ↦ colSampleMean (sampleDesign X n ω) j) Filter.atTop
      (nhds (popMeanVec (X 0) P j)) := fun j ↦ by
    have hindep_j : Pairwise fun i l ↦ IndepFun (fun ω ↦ X i ω j) (fun ω ↦ X l ω j) P :=
      fun _ _ hil ↦ (hindep hil).comp (measurable_pi_apply j) (measurable_pi_apply j)
    have hident_j : ∀ i, IdentDistrib (fun ω ↦ X i ω j) (fun ω ↦ X 0 ω j) P P :=
      fun i ↦ (hident i).comp (measurable_pi_apply j)
    filter_upwards [ae_tendsto_sampleMean_vec hindep_j hident_j (hint j)] with ω hω
    rw [popMeanVec_apply]
    exact hω.congr fun n ↦ by rw [colSampleMean_apply]; rfl
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω
  exact tendsto_pi_nhds.mpr hω

/-- Almost-sure convergence of the empirical raw cross-moment `n⁻¹ ∑_{i < n} Y_i X_{i,j}` to
`popCrossCovVec (X 0) (Y 0) P j + (∫ ω, Y 0 ω ∂P) * popMeanVec (X 0) P j`. -/
theorem ae_tendsto_raw_cross_moment {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → κ → ℝ} {Y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ X 0 ω j) 2 P) (hY2 : MemLp (Y 0) 2 P) (j : κ) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n : ℕ ↦ (∑ i : Fin n, Y i ω * X i ω j) / (n : ℝ)) Filter.atTop
      (nhds (popCrossCovVec (X 0) (Y 0) P j + (∫ ω, Y 0 ω ∂P) * popMeanVec (X 0) P j)) := by
  have hg : Measurable fun p : (κ → ℝ) × ℝ ↦ p.2 * p.1 j :=
    measurable_snd.mul ((measurable_pi_apply j).comp measurable_fst)
  have hlim : ∫ ω, Y 0 ω * X 0 ω j ∂P =
      popCrossCovVec (X 0) (Y 0) P j + (∫ ω, Y 0 ω ∂P) * popMeanVec (X 0) P j := by
    have hcomm : ∫ ω, Y 0 ω * X 0 ω j ∂P = ∫ ω, X 0 ω j * Y 0 ω ∂P :=
      integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
    rw [hcomm, popCrossCovVec_apply_eq_sub (hX2 j) hY2]
    ring
  rw [← hlim]
  exact ae_tendsto_iid_comp_avg hindep hident hg (hY2.integrable_mul (hX2 j))

/-- Almost-sure convergence of the normalized raw Gram matrix `n⁻¹ (X_nᵀ X_n)` to
`popCovMatrix (X 0) P + Matrix.of fun j l ↦ popMeanVec (X 0) P j * popMeanVec (X 0) P l`. -/
theorem ae_tendsto_raw_gram_matrix [Finite κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → κ → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ X 0 ω j) 2 P) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ • ((sampleDesign X n ω)ᵀ * sampleDesign X n ω)) Filter.atTop
      (nhds (popCovMatrix (X 0) P +
        Matrix.of fun j l ↦ popMeanVec (X 0) P j * popMeanVec (X 0) P l)) := by
  have hentry : ∀ j l : κ, ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n : ℕ ↦ ((n : ℝ)⁻¹ • ((sampleDesign X n ω)ᵀ * sampleDesign X n ω)) j l)
      Filter.atTop
      (nhds (popCovMatrix (X 0) P j l + popMeanVec (X 0) P j * popMeanVec (X 0) P l)) := by
    intro j l
    have hg : Measurable fun x : κ → ℝ ↦ x j * x l :=
      (measurable_pi_apply j).mul (measurable_pi_apply l)
    have hlim : ∫ ω, X 0 ω j * X 0 ω l ∂P =
        popCovMatrix (X 0) P j l + popMeanVec (X 0) P j * popMeanVec (X 0) P l := by
      rw [popCovMatrix_apply_eq_sub (hX2 j) (hX2 l)]
      ring
    rw [← hlim]
    filter_upwards [ae_tendsto_iid_comp_avg hindep hident hg ((hX2 j).integrable_mul (hX2 l))]
      with ω hω
    exact hω.congr fun n ↦ by
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
        sampleDesign_apply, div_eq_inv_mul]
  filter_upwards [ae_all_iff.mpr fun j ↦ ae_all_iff.mpr (hentry j)] with ω hω
  exact tendsto_matrix_of_entries fun j l ↦ by
    simpa only [Matrix.add_apply, Matrix.of_apply] using hω j l

/-- Almost-sure convergence of the sample covariance matrix `sampleCovMatrix (sampleDesign X n ω)`
to `popCovMatrix (X 0) P`. -/
theorem ae_tendsto_sampleCovMatrix [Finite κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → κ → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ X 0 ω j) 2 P) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n ↦ sampleCovMatrix (sampleDesign X n ω)) Filter.atTop
      (nhds (popCovMatrix (X 0) P)) := by
  have hgram := ae_tendsto_raw_gram_matrix hindep hident hX2
  have hmean := ae_tendsto_colSampleMean hindep hident fun j ↦ (hX2 j).integrable one_le_two
  filter_upwards [hgram, hmean] with ω hG hμ
  refine tendsto_matrix_of_entries fun j l ↦ ?_
  have hGjl : Filter.Tendsto
      (fun n : ℕ ↦ ((n : ℝ)⁻¹ • ((sampleDesign X n ω)ᵀ * sampleDesign X n ω)) j l) Filter.atTop
      (nhds (popCovMatrix (X 0) P j l + popMeanVec (X 0) P j * popMeanVec (X 0) P l)) := by
    have h1 := ((continuous_id.matrix_elem j l).tendsto _).comp hG
    simp only [id_eq, Matrix.add_apply, Matrix.of_apply] at h1
    exact h1
  have hsub := hGjl.sub (((tendsto_pi_nhds.mp hμ) j).mul ((tendsto_pi_nhds.mp hμ) l))
  have heq : popCovMatrix (X 0) P j l + popMeanVec (X 0) P j * popMeanVec (X 0) P l -
      popMeanVec (X 0) P j * popMeanVec (X 0) P l = popCovMatrix (X 0) P j l := by ring
  rw [heq] at hsub
  refine hsub.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (by omega))
  rw [sampleCovMatrix_apply_eq_sampleCovariance, sampleCovariance_eq_avg_mul_sub]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    sampleDesign_apply, colSampleMean_apply, Fintype.card_fin, div_eq_inv_mul]

/-- Almost-sure convergence of the sample cross-covariance vector
`sampleCrossCovVec (sampleDesign X n ω) (sampleVec Y n ω)` to `popCrossCovVec (X 0) (Y 0) P`. -/
theorem ae_tendsto_sampleCrossCovVec [Finite κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → κ → ℝ} {Y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ X 0 ω j) 2 P) (hY2 : MemLp (Y 0) 2 P) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n ↦ sampleCrossCovVec (sampleDesign X n ω) (sampleVec Y n ω)) Filter.atTop
      (nhds (popCrossCovVec (X 0) (Y 0) P)) := by
  have hmeanX := ae_tendsto_colSampleMean (pairwise_indep_fst hindep) (ident_fst hident)
    fun j ↦ (hX2 j).integrable one_le_two
  have hmeanY := ae_tendsto_sampleMean_vec (pairwise_indep_snd hindep) (ident_snd hident)
    (hY2.integrable one_le_two)
  have hcross := ae_all_iff.mpr fun j ↦ ae_tendsto_raw_cross_moment hindep hident hX2 hY2 j
  filter_upwards [hmeanX, hmeanY, hcross] with ω hμX hμY hc
  refine tendsto_pi_nhds.mpr fun j ↦ ?_
  have hsub := (hc j).sub (hμY.mul ((tendsto_pi_nhds.mp hμX) j))
  have heq : popCrossCovVec (X 0) (Y 0) P j + (∫ ω, Y 0 ω ∂P) * popMeanVec (X 0) P j -
      (∫ ω, Y 0 ω ∂P) * popMeanVec (X 0) P j = popCrossCovVec (X 0) (Y 0) P j := by ring
  rw [heq] at hsub
  refine hsub.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (by omega))
  rw [sampleCrossCovVec_apply_eq_sampleCovariance, sampleCovariance_eq_avg_mul_sub]
  simp only [sampleDesign_apply, sampleVec_apply, colSampleMean_apply, Fintype.card_fin]
  have hsum : (∑ i : Fin n, Y i ω * X i ω j) = ∑ i : Fin n, X i ω j * Y i ω :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hsum]
  ring

/-- Almost-sure convergence of scalar `sampleCovariance (sampleVec x n ω) (sampleVec y n ω)` to
`cov[x 0, y 0; P]`. -/
theorem ae_tendsto_sampleCovariance_vec {P : Measure Ω} [IsProbabilityMeasure P]
    {x y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (x i ω, y i ω)) (fun ω ↦ (x j ω, y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (x i ω, y i ω)) (fun ω ↦ (x 0 ω, y 0 ω)) P P)
    (hx2 : MemLp (x 0) 2 P) (hy2 : MemLp (y 0) 2 P) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n ↦ sampleCovariance (sampleVec x n ω) (sampleVec y n ω))
      Filter.atTop (nhds cov[x 0, y 0; P]) := by
  have hμx := ae_tendsto_sampleMean_vec (pairwise_indep_fst hindep) (ident_fst hident)
    (hx2.integrable one_le_two)
  have hμy := ae_tendsto_sampleMean_vec (pairwise_indep_snd hindep) (ident_snd hident)
    (hy2.integrable one_le_two)
  have hxy := ae_tendsto_iid_comp_avg hindep hident (g := fun p : ℝ × ℝ ↦ p.1 * p.2)
    (measurable_fst.mul measurable_snd) (hx2.integrable_mul hy2)
  filter_upwards [hμx, hμy, hxy] with ω h1 h2 h3
  have hsub := h3.sub (h1.mul h2)
  have hlim : (∫ ω, x 0 ω * y 0 ω ∂P) - (∫ ω, x 0 ω ∂P) * (∫ ω, y 0 ω ∂P) =
      cov[x 0, y 0; P] := (covariance_eq_sub hx2 hy2).symm
  rw [hlim] at hsub
  refine hsub.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (by omega))
  rw [sampleCovariance_eq_avg_mul_sub]
  simp only [sampleVec_apply, Fintype.card_fin]

/-- Almost-sure convergence of `empiricalCorrelation (sampleVec x n ω) (sampleVec y n ω)` to
`popCorr (x 0) (y 0) P` when both marginal population variances are strictly positive. -/
theorem ae_tendsto_empiricalCorrelation_vec {P : Measure Ω} [IsProbabilityMeasure P]
    {x y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (x i ω, y i ω)) (fun ω ↦ (x j ω, y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (x i ω, y i ω)) (fun ω ↦ (x 0 ω, y 0 ω)) P P)
    (hx2 : MemLp (x 0) 2 P) (hy2 : MemLp (y 0) 2 P)
    (hxvar : 0 < Var[x 0; P]) (hyvar : 0 < Var[y 0; P]) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n ↦ empiricalCorrelation (sampleVec x n ω) (sampleVec y n ω))
      Filter.atTop (nhds (popCorr (x 0) (y 0) P)) := by
  have hcov := ae_tendsto_sampleCovariance_vec hindep hident hx2 hy2
  have hsdx := ae_tendsto_sampleStdDev_vec (pairwise_indep_fst hindep) (ident_fst hident) hx2
  have hsdy := ae_tendsto_sampleStdDev_vec (pairwise_indep_snd hindep) (ident_snd hident) hy2
  have hden_ne : √Var[x 0; P] * √Var[y 0; P] ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr hxvar).ne' (Real.sqrt_pos.mpr hyvar).ne'
  filter_upwards [hcov, hsdx, hsdy] with ω hc hx hy
  rw [popCorr_eq_div_sqrt_mul_sqrt]
  exact (hc.div (hx.mul hy) hden_ne).congr fun n ↦ by
    rw [Pi.div_apply, empiricalCorrelation_def]

/-- When `popCovMatrix (X 0) P` is positive definite, almost surely for all sufficiently large
sample sizes `n`, `sampleDesign X n ω` has full column rank and excludes the all-ones vector from
its column space. -/
theorem ae_eventually_fullRank_of_posDef [Fintype κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → κ → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ X 0 ω j) 2 P)
    (hCov : (popCovMatrix (X 0) P).PosDef) :
    ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
      Function.Injective (sampleDesign X n ω).mulVec ∧
        (fun _ : Fin n ↦ (1 : ℝ)) ∉ Set.range (sampleDesign X n ω).mulVec := by
  classical
  filter_upwards [ae_tendsto_sampleCovMatrix hindep hident hX2] with ω hS
  have hdet : Filter.Tendsto (fun n ↦ (sampleCovMatrix (sampleDesign X n ω)).det) Filter.atTop
      (nhds (popCovMatrix (X 0) P).det) :=
    ((continuous_id.matrix_det).tendsto (popCovMatrix (X 0) P)).comp hS
  have hdet_pos : ∀ᶠ n in Filter.atTop, 0 < (sampleCovMatrix (sampleDesign X n ω)).det :=
    hdet.eventually (isOpen_Ioi.mem_nhds hCov.det_pos)
  filter_upwards [Filter.eventually_ge_atTop 1, hdet_pos] with n hn hdn
  have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (by omega))
  have hunit : IsUnit (sampleCovMatrix (sampleDesign X n ω)).det :=
    isUnit_iff_ne_zero.mpr hdn.ne'
  have hinj_c : Function.Injective (centerCols (sampleDesign X n ω)).mulVec := by
    intro u v huv
    have hmul : sampleCovMatrix (sampleDesign X n ω) *ᵥ u =
        sampleCovMatrix (sampleDesign X n ω) *ᵥ v := by
      rw [sampleCovMatrix_def, Matrix.smul_mulVec, Matrix.smul_mulVec,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, huv]
    have := congrArg ((sampleCovMatrix (sampleDesign X n ω))⁻¹ *ᵥ ·) hmul
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
      using this
  exact (injective_centerCols_iff (sampleDesign X n ω)).mp ⟨hne, hinj_c⟩

/-- When `popCovMatrix (X 0) P` is positive definite, `sampleCovMatrix (sampleDesign X n ω)` is
almost surely eventually positive definite. -/
theorem ae_eventually_posDef_sampleCovMatrix [Finite κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → κ → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ X 0 ω j) 2 P)
    (hCov : (popCovMatrix (X 0) P).PosDef) :
    ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop, (sampleCovMatrix (sampleDesign X n ω)).PosDef := by
  have : Fintype κ := Fintype.ofFinite κ
  filter_upwards [ae_eventually_fullRank_of_posDef hindep hident hX2 hCov] with ω hω
  filter_upwards [hω] with n ⟨hX, h1⟩
  exact posDef_sampleCovMatrix hX h1

end SampleConvergence

/-! ### Population OLS Functionals and Almost-Sure Convergence -/

section PopulationOLS

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Type*}

/-- Asymptotic multiple-predictor OLS slope vector
$a_{\mathrm{OLS}^*} = (\mathrm{Var}[X])^{-1} \mathrm{Cov}(X, Y)$. -/
noncomputable def popOlsSlopeVec [Fintype κ] [DecidableEq κ]
    (X : Ω → κ → ℝ) (Y : Ω → ℝ) (P : Measure Ω) : κ → ℝ :=
  (popCovMatrix X P)⁻¹ *ᵥ popCrossCovVec X Y P

lemma popOlsSlopeVec_def [Fintype κ] [DecidableEq κ]
    (X : Ω → κ → ℝ) (Y : Ω → ℝ) (P : Measure Ω) :
    popOlsSlopeVec X Y P = (popCovMatrix X P)⁻¹ *ᵥ popCrossCovVec X Y P := by rfl

@[simp, grind =]
lemma popOlsSlopeVec_apply [Fintype κ] [DecidableEq κ]
    (X : Ω → κ → ℝ) (Y : Ω → ℝ) (P : Measure Ω) (j : κ) :
    popOlsSlopeVec X Y P j = ((popCovMatrix X P)⁻¹ *ᵥ popCrossCovVec X Y P) j := by rfl

/-- Asymptotic multiple-predictor OLS intercept
$b_{\mathrm{OLS}^*} = \mathbb{E}[Y] - \mathbb{E}[X]^{\mathsf{T}} a_{\mathrm{OLS}^*}$. -/
noncomputable def popOlsInterceptVal [Fintype κ] [DecidableEq κ]
    (X : Ω → κ → ℝ) (Y : Ω → ℝ) (P : Measure Ω) : ℝ :=
  (∫ ω, Y ω ∂P) - popMeanVec X P ⬝ᵥ popOlsSlopeVec X Y P

lemma popOlsInterceptVal_def [Fintype κ] [DecidableEq κ]
    (X : Ω → κ → ℝ) (Y : Ω → ℝ) (P : Measure Ω) :
    popOlsInterceptVal X Y P = (∫ ω, Y ω ∂P) - popMeanVec X P ⬝ᵥ popOlsSlopeVec X Y P := by rfl

/-- Asymptotic OLS prediction standard deviation
$\sigma_{\mathrm{OLS}^*} = \sqrt{\mathrm{Cov}(X, Y)^{\mathsf{T}} a_{\mathrm{OLS}^*}}$. -/
noncomputable def popOlsStdDev [Fintype κ] [DecidableEq κ]
    (X : Ω → κ → ℝ) (Y : Ω → ℝ) (P : Measure Ω) : ℝ :=
  √(popCrossCovVec X Y P ⬝ᵥ popOlsSlopeVec X Y P)

lemma popOlsStdDev_def [Fintype κ] [DecidableEq κ]
    (X : Ω → κ → ℝ) (Y : Ω → ℝ) (P : Measure Ω) :
    popOlsStdDev X Y P = √(popCrossCovVec X Y P ⬝ᵥ popOlsSlopeVec X Y P) := by rfl

/-- Asymptotic OLS predictive correlation
$\rho_{\mathrm{OLS}^*} = \sigma_{\mathrm{OLS}^*} / \sqrt{\mathrm{Var}[Y]}$. -/
noncomputable def popOlsCorr [Fintype κ] [DecidableEq κ]
    (X : Ω → κ → ℝ) (Y : Ω → ℝ) (P : Measure Ω) : ℝ :=
  popOlsStdDev X Y P / √Var[Y; P]

lemma popOlsCorr_def [Fintype κ] [DecidableEq κ]
    (X : Ω → κ → ℝ) (Y : Ω → ℝ) (P : Measure Ω) :
    popOlsCorr X Y P = popOlsStdDev X Y P / √Var[Y; P] := by rfl

/-- Zero-extended asymptotic OLS predictive correlation $\rho_{\mathrm{OLS}_{(0)}^*}$, equal to
`popOlsCorr X Y P` when `popCrossCovVec X Y P ≠ 0` and `0` otherwise. -/
noncomputable def popOlsCorrZero [Fintype κ] [DecidableEq κ]
    (X : Ω → κ → ℝ) (Y : Ω → ℝ) (P : Measure Ω) : ℝ :=
  if popCrossCovVec X Y P ≠ 0 then popOlsCorr X Y P else 0

lemma popOlsCorrZero_def [Fintype κ] [DecidableEq κ]
    (X : Ω → κ → ℝ) (Y : Ω → ℝ) (P : Measure Ω) :
    popOlsCorrZero X Y P = if popCrossCovVec X Y P ≠ 0 then popOlsCorr X Y P else 0 := by rfl

section PopulationOLSProperties

variable [Fintype κ] [DecidableEq κ]

/-- Population normal equation $\mathrm{Cov}(X, Y) = \mathrm{Var}[X]\, a_{\mathrm{OLS}^*}$ when
`popCovMatrix X P` is positive definite. -/
theorem popCrossCovVec_eq_popCovMatrix_mulVec_popOlsSlopeVec {X : Ω → κ → ℝ} {Y : Ω → ℝ}
    {P : Measure Ω} (hCov : (popCovMatrix X P).PosDef) :
    popCrossCovVec X Y P = popCovMatrix X P *ᵥ popOlsSlopeVec X Y P := by
  have hunit : IsUnit (popCovMatrix X P).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hCov.isUnit
  rw [popOlsSlopeVec_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]

/-- Under positive definiteness of `popCovMatrix X P`, the population OLS slope vanishes if and
only if `popCrossCovVec X Y P = 0`. -/
theorem popOlsSlopeVec_eq_zero_iff {X : Ω → κ → ℝ} {Y : Ω → ℝ} {P : Measure Ω}
    (hCov : (popCovMatrix X P).PosDef) :
    popOlsSlopeVec X Y P = 0 ↔ popCrossCovVec X Y P = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [popOlsSlopeVec_def, h, Matrix.mulVec_zero]⟩
  rw [popCrossCovVec_eq_popCovMatrix_mulVec_popOlsSlopeVec hCov, h, Matrix.mulVec_zero]

/-- Quadratic-form identity
$\mathrm{Cov}(X, Y)^{\mathsf{T}} a_{\mathrm{OLS}^*} =
a_{\mathrm{OLS}^*}^{\mathsf{T}} \mathrm{Var}[X] a_{\mathrm{OLS}^*}$. -/
theorem popCrossCovVec_dotProduct_popOlsSlopeVec_eq {X : Ω → κ → ℝ} {Y : Ω → ℝ}
    {P : Measure Ω} (hCov : (popCovMatrix X P).PosDef) :
    popCrossCovVec X Y P ⬝ᵥ popOlsSlopeVec X Y P =
      popOlsSlopeVec X Y P ⬝ᵥ (popCovMatrix X P *ᵥ popOlsSlopeVec X Y P) := by
  rw [popCrossCovVec_eq_popCovMatrix_mulVec_popOlsSlopeVec hCov, dotProduct_comm]

/-- Squared population OLS standard deviation equals the bilinear form
$\mathrm{Cov}(X, Y)^{\mathsf{T}} a_{\mathrm{OLS}^*}$. -/
theorem popOlsStdDev_sq {X : Ω → κ → ℝ} {Y : Ω → ℝ} {P : Measure Ω}
    (hCov : (popCovMatrix X P).PosDef) :
    popOlsStdDev X Y P ^ 2 = popCrossCovVec X Y P ⬝ᵥ popOlsSlopeVec X Y P := by
  have hnn : 0 ≤ popCrossCovVec X Y P ⬝ᵥ popOlsSlopeVec X Y P := by
    rw [popCrossCovVec_dotProduct_popOlsSlopeVec_eq hCov]
    have hq := hCov.posSemidef.dotProduct_mulVec_nonneg (popOlsSlopeVec X Y P)
    rwa [star_trivial] at hq
  rw [popOlsStdDev_def, Real.sq_sqrt hnn]

/-- Squared population OLS standard deviation equals the quadratic form
$a_{\mathrm{OLS}^*}^{\mathsf{T}} \mathrm{Var}[X] a_{\mathrm{OLS}^*}$. -/
theorem popOlsStdDev_sq_eq_quadForm {X : Ω → κ → ℝ} {Y : Ω → ℝ} {P : Measure Ω}
    (hCov : (popCovMatrix X P).PosDef) :
    popOlsStdDev X Y P ^ 2 =
      popOlsSlopeVec X Y P ⬝ᵥ (popCovMatrix X P *ᵥ popOlsSlopeVec X Y P) := by
  rw [popOlsStdDev_sq hCov, popCrossCovVec_dotProduct_popOlsSlopeVec_eq hCov]

/-- Under positive definiteness of `popCovMatrix X P`, `0 < popOlsStdDev X Y P` holds if and only
if `popCrossCovVec X Y P ≠ 0`. -/
theorem popOlsStdDev_pos_iff {X : Ω → κ → ℝ} {Y : Ω → ℝ} {P : Measure Ω}
    (hCov : (popCovMatrix X P).PosDef) :
    0 < popOlsStdDev X Y P ↔ popCrossCovVec X Y P ≠ 0 := by
  rw [popOlsStdDev_def, Real.sqrt_pos, popCrossCovVec_dotProduct_popOlsSlopeVec_eq hCov,
    ne_eq, ← popOlsSlopeVec_eq_zero_iff hCov]
  refine ⟨fun h ha ↦ ?_, fun ha ↦ by simpa [star_trivial] using hCov.dotProduct_mulVec_pos ha⟩
  rw [ha, zero_dotProduct] at h
  exact lt_irrefl 0 h

/-- Under positive definiteness of `popCovMatrix X P`, `popOlsStdDev X Y P = 0` holds if and only
if `popCrossCovVec X Y P = 0`. -/
theorem popOlsStdDev_eq_zero_iff {X : Ω → κ → ℝ} {Y : Ω → ℝ} {P : Measure Ω}
    (hCov : (popCovMatrix X P).PosDef) :
    popOlsStdDev X Y P = 0 ↔ popCrossCovVec X Y P = 0 := by
  have hnn : 0 ≤ popOlsStdDev X Y P := Real.sqrt_nonneg _
  rw [← not_iff_not, ← ne_eq, ← ne_eq, ← popOlsStdDev_pos_iff hCov]
  exact ⟨fun h ↦ lt_of_le_of_ne hnn (Ne.symm h), ne_of_gt⟩

/-- Unified ratio formula $\rho_{\mathrm{OLS}_{(0)}^*} = \sigma_{\mathrm{OLS}^*} /
\sqrt{\mathrm{Var}[Y]}$ under positive definiteness of `popCovMatrix X P`. -/
theorem popOlsCorrZero_eq_div {X : Ω → κ → ℝ} {Y : Ω → ℝ} {P : Measure Ω}
    (hCov : (popCovMatrix X P).PosDef) :
    popOlsCorrZero X Y P = popOlsStdDev X Y P / √Var[Y; P] := by
  rw [popOlsCorrZero_def]
  split_ifs with hs
  · rw [popOlsCorr_def]
  · push Not at hs
    rw [(popOlsStdDev_eq_zero_iff hCov).mpr hs, zero_div]

/-- Population OLS variance reduction $\sigma_{\mathrm{OLS}^*} \le \sqrt{\mathrm{Var}[Y]}$,
proved via nonnegativity of the residual variance
$\mathrm{Var}[Y - X^{\mathsf{T}} a_{\mathrm{OLS}^*}] \ge 0$. -/
theorem popOlsStdDev_le_sqrt_variance {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → κ → ℝ} {Y : Ω → ℝ}
    (hX2 : ∀ j, MemLp (fun ω ↦ X ω j) 2 P) (hY2 : MemLp Y 2 P)
    (hCov : (popCovMatrix X P).PosDef) :
    popOlsStdDev X Y P ≤ √Var[Y; P] := by
  set a : κ → ℝ := popOlsSlopeVec X Y P
  set L : Ω → ℝ := fun ω ↦ ∑ j : κ, a j * X ω j
  have hL : MemLp L 2 P := by
    change MemLp (fun ω ↦ ∑ j ∈ (Finset.univ : Finset κ), a j * X ω j) 2 P
    induction (Finset.univ : Finset κ) using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      have hfun : (fun ω ↦ ∑ k ∈ insert j s, a k * X ω k) =
          fun ω ↦ a j * X ω j + ∑ k ∈ s, a k * X ω k := by
        ext ω
        exact Finset.sum_insert hj
      rw [hfun]
      exact ((hX2 j).const_mul (a j)).add ih
  have hres_nn : 0 ≤ Var[fun ω ↦ Y ω - L ω; P] := variance_nonneg _ P
  rw [variance_fun_sub hY2 hL] at hres_nn
  have hcov : cov[Y, L; P] = popCrossCovVec X Y P ⬝ᵥ a := by
    rw [covariance_fun_sum_right (fun j ↦ (hX2 j).const_mul (a j)) hY2, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [covariance_const_mul_right, covariance_comm, popCrossCovVec_apply, mul_comm]
  have hvarL : Var[L; P] = popCrossCovVec X Y P ⬝ᵥ a := by
    rw [← popCovMatrix_quadForm hX2 a, ← popCrossCovVec_dotProduct_popOlsSlopeVec_eq hCov]
  rw [hcov, hvarL] at hres_nn
  rw [popOlsStdDev_def]
  exact Real.sqrt_le_sqrt (by linarith)

/-- Nonnegativity $0 \le \rho_{\mathrm{OLS}_{(0)}^*}$ under positive definiteness of
`popCovMatrix X P`. -/
theorem popOlsCorrZero_nonneg {X : Ω → κ → ℝ} {Y : Ω → ℝ} {P : Measure Ω}
    (hCov : (popCovMatrix X P).PosDef) :
    0 ≤ popOlsCorrZero X Y P := by
  rw [popOlsCorrZero_eq_div hCov]
  exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Upper bound $\rho_{\mathrm{OLS}_{(0)}^*} \le 1$ for square-integrable `(X, Y)` with positive
definite `popCovMatrix X P`. -/
theorem popOlsCorrZero_le_one {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → κ → ℝ} {Y : Ω → ℝ}
    (hX2 : ∀ j, MemLp (fun ω ↦ X ω j) 2 P) (hY2 : MemLp Y 2 P)
    (hCov : (popCovMatrix X P).PosDef) :
    popOlsCorrZero X Y P ≤ 1 := by
  rw [popOlsCorrZero_eq_div hCov]
  rcases eq_or_lt_of_le (Real.sqrt_nonneg Var[Y; P]) with h0 | hpos
  · rw [← h0, div_zero]
    exact zero_le_one
  · exact (div_le_one hpos).mpr (popOlsStdDev_le_sqrt_variance hX2 hY2 hCov)

end PopulationOLSProperties

section OLSAsymptotics

variable [Fintype κ] [DecidableEq κ]

/-- Almost-sure convergence of the multiple-predictor OLS slope estimator
`olsSlopeVec (sampleDesign X n ω) (sampleVec Y n ω)` to `popOlsSlopeVec (X 0) (Y 0) P`. -/
theorem ae_tendsto_olsSlopeVec {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → κ → ℝ} {Y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ X 0 ω j) 2 P) (hY2 : MemLp (Y 0) 2 P)
    (hCov : (popCovMatrix (X 0) P).PosDef) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n ↦ olsSlopeVec (sampleDesign X n ω) (sampleVec Y n ω))
      Filter.atTop (nhds (popOlsSlopeVec (X 0) (Y 0) P)) := by
  have hS := ae_tendsto_sampleCovMatrix (pairwise_indep_fst hindep) (ident_fst hident) hX2
  have hs := ae_tendsto_sampleCrossCovVec hindep hident hX2 hY2
  have hinv_cont : ContinuousAt Inv.inv (popCovMatrix (X 0) P) :=
    ContinuousAt.matrix_inv continuousAt_id hCov.det_pos.ne'
  filter_upwards [hS, hs] with ω hSω hsω
  have hSinv := hinv_cont.tendsto.comp hSω
  have hmul := ((continuous_fst.matrix_mulVec continuous_snd).tendsto
    ((popCovMatrix (X 0) P)⁻¹, popCrossCovVec (X 0) (Y 0) P)).comp (hSinv.prodMk_nhds hsω)
  exact hmul.congr fun n ↦ by rw [olsSlopeVec_def]; rfl

/-- Almost-sure convergence of the multiple-predictor OLS intercept estimator
`olsInterceptVal (sampleDesign X n ω) (sampleVec Y n ω)` to `popOlsInterceptVal (X 0) (Y 0) P`. -/
theorem ae_tendsto_olsInterceptVal {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → κ → ℝ} {Y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ X 0 ω j) 2 P) (hY2 : MemLp (Y 0) 2 P)
    (hCov : (popCovMatrix (X 0) P).PosDef) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n ↦ olsInterceptVal (sampleDesign X n ω) (sampleVec Y n ω))
      Filter.atTop (nhds (popOlsInterceptVal (X 0) (Y 0) P)) := by
  have hμY := ae_tendsto_sampleMean_vec (pairwise_indep_snd hindep) (ident_snd hident)
    (hY2.integrable one_le_two)
  have hμX := ae_tendsto_colSampleMean (pairwise_indep_fst hindep) (ident_fst hident)
    fun j ↦ (hX2 j).integrable one_le_two
  have ha := ae_tendsto_olsSlopeVec hindep hident hX2 hY2 hCov
  filter_upwards [hμY, hμX, ha] with ω hYω hXω haω
  have hdot := ((continuous_fst.dotProduct continuous_snd).tendsto
    (popMeanVec (X 0) P, popOlsSlopeVec (X 0) (Y 0) P)).comp (hXω.prodMk_nhds haω)
  rw [popOlsInterceptVal_def]
  exact (hYω.sub hdot).congr fun n ↦ by rw [olsInterceptVal_def]; rfl

/-- Almost-sure convergence of `olsStdDev (sampleDesign X n ω) (sampleVec Y n ω)` to
`popOlsStdDev (X 0) (Y 0) P`. -/
theorem ae_tendsto_olsStdDev {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → κ → ℝ} {Y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ X 0 ω j) 2 P) (hY2 : MemLp (Y 0) 2 P)
    (hCov : (popCovMatrix (X 0) P).PosDef) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n ↦ olsStdDev (sampleDesign X n ω) (sampleVec Y n ω))
      Filter.atTop (nhds (popOlsStdDev (X 0) (Y 0) P)) := by
  have hS := ae_tendsto_sampleCovMatrix (pairwise_indep_fst hindep) (ident_fst hident) hX2
  have ha := ae_tendsto_olsSlopeVec hindep hident hX2 hY2 hCov
  filter_upwards [hS, ha] with ω hSω haω
  have hSa := ((continuous_fst.matrix_mulVec continuous_snd).tendsto
    (popCovMatrix (X 0) P, popOlsSlopeVec (X 0) (Y 0) P)).comp (hSω.prodMk_nhds haω)
  have hquad := ((continuous_fst.dotProduct continuous_snd).tendsto
    (popOlsSlopeVec (X 0) (Y 0) P, popCovMatrix (X 0) P *ᵥ popOlsSlopeVec (X 0) (Y 0) P)).comp
    (haω.prodMk_nhds hSa)
  rw [← popCrossCovVec_dotProduct_popOlsSlopeVec_eq hCov] at hquad
  have hsqrt := (Real.continuous_sqrt.tendsto _).comp hquad
  rw [← popOlsStdDev_def] at hsqrt
  exact hsqrt.congr fun n ↦ by
    rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, olsStdDev_eq_sqrt_quadForm]

/-- Almost-sure convergence of the zero-extended OLS correlation
`olsCorrZero (sampleDesign X n ω) (sampleVec Y n ω)` to `popOlsCorrZero (X 0) (Y 0) P` in both
zero and nonzero cross-covariance regimes. -/
theorem ae_tendsto_olsCorrZero {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → κ → ℝ} {Y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ X 0 ω j) 2 P) (hY2 : MemLp (Y 0) 2 P)
    (hCov : (popCovMatrix (X 0) P).PosDef) (hYvar : 0 < Var[Y 0; P]) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n ↦ olsCorrZero (sampleDesign X n ω) (sampleVec Y n ω))
      Filter.atTop (nhds (popOlsCorrZero (X 0) (Y 0) P)) := by
  have hfull := ae_eventually_fullRank_of_posDef (pairwise_indep_fst hindep) (ident_fst hident)
    hX2 hCov
  have hsd_ols := ae_tendsto_olsStdDev hindep hident hX2 hY2 hCov
  have hsd_y := ae_tendsto_sampleStdDev_vec (pairwise_indep_snd hindep) (ident_snd hident) hY2
  have hden_ne : √Var[Y 0; P] ≠ 0 := (Real.sqrt_pos.mpr hYvar).ne'
  filter_upwards [hfull, hsd_ols, hsd_y] with ω hfullω holsω hyω
  rw [popOlsCorrZero_eq_div hCov]
  refine (holsω.div hyω hden_ne).congr' ?_
  filter_upwards [hfullω] with n ⟨hX, h1⟩
  exact (olsCorrZero_eq_div hX h1 (sampleVec Y n ω)).symm

/-- Almost-sure convergence of `olsCorr (sampleDesign X n ω) (sampleVec Y n ω)` to
`popOlsCorr (X 0) (Y 0) P` when `0 < Var[Y 0; P]` and `popCrossCovVec (X 0) (Y 0) P ≠ 0`. -/
theorem ae_tendsto_olsCorr {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → κ → ℝ} {Y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ X 0 ω j) 2 P) (hY2 : MemLp (Y 0) 2 P)
    (hCov : (popCovMatrix (X 0) P).PosDef) (hYvar : 0 < Var[Y 0; P])
    (hs0 : popCrossCovVec (X 0) (Y 0) P ≠ 0) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n ↦ olsCorr (sampleDesign X n ω) (sampleVec Y n ω))
      Filter.atTop (nhds (popOlsCorr (X 0) (Y 0) P)) := by
  have hcorr0 := ae_tendsto_olsCorrZero hindep hident hX2 hY2 hCov hYvar
  have hcross := ae_tendsto_sampleCrossCovVec hindep hident hX2 hY2
  filter_upwards [hcorr0, hcross] with ω h0ω hcω
  have hev_ne : ∀ᶠ n in Filter.atTop,
      sampleCrossCovVec (sampleDesign X n ω) (sampleVec Y n ω) ≠ 0 :=
    hcω.eventually (isOpen_ne.mem_nhds hs0)
  have hlim : popOlsCorrZero (X 0) (Y 0) P = popOlsCorr (X 0) (Y 0) P := by
    rw [popOlsCorrZero_def, ite_eq_left_iff.mpr fun h ↦ absurd hs0 h]
  rw [hlim] at h0ω
  refine h0ω.congr' ?_
  filter_upwards [hev_ne] with n hne
  rw [olsCorrZero_def, ite_eq_left_iff.mpr fun h ↦ absurd hne h]

end OLSAsymptotics

section SinglePredictorOLSAsymptotics

/-- Almost-sure convergence of the single-predictor OLS slope `olsSlope` to
`(Var[x 0; P])⁻¹ * cov[x 0, y 0; P]`. -/
theorem ae_tendsto_olsSlope {P : Measure Ω} [IsProbabilityMeasure P] {x y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (x i ω, y i ω)) (fun ω ↦ (x j ω, y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (x i ω, y i ω)) (fun ω ↦ (x 0 ω, y 0 ω)) P P)
    (hx2 : MemLp (x 0) 2 P) (hy2 : MemLp (y 0) 2 P) (hxvar : 0 < Var[x 0; P]) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n ↦ olsSlope (sampleVec x n ω) (sampleVec y n ω))
      Filter.atTop (nhds ((Var[x 0; P])⁻¹ * cov[x 0, y 0; P])) := by
  have hvar := ae_tendsto_sampleVariance_vec (pairwise_indep_fst hindep) (ident_fst hident) hx2
  have hcov := ae_tendsto_sampleCovariance_vec hindep hident hx2 hy2
  filter_upwards [hvar, hcov] with ω hv hc
  exact ((hv.inv₀ hxvar.ne').mul hc).congr fun n ↦ by
    rw [olsSlope_def, div_eq_inv_mul]

/-- Almost-sure convergence of the single-predictor OLS intercept `olsIntercept` to
`(∫ ω, y 0 ω ∂P) - (∫ ω, x 0 ω ∂P) * ((Var[x 0; P])⁻¹ * cov[x 0, y 0; P])`. -/
theorem ae_tendsto_olsIntercept {P : Measure Ω} [IsProbabilityMeasure P] {x y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (x i ω, y i ω)) (fun ω ↦ (x j ω, y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (x i ω, y i ω)) (fun ω ↦ (x 0 ω, y 0 ω)) P P)
    (hx2 : MemLp (x 0) 2 P) (hy2 : MemLp (y 0) 2 P) (hxvar : 0 < Var[x 0; P]) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n ↦ olsIntercept (sampleVec x n ω) (sampleVec y n ω))
      Filter.atTop
      (nhds ((∫ ω, y 0 ω ∂P) - (∫ ω, x 0 ω ∂P) * ((Var[x 0; P])⁻¹ * cov[x 0, y 0; P]))) := by
  have hμx := ae_tendsto_sampleMean_vec (pairwise_indep_fst hindep) (ident_fst hident)
    (hx2.integrable one_le_two)
  have hμy := ae_tendsto_sampleMean_vec (pairwise_indep_snd hindep) (ident_snd hident)
    (hy2.integrable one_le_two)
  have ha := ae_tendsto_olsSlope hindep hident hx2 hy2 hxvar
  filter_upwards [hμx, hμy, ha] with ω hxω hyω haω
  exact (hyω.sub (hxω.mul haω)).congr fun n ↦ by
    rw [olsIntercept_def, mul_comm]

end SinglePredictorOLSAsymptotics

end PopulationOLS

/-! ### Gaussian PDF Bridge and Simulation Benchmark Population Moments -/

section GaussianIllustration

/-- Standard-deviation parametrization bridge for `ProbabilityTheory.gaussianPDFReal`:
for `0 < σ`, the Gaussian PDF with mean `μ` and variance `σ ^ 2` equals
`(σ * √(2 * π))⁻¹ * exp (-(y - μ) ^ 2 / (2 * σ ^ 2))`. -/
theorem gaussianPDFReal_eq_normal_pdf (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ y =
      (σ * √(2 * Real.pi))⁻¹ * Real.exp (-(y - μ) ^ 2 / (2 * σ ^ 2)) := by
  let v : NNReal := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : (v : ℝ) = σ ^ 2 := rfl
  change gaussianPDFReal μ v y = _
  rw [congrFun (gaussianPDFReal_def μ v) y, hv,
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), Real.sqrt_sq hσ.le,
    mul_comm √(2 * Real.pi) σ]

/-- Exact population moments and OLS / Kling--Gupta benchmark identities for the Gaussian linear
model $X \sim N(1, 1)$, $\varepsilon \sim N(0, 2)$ independent, and $Y = \frac{3}{5} X + 1 +
\varepsilon$ on `Measure.prod (gaussianReal 1 1) (gaussianReal 0 4)`. -/
theorem section313_gaussian_model_moments :
    let μ : Measure (ℝ × ℝ) := Measure.prod (gaussianReal 1 1) (gaussianReal 0 4)
    let X : ℝ × ℝ → ℝ := Prod.fst
    let ε : ℝ × ℝ → ℝ := Prod.snd
    let Y : ℝ × ℝ → ℝ := fun p ↦ (3 / 5 : ℝ) * X p + 1 + ε p
    let aOLS : ℝ := (Var[X; μ])⁻¹ * cov[X, Y; μ]
    let bOLS : ℝ := (∫ p, Y p ∂μ) - (∫ p, X p ∂μ) * aOLS
    let ZOLS : ℝ × ℝ → ℝ := fun p ↦ aOLS * X p + bOLS
    let aKG : ℝ := Real.sign (cov[X, Y; μ]) * √(Var[Y; μ] / Var[X; μ])
    let bKG : ℝ := (∫ p, Y p ∂μ) - (∫ p, X p ∂μ) * aKG
    let ZKG : ℝ × ℝ → ℝ := fun p ↦ aKG * X p + bKG
    (∫ p, X p ∂μ = 1) ∧ (Var[X; μ] = 1) ∧ (∫ p, Y p ∂μ = 8 / 5) ∧ (Var[Y; μ] = 109 / 25) ∧
      (cov[X, Y; μ] = 3 / 5) ∧ (popCorr X Y μ = 3 / √109) ∧
      (|popCorr X Y μ - 2873 / 10000| < 1 / 2000) ∧ (aOLS = 3 / 5) ∧ (bOLS = 1) ∧
      (∫ p, ZOLS p ∂μ = 8 / 5) ∧ (Var[ZOLS; μ] = 9 / 25) ∧ (popCorr ZOLS Y μ = 3 / √109) ∧
      (aKG = √109 / 5) ∧ (∫ p, ZKG p ∂μ = 8 / 5) ∧ (Var[ZKG; μ] = 109 / 25) ∧
      (popCorr ZKG Y μ = 3 / √109) := by
  intro μ X ε Y aOLS bOLS ZOLS aKG bKG ZKG
  set μX : Measure ℝ := gaussianReal 1 1
  set με : Measure ℝ := gaussianReal 0 4
  have hmpX : MeasurePreserving Prod.fst μ μX := measurePreserving_fst
  have hmpε : MeasurePreserving Prod.snd μ με := measurePreserving_snd
  have hX_L2 : MemLp X 2 μ := (memLp_id_gaussianReal 2).comp_measurePreserving hmpX
  have hε_L2 : MemLp ε 2 μ := (memLp_id_gaussianReal 2).comp_measurePreserving hmpε
  have hX_int : Integrable X μ := hX_L2.integrable one_le_two
  have hε_int : Integrable ε μ := hε_L2.integrable one_le_two
  have hEX : ∫ p, X p ∂μ = 1 := by
    rw [integral_prod X hX_int]
    simp [X, integral_id_gaussianReal]
  have hEε : ∫ p, ε p ∂μ = 0 := by
    rw [integral_prod ε hε_int]
    simp [ε, integral_id_gaussianReal]
  have hVarX : Var[X; μ] = 1 := by
    simpa [X, μX, variance_fun_id_gaussianReal] using
      hmpX.variance_fun_comp (f := fun x : ℝ ↦ x) aemeasurable_id
  have hEY : ∫ p, Y p ∂μ = 8 / 5 := by
    have h1 : Integrable (fun p ↦ (3 / 5 : ℝ) * X p + 1) μ :=
      (hX_int.const_mul (3 / 5 : ℝ)).add (integrable_const (1 : ℝ))
    change ∫ p, ((3 / 5 : ℝ) * X p + 1) + ε p ∂μ = 8 / 5
    rw [integral_add h1 hε_int, integral_add (hX_int.const_mul _) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul, hEX, hEε]
    norm_num
  have hVarY : Var[Y; μ] = 109 / 25 := by
    have hlin : MemLp (fun x : ℝ ↦ (3 / 5 : ℝ) * x + 1) 2 μX :=
      ((memLp_id_gaussianReal 2).const_mul (3 / 5 : ℝ)).add (memLp_const 1)
    have hadd := variance_add_prod hlin (memLp_id_gaussianReal (μ := 0) (v := 4) 2)
    change Var[Y; μ] = Var[fun x : ℝ ↦ (3 / 5 : ℝ) * x + 1; μX] + Var[id; με] at hadd
    have hvar1 : Var[fun x : ℝ ↦ (3 / 5 : ℝ) * x + 1; μX] = 9 / 25 := by
      have hm : AEStronglyMeasurable (fun x : ℝ ↦ (3 / 5 : ℝ) * x) μX :=
        (aemeasurable_id.aestronglyMeasurable).const_mul _
      rw [variance_add_const hm 1, variance_const_mul, variance_fun_id_gaussianReal]
      norm_num
    rw [hadd, hvar1, variance_id_gaussianReal]
    norm_num
  have hCovXε : cov[X, ε; μ] = 0 :=
    covariance_fst_snd_prod (memLp_id_gaussianReal 2) (memLp_id_gaussianReal 2)
  have hCovXY : cov[X, Y; μ] = 3 / 5 := by
    have h1 : MemLp (fun p ↦ (3 / 5 : ℝ) * X p + 1) 2 μ :=
      (hX_L2.const_mul _).add (memLp_const 1)
    have hYsplit : Y = (fun p ↦ (3 / 5 : ℝ) * X p + 1) + ε := rfl
    rw [hYsplit, covariance_add_right hX_L2 h1 hε_L2, hCovXε, add_zero,
      covariance_add_const_right (hX_int.const_mul _) 1, covariance_const_mul_right,
      covariance_self hX_L2.aestronglyMeasurable.aemeasurable, hVarX]
    norm_num
  have hsqrt109_pos : (0 : ℝ) < √109 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_varY : √Var[Y; μ] = √109 / 5 := by
    rw [hVarY, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 109),
      show √(25 : ℝ) = 5 by rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hCorrXY : popCorr X Y μ = 3 / √109 := by
    rw [popCorr_eq_div_sqrt_mul_sqrt, hCovXY, hVarX, Real.sqrt_one, one_mul, hsqrt_varY]
    field_simp [hsqrt109_pos.ne']
  have hCorrApprox : |popCorr X Y μ - 2873 / 10000| < 1 / 2000 := by
    rw [hCorrXY]
    have hlo : (1044 / 100 : ℝ) < √109 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hhi : √109 < (1045 / 100 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hdiv_lo : 3 / (1045 / 100 : ℝ) < 3 / √109 :=
      div_lt_div_of_pos_left (by norm_num) hsqrt109_pos hhi
    have hdiv_hi : 3 / √109 < 3 / (1044 / 100 : ℝ) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hlo
    rw [abs_lt]
    constructor <;> linarith
  have haOLS : aOLS = 3 / 5 := by
    change (Var[X; μ])⁻¹ * cov[X, Y; μ] = 3 / 5
    rw [hVarX, hCovXY]
    norm_num
  have hbOLS : bOLS = 1 := by
    change (∫ p, Y p ∂μ) - (∫ p, X p ∂μ) * aOLS = 1
    rw [hEY, hEX, haOLS]
    norm_num
  have hEZOLS : ∫ p, ZOLS p ∂μ = 8 / 5 := by
    change ∫ p, aOLS * X p + bOLS ∂μ = 8 / 5
    rw [integral_add (hX_int.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul, hEX, haOLS, hbOLS]
    norm_num
  have hVarZOLS : Var[ZOLS; μ] = 9 / 25 := by
    change Var[fun p ↦ aOLS * X p + bOLS; μ] = 9 / 25
    rw [variance_add_const (hX_L2.aestronglyMeasurable.const_mul _), variance_const_mul,
      hVarX, haOLS]
    norm_num
  have hCorrZOLS : popCorr ZOLS Y μ = 3 / √109 := by
    rw [popCorr_eq_div_sqrt_mul_sqrt]
    have hcovZ : cov[ZOLS, Y; μ] = aOLS * cov[X, Y; μ] := by
      change cov[fun p ↦ aOLS * X p + bOLS, Y; μ] = aOLS * cov[X, Y; μ]
      rw [covariance_add_const_left (hX_int.const_mul _) bOLS, covariance_const_mul_left]
    have hsdZ : √Var[ZOLS; μ] = 3 / 5 := by
      rw [hVarZOLS, show (9 / 25 : ℝ) = (3 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hcovZ, haOLS, hCovXY, hsdZ, hsqrt_varY]
    field_simp [hsqrt109_pos.ne']
  have haKG : aKG = √109 / 5 := by
    change Real.sign (cov[X, Y; μ]) * √(Var[Y; μ] / Var[X; μ]) = √109 / 5
    rw [hCovXY, Real.sign_of_pos (by norm_num), one_mul, hVarX, div_one, hsqrt_varY]
  have hEZKG : ∫ p, ZKG p ∂μ = 8 / 5 := by
    change ∫ p, aKG * X p + bKG ∂μ = 8 / 5
    rw [integral_add (hX_int.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul, hEX]
    change aKG * 1 + ((∫ p, Y p ∂μ) - (∫ p, X p ∂μ) * aKG) = 8 / 5
    rw [hEY, hEX]
    ring
  have hVarZKG : Var[ZKG; μ] = 109 / 25 := by
    change Var[fun p ↦ aKG * X p + bKG; μ] = 109 / 25
    rw [variance_add_const (hX_L2.aestronglyMeasurable.const_mul _), variance_const_mul,
      hVarX, haKG, mul_one, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 109)]
    norm_num
  have hCorrZKG : popCorr ZKG Y μ = 3 / √109 := by
    rw [popCorr_eq_div_sqrt_mul_sqrt]
    have hcovZ : cov[ZKG, Y; μ] = aKG * cov[X, Y; μ] := by
      change cov[fun p ↦ aKG * X p + bKG, Y; μ] = aKG * cov[X, Y; μ]
      rw [covariance_add_const_left (hX_int.const_mul _) bKG, covariance_const_mul_left]
    have hsdZ : √Var[ZKG; μ] = √109 / 5 := by
      rw [hVarZKG, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 109),
        show √(25 : ℝ) = 5 by rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [hcovZ, haKG, hCovXY, hsdZ, hsqrt_varY]
    field_simp [hsqrt109_pos.ne']
  exact ⟨hEX, hVarX, hEY, hVarY, hCovXY, hCorrXY, hCorrApprox, haOLS, hbOLS, hEZOLS, hVarZOLS,
    hCorrZOLS, haKG, hEZKG, hVarZKG, hCorrZKG⟩

end GaussianIllustration

end Papers.arxiv_2606_09391
