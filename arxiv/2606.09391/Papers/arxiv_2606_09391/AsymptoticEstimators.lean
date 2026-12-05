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

public import Mathlib.Topology.ClusterPt
public import Papers.arxiv_2606_09391.KlingGuptaRegression
public import Papers.arxiv_2606_09391.SampleConvergence

/-!
# Asymptotic Kling--Gupta Estimators, Ellipsoid Accumulation, and Test-Set Limits

Almost-sure asymptotic limits of multiple- and single-predictor Kling--Gupta linear regression
parameter estimators, zero cross-covariance ellipsoid accumulation behavior, and independent
test-set asymptotic performance of limiting OLS and Kling--Gupta linear models under standard
Lean axioms (`arXiv:2606.09391`).

## Main declarations

- `popKgSlopeVec`, `popKgInterceptVal`, `popKgSlopeVec_dotProduct_popCrossCovVec`,
  `popKgSlopeVec_quadForm`: population Kling--Gupta slope vector, mean-aligning intercept, and
  cross-covariance / variance-replication identities in the nonzero cross-covariance regime.
- `ae_tendsto_kgSlopeVec`, `ae_tendsto_kgInterceptVal`, `ae_tendsto_kgSlope`,
  `ae_tendsto_kgIntercept`: strong consistency of multiple- and single-predictor Kling--Gupta
  estimators when predictor--response cross-covariance is nonzero.
- `ae_mapClusterPt_kg_ellipsoid`, `ae_exists_and_forall_mapClusterPt_kg_ellipsoid`,
  `ae_mapClusterPt_of_isKgMinimizer`, `ae_mapClusterPt_kg_single_pm`,
  `ae_mapClusterPt_kg_single_of_isMinOn`: almost-sure boundedness, cluster-point existence, and
  asymptotic ellipsoid / symmetric-slope accumulation characterizations for admissible
  Kling--Gupta minimizer sequences.
- `integral_linearPred_pop`, `variance_linearPred_pop`, `covariance_linearPred_pop`,
  `popCorr_linearPred_pop`, `ae_tendsto_test_sampleMean`, `ae_tendsto_test_sampleStdDev`,
  `ae_tendsto_test_empiricalCorrelation`, `ae_tendsto_test_sampleMSEVec`, `ae_tendsto_test_nse`,
  `ae_tendsto_test_klingGuptaLoss`, `ae_tendsto_test_klingGuptaEfficiency`: population functionals
  and unified almost-sure test-set limits for arbitrary affine linear predictors.
- `ae_tendsto_test_sampleMSEVec_ols`, `ae_tendsto_test_nse_ols`,
  `ae_tendsto_test_klingGuptaLoss_ols`, `ae_tendsto_test_kge_ols`,
  `ae_tendsto_test_sampleMSEVec_kg`, `ae_tendsto_test_nse_kg`,
  `ae_tendsto_test_klingGuptaLoss_kg`, `ae_tendsto_test_kge_kg`,
  `ae_tendsto_test_sampleMSEVec_kg_zero`, `ae_tendsto_test_nse_kg_zero`,
  `ae_tendsto_test_klingGuptaLoss_kg_zero`, `ae_tendsto_test_kge_kg_zero`: exact independent
  test-set limits of MSE, NSE, Kling--Gupta loss, and KGE for limiting OLS and Kling--Gupta
  models in both nonzero and zero cross-covariance regimes.

## Source correspondence

From `main.tex` (`arXiv:2606.09391`):

- Section 3.2.1:
  `eq:KG_asymptotic_coefficient_estimate` (`popKgSlopeVec`, `ae_tendsto_kgSlopeVec`),
  `eq:KG_asymptotic_intercept_estimate` (`popKgInterceptVal`, `ae_tendsto_kgInterceptVal`),
  `eq:a_KG_asymptotic_ellipsoid` (`ae_mapClusterPt_kg_ellipsoid`,
  `ae_exists_and_forall_mapClusterPt_kg_ellipsoid`, `ae_mapClusterPt_of_isKgMinimizer`), and
  `eq:b_KG_asymptotic_intercept_estimate`.
- Section 3.2.2: single-predictor KG slope
  and intercept limits (`ae_tendsto_kgSlope`, `ae_tendsto_kgIntercept`) and zero-covariance
  accumulation points (`ae_mapClusterPt_kg_single_pm`, `ae_mapClusterPt_kg_single_of_isMinOn`).
- Section 3.5 & Proof B.4: `eq:MSE_OLS_lim_raw` & `eq:MSE_KG_lim_raw`
  (`ae_tendsto_test_sampleMSEVec`), `eq:cross_KG_pop` (`popKgSlopeVec_dotProduct_popCrossCovVec`),
  `eq:var_KG_pop` (`popKgSlopeVec_quadForm`), `eq:MSE_OLS_lim`
  (`ae_tendsto_test_sampleMSEVec_ols`), `eq:MSE_KG_lim` (`ae_tendsto_test_sampleMSEVec_kg`,
  `ae_tendsto_test_sampleMSEVec_kg_zero`),
  `eq:mean_OLS_pop`--`eq:corr_OLS_pop` and `eq:mean_KG_pop`--`eq:corr_KG_pop`
  (`integral_linearPred_pop`, `variance_linearPred_pop`, `covariance_linearPred_pop`,
  `popCorr_linearPred_pop`, `ae_tendsto_test_sampleMean`, `ae_tendsto_test_sampleStdDev`,
  `ae_tendsto_test_empiricalCorrelation`), `eq:LKG_OLS_lim`
  (`ae_tendsto_test_klingGuptaLoss_ols`), `eq:LKG_KG_lim` (`ae_tendsto_test_klingGuptaLoss_kg`,
  `ae_tendsto_test_klingGuptaLoss_kg_zero`), `eq:NSE_OLS_lim` (`ae_tendsto_test_nse_ols`),
  `eq:NSE_KG_lim` (`ae_tendsto_test_nse_kg`, `ae_tendsto_test_nse_kg_zero`), `eq:KGE_OLS_lim`
  (`ae_tendsto_test_kge_ols`), and `eq:KGE_KG_lim` (`ae_tendsto_test_kge_kg`,
  `ae_tendsto_test_kge_kg_zero`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_09391

open MeasureTheory ProbabilityTheory
open scoped Matrix Topology

section Helpers

private lemma pairwise_indep_fst {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} {X : ℕ → Ω → α} {Y : ℕ → Ω → β}
    (h : Pairwise fun i j ↦ IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) P) :
    Pairwise fun i j ↦ IndepFun (X i) (X j) P :=
  fun _ _ hij ↦ (h hij).comp measurable_fst measurable_fst

private lemma pairwise_indep_snd {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} {X : ℕ → Ω → α} {Y : ℕ → Ω → β}
    (h : Pairwise fun i j ↦ IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) P) :
    Pairwise fun i j ↦ IndepFun (Y i) (Y j) P :=
  fun _ _ hij ↦ (h hij).comp measurable_snd measurable_snd

private lemma ident_fst {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} {X : ℕ → Ω → α} {Y : ℕ → Ω → β}
    (h : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P) (i : ℕ) :
    IdentDistrib (X i) (X 0) P P :=
  (h i).comp measurable_fst

private lemma ident_snd {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} {X : ℕ → Ω → α} {Y : ℕ → Ω → β}
    (h : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P) (i : ℕ) :
    IdentDistrib (Y i) (Y 0) P P :=
  (h i).comp measurable_snd

private lemma mapClusterPt_prod_of_tendsto {α X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {l : Filter α} {f : α → X} {g : α → Y} {x : X} {y : Y}
    (hf : MapClusterPt x l f) (hg : Filter.Tendsto g l (nhds y)) :
    MapClusterPt (x, y) l (fun n ↦ (f n, g n)) := by
  rw [mapClusterPt_iff_frequently] at hf ⊢
  intro U hU
  rcases mem_nhds_prod_iff.mp hU with ⟨U₁, hU₁, U₂, hU₂, hsub⟩
  exact ((hf U₁ hU₁).and_eventually (hg.eventually hU₂)).mono fun _ ⟨h1, h2⟩ ↦ hsub ⟨h1, h2⟩

private lemma mapClusterPt_eq_of_tendsto {α X : Type*} [TopologicalSpace X] [T2Space X]
    {l : Filter α} {f : α → X} {x y : X} (hx : MapClusterPt x l f)
    (hy : Filter.Tendsto f l (nhds y)) : x = y :=
  eq_of_nhds_neBot (hx.clusterPt.mono hy)

private lemma memLp_finset_sum_linear {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {P : Measure Ω} {X : Ω → κ → ℝ} (hX2 : ∀ j, MemLp (fun ω ↦ X ω j) 2 P) (a : κ → ℝ) :
    MemLp (fun ω ↦ ∑ j : κ, a j * X ω j) 2 P := by
  classical
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hfun : (fun ω ↦ ∑ k ∈ insert j s, a k * X ω k) =
        fun ω ↦ a j * X ω j + ∑ k ∈ s, a k * X ω k := by
      ext ω
      exact Finset.sum_insert hj
    rw [hfun]
    exact ((hX2 j).const_mul (a j)).add ih

end Helpers

/-! ### Population Kling--Gupta Parameters and Almost-Sure Convergence -/

section PopulationKG

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Type*}

/-- Asymptotic multiple-predictor Kling--Gupta slope vector
$a_{\mathrm{KG}^*} = (\sqrt{\mathrm{Var}[Y]} / \sigma_{\mathrm{OLS}^*}) a_{\mathrm{OLS}^*}$. -/
noncomputable def popKgSlopeVec [Fintype κ] [DecidableEq κ]
    (X : Ω → κ → ℝ) (Y : Ω → ℝ) (P : Measure Ω) : κ → ℝ :=
  (√Var[Y; P] / popOlsStdDev X Y P) • popOlsSlopeVec X Y P

lemma popKgSlopeVec_def [Fintype κ] [DecidableEq κ]
    (X : Ω → κ → ℝ) (Y : Ω → ℝ) (P : Measure Ω) :
    popKgSlopeVec X Y P = (√Var[Y; P] / popOlsStdDev X Y P) • popOlsSlopeVec X Y P := by rfl

@[simp, grind =]
lemma popKgSlopeVec_apply [Fintype κ] [DecidableEq κ]
    (X : Ω → κ → ℝ) (Y : Ω → ℝ) (P : Measure Ω) (j : κ) :
    popKgSlopeVec X Y P j = (√Var[Y; P] / popOlsStdDev X Y P) * popOlsSlopeVec X Y P j := by rfl

/-- Asymptotic multiple-predictor Kling--Gupta intercept
$b_{\mathrm{KG}^*} = \mathbb{E}[Y] - \mathbb{E}[X]^{\mathsf{T}} a_{\mathrm{KG}^*}$. -/
noncomputable def popKgInterceptVal [Fintype κ] [DecidableEq κ]
    (X : Ω → κ → ℝ) (Y : Ω → ℝ) (P : Measure Ω) : ℝ :=
  (∫ ω, Y ω ∂P) - popMeanVec X P ⬝ᵥ popKgSlopeVec X Y P

lemma popKgInterceptVal_def [Fintype κ] [DecidableEq κ]
    (X : Ω → κ → ℝ) (Y : Ω → ℝ) (P : Measure Ω) :
    popKgInterceptVal X Y P = (∫ ω, Y ω ∂P) - popMeanVec X P ⬝ᵥ popKgSlopeVec X Y P := by rfl

@[simp, grind =]
lemma popKgInterceptVal_apply [Fintype κ] [DecidableEq κ]
    (X : Ω → κ → ℝ) (Y : Ω → ℝ) (P : Measure Ω) :
    popKgInterceptVal X Y P = (∫ ω, Y ω ∂P) - popMeanVec X P ⬝ᵥ popKgSlopeVec X Y P := by rfl

section PopulationKGProperties

variable [Fintype κ] [DecidableEq κ]

/-- Population cross-covariance identity for the Kling--Gupta slope vector:
$a_{\mathrm{KG}^*}^{\mathsf{T}} \mathrm{Cov}(X, Y) =
\sqrt{\mathrm{Var}[Y]}\,\sigma_{\mathrm{OLS}^*}$. -/
theorem popKgSlopeVec_dotProduct_popCrossCovVec {X : Ω → κ → ℝ} {Y : Ω → ℝ} {P : Measure Ω}
    (hCov : (popCovMatrix X P).PosDef) (hcross : popCrossCovVec X Y P ≠ 0) :
    popKgSlopeVec X Y P ⬝ᵥ popCrossCovVec X Y P = √Var[Y; P] * popOlsStdDev X Y P := by
  have hσ_pos : 0 < popOlsStdDev X Y P := (popOlsStdDev_pos_iff hCov).mpr hcross
  rw [popKgSlopeVec_def, smul_dotProduct, smul_eq_mul, dotProduct_comm, ← popOlsStdDev_sq hCov]
  field_simp [hσ_pos.ne']

/-- Population variance replication for the Kling--Gupta slope vector:
$a_{\mathrm{KG}^*}^{\mathsf{T}} \mathrm{Var}[X]\, a_{\mathrm{KG}^*} = \mathrm{Var}[Y]$. -/
theorem popKgSlopeVec_quadForm {X : Ω → κ → ℝ} {Y : Ω → ℝ} {P : Measure Ω}
    (hCov : (popCovMatrix X P).PosDef) (hcross : popCrossCovVec X Y P ≠ 0) :
    popKgSlopeVec X Y P ⬝ᵥ (popCovMatrix X P *ᵥ popKgSlopeVec X Y P) = Var[Y; P] := by
  have hσ_pos : 0 < popOlsStdDev X Y P := (popOlsStdDev_pos_iff hCov).mpr hcross
  rw [popKgSlopeVec_def, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, ← popOlsStdDev_sq_eq_quadForm hCov]
  have hsq : √Var[Y; P] ^ 2 = Var[Y; P] := Real.sq_sqrt (variance_nonneg Y P)
  field_simp [hσ_pos.ne']
  linarith [hsq]

end PopulationKGProperties

section KGAsymptotics

variable [Fintype κ] [DecidableEq κ]

/-- Almost-sure convergence of the multiple-predictor Kling--Gupta slope estimator
`kgSlopeVec (sampleDesign X n ω) (sampleVec Y n ω)` to `popKgSlopeVec (X 0) (Y 0) P` under
positive definite predictor covariance and nonzero cross-covariance. -/
theorem ae_tendsto_kgSlopeVec {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → κ → ℝ} {Y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ X 0 ω j) 2 P) (hY2 : MemLp (Y 0) 2 P)
    (hCov : (popCovMatrix (X 0) P).PosDef) (hcross : popCrossCovVec (X 0) (Y 0) P ≠ 0) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n ↦ kgSlopeVec (sampleDesign X n ω) (sampleVec Y n ω))
      Filter.atTop (nhds (popKgSlopeVec (X 0) (Y 0) P)) := by
  have hσ_pos : 0 < popOlsStdDev (X 0) (Y 0) P := (popOlsStdDev_pos_iff hCov).mpr hcross
  have hsdY := ae_tendsto_sampleStdDev_vec (pairwise_indep_snd hindep) (ident_snd hident) hY2
  have hsdOls := ae_tendsto_olsStdDev hindep hident hX2 hY2 hCov
  have haOls := ae_tendsto_olsSlopeVec hindep hident hX2 hY2 hCov
  filter_upwards [hsdY, hsdOls, haOls] with ω hYω hσOlsω haOlsω
  rw [popKgSlopeVec_def]
  exact ((hYω.div hσOlsω hσ_pos.ne').smul haOlsω).congr fun n ↦ by
    rw [Pi.div_apply, kgSlopeVec_def]

/-- Almost-sure convergence of the multiple-predictor Kling--Gupta intercept estimator
`kgInterceptVal (sampleDesign X n ω) (sampleVec Y n ω)` to `popKgInterceptVal (X 0) (Y 0) P`
under positive definite predictor covariance and nonzero cross-covariance. -/
theorem ae_tendsto_kgInterceptVal {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → κ → ℝ} {Y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ X 0 ω j) 2 P) (hY2 : MemLp (Y 0) 2 P)
    (hCov : (popCovMatrix (X 0) P).PosDef) (hcross : popCrossCovVec (X 0) (Y 0) P ≠ 0) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n ↦ kgInterceptVal (sampleDesign X n ω) (sampleVec Y n ω))
      Filter.atTop (nhds (popKgInterceptVal (X 0) (Y 0) P)) := by
  have hμY := ae_tendsto_sampleMean_vec (pairwise_indep_snd hindep) (ident_snd hident)
    (hY2.integrable one_le_two)
  have hμX := ae_tendsto_colSampleMean (pairwise_indep_fst hindep) (ident_fst hident)
    fun j ↦ (hX2 j).integrable one_le_two
  have ha := ae_tendsto_kgSlopeVec hindep hident hX2 hY2 hCov hcross
  filter_upwards [hμY, hμX, ha] with ω hYω hXω haω
  have hdot := ((continuous_fst.dotProduct continuous_snd).tendsto
    (popMeanVec (X 0) P, popKgSlopeVec (X 0) (Y 0) P)).comp (hXω.prodMk_nhds haω)
  rw [popKgInterceptVal_def]
  exact (hYω.sub hdot).congr fun n ↦ by
    rw [kgInterceptVal_def, kgInterceptFor_def]
    rfl

end KGAsymptotics

section SinglePredictorKGAsymptotics

/-- Almost-sure convergence of the single-predictor Kling--Gupta slope estimator `kgSlope` to
`Real.sign cov[x 0, y 0; P] * √(Var[y 0; P] / Var[x 0; P])` when both marginal variances are
strictly positive and `cov[x 0, y 0; P] ≠ 0`. -/
theorem ae_tendsto_kgSlope {P : Measure Ω} [IsProbabilityMeasure P] {x y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (x i ω, y i ω)) (fun ω ↦ (x j ω, y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (x i ω, y i ω)) (fun ω ↦ (x 0 ω, y 0 ω)) P P)
    (hx2 : MemLp (x 0) 2 P) (hy2 : MemLp (y 0) 2 P) (hxvar : 0 < Var[x 0; P])
    (hyvar : 0 < Var[y 0; P]) (hcov : cov[x 0, y 0; P] ≠ 0) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n ↦ kgSlope (sampleVec x n ω) (sampleVec y n ω))
      Filter.atTop (nhds (Real.sign cov[x 0, y 0; P] * √(Var[y 0; P] / Var[x 0; P]))) := by
  have hρ := ae_tendsto_empiricalCorrelation_vec hindep hident hx2 hy2 hxvar hyvar
  have hsdx := ae_tendsto_sampleStdDev_vec (pairwise_indep_fst hindep) (ident_fst hident) hx2
  have hsdy := ae_tendsto_sampleStdDev_vec (pairwise_indep_snd hindep) (ident_snd hident) hy2
  have hden_pos : 0 < √Var[x 0; P] * √Var[y 0; P] :=
    mul_pos (Real.sqrt_pos.mpr hxvar) (Real.sqrt_pos.mpr hyvar)
  filter_upwards [hρ, hsdx, hsdy] with ω hρω hxω hyω
  have hratio : Filter.Tendsto
      (fun n ↦ sampleStdDev (sampleVec y n ω) / sampleStdDev (sampleVec x n ω))
      Filter.atTop (nhds √(Var[y 0; P] / Var[x 0; P])) := by
    rw [Real.sqrt_div (variance_nonneg (y 0) P)]
    exact hyω.div hxω (Real.sqrt_pos.mpr hxvar).ne'
  have hsign_ev : ∀ᶠ n in Filter.atTop,
      Real.sign (empiricalCorrelation (sampleVec x n ω) (sampleVec y n ω)) =
        Real.sign cov[x 0, y 0; P] := by
    rcases lt_or_gt_of_ne hcov with hneg | hpos
    · have hρ_neg : popCorr (x 0) (y 0) P < 0 := by
        rw [popCorr_eq_div_sqrt_mul_sqrt]
        exact div_neg_of_neg_of_pos hneg hden_pos
      filter_upwards [hρω.eventually (isOpen_Iio.mem_nhds hρ_neg)] with n hn
      rw [Real.sign_of_neg hn, Real.sign_of_neg hneg]
    · have hρ_pos : 0 < popCorr (x 0) (y 0) P := by
        rw [popCorr_eq_div_sqrt_mul_sqrt]
        exact div_pos hpos hden_pos
      filter_upwards [hρω.eventually (isOpen_Ioi.mem_nhds hρ_pos)] with n hn
      rw [Real.sign_of_pos hn, Real.sign_of_pos hpos]
  refine (tendsto_const_nhds.mul hratio).congr' ?_
  filter_upwards [hsign_ev] with n hn
  rw [kgSlope_def, hn]

/-- Almost-sure convergence of the single-predictor Kling--Gupta intercept estimator
`kgIntercept` to
`(∫ ω, y 0 ω ∂P) - (∫ ω, x 0 ω ∂P) * (Real.sign cov[x 0, y 0; P] * √(Var[y 0; P] / Var[x 0; P]))`
when both marginal variances are strictly positive and `cov[x 0, y 0; P] ≠ 0`. -/
theorem ae_tendsto_kgIntercept {P : Measure Ω} [IsProbabilityMeasure P] {x y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (x i ω, y i ω)) (fun ω ↦ (x j ω, y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (x i ω, y i ω)) (fun ω ↦ (x 0 ω, y 0 ω)) P P)
    (hx2 : MemLp (x 0) 2 P) (hy2 : MemLp (y 0) 2 P) (hxvar : 0 < Var[x 0; P])
    (hyvar : 0 < Var[y 0; P]) (hcov : cov[x 0, y 0; P] ≠ 0) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n ↦ kgIntercept (sampleVec x n ω) (sampleVec y n ω))
      Filter.atTop
      (nhds ((∫ ω, y 0 ω ∂P) -
        (∫ ω, x 0 ω ∂P) * (Real.sign cov[x 0, y 0; P] * √(Var[y 0; P] / Var[x 0; P])))) := by
  have hμx := ae_tendsto_sampleMean_vec (pairwise_indep_fst hindep) (ident_fst hident)
    (hx2.integrable one_le_two)
  have hμy := ae_tendsto_sampleMean_vec (pairwise_indep_snd hindep) (ident_snd hident)
    (hy2.integrable one_le_two)
  have ha := ae_tendsto_kgSlope hindep hident hx2 hy2 hxvar hyvar hcov
  filter_upwards [hμx, hμy, ha] with ω hxω hyω haω
  exact (hyω.sub (hxω.mul haω)).congr fun n ↦ by
    rw [kgIntercept_def]

end SinglePredictorKGAsymptotics

end PopulationKG

/-! ### Asymptotic Ellipsoid Accumulation Points and Boundedness -/

section EllipsoidAccumulation

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Type*}

private lemma abs_quadForm_sub_le [Fintype κ] (A B : Matrix κ κ ℝ) {ε : ℝ}
    (hε : ∀ j l, |A j l - B j l| ≤ ε) (v : κ → ℝ) :
    |v ⬝ᵥ (A *ᵥ v) - v ⬝ᵥ (B *ᵥ v)| ≤ ε * (Fintype.card κ : ℝ) * ∑ j : κ, v j ^ 2 := by
  have hdiff : v ⬝ᵥ (A *ᵥ v) - v ⬝ᵥ (B *ᵥ v) =
      ∑ j : κ, ∑ l : κ, (A j l - B j l) * (v j * v l) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hdiff]
  have h1 : |∑ j : κ, ∑ l : κ, (A j l - B j l) * (v j * v l)| ≤
      ∑ j : κ, ∑ l : κ, |(A j l - B j l) * (v j * v l)| :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _)
  have h2 : (∑ j : κ, ∑ l : κ, |(A j l - B j l) * (v j * v l)|) ≤
      ∑ j : κ, ∑ l : κ, ε * ((v j ^ 2 + v l ^ 2) / 2) := by
    refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
    rw [abs_mul]
    have hprod : |v j * v l| ≤ (v j ^ 2 + v l ^ 2) / 2 := by
      have hsq : 0 ≤ (|v j| - |v l|) ^ 2 := sq_nonneg _
      rw [abs_mul]
      nlinarith [sq_abs (v j), sq_abs (v l)]
    have hεnn : 0 ≤ ε := le_trans (abs_nonneg _) (hε j l)
    exact mul_le_mul (hε j l) hprod (abs_nonneg _) hεnn
  have h3 : (∑ j : κ, ∑ l : κ, ε * ((v j ^ 2 + v l ^ 2) / 2)) =
      ε * (Fintype.card κ : ℝ) * ∑ j : κ, v j ^ 2 := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  exact h1.trans (h2.trans_eq h3)

private lemma eventually_rayleigh_of_tendsto_posDef [Fintype κ] {S : ℕ → Matrix κ κ ℝ}
    {S₀ : Matrix κ κ ℝ} (hS : Filter.Tendsto S Filter.atTop (nhds S₀)) (hCov : S₀.PosDef) :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n in Filter.atTop, ∀ v : κ → ℝ, c * ∑ j : κ, v j ^ 2 ≤ v ⬝ᵥ (S n *ᵥ v) := by
  obtain ⟨cmin, hcmin, hbound⟩ := exists_rayleigh_lower_bound hCov
  refine ⟨cmin / 2, half_pos hcmin, ?_⟩
  set ε : ℝ := cmin / (2 * ((Fintype.card κ : ℝ) + 1))
  have hε_pos : 0 < ε := by positivity
  have hentry : ∀ j l : κ, ∀ᶠ n in Filter.atTop, |S₀ j l - S n j l| ≤ ε := fun j l ↦ by
    have hjl : Filter.Tendsto (fun n ↦ S n j l) Filter.atTop (nhds (S₀ j l)) :=
      ((continuous_id.matrix_elem j l).tendsto S₀).comp hS
    have hdiff : Filter.Tendsto (fun n ↦ S₀ j l - S n j l) Filter.atTop (nhds 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := S₀ j l)).sub hjl
    have hsub : Filter.Tendsto (fun n ↦ |S₀ j l - S n j l|) Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, abs_zero] using (continuous_abs.tendsto 0).comp hdiff
    exact (hsub.eventually (Iio_mem_nhds hε_pos)).mono fun _ h ↦ h.le
  have hall : ∀ᶠ n in Filter.atTop, ∀ j l : κ, |S₀ j l - S n j l| ≤ ε :=
    Filter.eventually_all.mpr fun j ↦ Filter.eventually_all.mpr (hentry j)
  filter_upwards [hall] with n hn v
  have hpert := abs_quadForm_sub_le S₀ (S n) hn v
  have hdiff_le : v ⬝ᵥ (S₀ *ᵥ v) - v ⬝ᵥ (S n *ᵥ v) ≤
      ε * (Fintype.card κ : ℝ) * ∑ j : κ, v j ^ 2 :=
    (le_abs_self _).trans hpert
  have hε_card : ε * (Fintype.card κ : ℝ) ≤ cmin / 2 := by
    have hden : (0 : ℝ) < 2 * ((Fintype.card κ : ℝ) + 1) := by positivity
    rw [show ε * (Fintype.card κ : ℝ) = (cmin * (Fintype.card κ : ℝ)) /
        (2 * ((Fintype.card κ : ℝ) + 1)) by ring, div_le_iff₀ hden]
    nlinarith [hcmin]
  have hsum_nn : 0 ≤ ∑ j : κ, v j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hmul_le : ε * (Fintype.card κ : ℝ) * ∑ j : κ, v j ^ 2 ≤ (cmin / 2) * ∑ j : κ, v j ^ 2 :=
    mul_le_mul_of_nonneg_right hε_card hsum_nn
  linarith [hbound v]

/-- Almost-sure asymptotic ellipsoid accumulation characterization for any sequence of
linear-model estimators `(a, b)` that eventually lies on the finite-sample covariance ellipsoid
with mean-aligning intercept: every slope cluster point satisfies
`aStar ⬝ᵥ (popCovMatrix (X 0) P *ᵥ aStar) = Var[Y 0; P]`, and every joint cluster point
`(aStar, bStar)` additionally satisfies `bStar = (∫ ω, Y 0 ω ∂P) - popMeanVec (X 0) P ⬝ᵥ aStar`.
-/
theorem ae_mapClusterPt_kg_ellipsoid [Fintype κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → κ → ℝ} {Y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ X 0 ω j) 2 P) (hY2 : MemLp (Y 0) 2 P)
    {a : ℕ → Ω → κ → ℝ} {b : ℕ → Ω → ℝ}
    (hell : ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
      a n ω ⬝ᵥ (sampleCovMatrix (sampleDesign X n ω) *ᵥ a n ω) =
        sampleVariance (sampleVec Y n ω))
    (hint : ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
      b n ω = sampleMean (sampleVec Y n ω) - colSampleMean (sampleDesign X n ω) ⬝ᵥ a n ω) :
    ∀ᵐ ω ∂P,
      (∀ aStar : κ → ℝ, MapClusterPt aStar Filter.atTop (fun n ↦ a n ω) →
        aStar ⬝ᵥ (popCovMatrix (X 0) P *ᵥ aStar) = Var[Y 0; P]) ∧
      (∀ aStar : κ → ℝ, ∀ bStar : ℝ,
        MapClusterPt (aStar, bStar) Filter.atTop (fun n ↦ (a n ω, b n ω)) →
          aStar ⬝ᵥ (popCovMatrix (X 0) P *ᵥ aStar) = Var[Y 0; P] ∧
            bStar = (∫ ω', Y 0 ω' ∂P) - popMeanVec (X 0) P ⬝ᵥ aStar) := by
  have hS := ae_tendsto_sampleCovMatrix (pairwise_indep_fst hindep) (ident_fst hident) hX2
  have hV := ae_tendsto_sampleVariance_vec (pairwise_indep_snd hindep) (ident_snd hident) hY2
  have hμX := ae_tendsto_colSampleMean (pairwise_indep_fst hindep) (ident_fst hident)
    fun j ↦ (hX2 j).integrable one_le_two
  have hμY := ae_tendsto_sampleMean_vec (pairwise_indep_snd hindep) (ident_snd hident)
    (hY2.integrable one_le_two)
  filter_upwards [hS, hV, hμX, hμY, hell, hint] with ω hSω hVω hμXω hμYω hellω hintω
  have hslope : ∀ aStar : κ → ℝ, MapClusterPt aStar Filter.atTop (fun n ↦ a n ω) →
      aStar ⬝ᵥ (popCovMatrix (X 0) P *ᵥ aStar) = Var[Y 0; P] := by
    intro aStar haStar
    have hprod := mapClusterPt_prod_of_tendsto haStar hSω
    have hcont : Continuous fun p : (κ → ℝ) × Matrix κ κ ℝ ↦ p.1 ⬝ᵥ (p.2 *ᵥ p.1) :=
      continuous_fst.dotProduct (continuous_snd.matrix_mulVec continuous_fst)
    have hcl : MapClusterPt (aStar ⬝ᵥ (popCovMatrix (X 0) P *ᵥ aStar)) Filter.atTop
        (fun n ↦ a n ω ⬝ᵥ (sampleCovMatrix (sampleDesign X n ω) *ᵥ a n ω)) :=
      hprod.continuousAt_comp hcont.continuousAt
    have htend : Filter.Tendsto
        (fun n ↦ a n ω ⬝ᵥ (sampleCovMatrix (sampleDesign X n ω) *ᵥ a n ω))
        Filter.atTop (nhds Var[Y 0; P]) :=
      hVω.congr' (hellω.mono fun _ h ↦ h.symm)
    exact mapClusterPt_eq_of_tendsto hcl htend
  refine ⟨hslope, fun aStar bStar hab ↦
    ⟨hslope aStar (hab.continuousAt_comp continuous_fst.continuousAt), ?_⟩⟩
  have hprod := mapClusterPt_prod_of_tendsto hab (hμXω.prodMk_nhds hμYω)
  have hcont : Continuous fun p : ((κ → ℝ) × ℝ) × ((κ → ℝ) × ℝ) ↦
      p.1.2 - (p.2.2 - p.2.1 ⬝ᵥ p.1.1) :=
    (continuous_snd.comp continuous_fst).sub
      ((continuous_snd.comp continuous_snd).sub
        ((continuous_fst.comp continuous_snd).dotProduct (continuous_fst.comp continuous_fst)))
  have hcl : MapClusterPt (bStar - ((∫ ω', Y 0 ω' ∂P) - popMeanVec (X 0) P ⬝ᵥ aStar))
      Filter.atTop
      (fun n ↦ b n ω - (sampleMean (sampleVec Y n ω) -
        colSampleMean (sampleDesign X n ω) ⬝ᵥ a n ω)) :=
    hprod.continuousAt_comp hcont.continuousAt
  have htend : Filter.Tendsto
      (fun n ↦ b n ω - (sampleMean (sampleVec Y n ω) -
        colSampleMean (sampleDesign X n ω) ⬝ᵥ a n ω))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.congr' (hintω.mono fun _ h ↦ by dsimp only; rw [h, sub_self])
  exact sub_eq_zero.mp (mapClusterPt_eq_of_tendsto hcl htend)

/-- Under positive definiteness of `popCovMatrix (X 0) P`, any sequence of estimators `(a, b)`
eventually satisfying the finite-sample covariance ellipsoid and mean-aligning intercept equations
is almost surely eventually bounded, admits at least one joint cluster point `(aStar, bStar)`,
and has every cluster point on the asymptotic ellipsoid with mean-aligning intercept. -/
theorem ae_exists_and_forall_mapClusterPt_kg_ellipsoid [Fintype κ] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → κ → ℝ} {Y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ X 0 ω j) 2 P) (hY2 : MemLp (Y 0) 2 P)
    (hCov : (popCovMatrix (X 0) P).PosDef)
    {a : ℕ → Ω → κ → ℝ} {b : ℕ → Ω → ℝ}
    (hell : ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
      a n ω ⬝ᵥ (sampleCovMatrix (sampleDesign X n ω) *ᵥ a n ω) =
        sampleVariance (sampleVec Y n ω))
    (hint : ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
      b n ω = sampleMean (sampleVec Y n ω) - colSampleMean (sampleDesign X n ω) ⬝ᵥ a n ω) :
    ∀ᵐ ω ∂P,
      (∃ R : ℝ, ∀ᶠ n in Filter.atTop, ∑ j : κ, a n ω j ^ 2 ≤ R) ∧
      (∃ aStar : κ → ℝ, ∃ bStar : ℝ,
        MapClusterPt (aStar, bStar) Filter.atTop (fun n ↦ (a n ω, b n ω))) ∧
      (∀ aStar : κ → ℝ, MapClusterPt aStar Filter.atTop (fun n ↦ a n ω) →
        aStar ⬝ᵥ (popCovMatrix (X 0) P *ᵥ aStar) = Var[Y 0; P]) ∧
      (∀ aStar : κ → ℝ, ∀ bStar : ℝ,
        MapClusterPt (aStar, bStar) Filter.atTop (fun n ↦ (a n ω, b n ω)) →
          aStar ⬝ᵥ (popCovMatrix (X 0) P *ᵥ aStar) = Var[Y 0; P] ∧
            bStar = (∫ ω', Y 0 ω' ∂P) - popMeanVec (X 0) P ⬝ᵥ aStar) := by
  have hcl := ae_mapClusterPt_kg_ellipsoid hindep hident hX2 hY2 hell hint
  have hS := ae_tendsto_sampleCovMatrix (pairwise_indep_fst hindep) (ident_fst hident) hX2
  have hV := ae_tendsto_sampleVariance_vec (pairwise_indep_snd hindep) (ident_snd hident) hY2
  have hμX := ae_tendsto_colSampleMean (pairwise_indep_fst hindep) (ident_fst hident)
    fun j ↦ (hX2 j).integrable one_le_two
  have hμY := ae_tendsto_sampleMean_vec (pairwise_indep_snd hindep) (ident_snd hident)
    (hY2.integrable one_le_two)
  filter_upwards [hcl, hS, hV, hμX, hμY, hell, hint] with ω ⟨hslope, hjoint⟩ hSω hVω hμXω hμYω
    hellω hintω
  obtain ⟨c, hc_pos, hray⟩ := eventually_rayleigh_of_tendsto_posDef hSω hCov
  have hV_le : ∀ᶠ n in Filter.atTop, sampleVariance (sampleVec Y n ω) ≤ Var[Y 0; P] + 1 :=
    (hVω.eventually (Iio_mem_nhds (lt_add_one _))).mono fun _ h ↦ h.le
  set R : ℝ := (Var[Y 0; P] + 1) / c
  have hR_nonneg : 0 ≤ R := div_nonneg (by linarith [variance_nonneg (Y 0) P]) hc_pos.le
  have hbdd : ∀ᶠ n in Filter.atTop, ∑ j : κ, a n ω j ^ 2 ≤ R := by
    filter_upwards [hray, hellω, hV_le] with n hn helln hVn
    rw [le_div_iff₀' hc_pos]
    calc c * ∑ j : κ, a n ω j ^ 2
        ≤ a n ω ⬝ᵥ (sampleCovMatrix (sampleDesign X n ω) *ᵥ a n ω) := hn (a n ω)
      _ = sampleVariance (sampleVec Y n ω) := helln
      _ ≤ Var[Y 0; P] + 1 := hVn
  set rA : ℝ := √R
  have hcoord : ∀ᶠ n in Filter.atTop, ∀ j : κ, a n ω j ∈ Set.Icc (-rA) rA := by
    filter_upwards [hbdd] with n hn j
    have hj_sq : a n ω j ^ 2 ≤ R :=
      (Finset.single_le_sum (fun l _ ↦ sq_nonneg (a n ω l)) (Finset.mem_univ j)).trans hn
    have habs : |a n ω j| ≤ rA := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hj_sq
    exact abs_le.mp habs
  have hμY_bdd : ∀ᶠ n in Filter.atTop,
      |sampleMean (sampleVec Y n ω)| ≤ |∫ ω', Y 0 ω' ∂P| + 1 := by
    have habs := (continuous_abs.tendsto _).comp hμYω
    exact (habs.eventually (Iio_mem_nhds (lt_add_one _))).mono fun _ h ↦ h.le
  have hμX_bdd : ∀ᶠ n in Filter.atTop,
      ∀ j : κ, |colSampleMean (sampleDesign X n ω) j| ≤ |popMeanVec (X 0) P j| + 1 := by
    refine Filter.eventually_all.mpr fun j ↦ ?_
    have hj := (continuous_abs.tendsto _).comp ((tendsto_pi_nhds.mp hμXω) j)
    exact (hj.eventually (Iio_mem_nhds (lt_add_one _))).mono fun _ h ↦ h.le
  set rB : ℝ := |∫ ω', Y 0 ω' ∂P| + 1 + (∑ j : κ, (|popMeanVec (X 0) P j| + 1)) * rA
  have hb_mem : ∀ᶠ n in Filter.atTop, b n ω ∈ Set.Icc (-rB) rB := by
    filter_upwards [hintω, hcoord, hμY_bdd, hμX_bdd] with n hbn han hyn hxn
    have hdot_le : |colSampleMean (sampleDesign X n ω) ⬝ᵥ a n ω| ≤
        (∑ j : κ, (|popMeanVec (X 0) P j| + 1)) * rA := by
      rw [dotProduct, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul]
      exact mul_le_mul (hxn j) (abs_le.mpr (han j)) (abs_nonneg _) (by positivity)
    have habs_b : |b n ω| ≤ rB := by
      rw [hbn]
      exact (abs_sub _ _).trans (add_le_add hyn hdot_le)
    exact abs_le.mp habs_b
  set K : Set ((κ → ℝ) × ℝ) :=
    (Set.univ.pi fun _ : κ ↦ Set.Icc (-rA) rA) ×ˢ Set.Icc (-rB) rB
  have hK_compact : IsCompact K :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_Icc
  have hev_K : ∀ᶠ n in Filter.atTop, (a n ω, b n ω) ∈ K := by
    filter_upwards [hcoord, hb_mem] with n han hbn
    exact ⟨fun j _ ↦ han j, hbn⟩
  obtain ⟨⟨aStar, bStar⟩, _, hcl_ab⟩ :=
    hK_compact.exists_mapClusterPt_of_frequently hev_K.frequently
  exact ⟨⟨R, hbdd⟩, ⟨aStar, bStar, hcl_ab⟩, hslope, hjoint⟩

/-- Direct connection to `IsKgMinimizer`: under positive definite predictor covariance, nonzero
response mean, and positive response variance, any sequence of estimators `(a, b)` that is
almost surely eventually an admissible Kling--Gupta minimizer (covering both nonzero and zero
cross-covariance regimes) is almost surely eventually bounded, admits at least one joint cluster
point, and has every cluster point on the asymptotic ellipsoid with mean-aligning intercept. -/
theorem ae_mapClusterPt_of_isKgMinimizer [Fintype κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → κ → ℝ} {Y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ X 0 ω j) 2 P) (hY2 : MemLp (Y 0) 2 P)
    (hCov : (popCovMatrix (X 0) P).PosDef) (hYmean : ∫ ω, Y 0 ω ∂P ≠ 0)
    (hYvar : 0 < Var[Y 0; P]) {a : ℕ → Ω → κ → ℝ} {b : ℕ → Ω → ℝ}
    (hmin : ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
      IsKgMinimizer (sampleDesign X n ω) (sampleVec Y n ω) (a n ω, b n ω)) :
    ∀ᵐ ω ∂P,
      (∃ R : ℝ, ∀ᶠ n in Filter.atTop, ∑ j : κ, a n ω j ^ 2 ≤ R) ∧
      (∃ aStar : κ → ℝ, ∃ bStar : ℝ,
        MapClusterPt (aStar, bStar) Filter.atTop (fun n ↦ (a n ω, b n ω))) ∧
      (∀ aStar : κ → ℝ, MapClusterPt aStar Filter.atTop (fun n ↦ a n ω) →
        aStar ⬝ᵥ (popCovMatrix (X 0) P *ᵥ aStar) = Var[Y 0; P]) ∧
      (∀ aStar : κ → ℝ, ∀ bStar : ℝ,
        MapClusterPt (aStar, bStar) Filter.atTop (fun n ↦ (a n ω, b n ω)) →
          aStar ⬝ᵥ (popCovMatrix (X 0) P *ᵥ aStar) = Var[Y 0; P] ∧
            bStar = (∫ ω', Y 0 ω' ∂P) - popMeanVec (X 0) P ⬝ᵥ aStar) := by
  have hfull := ae_eventually_fullRank_of_posDef (pairwise_indep_fst hindep) (ident_fst hident)
    hX2 hCov
  have hμY := ae_tendsto_sampleMean_vec (pairwise_indep_snd hindep) (ident_snd hident)
    (hY2.integrable one_le_two)
  have hVY := ae_tendsto_sampleVariance_vec (pairwise_indep_snd hindep) (ident_snd hident) hY2
  have hell : ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
      a n ω ⬝ᵥ (sampleCovMatrix (sampleDesign X n ω) *ᵥ a n ω) =
        sampleVariance (sampleVec Y n ω) := by
    filter_upwards [hfull, hμY, hVY, hmin] with ω hfullω hμYω hVYω hminω
    filter_upwards [hfullω, hμYω.eventually (isOpen_ne.mem_nhds hYmean),
      hVYω.eventually (isOpen_Ioi.mem_nhds hYvar), hminω] with n ⟨hX, h1⟩ hy_mean hy_var hmn
    have hvar := sampleVariance_of_isKgMinimizer hX h1 hy_mean hy_var hmn
    rwa [sampleVariance_linearPred] at hvar
  have hint : ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
      b n ω = sampleMean (sampleVec Y n ω) - colSampleMean (sampleDesign X n ω) ⬝ᵥ a n ω := by
    filter_upwards [hfull, hμY, hVY, hmin] with ω hfullω hμYω hVYω hminω
    filter_upwards [hfullω, hμYω.eventually (isOpen_ne.mem_nhds hYmean),
      hVYω.eventually (isOpen_Ioi.mem_nhds hYvar), hminω] with n ⟨hX, h1⟩ hy_mean hy_var hmn
    have : Nonempty (Fin n) := nonempty_of_ones_not_mem_range h1
    have hmean := sampleMean_of_isKgMinimizer hX h1 hy_mean hy_var hmn
    rw [sampleMean_linearPred] at hmean
    linarith
  exact ae_exists_and_forall_mapClusterPt_kg_ellipsoid hindep hident hX2 hY2 hCov hell hint

/-- Single-predictor accumulation characterization: if a sequence of scalar estimators `(a, b)`
almost surely eventually satisfies `|a n ω| = sampleStdDev y / sampleStdDev x` and
`b n ω = sampleMean y - sampleMean x * a n ω` under `0 < Var[x 0; P]`, then almost surely every
joint cluster point `(aStar, bStar)` satisfies
`aStar = ± √(Var[y 0; P] / Var[x 0; P])` and `bStar = (∫ ω, y 0 ω ∂P) - (∫ ω, x 0 ω ∂P) * aStar`.
-/
theorem ae_mapClusterPt_kg_single_pm {P : Measure Ω} [IsProbabilityMeasure P]
    {x y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (x i ω, y i ω)) (fun ω ↦ (x j ω, y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (x i ω, y i ω)) (fun ω ↦ (x 0 ω, y 0 ω)) P P)
    (hx2 : MemLp (x 0) 2 P) (hy2 : MemLp (y 0) 2 P) (hxvar : 0 < Var[x 0; P])
    {a b : ℕ → Ω → ℝ}
    (habs : ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
      |a n ω| = sampleStdDev (sampleVec y n ω) / sampleStdDev (sampleVec x n ω))
    (hint : ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
      b n ω = sampleMean (sampleVec y n ω) - sampleMean (sampleVec x n ω) * a n ω) :
    ∀ᵐ ω ∂P, ∀ aStar bStar : ℝ,
      MapClusterPt (aStar, bStar) Filter.atTop (fun n ↦ (a n ω, b n ω)) →
        (aStar = √(Var[y 0; P] / Var[x 0; P]) ∨ aStar = -√(Var[y 0; P] / Var[x 0; P])) ∧
          bStar = (∫ ω', y 0 ω' ∂P) - (∫ ω', x 0 ω' ∂P) * aStar := by
  have hsdx := ae_tendsto_sampleStdDev_vec (pairwise_indep_fst hindep) (ident_fst hident) hx2
  have hsdy := ae_tendsto_sampleStdDev_vec (pairwise_indep_snd hindep) (ident_snd hident) hy2
  have hμx := ae_tendsto_sampleMean_vec (pairwise_indep_fst hindep) (ident_fst hident)
    (hx2.integrable one_le_two)
  have hμy := ae_tendsto_sampleMean_vec (pairwise_indep_snd hindep) (ident_snd hident)
    (hy2.integrable one_le_two)
  filter_upwards [hsdx, hsdy, hμx, hμy, habs, hint] with ω hxω hyω hμxω hμyω habsω hintω
  intro aStar bStar hab
  have ha : MapClusterPt aStar Filter.atTop (fun n ↦ a n ω) :=
    hab.continuousAt_comp continuous_fst.continuousAt
  have habs_cl : MapClusterPt |aStar| Filter.atTop (fun n ↦ |a n ω|) :=
    ha.continuousAt_comp continuous_abs.continuousAt
  have hratio : Filter.Tendsto (fun n ↦ |a n ω|) Filter.atTop
      (nhds √(Var[y 0; P] / Var[x 0; P])) := by
    rw [Real.sqrt_div (variance_nonneg (y 0) P)]
    exact (hyω.div hxω (Real.sqrt_pos.mpr hxvar).ne').congr' (habsω.mono fun _ h ↦ h.symm)
  have ha_eq : |aStar| = √(Var[y 0; P] / Var[x 0; P]) :=
    mapClusterPt_eq_of_tendsto habs_cl hratio
  have hprod := mapClusterPt_prod_of_tendsto hab (hμxω.prodMk_nhds hμyω)
  have hcont : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.1.2 - (p.2.2 - p.2.1 * p.1.1) :=
    (continuous_snd.comp continuous_fst).sub
      ((continuous_snd.comp continuous_snd).sub
        ((continuous_fst.comp continuous_snd).mul (continuous_fst.comp continuous_fst)))
  have hcl_b : MapClusterPt (bStar - ((∫ ω', y 0 ω' ∂P) - (∫ ω', x 0 ω' ∂P) * aStar))
      Filter.atTop
      (fun n ↦ b n ω - (sampleMean (sampleVec y n ω) - sampleMean (sampleVec x n ω) * a n ω)) :=
    hprod.continuousAt_comp hcont.continuousAt
  have htend_b : Filter.Tendsto
      (fun n ↦ b n ω - (sampleMean (sampleVec y n ω) - sampleMean (sampleVec x n ω) * a n ω))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.congr' (hintω.mono fun _ h ↦ by dsimp only; rw [h, sub_self])
  exact ⟨(abs_eq (Real.sqrt_nonneg _)).mp ha_eq,
    sub_eq_zero.mp (mapClusterPt_eq_of_tendsto hcl_b htend_b)⟩

/-- Direct single-predictor minimizer corollary of `ae_mapClusterPt_kg_single_pm`: any sequence of
admissible single-predictor Kling--Gupta minimizers has all joint cluster points at
`aStar = ± √(Var[y 0; P] / Var[x 0; P])` and `bStar = (∫ ω, y 0 ω ∂P) - (∫ ω, x 0 ω ∂P) * aStar`.
-/
theorem ae_mapClusterPt_kg_single_of_isMinOn {P : Measure Ω} [IsProbabilityMeasure P]
    {x y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (x i ω, y i ω)) (fun ω ↦ (x j ω, y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (x i ω, y i ω)) (fun ω ↦ (x 0 ω, y 0 ω)) P P)
    (hx2 : MemLp (x 0) 2 P) (hy2 : MemLp (y 0) 2 P) (hxvar : 0 < Var[x 0; P])
    (hymean : ∫ ω, y 0 ω ∂P ≠ 0) (hyvar : 0 < Var[y 0; P]) {a b : ℕ → Ω → ℝ}
    (hmin : ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
      a n ω ≠ 0 ∧
        IsMinOn (fun θ' : ℝ × ℝ ↦
            klingGuptaLoss (fun i ↦ θ'.1 * sampleVec x n ω i + θ'.2) (sampleVec y n ω))
          {θ' | θ'.1 ≠ 0} (a n ω, b n ω)) :
    ∀ᵐ ω ∂P, ∀ aStar bStar : ℝ,
      MapClusterPt (aStar, bStar) Filter.atTop (fun n ↦ (a n ω, b n ω)) →
        (aStar = √(Var[y 0; P] / Var[x 0; P]) ∨ aStar = -√(Var[y 0; P] / Var[x 0; P])) ∧
          bStar = (∫ ω', y 0 ω' ∂P) - (∫ ω', x 0 ω' ∂P) * aStar := by
  have hVx := ae_tendsto_sampleVariance_vec (pairwise_indep_fst hindep) (ident_fst hident) hx2
  have hVy := ae_tendsto_sampleVariance_vec (pairwise_indep_snd hindep) (ident_snd hident) hy2
  have hμy := ae_tendsto_sampleMean_vec (pairwise_indep_snd hindep) (ident_snd hident)
    (hy2.integrable one_le_two)
  have habs : ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
      |a n ω| = sampleStdDev (sampleVec y n ω) / sampleStdDev (sampleVec x n ω) := by
    filter_upwards [hVx, hVy, hμy, hmin] with ω hVxω hVyω hμyω hminω
    filter_upwards [hVxω.eventually (isOpen_Ioi.mem_nhds hxvar),
      hVyω.eventually (isOpen_Ioi.mem_nhds hyvar),
      hμyω.eventually (isOpen_ne.mem_nhds hymean), hminω] with n hxn hyn hμn ⟨hane, hmn⟩
    have hσx : 0 < sampleStdDev (sampleVec x n ω) :=
      (sampleStdDev_pos_iff_sampleVariance_pos _).mpr hxn
    have hsd := sampleStdDev_of_isMinOn_klingGuptaLoss_affine hxn hμn hyn hane hmn
    rw [sampleStdDev_affine_pred] at hsd
    exact (eq_div_iff hσx.ne').mpr hsd
  have hint : ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
      b n ω = sampleMean (sampleVec y n ω) - sampleMean (sampleVec x n ω) * a n ω := by
    filter_upwards [hVx, hVy, hμy, hmin] with ω hVxω hVyω hμyω hminω
    filter_upwards [hVxω.eventually (isOpen_Ioi.mem_nhds hxvar),
      hVyω.eventually (isOpen_Ioi.mem_nhds hyvar),
      hμyω.eventually (isOpen_ne.mem_nhds hymean), hminω] with n hxn hyn hμn ⟨hane, hmn⟩
    have : Nonempty (Fin n) := nonempty_of_sampleVariance_pos hxn
    have hm := sampleMean_of_isMinOn_klingGuptaLoss_affine hxn hμn hyn hane hmn
    rw [sampleMean_affine_pred] at hm
    linarith
  exact ae_mapClusterPt_kg_single_pm hindep hident hx2 hy2 hxvar habs hint

end EllipsoidAccumulation

/-! ### Independent Test-Set Asymptotic Performance -/

section TestSetGeneral

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Type*} [Fintype κ]

/-- Population expectation of a linear prediction $Z(\omega) = \sum_j a_j X_j(\omega) + b$ under
a probability measure `P`. -/
theorem integral_linearPred_pop {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → κ → ℝ}
    (hXint : ∀ j, Integrable (fun ω ↦ X ω j) P) (a : κ → ℝ) (b : ℝ) :
    ∫ ω, ((∑ j : κ, a j * X ω j) + b) ∂P = popMeanVec X P ⬝ᵥ a + b := by
  have hterm : ∀ j : κ, Integrable (fun ω ↦ a j * X ω j) P := fun j ↦ (hXint j).const_mul (a j)
  rw [integral_add (integrable_finsetSum _ fun j _ ↦ hterm j) (integrable_const b),
    integral_finsetSum _ fun j _ ↦ hterm j, integral_const, probReal_univ, one_smul, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, popMeanVec_apply, mul_comm]

/-- Population variance of a linear prediction $Z(\omega) = \sum_j a_j X_j(\omega) + b$ equals
the covariance quadratic form $a^{\mathsf{T}} \mathrm{Var}[X]\, a$. -/
theorem variance_linearPred_pop {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → κ → ℝ}
    (hX2 : ∀ j, MemLp (fun ω ↦ X ω j) 2 P) (a : κ → ℝ) (b : ℝ) :
    Var[fun ω ↦ (∑ j : κ, a j * X ω j) + b; P] = a ⬝ᵥ (popCovMatrix X P *ᵥ a) := by
  have hm : AEStronglyMeasurable (fun ω ↦ ∑ j : κ, a j * X ω j) P :=
    Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ (hX2 j).aestronglyMeasurable.const_mul (a j)
  rw [variance_add_const hm b, popCovMatrix_quadForm hX2 a]

/-- Population covariance between a linear prediction $Z(\omega) = \sum_j a_j X_j(\omega) + b$
and response `Y` equals $a^{\mathsf{T}} \mathrm{Cov}(X, Y)$. -/
theorem covariance_linearPred_pop {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → κ → ℝ}
    {Y : Ω → ℝ} (hX2 : ∀ j, MemLp (fun ω ↦ X ω j) 2 P) (hY2 : MemLp Y 2 P)
    (a : κ → ℝ) (b : ℝ) :
    cov[fun ω ↦ (∑ j : κ, a j * X ω j) + b, Y; P] = a ⬝ᵥ popCrossCovVec X Y P := by
  have hsum_int : Integrable (fun ω ↦ ∑ j : κ, a j * X ω j) P :=
    (memLp_finset_sum_linear hX2 a).integrable one_le_two
  rw [covariance_add_const_left hsum_int b,
    covariance_fun_sum_left (fun j ↦ (hX2 j).const_mul (a j)) hY2, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [covariance_const_mul_left, popCrossCovVec_apply]

/-- Population Pearson correlation between a linear prediction
$Z(\omega) = \sum_j a_j X_j(\omega) + b$ and response `Y`. -/
theorem popCorr_linearPred_pop {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → κ → ℝ}
    {Y : Ω → ℝ} (hX2 : ∀ j, MemLp (fun ω ↦ X ω j) 2 P) (hY2 : MemLp Y 2 P) (a : κ → ℝ) (b : ℝ) :
    popCorr (fun ω ↦ (∑ j : κ, a j * X ω j) + b) Y P =
      (a ⬝ᵥ popCrossCovVec X Y P) / (√(a ⬝ᵥ (popCovMatrix X P *ᵥ a)) * √Var[Y; P]) := by
  rw [popCorr_eq_div_sqrt_mul_sqrt, covariance_linearPred_pop hX2 hY2 a b,
    variance_linearPred_pop hX2 a b]

/-- Almost-sure test-set sample mean convergence for any affine linear model with population
mean-aligning intercept `b = (∫ ω, Ytest 0 ω ∂P) - popMeanVec (Xtest 0) P ⬝ᵥ a`. -/
theorem ae_tendsto_test_sampleMean {P : Measure Ω} {Xtest : ℕ → Ω → κ → ℝ} {Ytest : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (Xtest i) (Xtest j) P)
    (hident : ∀ i, IdentDistrib (Xtest i) (Xtest 0) P P)
    (hXint : ∀ j, Integrable (fun ω ↦ Xtest 0 ω j) P) (a : κ → ℝ) {b : ℝ}
    (hb : b = (∫ ω, Ytest 0 ω ∂P) - popMeanVec (Xtest 0) P ⬝ᵥ a) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun k ↦ sampleMean (linearPred (sampleDesign Xtest k ω) a b))
      Filter.atTop (nhds (∫ ω, Ytest 0 ω ∂P)) := by
  filter_upwards [ae_tendsto_colSampleMean hindep hident hXint] with ω hμXω
  have hdot := ((continuous_fst.dotProduct continuous_snd).tendsto
    (popMeanVec (Xtest 0) P, a)).comp (hμXω.prodMk_nhds tendsto_const_nhds)
  have hadd := hdot.add (tendsto_const_nhds (x := b))
  have hlim : popMeanVec (Xtest 0) P ⬝ᵥ a + b = ∫ ω, Ytest 0 ω ∂P := by
    rw [hb]
    ring
  rw [hlim] at hadd
  refine hadd.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (by omega))
  exact (sampleMean_linearPred (sampleDesign Xtest k ω) a b).symm

/-- Almost-sure test-set sample standard deviation convergence for any affine linear model:
`sampleStdDev (linearPred (sampleDesign Xtest k ω) a b) →ᵃˢ`
`√(a ⬝ᵥ (popCovMatrix (Xtest 0) P *ᵥ a))`. -/
theorem ae_tendsto_test_sampleStdDev {P : Measure Ω} [IsProbabilityMeasure P]
    {Xtest : ℕ → Ω → κ → ℝ} (hindep : Pairwise fun i j ↦ IndepFun (Xtest i) (Xtest j) P)
    (hident : ∀ i, IdentDistrib (Xtest i) (Xtest 0) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ Xtest 0 ω j) 2 P) (a : κ → ℝ) (b : ℝ) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun k ↦ sampleStdDev (linearPred (sampleDesign Xtest k ω) a b))
      Filter.atTop (nhds √(a ⬝ᵥ (popCovMatrix (Xtest 0) P *ᵥ a))) := by
  filter_upwards [ae_tendsto_sampleCovMatrix hindep hident hX2] with ω hSω
  have hcont : Continuous fun S : Matrix κ κ ℝ ↦ √(a ⬝ᵥ (S *ᵥ a)) :=
    Real.continuous_sqrt.comp
      (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const))
  exact ((hcont.tendsto _).comp hSω).congr fun k ↦ by
    rw [Function.comp_apply, sampleStdDev_linearPred]

/-- Almost-sure test-set empirical correlation convergence for any nondegenerate affine linear
model (`0 < a ⬝ᵥ (popCovMatrix (Xtest 0) P *ᵥ a)` and `0 < Var[Ytest 0; P]`). -/
theorem ae_tendsto_test_empiricalCorrelation {P : Measure Ω} [IsProbabilityMeasure P]
    {Xtest : ℕ → Ω → κ → ℝ} {Ytest : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (Xtest i ω, Ytest i ω)) (fun ω ↦ (Xtest j ω, Ytest j ω)) P)
    (hident : ∀ i,
      IdentDistrib (fun ω ↦ (Xtest i ω, Ytest i ω)) (fun ω ↦ (Xtest 0 ω, Ytest 0 ω)) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ Xtest 0 ω j) 2 P) (hY2 : MemLp (Ytest 0) 2 P)
    {a : κ → ℝ} (ha_var : 0 < a ⬝ᵥ (popCovMatrix (Xtest 0) P *ᵥ a))
    (hYvar : 0 < Var[Ytest 0; P]) (b : ℝ) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun k ↦ empiricalCorrelation (linearPred (sampleDesign Xtest k ω) a b)
        (sampleVec Ytest k ω))
      Filter.atTop
      (nhds ((a ⬝ᵥ popCrossCovVec (Xtest 0) (Ytest 0) P) /
        (√(a ⬝ᵥ (popCovMatrix (Xtest 0) P *ᵥ a)) * √Var[Ytest 0; P]))) := by
  have hs := ae_tendsto_sampleCrossCovVec hindep hident hX2 hY2
  have hsdZ := ae_tendsto_test_sampleStdDev (pairwise_indep_fst hindep) (ident_fst hident) hX2 a b
  have hsdY := ae_tendsto_sampleStdDev_vec (pairwise_indep_snd hindep) (ident_snd hident) hY2
  have hden_ne : √(a ⬝ᵥ (popCovMatrix (Xtest 0) P *ᵥ a)) * √Var[Ytest 0; P] ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr ha_var).ne' (Real.sqrt_pos.mpr hYvar).ne'
  filter_upwards [hs, hsdZ, hsdY] with ω hsω hsdZω hsdYω
  have hnum := (((continuous_const (y := a)).dotProduct continuous_id).tendsto
    (popCrossCovVec (Xtest 0) (Ytest 0) P)).comp hsω
  simp only [id_eq] at hnum
  exact (hnum.div (hsdZω.mul hsdYω) hden_ne).congr fun k ↦ by
    rw [Pi.div_apply, Function.comp_apply, empiricalCorrelation_linearPred,
      sampleStdDev_linearPred]

/-- Unified almost-sure test-set MSE limit for any affine linear model with population
mean-aligning intercept `b = (∫ ω, Ytest 0 ω ∂P) - popMeanVec (Xtest 0) P ⬝ᵥ a`:
`sampleMSEVec (linearPred (sampleDesign Xtest k ω) a b) (sampleVec Ytest k ω) →ᵃˢ`
`Var[Ytest 0; P] - 2 * (a ⬝ᵥ popCrossCovVec (Xtest 0) (Ytest 0) P) +`
`a ⬝ᵥ (popCovMatrix (Xtest 0) P *ᵥ a)`. -/
theorem ae_tendsto_test_sampleMSEVec {P : Measure Ω} [IsProbabilityMeasure P]
    {Xtest : ℕ → Ω → κ → ℝ} {Ytest : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (Xtest i ω, Ytest i ω)) (fun ω ↦ (Xtest j ω, Ytest j ω)) P)
    (hident : ∀ i,
      IdentDistrib (fun ω ↦ (Xtest i ω, Ytest i ω)) (fun ω ↦ (Xtest 0 ω, Ytest 0 ω)) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ Xtest 0 ω j) 2 P) (hY2 : MemLp (Ytest 0) 2 P)
    (a : κ → ℝ) {b : ℝ} (hb : b = (∫ ω, Ytest 0 ω ∂P) - popMeanVec (Xtest 0) P ⬝ᵥ a) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun k ↦ sampleMSEVec (linearPred (sampleDesign Xtest k ω) a b) (sampleVec Ytest k ω))
      Filter.atTop
      (nhds (Var[Ytest 0; P] - 2 * (a ⬝ᵥ popCrossCovVec (Xtest 0) (Ytest 0) P) +
        a ⬝ᵥ (popCovMatrix (Xtest 0) P *ᵥ a))) := by
  have hμZ := ae_tendsto_test_sampleMean (pairwise_indep_fst hindep) (ident_fst hident)
    (fun j ↦ (hX2 j).integrable one_le_two) a hb
  have hμY := ae_tendsto_sampleMean_vec (pairwise_indep_snd hindep) (ident_snd hident)
    (hY2.integrable one_le_two)
  have hvarY := ae_tendsto_sampleVariance_vec (pairwise_indep_snd hindep) (ident_snd hident) hY2
  have hS := ae_tendsto_sampleCovMatrix (pairwise_indep_fst hindep) (ident_fst hident) hX2
  have hs := ae_tendsto_sampleCrossCovVec hindep hident hX2 hY2
  filter_upwards [hμZ, hμY, hvarY, hS, hs] with ω hμZω hμYω hvarYω hSω hsω
  have hbias := (hμZω.sub hμYω).pow 2
  have hquad := (((continuous_const (y := a)).dotProduct
    (continuous_id.matrix_mulVec (continuous_const (y := a)))).tendsto
    (popCovMatrix (Xtest 0) P)).comp hSω
  have hcross := (((continuous_const (y := a)).dotProduct continuous_id).tendsto
    (popCrossCovVec (Xtest 0) (Ytest 0) P)).comp hsω
  simp only [id_eq] at hquad hcross
  have hcomb :=
    ((hbias.add hquad).add hvarYω).sub ((tendsto_const_nhds (x := (2 : ℝ))).mul hcross)
  have hlim :
      ((∫ ω, Ytest 0 ω ∂P) - ∫ ω, Ytest 0 ω ∂P) ^ 2 +
          a ⬝ᵥ (popCovMatrix (Xtest 0) P *ᵥ a) + Var[Ytest 0; P] -
          2 * (a ⬝ᵥ popCrossCovVec (Xtest 0) (Ytest 0) P) =
        Var[Ytest 0; P] - 2 * (a ⬝ᵥ popCrossCovVec (Xtest 0) (Ytest 0) P) +
          a ⬝ᵥ (popCovMatrix (Xtest 0) P *ᵥ a) := by ring
  rw [hlim] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (by omega))
  rw [sampleMSEVec_eq_bias_sq_add_var_sub_cov, sampleVariance_linearPred,
    sampleCovariance_linearPred]
  rfl

/-- Unified almost-sure test-set Nash--Sutcliffe efficiency limit for any affine linear model
with population mean-aligning intercept under `0 < Var[Ytest 0; P]`. -/
theorem ae_tendsto_test_nse {P : Measure Ω} [IsProbabilityMeasure P]
    {Xtest : ℕ → Ω → κ → ℝ} {Ytest : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (Xtest i ω, Ytest i ω)) (fun ω ↦ (Xtest j ω, Ytest j ω)) P)
    (hident : ∀ i,
      IdentDistrib (fun ω ↦ (Xtest i ω, Ytest i ω)) (fun ω ↦ (Xtest 0 ω, Ytest 0 ω)) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ Xtest 0 ω j) 2 P) (hY2 : MemLp (Ytest 0) 2 P)
    (hYvar : 0 < Var[Ytest 0; P]) (a : κ → ℝ) {b : ℝ}
    (hb : b = (∫ ω, Ytest 0 ω ∂P) - popMeanVec (Xtest 0) P ⬝ᵥ a) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun k ↦ nashSutcliffeEfficiency (linearPred (sampleDesign Xtest k ω) a b)
        (sampleVec Ytest k ω))
      Filter.atTop
      (nhds (1 - (Var[Ytest 0; P] - 2 * (a ⬝ᵥ popCrossCovVec (Xtest 0) (Ytest 0) P) +
        a ⬝ᵥ (popCovMatrix (Xtest 0) P *ᵥ a)) / Var[Ytest 0; P])) := by
  have hmse := ae_tendsto_test_sampleMSEVec hindep hident hX2 hY2 a hb
  have hvar := ae_tendsto_sampleVariance_vec (pairwise_indep_snd hindep) (ident_snd hident) hY2
  filter_upwards [hmse, hvar] with ω hmseω hvarω
  exact (tendsto_const_nhds.sub (hmseω.div hvarω hYvar.ne')).congr fun k ↦ by
    rw [nashSutcliffeEfficiency_eq_one_sub_div_sampleVariance]
    rfl

/-- Unified almost-sure test-set Kling--Gupta loss limit for any nondegenerate affine linear
model with population mean-aligning intercept under `∫ ω, Ytest 0 ω ∂P ≠ 0` and
`0 < Var[Ytest 0; P]`. -/
theorem ae_tendsto_test_klingGuptaLoss {P : Measure Ω} [IsProbabilityMeasure P]
    {Xtest : ℕ → Ω → κ → ℝ} {Ytest : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (Xtest i ω, Ytest i ω)) (fun ω ↦ (Xtest j ω, Ytest j ω)) P)
    (hident : ∀ i,
      IdentDistrib (fun ω ↦ (Xtest i ω, Ytest i ω)) (fun ω ↦ (Xtest 0 ω, Ytest 0 ω)) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ Xtest 0 ω j) 2 P) (hY2 : MemLp (Ytest 0) 2 P)
    (hYvar : 0 < Var[Ytest 0; P]) (hYmean : ∫ ω, Ytest 0 ω ∂P ≠ 0) {a : κ → ℝ}
    (ha_var : 0 < a ⬝ᵥ (popCovMatrix (Xtest 0) P *ᵥ a)) {b : ℝ}
    (hb : b = (∫ ω, Ytest 0 ω ∂P) - popMeanVec (Xtest 0) P ⬝ᵥ a) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun k ↦ klingGuptaLoss (linearPred (sampleDesign Xtest k ω) a b) (sampleVec Ytest k ω))
      Filter.atTop
      (nhds ((1 - √(a ⬝ᵥ (popCovMatrix (Xtest 0) P *ᵥ a)) / √Var[Ytest 0; P]) ^ 2 +
        (1 - (a ⬝ᵥ popCrossCovVec (Xtest 0) (Ytest 0) P) /
          (√(a ⬝ᵥ (popCovMatrix (Xtest 0) P *ᵥ a)) * √Var[Ytest 0; P])) ^ 2)) := by
  have hμZ := ae_tendsto_test_sampleMean (pairwise_indep_fst hindep) (ident_fst hident)
    (fun j ↦ (hX2 j).integrable one_le_two) a hb
  have hμY := ae_tendsto_sampleMean_vec (pairwise_indep_snd hindep) (ident_snd hident)
    (hY2.integrable one_le_two)
  have hsdZ := ae_tendsto_test_sampleStdDev (pairwise_indep_fst hindep) (ident_fst hident) hX2 a b
  have hsdY := ae_tendsto_sampleStdDev_vec (pairwise_indep_snd hindep) (ident_snd hident) hY2
  have hcorr := ae_tendsto_test_empiricalCorrelation hindep hident hX2 hY2 ha_var hYvar b
  filter_upwards [hμZ, hμY, hsdZ, hsdY, hcorr] with ω hμZω hμYω hsdZω hsdYω hcorrω
  have hbias : Filter.Tendsto
      (fun k ↦ (1 - sampleMean (linearPred (sampleDesign Xtest k ω) a b) /
        sampleMean (sampleVec Ytest k ω)) ^ 2) Filter.atTop (nhds 0) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hμZω.div hμYω hYmean)).pow 2
    rwa [div_self hYmean, sub_self, zero_pow two_ne_zero] at h
  have hvar := ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (hsdZω.div hsdYω (Real.sqrt_pos.mpr hYvar).ne')).pow 2
  have hcor := ((tendsto_const_nhds (x := (1 : ℝ))).sub hcorrω).pow 2
  have hsum := (hbias.add hvar).add hcor
  rw [zero_add] at hsum
  exact hsum.congr fun k ↦ (klingGuptaLoss_eq_sum_sq _ _).symm

/-- Unified almost-sure test-set Kling--Gupta efficiency limit for any nondegenerate affine
linear model with population mean-aligning intercept under `∫ ω, Ytest 0 ω ∂P ≠ 0` and
`0 < Var[Ytest 0; P]`. -/
theorem ae_tendsto_test_klingGuptaEfficiency {P : Measure Ω} [IsProbabilityMeasure P]
    {Xtest : ℕ → Ω → κ → ℝ} {Ytest : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (Xtest i ω, Ytest i ω)) (fun ω ↦ (Xtest j ω, Ytest j ω)) P)
    (hident : ∀ i,
      IdentDistrib (fun ω ↦ (Xtest i ω, Ytest i ω)) (fun ω ↦ (Xtest 0 ω, Ytest 0 ω)) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ Xtest 0 ω j) 2 P) (hY2 : MemLp (Ytest 0) 2 P)
    (hYvar : 0 < Var[Ytest 0; P]) (hYmean : ∫ ω, Ytest 0 ω ∂P ≠ 0) {a : κ → ℝ}
    (ha_var : 0 < a ⬝ᵥ (popCovMatrix (Xtest 0) P *ᵥ a)) {b : ℝ}
    (hb : b = (∫ ω, Ytest 0 ω ∂P) - popMeanVec (Xtest 0) P ⬝ᵥ a) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun k ↦ klingGuptaEfficiency (linearPred (sampleDesign Xtest k ω) a b)
        (sampleVec Ytest k ω))
      Filter.atTop
      (nhds (1 - √((1 - √(a ⬝ᵥ (popCovMatrix (Xtest 0) P *ᵥ a)) / √Var[Ytest 0; P]) ^ 2 +
        (1 - (a ⬝ᵥ popCrossCovVec (Xtest 0) (Ytest 0) P) /
          (√(a ⬝ᵥ (popCovMatrix (Xtest 0) P *ᵥ a)) * √Var[Ytest 0; P])) ^ 2))) := by
  filter_upwards [ae_tendsto_test_klingGuptaLoss hindep hident hX2 hY2 hYvar hYmean ha_var hb]
    with ω hω
  exact (tendsto_const_nhds.sub ((Real.continuous_sqrt.tendsto _).comp hω)).congr fun k ↦ by
    rw [Function.comp_apply, klingGuptaEfficiency_def]

end TestSetGeneral

/-! ### Independent Test-Set Limits for Limiting OLS and Kling--Gupta Models -/

section TestSetOLSAndKG

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Type*} [Fintype κ]

section TestSetOLS

variable [DecidableEq κ]

/-- Almost-sure test-set MSE convergence for the limiting OLS model (valid in both nonzero and
zero cross-covariance regimes):
`sampleMSEVec →ᵃˢ Var[Ytest 0; P] * (1 - popOlsCorrZero (Xtest 0) (Ytest 0) P ^ 2)`. -/
theorem ae_tendsto_test_sampleMSEVec_ols {P : Measure Ω} [IsProbabilityMeasure P]
    {Xtest : ℕ → Ω → κ → ℝ} {Ytest : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (Xtest i ω, Ytest i ω)) (fun ω ↦ (Xtest j ω, Ytest j ω)) P)
    (hident : ∀ i,
      IdentDistrib (fun ω ↦ (Xtest i ω, Ytest i ω)) (fun ω ↦ (Xtest 0 ω, Ytest 0 ω)) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ Xtest 0 ω j) 2 P) (hY2 : MemLp (Ytest 0) 2 P)
    (hCov : (popCovMatrix (Xtest 0) P).PosDef) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun k ↦ sampleMSEVec
        (linearPred (sampleDesign Xtest k ω) (popOlsSlopeVec (Xtest 0) (Ytest 0) P)
          (popOlsInterceptVal (Xtest 0) (Ytest 0) P))
        (sampleVec Ytest k ω))
      Filter.atTop
      (nhds (Var[Ytest 0; P] * (1 - popOlsCorrZero (Xtest 0) (Ytest 0) P ^ 2))) := by
  have hgen := ae_tendsto_test_sampleMSEVec hindep hident hX2 hY2
    (popOlsSlopeVec (Xtest 0) (Ytest 0) P) (popOlsInterceptVal_def (Xtest 0) (Ytest 0) P)
  have hlim :
      Var[Ytest 0; P] -
          2 * (popOlsSlopeVec (Xtest 0) (Ytest 0) P ⬝ᵥ popCrossCovVec (Xtest 0) (Ytest 0) P) +
          popOlsSlopeVec (Xtest 0) (Ytest 0) P ⬝ᵥ
            (popCovMatrix (Xtest 0) P *ᵥ popOlsSlopeVec (Xtest 0) (Ytest 0) P) =
        Var[Ytest 0; P] * (1 - popOlsCorrZero (Xtest 0) (Ytest 0) P ^ 2) := by
    rw [dotProduct_comm, ← popOlsStdDev_sq hCov, ← popOlsStdDev_sq_eq_quadForm hCov,
      popOlsCorrZero_eq_div hCov]
    rcases eq_or_lt_of_le (variance_nonneg (Ytest 0) P) with h0 | hpos
    · have hσ0 : popOlsStdDev (Xtest 0) (Ytest 0) P = 0 := by
        have hle := popOlsStdDev_le_sqrt_variance hX2 hY2 hCov
        rw [← h0, Real.sqrt_zero] at hle
        exact le_antisymm hle (by rw [popOlsStdDev_def]; exact Real.sqrt_nonneg _)
      rw [← h0, hσ0]
      ring
    · have hsq : √Var[Ytest 0; P] ^ 2 = Var[Ytest 0; P] := Real.sq_sqrt hpos.le
      rw [div_pow, hsq]
      field_simp [hpos.ne']
      ring
  simpa only [hlim] using hgen

/-- Almost-sure test-set Nash--Sutcliffe efficiency convergence for the limiting OLS model (valid
in both nonzero and zero cross-covariance regimes):
`nashSutcliffeEfficiency →ᵃˢ popOlsCorrZero (Xtest 0) (Ytest 0) P ^ 2`. -/
theorem ae_tendsto_test_nse_ols {P : Measure Ω} [IsProbabilityMeasure P]
    {Xtest : ℕ → Ω → κ → ℝ} {Ytest : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (Xtest i ω, Ytest i ω)) (fun ω ↦ (Xtest j ω, Ytest j ω)) P)
    (hident : ∀ i,
      IdentDistrib (fun ω ↦ (Xtest i ω, Ytest i ω)) (fun ω ↦ (Xtest 0 ω, Ytest 0 ω)) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ Xtest 0 ω j) 2 P) (hY2 : MemLp (Ytest 0) 2 P)
    (hCov : (popCovMatrix (Xtest 0) P).PosDef) (hYvar : 0 < Var[Ytest 0; P]) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun k ↦ nashSutcliffeEfficiency
        (linearPred (sampleDesign Xtest k ω) (popOlsSlopeVec (Xtest 0) (Ytest 0) P)
          (popOlsInterceptVal (Xtest 0) (Ytest 0) P))
        (sampleVec Ytest k ω))
      Filter.atTop (nhds (popOlsCorrZero (Xtest 0) (Ytest 0) P ^ 2)) := by
  have hmse := ae_tendsto_test_sampleMSEVec_ols hindep hident hX2 hY2 hCov
  have hvar := ae_tendsto_sampleVariance_vec (pairwise_indep_snd hindep) (ident_snd hident) hY2
  filter_upwards [hmse, hvar] with ω hmseω hvarω
  have hlim : 1 - Var[Ytest 0; P] * (1 - popOlsCorrZero (Xtest 0) (Ytest 0) P ^ 2) /
      Var[Ytest 0; P] = popOlsCorrZero (Xtest 0) (Ytest 0) P ^ 2 := by
    field_simp [hYvar.ne']
    ring
  rw [← hlim]
  exact (tendsto_const_nhds.sub (hmseω.div hvarω hYvar.ne')).congr fun k ↦ by
    rw [nashSutcliffeEfficiency_eq_one_sub_div_sampleVariance]
    rfl

/-- Almost-sure test-set Kling--Gupta loss convergence for the limiting OLS model when
`popCrossCovVec (Xtest 0) (Ytest 0) P ≠ 0`, `0 < Var[Ytest 0; P]`, and `∫ ω, Ytest 0 ω ∂P ≠ 0`:
`klingGuptaLoss →ᵃˢ 2 * (1 - popOlsCorrZero (Xtest 0) (Ytest 0) P) ^ 2`. -/
theorem ae_tendsto_test_klingGuptaLoss_ols {P : Measure Ω} [IsProbabilityMeasure P]
    {Xtest : ℕ → Ω → κ → ℝ} {Ytest : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (Xtest i ω, Ytest i ω)) (fun ω ↦ (Xtest j ω, Ytest j ω)) P)
    (hident : ∀ i,
      IdentDistrib (fun ω ↦ (Xtest i ω, Ytest i ω)) (fun ω ↦ (Xtest 0 ω, Ytest 0 ω)) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ Xtest 0 ω j) 2 P) (hY2 : MemLp (Ytest 0) 2 P)
    (hCov : (popCovMatrix (Xtest 0) P).PosDef) (hYvar : 0 < Var[Ytest 0; P])
    (hYmean : ∫ ω, Ytest 0 ω ∂P ≠ 0) (hcross : popCrossCovVec (Xtest 0) (Ytest 0) P ≠ 0) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun k ↦ klingGuptaLoss
        (linearPred (sampleDesign Xtest k ω) (popOlsSlopeVec (Xtest 0) (Ytest 0) P)
          (popOlsInterceptVal (Xtest 0) (Ytest 0) P))
        (sampleVec Ytest k ω))
      Filter.atTop (nhds (2 * (1 - popOlsCorrZero (Xtest 0) (Ytest 0) P) ^ 2)) := by
  have hσ_pos : 0 < popOlsStdDev (Xtest 0) (Ytest 0) P := (popOlsStdDev_pos_iff hCov).mpr hcross
  have ha_var : 0 < popOlsSlopeVec (Xtest 0) (Ytest 0) P ⬝ᵥ
      (popCovMatrix (Xtest 0) P *ᵥ popOlsSlopeVec (Xtest 0) (Ytest 0) P) := by
    rw [← popOlsStdDev_sq_eq_quadForm hCov]
    exact sq_pos_of_pos hσ_pos
  have hgen := ae_tendsto_test_klingGuptaLoss hindep hident hX2 hY2 hYvar hYmean ha_var
    (popOlsInterceptVal_def (Xtest 0) (Ytest 0) P)
  have hsqrt : √(popOlsSlopeVec (Xtest 0) (Ytest 0) P ⬝ᵥ
      (popCovMatrix (Xtest 0) P *ᵥ popOlsSlopeVec (Xtest 0) (Ytest 0) P)) =
      popOlsStdDev (Xtest 0) (Ytest 0) P := by
    rw [← popOlsStdDev_sq_eq_quadForm hCov, Real.sqrt_sq hσ_pos.le]
  have hlim :
      (1 - √(popOlsSlopeVec (Xtest 0) (Ytest 0) P ⬝ᵥ
          (popCovMatrix (Xtest 0) P *ᵥ popOlsSlopeVec (Xtest 0) (Ytest 0) P)) /
          √Var[Ytest 0; P]) ^ 2 +
        (1 - (popOlsSlopeVec (Xtest 0) (Ytest 0) P ⬝ᵥ popCrossCovVec (Xtest 0) (Ytest 0) P) /
          (√(popOlsSlopeVec (Xtest 0) (Ytest 0) P ⬝ᵥ
            (popCovMatrix (Xtest 0) P *ᵥ popOlsSlopeVec (Xtest 0) (Ytest 0) P)) *
            √Var[Ytest 0; P])) ^ 2 =
        2 * (1 - popOlsCorrZero (Xtest 0) (Ytest 0) P) ^ 2 := by
    rw [hsqrt, dotProduct_comm, ← popOlsStdDev_sq hCov, popOlsCorrZero_eq_div hCov]
    have hσy_ne : √Var[Ytest 0; P] ≠ 0 := (Real.sqrt_pos.mpr hYvar).ne'
    field_simp [hσ_pos.ne', hσy_ne]
    ring
  simpa only [hlim] using hgen

/-- Almost-sure test-set Kling--Gupta efficiency convergence for the limiting OLS model when
`popCrossCovVec (Xtest 0) (Ytest 0) P ≠ 0`, `0 < Var[Ytest 0; P]`, and `∫ ω, Ytest 0 ω ∂P ≠ 0`:
`klingGuptaEfficiency →ᵃˢ √2 * popOlsCorrZero (Xtest 0) (Ytest 0) P + 1 - √2`. -/
theorem ae_tendsto_test_kge_ols {P : Measure Ω} [IsProbabilityMeasure P]
    {Xtest : ℕ → Ω → κ → ℝ} {Ytest : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (Xtest i ω, Ytest i ω)) (fun ω ↦ (Xtest j ω, Ytest j ω)) P)
    (hident : ∀ i,
      IdentDistrib (fun ω ↦ (Xtest i ω, Ytest i ω)) (fun ω ↦ (Xtest 0 ω, Ytest 0 ω)) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ Xtest 0 ω j) 2 P) (hY2 : MemLp (Ytest 0) 2 P)
    (hCov : (popCovMatrix (Xtest 0) P).PosDef) (hYvar : 0 < Var[Ytest 0; P])
    (hYmean : ∫ ω, Ytest 0 ω ∂P ≠ 0) (hcross : popCrossCovVec (Xtest 0) (Ytest 0) P ≠ 0) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun k ↦ klingGuptaEfficiency
        (linearPred (sampleDesign Xtest k ω) (popOlsSlopeVec (Xtest 0) (Ytest 0) P)
          (popOlsInterceptVal (Xtest 0) (Ytest 0) P))
        (sampleVec Ytest k ω))
      Filter.atTop (nhds (√2 * popOlsCorrZero (Xtest 0) (Ytest 0) P + 1 - √2)) := by
  have hle : popOlsCorrZero (Xtest 0) (Ytest 0) P ≤ 1 := popOlsCorrZero_le_one hX2 hY2 hCov
  have hlim : 1 - √(2 * (1 - popOlsCorrZero (Xtest 0) (Ytest 0) P) ^ 2) =
      √2 * popOlsCorrZero (Xtest 0) (Ytest 0) P + 1 - √2 := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq (sub_nonneg.mpr hle)]
    ring
  filter_upwards [ae_tendsto_test_klingGuptaLoss_ols hindep hident hX2 hY2 hCov hYvar hYmean
    hcross] with ω hω
  rw [← hlim]
  exact (tendsto_const_nhds.sub ((Real.continuous_sqrt.tendsto _).comp hω)).congr fun k ↦ by
    rw [Function.comp_apply, klingGuptaEfficiency_def]

end TestSetOLS

section TestSetKGNonzero

variable [DecidableEq κ]

/-- Almost-sure test-set MSE convergence for the limiting Kling--Gupta model in the nonzero
cross-covariance regime:
`sampleMSEVec →ᵃˢ 2 * Var[Ytest 0; P] * (1 - popOlsCorrZero (Xtest 0) (Ytest 0) P)`. -/
theorem ae_tendsto_test_sampleMSEVec_kg {P : Measure Ω} [IsProbabilityMeasure P]
    {Xtest : ℕ → Ω → κ → ℝ} {Ytest : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (Xtest i ω, Ytest i ω)) (fun ω ↦ (Xtest j ω, Ytest j ω)) P)
    (hident : ∀ i,
      IdentDistrib (fun ω ↦ (Xtest i ω, Ytest i ω)) (fun ω ↦ (Xtest 0 ω, Ytest 0 ω)) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ Xtest 0 ω j) 2 P) (hY2 : MemLp (Ytest 0) 2 P)
    (hCov : (popCovMatrix (Xtest 0) P).PosDef)
    (hcross : popCrossCovVec (Xtest 0) (Ytest 0) P ≠ 0) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun k ↦ sampleMSEVec
        (linearPred (sampleDesign Xtest k ω) (popKgSlopeVec (Xtest 0) (Ytest 0) P)
          (popKgInterceptVal (Xtest 0) (Ytest 0) P))
        (sampleVec Ytest k ω))
      Filter.atTop
      (nhds (2 * Var[Ytest 0; P] * (1 - popOlsCorrZero (Xtest 0) (Ytest 0) P))) := by
  have hgen := ae_tendsto_test_sampleMSEVec hindep hident hX2 hY2
    (popKgSlopeVec (Xtest 0) (Ytest 0) P) (popKgInterceptVal_def (Xtest 0) (Ytest 0) P)
  have hlim :
      Var[Ytest 0; P] -
          2 * (popKgSlopeVec (Xtest 0) (Ytest 0) P ⬝ᵥ popCrossCovVec (Xtest 0) (Ytest 0) P) +
          popKgSlopeVec (Xtest 0) (Ytest 0) P ⬝ᵥ
            (popCovMatrix (Xtest 0) P *ᵥ popKgSlopeVec (Xtest 0) (Ytest 0) P) =
        2 * Var[Ytest 0; P] * (1 - popOlsCorrZero (Xtest 0) (Ytest 0) P) := by
    rw [popKgSlopeVec_dotProduct_popCrossCovVec hCov hcross, popKgSlopeVec_quadForm hCov hcross,
      popOlsCorrZero_eq_div hCov]
    rcases eq_or_lt_of_le (variance_nonneg (Ytest 0) P) with h0 | hpos
    · rw [← h0, Real.sqrt_zero]
      ring
    · have hσy : √Var[Ytest 0; P] ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      have hterm :
          Var[Ytest 0; P] * (popOlsStdDev (Xtest 0) (Ytest 0) P / √Var[Ytest 0; P]) =
            √Var[Ytest 0; P] * popOlsStdDev (Xtest 0) (Ytest 0) P := by
        calc Var[Ytest 0; P] * (popOlsStdDev (Xtest 0) (Ytest 0) P / √Var[Ytest 0; P])
            = (√Var[Ytest 0; P] * √Var[Ytest 0; P]) *
                (popOlsStdDev (Xtest 0) (Ytest 0) P / √Var[Ytest 0; P]) := by
              rw [Real.mul_self_sqrt hpos.le]
          _ = √Var[Ytest 0; P] * popOlsStdDev (Xtest 0) (Ytest 0) P := by
              field_simp [hσy]
      linarith [hterm]
  simpa only [hlim] using hgen

/-- Almost-sure test-set Nash--Sutcliffe efficiency convergence for the limiting Kling--Gupta
model in the nonzero cross-covariance regime:
`nashSutcliffeEfficiency →ᵃˢ 2 * popOlsCorrZero (Xtest 0) (Ytest 0) P - 1`. -/
theorem ae_tendsto_test_nse_kg {P : Measure Ω} [IsProbabilityMeasure P]
    {Xtest : ℕ → Ω → κ → ℝ} {Ytest : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (Xtest i ω, Ytest i ω)) (fun ω ↦ (Xtest j ω, Ytest j ω)) P)
    (hident : ∀ i,
      IdentDistrib (fun ω ↦ (Xtest i ω, Ytest i ω)) (fun ω ↦ (Xtest 0 ω, Ytest 0 ω)) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ Xtest 0 ω j) 2 P) (hY2 : MemLp (Ytest 0) 2 P)
    (hCov : (popCovMatrix (Xtest 0) P).PosDef) (hYvar : 0 < Var[Ytest 0; P])
    (hcross : popCrossCovVec (Xtest 0) (Ytest 0) P ≠ 0) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun k ↦ nashSutcliffeEfficiency
        (linearPred (sampleDesign Xtest k ω) (popKgSlopeVec (Xtest 0) (Ytest 0) P)
          (popKgInterceptVal (Xtest 0) (Ytest 0) P))
        (sampleVec Ytest k ω))
      Filter.atTop (nhds (2 * popOlsCorrZero (Xtest 0) (Ytest 0) P - 1)) := by
  have hmse := ae_tendsto_test_sampleMSEVec_kg hindep hident hX2 hY2 hCov hcross
  have hvar := ae_tendsto_sampleVariance_vec (pairwise_indep_snd hindep) (ident_snd hident) hY2
  filter_upwards [hmse, hvar] with ω hmseω hvarω
  have hlim : 1 - 2 * Var[Ytest 0; P] * (1 - popOlsCorrZero (Xtest 0) (Ytest 0) P) /
      Var[Ytest 0; P] = 2 * popOlsCorrZero (Xtest 0) (Ytest 0) P - 1 := by
    field_simp [hYvar.ne']
    ring
  rw [← hlim]
  exact (tendsto_const_nhds.sub (hmseω.div hvarω hYvar.ne')).congr fun k ↦ by
    rw [nashSutcliffeEfficiency_eq_one_sub_div_sampleVariance]
    rfl

/-- Almost-sure test-set Kling--Gupta loss convergence for the limiting Kling--Gupta model in the
nonzero cross-covariance regime:
`klingGuptaLoss →ᵃˢ (1 - popOlsCorrZero (Xtest 0) (Ytest 0) P) ^ 2`. -/
theorem ae_tendsto_test_klingGuptaLoss_kg {P : Measure Ω} [IsProbabilityMeasure P]
    {Xtest : ℕ → Ω → κ → ℝ} {Ytest : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (Xtest i ω, Ytest i ω)) (fun ω ↦ (Xtest j ω, Ytest j ω)) P)
    (hident : ∀ i,
      IdentDistrib (fun ω ↦ (Xtest i ω, Ytest i ω)) (fun ω ↦ (Xtest 0 ω, Ytest 0 ω)) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ Xtest 0 ω j) 2 P) (hY2 : MemLp (Ytest 0) 2 P)
    (hCov : (popCovMatrix (Xtest 0) P).PosDef) (hYvar : 0 < Var[Ytest 0; P])
    (hYmean : ∫ ω, Ytest 0 ω ∂P ≠ 0) (hcross : popCrossCovVec (Xtest 0) (Ytest 0) P ≠ 0) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun k ↦ klingGuptaLoss
        (linearPred (sampleDesign Xtest k ω) (popKgSlopeVec (Xtest 0) (Ytest 0) P)
          (popKgInterceptVal (Xtest 0) (Ytest 0) P))
        (sampleVec Ytest k ω))
      Filter.atTop (nhds ((1 - popOlsCorrZero (Xtest 0) (Ytest 0) P) ^ 2)) := by
  have ha_var : 0 < popKgSlopeVec (Xtest 0) (Ytest 0) P ⬝ᵥ
      (popCovMatrix (Xtest 0) P *ᵥ popKgSlopeVec (Xtest 0) (Ytest 0) P) := by
    rw [popKgSlopeVec_quadForm hCov hcross]
    exact hYvar
  have hgen := ae_tendsto_test_klingGuptaLoss hindep hident hX2 hY2 hYvar hYmean ha_var
    (popKgInterceptVal_def (Xtest 0) (Ytest 0) P)
  have hlim :
      (1 - √(popKgSlopeVec (Xtest 0) (Ytest 0) P ⬝ᵥ
          (popCovMatrix (Xtest 0) P *ᵥ popKgSlopeVec (Xtest 0) (Ytest 0) P)) /
          √Var[Ytest 0; P]) ^ 2 +
        (1 - (popKgSlopeVec (Xtest 0) (Ytest 0) P ⬝ᵥ popCrossCovVec (Xtest 0) (Ytest 0) P) /
          (√(popKgSlopeVec (Xtest 0) (Ytest 0) P ⬝ᵥ
            (popCovMatrix (Xtest 0) P *ᵥ popKgSlopeVec (Xtest 0) (Ytest 0) P)) *
            √Var[Ytest 0; P])) ^ 2 =
        (1 - popOlsCorrZero (Xtest 0) (Ytest 0) P) ^ 2 := by
    rw [popKgSlopeVec_quadForm hCov hcross, popKgSlopeVec_dotProduct_popCrossCovVec hCov hcross,
      popOlsCorrZero_eq_div hCov]
    have hσy : √Var[Ytest 0; P] ≠ 0 := (Real.sqrt_pos.mpr hYvar).ne'
    field_simp [hσy]
    ring
  simpa only [hlim] using hgen

/-- Almost-sure test-set Kling--Gupta efficiency convergence for the limiting Kling--Gupta model
in the nonzero cross-covariance regime:
`klingGuptaEfficiency →ᵃˢ popOlsCorrZero (Xtest 0) (Ytest 0) P`. -/
theorem ae_tendsto_test_kge_kg {P : Measure Ω} [IsProbabilityMeasure P]
    {Xtest : ℕ → Ω → κ → ℝ} {Ytest : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (Xtest i ω, Ytest i ω)) (fun ω ↦ (Xtest j ω, Ytest j ω)) P)
    (hident : ∀ i,
      IdentDistrib (fun ω ↦ (Xtest i ω, Ytest i ω)) (fun ω ↦ (Xtest 0 ω, Ytest 0 ω)) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ Xtest 0 ω j) 2 P) (hY2 : MemLp (Ytest 0) 2 P)
    (hCov : (popCovMatrix (Xtest 0) P).PosDef) (hYvar : 0 < Var[Ytest 0; P])
    (hYmean : ∫ ω, Ytest 0 ω ∂P ≠ 0) (hcross : popCrossCovVec (Xtest 0) (Ytest 0) P ≠ 0) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun k ↦ klingGuptaEfficiency
        (linearPred (sampleDesign Xtest k ω) (popKgSlopeVec (Xtest 0) (Ytest 0) P)
          (popKgInterceptVal (Xtest 0) (Ytest 0) P))
        (sampleVec Ytest k ω))
      Filter.atTop (nhds (popOlsCorrZero (Xtest 0) (Ytest 0) P)) := by
  have hle : popOlsCorrZero (Xtest 0) (Ytest 0) P ≤ 1 := popOlsCorrZero_le_one hX2 hY2 hCov
  have hlim : 1 - √((1 - popOlsCorrZero (Xtest 0) (Ytest 0) P) ^ 2) =
      popOlsCorrZero (Xtest 0) (Ytest 0) P := by
    rw [Real.sqrt_sq (sub_nonneg.mpr hle)]
    ring
  filter_upwards [ae_tendsto_test_klingGuptaLoss_kg hindep hident hX2 hY2 hCov hYvar hYmean
    hcross] with ω hω
  rw [← hlim]
  exact (tendsto_const_nhds.sub ((Real.continuous_sqrt.tendsto _).comp hω)).congr fun k ↦ by
    rw [Function.comp_apply, klingGuptaEfficiency_def]

end TestSetKGNonzero

section TestSetKGZero

/-- Almost-sure test-set MSE convergence for any asymptotic ellipsoid limit `(aStar, bStar)` in
the zero cross-covariance regime: `sampleMSEVec →ᵃˢ 2 * Var[Ytest 0; P]`. -/
theorem ae_tendsto_test_sampleMSEVec_kg_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {Xtest : ℕ → Ω → κ → ℝ} {Ytest : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (Xtest i ω, Ytest i ω)) (fun ω ↦ (Xtest j ω, Ytest j ω)) P)
    (hident : ∀ i,
      IdentDistrib (fun ω ↦ (Xtest i ω, Ytest i ω)) (fun ω ↦ (Xtest 0 ω, Ytest 0 ω)) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ Xtest 0 ω j) 2 P) (hY2 : MemLp (Ytest 0) 2 P)
    (hcross0 : popCrossCovVec (Xtest 0) (Ytest 0) P = 0) {aStar : κ → ℝ} {bStar : ℝ}
    (haStar : aStar ⬝ᵥ (popCovMatrix (Xtest 0) P *ᵥ aStar) = Var[Ytest 0; P])
    (hbStar : bStar = (∫ ω, Ytest 0 ω ∂P) - popMeanVec (Xtest 0) P ⬝ᵥ aStar) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun k ↦ sampleMSEVec (linearPred (sampleDesign Xtest k ω) aStar bStar)
        (sampleVec Ytest k ω))
      Filter.atTop (nhds (2 * Var[Ytest 0; P])) := by
  have hgen := ae_tendsto_test_sampleMSEVec hindep hident hX2 hY2 aStar hbStar
  have hlim :
      Var[Ytest 0; P] - 2 * (aStar ⬝ᵥ popCrossCovVec (Xtest 0) (Ytest 0) P) +
          aStar ⬝ᵥ (popCovMatrix (Xtest 0) P *ᵥ aStar) = 2 * Var[Ytest 0; P] := by
    rw [hcross0, dotProduct_zero, haStar]
    ring
  simpa only [hlim] using hgen

/-- Almost-sure test-set Nash--Sutcliffe efficiency convergence for any asymptotic ellipsoid limit
`(aStar, bStar)` in the zero cross-covariance regime: `nashSutcliffeEfficiency →ᵃˢ -1`. -/
theorem ae_tendsto_test_nse_kg_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {Xtest : ℕ → Ω → κ → ℝ} {Ytest : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (Xtest i ω, Ytest i ω)) (fun ω ↦ (Xtest j ω, Ytest j ω)) P)
    (hident : ∀ i,
      IdentDistrib (fun ω ↦ (Xtest i ω, Ytest i ω)) (fun ω ↦ (Xtest 0 ω, Ytest 0 ω)) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ Xtest 0 ω j) 2 P) (hY2 : MemLp (Ytest 0) 2 P)
    (hYvar : 0 < Var[Ytest 0; P]) (hcross0 : popCrossCovVec (Xtest 0) (Ytest 0) P = 0)
    {aStar : κ → ℝ} {bStar : ℝ}
    (haStar : aStar ⬝ᵥ (popCovMatrix (Xtest 0) P *ᵥ aStar) = Var[Ytest 0; P])
    (hbStar : bStar = (∫ ω, Ytest 0 ω ∂P) - popMeanVec (Xtest 0) P ⬝ᵥ aStar) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun k ↦ nashSutcliffeEfficiency (linearPred (sampleDesign Xtest k ω) aStar bStar)
        (sampleVec Ytest k ω))
      Filter.atTop (nhds (-1 : ℝ)) := by
  have hmse := ae_tendsto_test_sampleMSEVec_kg_zero hindep hident hX2 hY2 hcross0 haStar hbStar
  have hvar := ae_tendsto_sampleVariance_vec (pairwise_indep_snd hindep) (ident_snd hident) hY2
  filter_upwards [hmse, hvar] with ω hmseω hvarω
  have hlim : 1 - 2 * Var[Ytest 0; P] / Var[Ytest 0; P] = (-1 : ℝ) := by
    field_simp [hYvar.ne']
    ring
  rw [← hlim]
  exact (tendsto_const_nhds.sub (hmseω.div hvarω hYvar.ne')).congr fun k ↦ by
    rw [nashSutcliffeEfficiency_eq_one_sub_div_sampleVariance]
    rfl

/-- Almost-sure test-set Kling--Gupta loss convergence for any asymptotic ellipsoid limit
`(aStar, bStar)` in the zero cross-covariance regime: `klingGuptaLoss →ᵃˢ 1`. -/
theorem ae_tendsto_test_klingGuptaLoss_kg_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {Xtest : ℕ → Ω → κ → ℝ} {Ytest : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (Xtest i ω, Ytest i ω)) (fun ω ↦ (Xtest j ω, Ytest j ω)) P)
    (hident : ∀ i,
      IdentDistrib (fun ω ↦ (Xtest i ω, Ytest i ω)) (fun ω ↦ (Xtest 0 ω, Ytest 0 ω)) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ Xtest 0 ω j) 2 P) (hY2 : MemLp (Ytest 0) 2 P)
    (hYvar : 0 < Var[Ytest 0; P]) (hYmean : ∫ ω, Ytest 0 ω ∂P ≠ 0)
    (hcross0 : popCrossCovVec (Xtest 0) (Ytest 0) P = 0) {aStar : κ → ℝ} {bStar : ℝ}
    (haStar : aStar ⬝ᵥ (popCovMatrix (Xtest 0) P *ᵥ aStar) = Var[Ytest 0; P])
    (hbStar : bStar = (∫ ω, Ytest 0 ω ∂P) - popMeanVec (Xtest 0) P ⬝ᵥ aStar) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun k ↦ klingGuptaLoss (linearPred (sampleDesign Xtest k ω) aStar bStar)
        (sampleVec Ytest k ω))
      Filter.atTop (nhds (1 : ℝ)) := by
  have ha_var : 0 < aStar ⬝ᵥ (popCovMatrix (Xtest 0) P *ᵥ aStar) := by
    rw [haStar]
    exact hYvar
  have hgen := ae_tendsto_test_klingGuptaLoss hindep hident hX2 hY2 hYvar hYmean ha_var hbStar
  have hlim :
      (1 - √(aStar ⬝ᵥ (popCovMatrix (Xtest 0) P *ᵥ aStar)) / √Var[Ytest 0; P]) ^ 2 +
        (1 - (aStar ⬝ᵥ popCrossCovVec (Xtest 0) (Ytest 0) P) /
          (√(aStar ⬝ᵥ (popCovMatrix (Xtest 0) P *ᵥ aStar)) * √Var[Ytest 0; P])) ^ 2 = 1 := by
    rw [haStar, hcross0, dotProduct_zero, zero_div, div_self (Real.sqrt_pos.mpr hYvar).ne']
    norm_num
  simpa only [hlim] using hgen

/-- Almost-sure test-set Kling--Gupta efficiency convergence for any asymptotic ellipsoid limit
`(aStar, bStar)` in the zero cross-covariance regime: `klingGuptaEfficiency →ᵃˢ 0`. -/
theorem ae_tendsto_test_kge_kg_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {Xtest : ℕ → Ω → κ → ℝ} {Ytest : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (Xtest i ω, Ytest i ω)) (fun ω ↦ (Xtest j ω, Ytest j ω)) P)
    (hident : ∀ i,
      IdentDistrib (fun ω ↦ (Xtest i ω, Ytest i ω)) (fun ω ↦ (Xtest 0 ω, Ytest 0 ω)) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ Xtest 0 ω j) 2 P) (hY2 : MemLp (Ytest 0) 2 P)
    (hYvar : 0 < Var[Ytest 0; P]) (hYmean : ∫ ω, Ytest 0 ω ∂P ≠ 0)
    (hcross0 : popCrossCovVec (Xtest 0) (Ytest 0) P = 0) {aStar : κ → ℝ} {bStar : ℝ}
    (haStar : aStar ⬝ᵥ (popCovMatrix (Xtest 0) P *ᵥ aStar) = Var[Ytest 0; P])
    (hbStar : bStar = (∫ ω, Ytest 0 ω ∂P) - popMeanVec (Xtest 0) P ⬝ᵥ aStar) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun k ↦ klingGuptaEfficiency (linearPred (sampleDesign Xtest k ω) aStar bStar)
        (sampleVec Ytest k ω))
      Filter.atTop (nhds (0 : ℝ)) := by
  filter_upwards [ae_tendsto_test_klingGuptaLoss_kg_zero hindep hident hX2 hY2 hYvar hYmean
    hcross0 haStar hbStar] with ω hω
  have hlim : (1 : ℝ) - √1 = 0 := by norm_num
  rw [← hlim]
  exact (tendsto_const_nhds.sub ((Real.continuous_sqrt.tendsto _).comp hω)).congr fun k ↦ by
    rw [Function.comp_apply, klingGuptaEfficiency_def]

end TestSetKGZero

end TestSetOLSAndKG

end Papers.arxiv_2606_09391
