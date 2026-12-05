module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junghyun Lee, Sanghwa Kim, Yassir Jedra,
   Alexandre Proutière, Se-Young Yun, "Instance-Optimal Estimation with Multiple LLM Judges on a
   Budget", arXiv:2605.23362 (v1), https://arxiv.org/abs/2605.23362v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23362.BetaPerturbation

import Mathlib.Probability.Kernel.Composition.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Gaussian Bandit Trajectory Radon–Nikodym Likelihood Factorization

Shared Radon–Nikodym likelihood ratio infrastructure for the Gaussian minimax lower bounds in
`906Gaussian.tex` and `907Proof-Gaussian.tex`:

1. **Trajectory and run likelihood ratios**: `gaussStepLogLik`, `gaussPrefixLogLik`,
   `trajPrefixMeasure_gaussianScoreEnv_eq_withDensity`,
   `trajMeasure_gaussianScoreEnv_eq_withDensity`, `runMeasure_gaussianScoreEnv_eq_withDensity`.
2. **Measurable score-parameterized Markov kernels**: `gaussTrajKernel` and `gaussRunKernel`.
3. **Sufficient statistics & score identities**: `gaussCoordPrec`, `gaussCoordWeightedSum`,
   `gaussCoordScore`, `gaussPrefixLogLik_zero_eq`, and `gaussPrefixLogLik_update`.

## Source correspondence

- `907Proof-Gaussian.tex`: exponential
  likelihood factorization of `trajMeasure alg (gaussianScoreEnv s σ)` across adaptive trajectories.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_23362

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

/-! ### 1. Gaussian step and prefix log-likelihood ratios -/

/-- Single-step Gaussian log-likelihood ratio between score vectors `s` and `s₀` under noise
standard-deviation profile `σ`. -/
noncomputable def gaussStepLogLik {K J : ℕ} (σ : Fin K → Fin J → ℝ) (s₀ s : Fin K → ℝ) :
    QueryAct K J × ℝ → ℝ
  | (.query k j, x) =>
      (2 * (x - s₀ k) * (s k - s₀ k) - (s k - s₀ k) ^ 2) / (2 * (σ k j) ^ 2)
  | (.abstain, _) => 0

lemma gaussStepLogLik_eq_sum {K J : ℕ} (σ : Fin K → Fin J → ℝ) (s₀ s : Fin K → ℝ)
    (step : QueryAct K J × ℝ) :
    gaussStepLogLik σ s₀ s step = ∑ k : Fin K, ∑ j : Fin J,
      if step.1 = QueryAct.query k j then
        (2 * (step.2 - s₀ k) * (s k - s₀ k) - (s k - s₀ k) ^ 2) / (2 * (σ k j) ^ 2)
      else 0 := by
  rcases step with ⟨a, x⟩
  cases a with
  | abstain => simp [gaussStepLogLik]
  | query k₀ j₀ =>
      rw [gaussStepLogLik, Finset.sum_eq_single k₀, Finset.sum_eq_single j₀]
      · simp
      · intro j _ hj; simp [hj.symm]
      · intro hj; exact absurd (Finset.mem_univ j₀) hj
      · intro k _ hk; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hk.symm]
      · intro hk; exact absurd (Finset.mem_univ k₀) hk

lemma measurable_gaussStepLogLik_uncurry {K J : ℕ} (σ : Fin K → Fin J → ℝ) (s₀ : Fin K → ℝ) :
    Measurable (fun p : (Fin K → ℝ) × (QueryAct K J × ℝ) ↦ gaussStepLogLik σ s₀ p.1 p.2) := by
  simp_rw [funext fun p : (Fin K → ℝ) × (QueryAct K J × ℝ) ↦ gaussStepLogLik_eq_sum σ s₀ p.1 p.2]
  refine Finset.measurable_sum Finset.univ fun k _ ↦
    Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  have hm1 : Measurable fun p : (Fin K → ℝ) × (QueryAct K J × ℝ) ↦ p.2.1 :=
    measurable_fst.comp measurable_snd
  have hmx : Measurable fun p : (Fin K → ℝ) × (QueryAct K J × ℝ) ↦ p.2.2 :=
    measurable_snd.comp measurable_snd
  have hms : Measurable fun p : (Fin K → ℝ) × (QueryAct K J × ℝ) ↦ p.1 k :=
    (measurable_pi_apply k).comp measurable_fst
  have hnum : Measurable fun p : (Fin K → ℝ) × (QueryAct K J × ℝ) ↦
      (2 * (p.2.2 - s₀ k) * (p.1 k - s₀ k) - (p.1 k - s₀ k) ^ 2) / (2 * (σ k j) ^ 2) :=
    ((((measurable_const.mul (hmx.sub_const (s₀ k))).mul (hms.sub_const (s₀ k))).sub
      ((hms.sub_const (s₀ k)).pow_const 2))).div_const _
  exact Measurable.ite (hm1 (MeasurableSet.singleton (QueryAct.query k j))) hnum measurable_const

lemma measurable_gaussStepLogLik {K J : ℕ} (σ : Fin K → Fin J → ℝ) (s₀ s : Fin K → ℝ) :
    Measurable (gaussStepLogLik σ s₀ s) :=
  (measurable_gaussStepLogLik_uncurry σ s₀).comp (measurable_const.prodMk measurable_id)

/-- Cumulative `t`-round Gaussian log-likelihood ratio between `s` and `s₀`. -/
noncomputable def gaussPrefixLogLik {K J : ℕ} (σ : Fin K → Fin J → ℝ) (s₀ s : Fin K → ℝ)
    {t : ℕ} (h : Hist K J t) : ℝ :=
  ∑ i : Fin t, gaussStepLogLik σ s₀ s (h i)

@[simp]
lemma gaussPrefixLogLik_zero {K J : ℕ} (σ : Fin K → Fin J → ℝ) (s₀ s : Fin K → ℝ)
    (h : Hist K J 0) : gaussPrefixLogLik σ s₀ s h = 0 := by
  simp [gaussPrefixLogLik]

lemma gaussPrefixLogLik_snocHist {K J t : ℕ} (σ : Fin K → Fin J → ℝ) (s₀ s : Fin K → ℝ)
    (h : Hist K J t) (step : QueryAct K J × ℝ) :
    gaussPrefixLogLik σ s₀ s (snocHist (h, step)) =
      gaussPrefixLogLik σ s₀ s h + gaussStepLogLik σ s₀ s step := by
  rw [gaussPrefixLogLik, gaussPrefixLogLik, Fin.sum_univ_castSucc]
  simp [snocHist_castSucc, snocHist_last]

lemma measurable_gaussPrefixLogLik_uncurry {K J t : ℕ} (σ : Fin K → Fin J → ℝ) (s₀ : Fin K → ℝ) :
    Measurable (fun p : (Fin K → ℝ) × Hist K J t ↦ gaussPrefixLogLik σ s₀ p.1 p.2) := by
  unfold gaussPrefixLogLik
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  exact (measurable_gaussStepLogLik_uncurry σ s₀).comp
    (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

lemma measurable_gaussPrefixLogLik {K J t : ℕ} (σ : Fin K → Fin J → ℝ) (s₀ s : Fin K → ℝ) :
    Measurable (gaussPrefixLogLik σ s₀ s : Hist K J t → ℝ) :=
  (measurable_gaussPrefixLogLik_uncurry σ s₀).comp (measurable_const.prodMk measurable_id)

/-! ### 2. Exact Radon–Nikodym density of `trajMeasure` and `runMeasure` -/

/-- Exact Radon–Nikodym density between univariate Gaussians of equal positive variance. -/
lemma gaussianReal_eq_withDensity_of_same_var (m₀ m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal m v = (gaussianReal m₀ v).withDensity fun x ↦
      ENNReal.ofReal (Real.exp ((2 * (x - m₀) * (m - m₀) - (m - m₀) ^ 2) / (2 * (v : ℝ)))) := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  rw [gaussianReal_of_var_ne_zero m hv, gaussianReal_of_var_ne_zero m₀ hv,
    ← withDensity_mul _ (measurable_gaussianPDF m₀ v)
      (((by fun_prop : Measurable _).exp).ennreal_ofReal)]
  congr 1; funext x
  simp only [Pi.mul_apply, gaussianPDF_def]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg m₀ v x)]
  congr 1
  simp only [gaussianPDFReal_def, mul_assoc, ← Real.exp_add]
  congr 2
  rw [← add_div, div_left_inj₀ (by positivity)]
  ring

private lemma obsKernel_gaussianScoreEnv_eq_withDensity {K J : ℕ} {σ : Fin K → Fin J → ℝ}
    (hσ : ∀ k j, 0 < σ k j) (s₀ s : Fin K → ℝ) (a : QueryAct K J) :
    obsKernel (gaussianScoreEnv s σ) a = (obsKernel (gaussianScoreEnv s₀ σ) a).withDensity
      fun x ↦ ENNReal.ofReal (Real.exp (gaussStepLogLik σ s₀ s (a, x))) := by
  cases a with
  | abstain =>
      simp only [obsKernel_abstain, gaussStepLogLik, Real.exp_zero, ENNReal.ofReal_one]
      exact withDensity_one.symm
  | query k j =>
      let v : ℝ≥0 := ⟨(σ k j) ^ 2, sq_nonneg (σ k j)⟩
      have hv : v ≠ 0 := by
        intro h; exact pow_ne_zero 2 (hσ k j).ne' (congrArg NNReal.toReal h)
      have hv_coe : (v : ℝ) = (σ k j) ^ 2 := rfl
      rw [obsKernel_query, obsKernel_query, gaussianScoreEnv_apply, gaussianScoreEnv_apply,
        gaussianReal_eq_withDensity_of_same_var (s₀ k) (s k) hv, hv_coe]
      rfl

/-- Prefix trajectory law under `gaussianScoreEnv s σ` as an exponential `withDensity` tilt of the
trajectory law under `gaussianScoreEnv s₀ σ`. -/
theorem trajPrefixMeasure_gaussianScoreEnv_eq_withDensity {K J T : ℕ}
    (alg : SequentialAlgorithm K J T) {σ : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ k j)
    (s₀ s : Fin K → ℝ) :
    ∀ (t : ℕ) (ht : t ≤ T),
      trajPrefixMeasure alg (gaussianScoreEnv s σ) t ht =
        (trajPrefixMeasure alg (gaussianScoreEnv s₀ σ) t ht).withDensity
          fun h ↦ ENNReal.ofReal (Real.exp (gaussPrefixLogLik σ s₀ s h))
  | 0, _ => by
      simp only [trajPrefixMeasure_zero, gaussPrefixLogLik_zero, Real.exp_zero, ENNReal.ofReal_one]
      exact withDensity_one.symm
  | t + 1, ht => by
      have ht' : t ≤ T := Nat.le_of_succ_le ht
      let μ₀ := trajPrefixMeasure alg (gaussianScoreEnv s₀ σ) t ht'
      let κ₀ := stepKernel alg (gaussianScoreEnv s₀ σ) ⟨t, ht⟩
      let κ₁ := stepKernel alg (gaussianScoreEnv s σ) ⟨t, ht⟩
      have _ : IsMarkovKernel κ₀ := instIsMarkovKernelStepKernel alg _ ⟨t, ht⟩
      have _ : IsMarkovKernel κ₁ := instIsMarkovKernelStepKernel alg _ ⟨t, ht⟩
      let f₀ : Hist K J t → ℝ≥0∞ :=
        fun h ↦ ENNReal.ofReal (Real.exp (gaussPrefixLogLik σ s₀ s h))
      let g : Hist K J t → QueryAct K J × ℝ → ℝ≥0∞ :=
        fun _ step ↦ ENNReal.ofReal (Real.exp (gaussStepLogLik σ s₀ s step))
      have hf₀ : Measurable f₀ :=
        ((measurable_gaussPrefixLogLik σ s₀ s).exp).ennreal_ofReal
      have hg : Measurable (Function.uncurry g) :=
        ((measurable_gaussStepLogLik σ s₀ s).comp measurable_snd).exp.ennreal_ofReal
      have hκ_eq : κ₀.withDensity g = κ₁ := by
        ext h : 1
        rw [Kernel.withDensity_apply _ hg]
        dsimp only [κ₀, κ₁]
        rw [stepKernel_apply, stepKernel_apply]
        have hobs_meas : Measurable (fun (a : QueryAct K J) (x : ℝ) ↦
            ENNReal.ofReal (Real.exp (gaussStepLogLik σ s₀ s (a, x)))).uncurry :=
          (((measurable_gaussStepLogLik σ s₀ s).comp
            (measurable_fst.prodMk measurable_snd)).exp).ennreal_ofReal
        have hobs_ker : (obsKernel (gaussianScoreEnv s₀ σ)).withDensity
            (fun a x ↦ ENNReal.ofReal (Real.exp (gaussStepLogLik σ s₀ s (a, x)))) =
            obsKernel (gaussianScoreEnv s σ) := by
          ext a : 1
          rw [Kernel.withDensity_apply _ hobs_meas]
          exact (obsKernel_gaussianScoreEnv_eq_withDensity hσ s₀ s a).symm
        have _ : IsSFiniteKernel ((obsKernel (gaussianScoreEnv s₀ σ)).withDensity
            (fun a x ↦ ENNReal.ofReal (Real.exp (gaussStepLogLik σ s₀ s (a, x))))) := by
          rw [hobs_ker]; infer_instance
        have hcomp := (Measure.compProd_withDensity (μ := alg.policy ⟨t, ht⟩ h)
          (κ := obsKernel (gaussianScoreEnv s₀ σ)) hobs_meas).symm
        rw [hobs_ker] at hcomp
        exact hcomp
      have _ : IsSFiniteKernel (κ₀.withDensity g) := by rw [hκ_eq]; infer_instance
      rw [trajPrefixMeasure_succ, trajPrefixMeasure_succ,
        trajPrefixMeasure_gaussianScoreEnv_eq_withDensity alg hσ s₀ s t ht']
      change ((μ₀.withDensity f₀) ⊗ₘ κ₁).map snocHist =
        ((μ₀ ⊗ₘ κ₀).map snocHist).withDensity _
      rw [← hκ_eq, Measure.withDensity_compProd_withDensity hf₀ hg, ← coe_snocHistEquiv K J t,
        MeasurableEquiv.map_withDensity]
      rw [coe_snocHistEquiv]
      refine withDensity_congr_ae (Filter.Eventually.of_forall fun h' ↦ ?_)
      have hpre : snocHist ((snocHistEquiv K J t).symm h') = h' := by
        rw [← coe_snocHistEquiv K J t, (snocHistEquiv K J t).apply_symm_apply]
      dsimp only [f₀, g]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
        ← gaussPrefixLogLik_snocHist, hpre]

/-- Full `T`-round trajectory law `trajMeasure alg (gaussianScoreEnv s σ)` as an exponential
`withDensity` tilt of `trajMeasure alg (gaussianScoreEnv s₀ σ)`. -/
theorem trajMeasure_gaussianScoreEnv_eq_withDensity {K J T : ℕ}
    (alg : SequentialAlgorithm K J T) {σ : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ k j)
    (s₀ s : Fin K → ℝ) :
    trajMeasure alg (gaussianScoreEnv s σ) =
      (trajMeasure alg (gaussianScoreEnv s₀ σ)).withDensity
        fun h ↦ ENNReal.ofReal (Real.exp (gaussPrefixLogLik σ s₀ s h)) := by
  rw [trajMeasure_def, trajMeasure_def]
  exact trajPrefixMeasure_gaussianScoreEnv_eq_withDensity alg hσ s₀ s T le_rfl

/-- Full `(history, estimate)` run law `runMeasure alg (gaussianScoreEnv s σ)` as an exponential
`withDensity` tilt of `runMeasure alg (gaussianScoreEnv s₀ σ)`. -/
theorem runMeasure_gaussianScoreEnv_eq_withDensity {K J T : ℕ}
    (alg : SequentialAlgorithm K J T) {σ : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ k j)
    (s₀ s : Fin K → ℝ) :
    runMeasure alg (gaussianScoreEnv s σ) =
      (runMeasure alg (gaussianScoreEnv s₀ σ)).withDensity
        fun ω ↦ ENNReal.ofReal (Real.exp (gaussPrefixLogLik σ s₀ s ω.1)) := by
  rw [runMeasure_def, runMeasure_def, trajMeasure_gaussianScoreEnv_eq_withDensity alg hσ s₀ s,
    Measure.withDensity_compProd (((measurable_gaussPrefixLogLik σ s₀ s).exp).ennreal_ofReal)]

/-! ### 3. Measurable Markov kernels in `s : Fin K → ℝ` -/

/-- Trajectory distribution `s ↦ trajMeasure alg (gaussianScoreEnv s σ)` packaged as a Markov
kernel. -/
noncomputable def gaussTrajKernel {K J T : ℕ} (alg : SequentialAlgorithm K J T)
    {σ : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ k j) : Kernel (Fin K → ℝ) (Hist K J T) where
  toFun s := trajMeasure alg (gaussianScoreEnv s σ)
  measurable' := Measure.measurable_of_measurable_coe _ fun A hA ↦ by
    classical
    have hfun : (fun s : Fin K → ℝ ↦ trajMeasure alg (gaussianScoreEnv s σ) A) =
        fun s ↦ ∫⁻ h : Hist K J T,
          (if h ∈ A then ENNReal.ofReal (Real.exp (gaussPrefixLogLik σ 0 s h)) else 0)
            ∂(trajMeasure alg (gaussianScoreEnv 0 σ)) := by
      funext s
      rw [trajMeasure_gaussianScoreEnv_eq_withDensity alg hσ 0 s, withDensity_apply _ hA,
        ← lintegral_indicator hA]
      exact lintegral_congr fun h ↦ by by_cases hh : h ∈ A <;> simp [hh]
    rw [hfun]
    have hm : Measurable (fun p : Hist K J T × (Fin K → ℝ) ↦
        if p.1 ∈ A then ENNReal.ofReal (Real.exp (gaussPrefixLogLik σ 0 p.2 p.1)) else 0) :=
      Measurable.ite (measurable_fst hA)
        (((measurable_gaussPrefixLogLik_uncurry σ 0).comp measurable_swap).exp.ennreal_ofReal)
        measurable_const
    exact hm.lintegral_prod_left'

@[simp]
lemma gaussTrajKernel_apply {K J T : ℕ} (alg : SequentialAlgorithm K J T)
    {σ : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ k j) (s : Fin K → ℝ) :
    gaussTrajKernel alg hσ s = trajMeasure alg (gaussianScoreEnv s σ) := by rfl

instance instIsMarkovKernelGaussTrajKernel {K J T : ℕ} (alg : SequentialAlgorithm K J T)
    {σ : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ k j) :
    IsMarkovKernel (gaussTrajKernel alg hσ) where
  isProbabilityMeasure s := by rw [gaussTrajKernel_apply]; infer_instance

/-- Joint run distribution `s ↦ runMeasure alg (gaussianScoreEnv s σ)` packaged as a Markov
kernel. -/
noncomputable def gaussRunKernel {K J T : ℕ} (alg : SequentialAlgorithm K J T)
    {σ : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ k j) :
    Kernel (Fin K → ℝ) (Hist K J T × (Fin K → ℝ)) where
  toFun s := runMeasure alg (gaussianScoreEnv s σ)
  measurable' := Measure.measurable_of_measurable_coe _ fun A hA ↦ by
    classical
    have hfun : (fun s : Fin K → ℝ ↦ runMeasure alg (gaussianScoreEnv s σ) A) =
        fun s ↦ ∫⁻ ω : Hist K J T × (Fin K → ℝ),
          (if ω ∈ A then ENNReal.ofReal (Real.exp (gaussPrefixLogLik σ 0 s ω.1)) else 0)
            ∂(runMeasure alg (gaussianScoreEnv 0 σ)) := by
      funext s
      rw [runMeasure_gaussianScoreEnv_eq_withDensity alg hσ 0 s, withDensity_apply _ hA,
        ← lintegral_indicator hA]
      exact lintegral_congr fun ω ↦ by by_cases hω : ω ∈ A <;> simp [hω]
    rw [hfun]
    have hm : Measurable (fun p : (Hist K J T × (Fin K → ℝ)) × (Fin K → ℝ) ↦
        if p.1 ∈ A then ENNReal.ofReal (Real.exp (gaussPrefixLogLik σ 0 p.2 p.1.1)) else 0) :=
      Measurable.ite (measurable_fst hA)
        (((measurable_gaussPrefixLogLik_uncurry σ 0).comp
          (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).exp.ennreal_ofReal)
        measurable_const
    exact hm.lintegral_prod_left'

@[simp]
lemma gaussRunKernel_apply {K J T : ℕ} (alg : SequentialAlgorithm K J T)
    {σ : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ k j) (s : Fin K → ℝ) :
    gaussRunKernel alg hσ s = runMeasure alg (gaussianScoreEnv s σ) := by rfl

instance instIsMarkovKernelGaussRunKernel {K J T : ℕ} (alg : SequentialAlgorithm K J T)
    {σ : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ k j) :
    IsMarkovKernel (gaussRunKernel alg hσ) where
  isProbabilityMeasure s := by rw [gaussRunKernel_apply]; infer_instance

/-! ### 4. Sufficient statistics and quadratic likelihood decompositions -/

/-- Accumulated inverse-variance precision `∑_j N_{k,j}(h) / σ_{k,j}^2` for query `k` along
history `h`. -/
noncomputable def gaussCoordPrec {K J t : ℕ} (σ : Fin K → Fin J → ℝ) (h : Hist K J t)
    (k : Fin K) : ℝ :=
  ∑ j : Fin J, (pullCount h k j : ℝ) / (σ k j) ^ 2

lemma gaussCoordPrec_def {K J t : ℕ} (σ : Fin K → Fin J → ℝ) (h : Hist K J t) (k : Fin K) :
    gaussCoordPrec σ h k = ∑ j : Fin J, (pullCount h k j : ℝ) / (σ k j) ^ 2 := by rfl

lemma measurable_gaussCoordPrec {K J t : ℕ} (σ : Fin K → Fin J → ℝ) (k : Fin K) :
    Measurable (fun h : Hist K J t ↦ gaussCoordPrec σ h k) := by
  unfold gaussCoordPrec
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    (measurable_from_top.comp (measurable_pullCount k j)).div_const _

lemma gaussCoordPrec_nonneg {K J t : ℕ} (σ : Fin K → Fin J → ℝ) (h : Hist K J t) (k : Fin K) :
    0 ≤ gaussCoordPrec σ h k :=
  Finset.sum_nonneg fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

lemma gaussCoordPrec_le_div_min {K J t : ℕ} [NeZero J] {σ : Fin K → Fin J → ℝ}
    (hσ : ∀ k j, 0 < σ k j) {c : Fin J → ℝ} (hc : ∀ j, 0 < c j) (h : Hist K J t) (k : Fin K) :
    gaussCoordPrec σ h k ≤ (∑ j : Fin J, c j * (pullCount h k j : ℝ)) / minCostVar σ c k := by
  rw [gaussCoordPrec, Finset.sum_div]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hm := minCostVar_pos hσ hc k
  have hσ2 : 0 < (σ k j) ^ 2 := sq_pos_of_pos (hσ k j)
  rw [div_le_div_iff₀ hσ2 hm]
  exact (mul_le_mul_of_nonneg_left (minCostVar_le σ c k j) (Nat.cast_nonneg _)).trans_eq (by ring)

lemma gaussCoordPrec_le_bound {K J t : ℕ} [NeZero K] [NeZero J] {σ : Fin K → Fin J → ℝ}
    (hσ : ∀ k j, 0 < σ k j) (h : Hist K J t) (k : Fin K) :
    gaussCoordPrec σ h k ≤
      (t : ℝ) *
        (Finset.univ.inf' Finset.univ_nonempty fun p : Fin K × Fin J ↦ (σ p.1 p.2) ^ 2)⁻¹ := by
  let σmin2 : ℝ := Finset.univ.inf' Finset.univ_nonempty fun p : Fin K × Fin J ↦ (σ p.1 p.2) ^ 2
  have hσmin2_pos : 0 < σmin2 :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ ↦ sq_pos_of_pos (hσ p.1 p.2)
  have hcount_sum : ∑ j : Fin J, (pullCount h k j : ℝ) ≤ (t : ℝ) := by
    have hle : ∑ j : Fin J, pullCount h k j ≤ t := by
      simp_rw [pullCount_def, Finset.card_filter]
      rw [Finset.sum_comm]
      calc ∑ i : Fin t, ∑ j : Fin J, (if (h i).1 = QueryAct.query k j then 1 else 0)
          ≤ ∑ _ : Fin t, 1 := Finset.sum_le_sum fun i _ ↦ by
            cases ha : (h i).1 with
            | abstain => simp
            | query k' j' =>
                by_cases hk : k' = k
                · subst hk; simp
                · simp [hk]
        _ = t := by simp
    exact_mod_cast hle
  calc gaussCoordPrec σ h k
      ≤ ∑ j : Fin J, (pullCount h k j : ℝ) * σmin2⁻¹ := Finset.sum_le_sum fun j _ ↦ by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left
          (inv_anti₀ hσmin2_pos (Finset.inf'_le (fun p : Fin K × Fin J ↦ (σ p.1 p.2) ^ 2)
            (Finset.mem_univ (k, j)))) (Nat.cast_nonneg _)
    _ = (∑ j : Fin J, (pullCount h k j : ℝ)) * σmin2⁻¹ := (Finset.sum_mul _ _ _).symm
    _ ≤ (t : ℝ) * σmin2⁻¹ := mul_le_mul_of_nonneg_right hcount_sum (inv_nonneg.mpr hσmin2_pos.le)

/-- Precision-weighted score sum `∑_{i : a_i = (k, j)} x_i / σ_{k,j}^2` for query `k`. -/
noncomputable def gaussCoordWeightedSum {K J t : ℕ} (σ : Fin K → Fin J → ℝ) (h : Hist K J t)
    (k : Fin K) : ℝ :=
  ∑ i : Fin t, ∑ j : Fin J, if (h i).1 = QueryAct.query k j then (h i).2 / (σ k j) ^ 2 else 0

lemma gaussCoordWeightedSum_def {K J t : ℕ} (σ : Fin K → Fin J → ℝ) (h : Hist K J t)
    (k : Fin K) :
    gaussCoordWeightedSum σ h k =
      ∑ i : Fin t, ∑ j : Fin J,
        if (h i).1 = QueryAct.query k j then (h i).2 / (σ k j) ^ 2 else 0 := by rfl

lemma measurable_gaussCoordWeightedSum {K J t : ℕ} (σ : Fin K → Fin J → ℝ) (k : Fin K) :
    Measurable (fun h : Hist K J t ↦ gaussCoordWeightedSum σ h k) := by
  unfold gaussCoordWeightedSum
  refine Finset.measurable_sum Finset.univ fun i _ ↦
    Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  have hm1 : Measurable fun h : Hist K J t ↦ (h i).1 := measurable_fst.comp (measurable_pi_apply i)
  have hm2 : Measurable fun h : Hist K J t ↦ (h i).2 := measurable_snd.comp (measurable_pi_apply i)
  exact Measurable.ite (hm1 (MeasurableSet.singleton (QueryAct.query k j)))
    (hm2.div_const _) measurable_const

/-- Single-coordinate linear score `∑_{i : a_i = (k, j)} (x_i - θ) / σ_{k,j}^2`. -/
noncomputable def gaussCoordScore {K J t : ℕ} (σ : Fin K → Fin J → ℝ) (k : Fin K) (θ : ℝ)
    (h : Hist K J t) : ℝ :=
  ∑ i : Fin t, ∑ j : Fin J,
    if (h i).1 = QueryAct.query k j then ((h i).2 - θ) / (σ k j) ^ 2 else 0

lemma gaussCoordScore_def {K J t : ℕ} (σ : Fin K → Fin J → ℝ) (k : Fin K) (θ : ℝ)
    (h : Hist K J t) :
    gaussCoordScore σ k θ h =
      ∑ i : Fin t, ∑ j : Fin J,
        if (h i).1 = QueryAct.query k j then ((h i).2 - θ) / (σ k j) ^ 2 else 0 := by rfl

lemma measurable_gaussCoordScore_uncurry {K J t : ℕ} (σ : Fin K → Fin J → ℝ) (k : Fin K) :
    Measurable (fun p : ℝ × Hist K J t ↦ gaussCoordScore σ k p.1 p.2) := by
  unfold gaussCoordScore
  refine Finset.measurable_sum Finset.univ fun i _ ↦
    Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  have hm1 : Measurable fun p : ℝ × Hist K J t ↦ (p.2 i).1 :=
    measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)
  have hm2 : Measurable fun p : ℝ × Hist K J t ↦ (p.2 i).2 :=
    measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd)
  exact Measurable.ite (hm1 (MeasurableSet.singleton (QueryAct.query k j)))
    ((hm2.sub measurable_fst).div_const _) measurable_const

/-- Sufficient-statistic decomposition of `gaussPrefixLogLik σ 0 s h`. -/
lemma gaussPrefixLogLik_zero_eq {K J t : ℕ} (σ : Fin K → Fin J → ℝ) (s : Fin K → ℝ)
    (h : Hist K J t) :
    gaussPrefixLogLik σ 0 s h =
      ∑ k : Fin K, (s k * gaussCoordWeightedSum σ h k -
        (1 / 2 : ℝ) * gaussCoordPrec σ h k * (s k) ^ 2) := by
  have hstep : ∀ k : Fin K,
      s k * gaussCoordWeightedSum σ h k - (1 / 2 : ℝ) * gaussCoordPrec σ h k * (s k) ^ 2 =
        ∑ i : Fin t, ∑ j : Fin J,
          if (h i).1 = QueryAct.query k j then
            (2 * ((h i).2 - 0) * (s k - 0) - (s k - 0) ^ 2) / (2 * (σ k j) ^ 2)
          else 0 := fun k ↦ by
    conv_rhs =>
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin t)))
        (t := (Finset.univ : Finset (Fin J)))]
    rw [gaussCoordWeightedSum, gaussCoordPrec, Finset.mul_sum]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin t))) (t := (Finset.univ : Finset (Fin J))),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pullCount_def, Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [show (∑ i : Fin t, (if (h i).1 = QueryAct.query k j then (1 : ℝ) else 0)) / (σ k j) ^ 2 =
        ∑ i : Fin t, if (h i).1 = QueryAct.query k j then ((σ k j) ^ 2)⁻¹ else 0 by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp [div_eq_mul_inv]]
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> [ring; simp]
  simp_rw [hstep, gaussPrefixLogLik, gaussStepLogLik_eq_sum, Pi.zero_apply]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin K))) (t := (Finset.univ : Finset (Fin t)))]

/-- Single-coordinate update factorization of `gaussPrefixLogLik`. -/
lemma gaussPrefixLogLik_update {K J t : ℕ} (σ : Fin K → Fin J → ℝ) (s₀ : Fin K → ℝ)
    (k : Fin K) (θ t' : ℝ) (h : Hist K J t) :
    gaussPrefixLogLik σ (Function.update s₀ k θ) (Function.update s₀ k t') h =
      (t' - θ) * gaussCoordScore σ k θ h -
        (1 / 2 : ℝ) * (t' - θ) ^ 2 * gaussCoordPrec σ h k := by
  have hprec : (1 / 2 : ℝ) * (t' - θ) ^ 2 * gaussCoordPrec σ h k =
      ∑ i : Fin t, ∑ j : Fin J,
        if (h i).1 = QueryAct.query k j then (t' - θ) ^ 2 / (2 * (σ k j) ^ 2) else 0 := by
    rw [gaussCoordPrec, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pullCount_def, Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> [ring; simp]
  rw [gaussCoordScore, hprec, Finset.mul_sum, ← Finset.sum_sub_distrib, gaussPrefixLogLik]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [gaussStepLogLik_eq_sum]
  rw [Finset.sum_eq_single k]
  · rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hij
    · simp [Function.update_self]; ring
    · simp
  · intro k' _ hk'
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs <;> simp [Function.update_of_ne hk']
  · intro hk; exact absurd (Finset.mem_univ k) hk

end Papers.arxiv_2605_23362
