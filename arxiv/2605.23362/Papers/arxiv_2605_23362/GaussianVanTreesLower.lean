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

public import PaperLib.InformationTheory.FisherInformation.LpVanTrees
public import Papers.arxiv_2605_23362.GaussianKnownUpper
public import Papers.arxiv_2605_23362.GaussianLikelihood

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Global In-Expectation Lower Bound for Gaussian Scores via $L_p$ van Trees (Theorem F.8)

Formalizes Theorem F.8 (`\label{thm:lower-bound-van-trees}`, `906Gaussian.tex:151-164`) and its
connection to Lemma G.2 (`\label{lem:van-trees}`, `907Proof-Gaussian.tex:196-258`) under standard
Lean axioms:

1. **Coordinate score channel regularity**: `gaussCoordKernel` satisfies
   `IsRegularScoreChannel a b` with score `gaussCoordScore` and exact Fisher information
   `∫ ω, gaussCoordScore σ k θ ω.1 ^ 2 ∂κ θ = ∫ ω, gaussCoordPrec σ ω.1 k ∂κ θ` obtained by
   differentiating the exact exponential Radon–Nikodym likelihood ratio twice at zero shift.
2. **Product cosine-squared prior, Jensen aggregation, and `r → ∞` limit**: applying
   `InformationTheory.lp_van_trees_cosineSqPriorMeasure` coordinatewise along the product
   cosine-squared prior, aggregating via Jensen's inequality on `x ↦ x ^ (-(p / 2))`, minimizing
   over the padded knapsack simplex `B_r`, and passing `r → ∞`.
3. **Theorem F.8 & `p = 2` optimality**:
   `gaussian_van_trees_lower_lintegral`, `gaussian_van_trees_lower_integral`, and
   `gaussianMomentConst_two_eq_vanTrees`.

## Source correspondence

- `906Gaussian.tex`, `907Proof-Gaussian.tex`: `gaussian_van_trees_lower_lintegral`,
  `gaussian_van_trees_lower_integral`, and `gaussianMomentConst_two_eq_vanTrees`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_23362

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

/-! ### 1. Coordinate Gaussian run kernel, score moments, and `IsRegularScoreChannel` -/

private lemma measurable_update_coord {K : ℕ} (s₀ : Fin K → ℝ) (k : Fin K) :
    Measurable fun θ : ℝ ↦ Function.update s₀ k θ := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  by_cases hi : i = k
  · subst hi; simp only [Function.update_self]; exact measurable_id
  · simp [Function.update, hi, measurable_const]

/-- Single-coordinate Markov kernel `θ ↦ runMeasure alg (gaussianScoreEnv (update s₀ k θ) σ)`. -/
private noncomputable def gaussCoordKernel {K J T : ℕ} (alg : SequentialAlgorithm K J T)
    {σ : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ k j) (s₀ : Fin K → ℝ) (k : Fin K) :
    Kernel ℝ (Hist K J T × (Fin K → ℝ)) :=
  (gaussRunKernel alg hσ).comap (Function.update s₀ k) (measurable_update_coord s₀ k)

private lemma gaussCoordKernel_apply {K J T : ℕ} (alg : SequentialAlgorithm K J T)
    {σ : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ k j) (s₀ : Fin K → ℝ) (k : Fin K) (θ : ℝ) :
    gaussCoordKernel alg hσ s₀ k θ =
      runMeasure alg (gaussianScoreEnv (Function.update s₀ k θ) σ) := by
  rw [gaussCoordKernel, Kernel.comap_apply, gaussRunKernel_apply]

private instance instIsMarkovKernelGaussCoordKernel {K J T : ℕ}
    (alg : SequentialAlgorithm K J T) {σ : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ k j)
    (s₀ : Fin K → ℝ) (k : Fin K) :
    IsMarkovKernel (gaussCoordKernel alg hσ s₀ k) where
  isProbabilityMeasure θ := by rw [gaussCoordKernel_apply]; infer_instance

private noncomputable def coordLogLikRatio {K J : ℕ} (T : ℕ) (σ : Fin K → Fin J → ℝ)
    (k : Fin K) (θ t : ℝ) (ω : Hist K J T × (Fin K → ℝ)) : ℝ :=
  (t - θ) * gaussCoordScore σ k θ ω.1 - (1 / 2 : ℝ) * (t - θ) ^ 2 * gaussCoordPrec σ ω.1 k

private lemma measurable_coordLogLikRatio {K J : ℕ} (T : ℕ) (σ : Fin K → Fin J → ℝ)
    (k : Fin K) (θ t : ℝ) : Measurable (coordLogLikRatio T σ k θ t) := by
  have hs : Measurable fun ω : Hist K J T × (Fin K → ℝ) ↦ gaussCoordScore σ k θ ω.1 :=
    (measurable_gaussCoordScore_uncurry σ k).comp (measurable_const.prodMk measurable_fst)
  have hp : Measurable fun ω : Hist K J T × (Fin K → ℝ) ↦ gaussCoordPrec σ ω.1 k :=
    (measurable_gaussCoordPrec σ k).comp measurable_fst
  exact (hs.const_mul (t - θ)).sub (hp.const_mul ((1 / 2 : ℝ) * (t - θ) ^ 2))

private lemma gaussCoordKernel_eq_withDensity {K J T : ℕ} (alg : SequentialAlgorithm K J T)
    {σ : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ k j) (s₀ : Fin K → ℝ) (k : Fin K)
    (θ t : ℝ) :
    gaussCoordKernel alg hσ s₀ k t = (gaussCoordKernel alg hσ s₀ k θ).withDensity
      fun ω ↦ ENNReal.ofReal (Real.exp (coordLogLikRatio T σ k θ t ω)) := by
  rw [gaussCoordKernel_apply, gaussCoordKernel_apply,
    runMeasure_gaussianScoreEnv_eq_withDensity alg hσ (Function.update s₀ k θ)
      (Function.update s₀ k t)]
  congr 1; funext ω
  rw [gaussPrefixLogLik_update]; rfl

private lemma integrable_coordLogLikRatio_exp {K J T : ℕ} (alg : SequentialAlgorithm K J T)
    {σ : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ k j) (s₀ : Fin K → ℝ) (k : Fin K)
    (θ t : ℝ) :
    Integrable (fun ω ↦ Real.exp (coordLogLikRatio T σ k θ t ω))
      (gaussCoordKernel alg hσ s₀ k θ) ∧
      ∫ ω, Real.exp (coordLogLikRatio T σ k θ t ω) ∂(gaussCoordKernel alg hσ s₀ k θ) = 1 := by
  let μ := gaussCoordKernel alg hσ s₀ k θ
  have hm : Measurable fun ω ↦ Real.exp (coordLogLikRatio T σ k θ t ω) :=
    (measurable_coordLogLikRatio T σ k θ t).exp
  have hlin : ∫⁻ ω, ENNReal.ofReal (Real.exp (coordLogLikRatio T σ k θ t ω)) ∂μ = 1 := by
    rw [← Measure.restrict_univ (μ := μ), ← withDensity_apply _ MeasurableSet.univ,
      ← gaussCoordKernel_eq_withDensity alg hσ s₀ k θ t, gaussCoordKernel_apply, measure_univ]
  have hint : Integrable (fun ω ↦ Real.exp (coordLogLikRatio T σ k θ t ω)) μ := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    have heq : (fun ω ↦ ‖Real.exp (coordLogLikRatio T σ k θ t ω)‖ₑ) =
        fun ω ↦ ENNReal.ofReal (Real.exp (coordLogLikRatio T σ k θ t ω)) := by
      funext ω; rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]
    change ∫⁻ ω, ‖Real.exp (coordLogLikRatio T σ k θ t ω)‖ₑ ∂μ < ⊤
    rw [heq, hlin]; exact ENNReal.one_lt_top
  refine ⟨hint, ?_⟩
  have hof :
      ENNReal.ofReal (∫ ω, Real.exp (coordLogLikRatio T σ k θ t ω) ∂μ) = ENNReal.ofReal 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
      hlin, ENNReal.ofReal_one]
  rw [ENNReal.ofReal_one] at hof
  have h := congrArg ENNReal.toReal hof
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (Real.exp_pos _).le),
    ENNReal.toReal_one] at h

private noncomputable def coordPrecBound {K J : ℕ} [NeZero K] [NeZero J] (T : ℕ)
    (σ : Fin K → Fin J → ℝ) : ℝ :=
  (T : ℝ) * (Finset.univ.inf' Finset.univ_nonempty fun p : Fin K × Fin J ↦ (σ p.1 p.2) ^ 2)⁻¹

private lemma coordPrecBound_nonneg {K J : ℕ} [NeZero K] [NeZero J] (T : ℕ)
    {σ : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ k j) : 0 ≤ coordPrecBound T σ := by
  have hinf : 0 < Finset.univ.inf' Finset.univ_nonempty fun p : Fin K × Fin J ↦ (σ p.1 p.2) ^ 2 :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ ↦ sq_pos_of_pos (hσ p.1 p.2)
  exact mul_nonneg (Nat.cast_nonneg T) (inv_nonneg.mpr hinf.le)

private lemma integrable_exp_mul_gaussCoordScore {K J T : ℕ} [NeZero K] [NeZero J]
    (alg : SequentialAlgorithm K J T) {σ : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ k j)
    (s₀ : Fin K → ℝ) (k : Fin K) (θ u : ℝ) :
    Integrable (fun ω ↦ Real.exp (u * gaussCoordScore σ k θ ω.1))
      (gaussCoordKernel alg hσ s₀ k θ) := by
  let C_I : ℝ := coordPrecBound T σ
  have hbase := (integrable_coordLogLikRatio_exp alg hσ s₀ k θ (θ + u)).1.const_mul
    (Real.exp ((1 / 2 : ℝ) * u ^ 2 * C_I))
  have hm : Measurable fun ω : Hist K J T × (Fin K → ℝ) ↦
      Real.exp (u * gaussCoordScore σ k θ ω.1) :=
    (((measurable_gaussCoordScore_uncurry σ k).comp
      (measurable_const.prodMk measurable_fst)).const_mul u).exp
  refine hbase.mono' hm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hle : gaussCoordPrec σ ω.1 k ≤ C_I := gaussCoordPrec_le_bound hσ ω.1 k
  dsimp [coordLogLikRatio]
  rw [add_sub_cancel_left]
  nlinarith [sq_nonneg u]

private lemma sq_le_two_mul_exp_abs (x : ℝ) : x ^ 2 ≤ 2 * Real.exp |x| := by
  have hsum := Real.sum_le_exp_of_nonneg (abs_nonneg x) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.cast_one, pow_zero, div_one, Nat.factorial_one, pow_one,
    Nat.factorial_two, Nat.cast_ofNat] at hsum
  have h1 : |x| ^ 2 / 2 ≤ Real.exp |x| := by linarith [abs_nonneg x]
  rw [sq_abs] at h1; linarith

private lemma integrable_gaussCoordScore_dom {K J T : ℕ} [NeZero K] [NeZero J]
    (alg : SequentialAlgorithm K J T) {σ : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ k j)
    (s₀ : Fin K → ℝ) (k : Fin K) (θ : ℝ) :
    let κ := gaussCoordKernel alg hσ s₀ k θ
    let S := fun ω : Hist K J T × (Fin K → ℝ) ↦ gaussCoordScore σ k θ ω.1
    let C_I : ℝ := coordPrecBound T σ
    Integrable (fun ω ↦ Real.exp |S ω|) κ ∧
      Integrable (fun ω ↦ Real.exp (2 * |S ω|)) κ ∧
      Integrable (fun ω ↦ S ω ^ 2) κ ∧
      Integrable (fun ω ↦ Real.exp (2 * |S ω|) + C_I * Real.exp |S ω|) κ ∧
      Integrable (fun ω ↦ 4 * Real.exp (2 * |S ω|) + (2 * C_I ^ 2 + C_I) * Real.exp |S ω|) κ := by
  intro κ S C_I
  have hmS : Measurable S :=
    (measurable_gaussCoordScore_uncurry σ k).comp (measurable_const.prodMk measurable_fst)
  have h1 : Integrable (fun ω ↦ Real.exp |S ω|) κ := by
    have hsum := (integrable_exp_mul_gaussCoordScore alg hσ s₀ k θ 1).add
      (integrable_exp_mul_gaussCoordScore alg hσ s₀ k θ (-1))
    refine hsum.mono' ((continuous_abs.measurable.comp hmS).exp).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    dsimp only [Pi.add_apply]
    rcases le_total 0 (S ω) with h | h
    · rw [abs_of_nonneg h, one_mul]; linarith [Real.exp_pos (-1 * S ω)]
    · rw [abs_of_nonpos h, neg_one_mul]; linarith [Real.exp_pos (1 * S ω)]
  have h2 : Integrable (fun ω ↦ Real.exp (2 * |S ω|)) κ := by
    have hsum := (integrable_exp_mul_gaussCoordScore alg hσ s₀ k θ 2).add
      (integrable_exp_mul_gaussCoordScore alg hσ s₀ k θ (-2))
    refine hsum.mono'
      (((continuous_abs.measurable.comp hmS).const_mul 2).exp).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    dsimp only [Pi.add_apply]
    rcases le_total 0 (S ω) with h | h
    · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-2 * S ω)]
    · rw [abs_of_nonpos h, show (2 : ℝ) * -S ω = -2 * S ω by ring]
      linarith [Real.exp_pos (2 * S ω)]
  have hsq : Integrable (fun ω ↦ S ω ^ 2) κ :=
    (h1.const_mul 2).mono' (hmS.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact sq_le_two_mul_exp_abs (S ω))
  exact ⟨h1, h2, hsq, h2.add (h1.const_mul _), (h2.const_mul 4).add (h1.const_mul _)⟩

private lemma integral_gaussCoordKernel_eq_tilt {K J T : ℕ} (alg : SequentialAlgorithm K J T)
    {σ : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ k j) (s₀ : Fin K → ℝ) (k : Fin K)
    (θ t : ℝ) (g : Hist K J T × (Fin K → ℝ) → ℝ) :
    ∫ ω, g ω ∂(gaussCoordKernel alg hσ s₀ k t) =
      ∫ ω, g ω * Real.exp (coordLogLikRatio T σ k θ t ω) ∂(gaussCoordKernel alg hσ s₀ k θ) := by
  rw [gaussCoordKernel_eq_withDensity alg hσ s₀ k θ t,
    integral_withDensity_eq_integral_toReal_smul
      ((measurable_coordLogLikRatio T σ k θ t).exp).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]

private lemma hasDerivAt_coordLogLikRatio_exp {K J T : ℕ} (σ : Fin K → Fin J → ℝ) (k : Fin K)
    (θ t : ℝ) (ω : Hist K J T × (Fin K → ℝ)) :
    HasDerivAt (fun u ↦ Real.exp (coordLogLikRatio T σ k θ u ω))
      (Real.exp (coordLogLikRatio T σ k θ t ω) *
        (gaussCoordScore σ k θ ω.1 - (t - θ) * gaussCoordPrec σ ω.1 k)) t := by
  have hlin : HasDerivAt (fun u : ℝ ↦ (u - θ) * gaussCoordScore σ k θ ω.1)
      (1 * gaussCoordScore σ k θ ω.1) t :=
    ((hasDerivAt_id t).sub_const θ).mul_const _
  have hquad : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * (u - θ) ^ 2 * gaussCoordPrec σ ω.1 k)
      ((1 / 2 : ℝ) * (2 * (t - θ) ^ (2 - 1) * 1) * gaussCoordPrec σ ω.1 k) t :=
    ((((hasDerivAt_id t).sub_const θ).pow 2).const_mul (1 / 2 : ℝ)).mul_const _
  have hdiff : HasDerivAt (fun u ↦ coordLogLikRatio T σ k θ u ω)
      (gaussCoordScore σ k θ ω.1 - (t - θ) * gaussCoordPrec σ ω.1 k) t :=
    (hlin.sub hquad).congr_deriv (by ring)
  exact ((Real.hasDerivAt_exp _).comp t hdiff).congr_deriv (by ring)

private lemma hasDerivAt_integral_gaussCoordKernel {K J T : ℕ} [NeZero K] [NeZero J]
    (alg : SequentialAlgorithm K J T) {σ : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ k j)
    (s₀ : Fin K → ℝ) (k : Fin K) (g : Hist K J T × (Fin K → ℝ) → ℝ) (hg : Measurable g)
    {B_g : ℝ} (hBg : ∀ ω, |g ω| ≤ B_g) (θ : ℝ) :
    HasDerivAt (fun t ↦ ∫ ω, g ω ∂(gaussCoordKernel alg hσ s₀ k t))
      (∫ ω, g ω * gaussCoordScore σ k θ ω.1 ∂(gaussCoordKernel alg hσ s₀ k θ)) θ := by
  let κθ := gaussCoordKernel alg hσ s₀ k θ
  let C_I : ℝ := coordPrecBound T σ
  let S : Hist K J T × (Fin K → ℝ) → ℝ := fun ω ↦ gaussCoordScore σ k θ ω.1
  let I : Hist K J T × (Fin K → ℝ) → ℝ := fun ω ↦ gaussCoordPrec σ ω.1 k
  obtain ⟨hexp1, _, _, hdom_int, _⟩ := integrable_gaussCoordScore_dom alg hσ s₀ k θ
  have hmS : Measurable S :=
    (measurable_gaussCoordScore_uncurry σ k).comp (measurable_const.prodMk measurable_fst)
  have hmI : Measurable I := (measurable_gaussCoordPrec σ k).comp measurable_fst
  let F : ℝ → Hist K J T × (Fin K → ℝ) → ℝ :=
    fun t ω ↦ g ω * Real.exp (coordLogLikRatio T σ k θ t ω)
  let F' : ℝ → Hist K J T × (Fin K → ℝ) → ℝ :=
    fun t ω ↦ F t ω * (S ω - (t - θ) * I ω)
  let bound : Hist K J T × (Fin K → ℝ) → ℝ :=
    fun ω ↦ B_g * (Real.exp (2 * |S ω|) + C_I * Real.exp |S ω|)
  have hB_nn : 0 ≤ B_g := (abs_nonneg _).trans (hBg ((fun _ ↦ (QueryAct.abstain, 0)), 0))
  have hF_meas : ∀ t, Measurable (F t) := fun t ↦
    hg.mul (measurable_coordLogLikRatio T σ k θ t).exp
  have hF0_int : Integrable (F θ) κθ := by
    have heq : F θ = g := funext fun ω ↦ by simp [F, coordLogLikRatio]
    rw [heq]
    exact Integrable.of_bound hg.aestronglyMeasurable B_g (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]; exact hBg ω)
  have hF'_meas : Measurable (F' θ) := (hF_meas θ).mul (hmS.sub ((hmI).const_mul _))
  have hdom := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := κθ)
    (F := F) (F' := F') (bound := bound) (s := Metric.ball θ 1) (Metric.ball_mem_nhds θ one_pos)
    (Filter.Eventually.of_forall fun t ↦ (hF_meas t).aestronglyMeasurable)
    hF0_int hF'_meas.aestronglyMeasurable
    (ae_of_all _ fun ω t ht ↦ by
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have ht1 : |t - θ| ≤ 1 := ht.le
      have hI_bd : 0 ≤ I ω ∧ I ω ≤ C_I :=
        ⟨gaussCoordPrec_nonneg σ ω.1 k, gaussCoordPrec_le_bound hσ ω.1 k⟩
      have hexp_le : Real.exp (coordLogLikRatio T σ k θ t ω) ≤ Real.exp |S ω| := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : (t - θ) * S ω ≤ |S ω| := (le_abs_self _).trans <| by
          rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) ht1
        have h2 : 0 ≤ (1 / 2 : ℝ) * (t - θ) ^ 2 * I ω := by positivity [hI_bd.1]
        dsimp [coordLogLikRatio]; linarith
      have hlin_le : |S ω - (t - θ) * I ω| ≤ |S ω| + C_I := by
        refine (abs_sub_le _ 0 _).trans ?_
        simp only [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg hI_bd.1]
        nlinarith [hI_bd.2]
      have hS_exp : |S ω| ≤ Real.exp |S ω| := by linarith [Real.add_one_le_exp |S ω|]
      have hmul : Real.exp |S ω| * (|S ω| + C_I) ≤ Real.exp (2 * |S ω|) + C_I * Real.exp |S ω| := by
        calc Real.exp |S ω| * (|S ω| + C_I)
            ≤ Real.exp |S ω| * (Real.exp |S ω| + C_I) :=
              mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
          _ = Real.exp |S ω| * Real.exp |S ω| + C_I * Real.exp |S ω| := by ring
          _ = Real.exp (2 * |S ω|) + C_I * Real.exp |S ω| := by
              rw [← Real.exp_add, two_mul]
      rw [Real.norm_eq_abs]; dsimp [F', F, bound]
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc]
      exact mul_le_mul (hBg ω) ((mul_le_mul hexp_le hlin_le (abs_nonneg _)
        (Real.exp_pos _).le).trans hmul) (by positivity) hB_nn)
    (hdom_int.const_mul B_g)
    (ae_of_all _ fun ω t _ ↦ by
      have hd := (hasDerivAt_coordLogLikRatio_exp σ k θ t ω).const_mul (g ω)
      exact (hd : HasDerivAt (F · ω) _ t).congr_deriv (by dsimp [F', F]; ring))).2
  have hfun_eq : (fun t ↦ ∫ ω, F t ω ∂κθ) = fun t ↦ ∫ ω, g ω ∂(gaussCoordKernel alg hσ s₀ k t) :=
    funext fun t ↦ (integral_gaussCoordKernel_eq_tilt alg hσ s₀ k θ t g).symm
  have hval_eq : ∫ ω, F' θ ω ∂κθ = ∫ ω, g ω * S ω ∂κθ := by
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp [F', F, coordLogLikRatio]
  rwa [hfun_eq, hval_eq] at hdom

private lemma integral_gaussCoordScore_eq_zero {K J T : ℕ} [NeZero K] [NeZero J]
    (alg : SequentialAlgorithm K J T) {σ : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ k j)
    (s₀ : Fin K → ℝ) (k : Fin K) (θ : ℝ) :
    ∫ ω, gaussCoordScore σ k θ ω.1 ∂(gaussCoordKernel alg hσ s₀ k θ) = 0 := by
  have hd := hasDerivAt_integral_gaussCoordKernel alg hσ s₀ k (fun _ ↦ 1) measurable_const
    (B_g := 1) (fun _ ↦ by norm_num) θ
  have hconst : (fun t ↦ ∫ _, (1 : ℝ) ∂(gaussCoordKernel alg hσ s₀ k t)) = fun _ ↦ (1 : ℝ) :=
    funext fun t ↦ by
      rw [gaussCoordKernel_apply, integral_const, probReal_univ, smul_eq_mul, mul_one]
  rw [hconst] at hd
  have h0 := (hasDerivAt_const θ (1 : ℝ)).unique hd
  simpa using h0.symm

private lemma gaussCoordScore_add {K J t : ℕ} (σ : Fin K → Fin J → ℝ) (k : Fin K) (θ u : ℝ)
    (h : Hist K J t) :
    gaussCoordScore σ k (θ + u) h = gaussCoordScore σ k θ h - u * gaussCoordPrec σ h k := by
  have hprec : u * gaussCoordPrec σ h k =
      ∑ i : Fin t, ∑ j : Fin J,
        if (h i).1 = QueryAct.query k j then u / (σ k j) ^ 2 else 0 := by
    rw [gaussCoordPrec_def, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pullCount_def, Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp [div_eq_mul_inv]
  rw [gaussCoordScore_def, gaussCoordScore_def, hprec, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> [ring; simp]

private lemma integral_gaussCoordScore_sq_eq_prec {K J T : ℕ} [NeZero K] [NeZero J]
    (alg : SequentialAlgorithm K J T) {σ : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ k j)
    (s₀ : Fin K → ℝ) (k : Fin K) (θ : ℝ) :
    ∫ ω, gaussCoordScore σ k θ ω.1 ^ 2 ∂(gaussCoordKernel alg hσ s₀ k θ) =
      ∫ ω, gaussCoordPrec σ ω.1 k ∂(gaussCoordKernel alg hσ s₀ k θ) := by
  let κθ := gaussCoordKernel alg hσ s₀ k θ
  let C_I : ℝ := coordPrecBound T σ
  let S : Hist K J T × (Fin K → ℝ) → ℝ := fun ω ↦ gaussCoordScore σ k θ ω.1
  let I : Hist K J T × (Fin K → ℝ) → ℝ := fun ω ↦ gaussCoordPrec σ ω.1 k
  obtain ⟨hexp1, _, hS2_int, _, hdom2_int⟩ := integrable_gaussCoordScore_dom alg hσ s₀ k θ
  have hmS : Measurable S :=
    (measurable_gaussCoordScore_uncurry σ k).comp (measurable_const.prodMk measurable_fst)
  have hmI : Measurable I := (measurable_gaussCoordPrec σ k).comp measurable_fst
  let G : ℝ → Hist K J T × (Fin K → ℝ) → ℝ :=
    fun u ω ↦ Real.exp (coordLogLikRatio T σ k θ (θ + u) ω) * (S ω - u * I ω)
  let G' : ℝ → Hist K J T × (Fin K → ℝ) → ℝ :=
    fun u ω ↦ Real.exp (coordLogLikRatio T σ k θ (θ + u) ω) * ((S ω - u * I ω) ^ 2 - I ω)
  let bound : Hist K J T × (Fin K → ℝ) → ℝ :=
    fun ω ↦ 4 * Real.exp (2 * |S ω|) + (2 * C_I ^ 2 + C_I) * Real.exp |S ω|
  have hG_meas : ∀ u, Measurable (G u) := fun u ↦
    ((measurable_coordLogLikRatio T σ k θ (θ + u)).exp).mul (hmS.sub (hmI.const_mul u))
  have hG'_meas : Measurable (G' 0) :=
    ((measurable_coordLogLikRatio T σ k θ (θ + 0)).exp).mul
      (((hmS.sub (hmI.const_mul 0)).pow_const 2).sub hmI)
  have hG0_int : Integrable (G 0) κθ := by
    have heq : G 0 = S := funext fun ω ↦ by simp [G, coordLogLikRatio]
    rw [heq]
    exact ((hS2_int.add (integrable_const 1)).mono' hmS.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]; dsimp [Pi.add_apply]; nlinarith [sq_abs (S ω), abs_nonneg (S ω)]))
  have hdom := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := κθ)
    (F := G) (F' := G') (bound := bound) (s := Metric.ball 0 1) (Metric.ball_mem_nhds 0 one_pos)
    (Filter.Eventually.of_forall fun u ↦ (hG_meas u).aestronglyMeasurable)
    hG0_int hG'_meas.aestronglyMeasurable
    (ae_of_all _ fun ω u hu ↦ by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hu
      have hu1 : |u| ≤ 1 := hu.le
      have hI_bd : 0 ≤ I ω ∧ I ω ≤ C_I :=
        ⟨gaussCoordPrec_nonneg σ ω.1 k, gaussCoordPrec_le_bound hσ ω.1 k⟩
      have hexp_le : Real.exp (coordLogLikRatio T σ k θ (θ + u) ω) ≤ Real.exp |S ω| := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : u * S ω ≤ |S ω| := (le_abs_self _).trans <| by
          rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hu1
        have h2 : 0 ≤ (1 / 2 : ℝ) * u ^ 2 * I ω := by positivity [hI_bd.1]
        dsimp [coordLogLikRatio]; rw [add_sub_cancel_left]; linarith
      have huI_bd : |u * I ω| ≤ C_I := by
        rw [abs_mul, abs_of_nonneg hI_bd.1]; nlinarith [hI_bd.2]
      have hlin_sq : |(S ω - u * I ω) ^ 2 - I ω| ≤ 2 * S ω ^ 2 + 2 * C_I ^ 2 + C_I := by
        have h1 : (S ω - u * I ω) ^ 2 ≤ 2 * S ω ^ 2 + 2 * (u * I ω) ^ 2 := by
          nlinarith [sq_nonneg (S ω + u * I ω)]
        have h2 : (u * I ω) ^ 2 ≤ C_I ^ 2 := by
          rw [← sq_abs (u * I ω)]; exact pow_le_pow_left₀ (abs_nonneg _) huI_bd 2
        refine (abs_sub_le _ 0 _).trans ?_
        simp only [sub_zero, zero_sub, abs_neg, abs_sq, abs_of_nonneg hI_bd.1]
        linarith [hI_bd.2]
      have hmul : Real.exp |S ω| * (2 * S ω ^ 2 + 2 * C_I ^ 2 + C_I) ≤
          4 * Real.exp (2 * |S ω|) + (2 * C_I ^ 2 + C_I) * Real.exp |S ω| := by
        calc Real.exp |S ω| * (2 * S ω ^ 2 + 2 * C_I ^ 2 + C_I)
            ≤ Real.exp |S ω| * (4 * Real.exp |S ω| + (2 * C_I ^ 2 + C_I)) :=
              mul_le_mul_of_nonneg_left (by linarith [sq_le_two_mul_exp_abs (S ω)])
                (Real.exp_pos _).le
          _ = 4 * (Real.exp |S ω| * Real.exp |S ω|) + (2 * C_I ^ 2 + C_I) * Real.exp |S ω| := by
              ring
          _ = 4 * Real.exp (2 * |S ω|) + (2 * C_I ^ 2 + C_I) * Real.exp |S ω| := by
              rw [← Real.exp_add, ← two_mul]
      rw [Real.norm_eq_abs]; dsimp [G', bound]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul hexp_le hlin_sq (abs_nonneg _) (Real.exp_pos _).le).trans hmul)
    hdom2_int
    (ae_of_all _ fun ω u _ ↦ by
      have hexp : HasDerivAt (fun v ↦ Real.exp (coordLogLikRatio T σ k θ (θ + v) ω))
          (Real.exp (coordLogLikRatio T σ k θ (θ + u) ω) * (S ω - u * I ω)) u := by
        have hc := (hasDerivAt_coordLogLikRatio_exp σ k θ (θ + u) ω).comp u
          ((hasDerivAt_id u).const_add θ)
        exact hc.congr_deriv (by dsimp [S, I]; rw [add_sub_cancel_left, mul_one])
      have hlin : HasDerivAt (fun v : ℝ ↦ S ω - v * I ω) (-I ω) u :=
        (((hasDerivAt_id u).mul_const (I ω)).const_sub (S ω)).congr_deriv (by ring)
      exact (hexp.mul hlin).congr_deriv (by dsimp [G']; ring))).2
  have hG_zero : ∀ u : ℝ, ∫ ω, G u ω ∂κθ = 0 := fun u ↦ by
    have heq : (fun ω ↦ G u ω) = fun ω ↦
        gaussCoordScore σ k (θ + u) ω.1 * Real.exp (coordLogLikRatio T σ k θ (θ + u) ω) :=
      funext fun ω ↦ by dsimp [G, S, I]; rw [gaussCoordScore_add, mul_comm]
    rw [heq, ← integral_gaussCoordKernel_eq_tilt alg hσ s₀ k θ (θ + u)]
    exact integral_gaussCoordScore_eq_zero alg hσ s₀ k (θ + u)
  simp_rw [hG_zero] at hdom
  have hval := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).unique hdom
  have hG'0 : (fun ω ↦ G' 0 ω) = fun ω ↦ S ω ^ 2 - I ω := funext fun ω ↦ by
    simp [G', coordLogLikRatio]
  rw [hG'0] at hval
  have hI_int : Integrable I κθ := Integrable.of_bound hmI.aestronglyMeasurable C_I
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (gaussCoordPrec_nonneg σ ω.1 k)]
      exact gaussCoordPrec_le_bound hσ ω.1 k)
  rw [integral_sub hS2_int hI_int] at hval
  linarith

private lemma isRegularScoreChannel_gaussCoordKernel {K J T : ℕ} [NeZero K] [NeZero J]
    (alg : SequentialAlgorithm K J T) {σ : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ k j)
    (s₀ : Fin K → ℝ) (k : Fin K) (a b : ℝ) :
    IsRegularScoreChannel a b (gaussCoordKernel alg hσ s₀ k)
      (fun θ ω ↦ gaussCoordScore σ k θ ω.1) where
  measurable_score :=
    (measurable_gaussCoordScore_uncurry σ k).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  integral_score_eq_zero θ _ := integral_gaussCoordScore_eq_zero alg hσ s₀ k θ
  integrable_score_sq θ _ := (integrable_gaussCoordScore_dom alg hσ s₀ k θ).2.2.1
  bddAbove_integral_score_sq := ⟨coordPrecBound T σ, fun θ _ ↦ by
    rw [integral_gaussCoordScore_sq_eq_prec alg hσ s₀ k θ]
    have hI_int : Integrable (fun ω : Hist K J T × (Fin K → ℝ) ↦ gaussCoordPrec σ ω.1 k)
        (gaussCoordKernel alg hσ s₀ k θ) :=
      Integrable.of_bound ((measurable_gaussCoordPrec σ k).comp measurable_fst).aestronglyMeasurable
        (coordPrecBound T σ) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (gaussCoordPrec_nonneg σ ω.1 k)]
          exact gaussCoordPrec_le_bound hσ ω.1 k)
    calc ∫ ω, gaussCoordPrec σ ω.1 k ∂(gaussCoordKernel alg hσ s₀ k θ)
        ≤ ∫ _, coordPrecBound T σ ∂(gaussCoordKernel alg hσ s₀ k θ) :=
          integral_mono hI_int (integrable_const _) fun ω ↦ gaussCoordPrec_le_bound hσ ω.1 k
      _ = coordPrecBound T σ := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]⟩
  hasDerivAt_integral g hg hBg θ _ :=
    let ⟨_, h⟩ := hBg
    hasDerivAt_integral_gaussCoordKernel alg hσ s₀ k g hg h θ

/-! ### 2. Product cosine-squared prior, Jensen aggregation, and Theorem F.8 -/

private noncomputable def cosineSqProdPrior (K : ℕ) (r : ℝ) : Measure (Fin K → ℝ) :=
  Measure.pi fun _ : Fin K ↦ cosineSqPriorMeasure 0 r

private lemma isProbabilityMeasure_cosineSqProdPrior (K : ℕ) {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (cosineSqProdPrior K r) := by
  let _ : IsProbabilityMeasure (cosineSqPriorMeasure 0 r) :=
    isProbabilityMeasure_cosineSqPriorMeasure 0 hr
  exact inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin K ↦ cosineSqPriorMeasure 0 r))

private lemma cosineSqProdPrior_map_update (K : ℕ) {r : ℝ} (hr : 0 < r) (k : Fin K) :
    ((cosineSqProdPrior K r).prod (cosineSqPriorMeasure 0 r)).map
        (fun q : (Fin K → ℝ) × ℝ ↦ Function.update q.1 k q.2) =
      cosineSqProdPrior K r := by
  let _ : IsProbabilityMeasure (cosineSqPriorMeasure 0 r) :=
    isProbabilityMeasure_cosineSqPriorMeasure 0 hr
  let _ : IsProbabilityMeasure (cosineSqProdPrior K r) :=
    isProbabilityMeasure_cosineSqProdPrior K hr
  have hupd : Measurable fun q : (Fin K → ℝ) × ℝ ↦ Function.update q.1 k q.2 := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    by_cases hi : i = k
    · subst hi; simpa using measurable_snd
    · simp only [Function.update, hi, ↓reduceDIte]
      exact (measurable_pi_apply i).comp measurable_fst
  refine (Measure.pi_eq fun A hA ↦ ?_).symm
  rw [Measure.map_apply hupd (MeasurableSet.univ_pi hA)]
  let A' : Fin K → Set ℝ := Function.update A k Set.univ
  have hpre : (fun q : (Fin K → ℝ) × ℝ ↦ Function.update q.1 k q.2) ⁻¹' Set.univ.pi A =
      (Set.univ.pi A') ×ˢ A k := by
    ext ⟨s, θ⟩
    simp only [mem_preimage, Set.mem_pi, mem_prod, A']
    refine ⟨fun h ↦ ⟨fun i ↦ ?_, by simpa [Function.update_self] using h k⟩, fun h i ↦ ?_⟩
    · by_cases hi : i = k
      · subst hi; simp
      · simpa [Function.update, hi] using h i
    · by_cases hi : i = k
      · subst hi; simpa using h.2
      · simpa [Function.update, hi] using h.1 i
  rw [hpre, Measure.prod_prod, cosineSqProdPrior, Measure.pi_pi]
  have hprod : (∏ i : Fin K, cosineSqPriorMeasure 0 r (A' i)) * cosineSqPriorMeasure 0 r (A k) =
      ∏ i : Fin K, cosineSqPriorMeasure 0 r (A i) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    have hAt : A' k = Set.univ := Function.update_self k Set.univ A
    rw [hAt, measure_univ, one_mul, mul_comm]
    congr 1; refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hne : i ≠ k := (Finset.mem_erase.mp hi).1
    simp [A', hne]
  exact hprod

private lemma convexOn_rpow_neg_Ici {a q : ℝ} (ha : 0 < a) (hq : q < 0) :
    ConvexOn ℝ (Ici a) fun x : ℝ ↦ x ^ q := by
  refine convexOn_of_deriv2_nonneg' (convex_Ici a) ?_ ?_ ?_
  · exact DifferentiableOn.rpow_const differentiableOn_id fun x hx ↦ Or.inl (ha.trans_le hx).ne'
  · have hderiv1 : EqOn (deriv fun x : ℝ ↦ x ^ q) (fun x : ℝ ↦ q * x ^ (q - 1)) (Ici a) :=
      fun x hx ↦ (Real.hasDerivAt_rpow_const (Or.inl (ha.trans_le hx).ne')).deriv
    refine (DifferentiableOn.const_mul ?_ q).congr hderiv1
    exact DifferentiableOn.rpow_const differentiableOn_id fun x hx ↦ Or.inl (ha.trans_le hx).ne'
  · intro x hx
    have hx_pos : 0 < x := ha.trans_le hx
    have hderiv1_nhds : (deriv fun y : ℝ ↦ y ^ q) =ᶠ[nhds x] fun y : ℝ ↦ q * y ^ (q - 1) := by
      filter_upwards [Ioi_mem_nhds hx_pos] with y hy
      exact (Real.hasDerivAt_rpow_const (Or.inl hy.ne')).deriv
    have hd2 : HasDerivAt (deriv fun y : ℝ ↦ y ^ q) (q * (q - 1) * x ^ (q - 2)) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ q * y ^ (q - 1)) (q * (q - 1) * x ^ (q - 2)) x := by
        have h0 := (Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl hx_pos.ne')).const_mul q
        refine h0.congr_deriv ?_
        rw [show q - 1 - 1 = q - 2 by ring]; ring
      exact h1.congr_of_eventuallyEq hderiv1_nhds
    change 0 ≤ deriv (deriv fun y : ℝ ↦ y ^ q) x
    rw [hd2.deriv]
    exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hq.le (by linarith))
      (Real.rpow_nonneg hx_pos.le _)

private lemma lintegral_piLp_rpow_eq_sum {K J T : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {s : Fin K → ℝ} {μ : Measure (Hist K J T × (Fin K → ℝ))} :
    (∑ k : Fin K, ∫⁻ ω, ENNReal.ofReal (|ω.2 k - s k| ^ p.toReal) ∂μ) =
      ∫⁻ ω, ENNReal.ofReal (‖WithLp.toLp p (ω.2 - s)‖ ^ p.toReal) ∂μ := by
  have hr_pos : 0 < p.toReal :=
    zero_lt_one.trans_le (by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p))
  have hm : ∀ k : Fin K,
      Measurable fun ω : Hist K J T × (Fin K → ℝ) ↦ ENNReal.ofReal (|ω.2 k - s k| ^ p.toReal) :=
    fun k ↦ (((continuous_abs (G := ℝ)).measurable.comp
      (((measurable_pi_apply k).comp measurable_snd).sub_const _)).pow_const
      p.toReal).ennreal_ofReal
  rw [← lintegral_finsetSum Finset.univ fun k _ ↦ hm k]
  refine lintegral_congr fun ω ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) _]
  congr 1
  rw [PiLp.norm_eq_sum hr_pos,
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    one_div_mul_cancel hr_pos.ne', Real.rpow_one]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [Real.norm_eq_abs]

private lemma van_trees_fixed_radius_bound {K J T : ℕ} [NeZero K] [NeZero J] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) (alg : SequentialAlgorithm K J T) {B : ℝ}
    {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ} (hB : 0 < B) (hσ : ∀ k j, 0 < σ k j)
    (hc : ∀ j, 0 < c j)
    (hcost : ∀ s : Fin K → ℝ,
      ∀ᵐ ω ∂(runMeasure alg (gaussianScoreEnv s σ)), totalCost c ω.1 ≤ B)
    {M : ℝ} (hM_nn : 0 ≤ M)
    (hM_ub : ∀ s : Fin K → ℝ,
      ∫⁻ ω, ENNReal.ofReal (‖WithLp.toLp p (ω.2 - s)‖ ^ p.toReal)
        ∂(runMeasure alg (gaussianScoreEnv s σ)) ≤ ENNReal.ofReal M)
    {r : ℝ} (hr : 0 < r) :
    (√(2 * Real.pi * Real.exp 1) / lpMaxEntropyConst p.toReal *
        √(optimalAllocObj p σ c /
          (B + (Real.pi ^ 2 / r ^ 2) * ∑ k : Fin K, minCostVar σ c k))) ^ p.toReal ≤ M := by
  have hr1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  have hr_pos : 0 < p.toReal := by linarith
  let μ_r : Measure (Fin K → ℝ) := cosineSqProdPrior K r
  let ν₀ : Measure ℝ := cosineSqPriorMeasure 0 r
  let _ : IsProbabilityMeasure ν₀ := isProbabilityMeasure_cosineSqPriorMeasure 0 hr
  let _ : IsProbabilityMeasure μ_r := isProbabilityMeasure_cosineSqProdPrior K hr
  let C_I : ℝ := coordPrecBound T σ
  have hC_I_nn : 0 ≤ C_I := coordPrecBound_nonneg T hσ
  have hupd_meas : ∀ k : Fin K,
      Measurable fun q : (Fin K → ℝ) × ℝ ↦ Function.update q.1 k q.2 := fun k ↦
    measurable_pi_iff.mpr fun i ↦ by
      by_cases hi : i = k
      · subst hi; simpa using measurable_snd
      · simp only [Function.update, hi, ↓reduceDIte]
        exact (measurable_pi_apply i).comp measurable_fst
  have hcoord_step : ∀ k : Fin K,
      (√(2 * Real.pi * Real.exp 1) / lpMaxEntropyConst p.toReal) ^ p.toReal *
          ((∫ s : Fin K → ℝ,
              (∫ ω, gaussCoordPrec σ ω.1 k ∂(runMeasure alg (gaussianScoreEnv s σ))) ∂μ_r) +
            Real.pi ^ 2 / r ^ 2) ^ (-(p.toReal / 2)) ≤
        (∫⁻ s : Fin K → ℝ,
          ∫⁻ ω, ENNReal.ofReal (|ω.2 k - s k| ^ p.toReal)
            ∂(runMeasure alg (gaussianScoreEnv s σ)) ∂μ_r).toReal := fun k ↦ by
    let I_fn : (Fin K → ℝ) → ℝ := fun s ↦
      ∫ ω, gaussCoordPrec σ ω.1 k ∂(runMeasure alg (gaussianScoreEnv s σ))
    have hI_fn_meas : Measurable I_fn := by
      have hgm : Measurable fun q : (Fin K → ℝ) × (Hist K J T × (Fin K → ℝ)) ↦
          gaussCoordPrec σ q.2.1 k :=
        (measurable_gaussCoordPrec σ k).comp (measurable_fst.comp measurable_snd)
      simpa [gaussRunKernel_apply] using
        (MeasureTheory.StronglyMeasurable.integral_kernel_prod_right'
          (κ := gaussRunKernel alg hσ) hgm.stronglyMeasurable).measurable
    have hI_fn_bd : ∀ s : Fin K → ℝ, 0 ≤ I_fn s ∧ I_fn s ≤ C_I := fun s ↦ by
      have hm_prec : Measurable fun ω : Hist K J T × (Fin K → ℝ) ↦ gaussCoordPrec σ ω.1 k :=
        (measurable_gaussCoordPrec σ k).comp measurable_fst
      have hint_prec : Integrable (fun ω : Hist K J T × (Fin K → ℝ) ↦ gaussCoordPrec σ ω.1 k)
          (runMeasure alg (gaussianScoreEnv s σ)) :=
        Integrable.of_bound hm_prec.aestronglyMeasurable C_I (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (gaussCoordPrec_nonneg σ ω.1 k)]
          exact gaussCoordPrec_le_bound hσ ω.1 k)
      refine ⟨integral_nonneg fun ω ↦ gaussCoordPrec_nonneg σ ω.1 k, ?_⟩
      calc ∫ ω, gaussCoordPrec σ ω.1 k ∂(runMeasure alg (gaussianScoreEnv s σ))
          ≤ ∫ _, C_I ∂(runMeasure alg (gaussianScoreEnv s σ)) :=
            integral_mono hint_prec (integrable_const C_I) fun ω ↦
              gaussCoordPrec_le_bound hσ ω.1 k
        _ = C_I := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    let f_avg : (Fin K → ℝ) → ℝ := fun s₀ ↦
      (∫ θ : ℝ, I_fn (Function.update s₀ k θ) ∂ν₀) + Real.pi ^ 2 / r ^ 2
    have hf_avg_meas : Measurable f_avg := by
      have hm_comp : Measurable fun p : (Fin K → ℝ) × ℝ ↦ I_fn (Function.update p.1 k p.2) :=
        hI_fn_meas.comp (hupd_meas k)
      let κν : Kernel (Fin K → ℝ) ℝ := Kernel.const (Fin K → ℝ) ν₀
      have hsm := MeasureTheory.StronglyMeasurable.integral_kernel_prod_right'
        (κ := κν) hm_comp.stronglyMeasurable
      exact hsm.measurable.add_const (Real.pi ^ 2 / r ^ 2)
    have hf_avg_bd : ∀ s₀, Real.pi ^ 2 / r ^ 2 ≤ f_avg s₀ ∧ f_avg s₀ ≤ C_I + Real.pi ^ 2 / r ^ 2 :=
      fun s₀ ↦ by
        have hint : Integrable (fun θ ↦ I_fn (Function.update s₀ k θ)) ν₀ :=
          Integrable.of_bound (hI_fn_meas.comp (measurable_update_coord s₀ k)).aestronglyMeasurable
            C_I (ae_of_all _ fun θ ↦ by
              rw [Real.norm_of_nonneg (hI_fn_bd _).1]; exact (hI_fn_bd _).2)
        have hlo : 0 ≤ ∫ θ, I_fn (Function.update s₀ k θ) ∂ν₀ :=
          integral_nonneg fun θ ↦ (hI_fn_bd _).1
        have hhi : ∫ θ, I_fn (Function.update s₀ k θ) ∂ν₀ ≤ C_I :=
          (integral_mono hint (integrable_const C_I) fun θ ↦ (hI_fn_bd _).2).trans_eq
            (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])
        exact ⟨by dsimp [f_avg]; linarith, by dsimp [f_avg]; linarith⟩
    have hf_avg_int : Integrable f_avg μ_r :=
      Integrable.of_bound hf_avg_meas.aestronglyMeasurable (C_I + Real.pi ^ 2 / r ^ 2)
        (ae_of_all _ fun s₀ ↦ by
          rw [Real.norm_of_nonneg (by
            linarith [(hf_avg_bd s₀).1, (by positivity : 0 < Real.pi ^ 2 / r ^ 2)])]
          exact (hf_avg_bd s₀).2)
    let g_pow : ℝ → ℝ := fun x ↦ x ^ (-(p.toReal / 2))
    have hg_pow_int : Integrable (g_pow ∘ f_avg) μ_r := by
      have hm_g : Measurable (g_pow ∘ f_avg) := (hf_avg_meas.pow_const _ : Measurable _)
      refine Integrable.of_bound hm_g.aestronglyMeasurable
        ((Real.pi ^ 2 / r ^ 2) ^ (-(p.toReal / 2))) (ae_of_all _ fun s₀ ↦ ?_)
      have h_pos : 0 < f_avg s₀ := lt_of_lt_of_le (by positivity) (hf_avg_bd s₀).1
      have h_nn : 0 ≤ (g_pow ∘ f_avg) s₀ := Real.rpow_nonneg h_pos.le _
      exact (Real.norm_of_nonneg h_nn).trans_le
        (Real.rpow_le_rpow_of_nonpos (by positivity) (hf_avg_bd s₀).1 (by linarith))
    have hconv : ConvexOn ℝ (Ici (Real.pi ^ 2 / r ^ 2)) g_pow :=
      convexOn_rpow_neg_Ici (by positivity) (by linarith)
    have hcont : ContinuousOn g_pow (Ici (Real.pi ^ 2 / r ^ 2)) :=
      ContinuousOn.rpow_const continuousOn_id fun x hx ↦
        Or.inl (lt_of_lt_of_le (by positivity) hx).ne'
    have hjen := hconv.map_integral_le hcont isClosed_Ici (ae_of_all _ fun s₀ ↦ (hf_avg_bd s₀).1)
      hf_avg_int hg_pow_int
    have hpt_vt : ∀ s₀ : Fin K → ℝ,
        ENNReal.ofReal ((√(2 * Real.pi * Real.exp 1) / lpMaxEntropyConst p.toReal) ^ p.toReal *
            g_pow (f_avg s₀)) ≤
          ∫⁻ θ : ℝ, ∫⁻ ω, ENNReal.ofReal (|ω.2 k - (Function.update s₀ k θ) k| ^ p.toReal)
            ∂(runMeasure alg (gaussianScoreEnv (Function.update s₀ k θ) σ)) ∂ν₀ := fun s₀ ↦ by
      let κ := gaussCoordKernel alg hσ s₀ k
      have hm_risk : Measurable fun q : ℝ × (Hist K J T × (Fin K → ℝ)) ↦
          |q.2.2 k - q.1| ^ p.toReal := by
        have hm_sub : Measurable fun q : ℝ × (Hist K J T × (Fin K → ℝ)) ↦ q.2.2 k - q.1 :=
          ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)).sub measurable_fst
        exact ((continuous_abs (G := ℝ)).measurable.comp hm_sub).pow_const p.toReal
      have h_risk : Integrable (fun q : ℝ × (Hist K J T × (Fin K → ℝ)) ↦
          |q.2.2 k - q.1| ^ p.toReal) (ν₀ ⊗ₘ κ) := by
        refine ⟨hm_risk.aestronglyMeasurable, ?_⟩
        have heq_norm : (fun q : ℝ × (Hist K J T × (Fin K → ℝ)) ↦ ‖|q.2.2 k - q.1| ^ p.toReal‖ₑ) =
            fun q ↦ ENNReal.ofReal (|q.2.2 k - q.1| ^ p.toReal) := funext fun q ↦ by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        change ∫⁻ q, ‖|q.2.2 k - q.1| ^ p.toReal‖ₑ ∂(ν₀ ⊗ₘ κ) < ⊤
        rw [heq_norm, Measure.lintegral_compProd (hm_risk.ennreal_ofReal)]
        have hθ_ub : ∀ θ : ℝ,
            ∫⁻ ω, ENNReal.ofReal (|ω.2 k - θ| ^ p.toReal) ∂(κ θ) ≤ ENNReal.ofReal M := fun θ ↦ by
          have hs_eq : θ = (Function.update s₀ k θ) k := (Function.update_self k θ s₀).symm
          calc ∫⁻ ω, ENNReal.ofReal (|ω.2 k - θ| ^ p.toReal) ∂(κ θ)
              ≤ ∫⁻ ω, ENNReal.ofReal (‖WithLp.toLp p (ω.2 - Function.update s₀ k θ)‖ ^ p.toReal)
                  ∂(κ θ) := lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal <| by
                conv_lhs => rw [hs_eq]
                refine Real.rpow_le_rpow (abs_nonneg _) ?_ hr_pos.le
                have hn := PiLp.norm_apply_le (WithLp.toLp p (ω.2 - Function.update s₀ k θ)) k
                rwa [Real.norm_eq_abs] at hn
            _ ≤ ENNReal.ofReal M := by
                rw [gaussCoordKernel_apply]; exact hM_ub (Function.update s₀ k θ)
        exact lt_of_le_of_lt
          ((lintegral_mono hθ_ub).trans_eq (by rw [lintegral_const, measure_univ, mul_one]))
          ENNReal.ofReal_lt_top
      have hvt := lp_van_trees_cosineSqPriorMeasure (s₀ := 0) hr
        (isRegularScoreChannel_gaussCoordKernel alg hσ s₀ k (0 - r) (0 + r))
        hr_pos (θhat := fun ω ↦ ω.2 k)
        ((measurable_pi_apply k).comp measurable_snd) h_risk
      have hfish : (∫ θ : ℝ, (∫ ω, gaussCoordScore σ k θ ω.1 ^ 2 ∂(κ θ)) ∂ν₀) +
          Real.pi ^ 2 / r ^ 2 = f_avg s₀ := by
        dsimp only [f_avg, I_fn]
        congr 1; refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
        dsimp only [κ]
        rw [integral_gaussCoordScore_sq_eq_prec alg hσ s₀ k θ, gaussCoordKernel_apply]
      rw [hfish] at hvt
      have hrhs : ENNReal.ofReal (∫ q, |q.2.2 k - q.1| ^ p.toReal ∂(ν₀ ⊗ₘ κ)) =
          ∫⁻ θ : ℝ, ∫⁻ ω, ENNReal.ofReal (|ω.2 k - (Function.update s₀ k θ) k| ^ p.toReal)
            ∂(runMeasure alg (gaussianScoreEnv (Function.update s₀ k θ) σ)) ∂ν₀ := by
        rw [ofReal_integral_eq_lintegral_ofReal h_risk
            (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
          Measure.lintegral_compProd (hm_risk.ennreal_ofReal)]
        simp_rw [κ, gaussCoordKernel_apply]
        refine lintegral_congr fun θ ↦ lintegral_congr fun ω ↦ ?_
        simp [Function.update_self]
      exact (ENNReal.ofReal_le_ofReal hvt).trans_eq hrhs
    have hmean_I : ∫ s₀ : Fin K → ℝ, f_avg s₀ ∂μ_r =
        (∫ s : Fin K → ℝ, I_fn s ∂μ_r) + Real.pi ^ 2 / r ^ 2 := by
      have hm_upd : (μ_r.prod ν₀).map (fun q : (Fin K → ℝ) × ℝ ↦ Function.update q.1 k q.2) = μ_r :=
        cosineSqProdPrior_map_update K hr k
      have hI_int : Integrable I_fn μ_r := Integrable.of_bound hI_fn_meas.aestronglyMeasurable C_I
        (ae_of_all _ fun s ↦ by rw [Real.norm_of_nonneg (hI_fn_bd s).1]; exact (hI_fn_bd s).2)
      have hI_prod : Integrable (fun q : (Fin K → ℝ) × ℝ ↦ I_fn (Function.update q.1 k q.2))
          (μ_r.prod ν₀) := by
        rw [← hm_upd] at hI_int
        exact (integrable_map_measure hI_fn_meas.aestronglyMeasurable
          (hupd_meas k).aemeasurable).mp hI_int
      have hadd : ∫ s₀ : Fin K → ℝ, f_avg s₀ ∂μ_r =
          (∫ s₀ : Fin K → ℝ, (∫ θ : ℝ, I_fn (Function.update s₀ k θ) ∂ν₀) ∂μ_r) +
            Real.pi ^ 2 / r ^ 2 := by
        have hint1 : Integrable (fun s₀ : Fin K → ℝ ↦ ∫ θ : ℝ, I_fn (Function.update s₀ k θ) ∂ν₀)
            μ_r := by
          have : (fun s₀ : Fin K → ℝ ↦ ∫ θ : ℝ, I_fn (Function.update s₀ k θ) ∂ν₀) =
              fun s₀ ↦ f_avg s₀ - Real.pi ^ 2 / r ^ 2 := funext fun _ ↦ by dsimp [f_avg]; ring
          rw [this]; exact hf_avg_int.sub (integrable_const _)
        dsimp [f_avg]; rw [integral_add hint1 (integrable_const _), integral_const, probReal_univ,
          smul_eq_mul, one_mul]
      rw [hadd, ← integral_prod _ hI_prod, ← integral_map (hupd_meas k).aemeasurable
        hI_fn_meas.aestronglyMeasurable, hm_upd]
    have hR_int_meas : Measurable fun s : Fin K → ℝ ↦
        ∫⁻ ω, ENNReal.ofReal (|ω.2 k - s k| ^ p.toReal)
          ∂(runMeasure alg (gaussianScoreEnv s σ)) := by
      have hm_f : Measurable fun q : (Fin K → ℝ) × (Hist K J T × (Fin K → ℝ)) ↦
          ENNReal.ofReal (|q.2.2 k - q.1 k| ^ p.toReal) :=
        (((continuous_abs (G := ℝ)).measurable.comp
          (((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)).sub
            ((measurable_pi_apply k).comp measurable_fst))).pow_const p.toReal).ennreal_ofReal
      simpa [gaussRunKernel_apply] using
        hm_f.lintegral_kernel_prod_right' (κ := gaussRunKernel alg hσ)
    have hR_le_M : (∫⁻ s : Fin K → ℝ,
        ∫⁻ ω, ENNReal.ofReal (|ω.2 k - s k| ^ p.toReal)
          ∂(runMeasure alg (gaussianScoreEnv s σ)) ∂μ_r) ≤ ENNReal.ofReal M := by
      calc (∫⁻ s, ∫⁻ ω, ENNReal.ofReal (|ω.2 k - s k| ^ p.toReal)
              ∂(runMeasure alg (gaussianScoreEnv s σ)) ∂μ_r)
          ≤ ∫⁻ s, ∫⁻ ω, ENNReal.ofReal (‖WithLp.toLp p (ω.2 - s)‖ ^ p.toReal)
              ∂(runMeasure alg (gaussianScoreEnv s σ)) ∂μ_r :=
            lintegral_mono fun s ↦ lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal <|
              Real.rpow_le_rpow (abs_nonneg _)
                (by
                  have hn := PiLp.norm_apply_le (WithLp.toLp p (ω.2 - s)) k
                  rwa [Real.norm_eq_abs] at hn) hr_pos.le
        _ ≤ ∫⁻ _ : Fin K → ℝ, ENNReal.ofReal M ∂μ_r := lintegral_mono hM_ub
        _ = ENNReal.ofReal M := by simp
    have hR_ne_top : (∫⁻ s : Fin K → ℝ,
        ∫⁻ ω, ENNReal.ofReal (|ω.2 k - s k| ^ p.toReal)
          ∂(runMeasure alg (gaussianScoreEnv s σ)) ∂μ_r) ≠ ⊤ :=
      (hR_le_M.trans_lt ENNReal.ofReal_lt_top).ne
    have hRHS_fubini :
        (∫⁻ s₀ : Fin K → ℝ, ∫⁻ θ : ℝ,
            ∫⁻ ω, ENNReal.ofReal (|ω.2 k - (Function.update s₀ k θ) k| ^ p.toReal)
              ∂(runMeasure alg (gaussianScoreEnv (Function.update s₀ k θ) σ)) ∂ν₀ ∂μ_r) =
          ∫⁻ s : Fin K → ℝ,
            ∫⁻ ω, ENNReal.ofReal (|ω.2 k - s k| ^ p.toReal)
              ∂(runMeasure alg (gaussianScoreEnv s σ)) ∂μ_r := by
      have hm_prod : Measurable fun q : (Fin K → ℝ) × ℝ ↦
          ∫⁻ ω, ENNReal.ofReal (|ω.2 k - (Function.update q.1 k q.2) k| ^ p.toReal)
            ∂(runMeasure alg (gaussianScoreEnv (Function.update q.1 k q.2) σ)) :=
        hR_int_meas.comp (hupd_meas k)
      dsimp only [μ_r, ν₀]
      rw [← lintegral_prod _ hm_prod.aemeasurable]
      conv_rhs =>
        rw [← cosineSqProdPrior_map_update K hr k, lintegral_map hR_int_meas (hupd_meas k)]
    have hC_nn : 0 ≤ (√(2 * Real.pi * Real.exp 1) / lpMaxEntropyConst p.toReal) ^ p.toReal :=
      Real.rpow_nonneg (div_nonneg (Real.sqrt_nonneg _) (lpMaxEntropyConst_pos hr_pos).le) _
    have h_lhs_le : (√(2 * Real.pi * Real.exp 1) / lpMaxEntropyConst p.toReal) ^ p.toReal *
          g_pow (∫ s₀, f_avg s₀ ∂μ_r) ≤
        ∫ s₀ : Fin K → ℝ, (√(2 * Real.pi * Real.exp 1) / lpMaxEntropyConst p.toReal) ^ p.toReal *
          g_pow (f_avg s₀) ∂μ_r :=
      (mul_le_mul_of_nonneg_left hjen hC_nn).trans_eq (integral_const_mul _ _).symm
    have h_int_toReal :
        ENNReal.ofReal (∫ s₀ : Fin K → ℝ,
            (√(2 * Real.pi * Real.exp 1) / lpMaxEntropyConst p.toReal) ^ p.toReal *
              g_pow (f_avg s₀) ∂μ_r) ≤
          ∫⁻ s : Fin K → ℝ,
            ∫⁻ ω, ENNReal.ofReal (|ω.2 k - s k| ^ p.toReal)
              ∂(runMeasure alg (gaussianScoreEnv s σ)) ∂μ_r := by
      change ENNReal.ofReal (∫ s₀ : Fin K → ℝ,
          (√(2 * Real.pi * Real.exp 1) / lpMaxEntropyConst p.toReal) ^ p.toReal *
            (g_pow ∘ f_avg) s₀ ∂μ_r) ≤ _
      rw [ofReal_integral_eq_lintegral_ofReal (hg_pow_int.const_mul _)
        (ae_of_all _ fun s₀ ↦ mul_nonneg hC_nn (Real.rpow_nonneg
          (by linarith [(hf_avg_bd s₀).1, (by positivity : 0 < Real.pi ^ 2 / r ^ 2)]) _)),
        ← hRHS_fubini]
      exact lintegral_mono hpt_vt
    have hint_nn : 0 ≤ ∫ s₀ : Fin K → ℝ,
        (√(2 * Real.pi * Real.exp 1) / lpMaxEntropyConst p.toReal) ^ p.toReal *
          g_pow (f_avg s₀) ∂μ_r :=
      integral_nonneg fun s₀ ↦ mul_nonneg hC_nn (Real.rpow_nonneg
        (lt_of_lt_of_le (by positivity) (hf_avg_bd s₀).1).le _)
    have h_toReal_le := ENNReal.toReal_le_of_le_ofReal ENNReal.toReal_nonneg
      (h_int_toReal.trans_eq (ENNReal.ofReal_toReal hR_ne_top).symm)
    rw [ENNReal.toReal_ofReal hint_nn] at h_toReal_le
    rw [hmean_I] at h_lhs_le
    exact h_lhs_le.trans h_toReal_le
  let Nbar : Fin K → Fin J → ℝ := fun k j ↦
    ∫ s : Fin K → ℝ,
      (∫ ω, (pullCount ω.1 k j : ℝ) ∂(runMeasure alg (gaussianScoreEnv s σ))) ∂μ_r
  have hpull_meas : ∀ k j, Measurable fun s : Fin K → ℝ ↦
      ∫ ω, (pullCount ω.1 k j : ℝ) ∂(runMeasure alg (gaussianScoreEnv s σ)) := fun k j ↦ by
    have hm : Measurable fun q : (Fin K → ℝ) × (Hist K J T × (Fin K → ℝ)) ↦
        (pullCount q.2.1 k j : ℝ) :=
      (measurable_from_top.comp (measurable_pullCount k j)).comp
        (measurable_fst.comp measurable_snd)
    simpa [gaussRunKernel_apply] using
      (MeasureTheory.StronglyMeasurable.integral_kernel_prod_right'
        (κ := gaussRunKernel alg hσ) hm.stronglyMeasurable).measurable
  have hpull_bd : ∀ s k j,
      0 ≤ (∫ ω, (pullCount ω.1 k j : ℝ) ∂(runMeasure alg (gaussianScoreEnv s σ))) ∧
      (∫ ω, (pullCount ω.1 k j : ℝ) ∂(runMeasure alg (gaussianScoreEnv s σ))) ≤ T := fun s k j ↦ by
    have hm_pc : Measurable fun ω : Hist K J T × (Fin K → ℝ) ↦ (pullCount ω.1 k j : ℝ) :=
      (measurable_from_top.comp (measurable_pullCount k j)).comp measurable_fst
    have hint : Integrable (fun ω : Hist K J T × (Fin K → ℝ) ↦ (pullCount ω.1 k j : ℝ))
        (runMeasure alg (gaussianScoreEnv s σ)) :=
      Integrable.of_bound hm_pc.aestronglyMeasurable T (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast pullCount_le ω.1 k j)
    refine ⟨integral_nonneg fun _ ↦ Nat.cast_nonneg _, ?_⟩
    calc ∫ ω, (pullCount ω.1 k j : ℝ) ∂(runMeasure alg (gaussianScoreEnv s σ))
        ≤ ∫ _, (T : ℝ) ∂(runMeasure alg (gaussianScoreEnv s σ)) :=
          integral_mono hint (integrable_const _) fun ω ↦ by exact_mod_cast pullCount_le ω.1 k j
      _ = T := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hpull_int : ∀ k j, Integrable (fun s : Fin K → ℝ ↦
      ∫ ω, (pullCount ω.1 k j : ℝ) ∂(runMeasure alg (gaussianScoreEnv s σ))) μ_r := fun k j ↦
    Integrable.of_bound (hpull_meas k j).aestronglyMeasurable T (ae_of_all _ fun s ↦ by
      rw [Real.norm_of_nonneg (hpull_bd s k j).1]; exact (hpull_bd s k j).2)
  have hNbar_nn : ∀ k j, 0 ≤ Nbar k j := fun k j ↦ integral_nonneg fun s ↦ (hpull_bd s k j).1
  have hNbar_cost : ∑ k : Fin K, ∑ j : Fin J, c j * Nbar k j ≤ B := by
    have hs_cost : ∀ s : Fin K → ℝ,
        ∑ k : Fin K, ∑ j : Fin J,
          c j * (∫ ω, (pullCount ω.1 k j : ℝ) ∂(runMeasure alg (gaussianScoreEnv s σ))) ≤ B :=
      fun s ↦ by
        have h1 := expected_pullCount_cost_le_of_ae_runMeasure (hcost s)
        simp_rw [← integral_pullCount_runMeasure alg (gaussianScoreEnv s σ)] at h1
        simp_rw [Finset.mul_sum] at h1
        rwa [Finset.sum_comm]
    have hsum_eq : ∑ k : Fin K, ∑ j : Fin J, c j * Nbar k j =
        ∫ s : Fin K → ℝ, ∑ k : Fin K, ∑ j : Fin J,
          c j * (∫ ω, (pullCount ω.1 k j : ℝ) ∂(runMeasure alg (gaussianScoreEnv s σ))) ∂μ_r := by
      dsimp only [Nbar]
      have hinner : ∀ k : Fin K,
          (∑ j : Fin J, c j * ∫ s : Fin K → ℝ,
            (∫ ω, (pullCount ω.1 k j : ℝ) ∂(runMeasure alg (gaussianScoreEnv s σ))) ∂μ_r) =
          ∫ s : Fin K → ℝ, ∑ j : Fin J,
            c j * (∫ ω, (pullCount ω.1 k j : ℝ) ∂(runMeasure alg (gaussianScoreEnv s σ))) ∂μ_r :=
        fun k ↦ calc
          (∑ j : Fin J, c j * ∫ s : Fin K → ℝ,
            (∫ ω, (pullCount ω.1 k j : ℝ) ∂(runMeasure alg (gaussianScoreEnv s σ))) ∂μ_r)
              = ∑ j : Fin J, ∫ s : Fin K → ℝ, c j *
                  (∫ ω, (pullCount ω.1 k j : ℝ) ∂(runMeasure alg (gaussianScoreEnv s σ))) ∂μ_r :=
                Finset.sum_congr rfl fun j _ ↦ (integral_const_mul _ _).symm
          _ = ∫ s : Fin K → ℝ, ∑ j : Fin J, c j *
                (∫ ω, (pullCount ω.1 k j : ℝ) ∂(runMeasure alg (gaussianScoreEnv s σ))) ∂μ_r :=
                (integral_finsetSum Finset.univ fun j _ ↦ (hpull_int k j).const_mul (c j)).symm
      simp_rw [hinner]
      exact (integral_finsetSum Finset.univ fun k _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ (hpull_int k j).const_mul (c j)).symm
    have hint_cost : Integrable (fun s : Fin K → ℝ ↦ ∑ k : Fin K, ∑ j : Fin J,
        c j * (∫ ω, (pullCount ω.1 k j : ℝ) ∂(runMeasure alg (gaussianScoreEnv s σ)))) μ_r :=
      integrable_finsetSum Finset.univ fun k _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ (hpull_int k j).const_mul (c j)
    rw [hsum_eq]
    exact (integral_mono hint_cost (integrable_const B) hs_cost).trans_eq
      (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])
  have hprec_eq : ∀ k : Fin K,
      ∫ s : Fin K → ℝ,
        (∫ ω, gaussCoordPrec σ ω.1 k ∂(runMeasure alg (gaussianScoreEnv s σ))) ∂μ_r =
      ∑ j : Fin J, Nbar k j / (σ k j) ^ 2 := fun k ↦ by
    have hs_eq : ∀ s : Fin K → ℝ,
        (∫ ω, gaussCoordPrec σ ω.1 k ∂(runMeasure alg (gaussianScoreEnv s σ))) =
        ∑ j : Fin J,
          (∫ ω, (pullCount ω.1 k j : ℝ) ∂(runMeasure alg (gaussianScoreEnv s σ))) / (σ k j) ^ 2 :=
      fun s ↦ by
        have hint_j : ∀ j : Fin J,
            Integrable (fun ω : Hist K J T × (Fin K → ℝ) ↦
              (pullCount ω.1 k j : ℝ) / (σ k j) ^ 2)
              (runMeasure alg (gaussianScoreEnv s σ)) := fun j ↦ by
          have hm_pc : Measurable fun ω : Hist K J T × (Fin K → ℝ) ↦ (pullCount ω.1 k j : ℝ) :=
            (measurable_from_top.comp (measurable_pullCount k j)).comp measurable_fst
          have hint_pc : Integrable (fun ω : Hist K J T × (Fin K → ℝ) ↦ (pullCount ω.1 k j : ℝ))
              (runMeasure alg (gaussianScoreEnv s σ)) :=
            Integrable.of_bound hm_pc.aestronglyMeasurable T (ae_of_all _ fun ω ↦ by
              rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast pullCount_le ω.1 k j)
          exact hint_pc.div_const _
        simp_rw [gaussCoordPrec_def]
        rw [integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [div_eq_mul_inv, integral_mul_const]
    simp_rw [hs_eq, div_eq_mul_inv]
    rw [integral_finsetSum Finset.univ fun j _ ↦ (hpull_int k j).mul_const _]
    refine Finset.sum_congr rfl fun j _ ↦ integral_mul_const _ _
  have hR_sum_le : ∑ k : Fin K, (∫⁻ s : Fin K → ℝ,
      ∫⁻ ω, ENNReal.ofReal (|ω.2 k - s k| ^ p.toReal)
        ∂(runMeasure alg (gaussianScoreEnv s σ)) ∂μ_r).toReal ≤ M := by
    have hR_meas : ∀ k : Fin K, Measurable fun s : Fin K → ℝ ↦
        ∫⁻ ω, ENNReal.ofReal (|ω.2 k - s k| ^ p.toReal)
          ∂(runMeasure alg (gaussianScoreEnv s σ)) := fun k ↦ by
      have hm_f : Measurable fun q : (Fin K → ℝ) × (Hist K J T × (Fin K → ℝ)) ↦
          ENNReal.ofReal (|q.2.2 k - q.1 k| ^ p.toReal) :=
        (((continuous_abs (G := ℝ)).measurable.comp
          (((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)).sub
            ((measurable_pi_apply k).comp measurable_fst))).pow_const p.toReal).ennreal_ofReal
      simpa [gaussRunKernel_apply] using
        hm_f.lintegral_kernel_prod_right' (κ := gaussRunKernel alg hσ)
    have hfin : ∀ k : Fin K, (∫⁻ s : Fin K → ℝ,
        ∫⁻ ω, ENNReal.ofReal (|ω.2 k - s k| ^ p.toReal)
          ∂(runMeasure alg (gaussianScoreEnv s σ)) ∂μ_r) ≠ ⊤ := fun k ↦ by
      have hle : (∫⁻ s, ∫⁻ ω, ENNReal.ofReal (|ω.2 k - s k| ^ p.toReal)
            ∂(runMeasure alg (gaussianScoreEnv s σ)) ∂μ_r) ≤ ENNReal.ofReal M := by
        calc _ ≤ ∫⁻ s, ∫⁻ ω, ENNReal.ofReal (‖WithLp.toLp p (ω.2 - s)‖ ^ p.toReal)
                ∂(runMeasure alg (gaussianScoreEnv s σ)) ∂μ_r :=
              lintegral_mono fun s ↦ lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal <|
                Real.rpow_le_rpow (abs_nonneg _)
                  (by
                    have hn := PiLp.norm_apply_le (WithLp.toLp p (ω.2 - s)) k
                    rwa [Real.norm_eq_abs] at hn) hr_pos.le
          _ ≤ ∫⁻ _ : Fin K → ℝ, ENNReal.ofReal M ∂μ_r := lintegral_mono hM_ub
          _ = ENNReal.ofReal M := by simp
      exact (hle.trans_lt ENNReal.ofReal_lt_top).ne
    rw [← ENNReal.toReal_sum fun k _ ↦ hfin k,
      ← lintegral_finsetSum Finset.univ fun k _ ↦ hR_meas k]
    have hsum_le_enn : (∫⁻ s : Fin K → ℝ, ∑ k : Fin K,
        ∫⁻ ω, ENNReal.ofReal (|ω.2 k - s k| ^ p.toReal)
          ∂(runMeasure alg (gaussianScoreEnv s σ)) ∂μ_r) ≤ ENNReal.ofReal M := by
      calc (∫⁻ s, ∑ k : Fin K, ∫⁻ ω, ENNReal.ofReal (|ω.2 k - s k| ^ p.toReal)
              ∂(runMeasure alg (gaussianScoreEnv s σ)) ∂μ_r)
          = ∫⁻ s, ∫⁻ ω, ENNReal.ofReal (‖WithLp.toLp p (ω.2 - s)‖ ^ p.toReal)
              ∂(runMeasure alg (gaussianScoreEnv s σ)) ∂μ_r :=
            lintegral_congr fun s ↦ lintegral_piLp_rpow_eq_sum hp
        _ ≤ ∫⁻ _ : Fin K → ℝ, ENNReal.ofReal M ∂μ_r := lintegral_mono hM_ub
        _ = ENNReal.ofReal M := by simp
    exact ENNReal.toReal_le_of_le_ofReal hM_nn hsum_le_enn
  let B_r : ℝ := B + (Real.pi ^ 2 / r ^ 2) * ∑ k : Fin K, minCostVar σ c k
  have hBr_pos : 0 < B_r := by
    have : 0 ≤ (Real.pi ^ 2 / r ^ 2) * ∑ k : Fin K, minCostVar σ c k :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ (minCostVar_pos hσ hc k).le)
    linarith
  let ω_r : Fin K → Fin J → ℝ := fun k j ↦
    (c j * Nbar k j +
      if j = optimalJudge σ c k then (Real.pi ^ 2 / r ^ 2) * minCostVar σ c k else 0) / B_r
  have hω_mem : ω_r ∈ knapsackSimplex K J := by
    rw [mem_knapsackSimplex_iff]
    refine ⟨fun k j ↦ div_nonneg (add_nonneg (mul_nonneg (hc j).le (hNbar_nn k j))
      (by
        split_ifs
        · exact mul_nonneg (by positivity) (minCostVar_pos hσ hc k).le
        · exact le_rfl))
      hBr_pos.le, ?_⟩
    have hrow : ∀ k : Fin K, ∑ j : Fin J, ω_r k j =
        ((∑ j : Fin J, c j * Nbar k j) + (Real.pi ^ 2 / r ^ 2) * minCostVar σ c k) / B_r :=
      fun k ↦ by
        have hite : (∑ j : Fin J,
            if j = optimalJudge σ c k then (Real.pi ^ 2 / r ^ 2) * minCostVar σ c k else 0) =
            (Real.pi ^ 2 / r ^ 2) * minCostVar σ c k := by simp
        simp_rw [ω_r, ← Finset.sum_div, Finset.sum_add_distrib, hite]
    simp_rw [hrow, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact (div_le_one hBr_pos).mpr (by dsimp [B_r]; linarith)
  have hω_pos : ∀ k : Fin K, ∃ j : Fin J, 0 < ω_r k j := fun k ↦
    ⟨optimalJudge σ c k, by
      simp only [ω_r, ↓reduceIte]
      exact div_pos (add_pos_of_nonneg_of_pos
        (mul_nonneg (hc _).le (hNbar_nn k _))
        (mul_pos (div_pos (sq_pos_of_pos Real.pi_pos) (sq_pos_of_pos hr))
          (minCostVar_pos hσ hc k))) hBr_pos⟩
  have hinfo_eq : ∀ k : Fin K,
      B_r * queryInfo σ c ω_r k =
        (∑ j : Fin J, Nbar k j / (σ k j) ^ 2) + Real.pi ^ 2 / r ^ 2 := fun k ↦ by
    rw [queryInfo_def, Finset.mul_sum]
    have hterm : ∀ j : Fin J,
        B_r * (ω_r k j / (c j * (σ k j) ^ 2)) =
          Nbar k j / (σ k j) ^ 2 +
            (if j = optimalJudge σ c k then Real.pi ^ 2 / r ^ 2 else 0) := fun j ↦ by
      dsimp only [ω_r]
      rw [← mul_div_assoc, mul_div_cancel₀ _ hBr_pos.ne']
      split_ifs with hj
      · subst hj
        rw [add_div, mul_div_mul_left _ _ (hc _).ne', ← minCostVar_def,
          mul_div_cancel_right₀ _ (minCostVar_pos hσ hc k).ne']
      · rw [add_zero, mul_div_mul_left _ _ (hc j).ne', add_zero]
    have hite : (∑ j : Fin J, if j = optimalJudge σ c k then Real.pi ^ 2 / r ^ 2 else 0) =
        Real.pi ^ 2 / r ^ 2 := by simp
    simp_rw [hterm, Finset.sum_add_distrib, hite]
  have hqi_pos : ∀ k : Fin K, 0 < queryInfo σ c ω_r k := fun k ↦
    (queryInfo_pos_iff hσ hc ((mem_knapsackSimplex_iff.mp hω_mem).1 k)).mpr (hω_pos k)
  have hopt_le := optimalAllocObj_le_allocObjective (p := p) hσ hc hω_mem hω_pos
  have halloc_nn : 0 ≤ allocObjective p σ c ω_r := by
    rw [allocObjective_def]; exact sq_nonneg _
  have hopt_nn : 0 ≤ optimalAllocObj p σ c := (optimalAllocObj_pos p hσ hc).le
  have hC_nn : 0 ≤ √(2 * Real.pi * Real.exp 1) / lpMaxEntropyConst p.toReal :=
    div_nonneg (Real.sqrt_nonneg _) (lpMaxEntropyConst_pos hr_pos).le
  have hsum_eq_alloc :
      ∑ k : Fin K,
          ((∑ j : Fin J, Nbar k j / (σ k j) ^ 2) + Real.pi ^ 2 / r ^ 2) ^ (-(p.toReal / 2)) =
        (allocObjective p σ c ω_r / B_r) ^ (p.toReal / 2) := by
    have hsum_q : ∑ k : Fin K, (queryInfo σ c ω_r k) ^ (-p.toReal / 2) =
        (allocObjective p σ c ω_r) ^ (p.toReal / 2) := by
      rw [allocObjective_eq_rpow_sum (Fact.out : 1 ≤ p) hp (fun k ↦ (hqi_pos k).le),
        ← Real.rpow_mul (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hqi_pos k).le _),
        show (2 / p.toReal) * (p.toReal / 2) = 1 by field_simp [hr_pos.ne'], Real.rpow_one]
    have hfactor : ∀ k : Fin K,
        ((∑ j : Fin J, Nbar k j / (σ k j) ^ 2) + Real.pi ^ 2 / r ^ 2) ^ (-(p.toReal / 2)) =
          B_r ^ (-(p.toReal / 2)) * (queryInfo σ c ω_r k) ^ (-p.toReal / 2) := fun k ↦ by
      rw [← hinfo_eq k, Real.mul_rpow hBr_pos.le (hqi_pos k).le, neg_div]
    simp_rw [hfactor, ← Finset.mul_sum, hsum_q]
    rw [Real.div_rpow halloc_nn hBr_pos.le, Real.rpow_neg hBr_pos.le]; ring
  calc (√(2 * Real.pi * Real.exp 1) / lpMaxEntropyConst p.toReal *
          √(optimalAllocObj p σ c / B_r)) ^ p.toReal
      = (√(2 * Real.pi * Real.exp 1) / lpMaxEntropyConst p.toReal) ^ p.toReal *
          (optimalAllocObj p σ c / B_r) ^ (p.toReal / 2) := by
        rw [Real.mul_rpow hC_nn (Real.sqrt_nonneg _),
          Real.sqrt_eq_rpow (optimalAllocObj p σ c / B_r),
          ← Real.rpow_mul (div_nonneg hopt_nn hBr_pos.le), one_div_mul_eq_div]
    _ ≤ (√(2 * Real.pi * Real.exp 1) / lpMaxEntropyConst p.toReal) ^ p.toReal *
          (allocObjective p σ c ω_r / B_r) ^ (p.toReal / 2) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (div_nonneg hopt_nn hBr_pos.le)
            (div_le_div_of_nonneg_right hopt_le hBr_pos.le) (by positivity))
          (Real.rpow_nonneg hC_nn _)
    _ = ∑ k : Fin K,
          (√(2 * Real.pi * Real.exp 1) / lpMaxEntropyConst p.toReal) ^ p.toReal *
            ((∫ s : Fin K → ℝ,
              (∫ ω, gaussCoordPrec σ ω.1 k ∂(runMeasure alg (gaussianScoreEnv s σ))) ∂μ_r) +
                Real.pi ^ 2 / r ^ 2) ^ (-(p.toReal / 2)) := by
        rw [← hsum_eq_alloc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hprec_eq k]
    _ ≤ ∑ k : Fin K,
          (∫⁻ s : Fin K → ℝ,
            ∫⁻ ω, ENNReal.ofReal (|ω.2 k - s k| ^ p.toReal)
              ∂(runMeasure alg (gaussianScoreEnv s σ)) ∂μ_r).toReal :=
        Finset.sum_le_sum fun k _ ↦ hcoord_step k
    _ ≤ M := hR_sum_le

/-- **Theorem F.8 — Unconditional `∫⁻` form (`\label{thm:lower-bound-van-trees}`,
`906Gaussian.tex:155`, `907Proof-Gaussian.tex:196-258`)**: for `1 ≤ p < ∞` and every
budget-feasible adaptive algorithm `alg`,
`(√(2πe) / C_ME(p)) * √(𝒜_p*(σ, c) / B) ≤`
`(⨆ s, ∫⁻ ω, ‖ω.2 - s‖_p^p ∂(runMeasure alg (gaussianScoreEnv s σ))) ^ (1 / p)`. -/
theorem gaussian_van_trees_lower_lintegral {K J T : ℕ} [NeZero K] [NeZero J] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) (alg : SequentialAlgorithm K J T) {B : ℝ}
    {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ} (hB : 0 < B) (hσ : ∀ k j, 0 < σ k j)
    (hc : ∀ j, 0 < c j)
    (hcost : ∀ s : Fin K → ℝ,
      ∀ᵐ ω ∂(runMeasure alg (gaussianScoreEnv s σ)), totalCost c ω.1 ≤ B) :
    ENNReal.ofReal (√(2 * Real.pi * Real.exp 1) / lpMaxEntropyConst p.toReal *
        √(optimalAllocObj p σ c / B)) ≤
      (⨆ s : Fin K → ℝ,
        ∫⁻ ω, ENNReal.ofReal (‖WithLp.toLp p (ω.2 - s)‖ ^ p.toReal)
          ∂(runMeasure alg (gaussianScoreEnv s σ))) ^ (1 / p.toReal) := by
  have hr1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  have hr_pos : 0 < p.toReal := by linarith
  have hC_nn : 0 ≤ √(2 * Real.pi * Real.exp 1) / lpMaxEntropyConst p.toReal :=
    div_nonneg (Real.sqrt_nonneg _) (lpMaxEntropyConst_pos hr_pos).le
  let M_enn : ℝ≥0∞ := ⨆ s : Fin K → ℝ,
    ∫⁻ ω, ENNReal.ofReal (‖WithLp.toLp p (ω.2 - s)‖ ^ p.toReal)
      ∂(runMeasure alg (gaussianScoreEnv s σ))
  change ENNReal.ofReal (√(2 * Real.pi * Real.exp 1) / lpMaxEntropyConst p.toReal *
    √(optimalAllocObj p σ c / B)) ≤ M_enn ^ (1 / p.toReal)
  by_cases htop : M_enn = ⊤
  · rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hr_pos)]; exact le_top
  let M : ℝ := M_enn.toReal
  have hM_eq : ENNReal.ofReal M = M_enn := ENNReal.ofReal_toReal htop
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have hM_ub : ∀ s : Fin K → ℝ,
      ∫⁻ ω, ENNReal.ofReal (‖WithLp.toLp p (ω.2 - s)‖ ^ p.toReal)
        ∂(runMeasure alg (gaussianScoreEnv s σ)) ≤ ENNReal.ofReal M := fun s ↦ by
    rw [hM_eq]
    exact le_iSup (fun s : Fin K → ℝ ↦
      ∫⁻ ω, ENNReal.ofReal (‖WithLp.toLp p (ω.2 - s)‖ ^ p.toReal)
        ∂(runMeasure alg (gaussianScoreEnv s σ))) s
  have h_rad : ∀ r : ℝ, 0 < r →
      (√(2 * Real.pi * Real.exp 1) / lpMaxEntropyConst p.toReal *
        √(optimalAllocObj p σ c /
          (B + (Real.pi ^ 2 / r ^ 2) * ∑ k : Fin K, minCostVar σ c k))) ^ p.toReal ≤ M :=
    fun r hr ↦ van_trees_fixed_radius_bound hp alg hB hσ hc hcost hM_nn hM_ub hr
  have htend : Tendsto
      (fun r : ℝ ↦ (√(2 * Real.pi * Real.exp 1) / lpMaxEntropyConst p.toReal *
        √(optimalAllocObj p σ c /
          (B + (Real.pi ^ 2 / r ^ 2) * ∑ k : Fin K, minCostVar σ c k))) ^ p.toReal)
      atTop (nhds ((√(2 * Real.pi * Real.exp 1) / lpMaxEntropyConst p.toReal *
        √(optimalAllocObj p σ c / B)) ^ p.toReal)) := by
    have hdiv : Tendsto (fun r : ℝ ↦ Real.pi ^ 2 / r ^ 2) atTop (nhds 0) := by
      simpa [div_eq_mul_inv, mul_zero] using (tendsto_const_nhds (x := Real.pi ^ 2)).mul
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
    have ht1 : Tendsto
        (fun r : ℝ ↦ B + (Real.pi ^ 2 / r ^ 2) * ∑ k : Fin K, minCostVar σ c k)
        atTop (nhds (B + 0 * ∑ k : Fin K, minCostVar σ c k)) :=
      tendsto_const_nhds.add (hdiv.mul tendsto_const_nhds)
    rw [zero_mul, add_zero] at ht1
    exact ((((tendsto_const_nhds.div ht1 hB.ne').sqrt).const_mul _).rpow_const
      (Or.inr hr_pos.le))
  have hM_ge : (√(2 * Real.pi * Real.exp 1) / lpMaxEntropyConst p.toReal *
      √(optimalAllocObj p σ c / B)) ^ p.toReal ≤ M :=
    le_of_tendsto htend (eventually_atTop.mpr ⟨1, fun r hr ↦ h_rad r (by linarith)⟩)
  have hrpow := ENNReal.rpow_le_rpow (hM_eq ▸ ENNReal.ofReal_le_ofReal hM_ge)
    (one_div_nonneg.mpr hr_pos.le)
  have hL_nn : 0 ≤ √(2 * Real.pi * Real.exp 1) / lpMaxEntropyConst p.toReal *
      √(optimalAllocObj p σ c / B) :=
    mul_nonneg hC_nn (Real.sqrt_nonneg _)
  rwa [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hL_nn _) (one_div_nonneg.mpr hr_pos.le),
    ← Real.rpow_mul hL_nn, mul_one_div_cancel hr_pos.ne', Real.rpow_one] at hrpow

/-- **Theorem F.8 — Bochner `∫` form (`\label{thm:lower-bound-van-trees}`,
`906Gaussian.tex:155`)**. -/
theorem gaussian_van_trees_lower_integral {K J T : ℕ} [NeZero K] [NeZero J] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) (alg : SequentialAlgorithm K J T) {B : ℝ}
    {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ} (hB : 0 < B) (hσ : ∀ k j, 0 < σ k j)
    (hc : ∀ j, 0 < c j)
    (hcost : ∀ s : Fin K → ℝ,
      ∀ᵐ ω ∂(runMeasure alg (gaussianScoreEnv s σ)), totalCost c ω.1 ≤ B)
    (hint : ∀ s : Fin K → ℝ,
      Integrable (fun ω ↦ ‖WithLp.toLp p (ω.2 - s)‖ ^ p.toReal)
        (runMeasure alg (gaussianScoreEnv s σ)))
    (hbdd : BddAbove (Set.range fun s : Fin K → ℝ ↦
      ∫ ω, ‖WithLp.toLp p (ω.2 - s)‖ ^ p.toReal ∂(runMeasure alg (gaussianScoreEnv s σ)))) :
    √(2 * Real.pi * Real.exp 1) / lpMaxEntropyConst p.toReal * √(optimalAllocObj p σ c / B) ≤
      (⨆ s : Fin K → ℝ,
        ∫ ω, ‖WithLp.toLp p (ω.2 - s)‖ ^ p.toReal
          ∂(runMeasure alg (gaussianScoreEnv s σ))) ^ (1 / p.toReal) := by
  have hr_pos : 0 < p.toReal :=
    lt_of_lt_of_le zero_lt_one (by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p))
  have hlin := gaussian_van_trees_lower_lintegral hp alg hB hσ hc hcost
  let M : ℝ := ⨆ s : Fin K → ℝ,
    ∫ ω, ‖WithLp.toLp p (ω.2 - s)‖ ^ p.toReal ∂(runMeasure alg (gaussianScoreEnv s σ))
  have hM_nn : 0 ≤ M :=
    le_trans (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (le_ciSup hbdd 0)
  have hsup_le : (⨆ s : Fin K → ℝ,
      ∫⁻ ω, ENNReal.ofReal (‖WithLp.toLp p (ω.2 - s)‖ ^ p.toReal)
        ∂(runMeasure alg (gaussianScoreEnv s σ))) ≤ ENNReal.ofReal M := by
    refine iSup_le fun s ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hint s)
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd s)
  have hrpow := (ENNReal.rpow_le_rpow hsup_le (one_div_nonneg.mpr hr_pos.le)).trans_eq
    (ENNReal.ofReal_rpow_of_nonneg hM_nn (one_div_nonneg.mpr hr_pos.le))
  exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hM_nn _)).mp (hlin.trans hrpow)

/-- **`p = 2` Constant-Wise Optimality (`906Gaussian.tex:164`, `907Proof-Gaussian.tex:212`)**:
at `p = 2`, `C_ME(2) = √(2πe)` and `m_2 = 1 = √(2πe) / C_ME(2) = (√(2πe) / C_ME(2)) ^ 2`. -/
theorem gaussianMomentConst_two_eq_vanTrees :
    lpMaxEntropyConst 2 = √(2 * Real.pi * Real.exp 1) ∧
      gaussianMomentConst 2 = 1 ∧
      √(2 * Real.pi * Real.exp 1) / lpMaxEntropyConst 2 = 1 ∧
      (√(2 * Real.pi * Real.exp 1) / lpMaxEntropyConst 2) ^ (2 : ℝ) = 1 := by
  have hme2 : lpMaxEntropyConst 2 = √(2 * Real.pi * Real.exp 1) := lpMaxEntropyConst_two
  have hm2 : gaussianMomentConst 2 = 1 := by
    rw [gaussianMomentConst_eq_gamma zero_lt_two]
    have hΓ : Real.Gamma ((2 + 1) / 2) = √Real.pi / 2 := by
      rw [show ((2 + 1) / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
        Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
    rw [hΓ, div_div, mul_comm 2 (√Real.pi), ← div_div,
      div_self (Real.sqrt_pos.mpr Real.pi_pos).ne', ← Real.sqrt_eq_rpow,
      ← Real.sqrt_mul zero_le_two]
    norm_num
  have hdiv : √(2 * Real.pi * Real.exp 1) / lpMaxEntropyConst 2 = 1 := by
    rw [hme2, div_self (Real.sqrt_pos.mpr (by positivity)).ne']
  exact ⟨hme2, hm2, hdiv, by rw [hdiv, Real.one_rpow]⟩

end Papers.arxiv_2605_23362
