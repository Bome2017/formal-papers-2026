module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minbo Gao, Zhengfeng Ji, and Chenghua Liu,
   "A Correlation-Gap Bound for Nonlinear Gaussian PCA",
   arXiv:2607.15035 (v1), https://arxiv.org/abs/2607.15035. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Submodular.CorrelationGap.UniformMatroid
public import Papers.arxiv_2607_15035.Defs
public import Papers.arxiv_2607_15035.ThresholdRelaxation

import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Data.Fin.Tuple.Sort
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Uniform-Matroid Bernoulli Comparison and Layer-Cake Bound for the KL Basis

This module formalizes Section 3.2 of *A Correlation-Gap Bound for Nonlinear Gaussian PCA*
(`arXiv:2607.15035v1`, `main.tex` lines 549--723):

* **Lemma 5** (, lines 549--612): recalled from
  `PaperLib.Optimization.CorrelationGap.UniformMatroid` as
  `Papers.arxiv_2607_15035.uniform_matroid_bernoulli` and
  `Papers.arxiv_2607_15035.uniform_matroid_bernoulli_card_gt`.
* **Layer-cake identities for $\mathrm{Top}_d$, $\mathrm{KL}_d$, $h_\tau$, and $\mathsf{U}_d$**
  (lines 639--720): Tonelli representation $\mathrm{KL}_d(\lambda) =
  \int_0^\infty \mathbb{E}\min(d, N_t)\,dt$, hinge layer-cake identity $h_\tau(u) =
  \int_\tau^\infty q(t)\,dt$, and $\mathsf{U}_d(\lambda) = \int_0^\infty \min(d, m(t))\,dt$.
* **Lemma 6** (, lines 614--723): for $1 \le d < r =
  \mathrm{rank}(\Sigma)$ and $\Sigma \succeq 0$,
  $$c_{d, r}\,\mathsf{U}_d(\lambda) \le \mathrm{KL}_d(\Sigma) \quad\text{and}\quad
    \mathsf{U}_d(\lambda) \le c_{d, r}^{-1}\,\mathrm{KL}_d(\Sigma).$$

## Main declarations

* `Papers.arxiv_2607_15035.uniform_matroid_bernoulli`,
  `Papers.arxiv_2607_15035.uniform_matroid_bernoulli_card_gt`: Lemma 5 recalls.
* `Papers.arxiv_2607_15035.sqGaussianTailProb`,
  `Papers.arxiv_2607_15035.sqGaussianLevelSum`: Gaussian squared-coordinate exceedance
  probabilities $q_i(t) = \mathbb{P}(\lambda_i Z_i^2 > t)$ and their sum $m(t)$.
* `Papers.arxiv_2607_15035.klRetainedEnergyVec_eq_setIntegral_Ioi`,
  `Papers.arxiv_2607_15035.hingeGaussianExpectation_eq_setIntegral_Ioi`,
  `Papers.arxiv_2607_15035.thresholdRelaxation_eq_setIntegral_Ioi_min`: layer-cake integral
  representations.
* `Papers.arxiv_2607_15035.correlationGapConst_mul_thresholdRelaxation_le_klRetainedEnergyVec`,
  `Papers.arxiv_2607_15035.correlationGapConst_mul_thresholdRelaxation_le_klRetainedEnergy`,
  `Papers.arxiv_2607_15035.thresholdRelaxation_le_inv_correlationGapConst_mul_klRetainedEnergy`:
  Lemma 6.

## Source correspondence

* `main.tex` lines 549--612: Lemma 5.
* `main.tex` lines 614--723: Lemma 6.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_15035

open PaperLib
open MeasureTheory Matrix Finset Function Filter Real Topology ProbabilityTheory Optimization
open scoped BigOperators RealInnerProductSpace NNReal MatrixOrder ENNReal

/-! ### Lemma 5: Uniform-matroid Bernoulli bound -/

/-- For jointly independent $\{0, 1\}$-valued random variables $I_1, \dots, I_r$ on a probability
space $(\Omega, P)$ and $1 \le d < r$,
$c_{d, r} \min(d, \sum_{i=1}^r \mathbb{E}[I_i]) \le \mathbb{E}[\min(d, \sum_{i=1}^r I_i)]$. -/
theorem uniform_matroid_bernoulli {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {r d : ℕ} (hd : 1 ≤ d) (hdr : d < r) {I : Fin r → Ω → ℝ}
    (hmeas : ∀ i, Measurable (I i)) (hindep : iIndepFun I P)
    (h01 : ∀ i ω, I i ω = 0 ∨ I i ω = 1) :
    correlationGapConst d r * min (d : ℝ) (∑ i : Fin r, ∫ ω, I i ω ∂P) ≤
      ∫ ω, min (d : ℝ) (∑ i : Fin r, I i ω) ∂P :=
  integral_min_sum_bernoulli_ge P hd hdr hmeas hindep h01

/-- Level-set form of the uniform-matroid Bernoulli bound: for jointly independent real random
variables $B_1, \dots, B_r$ on $(\Omega, P)$, $t \in \mathbb{R}$, and $1 \le d < r$,
$c_{d, r} \min(d, \sum_{i=1}^r P(B_i > t)) \le \mathbb{E}[\min(d, \#\{i : B_i > t\})]$. -/
theorem uniform_matroid_bernoulli_card_gt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {r d : ℕ} (hd : 1 ≤ d) (hdr : d < r) {B : Fin r → Ω → ℝ}
    (hmeas : ∀ i, Measurable (B i)) (hindep : iIndepFun B P) (t : ℝ) :
    correlationGapConst d r * min (d : ℝ) (∑ i : Fin r, P.real {ω | t < B i ω}) ≤
      ∫ ω, (min d #{i : Fin r | t < B i ω} : ℝ) ∂P :=
  integral_min_card_gt_ge P hd hdr hmeas hindep t

/-! ### Gaussian exceedance probabilities and Tonelli layer-cake for $\mathrm{KL}_d$ -/

/-- The marginal exceedance probability $q(u, t) := \mathbb{P}_{Z \sim N(0,1)}(u Z^2 > t)$ of a
scaled chi-squared variable $u Z^2$. -/
noncomputable def sqGaussianTailProb (u t : ℝ) : ℝ :=
  (gaussianReal 0 1).real {z : ℝ | t < u * z ^ 2}

/-- Defining equation for `sqGaussianTailProb`. -/
theorem sqGaussianTailProb_def (u t : ℝ) :
    sqGaussianTailProb u t = (gaussianReal 0 1).real {z : ℝ | t < u * z ^ 2} := by
  rw [sqGaussianTailProb]

/-- The expected exceedance count
$m(t) := \sum_{i=1}^r q_i(t) = \sum_{i=1}^r \mathbb{P}(\lambda_i Z_i^2 > t)$ at level $t$. -/
noncomputable def sqGaussianLevelSum {r : ℕ} (lam : Fin r → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin r, sqGaussianTailProb (lam i) t

/-- Defining equation for `sqGaussianLevelSum`. -/
theorem sqGaussianLevelSum_def {r : ℕ} (lam : Fin r → ℝ) (t : ℝ) :
    sqGaussianLevelSum lam t = ∑ i : Fin r, sqGaussianTailProb (lam i) t := by
  rw [sqGaussianLevelSum]

/-- `sqGaussianTailProb u t` lies in $[0, 1]$. -/
theorem sqGaussianTailProb_mem_Icc (u t : ℝ) : sqGaussianTailProb u t ∈ Set.Icc 0 1 := by
  rw [sqGaussianTailProb_def]
  exact ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩

/-- `sqGaussianTailProb u t` is nonnegative. -/
theorem sqGaussianTailProb_nonneg (u t : ℝ) : 0 ≤ sqGaussianTailProb u t :=
  (sqGaussianTailProb_mem_Icc u t).1

/-- `sqGaussianLevelSum lam t` is nonnegative. -/
theorem sqGaussianLevelSum_nonneg {r : ℕ} (lam : Fin r → ℝ) (t : ℝ) :
    0 ≤ sqGaussianLevelSum lam t := by
  rw [sqGaussianLevelSum_def]
  exact sum_nonneg fun i _ ↦ sqGaussianTailProb_nonneg (lam i) t

/-- `sqGaussianTailProb u` is antitone in the threshold $t$. -/
theorem antitone_sqGaussianTailProb (u : ℝ) : Antitone (sqGaussianTailProb u) :=
  fun _ _ h₁₂ ↦ measureReal_mono fun _ hz ↦ lt_of_le_of_lt h₁₂ hz

/-- `sqGaussianLevelSum lam` is antitone in the threshold $t$. -/
theorem antitone_sqGaussianLevelSum {r : ℕ} (lam : Fin r → ℝ) :
    Antitone (sqGaussianLevelSum lam) := by
  intro t₁ t₂ h₁₂
  rw [sqGaussianLevelSum_def, sqGaussianLevelSum_def]
  exact sum_le_sum fun i _ ↦ antitone_sqGaussianTailProb (lam i) h₁₂

private theorem integrableOn_Ioi_measureReal_lt {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} (hf_int : Integrable f μ)
    (hf_nn : 0 ≤ᵐ[μ] f) :
    IntegrableOn (fun t : ℝ ↦ μ.real {a : α | t < f a}) (Set.Ioi (0 : ℝ)) volume := by
  have hkey := lintegral_eq_lintegral_meas_lt μ hf_nn hf_int.aemeasurable
  have hlhs : (∫⁻ ω, ENNReal.ofReal (f ω) ∂μ) < ∞ := hf_int.lintegral_lt_top
  have hrhs : (∫⁻ t in Set.Ioi (0 : ℝ), μ {a : α | t < f a}) < ∞ := hkey ▸ hlhs
  have hmeas : Measurable (fun t : ℝ ↦ μ.real {a : α | t < f a}) :=
    (Antitone.measurable fun _ _ hst ↦
      measure_mono fun _ h ↦ lt_of_le_of_lt hst h).ennreal_toReal
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hcongr :
      (∫⁻ t in Set.Ioi (0 : ℝ), ‖μ.real {a : α | t < f a}‖ₑ) =
        ∫⁻ t in Set.Ioi (0 : ℝ), μ {a : α | t < f a} := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [Real.eNorm_eq_ofReal measureReal_nonneg, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top μ _)]
  exact hcongr.trans_lt hrhs

private theorem integrable_decSort_mul_sq_stdGaussianPi {r : ℕ} {lam : Fin r → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (j : Fin r) :
    Integrable (fun z : Fin r → ℝ ↦ TauCeti.decSort (fun i ↦ lam i * z i ^ 2) j)
      (Analysis.stdGaussianPiMeasure r) := by
  have hcont : Continuous
      (fun z : Fin r → ℝ ↦ TauCeti.decSort (fun i ↦ lam i * z i ^ 2) j) :=
    (continuous_decSort_apply j).comp (by fun_prop)
  refine (integrable_sum_mul_sq_stdGaussianPiMeasure lam).mono' hcont.aestronglyMeasurable
    (.of_forall fun z ↦ ?_)
  have hnn : ∀ i : Fin r, 0 ≤ lam i * z i ^ 2 := fun i ↦ mul_nonneg (hlam i) (sq_nonneg _)
  have hdec_nn : ∀ k : Fin r, 0 ≤ TauCeti.decSort (fun i ↦ lam i * z i ^ 2) k := fun k ↦ by
    rw [TauCeti.decSort_eq_comp_sortDesc, Function.comp_apply]
    exact hnn _
  rw [Real.norm_eq_abs, abs_of_nonneg (hdec_nn j),
    ← TauCeti.sum_decSort (fun i ↦ lam i * z i ^ 2)]
  exact single_le_sum (fun k _ ↦ hdec_nn k) (mem_univ j)

private theorem integral_min_card_gt_stdGaussianPi_eq_sum {r : ℕ} (d : ℕ) (lam : Fin r → ℝ)
    (t : ℝ) :
    (∫ z, (min d #{i : Fin r | t < lam i * z i ^ 2} : ℝ) ∂Analysis.stdGaussianPiMeasure r) =
      ∑ j : Fin r with j.val < d,
        (Analysis.stdGaussianPiMeasure r).real
          {z : Fin r → ℝ | t < TauCeti.decSort (fun i ↦ lam i * z i ^ 2) j} := by
  simp_rw [min_card_gt_eq_sum_indicator_Iio_decSort d _ t]
  have hint (j : Fin r) :
      Integrable (fun z : Fin r → ℝ ↦
        (Set.Iio (TauCeti.decSort (fun i ↦ lam i * z i ^ 2) j)).indicator (1 : ℝ → ℝ) t)
        (Analysis.stdGaussianPiMeasure r) := by
    have hmeas : MeasurableSet
        {z : Fin r → ℝ | t < TauCeti.decSort (fun i ↦ lam i * z i ^ 2) j} :=
      measurableSet_lt measurable_const
        ((continuous_decSort_apply j).comp (by fun_prop)).measurable
    have hEq : (fun z : Fin r → ℝ ↦
        (Set.Iio (TauCeti.decSort (fun i ↦ lam i * z i ^ 2) j)).indicator (1 : ℝ → ℝ) t) =
        {z : Fin r → ℝ |
          t < TauCeti.decSort (fun i ↦ lam i * z i ^ 2) j}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext z; simp [Set.indicator, Set.mem_Iio]
    rw [hEq]
    exact (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator hmeas
  rw [integral_finsetSum _ fun j _ ↦ hint j]
  refine sum_congr rfl fun j _ ↦ ?_
  have hmeas : MeasurableSet
      {z : Fin r → ℝ | t < TauCeti.decSort (fun i ↦ lam i * z i ^ 2) j} :=
    measurableSet_lt measurable_const
      ((continuous_decSort_apply j).comp (by fun_prop)).measurable
  have hEq : (fun z : Fin r → ℝ ↦
      (Set.Iio (TauCeti.decSort (fun i ↦ lam i * z i ^ 2) j)).indicator (1 : ℝ → ℝ) t) =
      {z : Fin r → ℝ |
        t < TauCeti.decSort (fun i ↦ lam i * z i ^ 2) j}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext z; simp [Set.indicator, Set.mem_Iio]
  rw [hEq, integral_indicator_const _ hmeas, smul_eq_mul, mul_one]

/-- The layer-cake integrand $t \mapsto \mathbb{E}[\min(d, N_t)]$ is integrable on $(0, \infty)$
for $\lambda \in \mathbb{R}_+^r$. -/
theorem integrableOn_Ioi_integral_min_card_gt_stdGaussianPi {r : ℕ} (d : ℕ) {lam : Fin r → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) :
    IntegrableOn
      (fun t : ℝ ↦
        ∫ z, (min d #{i : Fin r | t < lam i * z i ^ 2} : ℝ) ∂Analysis.stdGaussianPiMeasure r)
      (Set.Ioi (0 : ℝ)) volume := by
  simp_rw [integral_min_card_gt_stdGaussianPi_eq_sum d lam]
  refine integrable_finsetSum _ fun j _ ↦ ?_
  refine integrableOn_Ioi_measureReal_lt (integrable_decSort_mul_sq_stdGaussianPi hlam j)
    (.of_forall fun z ↦ ?_)
  dsimp only
  rw [TauCeti.decSort_eq_comp_sortDesc, Function.comp_apply]
  exact mul_nonneg (hlam _) (sq_nonneg _)

/-- **Tonelli layer-cake representation of the Karhunen--Loève retained energy**: for
$\lambda \in \mathbb{R}_+^r$,
$\mathrm{KL}_d(\lambda) =
\int_0^\infty \mathbb{E}_{Z \sim N(0, I_r)}[\min(d, \#\{i : \lambda_i Z_i^2 > t\})]\,dt$. -/
theorem klRetainedEnergyVec_eq_setIntegral_Ioi {r : ℕ} (d : ℕ) {lam : Fin r → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) :
    klRetainedEnergyVec d lam =
      ∫ t in Set.Ioi (0 : ℝ),
        (∫ z, (min d #{i : Fin r | t < lam i * z i ^ 2} : ℝ) ∂Analysis.stdGaussianPiMeasure r) := by
  simp_rw [klRetainedEnergyVec_def, topEnergy_def, TauCeti.prefixSum_def,
    integral_min_card_gt_stdGaussianPi_eq_sum d lam]
  have hdec_nn (j : Fin r) :
      0 ≤ᵐ[Analysis.stdGaussianPiMeasure r]
        fun z : Fin r → ℝ ↦ TauCeti.decSort (fun i ↦ lam i * z i ^ 2) j :=
    .of_forall fun z ↦ by
      dsimp only
      rw [TauCeti.decSort_eq_comp_sortDesc, Function.comp_apply]
      exact mul_nonneg (hlam _) (sq_nonneg _)
  rw [integral_finsetSum _ fun j _ ↦ integrable_decSort_mul_sq_stdGaussianPi hlam j,
    integral_finsetSum _ fun j _ ↦
      integrableOn_Ioi_measureReal_lt (integrable_decSort_mul_sq_stdGaussianPi hlam j) (hdec_nn j)]
  refine sum_congr rfl fun j _ ↦ ?_
  exact (integrable_decSort_mul_sq_stdGaussianPi hlam j).integral_eq_integral_meas_lt (hdec_nn j)

/-! ### Hinge layer-cake identity and integral representation of $\mathsf{U}_d(\lambda)$ -/

private theorem setIntegral_Ioi_zero_add (f : ℝ → ℝ) (τ : ℝ) :
    (∫ s in Set.Ioi (0 : ℝ), f (τ + s)) = ∫ t in Set.Ioi τ, f t := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self (fun t ↦ (Set.Ioi τ).indicator f t) τ]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  by_cases hs : 0 < s
  · have hτs : τ < τ + s := by linarith
    simp [Set.indicator, Set.mem_Ioi, hs, hτs]
  · have hτs : ¬ (τ < τ + s) := by linarith
    simp [Set.indicator, Set.mem_Ioi, hs, hτs]

/-- **Hinge layer-cake identity**: for $u \ge 0$ and $\tau \ge 0$,
$h_\tau(u) = \mathbb{E}[(u Z^2 - \tau)_+] = \int_\tau^\infty \mathbb{P}(u Z^2 > t)\,dt$. -/
theorem hingeGaussianExpectation_eq_setIntegral_Ioi {u : ℝ} (hu : 0 ≤ u) {τ : ℝ} (hτ : 0 ≤ τ) :
    hingeGaussianExpectation τ u = ∫ t in Set.Ioi τ, sqGaussianTailProb u t := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · rw [hingeGaussianExpectation_zero_right hτ]
    symm
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    have ht_pos : 0 < t := hτ.trans_lt (Set.mem_Ioi.1 ht)
    have hempty : {z : ℝ | t < 0 * z ^ 2} = ∅ := by
      ext z
      simp [not_lt.2 ht_pos.le]
    rw [sqGaussianTailProb_def, hempty, measureReal_empty]
  · rw [hingeGaussianExpectation_def,
      (integrable_posPart_mul_sq_sub_gaussianReal τ u).integral_eq_integral_meas_lt
        (.of_forall fun z ↦ posPart_nonneg _),
      ← setIntegral_Ioi_zero_add (sqGaussianTailProb u) τ]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [Set.mem_Ioi] at hs
    rw [sqGaussianTailProb_def]
    have hset : {z : ℝ | s < (u * z ^ 2 - τ)⁺} = {z : ℝ | τ + s < u * z ^ 2} := by
      ext z
      simp only [Set.mem_ofPred_eq, posPart_def, lt_sup_iff, lt_sub_iff_add_lt']
      exact ⟨fun h ↦ h.resolve_right (not_lt.2 hs.le), Or.inl⟩
    rw [hset]

/-- For every $u \in \mathbb{R}$ and $\tau \ge 0$, `sqGaussianTailProb u` is integrable on
$(\tau, \infty)$. -/
theorem integrableOn_Ioi_sqGaussianTailProb (u : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    IntegrableOn (sqGaussianTailProb u) (Set.Ioi τ) volume := by
  have hint0 : IntegrableOn (sqGaussianTailProb u) (Set.Ioi (0 : ℝ)) volume := by
    refine (integrableOn_Ioi_measureReal_lt (integrable_posPart_mul_sq_sub_gaussianReal 0 u)
      (.of_forall fun z ↦ posPart_nonneg _)).congr_fun (fun s hs ↦ ?_) measurableSet_Ioi
    rw [Set.mem_Ioi] at hs
    dsimp only
    rw [sqGaussianTailProb_def]
    have hset : {z : ℝ | s < (u * z ^ 2 - 0)⁺} = {z : ℝ | s < u * z ^ 2} := by
      ext z
      simp only [Set.mem_ofPred_eq, sub_zero, posPart_def, lt_sup_iff]
      exact ⟨fun h ↦ h.resolve_right (not_lt.2 hs.le), Or.inl⟩
    rw [hset]
  exact hint0.mono_set (Set.Ioi_subset_Ioi hτ)

/-- For every $\lambda \in \mathbb{R}^r$ and $\tau \ge 0$, `sqGaussianLevelSum lam` is integrable
on $(\tau, \infty)$. -/
theorem integrableOn_Ioi_sqGaussianLevelSum {r : ℕ} (lam : Fin r → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    IntegrableOn (sqGaussianLevelSum lam) (Set.Ioi τ) volume := by
  have hEq : sqGaussianLevelSum lam = fun t : ℝ ↦ ∑ i : Fin r, sqGaussianTailProb (lam i) t :=
    funext (sqGaussianLevelSum_def lam)
  rw [hEq]
  exact integrable_finsetSum _ fun i _ ↦ integrableOn_Ioi_sqGaussianTailProb (lam i) hτ

/-- **Layer-cake representation of the threshold relaxation objective**: for
$\lambda \in \mathbb{R}_+^r$ and $\tau \ge 0$,
$d\tau + \sum_{i=1}^r \mathbb{E}(\lambda_i Z_i^2 - \tau)_+ = d\tau + \int_\tau^\infty m(t)\,dt$. -/
theorem thresholdRelaxationObj_eq_add_setIntegral_Ioi {r : ℕ} (d : ℕ) {lam : Fin r → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) {τ : ℝ} (hτ : 0 ≤ τ) :
    thresholdRelaxationObj d lam τ = (d : ℝ) * τ + ∫ t in Set.Ioi τ, sqGaussianLevelSum lam t := by
  rw [thresholdRelaxationObj_def]
  congr 1
  simp_rw [sqGaussianLevelSum_def]
  rw [integral_finsetSum _ fun i _ ↦ integrableOn_Ioi_sqGaussianTailProb (lam i) hτ]
  exact sum_congr rfl fun i _ ↦ hingeGaussianExpectation_eq_setIntegral_Ioi (hlam i) hτ

private theorem sqGaussianTailProb_eq_erfc {u : ℝ} (hu : 0 < u) (t : ℝ) :
    sqGaussianTailProb u t = TauCeti.Real.erfc (√(t / u) / √2) := by
  rcases lt_or_ge t 0 with ht | ht
  · have huniv : {z : ℝ | t < u * z ^ 2} = Set.univ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ht.trans_le (mul_nonneg hu.le (sq_nonneg z))
    have hsqrt : √(t / u) = 0 :=
      Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht.le hu.le)
    rw [sqGaussianTailProb_def, huniv, probReal_univ, hsqrt, zero_div, TauCeti.Real.erfc_zero]
  · set c : ℝ := √(t / u)
    have hc : 0 ≤ c := Real.sqrt_nonneg _
    have hc_sq : c ^ 2 = t / u := Real.sq_sqrt (div_nonneg ht hu.le)
    have hcompl : {z : ℝ | t < u * z ^ 2} = (Set.Icc (-c) c)ᶜ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Icc, ← not_le]
      refine not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · exact abs_le.mp (Real.abs_le_sqrt ((le_div_iff₀' hu).mpr h))
      · rw [← le_div_iff₀' hu]
        exact hc_sq ▸ sq_le_sq' h.1 h.2
    rw [sqGaussianTailProb_def, hcompl, probReal_compl_eq_one_sub measurableSet_Icc,
      TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 (v := 1) one_ne_zero
        (by linarith) Set.Ioo_subset_Icc_self Set.Subset.rfl,
      TauCeti.Real.erfc_def]
    simp only [sub_zero, NNReal.coe_one, Real.sqrt_one, div_one,
      TauCeti.Probability.cdf_gaussianReal_zero_one, neg_div, TauCeti.Real.erf_neg]
    ring

/-- For $u > 0$, `sqGaussianTailProb u` is continuous on $\mathbb{R}$. -/
theorem continuous_sqGaussianTailProb {u : ℝ} (hu : 0 < u) :
    Continuous (sqGaussianTailProb u) := by
  have hEq : sqGaussianTailProb u = fun t : ℝ ↦ TauCeti.Real.erfc (√(t / u) / √2) :=
    funext (sqGaussianTailProb_eq_erfc hu)
  rw [hEq]
  fun_prop

/-- For strictly positive variances $\lambda_i > 0$, `sqGaussianLevelSum lam` is continuous on
$\mathbb{R}$. -/
theorem continuous_sqGaussianLevelSum {r : ℕ} {lam : Fin r → ℝ} (hlam : ∀ i, 0 < lam i) :
    Continuous (sqGaussianLevelSum lam) := by
  have hEq : sqGaussianLevelSum lam = fun t : ℝ ↦ ∑ i : Fin r, sqGaussianTailProb (lam i) t :=
    funext (sqGaussianLevelSum_def lam)
  have hcont : ∀ i : Fin r, Continuous (sqGaussianTailProb (lam i)) :=
    fun i ↦ continuous_sqGaussianTailProb (hlam i)
  rw [hEq]
  fun_prop

/-- For $u > 0$, $\mathbb{P}(u Z^2 > 0) = 1$. -/
@[simp]
theorem sqGaussianTailProb_zero_right {u : ℝ} (hu : 0 < u) :
    sqGaussianTailProb u 0 = 1 := by
  rw [sqGaussianTailProb_eq_erfc hu, zero_div, Real.sqrt_zero, zero_div, TauCeti.Real.erfc_zero]

/-- For strictly positive variances $\lambda_1, \ldots, \lambda_r > 0$, $m(0) = r$. -/
@[simp]
theorem sqGaussianLevelSum_zero {r : ℕ} {lam : Fin r → ℝ} (hlam : ∀ i, 0 < lam i) :
    sqGaussianLevelSum lam 0 = (r : ℝ) := by
  rw [sqGaussianLevelSum_def]
  simp [sqGaussianTailProb_zero_right (hlam _)]

/-- For $u > 0$, $\mathbb{P}(u Z^2 > t) \to 0$ as $t \to \infty$. -/
theorem tendsto_sqGaussianTailProb_atTop {u : ℝ} (hu : 0 < u) :
    Tendsto (sqGaussianTailProb u) atTop (𝓝 0) := by
  have hEq : sqGaussianTailProb u = fun t : ℝ ↦ TauCeti.Real.erfc (√(t / u) / √2) :=
    funext (sqGaussianTailProb_eq_erfc hu)
  rw [hEq]
  have h1 : Tendsto (fun t : ℝ ↦ t / u) atTop atTop := Tendsto.atTop_div_const hu tendsto_id
  have h2 : Tendsto (fun t : ℝ ↦ √(t / u) / √2) atTop atTop :=
    Tendsto.atTop_div_const (Real.sqrt_pos.2 zero_lt_two) (Real.tendsto_sqrt_atTop.comp h1)
  exact TauCeti.Real.tendsto_erfc_atTop.comp h2

/-- For strictly positive variances $\lambda_1, \ldots, \lambda_r > 0$, $m(t) \to 0$ as
$t \to \infty$. -/
theorem tendsto_sqGaussianLevelSum_atTop {r : ℕ} {lam : Fin r → ℝ} (hlam : ∀ i, 0 < lam i) :
    Tendsto (sqGaussianLevelSum lam) atTop (𝓝 0) := by
  have hEq : sqGaussianLevelSum lam = fun t : ℝ ↦ ∑ i : Fin r, sqGaussianTailProb (lam i) t :=
    funext (sqGaussianLevelSum_def lam)
  rw [hEq]
  suffices ∀ s : Finset (Fin r),
      Tendsto (fun t : ℝ ↦ ∑ i ∈ s, sqGaussianTailProb (lam i) t) atTop (𝓝 0) from
    this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [sum_insert hi]
    simpa using (tendsto_sqGaussianTailProb_atTop (hlam i)).add ih

/-- For every $\lambda \in \mathbb{R}^r$, $t \mapsto \min(d, m(t))$ is integrable on
$(0, \infty)$. -/
theorem integrableOn_Ioi_min_sqGaussianLevelSum {r : ℕ} (d : ℕ) (lam : Fin r → ℝ) :
    IntegrableOn
      (fun t : ℝ ↦ min (d : ℝ) (sqGaussianLevelSum lam t)) (Set.Ioi (0 : ℝ)) volume := by
  have hint := integrableOn_Ioi_sqGaussianLevelSum lam le_rfl
  have hmeas : Measurable (fun t : ℝ ↦ min (d : ℝ) (sqGaussianLevelSum lam t)) :=
    measurable_const.min (Antitone.measurable (antitone_sqGaussianLevelSum lam))
  refine hint.mono' hmeas.aestronglyMeasurable (.of_forall fun t ↦ ?_)
  have hnn : 0 ≤ min (d : ℝ) (sqGaussianLevelSum lam t) :=
    le_min (Nat.cast_nonneg d) (sqGaussianLevelSum_nonneg lam t)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact min_le_right (d : ℝ) (sqGaussianLevelSum lam t)

/-- For every $\lambda \in \mathbb{R}_+^r$ and $\tau \ge 0$,
$\int_0^\infty \min(d, m(t))\,dt \le d\tau + \sum_{i=1}^r \mathbb{E}(\lambda_i Z_i^2 - \tau)_+$. -/
theorem setIntegral_Ioi_min_le_thresholdRelaxationObj {r : ℕ} (d : ℕ) {lam : Fin r → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) {τ : ℝ} (hτ : 0 ≤ τ) :
    (∫ t in Set.Ioi (0 : ℝ), min (d : ℝ) (sqGaussianLevelSum lam t)) ≤
      thresholdRelaxationObj d lam τ := by
  have hint := integrableOn_Ioi_min_sqGaussianLevelSum d lam
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 τ ∪ Set.Ioi τ := (Set.Ioc_union_Ioi_eq_Ioi hτ).symm
  rw [hsplit,
    setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hτ)),
    thresholdRelaxationObj_eq_add_setIntegral_Ioi d hlam hτ]
  refine add_le_add ?_ ?_
  · have hle :
        (∫ t in Set.Ioc (0 : ℝ) τ, min (d : ℝ) (sqGaussianLevelSum lam t)) ≤
          ∫ _t in Set.Ioc (0 : ℝ) τ, (d : ℝ) := by
      refine integral_mono_of_nonneg
        (.of_forall fun t ↦ le_min (Nat.cast_nonneg d) (sqGaussianLevelSum_nonneg lam t))
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (.of_forall fun t ↦ min_le_left (d : ℝ) (sqGaussianLevelSum lam t))
    refine hle.trans_eq ?_
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hτ, sub_zero, smul_eq_mul, mul_comm]
  · exact integral_mono_of_nonneg
      (.of_forall fun t ↦ le_min (Nat.cast_nonneg d) (sqGaussianLevelSum_nonneg lam t))
      (integrableOn_Ioi_sqGaussianLevelSum lam hτ)
      (.of_forall fun t ↦ min_le_right (d : ℝ) (sqGaussianLevelSum lam t))

/-- For every $\lambda \in \mathbb{R}_+^r$,
$\int_0^\infty \min(d, m(t))\,dt \le \mathsf{U}_d(\lambda)$. -/
theorem setIntegral_Ioi_min_le_thresholdRelaxation {r : ℕ} (d : ℕ) {lam : Fin r → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) :
    (∫ t in Set.Ioi (0 : ℝ), min (d : ℝ) (sqGaussianLevelSum lam t)) ≤
      thresholdRelaxation d lam := by
  rw [thresholdRelaxation_def]
  refine le_csInf ((Set.nonempty_Ici (a := (0 : ℝ))).image (thresholdRelaxationObj d lam)) ?_
  rintro _ ⟨τ, hτ, rfl⟩
  exact setIntegral_Ioi_min_le_thresholdRelaxationObj d hlam hτ

/-- **Integral representation of the threshold relaxation $\mathsf{U}_d(\lambda)$**: for
$1 \le d < r$ and strictly positive variances $\lambda_1, \ldots, \lambda_r > 0$,
$\mathsf{U}_d(\lambda) = \int_0^\infty \min(d, m(t))\,dt$. -/
theorem thresholdRelaxation_eq_setIntegral_Ioi_min {r d : ℕ} (hd : 1 ≤ d) (hdr : d < r)
    {lam : Fin r → ℝ} (hlam : ∀ i, 0 < lam i) :
    thresholdRelaxation d lam =
      ∫ t in Set.Ioi (0 : ℝ), min (d : ℝ) (sqGaussianLevelSum lam t) := by
  have hlam_nn : ∀ i, 0 ≤ lam i := fun i ↦ (hlam i).le
  refine le_antisymm ?_ (setIntegral_Ioi_min_le_thresholdRelaxation d hlam_nn)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  obtain ⟨T₀, hT₀⟩ :=
    ((tendsto_sqGaussianLevelSum_atTop hlam).eventually (gt_mem_nhds hd_pos)).exists
  set T : ℝ := max T₀ 0
  have hT_nn : 0 ≤ T := le_max_right T₀ 0
  have hT_le : sqGaussianLevelSum lam T ≤ (d : ℝ) :=
    ((antitone_sqGaussianLevelSum lam (le_max_left T₀ 0)).trans hT₀.le)
  have h0_ge : (d : ℝ) ≤ sqGaussianLevelSum lam 0 := by
    rw [sqGaussianLevelSum_zero hlam]
    exact Nat.cast_le.2 hdr.le
  have hmem : (d : ℝ) ∈ Set.Icc (sqGaussianLevelSum lam T) (sqGaussianLevelSum lam 0) :=
    ⟨hT_le, h0_ge⟩
  obtain ⟨τ, hτ_mem, hτ_eq⟩ :=
    intermediate_value_Icc' hT_nn (continuous_sqGaussianLevelSum hlam).continuousOn hmem
  have hτ_nn : 0 ≤ τ := hτ_mem.1
  have hint := integrableOn_Ioi_min_sqGaussianLevelSum d lam
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 τ ∪ Set.Ioi τ :=
    (Set.Ioc_union_Ioi_eq_Ioi hτ_nn).symm
  have hObj_eq :
      thresholdRelaxationObj d lam τ =
        ∫ t in Set.Ioi (0 : ℝ), min (d : ℝ) (sqGaussianLevelSum lam t) := by
    rw [hsplit,
      setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hτ_nn)),
      thresholdRelaxationObj_eq_add_setIntegral_Ioi d hlam_nn hτ_nn]
    congr 1
    · have hcongr :
          (∫ t in Set.Ioc (0 : ℝ) τ, min (d : ℝ) (sqGaussianLevelSum lam t)) =
            ∫ _t in Set.Ioc (0 : ℝ) τ, (d : ℝ) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
        rw [min_eq_left]
        rw [← hτ_eq]
        exact antitone_sqGaussianLevelSum lam ht.2
      rw [hcongr, setIntegral_const, Real.volume_real_Ioc_of_le hτ_nn, sub_zero, smul_eq_mul,
        mul_comm]
    · refine (setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_).symm
      rw [min_eq_right]
      rw [← hτ_eq]
      exact antitone_sqGaussianLevelSum lam (Set.mem_Ioi.1 ht).le
  rw [← hObj_eq, thresholdRelaxation_def]
  exact csInf_le (bddBelow_image_thresholdRelaxationObj d lam) ⟨τ, hτ_nn, rfl⟩

/-! ### Lemma 6: Layer-cake comparison for the Karhunen--Loève basis -/

/-- **Layer-cake comparison for positive variances**: for $1 \le d < r$ and strictly positive
variances $\lambda_1, \ldots, \lambda_r > 0$,
$c_{d, r}\,\mathsf{U}_d(\lambda) \le \mathrm{KL}_d(\lambda)$. -/
theorem correlationGapConst_mul_thresholdRelaxation_le_klRetainedEnergyVec {r d : ℕ}
    (hd : 1 ≤ d) (hdr : d < r) {lam : Fin r → ℝ} (hlam : ∀ i, 0 < lam i) :
    correlationGapConst d r * thresholdRelaxation d lam ≤ klRetainedEnergyVec d lam := by
  have hlam_nn : ∀ i, 0 ≤ lam i := fun i ↦ (hlam i).le
  rw [thresholdRelaxation_eq_setIntegral_Ioi_min hd hdr hlam,
    ← integral_const_mul, klRetainedEnergyVec_eq_setIntegral_Ioi d hlam_nn]
  have hc_pos := correlationGapConst_pos hd hdr
  refine integral_mono_of_nonneg
    (.of_forall fun t ↦
      mul_nonneg hc_pos.le (le_min (Nat.cast_nonneg d) (sqGaussianLevelSum_nonneg lam t)))
    (integrableOn_Ioi_integral_min_card_gt_stdGaussianPi d hlam_nn)
    (.of_forall fun t ↦ ?_)
  dsimp only
  let B : Fin r → (Fin r → ℝ) → ℝ := fun i z ↦ lam i * z i ^ 2
  have hB_meas (i : Fin r) : Measurable (B i) := by
    dsimp only [B]; fun_prop
  have hB_indep : iIndepFun B (Analysis.stdGaussianPiMeasure r) := by
    rw [Analysis.stdGaussianPiMeasure_def]
    have hcoord : iIndepFun (fun (i : Fin r) (z : Fin r → ℝ) ↦ z i)
        (Measure.pi fun _ : Fin r ↦ gaussianReal 0 1) :=
      iIndepFun_pi fun _ ↦ aemeasurable_id
    exact hcoord.comp (fun i (x : ℝ) ↦ lam i * x ^ 2) (fun i ↦ by fun_prop)
  have hB_prob (i : Fin r) :
      (Analysis.stdGaussianPiMeasure r).real {z : Fin r → ℝ | t < B i z} =
        sqGaussianTailProb (lam i) t := by
    have hmp := measurePreserving_eval (fun _ : Fin r ↦ gaussianReal 0 1) i
    have hpre : {z : Fin r → ℝ | t < B i z} = (eval i) ⁻¹' {x : ℝ | t < lam i * x ^ 2} := rfl
    have hmeas_set : MeasurableSet {x : ℝ | t < lam i * x ^ 2} :=
      measurableSet_lt measurable_const (by fun_prop)
    rw [Analysis.stdGaussianPiMeasure_def, hpre,
      hmp.measureReal_preimage hmeas_set.nullMeasurableSet, sqGaussianTailProb_def]
  have hbernoulli := integral_min_card_gt_ge (Analysis.stdGaussianPiMeasure r) hd hdr hB_meas
    hB_indep t
  simp_rw [hB_prob, ← sqGaussianLevelSum_def] at hbernoulli
  exact hbernoulli

/-- Restricting a nonnegative tuple $b \in \mathbb{R}_+^p$ whose last $p - r$ entries vanish to its
first $r$ entries preserves $\mathrm{Top}_d$. -/
theorem topEnergy_restrict_castLE_of_eq_zero {p r : ℕ} (hr : r ≤ p) (d : ℕ)
    {b : Fin p → ℝ} (hb : ∀ i, 0 ≤ b i) (hzero : ∀ i : Fin p, r ≤ i.val → b i = 0) :
    topEnergy d (fun j : Fin r ↦ b (Fin.castLE hr j)) = topEnergy d b := by
  rw [topEnergy_eq_setIntegral_Ioi_min_card d (fun j ↦ hb (Fin.castLE hr j)),
    topEnergy_eq_setIntegral_Ioi_min_card d hb]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [Set.mem_Ioi] at ht
  congr 2
  have hmap :
      (univ.filter fun i : Fin p ↦ t < b i) =
        (univ.filter fun j : Fin r ↦ t < b (Fin.castLE hr j)).map (Fin.castLEEmb hr) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    refine ⟨fun hti ↦ ?_, fun ⟨j, htj, hj⟩ ↦ hj ▸ htj⟩
    have hir : i.val < r := by
      by_contra hge
      rw [hzero i (not_lt.1 hge)] at hti
      exact lt_irrefl 0 (ht.trans hti)
    exact ⟨⟨i.val, hir⟩, hti, rfl⟩
  rw [hmap, card_map]

private theorem measurePreserving_restrict_castLE_stdGaussianPi {p r : ℕ} (hr : r ≤ p) :
    MeasurePreserving (fun (z : Fin p → ℝ) (j : Fin r) ↦ z (Fin.castLE hr j))
      (Analysis.stdGaussianPiMeasure p) (Analysis.stdGaussianPiMeasure r) := by
  rw [Analysis.stdGaussianPiMeasure_def, Analysis.stdGaussianPiMeasure_def]
  have h1 := measurePreserving_piEquivPiSubtypeProd
    (fun _ : Fin p ↦ gaussianReal 0 1) (fun i : Fin p ↦ i.val < r)
  have h2 : MeasurePreserving Prod.fst
      ((Measure.pi fun _ : {i : Fin p // i.val < r} ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : {i : Fin p // ¬ i.val < r} ↦ gaussianReal 0 1))
      (Measure.pi fun _ : {i : Fin p // i.val < r} ↦ gaussianReal 0 1) :=
    measurePreserving_fst
  have h3 := measurePreserving_piCongrLeft
    (α := fun _ : Fin r ↦ ℝ) (fun _ : Fin r ↦ gaussianReal 0 1)
    (Fin.castLEOrderIso hr).toEquiv.symm
  exact h3.comp (h2.comp h1)

/-- Restricting a nonnegative variance vector $\lambda \in \mathbb{R}_+^p$ whose last $p - r$
coordinates vanish to its first $r$ coordinates preserves `klRetainedEnergyVec`. -/
theorem klRetainedEnergyVec_restrict_castLE_of_eq_zero {p r : ℕ} (hr : r ≤ p) (d : ℕ)
    {lam : Fin p → ℝ} (hlam : ∀ i, 0 ≤ lam i) (hzero : ∀ i : Fin p, r ≤ i.val → lam i = 0) :
    klRetainedEnergyVec d (fun j : Fin r ↦ lam (Fin.castLE hr j)) =
      klRetainedEnergyVec d lam := by
  have hmp := measurePreserving_restrict_castLE_stdGaussianPi hr
  have hf_cont :
      Continuous (fun z : Fin r → ℝ ↦ topEnergy d (fun j ↦ lam (Fin.castLE hr j) * z j ^ 2)) :=
    (continuous_topEnergy d).comp (by fun_prop)
  rw [klRetainedEnergyVec_def, klRetainedEnergyVec_def, ← hmp.map_eq,
    integral_map hmp.measurable.aemeasurable hf_cont.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  exact topEnergy_restrict_castLE_of_eq_zero hr d
    (fun i ↦ mul_nonneg (hlam i) (sq_nonneg _))
    (fun i hi ↦ by simp [hzero i hi])

/-- Restricting a variance vector $\lambda \in \mathbb{R}^p$ whose last $p - r$ coordinates vanish
to its first $r$ coordinates preserves `thresholdRelaxationObj` for $\tau \ge 0$. -/
theorem thresholdRelaxationObj_restrict_castLE_of_eq_zero {p r : ℕ} (hr : r ≤ p) (d : ℕ)
    {lam : Fin p → ℝ} (hzero : ∀ i : Fin p, r ≤ i.val → lam i = 0) {τ : ℝ} (hτ : 0 ≤ τ) :
    thresholdRelaxationObj d (fun j : Fin r ↦ lam (Fin.castLE hr j)) τ =
      thresholdRelaxationObj d lam τ := by
  rw [thresholdRelaxationObj_def, thresholdRelaxationObj_def]
  congr 1
  rw [← TauCeti.prefixSum_eq_sum_castLE hr (fun i : Fin p ↦ hingeGaussianExpectation τ (lam i)),
    TauCeti.prefixSum_def,
    ← sum_filter_add_sum_filter_not univ (fun i : Fin p ↦ i.val < r)
      (fun i : Fin p ↦ hingeGaussianExpectation τ (lam i))]
  have htail :
      ∑ i : Fin p with ¬ i.val < r, hingeGaussianExpectation τ (lam i) = 0 := by
    refine sum_eq_zero fun i hi ↦ ?_
    rw [hzero i (not_lt.1 (mem_filter.1 hi).2), hingeGaussianExpectation_zero_right hτ]
  rw [htail, add_zero]

/-- Restricting a variance vector $\lambda \in \mathbb{R}^p$ whose last $p - r$ coordinates vanish
to its first $r$ coordinates preserves `thresholdRelaxation`. -/
theorem thresholdRelaxation_restrict_castLE_of_eq_zero {p r : ℕ} (hr : r ≤ p) (d : ℕ)
    {lam : Fin p → ℝ} (hzero : ∀ i : Fin p, r ≤ i.val → lam i = 0) :
    thresholdRelaxation d (fun j : Fin r ↦ lam (Fin.castLE hr j)) =
      thresholdRelaxation d lam := by
  rw [thresholdRelaxation_def, thresholdRelaxation_def]
  congr 1
  refine Set.image_congr fun τ hτ ↦ ?_
  exact thresholdRelaxationObj_restrict_castLE_of_eq_zero hr d hzero hτ

/-- **Layer-cake comparison for the KL basis**: for every $d \ge 1$ and positive-semidefinite
covariance matrix $\Sigma \succeq 0$ of rank $r = \mathrm{rank}(\Sigma) > d$ with sorted eigenvalues
$\lambda$, $c_{d, r}\,\mathsf{U}_d(\lambda) \le \mathrm{KL}_d(\Sigma)$. -/
theorem correlationGapConst_mul_thresholdRelaxation_le_klRetainedEnergy {p d : ℕ} (hd : 1 ≤ d)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) (hdr : d < S.rank) :
    correlationGapConst d S.rank * thresholdRelaxation d (sortedEigenvalues S) ≤
      klRetainedEnergy d S := by
  have hr : S.rank ≤ p := by
    rw [rank_eq_card_pos_sortedEigenvalues hS]
    exact (card_le_univ _).trans_eq (Fintype.card_fin p)
  have hzero : ∀ i : Fin p, S.rank ≤ i.val → sortedEigenvalues S i = 0 :=
    fun i hi ↦ (sortedEigenvalues_eq_zero_iff_rank_le_val hS i).2 hi
  have hpos : ∀ j : Fin S.rank, 0 < sortedEigenvalues S (Fin.castLE hr j) :=
    fun j ↦ (sortedEigenvalues_pos_iff_val_lt_rank hS _).2 j.isLt
  rw [klRetainedEnergy_def,
    ← thresholdRelaxation_restrict_castLE_of_eq_zero hr d hzero,
    ← klRetainedEnergyVec_restrict_castLE_of_eq_zero hr d (sortedEigenvalues_nonneg hS) hzero]
  exact correlationGapConst_mul_thresholdRelaxation_le_klRetainedEnergyVec hd hdr hpos

/-- **Layer-cake comparison for the KL basis (reciprocal form)**: for $1 \le d < r =
\mathrm{rank}(\Sigma)$ and $\Sigma \succeq 0$,
$\mathsf{U}_d(\lambda) \le c_{d, r}^{-1}\,\mathrm{KL}_d(\Sigma)$. -/
theorem thresholdRelaxation_le_inv_correlationGapConst_mul_klRetainedEnergy {p d : ℕ} (hd : 1 ≤ d)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) (hdr : d < S.rank) :
    thresholdRelaxation d (sortedEigenvalues S) ≤
      (correlationGapConst d S.rank)⁻¹ * klRetainedEnergy d S := by
  have hc_pos := correlationGapConst_pos hd hdr
  rw [← div_eq_inv_mul, le_div_iff₀' hc_pos]
  exact correlationGapConst_mul_thresholdRelaxation_le_klRetainedEnergy hd hS hdr

end Papers.arxiv_2607_15035

end
