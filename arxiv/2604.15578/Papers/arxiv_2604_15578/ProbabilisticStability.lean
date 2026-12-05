module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MD Nahidul Hasan Sabit, Faija Anjum,
   "Stability of Partitions Induced by Nearest-Center Assignment Under Perturbations",
   arXiv:2604.15578, https://arxiv.org/abs/2604.15578. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2604_15578.DeterministicStability
public import TauCeti.Probability.Distributions.Chi.Basic
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Probabilistic Stability of Nearest-Center Partitions Under Random Perturbations

Probabilistic margin-based stability bounds for nearest-center assignment and induced partitions
under additive random perturbations $X'_i(\omega) = X_i + \eta_i(\omega)$ in
`EuclideanSpace ℝ (Fin d)`, proved both for general deterministic nearest-center rules
(`IsNearestCenterRule`) and for the canonical smallest-index rule (`nearestCenterAssign`). We
establish pointwise switching bounds, expected switched-point bounds, expected partition-distance
bounds, almost-sure bounded-noise invariance, and isotropic Gaussian tail bounds via the scaled
chi law `TauCeti.Probability.chiMeasure` and exponential moment bounds. All results are proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_15578.perturbedConfig`, `Papers.arxiv_2604_15578.switchedCount`,
  `Papers.arxiv_2604_15578.switchedCount_eq_sum_indicator`,
  `Papers.arxiv_2604_15578.integrable_switchedCount`,
  `Papers.arxiv_2604_15578.integrable_partitionDist_nearestCenterPartition`: random perturbation
  configuration, switched-index count, indicator sum decomposition, and Bochner integrability.
- `Papers.arxiv_2604_15578.half_rulePointMargin_le_norm_of_assign_ne`,
  `Papers.arxiv_2604_15578.half_pointMargin_le_norm_of_assign_ne`,
  `Papers.arxiv_2604_15578.prob_ruleAssign_ne_le`,
  `Papers.arxiv_2604_15578.prob_nearestCenterAssign_ne_le`: pointwise switching norm lower bound
  and switching tail probability upper bound.
- `Papers.arxiv_2604_15578.integral_switchedCount_rule_le`,
  `Papers.arxiv_2604_15578.integral_switchedCount_le`: expected number of switched points bounded
  by the sum of margin tail probabilities.
- `Papers.arxiv_2604_15578.partitionDist_perturbedConfig_rule_le_min`,
  `Papers.arxiv_2604_15578.partitionDist_perturbedConfig_le_min`,
  `Papers.arxiv_2604_15578.integral_partitionDist_perturbedConfig_rule_le`,
  `Papers.arxiv_2604_15578.integral_partitionDist_perturbedConfig_le`: pathwise and expected
  partition-distance bounds under random perturbations.
- `Papers.arxiv_2604_15578.prob_ruleAssign_ne_eq_zero_of_ae_norm_le`,
  `Papers.arxiv_2604_15578.prob_nearestCenterAssign_ne_eq_zero_of_ae_norm_le`,
  `Papers.arxiv_2604_15578.prob_rulePartition_eq_one_of_ae_norm_le`,
  `Papers.arxiv_2604_15578.prob_nearestCenterPartition_eq_one_of_ae_norm_le`: zero switching
  probability and probability-one partition invariance under almost-surely bounded noise.
- `Papers.arxiv_2604_15578.isotropicCov`,
  `Papers.arxiv_2604_15578.hasLaw_norm_of_hasLaw_isotropicGaussian`,
  `Papers.arxiv_2604_15578.prob_nearestCenterAssign_ne_le_multivariateGaussian_tail`,
  `Papers.arxiv_2604_15578.hasLaw_pi_of_iIndepFun_isotropicGaussian`,
  `Papers.arxiv_2604_15578.gaussian_indep_switching_and_joint_stability`,
  `Papers.arxiv_2604_15578.prob_norm_isotropicGaussian_ge_le_exp`,
  `Papers.arxiv_2604_15578.prob_nearestCenterAssign_ne_le_gaussian_exp`: isotropic Gaussian
  perturbations, exact chi distribution of perturbation norms, joint product stability under
  independent Gaussian noise, and explicit exponential decay in $\gamma_i^2 / \sigma^2$.
- `Papers.arxiv_2604_15578.exists_isotropicGaussian_model_witness`: concrete probability-space
  witness for the independent isotropic Gaussian perturbation model.

## Source correspondence

From `main.tex` (`arXiv:2604.15578`, Section 8 and Section 9.6):
- Section 8 setup (`main.tex:573-585, 608-610`): `perturbedConfig`, `switchedCount`,
  `switchedCount_eq_sum_indicator`.
- Section 8.1 Proposition (`main.tex:588-598`): `half_rulePointMargin_le_norm_of_assign_ne`,
  `half_pointMargin_le_norm_of_assign_ne`, `measure_ruleAssign_ne_le`,
  `measure_nearestCenterAssign_ne_le`, `prob_ruleAssign_ne_le`, `prob_nearestCenterAssign_ne_le`.
- Section 8.2 Proposition (`main.tex:612-618`): `integral_switchedCount_rule`,
  `integral_switchedCount`, `integral_switchedCount_rule_le`, `integral_switchedCount_le`.
- Section 8.3 Proposition & Corollary (`main.tex:633-655`):
  `partitionDist_perturbedConfig_rule_le_min`, `partitionDist_perturbedConfig_le_min`,
  `integral_partitionDist_perturbedConfig_rule_le`, `integral_partitionDist_perturbedConfig_le`.
- Section 8.4 Corollary (Bounded noise, `main.tex:663-676`):
  `prob_ruleAssign_ne_eq_zero_of_ae_norm_le`, `prob_nearestCenterAssign_ne_eq_zero_of_ae_norm_le`,
  `prob_rulePartition_eq_one_of_ae_norm_le`, `prob_nearestCenterPartition_eq_one_of_ae_norm_le`.
- Section 8.4 Corollary & Remark (Gaussian noise, `main.tex:682-696`) and Section 9.6
  (`main.tex:780-787`): `isotropicCov`, `hasLaw_norm_of_hasLaw_isotropicGaussian`,
  `prob_ruleAssign_ne_le_multivariateGaussian_tail`,
  `prob_nearestCenterAssign_ne_le_multivariateGaussian_tail`,
  `prob_nearestCenterAssign_ne_le_chiMeasure_tail`, `hasLaw_pi_of_iIndepFun_isotropicGaussian`,
  `gaussian_indep_rule_switching_and_joint_stability`,
  `gaussian_indep_switching_and_joint_stability`, `prob_norm_isotropicGaussian_ge_le_exp`,
  `prob_nearestCenterAssign_ne_le_gaussian_exp`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2604_15578

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} {d n k : ℕ}

/-! ### Random Perturbation Configurations, Switched Count, and Pathwise Bounds -/

/-- Randomly perturbed point configuration $X'(\omega)_i = X_i + \eta_i(\omega)$. -/
def perturbedConfig (X : PointConfig d n) (η : Fin n → Ω → EuclideanSpace ℝ (Fin d))
    (ω : Ω) : PointConfig d n := fun i ↦ X i + η i ω
/-- Defining equation for `perturbedConfig`. -/
lemma perturbedConfig_def (X : PointConfig d n) (η : Fin n → Ω → EuclideanSpace ℝ (Fin d))
    (ω : Ω) : perturbedConfig X η ω = fun i ↦ X i + η i ω := by rfl
/-- Coordinate evaluation of `perturbedConfig`. -/
@[simp]
lemma perturbedConfig_apply (X : PointConfig d n) (η : Fin n → Ω → EuclideanSpace ℝ (Fin d))
    (ω : Ω) (i : Fin n) : perturbedConfig X η ω i = X i + η i ω := by rfl
/-- Pointwise displacement norm between `X` and `perturbedConfig X η ω` at index `i`. -/
lemma norm_sub_perturbedConfig_apply (X : PointConfig d n)
    (η : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) (i : Fin n) :
    ‖X i - perturbedConfig X η ω i‖ = ‖η i ω‖ := by simp

/-- Real-valued count $N_{\mathrm{sw}}(\omega)$ of indices whose assigned center under `assign`
changes between `X` and `perturbedConfig X η ω`. -/
noncomputable def switchedCount (assign : EuclideanSpace ℝ (Fin d) → Fin k)
    (X : PointConfig d n) (η : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) : ℝ :=
  ((switchedIndexSet (fun i ↦ assign (X i)) (fun i ↦ assign (X i + η i ω))).card : ℝ)
/-- Defining equation for `switchedCount`. -/
lemma switchedCount_def (assign : EuclideanSpace ℝ (Fin d) → Fin k)
    (X : PointConfig d n) (η : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    switchedCount assign X η ω =
      ((switchedIndexSet (fun i ↦ assign (X i))
        (fun i ↦ assign (X i + η i ω))).card : ℝ) := by rfl
/-- Nonnegativity of `switchedCount`. -/
lemma switchedCount_nonneg (assign : EuclideanSpace ℝ (Fin d) → Fin k)
    (X : PointConfig d n) (η : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    0 ≤ switchedCount assign X η ω := by rw [switchedCount_def]; exact Nat.cast_nonneg _

/-- Indicator decomposition $N_{\mathrm{sw}}(\omega) = \sum_{i=1}^n I_i(\omega)$ of `switchedCount`
into per-index switching indicators. -/
theorem switchedCount_eq_sum_indicator (assign : EuclideanSpace ℝ (Fin d) → Fin k)
    (X : PointConfig d n) (η : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    switchedCount assign X η ω =
      ∑ i : Fin n,
        {ω' : Ω | assign (X i + η i ω') ≠ assign (X i)}.indicator (fun _ ↦ (1 : ℝ)) ω := by
  classical
  rw [switchedCount_def, switchedIndexSet_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : assign (X i + η i ω) = assign (X i)
  · simp [h]
  · simp [h, Ne.symm h]

/-- If index `i` switches its assigned center under `assign` when `X i` is perturbed by `η i ω`,
then `rulePointMargin hk c assign (X i) / 2 ≤ ‖η i ω‖`. -/
theorem half_rulePointMargin_le_norm_of_assign_ne (hk : 2 ≤ k)
    {c : Fin k → EuclideanSpace ℝ (Fin d)} {assign : EuclideanSpace ℝ (Fin d) → Fin k}
    (hassign : IsNearestCenterRule c assign) {X : PointConfig d n}
    {η : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {i : Fin n} {ω : Ω}
    (hchg : assign (X i + η i ω) ≠ assign (X i)) :
    rulePointMargin hk c assign (X i) / 2 ≤ ‖η i ω‖ := by
  by_contra hlt; push Not at hlt
  have hsub : ‖X i - (X i + η i ω)‖ ≤ ‖η i ω‖ := by simp
  exact hchg (assign_eq_of_norm_sub_lt_half_rulePointMargin hk hassign hsub hlt)

/-- If index `i` switches its assigned center under `nearestCenterAssign c` when `X i` is perturbed
by `η i ω`, then `pointMargin hk c (X i) / 2 ≤ ‖η i ω‖`. -/
theorem half_pointMargin_le_norm_of_assign_ne [NeZero k] (hk : 2 ≤ k)
    (c : Fin k → EuclideanSpace ℝ (Fin d)) {X : PointConfig d n}
    {η : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {i : Fin n} {ω : Ω}
    (hchg : nearestCenterAssign c (X i + η i ω) ≠ nearestCenterAssign c (X i)) :
    pointMargin hk c (X i) / 2 ≤ ‖η i ω‖ := by
  rw [← rulePointMargin_nearestCenterAssign]
  exact half_rulePointMargin_le_norm_of_assign_ne hk
    (isNearestCenterRule_nearestCenterAssign c) hchg

/-- Pathwise partition distance bound $d(P, P'(\omega)) \le \min(1, 2N / (n - 1))$ whenever at most
`N` points switch their assigned centers under `assign` (`2 ≤ n`). -/
theorem partitionDist_perturbedConfig_rule_le_min_of_le (hn : 2 ≤ n)
    (assign : EuclideanSpace ℝ (Fin d) → Fin k) (X : PointConfig d n)
    (η : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) {N : ℝ}
    (hN : switchedCount assign X η ω ≤ N) :
    partitionDist (rulePartition assign X) (rulePartition assign (perturbedConfig X η ω)) ≤
      min 1 (2 * N / ((n : ℝ) - 1)) :=
  partitionDist_rulePartition_le_min hn assign X (perturbedConfig X η ω) hN

/-- Pathwise partition distance bound
$d(P, P'(\omega)) \le \min(1, 2 N_{\mathrm{sw}}(\omega) / (n - 1))$ for `rulePartition assign`
(`2 ≤ n`). -/
theorem partitionDist_perturbedConfig_rule_le_min (hn : 2 ≤ n)
    (assign : EuclideanSpace ℝ (Fin d) → Fin k) (X : PointConfig d n)
    (η : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    partitionDist (rulePartition assign X) (rulePartition assign (perturbedConfig X η ω)) ≤
      min 1 (2 * switchedCount assign X η ω / ((n : ℝ) - 1)) :=
  partitionDist_perturbedConfig_rule_le_min_of_le hn assign X η ω le_rfl

/-- Pathwise partition distance bound $d(P, P'(\omega)) \le \min(1, 2N / (n - 1))$ whenever at most
`N` points switch their assigned centers under `nearestCenterAssign c` (`2 ≤ n`). -/
theorem partitionDist_perturbedConfig_le_min_of_le [NeZero k] (hn : 2 ≤ n)
    (c : Fin k → EuclideanSpace ℝ (Fin d)) (X : PointConfig d n)
    (η : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) {N : ℝ}
    (hN : switchedCount (nearestCenterAssign c) X η ω ≤ N) :
    partitionDist (nearestCenterPartition c X)
        (nearestCenterPartition c (perturbedConfig X η ω)) ≤
      min 1 (2 * N / ((n : ℝ) - 1)) := by
  simpa only [← rulePartition_nearestCenterAssign] using
    partitionDist_perturbedConfig_rule_le_min_of_le hn (nearestCenterAssign c) X η ω hN

/-- Pathwise partition distance bound
$d(P, P'(\omega)) \le \min(1, 2 N_{\mathrm{sw}}(\omega) / (n - 1))$ for `nearestCenterPartition c`
(`2 ≤ n`). -/
theorem partitionDist_perturbedConfig_le_min [NeZero k] (hn : 2 ≤ n)
    (c : Fin k → EuclideanSpace ℝ (Fin d)) (X : PointConfig d n)
    (η : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    partitionDist (nearestCenterPartition c X)
        (nearestCenterPartition c (perturbedConfig X η ω)) ≤
      min 1 (2 * switchedCount (nearestCenterAssign c) X η ω / ((n : ℝ) - 1)) :=
  partitionDist_perturbedConfig_le_min_of_le hn c X η ω le_rfl

/-! ### Measurability, Integrability, Switching Probability, and Expected Bounds -/

section Measurable

variable [MeasurableSpace Ω]

/-- Measurability of the single-point switching event under a measurable assignment rule `assign`
and measurable perturbation `η i`. -/
lemma measurableSet_assign_ne {assign : EuclideanSpace ℝ (Fin d) → Fin k}
    (hmeas : Measurable assign) {X : PointConfig d n}
    {η : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {i : Fin n} (hη : Measurable (η i)) :
    MeasurableSet {ω : Ω | assign (X i + η i ω) ≠ assign (X i)} := by
  have hsingleton : MeasurableSet ({assign (X i)}ᶜ : Set (Fin k)) := trivial
  exact (hmeas.comp (measurable_const.add hη)) hsingleton

/-- Measurability of the single-point switching event under canonical `nearestCenterAssign c`. -/
lemma measurableSet_nearestCenterAssign_ne [NeZero k] (c : Fin k → EuclideanSpace ℝ (Fin d))
    {X : PointConfig d n} {η : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {i : Fin n}
    (hη : Measurable (η i)) :
    MeasurableSet {ω : Ω | nearestCenterAssign c (X i + η i ω) ≠ nearestCenterAssign c (X i)} :=
  measurableSet_assign_ne (measurable_nearestCenterAssign c) hη

/-- Bochner integrability of `switchedCount assign X η` on a probability space when `assign` and
each `η i` are measurable. -/
theorem integrable_switchedCount_rule (P : Measure Ω) [IsProbabilityMeasure P]
    {assign : EuclideanSpace ℝ (Fin d) → Fin k} (hmeas : Measurable assign)
    (X : PointConfig d n) {η : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hη : ∀ i, Measurable (η i)) : Integrable (switchedCount assign X η) P := by
  rw [funext (switchedCount_eq_sum_indicator assign X η)]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    (integrable_const (1 : ℝ)).indicator (measurableSet_assign_ne hmeas (hη i))

/-- Bochner integrability of `switchedCount (nearestCenterAssign c) X η` under measurable
perturbations `η i`. -/
theorem integrable_switchedCount [NeZero k] (P : Measure Ω) [IsProbabilityMeasure P]
    (c : Fin k → EuclideanSpace ℝ (Fin d)) (X : PointConfig d n)
    {η : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (hη : ∀ i, Measurable (η i)) :
    Integrable (switchedCount (nearestCenterAssign c) X η) P :=
  integrable_switchedCount_rule P (measurable_nearestCenterAssign c) X hη

/-- Measurability of the random partition distance under a measurable assignment rule `assign` and
measurable perturbations `η i`. -/
lemma measurable_partitionDist_rulePartition {assign : EuclideanSpace ℝ (Fin d) → Fin k}
    (hmeas : Measurable assign) (X : PointConfig d n)
    {η : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (hη : ∀ i, Measurable (η i)) :
    Measurable fun ω ↦
      partitionDist (rulePartition assign X) (rulePartition assign (perturbedConfig X η ω)) := by
  have htuple : Measurable fun ω (i : Fin n) ↦ assign (X i + η i ω) :=
    Measurable.of_eval fun i ↦ hmeas.comp (measurable_const.add (hη i))
  have heq : (fun ω ↦ partitionDist (rulePartition assign X)
      (rulePartition assign (perturbedConfig X η ω))) =
      (fun ℓ : Fin n → Fin k ↦ partitionDist (rulePartition assign X) (partitionOfAssign ℓ)) ∘
        fun ω i ↦ assign (X i + η i ω) := by funext ω; simp [rulePartition_apply]
  rw [heq]
  exact (measurable_of_finite _).comp htuple

/-- Measurability of the random partition distance under canonical `nearestCenterPartition c`. -/
lemma measurable_partitionDist_nearestCenterPartition [NeZero k]
    (c : Fin k → EuclideanSpace ℝ (Fin d)) (X : PointConfig d n)
    {η : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (hη : ∀ i, Measurable (η i)) :
    Measurable fun ω ↦
      partitionDist (nearestCenterPartition c X)
        (nearestCenterPartition c (perturbedConfig X η ω)) := by
  simpa only [← rulePartition_nearestCenterAssign] using
    measurable_partitionDist_rulePartition (measurable_nearestCenterAssign c) X hη

/-- Bochner integrability of the random partition distance under a measurable assignment rule
`assign` and measurable perturbations `η i`. -/
theorem integrable_partitionDist_rulePartition (P : Measure Ω) [IsProbabilityMeasure P]
    {assign : EuclideanSpace ℝ (Fin d) → Fin k} (hmeas : Measurable assign)
    (X : PointConfig d n) {η : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hη : ∀ i, Measurable (η i)) :
    Integrable (fun ω ↦ partitionDist (rulePartition assign X)
      (rulePartition assign (perturbedConfig X η ω))) P := by
  refine (integrable_const (1 : ℝ)).mono'
    (measurable_partitionDist_rulePartition hmeas X hη).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun _ ↦ by
    rw [Real.norm_of_nonneg (partitionDist_nonneg _ _)]; exact partitionDist_le_one _ _

/-- Bochner integrability of the random partition distance under canonical
`nearestCenterPartition c` and measurable perturbations `η i`. -/
theorem integrable_partitionDist_nearestCenterPartition [NeZero k] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : Fin k → EuclideanSpace ℝ (Fin d)) (X : PointConfig d n)
    {η : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (hη : ∀ i, Measurable (η i)) :
    Integrable (fun ω ↦ partitionDist (nearestCenterPartition c X)
      (nearestCenterPartition c (perturbedConfig X η ω))) P := by
  simpa only [← rulePartition_nearestCenterAssign] using
    integrable_partitionDist_rulePartition P (measurable_nearestCenterAssign c) X hη

/-- Measure upper bound on the single-point switching event for any deterministic nearest-center
rule. -/
theorem measure_ruleAssign_ne_le (P : Measure Ω) (hk : 2 ≤ k)
    {c : Fin k → EuclideanSpace ℝ (Fin d)} {assign : EuclideanSpace ℝ (Fin d) → Fin k}
    (hassign : IsNearestCenterRule c assign) (X : PointConfig d n)
    (η : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    P {ω | assign (X i + η i ω) ≠ assign (X i)} ≤
      P {ω | rulePointMargin hk c assign (X i) / 2 ≤ ‖η i ω‖} :=
  measure_mono fun _ hω ↦ half_rulePointMargin_le_norm_of_assign_ne hk hassign hω

/-- Measure upper bound on the single-point switching event for canonical `nearestCenterAssign c`.
-/
theorem measure_nearestCenterAssign_ne_le [NeZero k] (P : Measure Ω) (hk : 2 ≤ k)
    (c : Fin k → EuclideanSpace ℝ (Fin d)) (X : PointConfig d n)
    (η : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    P {ω | nearestCenterAssign c (X i + η i ω) ≠ nearestCenterAssign c (X i)} ≤
      P {ω | pointMargin hk c (X i) / 2 ≤ ‖η i ω‖} := by
  simpa only [← rulePointMargin_nearestCenterAssign] using
    measure_ruleAssign_ne_le P hk (isNearestCenterRule_nearestCenterAssign c) X η i

/-- Real-valued switching probability bound
$\mathbb{P}(\text{$x_i$ switches}) \le \mathbb{P}(\|\eta_i\| \ge \gamma_i / 2)$ for any
deterministic nearest-center rule. -/
theorem prob_ruleAssign_ne_le (P : Measure Ω) [IsProbabilityMeasure P] (hk : 2 ≤ k)
    {c : Fin k → EuclideanSpace ℝ (Fin d)} {assign : EuclideanSpace ℝ (Fin d) → Fin k}
    (hassign : IsNearestCenterRule c assign) (X : PointConfig d n)
    (η : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    P.real {ω | assign (X i + η i ω) ≠ assign (X i)} ≤
      P.real {ω | rulePointMargin hk c assign (X i) / 2 ≤ ‖η i ω‖} :=
  measureReal_mono (fun _ hω ↦ half_rulePointMargin_le_norm_of_assign_ne hk hassign hω)
    (measure_ne_top P _)

/-- Real-valued switching probability bound
$\mathbb{P}(\text{$x_i$ switches}) \le \mathbb{P}(\|\eta_i\| \ge \gamma_i / 2)$ for canonical
`nearestCenterAssign c`. -/
theorem prob_nearestCenterAssign_ne_le [NeZero k] (P : Measure Ω) [IsProbabilityMeasure P]
    (hk : 2 ≤ k) (c : Fin k → EuclideanSpace ℝ (Fin d)) (X : PointConfig d n)
    (η : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    P.real {ω | nearestCenterAssign c (X i + η i ω) ≠ nearestCenterAssign c (X i)} ≤
      P.real {ω | pointMargin hk c (X i) / 2 ≤ ‖η i ω‖} := by
  simpa only [← rulePointMargin_nearestCenterAssign] using
    prob_ruleAssign_ne_le P hk (isNearestCenterRule_nearestCenterAssign c) X η i

/-- Linearity-of-expectation identity expressing the expected number of switched points as the sum
of per-point switching probabilities under a measurable assignment rule `assign`. -/
theorem integral_switchedCount_rule (P : Measure Ω) [IsProbabilityMeasure P]
    {assign : EuclideanSpace ℝ (Fin d) → Fin k} (hmeas : Measurable assign)
    (X : PointConfig d n) {η : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hη : ∀ i, Measurable (η i)) :
    ∫ ω, switchedCount assign X η ω ∂P =
      ∑ i : Fin n, P.real {ω | assign (X i + η i ω) ≠ assign (X i)} := by
  simp_rw [switchedCount_eq_sum_indicator]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    (integrable_const (1 : ℝ)).indicator (measurableSet_assign_ne hmeas (hη i))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_indicator_const _ (measurableSet_assign_ne hmeas (hη i)), smul_eq_mul, mul_one]

/-- Linearity-of-expectation identity for `switchedCount (nearestCenterAssign c) X η`. -/
theorem integral_switchedCount [NeZero k] (P : Measure Ω) [IsProbabilityMeasure P]
    (c : Fin k → EuclideanSpace ℝ (Fin d)) (X : PointConfig d n)
    {η : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (hη : ∀ i, Measurable (η i)) :
    ∫ ω, switchedCount (nearestCenterAssign c) X η ω ∂P =
      ∑ i : Fin n,
        P.real {ω | nearestCenterAssign c (X i + η i ω) ≠ nearestCenterAssign c (X i)} :=
  integral_switchedCount_rule P (measurable_nearestCenterAssign c) X hη

/-- Upper bound $\mathbb{E}[N_{\mathrm{sw}}] \le \sum_{i=1}^n \mathbb{P}(\|\eta_i\| \ge \gamma_i/2)$
on the expected number of switched points for any measurable deterministic nearest-center rule. -/
theorem integral_switchedCount_rule_le (P : Measure Ω) [IsProbabilityMeasure P] (hk : 2 ≤ k)
    {c : Fin k → EuclideanSpace ℝ (Fin d)} {assign : EuclideanSpace ℝ (Fin d) → Fin k}
    (hassign : IsNearestCenterRule c assign) (hmeas : Measurable assign)
    (X : PointConfig d n) {η : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hη : ∀ i, Measurable (η i)) :
    ∫ ω, switchedCount assign X η ω ∂P ≤
      ∑ i : Fin n, P.real {ω | rulePointMargin hk c assign (X i) / 2 ≤ ‖η i ω‖} := by
  rw [integral_switchedCount_rule P hmeas X hη]
  exact Finset.sum_le_sum fun i _ ↦ prob_ruleAssign_ne_le P hk hassign X η i

/-- Upper bound $\mathbb{E}[N_{\mathrm{sw}}] \le \sum_{i=1}^n \mathbb{P}(\|\eta_i\| \ge \gamma_i/2)$
on the expected number of switched points for canonical `nearestCenterAssign c`. -/
theorem integral_switchedCount_le [NeZero k] (P : Measure Ω) [IsProbabilityMeasure P]
    (hk : 2 ≤ k) (c : Fin k → EuclideanSpace ℝ (Fin d)) (X : PointConfig d n)
    {η : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (hη : ∀ i, Measurable (η i)) :
    ∫ ω, switchedCount (nearestCenterAssign c) X η ω ∂P ≤
      ∑ i : Fin n, P.real {ω | pointMargin hk c (X i) / 2 ≤ ‖η i ω‖} := by
  simpa only [← rulePointMargin_nearestCenterAssign] using
    integral_switchedCount_rule_le P hk (isNearestCenterRule_nearestCenterAssign c)
      (measurable_nearestCenterAssign c) X hη

/-- Expected partition distance bound
$\mathbb{E}[d(P, P')] \le \frac{2}{n - 1} \sum_{i=1}^n \mathbb{P}(\|\eta_i\| \ge \gamma_i / 2)$
for any measurable deterministic nearest-center rule (`2 ≤ k`, `2 ≤ n`). -/
theorem integral_partitionDist_perturbedConfig_rule_le (P : Measure Ω) [IsProbabilityMeasure P]
    (hk : 2 ≤ k) (hn : 2 ≤ n) {c : Fin k → EuclideanSpace ℝ (Fin d)}
    {assign : EuclideanSpace ℝ (Fin d) → Fin k} (hassign : IsNearestCenterRule c assign)
    (hmeas : Measurable assign) (X : PointConfig d n)
    {η : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (hη : ∀ i, Measurable (η i)) :
    ∫ ω, partitionDist (rulePartition assign X)
        (rulePartition assign (perturbedConfig X η ω)) ∂P ≤
      (2 / ((n : ℝ) - 1)) *
        ∑ i : Fin n, P.real {ω | rulePointMargin hk c assign (X i) / 2 ≤ ‖η i ω‖} := by
  have hn1_nonneg : 0 ≤ (2 / ((n : ℝ) - 1)) := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_nonneg zero_le_two (by linarith)
  have hint_lhs := integrable_partitionDist_rulePartition P hmeas X hη
  have hint_sw := integrable_switchedCount_rule P hmeas X hη
  have hpt : ∀ ω, partitionDist (rulePartition assign X)
      (rulePartition assign (perturbedConfig X η ω)) ≤
        (2 / ((n : ℝ) - 1)) * switchedCount assign X η ω := fun ω ↦
    (partitionDist_perturbedConfig_rule_le_min hn assign X η ω).trans
      ((min_le_right _ _).trans_eq (by ring))
  calc ∫ ω, partitionDist (rulePartition assign X)
          (rulePartition assign (perturbedConfig X η ω)) ∂P
      ≤ ∫ ω, (2 / ((n : ℝ) - 1)) * switchedCount assign X η ω ∂P :=
        integral_mono hint_lhs (hint_sw.const_mul _) hpt
    _ = (2 / ((n : ℝ) - 1)) * ∫ ω, switchedCount assign X η ω ∂P := integral_const_mul _ _
    _ ≤ (2 / ((n : ℝ) - 1)) *
          ∑ i : Fin n, P.real {ω | rulePointMargin hk c assign (X i) / 2 ≤ ‖η i ω‖} :=
        mul_le_mul_of_nonneg_left
          (integral_switchedCount_rule_le P hk hassign hmeas X hη) hn1_nonneg

/-- Expected partition distance bound
$\mathbb{E}[d(P, P')] \le \frac{2}{n - 1} \sum_{i=1}^n \mathbb{P}(\|\eta_i\| \ge \gamma_i / 2)$
for canonical `nearestCenterPartition c` (`2 ≤ k`, `2 ≤ n`). -/
theorem integral_partitionDist_perturbedConfig_le [NeZero k] (P : Measure Ω)
    [IsProbabilityMeasure P] (hk : 2 ≤ k) (hn : 2 ≤ n) (c : Fin k → EuclideanSpace ℝ (Fin d))
    (X : PointConfig d n) {η : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hη : ∀ i, Measurable (η i)) :
    ∫ ω, partitionDist (nearestCenterPartition c X)
        (nearestCenterPartition c (perturbedConfig X η ω)) ∂P ≤
      (2 / ((n : ℝ) - 1)) *
        ∑ i : Fin n, P.real {ω | pointMargin hk c (X i) / 2 ≤ ‖η i ω‖} := by
  simpa only [← rulePartition_nearestCenterAssign, ← rulePointMargin_nearestCenterAssign] using
    integral_partitionDist_perturbedConfig_rule_le P hk hn
      (isNearestCenterRule_nearestCenterAssign c) (measurable_nearestCenterAssign c) X hη

/-! ### Bounded Noise Specialization -/

private lemma measure_eq_one_of_ae_mem (P : Measure Ω) [IsProbabilityMeasure P] {s : Set Ω}
    (hs : ∀ᵐ ω ∂P, ω ∈ s) : P s = 1 := by
  obtain ⟨t, hst, htm, ht0⟩ := exists_measurable_superset_of_null (ae_iff.mp hs)
  have htc_one : P tᶜ = 1 := by
    rw [measure_compl htm (measure_ne_top P t), measure_univ, ht0, tsub_zero]
  exact le_antisymm ((measure_mono (Set.subset_univ s)).trans_eq measure_univ)
    (htc_one ▸ measure_mono (Set.compl_subset_comm.mp hst))

/-- Under almost-surely `ρ`-bounded perturbations, if `2 * ρ < rulePointMargin hk c assign (X i)`,
the switching event at index `i` has measure zero. -/
theorem measure_ruleAssign_ne_eq_zero_of_ae_norm_le (P : Measure Ω) (hk : 2 ≤ k)
    {c : Fin k → EuclideanSpace ℝ (Fin d)} {assign : EuclideanSpace ℝ (Fin d) → Fin k}
    (hassign : IsNearestCenterRule c assign) {X : PointConfig d n}
    {η : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {ρ : ℝ}
    (hbound : ∀ j : Fin n, ∀ᵐ ω ∂P, ‖η j ω‖ ≤ ρ) {i : Fin n}
    (hρ : 2 * ρ < rulePointMargin hk c assign (X i)) :
    P {ω | assign (X i + η i ω) ≠ assign (X i)} = 0 := by
  refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp (hbound i))
  have hle := half_rulePointMargin_le_norm_of_assign_ne hk hassign hω
  change ¬ ‖η i ω‖ ≤ ρ; linarith

/-- Under almost-surely `ρ`-bounded perturbations, if `2 * ρ < rulePointMargin hk c assign (X i)`,
the switching probability at index `i` vanishes. -/
theorem prob_ruleAssign_ne_eq_zero_of_ae_norm_le (P : Measure Ω) (hk : 2 ≤ k)
    {c : Fin k → EuclideanSpace ℝ (Fin d)} {assign : EuclideanSpace ℝ (Fin d) → Fin k}
    (hassign : IsNearestCenterRule c assign) {X : PointConfig d n}
    {η : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {ρ : ℝ}
    (hbound : ∀ j : Fin n, ∀ᵐ ω ∂P, ‖η j ω‖ ≤ ρ) {i : Fin n}
    (hρ : 2 * ρ < rulePointMargin hk c assign (X i)) :
    P.real {ω | assign (X i + η i ω) ≠ assign (X i)} = 0 := by
  simp [Measure.real, measure_ruleAssign_ne_eq_zero_of_ae_norm_le P hk hassign hbound hρ]

/-- Under almost-surely `ρ`-bounded perturbations, if `2 * ρ < pointMargin hk c (X i)`, the
switching event under `nearestCenterAssign c` at index `i` has measure zero. -/
theorem measure_nearestCenterAssign_ne_eq_zero_of_ae_norm_le [NeZero k] (P : Measure Ω)
    (hk : 2 ≤ k) (c : Fin k → EuclideanSpace ℝ (Fin d)) {X : PointConfig d n}
    {η : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {ρ : ℝ}
    (hbound : ∀ j : Fin n, ∀ᵐ ω ∂P, ‖η j ω‖ ≤ ρ) {i : Fin n}
    (hρ : 2 * ρ < pointMargin hk c (X i)) :
    P {ω | nearestCenterAssign c (X i + η i ω) ≠ nearestCenterAssign c (X i)} = 0 := by
  rw [← rulePointMargin_nearestCenterAssign] at hρ
  exact measure_ruleAssign_ne_eq_zero_of_ae_norm_le P hk
    (isNearestCenterRule_nearestCenterAssign c) hbound hρ

/-- Under almost-surely `ρ`-bounded perturbations, if `2 * ρ < pointMargin hk c (X i)`, the
switching probability under `nearestCenterAssign c` at index `i` vanishes. -/
theorem prob_nearestCenterAssign_ne_eq_zero_of_ae_norm_le [NeZero k] (P : Measure Ω)
    (hk : 2 ≤ k) (c : Fin k → EuclideanSpace ℝ (Fin d)) {X : PointConfig d n}
    {η : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {ρ : ℝ}
    (hbound : ∀ j : Fin n, ∀ᵐ ω ∂P, ‖η j ω‖ ≤ ρ) {i : Fin n}
    (hρ : 2 * ρ < pointMargin hk c (X i)) :
    P.real {ω | nearestCenterAssign c (X i + η i ω) ≠ nearestCenterAssign c (X i)} = 0 := by
  simp [Measure.real, measure_nearestCenterAssign_ne_eq_zero_of_ae_norm_le P hk c hbound hρ]

/-- Under almost-surely `ρ`-bounded perturbations on a probability space, if
`2 * ρ < ruleMinMargin hk hn c assign X`, the induced partition is unchanged with measure `1`. -/
theorem measure_rulePartition_eq_one_of_ae_norm_le (P : Measure Ω) [IsProbabilityMeasure P]
    (hk : 2 ≤ k) (hn : 1 ≤ n) {c : Fin k → EuclideanSpace ℝ (Fin d)}
    {assign : EuclideanSpace ℝ (Fin d) → Fin k} (hassign : IsNearestCenterRule c assign)
    {X : PointConfig d n} {η : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {ρ : ℝ}
    (hbound : ∀ i : Fin n, ∀ᵐ ω ∂P, ‖η i ω‖ ≤ ρ)
    (hρ : 2 * ρ < ruleMinMargin hk hn c assign X) :
    P {ω | rulePartition assign (perturbedConfig X η ω) = rulePartition assign X} = 1 := by
  refine measure_eq_one_of_ae_mem P ((ae_all_iff.mpr hbound).mono fun ω hω ↦ ?_)
  let i0 : Fin n := ⟨0, by omega⟩
  have hX : ‖X - perturbedConfig X η ω‖ ≤ ρ :=
    (norm_sub_le_iff X (perturbedConfig X η ω) ((norm_nonneg (η i0 ω)).trans (hω i0))).mpr
      fun i ↦ by simpa using hω i
  exact rulePartition_eq_of_lt_half_ruleMinMargin hk hn hassign hX (by linarith)

/-- Under almost-surely `ρ`-bounded perturbations on a probability space, if
`2 * ρ < ruleMinMargin hk hn c assign X`, the induced partition is unchanged with probability `1`.
-/
theorem prob_rulePartition_eq_one_of_ae_norm_le (P : Measure Ω) [IsProbabilityMeasure P]
    (hk : 2 ≤ k) (hn : 1 ≤ n) {c : Fin k → EuclideanSpace ℝ (Fin d)}
    {assign : EuclideanSpace ℝ (Fin d) → Fin k} (hassign : IsNearestCenterRule c assign)
    {X : PointConfig d n} {η : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {ρ : ℝ}
    (hbound : ∀ i : Fin n, ∀ᵐ ω ∂P, ‖η i ω‖ ≤ ρ)
    (hρ : 2 * ρ < ruleMinMargin hk hn c assign X) :
    P.real {ω | rulePartition assign (perturbedConfig X η ω) = rulePartition assign X} = 1 := by
  simp [Measure.real, measure_rulePartition_eq_one_of_ae_norm_le P hk hn hassign hbound hρ]

/-- Under almost-surely `ρ`-bounded perturbations on a probability space, if
`2 * ρ < minMargin hk hn c X`, `nearestCenterPartition c` is unchanged with measure `1`. -/
theorem measure_nearestCenterPartition_eq_one_of_ae_norm_le [NeZero k] (P : Measure Ω)
    [IsProbabilityMeasure P] (hk : 2 ≤ k) (hn : 1 ≤ n) (c : Fin k → EuclideanSpace ℝ (Fin d))
    {X : PointConfig d n} {η : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {ρ : ℝ}
    (hbound : ∀ i : Fin n, ∀ᵐ ω ∂P, ‖η i ω‖ ≤ ρ) (hρ : 2 * ρ < minMargin hk hn c X) :
    P {ω | nearestCenterPartition c (perturbedConfig X η ω) = nearestCenterPartition c X} = 1 := by
  rw [← ruleMinMargin_nearestCenterAssign] at hρ
  simpa only [← rulePartition_nearestCenterAssign] using
    measure_rulePartition_eq_one_of_ae_norm_le P hk hn
      (isNearestCenterRule_nearestCenterAssign c) hbound hρ

/-- Under almost-surely `ρ`-bounded perturbations on a probability space, if
`2 * ρ < minMargin hk hn c X`, `nearestCenterPartition c` is unchanged with probability `1`. -/
theorem prob_nearestCenterPartition_eq_one_of_ae_norm_le [NeZero k] (P : Measure Ω)
    [IsProbabilityMeasure P] (hk : 2 ≤ k) (hn : 1 ≤ n) (c : Fin k → EuclideanSpace ℝ (Fin d))
    {X : PointConfig d n} {η : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {ρ : ℝ}
    (hbound : ∀ i : Fin n, ∀ᵐ ω ∂P, ‖η i ω‖ ≤ ρ) (hρ : 2 * ρ < minMargin hk hn c X) :
    P.real
      {ω | nearestCenterPartition c (perturbedConfig X η ω) = nearestCenterPartition c X} = 1 := by
  simp [Measure.real, measure_nearestCenterPartition_eq_one_of_ae_norm_le P hk hn c hbound hρ]

end Measurable

/-! ### Isotropic Gaussian Perturbations, Chi Law, and Exponential Tail Bounds -/

/-- Isotropic covariance matrix $\sigma^2 I_d$ on `Fin d`. -/
def isotropicCov (d : ℕ) (σ : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)
/-- Defining equation for `isotropicCov`. -/
lemma isotropicCov_def (d : ℕ) (σ : ℝ) :
    isotropicCov d σ = (σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by rfl
/-- Entrywise evaluation of `isotropicCov d σ`. -/
@[simp]
lemma isotropicCov_apply (d : ℕ) (σ : ℝ) (i j : Fin d) :
    isotropicCov d σ i j = if i = j then σ ^ 2 else 0 := by simp [isotropicCov, Matrix.one_apply]
/-- Positive semidefiniteness of `isotropicCov d σ`. -/
lemma posSemidef_isotropicCov (d : ℕ) (σ : ℝ) : (isotropicCov d σ).PosSemidef :=
  Matrix.PosSemidef.one.smul (sq_nonneg σ)

/-- Centered isotropic Gaussian measure `multivariateGaussian 0 (isotropicCov d σ)` equals the
scale-`σ` pushforward of `stdGaussian (EuclideanSpace ℝ (Fin d))`. -/
theorem multivariateGaussian_zero_isotropicCov (d : ℕ) (σ : ℝ) :
    multivariateGaussian 0 (isotropicCov d σ) =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z ↦ σ • z) := by
  have h := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin d)) Matrix.PosSemidef.one 0 σ
  simpa [isotropicCov_def, multivariateGaussian_zero_one] using h.symm

/-- Pushing `multivariateGaussian 0 (isotropicCov d σ)` (`0 < σ`) forward along the Euclidean norm
yields `TauCeti.Probability.chiMeasure d σ`. -/
theorem multivariateGaussian_isotropicCov_map_norm (d : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    (multivariateGaussian 0 (isotropicCov d σ)).map (fun z ↦ ‖z‖) =
      TauCeti.Probability.chiMeasure d σ := by
  rw [multivariateGaussian_zero_isotropicCov, Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp : ((fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖) ∘ fun z ↦ σ • z) = fun z ↦ σ * ‖z‖ := by
    funext z; simp [norm_smul, Real.norm_of_nonneg hσ.le]
  rw [hcomp, TauCeti.Probability.stdGaussian_map_const_mul_norm _ hσ, finrank_euclideanSpace_fin]

/-- Radial upper-tail probability of `multivariateGaussian 0 (isotropicCov d σ)` (`0 < σ`) equals
the upper-tail probability of `TauCeti.Probability.chiMeasure d σ`. -/
theorem multivariateGaussian_isotropicCov_real_norm_ge_eq_chiMeasure (d : ℕ) {σ : ℝ} (hσ : 0 < σ)
    (r : ℝ) :
    (multivariateGaussian 0 (isotropicCov d σ)).real {z | r ≤ ‖z‖} =
      (TauCeti.Probability.chiMeasure d σ).real (Set.Ici r) :=
  (HasLaw.mk (by fun_prop) (multivariateGaussian_isotropicCov_map_norm d hσ)).measureReal_eq
    (p := fun t ↦ r ≤ t) measurableSet_Ici

/-- Explicit exponential radial tail bound
$\mathbb{P}_{Z \sim \mathcal{N}(0, \sigma^2 I_d)}(\|Z\| \ge r) \le 2^{d/2} \exp(-r^2 / (4\sigma^2))$
for `0 ≤ r` and `0 < σ`. -/
theorem multivariateGaussian_isotropicCov_real_norm_ge_le_exp (d : ℕ) {σ r : ℝ} (hσ : 0 < σ)
    (hr : 0 ≤ r) :
    (multivariateGaussian 0 (isotropicCov d σ)).real {z | r ≤ ‖z‖} ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-r ^ 2 / (4 * σ ^ 2)) := by
  let μpi : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  let f : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) := fun y ↦ σ • WithLp.toLp 2 y
  have hmap : multivariateGaussian 0 (isotropicCov d σ) = μpi.map f := by
    rw [multivariateGaussian_zero_isotropicCov, ← map_pi_eq_stdGaussian,
      Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  have hlaw_f : HasLaw f (multivariateGaussian 0 (isotropicCov d σ)) μpi :=
    HasLaw.mk (by fun_prop) hmap.symm
  rw [← hlaw_f.measureReal_eq (isClosed_le continuous_const continuous_norm).measurableSet]
  let S : (Fin d → ℝ) → ℝ := fun y ↦ ∑ j : Fin d, (1 : ℝ) * y j ^ 2
  have hevent : {y : Fin d → ℝ | r ≤ ‖f y‖} = {y : Fin d → ℝ | (r / σ) ^ 2 ≤ S y} := by
    ext y; change (r ≤ ‖f y‖) ↔ ((r / σ) ^ 2 ≤ S y)
    simp only [f, S, one_mul, norm_smul, Real.norm_of_nonneg hσ.le]
    rw [← div_le_iff₀' hσ, ← sq_le_sq₀ (div_nonneg hr hσ.le) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq]
  rw [hevent]
  have ht_cond : ∀ _ : Fin d, 2 * (1 / 4 : ℝ) * (1 : ℝ) < 1 := fun _ ↦ by norm_num
  have hint : Integrable (fun y ↦ Real.exp ((1 / 4 : ℝ) * S y)) μpi :=
    (TauCeti.Probability.mem_integrableExpSet_sum_mul_sq_pi_gaussianReal_iff
      (fun _ : Fin d ↦ (1 : ℝ)) (1 / 4 : ℝ)).mpr ht_cond
  have hmarkov := ProbabilityTheory.measure_ge_le_exp_mul_mgf
    (μ := μpi) (X := S) ((r / σ) ^ 2) (by norm_num : (0 : ℝ) ≤ 1 / 4) hint
  have hmgf : mgf S μpi (1 / 4 : ℝ) = (2 : ℝ) ^ ((d : ℝ) / 2) := by
    rw [TauCeti.Probability.mgf_sum_mul_sq_pi_gaussianReal ht_cond]
    have hbase : (1 - 2 * (1 / 4 : ℝ) * (1 : ℝ)) ^ (-1 / 2 : ℝ) = (2 : ℝ) ^ (1 / 2 : ℝ) := by
      have h12 : (1 - 2 * (1 / 4 : ℝ) * (1 : ℝ)) = (2 : ℝ)⁻¹ := by norm_num
      rw [h12, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]; congr 1; norm_num
    simp only [hbase, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    congr 1; ring
  have hexp : Real.exp (-(1 / 4 : ℝ) * (r / σ) ^ 2) = Real.exp (-r ^ 2 / (4 * σ ^ 2)) := by
    congr 1; ring
  exact hmarkov.trans_eq (by rw [hmgf, hexp, mul_comm])

section GaussianRandom

variable [MeasurableSpace Ω]

/-- For `0 < σ`, the Euclidean norm of an isotropic Gaussian vector
$\mathcal{N}(0, \sigma^2 I_d)$ has law `TauCeti.Probability.chiMeasure d σ`. -/
theorem hasLaw_norm_of_hasLaw_isotropicGaussian {P : Measure Ω} {σ : ℝ} (hσ : 0 < σ)
    {Z : Ω → EuclideanSpace ℝ (Fin d)}
    (hlaw : HasLaw Z (multivariateGaussian 0 (isotropicCov d σ)) P) :
    HasLaw (fun ω ↦ ‖Z ω‖) (TauCeti.Probability.chiMeasure d σ) P :=
  (HasLaw.mk (by fun_prop) (multivariateGaussian_isotropicCov_map_norm d hσ)).fun_comp hlaw

/-- Single-point switching probability bound under isotropic Gaussian marginals for any
deterministic nearest-center rule. -/
theorem prob_ruleAssign_ne_le_multivariateGaussian_tail (P : Measure Ω) [IsProbabilityMeasure P]
    (hk : 2 ≤ k) {c : Fin k → EuclideanSpace ℝ (Fin d)}
    {assign : EuclideanSpace ℝ (Fin d) → Fin k} (hassign : IsNearestCenterRule c assign)
    (X : PointConfig d n) {σ : ℝ} {η : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hlaw : ∀ j, HasLaw (η j) (multivariateGaussian 0 (isotropicCov d σ)) P) (i : Fin n) :
    P.real {ω | assign (X i + η i ω) ≠ assign (X i)} ≤
      (multivariateGaussian 0 (isotropicCov d σ)).real
        {z | rulePointMargin hk c assign (X i) / 2 ≤ ‖z‖} :=
  (prob_ruleAssign_ne_le P hk hassign X η i).trans_eq
    ((hlaw i).measureReal_eq (isClosed_le continuous_const continuous_norm).measurableSet)

/-- Single-point switching probability bound under isotropic Gaussian marginals for canonical
`nearestCenterAssign c`. -/
theorem prob_nearestCenterAssign_ne_le_multivariateGaussian_tail [NeZero k] (P : Measure Ω)
    [IsProbabilityMeasure P] (hk : 2 ≤ k) (c : Fin k → EuclideanSpace ℝ (Fin d))
    (X : PointConfig d n) {σ : ℝ} {η : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hlaw : ∀ j, HasLaw (η j) (multivariateGaussian 0 (isotropicCov d σ)) P) (i : Fin n) :
    P.real {ω | nearestCenterAssign c (X i + η i ω) ≠ nearestCenterAssign c (X i)} ≤
      (multivariateGaussian 0 (isotropicCov d σ)).real
        {z | pointMargin hk c (X i) / 2 ≤ ‖z‖} := by
  simpa only [← rulePointMargin_nearestCenterAssign] using
    prob_ruleAssign_ne_le_multivariateGaussian_tail P hk
      (isNearestCenterRule_nearestCenterAssign c) X hlaw i

/-- Single-point switching probability bounded by the `chiMeasure d σ` upper tail (`0 < σ`) for any
deterministic nearest-center rule. -/
theorem prob_ruleAssign_ne_le_chiMeasure_tail (P : Measure Ω) [IsProbabilityMeasure P]
    (hk : 2 ≤ k) {c : Fin k → EuclideanSpace ℝ (Fin d)}
    {assign : EuclideanSpace ℝ (Fin d) → Fin k} (hassign : IsNearestCenterRule c assign)
    (X : PointConfig d n) {σ : ℝ} (hσ : 0 < σ) {η : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hlaw : ∀ j, HasLaw (η j) (multivariateGaussian 0 (isotropicCov d σ)) P) (i : Fin n) :
    P.real {ω | assign (X i + η i ω) ≠ assign (X i)} ≤
      (TauCeti.Probability.chiMeasure d σ).real
        (Set.Ici (rulePointMargin hk c assign (X i) / 2)) :=
  (prob_ruleAssign_ne_le_multivariateGaussian_tail P hk hassign X hlaw i).trans_eq
    (multivariateGaussian_isotropicCov_real_norm_ge_eq_chiMeasure d hσ _)

/-- Single-point switching probability bounded by the `chiMeasure d σ` upper tail (`0 < σ`) for
canonical `nearestCenterAssign c`. -/
theorem prob_nearestCenterAssign_ne_le_chiMeasure_tail [NeZero k] (P : Measure Ω)
    [IsProbabilityMeasure P] (hk : 2 ≤ k) (c : Fin k → EuclideanSpace ℝ (Fin d))
    (X : PointConfig d n) {σ : ℝ} (hσ : 0 < σ) {η : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hlaw : ∀ j, HasLaw (η j) (multivariateGaussian 0 (isotropicCov d σ)) P) (i : Fin n) :
    P.real {ω | nearestCenterAssign c (X i + η i ω) ≠ nearestCenterAssign c (X i)} ≤
      (TauCeti.Probability.chiMeasure d σ).real (Set.Ici (pointMargin hk c (X i) / 2)) := by
  simpa only [← rulePointMargin_nearestCenterAssign] using
    prob_ruleAssign_ne_le_chiMeasure_tail P hk
      (isNearestCenterRule_nearestCenterAssign c) X hσ hlaw i

/-- Joint product law of independent isotropic Gaussian perturbation vectors
$\eta_1, \dots, \eta_n \stackrel{\mathrm{i.i.d.}}{\sim} \mathcal{N}(0, \sigma^2 I_d)$. -/
theorem hasLaw_pi_of_iIndepFun_isotropicGaussian {P : Measure Ω} {σ : ℝ}
    {η : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (hindep : iIndepFun η P)
    (hlaw : ∀ i, HasLaw (η i) (multivariateGaussian 0 (isotropicCov d σ)) P) :
    HasLaw (fun ω i ↦ η i ω)
      (Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 (isotropicCov d σ)) P :=
  hindep.hasLaw_pi hlaw

/-- Under independent isotropic Gaussian perturbations $\eta_i \sim \mathcal{N}(0, \sigma^2 I_d)$
and any deterministic nearest-center rule, each point satisfies the margin tail bound on switching
and the joint partition-preservation probability dominates the product of per-point non-tail
probabilities. -/
theorem gaussian_indep_rule_switching_and_joint_stability (P : Measure Ω) [IsProbabilityMeasure P]
    (hk : 2 ≤ k) {c : Fin k → EuclideanSpace ℝ (Fin d)}
    {assign : EuclideanSpace ℝ (Fin d) → Fin k} (hassign : IsNearestCenterRule c assign)
    (X : PointConfig d n) {σ : ℝ} {η : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hindep : iIndepFun η P)
    (hlaw : ∀ i, HasLaw (η i) (multivariateGaussian 0 (isotropicCov d σ)) P) :
    (∀ i : Fin n,
      P.real {ω | assign (X i + η i ω) ≠ assign (X i)} ≤
        P.real {ω | rulePointMargin hk c assign (X i) / 2 ≤ ‖η i ω‖}) ∧
      ∏ i : Fin n,
        (1 - (multivariateGaussian 0 (isotropicCov d σ)).real
          {z | rulePointMargin hk c assign (X i) / 2 ≤ ‖z‖}) ≤
        P.real {ω | rulePartition assign (perturbedConfig X η ω) = rulePartition assign X} := by
  refine ⟨fun i ↦ prob_ruleAssign_ne_le P hk hassign X η i, ?_⟩
  let μ := multivariateGaussian 0 (isotropicCov d σ)
  let A : Fin n → Set (EuclideanSpace ℝ (Fin d)) :=
    fun i ↦ {z | ‖z‖ < rulePointMargin hk c assign (X i) / 2}
  have hA_meas : ∀ i, MeasurableSet (A i) :=
    fun _ ↦ (isOpen_lt continuous_norm continuous_const).measurableSet
  have hpi := hasLaw_pi_of_iIndepFun_isotropicGaussian hindep hlaw
  have hrect : P.real {ω | ∀ i : Fin n, ‖η i ω‖ < rulePointMargin hk c assign (X i) / 2} =
      (Measure.pi fun _ : Fin n ↦ μ).real (Set.univ.pi A) := by
    have hpre : {ω | ∀ i : Fin n, ‖η i ω‖ < rulePointMargin hk c assign (X i) / 2} =
        {ω | (fun j ↦ η j ω) ∈ Set.univ.pi A} := by ext ω; simp [A]
    rw [hpre]
    exact hpi.measureReal_eq (MeasurableSet.univ_pi hA_meas)
  have hprod : (Measure.pi fun _ : Fin n ↦ μ).real (Set.univ.pi A) =
      ∏ i : Fin n, (1 - μ.real {z | rulePointMargin hk c assign (X i) / 2 ≤ ‖z‖}) := by
    rw [Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hcompl : A i =
        {z : EuclideanSpace ℝ (Fin d) | rulePointMargin hk c assign (X i) / 2 ≤ ‖z‖}ᶜ := by
      ext z; simp [A, not_le]
    have hclosed : MeasurableSet
        {z : EuclideanSpace ℝ (Fin d) | rulePointMargin hk c assign (X i) / 2 ≤ ‖z‖} :=
      (isClosed_le continuous_const continuous_norm).measurableSet
    change μ.real (A i) = _
    rw [hcompl, measureReal_compl hclosed, probReal_univ]
  have hsub : {ω | ∀ i : Fin n, ‖η i ω‖ < rulePointMargin hk c assign (X i) / 2} ⊆
      {ω | rulePartition assign (perturbedConfig X η ω) = rulePartition assign X} := by
    intro ω hω
    change rulePartition assign (perturbedConfig X η ω) = rulePartition assign X
    rw [rulePartition_apply, rulePartition_apply]
    refine partitionOfAssign_congr fun i ↦ ?_
    have hsub_i : ‖X i - perturbedConfig X η ω i‖ ≤ ‖η i ω‖ := by simp
    exact assign_eq_of_norm_sub_lt_half_rulePointMargin hk hassign hsub_i (hω i)
  exact (hrect.trans hprod).symm.trans_le (measureReal_mono hsub (measure_ne_top P _))

/-- Under independent isotropic Gaussian perturbations $\eta_i \sim \mathcal{N}(0, \sigma^2 I_d)$,
canonical `nearestCenterAssign c` satisfies both the per-point Gaussian tail switching bound and
the product lower bound on global partition preservation. -/
theorem gaussian_indep_switching_and_joint_stability [NeZero k] (P : Measure Ω)
    [IsProbabilityMeasure P] (hk : 2 ≤ k) (c : Fin k → EuclideanSpace ℝ (Fin d))
    (X : PointConfig d n) {σ : ℝ} {η : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hindep : iIndepFun η P)
    (hlaw : ∀ i, HasLaw (η i) (multivariateGaussian 0 (isotropicCov d σ)) P) :
    (∀ i : Fin n,
      P.real {ω | nearestCenterAssign c (X i + η i ω) ≠ nearestCenterAssign c (X i)} ≤
        P.real {ω | pointMargin hk c (X i) / 2 ≤ ‖η i ω‖}) ∧
      ∏ i : Fin n,
        (1 - (multivariateGaussian 0 (isotropicCov d σ)).real
          {z | pointMargin hk c (X i) / 2 ≤ ‖z‖}) ≤
        P.real
          {ω | nearestCenterPartition c (perturbedConfig X η ω) = nearestCenterPartition c X} := by
  simpa only [← rulePartition_nearestCenterAssign, ← rulePointMargin_nearestCenterAssign] using
    gaussian_indep_rule_switching_and_joint_stability P hk
      (isNearestCenterRule_nearestCenterAssign c) X hindep hlaw

/-- Exponential Gaussian tail decay in $\gamma_i^2 / \sigma^2$ for the perturbation norm exceeding
`rulePointMargin hk c assign (X i) / 2` (`0 < σ`). -/
theorem prob_norm_isotropicGaussian_ge_rulePointMargin_le_exp (P : Measure Ω)
    (hk : 2 ≤ k) {c : Fin k → EuclideanSpace ℝ (Fin d)}
    {assign : EuclideanSpace ℝ (Fin d) → Fin k} (hassign : IsNearestCenterRule c assign)
    (X : PointConfig d n) {σ : ℝ} (hσ : 0 < σ) {η : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    {i : Fin n} (hlaw : HasLaw (η i) (multivariateGaussian 0 (isotropicCov d σ)) P) :
    P.real {ω | rulePointMargin hk c assign (X i) / 2 ≤ ‖η i ω‖} ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) *
        Real.exp (-(rulePointMargin hk c assign (X i)) ^ 2 / (16 * σ ^ 2)) := by
  have hr : 0 ≤ rulePointMargin hk c assign (X i) / 2 :=
    div_nonneg (rulePointMargin_nonneg hk hassign (X i)) zero_le_two
  rw [hlaw.measureReal_eq (isClosed_le continuous_const continuous_norm).measurableSet]
  refine (multivariateGaussian_isotropicCov_real_norm_ge_le_exp d hσ hr).trans_eq ?_
  congr 2; ring

/-- Exponential Gaussian tail decay
$\mathbb{P}(\|\eta_i\| \ge \gamma_i / 2) \le 2^{d/2} \exp(-\gamma_i^2 / (16\sigma^2))$ in
$\gamma_i^2 / \sigma^2$ for `pointMargin hk c (X i)` (`0 < σ`). -/
theorem prob_norm_isotropicGaussian_ge_le_exp (P : Measure Ω)
    (hk : 2 ≤ k) (c : Fin k → EuclideanSpace ℝ (Fin d)) (X : PointConfig d n) {σ : ℝ}
    (hσ : 0 < σ) {η : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {i : Fin n}
    (hlaw : HasLaw (η i) (multivariateGaussian 0 (isotropicCov d σ)) P) :
    P.real {ω | pointMargin hk c (X i) / 2 ≤ ‖η i ω‖} ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-(pointMargin hk c (X i)) ^ 2 / (16 * σ ^ 2)) := by
  let _ : NeZero k := ⟨by omega⟩
  simpa only [← rulePointMargin_nearestCenterAssign] using
    prob_norm_isotropicGaussian_ge_rulePointMargin_le_exp P hk
      (isNearestCenterRule_nearestCenterAssign c) X hσ hlaw

/-- Exponential upper bound on the single-point switching probability under isotropic Gaussian
perturbation `η i` (`0 < σ`) for any deterministic nearest-center rule. -/
theorem prob_ruleAssign_ne_le_gaussian_exp (P : Measure Ω) [IsProbabilityMeasure P] (hk : 2 ≤ k)
    {c : Fin k → EuclideanSpace ℝ (Fin d)} {assign : EuclideanSpace ℝ (Fin d) → Fin k}
    (hassign : IsNearestCenterRule c assign) (X : PointConfig d n) {σ : ℝ} (hσ : 0 < σ)
    {η : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {i : Fin n}
    (hlaw : HasLaw (η i) (multivariateGaussian 0 (isotropicCov d σ)) P) :
    P.real {ω | assign (X i + η i ω) ≠ assign (X i)} ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) *
        Real.exp (-(rulePointMargin hk c assign (X i)) ^ 2 / (16 * σ ^ 2)) :=
  (prob_ruleAssign_ne_le P hk hassign X η i).trans
    (prob_norm_isotropicGaussian_ge_rulePointMargin_le_exp P hk hassign X hσ hlaw)

/-- Exponential upper bound
$\mathbb{P}(\text{$x_i$ switches}) \le 2^{d/2} \exp(-\gamma_i^2 / (16\sigma^2))$ on the
single-point switching probability under canonical `nearestCenterAssign c` and isotropic Gaussian
perturbation `η i` (`0 < σ`). -/
theorem prob_nearestCenterAssign_ne_le_gaussian_exp [NeZero k] (P : Measure Ω)
    [IsProbabilityMeasure P] (hk : 2 ≤ k) (c : Fin k → EuclideanSpace ℝ (Fin d))
    (X : PointConfig d n) {σ : ℝ} (hσ : 0 < σ) {η : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    {i : Fin n} (hlaw : HasLaw (η i) (multivariateGaussian 0 (isotropicCov d σ)) P) :
    P.real {ω | nearestCenterAssign c (X i + η i ω) ≠ nearestCenterAssign c (X i)} ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-(pointMargin hk c (X i)) ^ 2 / (16 * σ ^ 2)) := by
  simpa only [← rulePointMargin_nearestCenterAssign] using
    prob_ruleAssign_ne_le_gaussian_exp P hk (isNearestCenterRule_nearestCenterAssign c) X hσ hlaw

end GaussianRandom

/-! ### Concrete Intended-Domain Gaussian Model Witness -/

/-- Concrete probability-space realization of the independent isotropic Gaussian perturbation model
for any positive dimension `1 ≤ d`, configuration size `2 ≤ n`, and noise scale `0 < σ`: exhibits a
probability space `(Ω₀, P)` and perturbations `η : Fin n → Ω₀ → EuclideanSpace ℝ (Fin d)` that are
mutually independent, each have law `multivariateGaussian 0 (isotropicCov d σ)`, and have almost
surely positive perturbation norms on distinct coordinates. -/
theorem exists_isotropicGaussian_model_witness (hd : 1 ≤ d) (hn : 2 ≤ n) {σ : ℝ} (hσ : 0 < σ) :
    ∃ (Ω₀ : Type) (mΩ₀ : MeasurableSpace Ω₀) (P : @Measure Ω₀ mΩ₀)
      (η : Fin n → Ω₀ → EuclideanSpace ℝ (Fin d)),
      @IsProbabilityMeasure Ω₀ mΩ₀ P ∧
        @iIndepFun Ω₀ (Fin n) mΩ₀ _ _ η P ∧
        (∀ i : Fin n, @HasLaw Ω₀ (EuclideanSpace ℝ (Fin d)) mΩ₀ _ (η i)
          (multivariateGaussian 0 (isotropicCov d σ)) P) ∧
        ∃ i j : Fin n, i ≠ j ∧ ∀ᵐ ω ∂P, 0 < ‖η i ω‖ := by
  let Ω₀ := Fin n → EuclideanSpace ℝ (Fin d)
  let μ := multivariateGaussian 0 (isotropicCov d σ)
  let P : Measure Ω₀ := Measure.pi fun _ : Fin n ↦ μ
  let η : Fin n → Ω₀ → EuclideanSpace ℝ (Fin d) := Function.eval
  have hindep : iIndepFun η P := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hlaw : ∀ i : Fin n, HasLaw (η i) μ P :=
    fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ μ) i).hasLaw
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [i0, i1]
  have hchi : HasLaw (fun ω : Ω₀ ↦ ‖η i0 ω‖) (TauCeti.Probability.chiMeasure d σ) P :=
    hasLaw_norm_of_hasLaw_isotropicGaussian hσ (hlaw i0)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hae_pos : ∀ᵐ ω ∂P, 0 < ‖η i0 ω‖ :=
    (hchi.ae_iff (measurableSet_setOfPred.mp (measurableSet_Ioi (a := (0 : ℝ))))).mpr
      (TauCeti.Probability.ae_pos_chiMeasure (s := σ) hd_pos)
  exact ⟨Ω₀, inferInstance, P, η, inferInstance, hindep, hlaw, i0, i1, hne, hae_pos⟩

end Papers.arxiv_2604_15578
