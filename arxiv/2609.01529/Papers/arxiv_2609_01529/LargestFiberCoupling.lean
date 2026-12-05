module

public import PaperLib.Probability.Combinatorics.SubsetSumEntropy
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Largest-Fiber Coupling for Weighted Bernoulli Sums

This module formalizes the probabilistic setup, Minkowski-sum injectivity, largest-fiber XOR
coupling, and conditional fractional-moment doubling inequalities for weighted sums of independent
symmetric Bernoulli random variables from Jiange Li, *Multiplicative comparisons of Rényi entropies
for weighted Bernoulli sums* (`arXiv:2609.01529`).

Given $w \in \mathbb{R}^n$ and $X$ uniform on $\{0, 1\}^n$, let $S_w = \sum_{i=1}^n w_i X_i$,
$f_w(t) = \mathbb{P}(S_w = t)$, $\rho(w) = \max_{t \in \mathbb{R}} f_w(t)$, and
$B = \{x \in \{0, 1\}^n : \langle w, x \rangle = \tau\}$ where $f_w(\tau) = \rho(w)$. Coupling $X$
with an independent $Y$ uniform on $B$ via $Z = X \oplus Y$ makes $Z$ uniform on $\{0, 1\}^n$ and
independent of $Y$, bounds $\phi(t \mid z) = f_w(t \mid z) / f_w(t)$ by $1 / \rho(w)$, and
identifies the conditional law of $S_w$ given $Z = z$ with an affine pushforward of one masked
partial sum conditioned on $U_z + V_z = \tau$. Cauchy–Schwarz then yields the one-step fractional
moment-doubling inequality from order $\gamma \in (0, 1)$ to order $2\gamma$ on masked subvectors.

## Main declarations

- `ProbabilityTheory.IsUniformZeroOneVec`, `ProbabilityTheory.isUniformZeroOneVec_boolCube`,
  `ProbabilityTheory.measure_sum_eq_weightedBernoulliSumPMF`,
  `ProbabilityTheory.renyiEntropyRV_sum_of_isUniformZeroOneVec`,
  `ProbabilityTheory.renyiEntropyRVReal_sum_of_isUniformZeroOneVec`.
- `ProbabilityTheory.subsetSumPMFApply`, `ProbabilityTheory.subsetSumRange`,
  `ProbabilityTheory.maxPointProb`, `ProbabilityTheory.largestFiber`,
  `ProbabilityTheory.maxPointProb_le_inv_two_of_ne_zero`,
  `ProbabilityTheory.log_two_le_pmfRenyiEntropyReal_top_of_ne_zero`,
  `ProbabilityTheory.two_zpow_neg_le_subsetSumPMFApply`,
  `ProbabilityTheory.pmfRenyiEntropyReal_zero_le_nonzero_mul_log_two`,
  `ProbabilityTheory.pmfRenyiEntropyReal_top_le_nonzero_mul_log_two`.
- `ProbabilityTheory.xorBoolVec`, `ProbabilityTheory.maskWeight`,
  `ProbabilityTheory.condSubsetSumPMF`, `ProbabilityTheory.subsetSumLikelihood`,
  `ProbabilityTheory.largestFiberCoupling_uniform_and_indep`,
  `ProbabilityTheory.largestFiberCoupling_likelihood_bounds`,
  `ProbabilityTheory.largestFiberCoupling_partialSums_and_pushforward`.
- `ProbabilityTheory.canonicalCouplingMeasure`,
  `ProbabilityTheory.canonicalCoupling_satisfies_hypotheses`,
  `ProbabilityTheory.sum_subsetSumPMFApply_rpow_le_avg_cond`,
  `ProbabilityTheory.sum_cond_rpow_le_cauchy_schwarz`,
  `ProbabilityTheory.sum_subsetSumPMFApply_rpow_le_avg_maskWeight`,
  `ProbabilityTheory.maxPointProb_le_maskWeight`,
  `ProbabilityTheory.pmfRenyiEntropyReal_top_maskWeight_le`.
- `ProbabilityTheory.injOn_add_nsmul_of_injOn_inner_of_mem_levelSet`,
  `ProbabilityTheory.card_add_nsmul_eq_mul_of_injOn_inner_of_mem_levelSet`,
  `ProbabilityTheory.fin3_subsetSum_witness`.

## Source correspondence

In `main.tex`:
- `\label{eq:rho-r}`, `\label{eq:f_w-rho_w}`: `subsetSumPMFApply`, `subsetSumRange`, `maxPointProb`,
  `pmfRenyiEntropyReal_zero_eq_log_card_subsetSumRange`,
  `pmfRenyiEntropyReal_ofReal_eq_sum_subsetSumRange`,
  `pmfRenyiEntropyReal_top_eq_neg_log_maxPointProb`, `maxPointProb_le_inv_two_of_ne_zero`,
  `log_two_le_pmfRenyiEntropyReal_top_of_ne_zero`, `two_zpow_neg_le_subsetSumPMFApply`,
  `pmfRenyiEntropyReal_zero_le_nonzero_mul_log_two`,
  `pmfRenyiEntropyReal_top_le_nonzero_mul_log_two`.
- Section 1.3 Minkowski-sum injectivity (lines 344–351):
  `injOn_add_nsmul_of_injOn_inner_of_mem_levelSet`,
  `card_add_nsmul_eq_mul_of_injOn_inner_of_mem_levelSet`.
- `\label{eq:largest fiber}`: `largestFiber`, `card_largestFiber_eq`,
  `largestFiber_nonempty_of_eq_maxPointProb`.
- `\label{eq:cond-pmf S_w}`, `\label{eq:likelihood}`: `condSubsetSumPMF`, `subsetSumLikelihood`.
- `\label{lem:largest fiber coupling}`: `xorBoolVec`, `maskWeight`,
  `largestFiberCoupling_uniform_and_indep`, `largestFiberCoupling_likelihood_bounds`,
  `largestFiberCoupling_partialSums_and_pushforward`, `canonicalCouplingMeasure`,
  `canonicalCoupling_satisfies_hypotheses`.
- `\label{eq:moment-f}`, `\label{eq:moment-f_z}`: `sum_subsetSumPMFApply_rpow_le_avg_cond`,
  `sum_cond_rpow_le_cauchy_schwarz`, `sum_subsetSumPMFApply_rpow_le_avg_maskWeight`,
  `maxPointProb_le_maskWeight`, `pmfRenyiEntropyReal_top_maskWeight_le`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal Finset Pointwise

namespace Papers.arxiv_2609_01529

namespace ProbabilityTheory
open _root_.ProbabilityTheory

section UniformZeroOneVec

/-- A measurable random vector `X : Ω → Fin n → ℝ` is uniformly distributed on $\{0, 1\}^n$ under
`P` if every binary vertex has probability $2^{-n}$. -/
def IsUniformZeroOneVec {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (X : Ω → Fin n → ℝ) (P : Measure Ω) : Prop :=
  Measurable X ∧ ∀ b : Fin n → Bool, P {ω | X ω = fun i ↦ if b i then 1 else 0} = (2 ^ n : ℝ≥0∞)⁻¹
lemma isUniformZeroOneVec_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (X : Ω → Fin n → ℝ) (P : Measure Ω) :
    IsUniformZeroOneVec X P =
      (Measurable X ∧
        ∀ b : Fin n → Bool, P {ω | X ω = fun i ↦ if b i then 1 else 0} = (2 ^ n : ℝ≥0∞)⁻¹) := rfl
@[simp, grind =] theorem isUniformZeroOneVec_iff {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {X : Ω → Fin n → ℝ} {P : Measure Ω} :
    IsUniformZeroOneVec X P ↔
      Measurable X ∧
        ∀ b : Fin n → Bool, P {ω | X ω = fun i ↦ if b i then 1 else 0} = (2 ^ n : ℝ≥0∞)⁻¹ := Iff.rfl

private lemma zeroOneIndicator_injective {n : ℕ} :
    Function.Injective (fun (b : Fin n → Bool) (i : Fin n) ↦ if b i then (1 : ℝ) else 0) := by
  intro b₁ b₂ h; ext i; have hi := congrFun h i; cases hb₁ : b₁ i <;> cases hb₂ : b₂ i <;> simp_all

/-- The canonical `{0, 1}`-valued coordinate map on `Fin n → Bool` is uniformly distributed on
$\{0, 1\}^n$ under `uniformBoolCubeMeasure (Fin n)`. -/
theorem isUniformZeroOneVec_boolCube (n : ℕ) :
    IsUniformZeroOneVec (fun (b : Fin n → Bool) (i : Fin n) ↦ if b i then (1 : ℝ) else 0)
      (uniformBoolCubeMeasure (Fin n)) := by
  refine ⟨.of_discrete, fun b ↦ ?_⟩
  have hset : {ω : Fin n → Bool |
      (fun i ↦ if ω i then (1 : ℝ) else 0) = fun i ↦ if b i then 1 else 0} = {b} := by
    ext ω; simp [zeroOneIndicator_injective.eq_iff]
  rw [hset, uniformBoolCubeMeasure_singleton, Fintype.card_fin]

/-- For any probability measure `P` and `X : Ω → Fin n → ℝ` satisfying `IsUniformZeroOneVec X P`,
the point mass of $\sum_i w_i X_i$ at `t` agrees with `weightedBernoulliSumPMF w t`. -/
theorem measure_sum_eq_weightedBernoulliSumPMF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {X : Ω → Fin n → ℝ}
    (hX : IsUniformZeroOneVec X P) (w : Fin n → ℝ) (t : ℝ) :
    P {ω | (∑ i, w i * X ω i) = t} = weightedBernoulliSumPMF w t := by
  classical
  let v : (Fin n → Bool) → (Fin n → ℝ) := fun b i ↦ if b i then 1 else 0
  have hmeas_b : ∀ b : Fin n → Bool, MeasurableSet {ω | X ω = v b} := fun b ↦
    hX.1 (MeasurableSet.singleton (v b))
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n → Bool)))
      (fun b ↦ {ω | X ω = v b}) := fun b₁ _ b₂ _ hne ↦
    Set.disjoint_left.mpr fun ω (h₁ : X ω = v b₁) (h₂ : X ω = v b₂) ↦
      hne (zeroOneIndicator_injective (h₁.symm.trans h₂))
  let U : Set Ω := ⋃ b ∈ (Finset.univ : Finset (Fin n → Bool)), {ω | X ω = v b}
  have hU_meas : MeasurableSet U := Finset.measurableSet_biUnion _ fun b _ ↦ hmeas_b b
  have hU_one : P U = 1 := by
    rw [measure_biUnion_finset hdisj fun b _ ↦ hmeas_b b]; dsimp only [v]; simp_rw [hX.2]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact ENNReal.mul_inv_cancel (pow_ne_zero n two_ne_zero)
      (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
  have hU_compl : P Uᶜ = 0 := by rw [prob_compl_eq_one_sub hU_meas, hU_one, tsub_self]
  let E : Set Ω := {ω | (∑ i, w i * X ω i) = t}
  have hE_eq : P E = P (E ∩ U) := by
    rw [← measure_inter_add_sdiff E hU_meas,
      measure_mono_null (Set.sdiff_subset_compl E U) hU_compl, add_zero]
  let F : Finset (Fin n → Bool) := Finset.univ.filter fun b ↦ boolCubeSubsetSum w b = t
  have hEU : E ∩ U = ⋃ b ∈ F, {ω | X ω = v b} := by
    ext ω
    simp only [E, U, F, Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_univ, exists_true_left,
      Finset.mem_filter, true_and, Set.mem_ofPred_eq]
    refine ⟨fun ⟨ht, b, hb⟩ ↦ ⟨b, ?_, hb⟩, fun ⟨b, hbt, hb⟩ ↦ ⟨?_, b, hb⟩⟩
    · rw [← ht, hb]; simp [v, boolCubeSubsetSum_apply]
    · rw [hb, ← hbt]; simp [v, boolCubeSubsetSum_apply]
  rw [hE_eq, hEU, measure_biUnion_finset (hdisj.subset (Finset.subset_univ F)) fun b _ ↦ hmeas_b b]
  dsimp only [v]; simp_rw [hX.2]
  rw [Finset.sum_const, nsmul_eq_mul, weightedBernoulliSumPMF_apply,
    show {x : Fin n → Bool | boolCubeSubsetSum w x = t} = (F : Set (Fin n → Bool)) from
      Set.ext fun x ↦ by
        rw [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, boolCubeSubsetSum_apply]
        exact (and_iff_right (Finset.mem_univ x)).symm,
    uniformBoolCubeMeasure_finset, Fintype.card_fin, div_eq_mul_inv]

/-- Extended random variable Rényi entropy of $\sum_i w_i X_i$ under `IsUniformZeroOneVec X P`. -/
theorem renyiEntropyRV_sum_of_isUniformZeroOneVec {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {X : Ω → Fin n → ℝ}
    (hX : IsUniformZeroOneVec X P) (w : Fin n → ℝ) (α : ℝ≥0∞) :
    InformationTheory.renyiEntropyRV α (fun ω ↦ ∑ i, w i * X ω i) P =
      InformationTheory.pmfRenyiEntropy α (weightedBernoulliSumPMF w) := by
  have hsum : HasSum (fun t : ℝ ↦ P {ω | (∑ i, w i * X ω i) = t}) 1 :=
    (funext (measure_sum_eq_weightedBernoulliSumPMF hX w)) ▸
      (weightedBernoulliSumPMF w).hasSum_coe_one
  rw [InformationTheory.renyiEntropyRV_of_hasSum α hsum]
  congr 1; ext t; exact measure_sum_eq_weightedBernoulliSumPMF hX w t

/-- Real-valued random variable Rényi entropy of $\sum_i w_i X_i$ under
`IsUniformZeroOneVec X P`. -/
theorem renyiEntropyRVReal_sum_of_isUniformZeroOneVec {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {X : Ω → Fin n → ℝ}
    (hX : IsUniformZeroOneVec X P) (w : Fin n → ℝ) (α : ℝ≥0∞) :
    InformationTheory.renyiEntropyRVReal α (fun ω ↦ ∑ i, w i * X ω i) P =
      InformationTheory.pmfRenyiEntropyReal α (weightedBernoulliSumPMF w) := by
  rw [InformationTheory.renyiEntropyRVReal_def, renyiEntropyRV_sum_of_isUniformZeroOneVec hX w α,
    InformationTheory.pmfRenyiEntropyReal_def]

end UniformZeroOneVec

section SubsetSumPMFAndRange

/-- Real-valued point mass function $f_w(t) = \mathbb{P}(S_w = t)$ of the weighted Bernoulli sum. -/
def subsetSumPMFApply {n : ℕ} (w : Fin n → ℝ) (t : ℝ) : ℝ :=
  (weightedBernoulliSumPMF w t).toReal
lemma subsetSumPMFApply_def {n : ℕ} (w : Fin n → ℝ) (t : ℝ) :
    subsetSumPMFApply w t = (weightedBernoulliSumPMF w t).toReal := rfl
/-- Point probabilities $f_w(t)$ are nonnegative. -/
theorem subsetSumPMFApply_nonneg {n : ℕ} (w : Fin n → ℝ) (t : ℝ) : 0 ≤ subsetSumPMFApply w t :=
  ENNReal.toReal_nonneg
/-- Point probabilities $f_w(t)$ are at most $1$. -/
theorem subsetSumPMFApply_le_one {n : ℕ} (w : Fin n → ℝ) (t : ℝ) : subsetSumPMFApply w t ≤ 1 :=
  ENNReal.toReal_mono ENNReal.one_ne_top ((weightedBernoulliSumPMF w).coe_le_one t)

/-- Finite range $\mathcal{R}(w) = \{\langle x, w \rangle : x \in \{0, 1\}^n\}$ of subset sums. -/
def subsetSumRange {n : ℕ} (w : Fin n → ℝ) : Finset ℝ := by
  classical exact Finset.univ.image (boolCubeSubsetSum w)
lemma subsetSumRange_def {n : ℕ} (w : Fin n → ℝ) :
    subsetSumRange w = @Finset.image _ _ (Classical.decEq ℝ) (boolCubeSubsetSum w) Finset.univ :=
  rfl
@[simp, grind =] theorem mem_subsetSumRange_iff {n : ℕ} {w : Fin n → ℝ} {t : ℝ} :
    t ∈ subsetSumRange w ↔ ∃ x : Fin n → Bool, boolCubeSubsetSum w x = t := by
  rw [subsetSumRange_def, @Finset.mem_image _ _ (Classical.decEq ℝ)]
  simp only [Finset.mem_univ, true_and]
/-- The subset-sum range $\mathcal{R}(w)$ is nonempty for every $w \in \mathbb{R}^n$. -/
theorem subsetSumRange_nonempty {n : ℕ} (w : Fin n → ℝ) : (subsetSumRange w).Nonempty :=
  ⟨boolCubeSubsetSum w (fun _ ↦ false), mem_subsetSumRange_iff.mpr ⟨fun _ ↦ false, rfl⟩⟩

private lemma coe_subsetSumRange_eq_support {n : ℕ} (w : Fin n → ℝ) :
    (subsetSumRange w : Set ℝ) = (weightedBernoulliSumPMF w).support := by
  classical
  ext t; rw [Finset.mem_coe, mem_subsetSumRange_iff, weightedBernoulliSumPMF_def,
    PMF.mem_support_map_iff]
  simp only [PMF.mem_support_iff, PMF.uniformFintype_apply, ne_eq, ENNReal.inv_eq_zero,
    ENNReal.natCast_ne_top, not_false_eq_true, true_and]
private lemma toFinset_support_weightedBernoulliSumPMF {n : ℕ} (w : Fin n → ℝ) :
    (finite_support_weightedBernoulliSumPMF w).toFinset = subsetSumRange w := by
  ext t
  rw [(finite_support_weightedBernoulliSumPMF w).mem_toFinset, ← coe_subsetSumRange_eq_support,
    Finset.mem_coe]

@[simp, grind =] theorem subsetSumPMFApply_pos_iff_mem_subsetSumRange
    {n : ℕ} {w : Fin n → ℝ} {t : ℝ} :
    0 < subsetSumPMFApply w t ↔ t ∈ subsetSumRange w := by
  rw [subsetSumPMFApply_def, ENNReal.toReal_pos_iff,
    and_iff_left ((weightedBernoulliSumPMF w).apply_lt_top t), pos_iff_ne_zero,
    ← PMF.mem_support_iff, ← coe_subsetSumRange_eq_support, Finset.mem_coe]
theorem subsetSumPMFApply_eq_zero_of_notMem_subsetSumRange {n : ℕ} {w : Fin n → ℝ} {t : ℝ}
    (ht : t ∉ subsetSumRange w) : subsetSumPMFApply w t = 0 :=
  le_antisymm (le_of_not_gt (mt subsetSumPMFApply_pos_iff_mem_subsetSumRange.mp ht))
    (subsetSumPMFApply_nonneg w t)

/-- The point probabilities $f_w(t)$ sum to $1$ over $\mathcal{R}(w)$. -/
theorem sum_subsetSumRange_subsetSumPMFApply {n : ℕ} (w : Fin n → ℝ) :
    ∑ t ∈ subsetSumRange w, subsetSumPMFApply w t = 1 := by
  simp_rw [subsetSumPMFApply_def]
  rw [← ENNReal.toReal_sum fun t _ ↦ (weightedBernoulliSumPMF w).apply_ne_top t,
    (tsum_eq_sum fun t ht ↦ ((weightedBernoulliSumPMF w).apply_eq_zero_iff t).mpr
      (by rwa [← coe_subsetSumRange_eq_support, Finset.mem_coe])).symm.trans
      (weightedBernoulliSumPMF w).tsum_coe, ENNReal.toReal_one]

/-- Hartley entropy evaluation $H_0(S_w) = \log |\mathcal{R}(w)|$. -/
theorem pmfRenyiEntropyReal_zero_eq_log_card_subsetSumRange {n : ℕ} (w : Fin n → ℝ) :
    InformationTheory.pmfRenyiEntropyReal 0 (weightedBernoulliSumPMF w) =
      Real.log (subsetSumRange w).card := by
  rw [InformationTheory.pmfRenyiEntropyReal_zero_of_finite
      (finite_support_weightedBernoulliSumPMF w),
    ← coe_subsetSumRange_eq_support, Set.ncard_coe_finset]

/-- Rényi entropy formula $H_\alpha(S_w) = (1 - \alpha)^{-1} \log \sum_{t \in \mathcal{R}(w)}
f_w(t)^\alpha$ for $\alpha > 0$, $\alpha \ne 1$. -/
theorem pmfRenyiEntropyReal_ofReal_eq_sum_subsetSumRange {n : ℕ} (w : Fin n → ℝ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≠ 1) :
    InformationTheory.pmfRenyiEntropyReal (ENNReal.ofReal α) (weightedBernoulliSumPMF w) =
      (1 - α)⁻¹ * Real.log (∑ t ∈ subsetSumRange w, subsetSumPMFApply w t ^ α) := by
  rw [InformationTheory.pmfRenyiEntropyReal_ofReal_of_finite
      (finite_support_weightedBernoulliSumPMF w) hα0 hα1,
    toFinset_support_weightedBernoulliSumPMF]; rfl

/-- Largest point probability $\rho(w) = \sup_{t \in \mathbb{R}} f_w(t)$ of $S_w$. -/
def maxPointProb {n : ℕ} (w : Fin n → ℝ) : ℝ := ⨆ t : ℝ, subsetSumPMFApply w t
lemma maxPointProb_def {n : ℕ} (w : Fin n → ℝ) :
    maxPointProb w = ⨆ t : ℝ, subsetSumPMFApply w t := rfl
private lemma bddAbove_range_subsetSumPMFApply {n : ℕ} (w : Fin n → ℝ) :
    BddAbove (Set.range (subsetSumPMFApply w)) :=
  ⟨1, by rintro _ ⟨t, rfl⟩; exact subsetSumPMFApply_le_one w t⟩
/-- Every point mass $f_w(t)$ is bounded above by $\rho(w)$. -/
theorem subsetSumPMFApply_le_maxPointProb {n : ℕ} (w : Fin n → ℝ) (t : ℝ) :
    subsetSumPMFApply w t ≤ maxPointProb w :=
  le_ciSup (bddAbove_range_subsetSumPMFApply w) t
/-- The largest point probability $\rho(w)$ is strictly positive for every $w \in \mathbb{R}^n$. -/
theorem maxPointProb_pos {n : ℕ} (w : Fin n → ℝ) : 0 < maxPointProb w := by
  obtain ⟨t, ht⟩ := subsetSumRange_nonempty w
  exact (subsetSumPMFApply_pos_iff_mem_subsetSumRange.mpr ht).trans_le
    (subsetSumPMFApply_le_maxPointProb w t)
/-- The largest point probability $\rho(w)$ is at most $1$. -/
theorem maxPointProb_le_one {n : ℕ} (w : Fin n → ℝ) : maxPointProb w ≤ 1 :=
  ciSup_le (subsetSumPMFApply_le_one w)

/-- The supremum $\rho(w)$ is attained at some $\tau \in \mathcal{R}(w)$. -/
theorem exists_subsetSumPMFApply_eq_maxPointProb {n : ℕ} (w : Fin n → ℝ) :
    ∃ τ ∈ subsetSumRange w, subsetSumPMFApply w τ = maxPointProb w := by
  obtain ⟨τ, hτ_mem, hτ_eq⟩ :=
    InformationTheory.exists_mem_support_toReal_eq_iSup (finite_support_weightedBernoulliSumPMF w)
  exact ⟨τ, Finset.mem_coe.mp (coe_subsetSumRange_eq_support w ▸ hτ_mem), hτ_eq⟩

/-- Min-entropy evaluation $H_\infty(S_w) = -\log \rho(w)$. -/
theorem pmfRenyiEntropyReal_top_eq_neg_log_maxPointProb {n : ℕ} (w : Fin n → ℝ) :
    InformationTheory.pmfRenyiEntropyReal ∞ (weightedBernoulliSumPMF w) =
      -Real.log (maxPointProb w) :=
  InformationTheory.pmfRenyiEntropyReal_top (weightedBernoulliSumPMF w)

/-- Fiber $B = \{x \in \{0, 1\}^n : \langle w, x \rangle = \tau\}$ of `boolCubeSubsetSum w` over
$\tau \in \mathbb{R}$. -/
def largestFiber {n : ℕ} (w : Fin n → ℝ) (τ : ℝ) : Finset (Fin n → Bool) := by
  classical exact Finset.univ.filter fun x ↦ boolCubeSubsetSum w x = τ
lemma largestFiber_def {n : ℕ} (w : Fin n → ℝ) (τ : ℝ) :
    largestFiber w τ =
      @Finset.filter _ (fun x ↦ boolCubeSubsetSum w x = τ) (fun _ ↦ Classical.dec _) Finset.univ :=
  rfl
@[simp, grind =] theorem mem_largestFiber_iff {n : ℕ} {w : Fin n → ℝ} {τ : ℝ} {x : Fin n → Bool} :
    x ∈ largestFiber w τ ↔ boolCubeSubsetSum w x = τ := by
  rw [largestFiber_def, @Finset.mem_filter _ _ (fun _ ↦ Classical.dec _)]
  simp only [Finset.mem_univ, true_and]

/-- Fiber cardinality identity $|B| = 2^n f_w(\tau)$. -/
theorem card_largestFiber_eq {n : ℕ} (w : Fin n → ℝ) (τ : ℝ) :
    ((largestFiber w τ).card : ℝ) = (2 : ℝ) ^ n * subsetSumPMFApply w τ := by
  have hset : {x : Fin n → Bool | boolCubeSubsetSum w x = τ} =
      (largestFiber w τ : Set (Fin n → Bool)) := by ext x; simp
  rw [subsetSumPMFApply_def, weightedBernoulliSumPMF_apply, hset, ← measureReal_def,
    uniformBoolCubeMeasure_real_finset, Fintype.card_fin]
  field_simp [pow_ne_zero n (two_ne_zero : (2 : ℝ) ≠ 0)]

/-- Any fiber realizing $\rho(w)$ is nonempty. -/
theorem largestFiber_nonempty_of_eq_maxPointProb {n : ℕ} {w : Fin n → ℝ} {τ : ℝ}
    (hτ : subsetSumPMFApply w τ = maxPointProb w) : (largestFiber w τ).Nonempty := by
  have hpos : 0 < subsetSumPMFApply w τ := hτ.symm ▸ maxPointProb_pos w
  obtain ⟨x, hx⟩ := mem_subsetSumRange_iff.mp (subsetSumPMFApply_pos_iff_mem_subsetSumRange.mp hpos)
  exact ⟨x, mem_largestFiber_iff.mpr hx⟩

/-- For any nonzero weight vector $w \ne 0$, the largest point probability satisfies
$\rho(w) \le 1 / 2$. -/
theorem maxPointProb_le_inv_two_of_ne_zero {n : ℕ} {w : Fin n → ℝ} (hw : w ≠ 0) :
    maxPointProb w ≤ 1 / 2 := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, w i₀ ≠ 0 := Function.ne_iff.mp hw
  refine ciSup_le fun t ↦ ?_
  let flip : (Fin n → Bool) → (Fin n → Bool) := fun x ↦ Function.update x i₀ (!x i₀)
  have hflip_inj : Function.Injective flip := fun x₁ x₂ h ↦ by
    ext i; by_cases hi : i = i₀
    · subst hi; simpa [flip] using congrFun h i
    · simpa [flip, hi] using congrFun h i
  have hdisj : Disjoint (largestFiber w t) ((largestFiber w t).image flip) := by
    rw [Finset.disjoint_left]; intro y hy₁ hy₂
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy₂
    have hx_sum : boolCubeSubsetSum w x = t := mem_largestFiber_iff.mp hx
    have hy_sum : boolCubeSubsetSum w (flip x) = t := mem_largestFiber_iff.mp hy₁
    have hdiff : boolCubeSubsetSum w (flip x) - boolCubeSubsetSum w x =
        (if !x i₀ then w i₀ else 0) - (if x i₀ then w i₀ else 0) := by
      rw [boolCubeSubsetSum_apply, boolCubeSubsetSum_apply,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase Finset.univ (fun i ↦ if x i then w i else 0) (Finset.mem_univ i₀)]
      have herase : ∑ i ∈ Finset.univ.erase i₀, (if flip x i then w i else 0) =
          ∑ i ∈ Finset.univ.erase i₀, (if x i then w i else 0) :=
        Finset.sum_congr rfl fun i hi ↦ by simp [flip, Finset.ne_of_mem_erase hi]
      dsimp only [flip] at herase ⊢
      rw [herase]; simp only [Function.update_self]; ring
    rw [hx_sum, hy_sum, sub_self] at hdiff
    cases hx0 : x i₀ <;> simp [hx0] at hdiff <;> exact hi₀ (by linarith)
  have hcard_le : 2 * (largestFiber w t).card ≤ 2 ^ n := by
    have hunion := Finset.card_le_univ (largestFiber w t ∪ (largestFiber w t).image flip)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hflip_inj,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← two_mul] at hunion
    exact hunion
  have hreal : 2 * ((largestFiber w t).card : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hcard_le
  rw [card_largestFiber_eq] at hreal
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  nlinarith

/-- For any nonzero weight vector $w \ne 0$, the min-entropy satisfies
$\log 2 \le H_\infty(S_w)$. -/
theorem log_two_le_pmfRenyiEntropyReal_top_of_ne_zero {n : ℕ} {w : Fin n → ℝ} (hw : w ≠ 0) :
    Real.log 2 ≤ InformationTheory.pmfRenyiEntropyReal ∞ (weightedBernoulliSumPMF w) := by
  rw [pmfRenyiEntropyReal_top_eq_neg_log_maxPointProb]
  have hlog := Real.log_le_log (maxPointProb_pos w) (maxPointProb_le_inv_two_of_ne_zero hw)
  rw [one_div, Real.log_inv] at hlog; linarith

/-- For any nonzero weight vector $w \ne 0$, the min-entropy $H_\infty(S_w)$ is positive. -/
theorem pmfRenyiEntropyReal_top_pos_of_ne_zero {n : ℕ} {w : Fin n → ℝ} (hw : w ≠ 0) :
    0 < InformationTheory.pmfRenyiEntropyReal ∞ (weightedBernoulliSumPMF w) :=
  (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le
    (log_two_le_pmfRenyiEntropyReal_top_of_ne_zero hw)

/-- Every attained subset sum $t \in \mathcal{R}(w)$ has probability at least $2^{-m}$, where
$m = |\{i : w_i \ne 0\}|$. -/
theorem two_zpow_neg_le_subsetSumPMFApply {n : ℕ} (w : Fin n → ℝ) :
    ∀ t ∈ subsetSumRange w,
      (2 : ℝ)⁻¹ ^ ({i : Fin n | w i ≠ 0}.ncard) ≤ subsetSumPMFApply w t := by
  classical
  intro t ht
  obtain ⟨x₀, rfl⟩ := mem_subsetSumRange_iff.mp ht
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ w i ≠ 0
  have hScard : S.card = {i : Fin n | w i ≠ 0}.ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext i; simp [S]
  have hSle : S.card ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  let emb : ({i : Fin n // i ∉ S} → Bool) → (Fin n → Bool) :=
    fun y i ↦ if hi : i ∉ S then y ⟨i, hi⟩ else x₀ i
  have hemb_inj : Function.Injective emb := fun y₁ y₂ h ↦ by
    ext ⟨i, hi⟩; simpa [emb, hi] using congrFun h i
  have hemb_mem : ∀ y, emb y ∈ largestFiber w (boolCubeSubsetSum w x₀) := fun y ↦ by
    rw [mem_largestFiber_iff, boolCubeSubsetSum_apply, boolCubeSubsetSum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∉ S
    · have hw0 : w i = 0 := by simpa [S] using hi
      simp [hw0]
    · dsimp only [emb]; simp only [hi, ↓reduceDIte]
  have hsub : Finset.univ.image emb ⊆ largestFiber w (boolCubeSubsetSum w x₀) := by
    intro x hx; obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx; exact hemb_mem y
  have hcard : 2 ^ (n - S.card) ≤ (largestFiber w (boolCubeSubsetSum w x₀)).card := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe] at h1
    exact h1
  have hreal : ((2 : ℝ) ^ (n - S.card)) ≤
      ((largestFiber w (boolCubeSubsetSum w x₀)).card : ℝ) := by exact_mod_cast hcard
  rw [card_largestFiber_eq] at hreal
  have hpow_eq : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - S.card) * (2 : ℝ) ^ S.card := by
    rw [← pow_add, Nat.sub_add_cancel hSle]
  rw [hpow_eq] at hreal
  rw [← hScard, inv_pow, inv_le_iff_one_le_mul₀ (by positivity)]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (n - S.card) := by positivity
  nlinarith

/-- Elementary Hartley entropy upper bound $H_0(S_w) \le m \log 2$ in terms of
$m = |\{i : w_i \ne 0\}|$. -/
theorem pmfRenyiEntropyReal_zero_le_nonzero_mul_log_two {n : ℕ} (w : Fin n → ℝ) :
    InformationTheory.pmfRenyiEntropyReal 0 (weightedBernoulliSumPMF w) ≤
      ({i : Fin n | w i ≠ 0}.ncard : ℝ) * Real.log 2 := by
  let m : ℕ := {i : Fin n | w i ≠ 0}.ncard
  have hsum_le : ∑ _t ∈ subsetSumRange w, (2 : ℝ)⁻¹ ^ m ≤
      ∑ t ∈ subsetSumRange w, subsetSumPMFApply w t :=
    Finset.sum_le_sum (two_zpow_neg_le_subsetSumPMFApply w)
  rw [Finset.sum_const, nsmul_eq_mul, inv_pow, sum_subsetSumRange_subsetSumPMFApply] at hsum_le
  have hcard_le : ((subsetSumRange w).card : ℝ) ≤ (2 : ℝ) ^ m := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hm := mul_le_mul_of_nonneg_right hsum_le hpos.le
    rwa [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one, one_mul] at hm
  have hcard_pos : 0 < ((subsetSumRange w).card : ℝ) :=
    Nat.cast_pos.mpr (subsetSumRange_nonempty w).card_pos
  rw [pmfRenyiEntropyReal_zero_eq_log_card_subsetSumRange, ← Real.log_pow]
  exact Real.log_le_log hcard_pos hcard_le

/-- Elementary min-entropy upper bound $H_\infty(S_w) \le m \log 2$ in terms of
$m = |\{i : w_i \ne 0\}|$. -/
theorem pmfRenyiEntropyReal_top_le_nonzero_mul_log_two {n : ℕ} (w : Fin n → ℝ) :
    InformationTheory.pmfRenyiEntropyReal ∞ (weightedBernoulliSumPMF w) ≤
      ({i : Fin n | w i ≠ 0}.ncard : ℝ) * Real.log 2 :=
  (InformationTheory.pmfRenyiEntropyReal_anti_of_finite
    (finite_support_weightedBernoulliSumPMF w) (zero_le : (0 : ℝ≥0∞) ≤ ∞)).trans
    (pmfRenyiEntropyReal_zero_le_nonzero_mul_log_two w)

end SubsetSumPMFAndRange

section LargestFiberCoupling

/-- Coordinatewise addition modulo $2$ on Boolean vectors $\{0, 1\}^n$. -/
def xorBoolVec {n : ℕ} (x y : Fin n → Bool) : Fin n → Bool := fun i ↦ bne (x i) (y i)
lemma xorBoolVec_def {n : ℕ} (x y : Fin n → Bool) : xorBoolVec x y = fun i ↦ bne (x i) (y i) := rfl
@[simp, grind =] lemma xorBoolVec_apply {n : ℕ} (x y : Fin n → Bool) (i : Fin n) :
    xorBoolVec x y i = bne (x i) (y i) := rfl
theorem xorBoolVec_comm {n : ℕ} (x y : Fin n → Bool) : xorBoolVec x y = xorBoolVec y x := by
  ext i; simp only [xorBoolVec_apply]; cases x i <;> cases y i <;> rfl
theorem xorBoolVec_assoc {n : ℕ} (x y z : Fin n → Bool) :
    xorBoolVec (xorBoolVec x y) z = xorBoolVec x (xorBoolVec y z) := by
  ext i; simp only [xorBoolVec_apply]; cases x i <;> cases y i <;> cases z i <;> rfl
@[simp] theorem xorBoolVec_self {n : ℕ} (x : Fin n → Bool) : xorBoolVec x x = fun _ ↦ false := by
  ext i; simp
@[simp] theorem xorBoolVec_cancel_right {n : ℕ} (x y : Fin n → Bool) :
    xorBoolVec (xorBoolVec x y) y = x := by
  ext i; simp only [xorBoolVec_apply]; cases x i <;> cases y i <;> rfl
@[simp] theorem xorBoolVec_cancel_left {n : ℕ} (x y : Fin n → Bool) :
    xorBoolVec x (xorBoolVec x y) = y := by
  ext i; simp only [xorBoolVec_apply]; cases x i <;> cases y i <;> rfl

private lemma xorBoolVec_eq_iff_left {n : ℕ} {x y z : Fin n → Bool} :
    xorBoolVec x y = z ↔ x = xorBoolVec z y :=
  ⟨fun h ↦ by rw [← h, xorBoolVec_cancel_right], fun h ↦ by rw [h, xorBoolVec_cancel_right]⟩
private lemma xorBoolVec_eq_iff_right {n : ℕ} {x y z : Fin n → Bool} :
    xorBoolVec x y = z ↔ y = xorBoolVec x z :=
  ⟨fun h ↦ by rw [← h, xorBoolVec_cancel_left], fun h ↦ by rw [h, xorBoolVec_cancel_left]⟩

/-- Masked weight vector retaining `w i` on coordinates with `z i = val` and setting others to
`0`. -/
def maskWeight {n : ℕ} (w : Fin n → ℝ) (z : Fin n → Bool) (val : Bool) : Fin n → ℝ :=
  fun i ↦ if z i = val then w i else 0
lemma maskWeight_def {n : ℕ} (w : Fin n → ℝ) (z : Fin n → Bool) (val : Bool) :
    maskWeight w z val = fun i ↦ if z i = val then w i else 0 := rfl
@[simp, grind =] lemma maskWeight_apply {n : ℕ} (w : Fin n → ℝ) (z : Fin n → Bool) (val : Bool)
    (i : Fin n) : maskWeight w z val i = if z i = val then w i else 0 := rfl

/-- Decomposition of `boolCubeSubsetSum w x` into complementary `false`- and `true`-masked partial
sums along any mask `z : Fin n → Bool`. -/
theorem boolCubeSubsetSum_eq_add_maskWeight {n : ℕ} (w : Fin n → ℝ) (z x : Fin n → Bool) :
    boolCubeSubsetSum w x =
      boolCubeSubsetSum (maskWeight w z false) x + boolCubeSubsetSum (maskWeight w z true) x := by
  simp only [boolCubeSubsetSum_apply, maskWeight_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; cases z i <;> cases x i <;> simp

private lemma boolCubeSubsetSum_xorBoolVec {n : ℕ} (w : Fin n → ℝ) (y z : Fin n → Bool) :
    boolCubeSubsetSum w (xorBoolVec y z) =
      (∑ i ∈ Finset.univ.filter (fun i ↦ z i = true), w i) - boolCubeSubsetSum w y +
        2 * boolCubeSubsetSum (maskWeight w z false) y := by
  rw [Finset.sum_filter, boolCubeSubsetSum_apply, boolCubeSubsetSum_apply,
    boolCubeSubsetSum_apply, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [xorBoolVec_apply, maskWeight_apply]
  rcases Bool.dichotomy (z i) with hz | hz <;>
    rcases Bool.dichotomy (y i) with hy | hy <;> simp [hz, hy]; ring

/-- Conditional point mass function $f_w(t \mid z) = \mathbb{P}(S_w = t \mid Z = z)$ under
$Z = X \oplus Y$. -/
def condSubsetSumPMF {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (w : Fin n → ℝ) (X Y : Ω → Fin n → Bool) (z : Fin n → Bool) (t : ℝ) : ℝ :=
  (P[|{ω | xorBoolVec (X ω) (Y ω) = z}]).real {ω | boolCubeSubsetSum w (X ω) = t}
lemma condSubsetSumPMF_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (w : Fin n → ℝ) (X Y : Ω → Fin n → Bool) (z : Fin n → Bool) (t : ℝ) :
    condSubsetSumPMF P w X Y z t =
      (P[|{ω | xorBoolVec (X ω) (Y ω) = z}]).real {ω | boolCubeSubsetSum w (X ω) = t} := rfl

/-- Normalized conditional likelihood ratio $\phi(t \mid z) = f_w(t \mid z) / f_w(t)$. -/
def subsetSumLikelihood {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (w : Fin n → ℝ) (X Y : Ω → Fin n → Bool) (z : Fin n → Bool) (t : ℝ) : ℝ :=
  condSubsetSumPMF P w X Y z t / subsetSumPMFApply w t
lemma subsetSumLikelihood_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (w : Fin n → ℝ) (X Y : Ω → Fin n → Bool) (z : Fin n → Bool) (t : ℝ) :
    subsetSumLikelihood P w X Y z t = condSubsetSumPMF P w X Y z t / subsetSumPMFApply w t := rfl

private lemma measure_inter_preimage_finset {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] (P : Measure Ω)
    {f : Ω → α} (hf : Measurable f) (S : Finset α) {E : Set Ω} (hE : MeasurableSet E) :
    P (E ∩ f ⁻¹' (S : Set α)) = ∑ a ∈ S, P (E ∩ {ω | f ω = a}) := by
  have hpart : E ∩ f ⁻¹' (S : Set α) = ⋃ a ∈ S, (E ∩ {ω | f ω = a}) := by ext ω; simp
  have hdisj : Set.PairwiseDisjoint (S : Set α) (fun a ↦ E ∩ {ω | f ω = a}) :=
    fun a₁ _ a₂ _ hne ↦ Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (Eq.trans (Eq.symm h₁.2) h₂.2)
  rw [hpart, measure_biUnion_finset hdisj fun a _ ↦ hE.inter (hf (MeasurableSet.singleton a))]

private lemma measure_preimage_finset {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] (P : Measure Ω)
    {f : Ω → α} (hf : Measurable f) (S : Finset α) :
    P (f ⁻¹' (S : Set α)) = ∑ a ∈ S, P {ω | f ω = a} := by
  simpa using measure_inter_preimage_finset P hf S MeasurableSet.univ

private lemma sum_measure_fiber_eq_one {Ω α : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → α} (hf : Measurable f) :
    ∑ a : α, P {ω | f ω = a} = 1 := by
  rw [← measure_preimage_finset P hf (Finset.univ : Finset α), Finset.coe_univ,
    Set.preimage_univ, measure_univ]

private lemma indepFun_of_finite_singleton {Ω α β : Type*} [MeasurableSpace Ω]
    [Finite α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Finite β] [MeasurableSpace β] [DiscreteMeasurableSpace β]
    {P : Measure Ω} {f : Ω → α} {g : Ω → β} (hf : Measurable f) (hg : Measurable g)
    (hpoint : ∀ a b, P {ω | f ω = a ∧ g ω = b} = P {ω | f ω = a} * P {ω | g ω = b}) :
    IndepFun f g P := by
  classical
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s t _ _
  let S : Finset α := s.toFinite.toFinset; let T : Finset β := t.toFinite.toFinset
  have hs : s = (S : Set α) := by ext a; simp [S]
  have ht : t = (T : Set β) := by ext b; simp [T]
  have hst : f ⁻¹' s ∩ g ⁻¹' t = (fun ω ↦ (f ω, g ω)) ⁻¹' ((S ×ˢ T : Finset (α × β)) : Set _) := by
    ext ω; simp [S, T]
  rw [hst, hs, ht, measure_preimage_finset P (hf.prodMk hg) (S ×ˢ T),
    measure_preimage_finset P hf S, measure_preimage_finset P hg T, Finset.sum_product,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  simpa [Prod.ext_iff] using hpoint a b

private lemma indepFun_of_const_joint {Ω α β : Type*} [MeasurableSpace Ω]
    [Finite α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Finite β] [MeasurableSpace β] [DiscreteMeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → α} {g : Ω → β}
    (hf : Measurable f) (hg : Measurable g) {c : ℝ≥0∞}
    (hjoint : ∀ a b, P {ω | f ω = a ∧ g ω = b} = c) : IndepFun f g P := by
  let _ := Fintype.ofFinite α; let _ := Fintype.ofFinite β
  have hm₀ : ∀ a : α, P {ω | f ω = a} = (Fintype.card β : ℝ≥0∞) * c := fun a ↦ by
    have h := measure_inter_preimage_finset P hg (Finset.univ : Finset β)
      (hf (MeasurableSet.singleton a))
    rw [Finset.coe_univ, Set.preimage_univ, Set.inter_univ] at h
    refine h.trans ?_
    simp_rw [show ∀ b, f ⁻¹' {a} ∩ {ω | g ω = b} = {ω | f ω = a ∧ g ω = b} from fun _ ↦ rfl,
      hjoint a, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hm₁ : ∀ b : β, P {ω | g ω = b} = (Fintype.card α : ℝ≥0∞) * c := fun b ↦ by
    have h := measure_inter_preimage_finset P hf (Finset.univ : Finset α)
      (hg (MeasurableSet.singleton b))
    rw [Finset.coe_univ, Set.preimage_univ, Set.inter_univ] at h
    refine h.trans ?_
    simp_rw [show ∀ a, g ⁻¹' {b} ∩ {ω | f ω = a} = {ω | f ω = a ∧ g ω = b}
      by intro a; ext ω; exact and_comm,
      hjoint _ b, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have htot : (Fintype.card α : ℝ≥0∞) * ((Fintype.card β : ℝ≥0∞) * c) = 1 := by
    have h := sum_measure_fiber_eq_one (P := P) hf
    simp_rw [hm₀, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h; exact h
  refine indepFun_of_finite_singleton hf hg fun a b ↦ ?_
  rw [hjoint a b, hm₀ a, hm₁ b]
  calc c = 1 * c := (one_mul c).symm
    _ = ((Fintype.card α : ℝ≥0∞) * ((Fintype.card β : ℝ≥0∞) * c)) * c := by rw [htot]
    _ = ((Fintype.card β : ℝ≥0∞) * c) * ((Fintype.card α : ℝ≥0∞) * c) := by ring

/-- If $X$ is uniformly distributed on $\{0, 1\}^n$ and independent of a measurable Boolean random
vector $Y$, then $Z = X \oplus Y$ is uniformly distributed on $\{0, 1\}^n$ and independent of
$Y$. -/
theorem largestFiberCoupling_uniform_and_indep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {X Y : Ω → Fin n → Bool}
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hX_unif : ∀ x, P {ω | X ω = x} = (2 ^ n : ℝ≥0∞)⁻¹) (hXY_indep : IndepFun X Y P) :
    (∀ z, P {ω | xorBoolVec (X ω) (Y ω) = z} = (2 ^ n : ℝ≥0∞)⁻¹) ∧
      IndepFun (fun ω ↦ xorBoolVec (X ω) (Y ω)) Y P := by
  let Z : Ω → Fin n → Bool := fun ω ↦ xorBoolVec (X ω) (Y ω)
  have hZ_meas : Measurable Z :=
    (Measurable.of_discrete : Measurable fun p : (Fin n → Bool) × (Fin n → Bool) ↦
      xorBoolVec p.1 p.2).comp (hX_meas.prodMk hY_meas)
  have hZY_joint : ∀ z y : Fin n → Bool,
      P ({ω | Z ω = z} ∩ {ω | Y ω = y}) = (2 ^ n : ℝ≥0∞)⁻¹ * P {ω | Y ω = y} := fun z y ↦ by
    have hset : {ω | Z ω = z} ∩ {ω | Y ω = y} = X ⁻¹' {xorBoolVec z y} ∩ Y ⁻¹' {y} := by
      ext ω
      simp only [Z, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨hz, hy⟩ ↦ ⟨xorBoolVec_eq_iff_left.mp (hy ▸ hz), hy⟩,
        fun ⟨hx, hy⟩ ↦ ⟨by rw [hx, hy, xorBoolVec_cancel_right], hy⟩⟩
    rw [hset, hXY_indep.measure_inter_preimage_eq_mul _ _ .of_discrete .of_discrete]
    exact congrArg₂ (· * ·) (hX_unif (xorBoolVec z y)) rfl
  have hZ_unif : ∀ z : Fin n → Bool, P {ω | Z ω = z} = (2 ^ n : ℝ≥0∞)⁻¹ := fun z ↦ by
    have h := measure_inter_preimage_finset P hY_meas (Finset.univ : Finset (Fin n → Bool))
      (hZ_meas (MeasurableSet.singleton z))
    rw [Finset.coe_univ, Set.preimage_univ, Set.inter_univ] at h
    refine h.trans ?_
    simp_rw [show ∀ y, Z ⁻¹' {z} ∩ {ω | Y ω = y} = {ω | Z ω = z} ∩ {ω | Y ω = y} from fun _ ↦ rfl,
      hZY_joint z]
    rw [← Finset.mul_sum, sum_measure_fiber_eq_one hY_meas, mul_one]
  refine ⟨hZ_unif, indepFun_of_finite_singleton hZ_meas hY_meas fun z y ↦ ?_⟩
  change P ({ω | Z ω = z} ∩ {ω | Y ω = y}) = P {ω | Z ω = z} * P {ω | Y ω = y}
  rw [hZY_joint, hZ_unif]

private lemma condSubsetSumPMF_eq_sum_fiber {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {w : Fin n → ℝ}
    {X Y : Ω → Fin n → Bool} (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hX_unif : ∀ x, P {ω | X ω = x} = (2 ^ n : ℝ≥0∞)⁻¹)
    (hXY_indep : IndepFun X Y P) (z : Fin n → Bool) (t : ℝ) :
    condSubsetSumPMF P w X Y z t =
      ∑ x ∈ largestFiber w t, (P {ω | Y ω = xorBoolVec x z}).toReal := by
  let Z : Ω → Fin n → Bool := fun ω ↦ xorBoolVec (X ω) (Y ω)
  have hZ_meas : Measurable Z :=
    (Measurable.of_discrete : Measurable fun p : (Fin n → Bool) × (Fin n → Bool) ↦
      xorBoolVec p.1 p.2).comp (hX_meas.prodMk hY_meas)
  have hZ_set_meas : MeasurableSet {ω | Z ω = z} := hZ_meas (MeasurableSet.singleton z)
  have hZ_unif := (largestFiberCoupling_uniform_and_indep hX_meas hY_meas hX_unif hXY_indep).1 z
  have hev : {ω | boolCubeSubsetSum w (X ω) = t} = X ⁻¹' (largestFiber w t : Set (Fin n → Bool)) :=
    by ext ω; simp
  have hcond_enn : P[|{ω | Z ω = z}] {ω | boolCubeSubsetSum w (X ω) = t} =
      ∑ x ∈ largestFiber w t, P {ω | Y ω = xorBoolVec x z} := by
    rw [cond_apply hZ_set_meas, hZ_unif, hev,
      measure_inter_preimage_finset P hX_meas (largestFiber w t) hZ_set_meas]
    have hterm : ∀ x : Fin n → Bool,
        P ({ω | Z ω = z} ∩ {ω | X ω = x}) = (2 ^ n : ℝ≥0∞)⁻¹ * P {ω | Y ω = xorBoolVec x z} :=
      fun x ↦ by
        have hset : {ω | Z ω = z} ∩ {ω | X ω = x} = X ⁻¹' {x} ∩ Y ⁻¹' {xorBoolVec x z} := by
          ext ω; simp only [Z, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
            Set.mem_ofPred_eq]
          exact ⟨fun ⟨hz, hx⟩ ↦ ⟨hx, xorBoolVec_eq_iff_right.mp (hx ▸ hz)⟩,
            fun ⟨hx, hy⟩ ↦ ⟨by rw [hx, hy, xorBoolVec_cancel_left], hx⟩⟩
        rw [hset, hXY_indep.measure_inter_preimage_eq_mul _ _ .of_discrete .of_discrete]
        exact congrArg₂ (· * ·) (hX_unif x) rfl
    simp_rw [hterm, ← Finset.mul_sum, ← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))
        (ENNReal.inv_ne_top.mpr (pow_ne_zero n two_ne_zero)), one_mul]
  rw [condSubsetSumPMF_def, measureReal_def, hcond_enn,
    ENNReal.toReal_sum fun x _ ↦ measure_ne_top P _]

/-- Pointwise upper bound $0 \le \phi(t \mid z) \le 1 / \rho(w)$ and normalization
$2^{-n} \sum_z \phi(t \mid z) = 1$ for the conditional likelihood ratio whenever $f_w(t) > 0$. -/
theorem largestFiberCoupling_likelihood_bounds {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {w : Fin n → ℝ} {τ : ℝ}
    (hτ : subsetSumPMFApply w τ = maxPointProb w)
    {X Y : Ω → Fin n → Bool} (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hX_unif : ∀ x, P {ω | X ω = x} = (2 ^ n : ℝ≥0∞)⁻¹)
    (hY_unif : ∀ y, P {ω | Y ω = y} =
      if y ∈ largestFiber w τ then ((largestFiber w τ).card : ℝ≥0∞)⁻¹ else 0)
    (hXY_indep : IndepFun X Y P) {t : ℝ} (ht : 0 < subsetSumPMFApply w t) :
    (∀ z : Fin n → Bool,
        0 ≤ subsetSumLikelihood P w X Y z t ∧
          subsetSumLikelihood P w X Y z t ≤ 1 / maxPointProb w) ∧
      ((2 : ℝ) ^ n)⁻¹ * (∑ z : Fin n → Bool, subsetSumLikelihood P w X Y z t) = 1 := by
  have hB_pos : 0 < ((largestFiber w τ).card : ℝ) :=
    Nat.cast_pos.mpr (largestFiber_nonempty_of_eq_maxPointProb hτ).card_pos
  have hρ_pos : 0 < maxPointProb w := maxPointProb_pos w
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  refine ⟨fun z ↦ ⟨div_nonneg measureReal_nonneg ht.le, ?_⟩, ?_⟩
  · rw [subsetSumLikelihood_def, condSubsetSumPMF_eq_sum_fiber hX_meas hY_meas hX_unif hXY_indep]
    have hY_le : ∀ x ∈ largestFiber w t,
        (P {ω | Y ω = xorBoolVec x z}).toReal ≤ ((largestFiber w τ).card : ℝ)⁻¹ := fun x _ ↦ by
      rw [hY_unif]; split_ifs
      · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
      · rw [ENNReal.toReal_zero]; exact inv_nonneg.mpr hB_pos.le
    have hsum_le : ∑ x ∈ largestFiber w t, (P {ω | Y ω = xorBoolVec x z}).toReal ≤
        ((largestFiber w t).card : ℝ) * ((largestFiber w τ).card : ℝ)⁻¹ := by
      simpa [nsmul_eq_mul] using Finset.sum_le_sum hY_le
    rw [card_largestFiber_eq w t, card_largestFiber_eq w τ, hτ] at hsum_le
    rw [div_le_iff₀ ht]; refine hsum_le.trans_eq ?_; field_simp [hpow_pos.ne', hρ_pos.ne']
  · simp_rw [subsetSumLikelihood_def,
      condSubsetSumPMF_eq_sum_fiber hX_meas hY_meas hX_unif hXY_indep, ← Finset.sum_div]
    rw [Finset.sum_comm]
    have hinner : ∀ x : Fin n → Bool,
        ∑ z : Fin n → Bool, (P {ω | Y ω = xorBoolVec x z}).toReal = 1 := fun x ↦ by
      have hbij : ∑ z : Fin n → Bool, (P {ω | Y ω = xorBoolVec x z}).toReal =
          ∑ y : Fin n → Bool, (P {ω | Y ω = y}).toReal :=
        Fintype.sum_equiv (Equiv.mk (xorBoolVec x) (xorBoolVec x)
          (xorBoolVec_cancel_left x) (xorBoolVec_cancel_left x)) _ _ fun _ ↦ rfl
      rw [hbij, ← ENNReal.toReal_sum fun y _ ↦ measure_ne_top P _,
        sum_measure_fiber_eq_one hY_meas, ENNReal.toReal_one]
    simp_rw [hinner]; rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_largestFiber_eq w t]
    field_simp [hpow_pos.ne', ht.ne']

private lemma measure_boolCubeSubsetSum_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {X : Ω → Fin n → Bool} (hX_meas : Measurable X)
    (hX_unif : ∀ x, P {ω | X ω = x} = (2 ^ n : ℝ≥0∞)⁻¹) (v : Fin n → ℝ) (s : ℝ) :
    P {ω | boolCubeSubsetSum v (X ω) = s} = weightedBernoulliSumPMF v s := by
  have hev : {ω | boolCubeSubsetSum v (X ω) = s} = X ⁻¹' (largestFiber v s : Set (Fin n → Bool)) :=
    by ext ω; simp
  rw [hev, measure_preimage_finset P hX_meas (largestFiber v s)]
  simp_rw [hX_unif]
  rw [Finset.sum_const, nsmul_eq_mul, weightedBernoulliSumPMF_apply,
    show {x : Fin n → Bool | boolCubeSubsetSum v x = s} =
      (largestFiber v s : Set (Fin n → Bool)) by ext x; simp,
    uniformBoolCubeMeasure_finset, Fintype.card_fin, div_eq_mul_inv]

private lemma indepFun_maskWeight_partialSums {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {X : Ω → Fin n → Bool}
    (hX_meas : Measurable X) (hX_unif : ∀ x, P {ω | X ω = x} = (2 ^ n : ℝ≥0∞)⁻¹)
    (w : Fin n → ℝ) (z : Fin n → Bool) (val : Bool) :
    IndepFun (fun ω ↦ boolCubeSubsetSum (maskWeight w z val) (X ω))
      (fun ω ↦ boolCubeSubsetSum (maskWeight w z (!val)) (X ω)) P := by
  let I₀ := {i : Fin n // z i = val}; let I₁ := {i : Fin n // z i = !val}
  let π₀ : (Fin n → Bool) → (I₀ → Bool) := fun x i ↦ x i.1
  let π₁ : (Fin n → Bool) → (I₁ → Bool) := fun x i ↦ x i.1
  let glue : (I₀ → Bool) × (I₁ → Bool) → (Fin n → Bool) :=
    fun p i ↦ if h : z i = val then p.1 ⟨i, h⟩
      else p.2 ⟨i, by cases hz : z i <;> cases val <;> simp_all⟩
  have hind_proj : IndepFun (π₀ ∘ X) (π₁ ∘ X) P :=
    indepFun_of_const_joint ((Measurable.of_discrete : Measurable π₀).comp hX_meas)
      ((Measurable.of_discrete : Measurable π₁).comp hX_meas)
      (c := (2 ^ n : ℝ≥0∞)⁻¹) fun a b ↦ by
        have hset : {ω | (π₀ ∘ X) ω = a ∧ (π₁ ∘ X) ω = b} = {ω | X ω = glue (a, b)} := by
          ext ω; simp only [Function.comp_apply, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨ha, hb⟩; ext i; dsimp only [glue]
            split_ifs with h
            · exact congrFun ha ⟨i, h⟩
            · exact congrFun hb ⟨i, by cases hz : z i <;> cases val <;> simp_all⟩
          · rintro hx; rw [hx]
            exact ⟨funext fun ⟨i, hi⟩ ↦ by simp [π₀, glue, hi],
              funext fun ⟨i, hi⟩ ↦ by
                have hnv : ¬z i = val := by rw [hi]; simp
                simp [π₁, glue, hnv]⟩
        rw [hset, hX_unif]
  have hsub_eq : ∀ (v : Bool) (x : Fin n → Bool),
      (∑ i : {i : Fin n // z i = v}, if x i.1 then w i.1 else 0) =
        boolCubeSubsetSum (maskWeight w z v) x := fun v x ↦ by
    classical
    rw [boolCubeSubsetSum_apply]; simp_rw [maskWeight_apply]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ z i = v)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬z i = v),
        (if x i then if z i = v then w i else 0 else 0) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    rw [hzero, add_zero, ← Finset.sum_coe_sort (Finset.univ.filter fun i ↦ z i = v)]
    exact (Finset.sum_equiv (Equiv.subtypeEquivRight fun i ↦ by simp) (fun _ ↦ by simp)
      (fun j _ ↦ by simp [(Finset.mem_filter.mp j.2).2])).symm
  exact (hind_proj.comp
    (φ := fun a : I₀ → Bool ↦ ∑ i : I₀, if a i then w i.1 else 0)
    (ψ := fun b : I₁ → Bool ↦ ∑ i : I₁, if b i then w i.1 else 0)
    .of_discrete .of_discrete).congr
    (.of_forall fun ω ↦ hsub_eq val (X ω)) (.of_forall fun ω ↦ hsub_eq (!val) (X ω))

/-- For every mask $z \in \{0, 1\}^n$, the partial sums $U_z = \sum_{z_i = 0} w_i X_i$ and
$V_z = \sum_{z_i = 1} w_i X_i$ are independent with $U_z + V_z = S_w$, and the conditional law of
$S_w$ given $Z = z$ equals the pushforward of the conditional law of $U_z$ given $U_z + V_z = \tau$
under $u \mapsto c_z - \tau + 2 u$, where $c_z = \sum_{z_i = 1} w_i$. -/
theorem largestFiberCoupling_partialSums_and_pushforward {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {w : Fin n → ℝ} {τ : ℝ}
    (hτ : subsetSumPMFApply w τ = maxPointProb w)
    {X Y : Ω → Fin n → Bool} (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hX_unif : ∀ x, P {ω | X ω = x} = (2 ^ n : ℝ≥0∞)⁻¹)
    (hY_unif : ∀ y, P {ω | Y ω = y} =
      if y ∈ largestFiber w τ then ((largestFiber w τ).card : ℝ≥0∞)⁻¹ else 0)
    (hXY_indep : IndepFun X Y P) (z : Fin n → Bool) :
    let U_z : Ω → ℝ := fun ω ↦ boolCubeSubsetSum (maskWeight w z false) (X ω)
    let V_z : Ω → ℝ := fun ω ↦ boolCubeSubsetSum (maskWeight w z true) (X ω)
    let c_z : ℝ := ∑ i ∈ Finset.univ.filter (fun i ↦ z i = true), w i
    IndepFun U_z V_z P ∧
      (∀ ω, U_z ω + V_z ω = boolCubeSubsetSum w (X ω)) ∧
      ((P[|{ω | xorBoolVec (X ω) (Y ω) = z}]).map (fun ω ↦ boolCubeSubsetSum w (X ω)) =
        (((P[|{ω | U_z ω + V_z ω = τ}]).map U_z).map (fun u ↦ c_z - τ + 2 * u)) ∧
      ∀ t : ℝ, condSubsetSumPMF P w X Y z t =
        (P[|{ω | U_z ω + V_z ω = τ}]).real {ω | c_z - τ + 2 * U_z ω = t}) := by
  intro U_z V_z c_z
  have hadd : ∀ ω, U_z ω + V_z ω = boolCubeSubsetSum w (X ω) := fun ω ↦
    (boolCubeSubsetSum_eq_add_maskWeight w z (X ω)).symm
  refine ⟨indepFun_maskWeight_partialSums hX_meas hX_unif w z false, hadd, ?_⟩
  let Z : Ω → Fin n → Bool := fun ω ↦ xorBoolVec (X ω) (Y ω)
  have hZ_meas : Measurable Z :=
    (Measurable.of_discrete : Measurable fun p : (Fin n → Bool) × (Fin n → Bool) ↦
      xorBoolVec p.1 p.2).comp (hX_meas.prodMk hY_meas)
  have hZ_set_meas : MeasurableSet {ω | Z ω = z} := hZ_meas (MeasurableSet.singleton z)
  obtain ⟨hZ_unif, hZY_indep⟩ :=
    largestFiberCoupling_uniform_and_indep hX_meas hY_meas hX_unif hXY_indep
  have hB_ne : (largestFiber w τ).Nonempty := largestFiber_nonempty_of_eq_maxPointProb hτ
  let ν : Measure (Fin n → Bool) := Measure.uniformOfFinset (largestFiber w τ)
  have hcondY_eq : (P[|{ω | Z ω = z}]).map Y = ν := by
    ext s _
    let S : Finset (Fin n → Bool) := s.toFinite.toFinset
    have hs_eq : s = (S : Set (Fin n → Bool)) := by ext y; simp [S]
    have hνS : ν (S : Set (Fin n → Bool)) = ∑ y ∈ S, ν {y} :=
      measure_preimage_finset ν measurable_id S
    have hinter_eq : {ω | Z ω = z} ∩ Y ⁻¹' s = Z ⁻¹' {z} ∩ Y ⁻¹' s := rfl
    rw [Measure.map_apply hY_meas .of_discrete, cond_apply hZ_set_meas, hinter_eq,
      hZY_indep.measure_inter_preimage_eq_mul _ _ .of_discrete .of_discrete,
      show P (Z ⁻¹' {z}) = P {ω | Z ω = z} from rfl, hZ_unif z, ← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))
        (ENNReal.inv_ne_top.mpr (pow_ne_zero n two_ne_zero)),
      one_mul, hs_eq, measure_preimage_finset P hY_meas S, hνS]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hY_unif y, Measure.uniformOfFinset_apply_singleton]
    by_cases hy : y ∈ largestFiber w τ <;> simp [hy]
  have hcondX_eq : (P[|{ω | U_z ω + V_z ω = τ}]).map X = ν := by
    have hev : {ω | U_z ω + V_z ω = τ} = X ⁻¹' (largestFiber w τ : Set (Fin n → Bool)) := by
      ext ω; simp [hadd]
    have hpev : P (X ⁻¹' (largestFiber w τ : Set (Fin n → Bool))) =
        ((largestFiber w τ).card : ℝ≥0∞) * (2 ^ n : ℝ≥0∞)⁻¹ := by
      rw [measure_preimage_finset P hX_meas (largestFiber w τ)]
      simp_rw [hX_unif]; rw [Finset.sum_const, nsmul_eq_mul]
    ext s _
    let S : Finset (Fin n → Bool) := s.toFinite.toFinset
    have hs_eq : s = (S : Set (Fin n → Bool)) := by ext y; simp [S]
    have hνS : ν (S : Set (Fin n → Bool)) = ∑ y ∈ S, ν {y} :=
      measure_preimage_finset ν measurable_id S
    rw [hev, Measure.map_apply hX_meas .of_discrete, hs_eq,
      cond_apply (hX_meas .of_discrete), hpev,
      measure_inter_preimage_finset P hX_meas S (hX_meas .of_discrete),
      Finset.mul_sum, hνS]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Measure.uniformOfFinset_apply_singleton]
    by_cases hy : y ∈ largestFiber w τ
    · have hinter : X ⁻¹' (largestFiber w τ : Set (Fin n → Bool)) ∩ {ω | X ω = y} =
          {ω | X ω = y} := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Finset.mem_coe, mem_largestFiber_iff,
          Set.mem_ofPred_eq, and_iff_right_iff_imp]
        rintro rfl; exact mem_largestFiber_iff.mp hy
      simp only [hy, ↓reduceIte]
      rw [hinter, hX_unif y,
        ENNReal.mul_inv (.inl (Nat.cast_ne_zero.mpr hB_ne.card_pos.ne'))
          (.inl (ENNReal.natCast_ne_top _)),
        mul_assoc, ENNReal.inv_mul_cancel
          (ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))
          (ENNReal.inv_ne_top.mpr (pow_ne_zero n two_ne_zero)), mul_one]
    · have hinter : X ⁻¹' (largestFiber w τ : Set (Fin n → Bool)) ∩ {ω | X ω = y} = ∅ := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Finset.mem_coe, mem_largestFiber_iff,
          Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq]
        rintro ⟨hsum, rfl⟩; exact hy (mem_largestFiber_iff.mpr hsum)
      simp only [hy, ↓reduceIte, hinter, measure_empty, mul_zero]
  have hlhs : (P[|{ω | Z ω = z}]).map (fun ω ↦ boolCubeSubsetSum w (X ω)) =
      ν.map (fun y ↦ boolCubeSubsetSum w (xorBoolVec y z)) := by
    have hae : (fun ω ↦ boolCubeSubsetSum w (X ω)) =ᵐ[P[|{ω | Z ω = z}]]
        (fun ω ↦ boolCubeSubsetSum w (xorBoolVec (Y ω) z)) := by
      filter_upwards [ae_cond_mem hZ_set_meas] with ω (hω : xorBoolVec (X ω) (Y ω) = z)
      rw [xorBoolVec_eq_iff_left.mp hω, xorBoolVec_comm]
    rw [Measure.map_congr hae, ← hcondY_eq,
      Measure.map_map (.of_discrete : Measurable fun y ↦ boolCubeSubsetSum w (xorBoolVec y z))
        hY_meas]; rfl
  have hU_meas : Measurable U_z :=
    (.of_discrete : Measurable (boolCubeSubsetSum (maskWeight w z false))).comp hX_meas
  have haff_meas : Measurable (fun u : ℝ ↦ c_z - τ + 2 * u) := by fun_prop
  have hrhs : (((P[|{ω | U_z ω + V_z ω = τ}]).map U_z).map (fun u ↦ c_z - τ + 2 * u)) =
      ν.map (fun y ↦ c_z - τ + 2 * boolCubeSubsetSum (maskWeight w z false) y) := by
    rw [Measure.map_map haff_meas hU_meas, ← hcondX_eq,
      Measure.map_map (.of_discrete : Measurable fun y : Fin n → Bool ↦
        c_z - τ + 2 * boolCubeSubsetSum (maskWeight w z false) y) hX_meas]
    rfl
  have hν_congr : (fun y : Fin n → Bool ↦ boolCubeSubsetSum w (xorBoolVec y z)) =ᵐ[ν]
      (fun y : Fin n → Bool ↦ c_z - τ + 2 * boolCubeSubsetSum (maskWeight w z false) y) := by
    have hsupp : ν {y : Fin n → Bool | y ∉ largestFiber w τ} = 0 := by
      rw [Measure.uniformOfFinset_apply]; simp
    filter_upwards [compl_mem_ae_iff.mpr hsupp] with y hy
    rw [boolCubeSubsetSum_xorBoolVec, mem_largestFiber_iff.mp (not_not.mp hy)]
  have hpush : (P[|{ω | Z ω = z}]).map (fun ω ↦ boolCubeSubsetSum w (X ω)) =
      (((P[|{ω | U_z ω + V_z ω = τ}]).map U_z).map (fun u ↦ c_z - τ + 2 * u)) := by
    rw [hlhs, hrhs, Measure.map_congr hν_congr]
  refine ⟨hpush, fun t ↦ ?_⟩
  have hS_meas : Measurable (fun ω ↦ boolCubeSubsetSum w (X ω)) :=
    (.of_discrete : Measurable (boolCubeSubsetSum w)).comp hX_meas
  have heval := congrArg (fun μ : Measure ℝ ↦ (μ {t}).toReal) hpush
  rw [Measure.map_apply hS_meas (MeasurableSet.singleton t),
    Measure.map_apply haff_meas (MeasurableSet.singleton t),
    Measure.map_apply hU_meas (haff_meas (MeasurableSet.singleton t))] at heval
  exact heval

end LargestFiberCoupling

section CanonicalCouplingAndMoments

/-- Canonical product measure on `(Fin n → Bool) × largestFiber w τ` coupling the uniform Boolean
cube with the uniform distribution on the fiber `largestFiber w τ`. -/
def canonicalCouplingMeasure {n : ℕ} (w : Fin n → ℝ) (τ : ℝ) :
    Measure ((Fin n → Bool) × largestFiber w τ) :=
  (uniformBoolCubeMeasure (Fin n)).prod
    (Measure.uniformOfFinset (Finset.univ : Finset (largestFiber w τ)))
lemma canonicalCouplingMeasure_def {n : ℕ} (w : Fin n → ℝ) (τ : ℝ) :
    canonicalCouplingMeasure w τ =
      (uniformBoolCubeMeasure (Fin n)).prod
        (Measure.uniformOfFinset (Finset.univ : Finset (largestFiber w τ))) := rfl

/-- Whenever $f_w(\tau) = \rho(w)$, `canonicalCouplingMeasure w τ` is a genuine probability
measure. -/
theorem isProbabilityMeasure_canonicalCouplingMeasure {n : ℕ} {w : Fin n → ℝ} {τ : ℝ}
    (hτ : subsetSumPMFApply w τ = maxPointProb w) :
    IsProbabilityMeasure (canonicalCouplingMeasure w τ) := by
  have _ : Nonempty (largestFiber w τ) := (largestFiber_nonempty_of_eq_maxPointProb hτ).to_subtype
  rw [canonicalCouplingMeasure_def]; infer_instance

/-- The canonical coordinate projections on `(Fin n → Bool) × largestFiber w τ` unconditionally
satisfy all hypotheses of the largest-fiber coupling whenever $f_w(\tau) = \rho(w)$. -/
theorem canonicalCoupling_satisfies_hypotheses {n : ℕ} {w : Fin n → ℝ} {τ : ℝ}
    (hτ : subsetSumPMFApply w τ = maxPointProb w) :
    let P := canonicalCouplingMeasure w τ
    let X : (Fin n → Bool) × largestFiber w τ → Fin n → Bool := Prod.fst
    let Y : (Fin n → Bool) × largestFiber w τ → Fin n → Bool := fun ω ↦ ω.2.1
    IsProbabilityMeasure P ∧ Measurable X ∧ Measurable Y ∧
      (∀ x, P {ω | X ω = x} = (2 ^ n : ℝ≥0∞)⁻¹) ∧
      (∀ y, P {ω | Y ω = y} =
        if y ∈ largestFiber w τ then ((largestFiber w τ).card : ℝ≥0∞)⁻¹ else 0) ∧
      IndepFun X Y P := by
  intro P X Y
  have _ : Nonempty (largestFiber w τ) := (largestFiber_nonempty_of_eq_maxPointProb hτ).to_subtype
  have hprob : IsProbabilityMeasure P := isProbabilityMeasure_canonicalCouplingMeasure hτ
  refine ⟨hprob, measurable_fst, measurable_subtype_coe.comp measurable_snd, ?_, ?_, ?_⟩
  · intro x
    have hset : {ω : (Fin n → Bool) × largestFiber w τ | X ω = x} = {x} ×ˢ Set.univ := by
      ext ⟨a, b⟩; simp [X]
    dsimp only [P]
    rw [hset, canonicalCouplingMeasure_def, Measure.prod_prod,
      uniformBoolCubeMeasure_singleton, Fintype.card_fin, measure_univ, mul_one]
  · intro y; by_cases hy : y ∈ largestFiber w τ
    · have hset : {ω : (Fin n → Bool) × largestFiber w τ | Y ω = y} =
          Set.univ ×ˢ ({⟨y, hy⟩} : Set (largestFiber w τ)) := by
        ext ⟨a, b⟩; simp [Y, Subtype.ext_iff]
      simp only [hy, ↓reduceIte]; dsimp only [P]
      rw [hset, canonicalCouplingMeasure_def, Measure.prod_prod, measure_univ, one_mul,
        Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_coe]
    · have hset : {ω : (Fin n → Bool) × largestFiber w τ | Y ω = y} = ∅ := by
        ext ⟨a, ⟨b, hb⟩⟩; simp only [Y, Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq]
        rintro rfl; exact hy hb
      simp only [hy, ↓reduceIte, hset, measure_empty]
  · dsimp only [P, X, Y]; rw [canonicalCouplingMeasure_def]
    exact indepFun_prod measurable_id measurable_subtype_coe

/-- Average conditional fractional-moment inequality: for $\gamma < 1$,
$\sum_{t \in \mathcal{R}(w)} f_w(t)^\gamma \le \rho(w)^{\gamma - 1} \cdot 2^{-n} \sum_z
\sum_{t \in \mathcal{R}(w)} f_w(t \mid z)^\gamma$. -/
theorem sum_subsetSumPMFApply_rpow_le_avg_cond {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {w : Fin n → ℝ} {τ : ℝ}
    (hτ : subsetSumPMFApply w τ = maxPointProb w)
    {X Y : Ω → Fin n → Bool} (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hX_unif : ∀ x, P {ω | X ω = x} = (2 ^ n : ℝ≥0∞)⁻¹)
    (hY_unif : ∀ y, P {ω | Y ω = y} =
      if y ∈ largestFiber w τ then ((largestFiber w τ).card : ℝ≥0∞)⁻¹ else 0)
    (hXY_indep : IndepFun X Y P) {γ : ℝ} (hγ1 : γ < 1) :
    ∑ t ∈ subsetSumRange w, subsetSumPMFApply w t ^ γ ≤
      maxPointProb w ^ (γ - 1) *
        (((2 : ℝ) ^ n)⁻¹ *
          ∑ z : Fin n → Bool, ∑ t ∈ subsetSumRange w, condSubsetSumPMF P w X Y z t ^ γ) := by
  have hρ_pos : 0 < maxPointProb w := maxPointProb_pos w
  have ht_bound : ∀ t ∈ subsetSumRange w,
      subsetSumPMFApply w t ^ γ ≤ maxPointProb w ^ (γ - 1) *
        (((2 : ℝ) ^ n)⁻¹ * ∑ z : Fin n → Bool, condSubsetSumPMF P w X Y z t ^ γ) := by
    intro t ht_mem
    have ht_pos : 0 < subsetSumPMFApply w t :=
      subsetSumPMFApply_pos_iff_mem_subsetSumRange.mpr ht_mem
    obtain ⟨hφ_bounds, hφ_avg⟩ :=
      largestFiberCoupling_likelihood_bounds hτ hX_meas hY_meas hX_unif hY_unif hXY_indep ht_pos
    have hpoint : ∀ z : Fin n → Bool,
        subsetSumPMFApply w t ^ γ * subsetSumLikelihood P w X Y z t * maxPointProb w ^ (1 - γ) ≤
          condSubsetSumPMF P w X Y z t ^ γ := fun z ↦ by
      obtain ⟨hφ_nn, hφ_le⟩ := hφ_bounds z
      have hfc : condSubsetSumPMF P w X Y z t =
          subsetSumPMFApply w t * subsetSumLikelihood P w X Y z t := by
        rw [subsetSumLikelihood_def, mul_div_cancel₀ _ ht_pos.ne']
      rcases eq_or_lt_of_le hφ_nn with hφ0 | hφ_pos
      · rw [← hφ0, mul_zero, zero_mul]; exact Real.rpow_nonneg measureReal_nonneg γ
      · have hprod_le : subsetSumLikelihood P w X Y z t * maxPointProb w ≤ 1 := by
          simpa using (le_div_iff₀ hρ_pos).mp hφ_le
        have hrpow_le : (subsetSumLikelihood P w X Y z t * maxPointProb w) ^ (1 - γ) ≤ 1 :=
          Real.rpow_le_one (mul_nonneg hφ_pos.le hρ_pos.le) hprod_le (sub_nonneg.mpr hγ1.le)
        have hsplit : subsetSumLikelihood P w X Y z t =
            subsetSumLikelihood P w X Y z t ^ γ * subsetSumLikelihood P w X Y z t ^ (1 - γ) := by
          rw [← Real.rpow_add hφ_pos, add_sub_cancel, Real.rpow_one]
        calc subsetSumPMFApply w t ^ γ * subsetSumLikelihood P w X Y z t * maxPointProb w ^ (1 - γ)
          _ = (subsetSumPMFApply w t ^ γ * subsetSumLikelihood P w X Y z t ^ γ) *
                (subsetSumLikelihood P w X Y z t ^ (1 - γ) * maxPointProb w ^ (1 - γ)) := by
              conv_lhs => rw [hsplit]
              ring
          _ = condSubsetSumPMF P w X Y z t ^ γ *
                (subsetSumLikelihood P w X Y z t * maxPointProb w) ^ (1 - γ) := by
              rw [hfc, Real.mul_rpow ht_pos.le hφ_pos.le, Real.mul_rpow hφ_pos.le hρ_pos.le]
          _ ≤ condSubsetSumPMF P w X Y z t ^ γ * 1 :=
              mul_le_mul_of_nonneg_left hrpow_le (Real.rpow_nonneg measureReal_nonneg γ)
          _ = condSubsetSumPMF P w X Y z t ^ γ := mul_one _
    have hsum_z := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) ↦ hpoint z
    have havg : subsetSumPMFApply w t ^ γ * maxPointProb w ^ (1 - γ) ≤
        ((2 : ℝ) ^ n)⁻¹ * ∑ z : Fin n → Bool, condSubsetSumPMF P w X Y z t ^ γ := by
      have hm := mul_le_mul_of_nonneg_left hsum_z (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 ^ n))
      have hlhs_eq : ((2 : ℝ) ^ n)⁻¹ * ∑ z : Fin n → Bool,
            subsetSumPMFApply w t ^ γ * subsetSumLikelihood P w X Y z t * maxPointProb w ^ (1 - γ) =
          subsetSumPMFApply w t ^ γ * maxPointProb w ^ (1 - γ) *
            (((2 : ℝ) ^ n)⁻¹ * ∑ z : Fin n → Bool, subsetSumLikelihood P w X Y z t) := by
        simp_rw [mul_right_comm (subsetSumPMFApply w t ^ γ), ← Finset.mul_sum]; ring
      rwa [hlhs_eq, hφ_avg, mul_one] at hm
    have hm2 := mul_le_mul_of_nonneg_left havg (Real.rpow_nonneg hρ_pos.le (γ - 1))
    rwa [← mul_assoc, mul_comm (maxPointProb w ^ (γ - 1)) (subsetSumPMFApply w t ^ γ),
      mul_assoc, ← Real.rpow_add hρ_pos, show γ - 1 + (1 - γ) = 0 by ring, Real.rpow_zero,
      mul_one] at hm2
  refine (Finset.sum_le_sum ht_bound).trans_eq ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]

/-- Conditional Cauchy–Schwarz fractional-moment bound: for every $z \in \{0, 1\}^n$ and
$\gamma > 0$, $\sum_{t \in \mathcal{R}(w)} f_w(t \mid z)^\gamma \le \rho(w)^{-\gamma}
(\sum_u f_{w_0}(u)^{2\gamma})^{1/2} (\sum_v f_{w_1}(v)^{2\gamma})^{1/2}$, where $w_0$ and $w_1$
are the `false`- and `true`-masked subvectors of $w$. -/
theorem sum_cond_rpow_le_cauchy_schwarz {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {w : Fin n → ℝ} {τ : ℝ}
    (hτ : subsetSumPMFApply w τ = maxPointProb w)
    {X Y : Ω → Fin n → Bool} (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hX_unif : ∀ x, P {ω | X ω = x} = (2 ^ n : ℝ≥0∞)⁻¹)
    (hY_unif : ∀ y, P {ω | Y ω = y} =
      if y ∈ largestFiber w τ then ((largestFiber w τ).card : ℝ≥0∞)⁻¹ else 0)
    (hXY_indep : IndepFun X Y P) (z : Fin n → Bool) {γ : ℝ} (hγ0 : 0 < γ) :
    ∑ t ∈ subsetSumRange w, condSubsetSumPMF P w X Y z t ^ γ ≤
      maxPointProb w ^ (-γ) *
        (∑ u ∈ subsetSumRange (maskWeight w z false),
          subsetSumPMFApply (maskWeight w z false) u ^ (2 * γ)) ^ ((1 : ℝ) / 2) *
        (∑ v ∈ subsetSumRange (maskWeight w z true),
          subsetSumPMFApply (maskWeight w z true) v ^ (2 * γ)) ^ ((1 : ℝ) / 2) := by
  classical
  let w₀ := maskWeight w z false; let w₁ := maskWeight w z true
  let U_z : Ω → ℝ := fun ω ↦ boolCubeSubsetSum w₀ (X ω)
  let V_z : Ω → ℝ := fun ω ↦ boolCubeSubsetSum w₁ (X ω)
  let c_z : ℝ := ∑ i ∈ Finset.univ.filter (fun i ↦ z i = true), w i
  obtain ⟨hUV_indep, hadd, _, hcond_pt⟩ :=
    largestFiberCoupling_partialSums_and_pushforward hτ hX_meas hY_meas hX_unif hY_unif hXY_indep z
  have hρ_pos : 0 < maxPointProb w := maxPointProb_pos w
  let g : ℝ → ℝ := fun u ↦ c_z - τ + 2 * u
  have hg_inj : Function.Injective g := fun u₁ u₂ h ↦ by dsimp [g] at h; linarith
  have hS_meas : Measurable (fun ω ↦ U_z ω + V_z ω) :=
    ((.of_discrete : Measurable (boolCubeSubsetSum w₀)).comp hX_meas).add
      ((.of_discrete : Measurable (boolCubeSubsetSum w₁)).comp hX_meas)
  have hS_set_meas : MeasurableSet {ω | U_z ω + V_z ω = τ} := hS_meas (MeasurableSet.singleton τ)
  have hprob_τ : (P {ω | U_z ω + V_z ω = τ}).toReal = maxPointProb w := by
    have hset_τ : {ω | U_z ω + V_z ω = τ} = {ω | boolCubeSubsetSum w (X ω) = τ} := by
      ext ω; exact Eq.to_iff (congrArg (· = τ) (hadd ω))
    rw [hset_τ, measure_boolCubeSubsetSum_eq hX_meas hX_unif w τ, ← subsetSumPMFApply_def, hτ]
  have hcond_u : ∀ u : ℝ,
      (P[|{ω | U_z ω + V_z ω = τ}]).real {ω | U_z ω = u} =
        subsetSumPMFApply w₀ u * subsetSumPMFApply w₁ (τ - u) / maxPointProb w := fun u ↦ by
    have hinter : {ω | U_z ω + V_z ω = τ} ∩ {ω | U_z ω = u} = U_z ⁻¹' {u} ∩ V_z ⁻¹' {τ - u} := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_ofPred_eq]
      exact ⟨fun ⟨hs, hu⟩ ↦ ⟨hu, by linarith⟩, fun ⟨hu, hv⟩ ↦ ⟨by linarith, hu⟩⟩
    rw [measureReal_def, cond_apply hS_set_meas, hinter,
      hUV_indep.measure_inter_preimage_eq_mul _ _
        (MeasurableSet.singleton u) (MeasurableSet.singleton (τ - u)),
      show U_z ⁻¹' {u} = {ω | boolCubeSubsetSum w₀ (X ω) = u} from rfl,
      show V_z ⁻¹' {τ - u} = {ω | boolCubeSubsetSum w₁ (X ω) = τ - u} from rfl,
      measure_boolCubeSubsetSum_eq hX_meas hX_unif w₀ u,
      measure_boolCubeSubsetSum_eq hX_meas hX_unif w₁ (τ - u),
      ENNReal.toReal_mul, ENNReal.toReal_inv, hprob_τ, ENNReal.toReal_mul,
      ← subsetSumPMFApply_def, ← subsetSumPMFApply_def, div_eq_inv_mul]
  have hreindex : ∑ t ∈ subsetSumRange w, condSubsetSumPMF P w X Y z t ^ γ =
      ∑ u ∈ subsetSumRange w₀, ((P[|{ω | U_z ω + V_z ω = τ}]).real {ω | U_z ω = u}) ^ γ := by
    let A := subsetSumRange w; let B := (subsetSumRange w₀).image g
    have hA : ∑ t ∈ A, condSubsetSumPMF P w X Y z t ^ γ =
        ∑ t ∈ A ∪ B, condSubsetSumPMF P w X Y z t ^ γ :=
      Finset.sum_subset Finset.subset_union_left fun t _ ht_not ↦ by
        have hemp : {ω | boolCubeSubsetSum w (X ω) = t} = ∅ := by
          ext ω; simp only [Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq]; intro hst
          exact ht_not (mem_subsetSumRange_iff.mpr ⟨X ω, hst⟩)
        rw [condSubsetSumPMF_def, hemp, measureReal_empty, Real.zero_rpow hγ0.ne']
    have hB : ∑ t ∈ B, condSubsetSumPMF P w X Y z t ^ γ =
        ∑ t ∈ A ∪ B, condSubsetSumPMF P w X Y z t ^ γ :=
      Finset.sum_subset Finset.subset_union_right fun t _ ht_not ↦ by
        rw [hcond_pt t]
        have hemp : {ω | c_z - τ + 2 * U_z ω = t} = ∅ := by
          ext ω; simp only [Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq]; intro hgt
          exact ht_not (Finset.mem_image.mpr ⟨U_z ω, mem_subsetSumRange_iff.mpr ⟨X ω, rfl⟩, hgt⟩)
        rw [hemp, measureReal_empty, Real.zero_rpow hγ0.ne']
    rw [hA, ← hB, Finset.sum_image fun _ _ _ _ h ↦ hg_inj h]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [hcond_pt (g u), show {ω | c_z - τ + 2 * U_z ω = g u} = {ω | U_z ω = u} by
      ext ω; simp [hg_inj.eq_iff, g]]
  rw [hreindex, Finset.sum_congr rfl (fun u _ ↦ by
    rw [hcond_u u, Real.div_rpow (mul_nonneg (subsetSumPMFApply_nonneg _ _)
      (subsetSumPMFApply_nonneg _ _)) hρ_pos.le,
      Real.mul_rpow (subsetSumPMFApply_nonneg _ _) (subsetSumPMFApply_nonneg _ _),
      div_eq_inv_mul, ← Real.rpow_neg hρ_pos.le]), ← Finset.mul_sum, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hρ_pos.le (-γ))
  let S₀ := ∑ u ∈ subsetSumRange w₀, subsetSumPMFApply w₀ u ^ (2 * γ)
  let S₁ := ∑ v ∈ subsetSumRange w₁, subsetSumPMFApply w₁ v ^ (2 * γ)
  have hS₀_nn : 0 ≤ S₀ :=
    Finset.sum_nonneg fun u _ ↦ Real.rpow_nonneg (subsetSumPMFApply_nonneg _ _) _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (subsetSumRange w₀)
    (fun u ↦ subsetSumPMFApply w₀ u ^ γ) (fun u ↦ subsetSumPMFApply w₁ (τ - u) ^ γ)
  have hsq₀ : ∑ u ∈ subsetSumRange w₀, (subsetSumPMFApply w₀ u ^ γ) ^ 2 = S₀ :=
    Finset.sum_congr rfl fun u _ ↦ by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (subsetSumPMFApply_nonneg _ _),
        Nat.cast_ofNat, mul_comm]
  have hsq₁ : ∑ u ∈ subsetSumRange w₀, (subsetSumPMFApply w₁ (τ - u) ^ γ) ^ 2 ≤ S₁ := by
    have heq2 : ∑ u ∈ subsetSumRange w₀, (subsetSumPMFApply w₁ (τ - u) ^ γ) ^ 2 =
        ∑ u ∈ subsetSumRange w₀, subsetSumPMFApply w₁ (τ - u) ^ (2 * γ) :=
      Finset.sum_congr rfl fun u _ ↦ by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (subsetSumPMFApply_nonneg _ _),
          Nat.cast_ofNat, mul_comm]
    rw [heq2, ← Finset.sum_filter_add_sum_filter_not (subsetSumRange w₀)
      (fun u ↦ τ - u ∈ subsetSumRange w₁)]
    have hzero : ∑ u ∈ (subsetSumRange w₀).filter (fun u ↦ ¬τ - u ∈ subsetSumRange w₁),
        subsetSumPMFApply w₁ (τ - u) ^ (2 * γ) = 0 :=
      Finset.sum_eq_zero fun u hu ↦ by
        rw [subsetSumPMFApply_eq_zero_of_notMem_subsetSumRange (Finset.mem_filter.mp hu).2,
          Real.zero_rpow (by positivity)]
    rw [hzero, add_zero]
    let sub_τ : ℝ → ℝ := fun u ↦ τ - u
    have hsub_inj : Function.Injective sub_τ := fun u₁ u₂ h ↦ by dsimp [sub_τ] at h; linarith
    rw [← Finset.sum_image (f := fun v ↦ subsetSumPMFApply w₁ v ^ (2 * γ))
      (g := sub_τ) (fun _ _ _ _ h ↦ hsub_inj h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun v hv ↦ by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
        exact (Finset.mem_filter.mp hu).2)
      (fun _ _ _ ↦ Real.rpow_nonneg (subsetSumPMFApply_nonneg _ _) _)
  have hprod_le : (∑ u ∈ subsetSumRange w₀,
      subsetSumPMFApply w₀ u ^ γ * subsetSumPMFApply w₁ (τ - u) ^ γ) ^ 2 ≤ S₀ * S₁ := by
    calc (∑ u ∈ subsetSumRange w₀,
          subsetSumPMFApply w₀ u ^ γ * subsetSumPMFApply w₁ (τ - u) ^ γ) ^ 2
      _ ≤ (∑ u ∈ subsetSumRange w₀, (subsetSumPMFApply w₀ u ^ γ) ^ 2) *
            ∑ u ∈ subsetSumRange w₀, (subsetSumPMFApply w₁ (τ - u) ^ γ) ^ 2 := hcs
      _ = S₀ * ∑ u ∈ subsetSumRange w₀, (subsetSumPMFApply w₁ (τ - u) ^ γ) ^ 2 := by rw [hsq₀]
      _ ≤ S₀ * S₁ := mul_le_mul_of_nonneg_left hsq₁ hS₀_nn
  have hsum_nn : 0 ≤ ∑ u ∈ subsetSumRange w₀,
      subsetSumPMFApply w₀ u ^ γ * subsetSumPMFApply w₁ (τ - u) ^ γ :=
    Finset.sum_nonneg fun u _ ↦ mul_nonneg (Real.rpow_nonneg (subsetSumPMFApply_nonneg _ _) _)
      (Real.rpow_nonneg (subsetSumPMFApply_nonneg _ _) _)
  calc ∑ u ∈ subsetSumRange w₀, subsetSumPMFApply w₀ u ^ γ * subsetSumPMFApply w₁ (τ - u) ^ γ
    _ = Real.sqrt ((∑ u ∈ subsetSumRange w₀,
          subsetSumPMFApply w₀ u ^ γ * subsetSumPMFApply w₁ (τ - u) ^ γ) ^ 2) :=
        (Real.sqrt_sq hsum_nn).symm
    _ ≤ Real.sqrt (S₀ * S₁) := Real.sqrt_le_sqrt hprod_le
    _ = S₀ ^ ((1 : ℝ) / 2) * S₁ ^ ((1 : ℝ) / 2) := by
        rw [Real.sqrt_mul hS₀_nn, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]

/-- Combined one-step moment doubling bound: for all $w \in \mathbb{R}^n$ and $0 < \gamma < 1$,
$\sum_{t \in \mathcal{R}(w)} f_w(t)^\gamma \le \rho(w)^{-1} \cdot 2^{-n} \sum_z
(\sum_u f_{w_0}(u)^{2\gamma})^{1/2} (\sum_v f_{w_1}(v)^{2\gamma})^{1/2}$. -/
theorem sum_subsetSumPMFApply_rpow_le_avg_maskWeight {n : ℕ} (w : Fin n → ℝ)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∑ t ∈ subsetSumRange w, subsetSumPMFApply w t ^ γ ≤
      maxPointProb w ^ (-1 : ℝ) *
        (((2 : ℝ) ^ n)⁻¹ *
          ∑ z : Fin n → Bool,
            (∑ u ∈ subsetSumRange (maskWeight w z false),
              subsetSumPMFApply (maskWeight w z false) u ^ (2 * γ)) ^ ((1 : ℝ) / 2) *
            (∑ v ∈ subsetSumRange (maskWeight w z true),
              subsetSumPMFApply (maskWeight w z true) v ^ (2 * γ)) ^ ((1 : ℝ) / 2)) := by
  obtain ⟨τ, _, hτ⟩ := exists_subsetSumPMFApply_eq_maxPointProb w
  obtain ⟨hprob, hX_meas, hY_meas, hX_unif, hY_unif, hXY_indep⟩ :=
    canonicalCoupling_satisfies_hypotheses hτ
  let P := canonicalCouplingMeasure w τ
  have h1 := @sum_subsetSumPMFApply_rpow_le_avg_cond _ _ P hprob n w τ hτ _ _
    hX_meas hY_meas hX_unif hY_unif hXY_indep γ hγ1
  have h2 : ∀ z ∈ (Finset.univ : Finset (Fin n → Bool)),
      ∑ t ∈ subsetSumRange w, condSubsetSumPMF P w Prod.fst (fun ω ↦ ω.2.1) z t ^ γ ≤
        maxPointProb w ^ (-γ) *
          ((∑ u ∈ subsetSumRange (maskWeight w z false),
            subsetSumPMFApply (maskWeight w z false) u ^ (2 * γ)) ^ ((1 : ℝ) / 2) *
          (∑ v ∈ subsetSumRange (maskWeight w z true),
            subsetSumPMFApply (maskWeight w z true) v ^ (2 * γ)) ^ ((1 : ℝ) / 2)) := fun z _ ↦ by
    simpa [mul_assoc] using @sum_cond_rpow_le_cauchy_schwarz _ _ P hprob n w τ hτ _ _
      hX_meas hY_meas hX_unif hY_unif hXY_indep z γ hγ0
  have hρ_pos : 0 < maxPointProb w := maxPointProb_pos w
  refine h1.trans ?_
  have hsum_le := Finset.sum_le_sum h2; rw [← Finset.mul_sum] at hsum_le
  have hm := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 ^ n)))
    (Real.rpow_nonneg hρ_pos.le (γ - 1))
  refine hm.trans_eq ?_
  have hexp : maxPointProb w ^ (γ - 1) * maxPointProb w ^ (-γ) = maxPointProb w ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hρ_pos, show γ - 1 + -γ = (-1 : ℝ) by ring]
  simp_rw [← mul_assoc]
  rw [mul_right_comm (maxPointProb w ^ (γ - 1)) (((2 : ℝ) ^ n)⁻¹) (maxPointProb w ^ (-γ)), hexp]

/-- Restricting $w$ to a masked subvector `maskWeight w z val` cannot decrease the largest point
probability: $\rho(w) \le \rho(\mathrm{maskWeight}\,w\,z\,\mathrm{val})$. -/
theorem maxPointProb_le_maskWeight {n : ℕ} (w : Fin n → ℝ) (z : Fin n → Bool) (val : Bool) :
    maxPointProb w ≤ maxPointProb (maskWeight w z val) := by
  classical
  obtain ⟨τ, _, hτ⟩ := exists_subsetSumPMFApply_eq_maxPointProb w
  let P := uniformBoolCubeMeasure (Fin n)
  let U : (Fin n → Bool) → ℝ := boolCubeSubsetSum (maskWeight w z val)
  let V : (Fin n → Bool) → ℝ := boolCubeSubsetSum (maskWeight w z (!val))
  have hX_unif : ∀ x : Fin n → Bool, P {ω | id ω = x} = (2 ^ n : ℝ≥0∞)⁻¹ := fun x ↦ by
    simp [P]
  have hind : IndepFun U V P := indepFun_maskWeight_partialSums measurable_id hX_unif w z val
  have hadd : ∀ x : Fin n → Bool, U x + V x = boolCubeSubsetSum w x := fun x ↦ by
    rw [boolCubeSubsetSum_eq_add_maskWeight w z x]; cases val <;> simp [U, V, add_comm]
  have hev : {x : Fin n → Bool | boolCubeSubsetSum w x = τ} =
      {x | U x + V x = τ} ∩ V ⁻¹' (subsetSumRange (maskWeight w z (!val)) : Set ℝ) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Finset.mem_coe, mem_subsetSumRange_iff,
      Set.mem_ofPred_eq]
    exact ⟨fun hx ↦ ⟨(hadd x).trans hx, x, rfl⟩, fun ⟨hx, _⟩ ↦ (hadd x).symm.trans hx⟩
  have hconv : subsetSumPMFApply w τ =
      ∑ v ∈ subsetSumRange (maskWeight w z (!val)),
        subsetSumPMFApply (maskWeight w z val) (τ - v) *
          subsetSumPMFApply (maskWeight w z (!val)) v := by
    rw [subsetSumPMFApply_def, weightedBernoulliSumPMF_apply, hev,
      measure_inter_preimage_finset (uniformBoolCubeMeasure (Fin n)) .of_discrete
        (subsetSumRange (maskWeight w z (!val))) .of_discrete]
    have hterm : ∀ v : ℝ, uniformBoolCubeMeasure (Fin n) ({x | U x + V x = τ} ∩ {x | V x = v}) =
        weightedBernoulliSumPMF (maskWeight w z val) (τ - v) *
          weightedBernoulliSumPMF (maskWeight w z (!val)) v := fun v ↦ by
      have hinter : {x | U x + V x = τ} ∩ {x | V x = v} = U ⁻¹' {τ - v} ∩ V ⁻¹' {v} := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_ofPred_eq]
        exact ⟨fun ⟨hs, hv⟩ ↦ ⟨by linarith, hv⟩, fun ⟨hu, hv⟩ ↦ ⟨by linarith, hv⟩⟩
      rw [hinter, hind.measure_inter_preimage_eq_mul _ _
        (MeasurableSet.singleton _) (MeasurableSet.singleton _),
        weightedBernoulliSumPMF_apply, weightedBernoulliSumPMF_apply]
      rfl
    simp_rw [hterm]
    rw [ENNReal.toReal_sum fun v _ ↦ ENNReal.mul_ne_top
      ((weightedBernoulliSumPMF _).apply_ne_top _) ((weightedBernoulliSumPMF _).apply_ne_top _)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [ENNReal.toReal_mul, ← subsetSumPMFApply_def, ← subsetSumPMFApply_def]
  rw [← hτ, hconv]
  refine (Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right
    (subsetSumPMFApply_le_maxPointProb (maskWeight w z val) (τ - v))
    (subsetSumPMFApply_nonneg _ _)).trans_eq ?_
  rw [← Finset.mul_sum, sum_subsetSumRange_subsetSumPMFApply, mul_one]

/-- Partial-sum min-entropy monotonicity: $H_\infty(S_{\mathrm{maskWeight}\,w\,z\,\mathrm{val}})
\le H_\infty(S_w)$ for every mask $z$ and bit value `val`. -/
theorem pmfRenyiEntropyReal_top_maskWeight_le {n : ℕ} (w : Fin n → ℝ)
    (z : Fin n → Bool) (val : Bool) :
    InformationTheory.pmfRenyiEntropyReal ∞
        (weightedBernoulliSumPMF (maskWeight w z val)) ≤
      InformationTheory.pmfRenyiEntropyReal ∞ (weightedBernoulliSumPMF w) := by
  rw [pmfRenyiEntropyReal_top_eq_neg_log_maxPointProb,
    pmfRenyiEntropyReal_top_eq_neg_log_maxPointProb, neg_le_neg_iff]
  exact Real.log_le_log (maxPointProb_pos w) (maxPointProb_le_maskWeight w z val)

end CanonicalCouplingAndMoments

section MinkowskiInjectivityAndWitness

private lemma inner_add_int {n : ℕ} (w : Fin n → ℝ) (a b : Fin n → ℤ) :
    (∑ i, w i * (((a + b) i : ℤ) : ℝ)) =
      (∑ i, w i * (a i : ℝ)) + ∑ i, w i * (b i : ℝ) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.add_apply, Int.cast_add]; ring

private lemma inner_mem_nsmul_eq {n : ℕ} {w : Fin n → ℝ} {τ : ℝ} {B : Finset (Fin n → ℤ)}
    (hB : ∀ b ∈ B, (∑ i, w i * (b i : ℝ)) = τ) :
    ∀ (k : ℕ) {b : Fin n → ℤ}, b ∈ k • B → (∑ i, w i * (b i : ℝ)) = (k : ℝ) * τ
  | 0, b, hb => by rw [zero_nsmul, Finset.mem_zero] at hb; subst hb; simp
  | k + 1, b, hb => by
    rw [succ_nsmul, Finset.mem_add] at hb
    obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := hb
    rw [inner_add_int, inner_mem_nsmul_eq hB k hb₁, hB b₂ hb₂]; push_cast; ring

/-- If `A ⊆ ℤ^n` has pairwise distinct real inner products with `w` and `B ⊆ ℤ^n` lies in a single
level set `{b | ⟨w, b⟩ = τ}`, then addition `(a, b) ↦ a + b` is injective on `A × (k • B)` for
every `k : ℕ`. -/
theorem injOn_add_nsmul_of_injOn_inner_of_mem_levelSet {n : ℕ} {w : Fin n → ℝ} {τ : ℝ}
    {A B : Finset (Fin n → ℤ)}
    (hA : (A : Set (Fin n → ℤ)).InjOn (fun a ↦ ∑ i, w i * (a i : ℝ)))
    (hB : ∀ b ∈ B, (∑ i, w i * (b i : ℝ)) = τ) (k : ℕ) :
    ((A : Set (Fin n → ℤ)) ×ˢ ((k • B : Finset (Fin n → ℤ)) : Set (Fin n → ℤ))).InjOn
      (fun p ↦ p.1 + p.2) := by
  rintro ⟨a₁, b₁⟩ ⟨ha₁, hb₁⟩ ⟨a₂, b₂⟩ ⟨ha₂, hb₂⟩ hadd
  have heq := congrArg (fun v : Fin n → ℤ ↦ ∑ i, w i * (v i : ℝ)) hadd
  dsimp only at heq
  rw [inner_add_int, inner_add_int, inner_mem_nsmul_eq hB k (Finset.mem_coe.mp hb₁),
    inner_mem_nsmul_eq hB k (Finset.mem_coe.mp hb₂)] at heq
  have ha_eq : a₁ = a₂ := hA ha₁ ha₂ (by linarith)
  subst ha_eq
  exact Prod.ext rfl (add_left_cancel hadd)

/-- Under the hypotheses of `injOn_add_nsmul_of_injOn_inner_of_mem_levelSet`, the Minkowski sum
`A + k • B` has cardinality `#A * #(k • B)`. -/
theorem card_add_nsmul_eq_mul_of_injOn_inner_of_mem_levelSet {n : ℕ} {w : Fin n → ℝ} {τ : ℝ}
    {A B : Finset (Fin n → ℤ)}
    (hA : (A : Set (Fin n → ℤ)).InjOn (fun a ↦ ∑ i, w i * (a i : ℝ)))
    (hB : ∀ b ∈ B, (∑ i, w i * (b i : ℝ)) = τ) (k : ℕ) :
    (A + k • B).card = A.card * (k • B).card :=
  Finset.card_add_iff.mpr (injOn_add_nsmul_of_injOn_inner_of_mem_levelSet hA hB k)

/-- Concrete non-degenerate intended-domain witness on `Fin 3` with weight vector `w = ![1, 1, 2]`:
its subset-sum range has `5` distinct values and its maximum point probability is `1 / 4`,
attained at `2`. -/
theorem fin3_subsetSum_witness :
    maxPointProb (![1, 1, 2] : Fin 3 → ℝ) = 1 / 4 ∧
      (subsetSumRange (![1, 1, 2] : Fin 3 → ℝ)).card = 5 ∧
      subsetSumPMFApply (![1, 1, 2] : Fin 3 → ℝ) 2 = 1 / 4 := by
  classical
  let w : Fin 3 → ℝ := ![1, 1, 2]
  let wZ : Fin 3 → ℤ := ![1, 1, 2]
  have hcast : ∀ x : Fin 3 → Bool,
      boolCubeSubsetSum w x = ((boolCubeSubsetSum wZ x : ℤ) : ℝ) := fun x ↦ by
    rw [boolCubeSubsetSum_apply, boolCubeSubsetSum_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> simp [w, wZ] <;> norm_num
  have hrange_eq : subsetSumRange w =
      (Finset.univ.image (boolCubeSubsetSum wZ)).image (Int.cast : ℤ → ℝ) := by
    ext t; simp only [mem_subsetSumRange_iff, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨boolCubeSubsetSum wZ x, ⟨x, rfl⟩, (hcast x).symm.trans hx⟩,
      fun ⟨k, ⟨x, hxk⟩, hkt⟩ ↦ ⟨x, (hcast x).trans (congrArg Int.cast hxk |>.trans hkt)⟩⟩
  have hcardZ : (Finset.univ.image (boolCubeSubsetSum wZ)).card = 5 := by decide
  have hcard5 : (subsetSumRange w).card = 5 := by
    rw [hrange_eq, Finset.card_image_of_injective _ Int.cast_injective, hcardZ]
  have hfibZ_le : ∀ k ∈ Finset.univ.image (boolCubeSubsetSum wZ),
      (Finset.univ.filter fun x : Fin 3 → Bool ↦ boolCubeSubsetSum wZ x = k).card ≤ 2 := by decide
  have hfib2Z :
      (Finset.univ.filter fun x : Fin 3 → Bool ↦ boolCubeSubsetSum wZ x = 2).card = 2 := by decide
  have hfib_eq : ∀ k : ℤ, largestFiber w (k : ℝ) =
      Finset.univ.filter fun x ↦ boolCubeSubsetSum wZ x = k := fun k ↦ by
    ext x
    rw [mem_largestFiber_iff, Finset.mem_filter, hcast x, Int.cast_inj]
    exact (and_iff_right (Finset.mem_univ x)).symm
  have hf2 : subsetSumPMFApply w 2 = 1 / 4 := by
    have hc := card_largestFiber_eq w ((2 : ℤ) : ℝ)
    rw [hfib_eq 2, hfib2Z] at hc; norm_num at hc ⊢; linarith
  have hmax : maxPointProb w = 1 / 4 := by
    refine le_antisymm (ciSup_le fun t ↦ ?_) (hf2 ▸ subsetSumPMFApply_le_maxPointProb w 2)
    by_cases ht : t ∈ subsetSumRange w
    · rw [hrange_eq] at ht; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht
      have hc : ((largestFiber w (k : ℝ)).card : ℝ) ≤ 2 := by
        rw [hfib_eq k]; exact_mod_cast hfibZ_le k hk
      rw [card_largestFiber_eq] at hc; linarith
    · rw [subsetSumPMFApply_eq_zero_of_notMem_subsetSumRange ht]; norm_num
  exact ⟨hmax, hcard5, hf2⟩

end MinkowskiInjectivityAndWitness

end ProbabilityTheory

end Papers.arxiv_2609_01529

end
