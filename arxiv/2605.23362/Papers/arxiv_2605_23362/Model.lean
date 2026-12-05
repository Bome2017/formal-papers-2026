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


public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Composition.CompProd
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Problem Setting, Adaptive Bandit Model, and Budget Efficiency

Core statistical interaction model and `(B, δ, ℓ_p)`-budget efficiency definitions for
`arXiv:2605.23362v1` (*Instance-Optimal Estimation with Multiple LLM Judges on a Budget*):

1. **Bounded and Gaussian score environments**: `IsBoundedScoreEnv` (`002ProblemSetting.tex`) and
   `gaussianScoreEnv` (`906Gaussian.tex`).
2. **Sequential adaptive bandit interaction model**: `QueryAct`, `Hist`, `pullCount`, `totalCost`,
   `obsKernel`, `SequentialAlgorithm`, `trajPrefixMeasure`, `trajMeasure`, and `runMeasure`.
3. **Budget efficiency**: `IsEnvBudgetEfficient`,
   `IsBoundedBudgetEfficient`, and `IsGaussianBudgetEfficient`.

## Source correspondence

- `002ProblemSetting.tex`: problem setting and `\label{def:budget-efficient}`
  (`IsBoundedScoreEnv`, `SequentialAlgorithm`, `IsEnvBudgetEfficient`,
  `IsBoundedBudgetEfficient`).
- `906Gaussian.tex`: `\label{assumption:gauss}` (`gaussianScoreEnv`,
  `IsGaussianBudgetEfficient`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_23362

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

/-! ### 1. Score observation environments -/

/-- A family of score distributions `ν k j` on `ℝ` is a valid bounded score environment with range
`[0, R]`, ground-truth mean vector `s`, and standard-deviation profile `σ` if every `ν k j` is a
Borel probability measure supported almost surely in `[0, R]` with mean `s k` and variance
`(σ k j) ^ 2`. -/
def IsBoundedScoreEnv {K J : ℕ} (R : ℝ) (s : Fin K → ℝ) (σ : Fin K → Fin J → ℝ)
    (ν : Fin K → Fin J → Measure ℝ) : Prop :=
  (∀ k j, IsProbabilityMeasure (ν k j)) ∧
    (∀ k j, ∀ᵐ x ∂(ν k j), x ∈ Icc 0 R) ∧
    (∀ k j, ∫ x, x ∂(ν k j) = s k) ∧
    (∀ k j, variance id (ν k j) = (σ k j) ^ 2)

lemma isBoundedScoreEnv_def {K J : ℕ} (R : ℝ) (s : Fin K → ℝ) (σ : Fin K → Fin J → ℝ)
    (ν : Fin K → Fin J → Measure ℝ) :
    IsBoundedScoreEnv R s σ ν =
      ((∀ k j, IsProbabilityMeasure (ν k j)) ∧
        (∀ k j, ∀ᵐ x ∂(ν k j), x ∈ Icc 0 R) ∧
        (∀ k j, ∫ x, x ∂(ν k j) = s k) ∧
        (∀ k j, variance id (ν k j) = (σ k j) ^ 2)) := by rfl

@[simp]
lemma isBoundedScoreEnv_iff {K J : ℕ} {R : ℝ} {s : Fin K → ℝ} {σ : Fin K → Fin J → ℝ}
    {ν : Fin K → Fin J → Measure ℝ} :
    IsBoundedScoreEnv R s σ ν ↔
      (∀ k j, IsProbabilityMeasure (ν k j)) ∧
        (∀ k j, ∀ᵐ x ∂(ν k j), x ∈ Icc 0 R) ∧
        (∀ k j, ∫ x, x ∂(ν k j) = s k) ∧
        (∀ k j, variance id (ν k j) = (σ k j) ^ 2) := by rfl

lemma IsBoundedScoreEnv.isProbabilityMeasure {K J : ℕ} {R : ℝ} {s : Fin K → ℝ}
    {σ : Fin K → Fin J → ℝ} {ν : Fin K → Fin J → Measure ℝ}
    (h : IsBoundedScoreEnv R s σ ν) (k : Fin K) (j : Fin J) :
    IsProbabilityMeasure (ν k j) := h.1 k j

lemma IsBoundedScoreEnv.ae_mem_Icc {K J : ℕ} {R : ℝ} {s : Fin K → ℝ}
    {σ : Fin K → Fin J → ℝ} {ν : Fin K → Fin J → Measure ℝ}
    (h : IsBoundedScoreEnv R s σ ν) (k : Fin K) (j : Fin J) :
    ∀ᵐ x ∂(ν k j), x ∈ Icc 0 R := h.2.1 k j

lemma IsBoundedScoreEnv.integral_eq {K J : ℕ} {R : ℝ} {s : Fin K → ℝ}
    {σ : Fin K → Fin J → ℝ} {ν : Fin K → Fin J → Measure ℝ}
    (h : IsBoundedScoreEnv R s σ ν) (k : Fin K) (j : Fin J) :
    ∫ x, x ∂(ν k j) = s k := h.2.2.1 k j

lemma IsBoundedScoreEnv.variance_eq {K J : ℕ} {R : ℝ} {s : Fin K → ℝ}
    {σ : Fin K → Fin J → ℝ} {ν : Fin K → Fin J → Measure ℝ}
    (h : IsBoundedScoreEnv R s σ ν) (k : Fin K) (j : Fin J) :
    variance id (ν k j) = (σ k j) ^ 2 := h.2.2.2 k j

/-- Gaussian score observation environment where querying pair `(k, j)` yields a sample from
`𝒩(s k, (σ k j)^2)`. -/
noncomputable def gaussianScoreEnv {K J : ℕ} (s : Fin K → ℝ) (σ : Fin K → Fin J → ℝ)
    (k : Fin K) (j : Fin J) : Measure ℝ :=
  gaussianReal (s k) ⟨(σ k j) ^ 2, sq_nonneg (σ k j)⟩

lemma gaussianScoreEnv_def {K J : ℕ} (s : Fin K → ℝ) (σ : Fin K → Fin J → ℝ) :
    gaussianScoreEnv s σ = fun k j ↦ gaussianReal (s k) ⟨(σ k j) ^ 2, sq_nonneg (σ k j)⟩ := by rfl

@[simp]
lemma gaussianScoreEnv_apply {K J : ℕ} (s : Fin K → ℝ) (σ : Fin K → Fin J → ℝ)
    (k : Fin K) (j : Fin J) :
    gaussianScoreEnv s σ k j = gaussianReal (s k) ⟨(σ k j) ^ 2, sq_nonneg (σ k j)⟩ := by rfl

/-- Every coordinate of `gaussianScoreEnv` is a Borel probability measure on `ℝ`. -/
instance instIsProbabilityMeasureGaussianScoreEnv {K J : ℕ} (s : Fin K → ℝ)
    (σ : Fin K → Fin J → ℝ) (k : Fin K) (j : Fin J) :
    IsProbabilityMeasure (gaussianScoreEnv s σ k j) where
  measure_univ := by
    rw [gaussianScoreEnv_apply]
    exact (instIsProbabilityMeasureGaussianReal (s k) ⟨(σ k j) ^ 2, sq_nonneg (σ k j)⟩).measure_univ

/-! ### 2. Sequential adaptive bandit interaction model -/

/-- Query action at a single round: `QueryAct.query k j` queries pair `(k, j)` while
`QueryAct.abstain` halts or abstains at zero cost. -/
inductive QueryAct (K J : ℕ) : Type
  | query (k : Fin K) (j : Fin J) : QueryAct K J
  | abstain : QueryAct K J
  deriving DecidableEq

/-- Discrete measurable space on `QueryAct K J`. -/
instance instMeasurableSpaceQueryAct (K J : ℕ) : MeasurableSpace (QueryAct K J) := ⊤

/-- Every subset of `QueryAct K J` is measurable. -/
instance instDiscreteMeasurableSpaceQueryAct (K J : ℕ) :
    DiscreteMeasurableSpace (QueryAct K J) := ⟨fun _ ↦ trivial⟩

/-- Finite-type equivalence between `QueryAct K J` and `Option (Fin K × Fin J)`. -/
def queryActEquivOption (K J : ℕ) : QueryAct K J ≃ Option (Fin K × Fin J) where
  toFun
    | .query k j => some (k, j)
    | .abstain => none
  invFun
    | some (k, j) => .query k j
    | none => .abstain
  left_inv a := by cases a <;> rfl
  right_inv o := by cases o <;> rfl

/-- `QueryAct K J` is finite. -/
instance instFintypeQueryAct (K J : ℕ) : Fintype (QueryAct K J) :=
  Fintype.ofEquiv (Option (Fin K × Fin J)) (queryActEquivOption K J).symm

/-- `QueryAct K J` is countable. -/
instance instCountableQueryAct (K J : ℕ) : Countable (QueryAct K J) :=
  Finite.to_countable

/-- Interaction history over `t` sequential rounds, recording the chosen action and observed score
at each step. -/
abbrev Hist (K J t : ℕ) : Type := Fin t → QueryAct K J × ℝ

/-- Number of times pair `(k, j)` is queried in history `h`. -/
def pullCount {K J t : ℕ} (h : Hist K J t) (k : Fin K) (j : Fin J) : ℕ :=
  (Finset.univ.filter fun i : Fin t ↦ (h i).1 = QueryAct.query k j).card

lemma pullCount_def {K J t : ℕ} (h : Hist K J t) (k : Fin K) (j : Fin J) :
    pullCount h k j = (Finset.univ.filter fun i : Fin t ↦ (h i).1 = QueryAct.query k j).card := by
  rfl

@[simp]
lemma pullCount_zero {K J : ℕ} (h : Hist K J 0) (k : Fin K) (j : Fin J) :
    pullCount h k j = 0 := by
  simp [pullCount]

/-- Append one `(action, score)` step to a length-`t` history. -/
def snocHist {K J t : ℕ} (p : Hist K J t × (QueryAct K J × ℝ)) : Hist K J (t + 1) :=
  @Fin.snoc t (fun _ ↦ QueryAct K J × ℝ) p.1 p.2

@[simp]
lemma snocHist_apply {K J t : ℕ} (p : Hist K J t × (QueryAct K J × ℝ)) :
    snocHist p = @Fin.snoc t (fun _ ↦ QueryAct K J × ℝ) p.1 p.2 := by rfl

lemma snocHist_def {K J t : ℕ} (h : Hist K J t) (step : QueryAct K J × ℝ) :
    snocHist (h, step) = @Fin.snoc t (fun _ ↦ QueryAct K J × ℝ) h step := by rfl

lemma snocHist_castSucc {K J t : ℕ} (h : Hist K J t) (step : QueryAct K J × ℝ) (i : Fin t) :
    snocHist (h, step) i.castSucc = h i := by
  simp [snocHist_apply]

lemma snocHist_last {K J t : ℕ} (h : Hist K J t) (step : QueryAct K J × ℝ) :
    snocHist (h, step) (Fin.last t) = step := by
  simp [snocHist_apply]

lemma pullCount_snocHist {K J t : ℕ} (h : Hist K J t) (step : QueryAct K J × ℝ)
    (k : Fin K) (j : Fin J) :
    pullCount (snocHist (h, step)) k j =
      pullCount h k j + if step.1 = QueryAct.query k j then 1 else 0 := by
  classical
  have hsum : pullCount (snocHist (h, step)) k j =
      ∑ i : Fin (t + 1), if (snocHist (h, step) i).1 = QueryAct.query k j then 1 else 0 := by
    simp [pullCount, Finset.sum_boole]
  have hsum' : pullCount h k j =
      ∑ i : Fin t, if (h i).1 = QueryAct.query k j then 1 else 0 := by
    simp [pullCount, Finset.sum_boole]
  rw [hsum, hsum', Fin.sum_univ_castSucc]
  simp [snocHist]

lemma measurable_pullCount {K J t : ℕ} (k : Fin K) (j : Fin J) :
    Measurable fun h : Hist K J t ↦ pullCount h k j := by
  classical
  have h_eq : (fun h : Hist K J t ↦ pullCount h k j) =
      fun h ↦ ∑ i : Fin t, if (h i).1 = QueryAct.query k j then (1 : ℕ) else 0 := by
    ext h
    simp [pullCount, Finset.sum_boole]
  rw [h_eq]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have hm1 : Measurable fun h : Hist K J t ↦ (h i).1 :=
    measurable_fst.comp (measurable_pi_apply i)
  exact Measurable.ite (hm1 (MeasurableSet.singleton (QueryAct.query k j)))
    measurable_const measurable_const

/-- Total query cost incurred along history `h` under per-judge costs `c`. -/
def totalCost {K J t : ℕ} (c : Fin J → ℝ) (h : Hist K J t) : ℝ :=
  ∑ j : Fin J, c j * ∑ k : Fin K, (pullCount h k j : ℝ)

lemma totalCost_def {K J t : ℕ} (c : Fin J → ℝ) (h : Hist K J t) :
    totalCost c h = ∑ j : Fin J, c j * ∑ k : Fin K, (pullCount h k j : ℝ) := by rfl

@[simp]
lemma totalCost_zero {K J : ℕ} (c : Fin J → ℝ) (h : Hist K J 0) :
    totalCost c h = 0 := by
  simp [totalCost]

lemma totalCost_eq_sum_pairs {K J t : ℕ} (c : Fin J → ℝ) (h : Hist K J t) :
    totalCost c h = ∑ k : Fin K, ∑ j : Fin J, c j * (pullCount h k j : ℝ) := by
  rw [totalCost_def]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

lemma measurable_totalCost {K J t : ℕ} (c : Fin J → ℝ) :
    Measurable (totalCost c : Hist K J t → ℝ) := by
  unfold totalCost
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  refine measurable_const.mul ?_
  exact Finset.measurable_sum Finset.univ fun k _ ↦
    (measurable_from_top.comp (measurable_pullCount k j))

/-- Observation Markov kernel for a single action under environment `ν`: `QueryAct.query k j` draws
from `ν k j` while `QueryAct.abstain` deterministically emits `0`. -/
noncomputable def obsKernel {K J : ℕ} (ν : Fin K → Fin J → Measure ℝ) :
    Kernel (QueryAct K J) ℝ where
  toFun
    | .query k j => ν k j
    | .abstain => Measure.dirac 0
  measurable' := Measurable.of_discrete

@[simp]
lemma obsKernel_query {K J : ℕ} (ν : Fin K → Fin J → Measure ℝ) (k : Fin K) (j : Fin J) :
    obsKernel ν (QueryAct.query k j) = ν k j := by rfl

@[simp]
lemma obsKernel_abstain {K J : ℕ} (ν : Fin K → Fin J → Measure ℝ) :
    obsKernel ν QueryAct.abstain = Measure.dirac 0 := by rfl

/-- When all coordinate laws `ν k j` are probability measures, `obsKernel ν` is a Markov kernel. -/
instance instIsMarkovKernelObsKernel {K J : ℕ} (ν : Fin K → Fin J → Measure ℝ)
    [hν : ∀ k j, IsProbabilityMeasure (ν k j)] :
    IsMarkovKernel (obsKernel ν) where
  isProbabilityMeasure a := by
    cases a with
    | abstain =>
        rw [obsKernel_abstain]
        exact Measure.dirac.isProbabilityMeasure
    | query k j =>
        rw [obsKernel_query]
        exact hν k j

/-- A sequential adaptive randomized bandit estimation algorithm over `T` decision rounds,
consisting of adaptive Markov query policies `policy t` and a final Markov score estimator
`estimator`. -/
structure SequentialAlgorithm (K J T : ℕ) where
  /-- Adaptive randomized action-selection kernel at round `t`. -/
  policy : (t : Fin T) → Kernel (Hist K J t) (QueryAct K J)
  /-- Each round policy is a Markov kernel. -/
  isMarkovPolicy : ∀ t, IsMarkovKernel (policy t)
  /-- Final randomized or deterministic estimator mapping full history to `ℝ^K`. -/
  estimator : Kernel (Hist K J T) (Fin K → ℝ)
  /-- The final estimator is a Markov kernel. -/
  isMarkovEstimator : IsMarkovKernel estimator

/-- Markov-kernel instance for `alg.policy t`. -/
instance instIsMarkovKernelPolicy {K J T : ℕ} (alg : SequentialAlgorithm K J T) (t : Fin T) :
    IsMarkovKernel (alg.policy t) where
  isProbabilityMeasure h := (alg.isMarkovPolicy t).isProbabilityMeasure h

/-- Markov-kernel instance for `alg.estimator`. -/
instance instIsMarkovKernelEstimator {K J T : ℕ} (alg : SequentialAlgorithm K J T) :
    IsMarkovKernel alg.estimator where
  isProbabilityMeasure h := alg.isMarkovEstimator.isProbabilityMeasure h

/-- One-step action-observation transition kernel at round `t`, sampling `a ~ alg.policy t h` and
`x ~ obsKernel ν a`. -/
noncomputable def stepKernel {K J T : ℕ} (alg : SequentialAlgorithm K J T)
    (ν : Fin K → Fin J → Measure ℝ) (t : Fin T) :
    Kernel (Hist K J t) (QueryAct K J × ℝ) :=
  alg.policy t ⊗ₖ Kernel.prodMkLeft (Hist K J t) (obsKernel ν)

lemma stepKernel_def {K J T : ℕ} (alg : SequentialAlgorithm K J T)
    (ν : Fin K → Fin J → Measure ℝ) (t : Fin T) :
    stepKernel alg ν t =
      (alg.policy t ⊗ₖ Kernel.prodMkLeft (Hist K J t) (obsKernel ν)) := by rfl

/-- `stepKernel` is a Markov kernel whenever `ν` consists of probability measures. -/
instance instIsMarkovKernelStepKernel {K J T : ℕ} (alg : SequentialAlgorithm K J T)
    (ν : Fin K → Fin J → Measure ℝ) [∀ k j, IsProbabilityMeasure (ν k j)] (t : Fin T) :
    IsMarkovKernel (stepKernel alg ν t) where
  isProbabilityMeasure h := by
    rw [stepKernel_def]
    exact IsMarkovKernel.isProbabilityMeasure h

lemma stepKernel_apply {K J T : ℕ} (alg : SequentialAlgorithm K J T)
    (ν : Fin K → Fin J → Measure ℝ) [∀ k j, IsProbabilityMeasure (ν k j)]
    (t : Fin T) (h : Hist K J t) :
    stepKernel alg ν t h = (alg.policy t h) ⊗ₘ (obsKernel ν) := by
  rw [stepKernel_def, Kernel.compProd_apply_eq_compProd_sectR, Kernel.sectR_prodMkLeft]

lemma measurable_snocHist {K J t : ℕ} :
    Measurable (@snocHist K J t) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa only [snocHist, Fin.snoc_last] using measurable_snd
  · simp only [snocHist, Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp measurable_fst

/-- Law of the interaction history prefix of length `t ≤ T` induced by `alg` and `ν`. -/
noncomputable def trajPrefixMeasure {K J T : ℕ} (alg : SequentialAlgorithm K J T)
    (ν : Fin K → Fin J → Measure ℝ) : (t : ℕ) → t ≤ T → Measure (Hist K J t)
  | 0, _ => Measure.dirac Fin.elim0
  | t + 1, ht =>
      ((trajPrefixMeasure alg ν t (Nat.le_of_succ_le ht)) ⊗ₘ
        stepKernel alg ν ⟨t, ht⟩).map snocHist

@[simp]
lemma trajPrefixMeasure_zero {K J T : ℕ} (alg : SequentialAlgorithm K J T)
    (ν : Fin K → Fin J → Measure ℝ) (h0 : 0 ≤ T) :
    trajPrefixMeasure alg ν 0 h0 = Measure.dirac Fin.elim0 := by rfl

lemma trajPrefixMeasure_succ {K J T : ℕ} (alg : SequentialAlgorithm K J T)
    (ν : Fin K → Fin J → Measure ℝ) (t : ℕ) (ht : t + 1 ≤ T) :
    trajPrefixMeasure alg ν (t + 1) ht =
      ((trajPrefixMeasure alg ν t (Nat.le_of_succ_le ht)) ⊗ₘ
        stepKernel alg ν ⟨t, ht⟩).map snocHist := by rfl

private lemma map_compProd_univ {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) [IsProbabilityMeasure μ] (κ : Kernel α β)
    [IsMarkovKernel κ] {f : α × β → γ} (hf : Measurable f) :
    ((μ ⊗ₘ κ).map f) Set.univ = 1 := by
  rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ]
  simp

private lemma trajPrefixMeasure_univ {K J T : ℕ} (alg : SequentialAlgorithm K J T)
    (ν : Fin K → Fin J → Measure ℝ) [∀ k j, IsProbabilityMeasure (ν k j)] :
    ∀ (t : ℕ) (ht : t ≤ T), trajPrefixMeasure alg ν t ht Set.univ = 1
  | 0, h0 => by
      rw [trajPrefixMeasure_zero]
      exact measure_univ
  | t + 1, ht => by
      rw [trajPrefixMeasure_succ]
      exact @map_compProd_univ _ _ _ _ _ _
        (trajPrefixMeasure alg ν t (Nat.le_of_succ_le ht))
        ⟨trajPrefixMeasure_univ alg ν t (Nat.le_of_succ_le ht)⟩
        (stepKernel alg ν ⟨t, ht⟩)
        (instIsMarkovKernelStepKernel alg ν ⟨t, ht⟩)
        _ measurable_snocHist

/-- Typeclass instance for `IsProbabilityMeasure (trajPrefixMeasure alg ν t ht)`. -/
instance instIsProbabilityMeasureTrajPrefix {K J T : ℕ} (alg : SequentialAlgorithm K J T)
    (ν : Fin K → Fin J → Measure ℝ) [∀ k j, IsProbabilityMeasure (ν k j)]
    (t : ℕ) (ht : t ≤ T) :
    IsProbabilityMeasure (trajPrefixMeasure alg ν t ht) where
  measure_univ := trajPrefixMeasure_univ alg ν t ht

/-- Full `T`-round trajectory measure on `Hist K J T` induced by `alg` and `ν`. -/
noncomputable def trajMeasure {K J T : ℕ} (alg : SequentialAlgorithm K J T)
    (ν : Fin K → Fin J → Measure ℝ) : Measure (Hist K J T) :=
  trajPrefixMeasure alg ν T le_rfl

lemma trajMeasure_def {K J T : ℕ} (alg : SequentialAlgorithm K J T)
    (ν : Fin K → Fin J → Measure ℝ) :
    trajMeasure alg ν = trajPrefixMeasure alg ν T le_rfl := by rfl

/-- `trajMeasure` is a probability measure when all `ν k j` are probability measures. -/
instance instIsProbabilityMeasureTrajMeasure {K J T : ℕ} (alg : SequentialAlgorithm K J T)
    (ν : Fin K → Fin J → Measure ℝ) [∀ k j, IsProbabilityMeasure (ν k j)] :
    IsProbabilityMeasure (trajMeasure alg ν) where
  measure_univ := by
    rw [trajMeasure_def]
    exact measure_univ

/-- Joint probability measure on `(history, estimate)` pairs `Hist K J T × (Fin K → ℝ)` induced
by `alg` and `ν`. -/
noncomputable def runMeasure {K J T : ℕ} (alg : SequentialAlgorithm K J T)
    (ν : Fin K → Fin J → Measure ℝ) : Measure (Hist K J T × (Fin K → ℝ)) :=
  trajMeasure alg ν ⊗ₘ alg.estimator

lemma runMeasure_def {K J T : ℕ} (alg : SequentialAlgorithm K J T)
    (ν : Fin K → Fin J → Measure ℝ) :
    runMeasure alg ν = trajMeasure alg ν ⊗ₘ alg.estimator := by rfl

/-- `runMeasure` is a probability measure when all `ν k j` are probability measures. -/
instance instIsProbabilityMeasureRunMeasure {K J T : ℕ} (alg : SequentialAlgorithm K J T)
    (ν : Fin K → Fin J → Measure ℝ) [∀ k j, IsProbabilityMeasure (ν k j)] :
    IsProbabilityMeasure (runMeasure alg ν) where
  measure_univ := by
    rw [runMeasure_def]
    exact measure_univ

@[simp]
lemma fst_runMeasure {K J T : ℕ} (alg : SequentialAlgorithm K J T)
    (ν : Fin K → Fin J → Measure ℝ) [∀ k j, IsProbabilityMeasure (ν k j)] :
    (runMeasure alg ν).fst = trajMeasure alg ν := by
  rw [runMeasure_def, Measure.fst_compProd]

/-! ### 3. `(B, δ, ℓ_p)`-budget efficiency -/

/-- Algorithm `alg` is `(B, δ, ℓ_p)`-budget efficient on environment `ν` at ground-truth score `s`
and cost vector `c` with error rate `ε` if `ℙ(‖ŝ - s‖_p ≤ ε) ≥ 1 - δ` and `totalCost c ≤ B`
almost surely. -/
def IsEnvBudgetEfficient {K J T : ℕ} (alg : SequentialAlgorithm K J T)
    (ν : Fin K → Fin J → Measure ℝ) (s : Fin K → ℝ) (c : Fin J → ℝ)
    (p : ℝ≥0∞) (B δ ε : ℝ) : Prop :=
  1 - δ ≤ (runMeasure alg ν).real {ω | ‖WithLp.toLp p (ω.2 - s)‖ ≤ ε} ∧
    ∀ᵐ ω ∂(runMeasure alg ν), totalCost c ω.1 ≤ B

lemma isEnvBudgetEfficient_def {K J T : ℕ} (alg : SequentialAlgorithm K J T)
    (ν : Fin K → Fin J → Measure ℝ) (s : Fin K → ℝ) (c : Fin J → ℝ)
    (p : ℝ≥0∞) (B δ ε : ℝ) :
    IsEnvBudgetEfficient alg ν s c p B δ ε =
      (1 - δ ≤ (runMeasure alg ν).real {ω | ‖WithLp.toLp p (ω.2 - s)‖ ≤ ε} ∧
        ∀ᵐ ω ∂(runMeasure alg ν), totalCost c ω.1 ≤ B) := by rfl

@[simp]
lemma isEnvBudgetEfficient_iff {K J T : ℕ} {alg : SequentialAlgorithm K J T}
    {ν : Fin K → Fin J → Measure ℝ} {s : Fin K → ℝ} {c : Fin J → ℝ}
    {p : ℝ≥0∞} {B δ ε : ℝ} :
    IsEnvBudgetEfficient alg ν s c p B δ ε ↔
      1 - δ ≤ (runMeasure alg ν).real {ω | ‖WithLp.toLp p (ω.2 - s)‖ ≤ ε} ∧
        ∀ᵐ ω ∂(runMeasure alg ν), totalCost c ω.1 ≤ B := by rfl

/-- `(B, δ, ℓ_p)`-budget efficiency across all `[0, R]`-bounded score environments with mean `s`
and standard-deviation profile `σ`. -/
def IsBoundedBudgetEfficient {K J T : ℕ} (R : ℝ) (alg : SequentialAlgorithm K J T)
    (s : Fin K → ℝ) (σ : Fin K → Fin J → ℝ) (c : Fin J → ℝ)
    (p : ℝ≥0∞) (B δ ε : ℝ) : Prop :=
  ∀ ν, IsBoundedScoreEnv R s σ ν → IsEnvBudgetEfficient alg ν s c p B δ ε

lemma isBoundedBudgetEfficient_def {K J T : ℕ} (R : ℝ) (alg : SequentialAlgorithm K J T)
    (s : Fin K → ℝ) (σ : Fin K → Fin J → ℝ) (c : Fin J → ℝ)
    (p : ℝ≥0∞) (B δ ε : ℝ) :
    IsBoundedBudgetEfficient R alg s σ c p B δ ε =
      ∀ ν, IsBoundedScoreEnv R s σ ν → IsEnvBudgetEfficient alg ν s c p B δ ε := by rfl

@[simp]
lemma isBoundedBudgetEfficient_iff {K J T : ℕ} {R : ℝ} {alg : SequentialAlgorithm K J T}
    {s : Fin K → ℝ} {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ}
    {p : ℝ≥0∞} {B δ ε : ℝ} :
    IsBoundedBudgetEfficient R alg s σ c p B δ ε ↔
      ∀ ν, IsBoundedScoreEnv R s σ ν → IsEnvBudgetEfficient alg ν s c p B δ ε := by rfl

/-- `(B, δ, ℓ_p)`-budget efficiency under the Gaussian score model `gaussianScoreEnv s σ`. -/
def IsGaussianBudgetEfficient {K J T : ℕ} (alg : SequentialAlgorithm K J T)
    (s : Fin K → ℝ) (σ : Fin K → Fin J → ℝ) (c : Fin J → ℝ)
    (p : ℝ≥0∞) (B δ ε : ℝ) : Prop :=
  IsEnvBudgetEfficient alg (gaussianScoreEnv s σ) s c p B δ ε

lemma isGaussianBudgetEfficient_def {K J T : ℕ} (alg : SequentialAlgorithm K J T)
    (s : Fin K → ℝ) (σ : Fin K → Fin J → ℝ) (c : Fin J → ℝ)
    (p : ℝ≥0∞) (B δ ε : ℝ) :
    IsGaussianBudgetEfficient alg s σ c p B δ ε =
      IsEnvBudgetEfficient alg (gaussianScoreEnv s σ) s c p B δ ε := by rfl

@[simp]
lemma isGaussianBudgetEfficient_iff {K J T : ℕ} {alg : SequentialAlgorithm K J T}
    {s : Fin K → ℝ} {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ}
    {p : ℝ≥0∞} {B δ ε : ℝ} :
    IsGaussianBudgetEfficient alg s σ c p B δ ε ↔
      IsEnvBudgetEfficient alg (gaussianScoreEnv s σ) s c p B δ ε := by rfl

end Papers.arxiv_2605_23362
