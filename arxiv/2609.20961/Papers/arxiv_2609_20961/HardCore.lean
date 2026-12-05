module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan X. Fang, Junwei Lu, Eran Nevo, Yuan
   Yao, Hailun Zheng, "Unimodality of Independence Polynomials for Sufficiently Large Forests",
   arXiv:2609.20961, https://arxiv.org/abs/2609.20961. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.HardCore

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The Hard-Core Model on Finite Simple Graphs

Setup of the hard-core model on independent sets of a finite simple graph `G` at real fugacity
parameter `lam`, connecting `SimpleGraph.hardCorePMF`, `SimpleGraph.hardCorePartition`,
`SimpleGraph.independencePolynomial`, and `SimpleGraph.indepSetCount` with the log-derivative
identities for the mean and variance of the sampled independent-set size and the absence lower
bound.

## Main declarations

- `Papers.arxiv_2609_20961.fugacityInterval`: the compact fugacity interval $[1/4, 12]$.
- `Papers.arxiv_2609_20961.partitionFun`: real-valued partition function
  $Z_G(\lambda) = \sum_{J \in \mathcal{I}(G)} \lambda^{|J|}$.
- `Papers.arxiv_2609_20961.hardCoreSizeLaw`: probability measure of the sampled size $X = |I|$
  on $\mathbb{R}$ induced by `SimpleGraph.hardCorePMF`.
- `Papers.arxiv_2609_20961.hardCoreMean`, `Papers.arxiv_2609_20961.hardCoreVar`: mean $\mu$
  and variance $\sigma^2$ of $X = |I|$ under the hard-core model.
- `Papers.arxiv_2609_20961.hardCoreOccProb`, `Papers.arxiv_2609_20961.hardCoreAbsentProb`:
  marginal vertex occupation probability and vertex-set absence probability.
- `Papers.arxiv_2609_20961.hasDerivAt_log_partitionFun`,
  `Papers.arxiv_2609_20961.hasDerivAt_hardCoreMean`: log-derivative identities
  $\lambda \frac{d}{d\lambda} \log Z_G = \mu$ and $\lambda \frac{d}{d\lambda} \mu = \sigma^2$.
- `Papers.arxiv_2609_20961.absence_prob_ge`: absence probability lower bound
  $\mathbb{P}_\lambda(I \cap A = \emptyset) \ge (1 + \lambda)^{-|A|}$.

## Source correspondence

- `tree_unimodality_edited.tex` (`arXiv:2609.20961`), Section 3, Equations , , and
  .

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_20961

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped NNReal ENNReal

/-! ### 1. Fugacity Interval -/

/-- The compact fugacity interval $K = [1/4, 12]$ used throughout the paper. -/
noncomputable def fugacityInterval : Set ℝ := Set.Icc (1 / 4) 12

lemma fugacityInterval_def : fugacityInterval = Set.Icc (1 / 4) 12 := by rfl

@[simp]
lemma mem_fugacityInterval {lam : ℝ} :
    lam ∈ fugacityInterval ↔ (1 / 4 : ℝ) ≤ lam ∧ lam ≤ 12 := by
  rw [fugacityInterval_def, Set.mem_Icc]

lemma pos_of_mem_fugacityInterval {lam : ℝ} (h : lam ∈ fugacityInterval) : 0 < lam := by
  have hmem := mem_fugacityInterval.mp h
  linarith

lemma nonneg_of_mem_fugacityInterval {lam : ℝ} (h : lam ∈ fugacityInterval) : 0 ≤ lam :=
  (pos_of_mem_fugacityInterval h).le

lemma quarter_mem_fugacityInterval : (1 / 4 : ℝ) ∈ fugacityInterval := by
  rw [mem_fugacityInterval]; norm_num

lemma one_mem_fugacityInterval : (1 : ℝ) ∈ fugacityInterval := by
  rw [mem_fugacityInterval]; norm_num

lemma twelve_mem_fugacityInterval : (12 : ℝ) ∈ fugacityInterval := by
  rw [mem_fugacityInterval]; norm_num

/-! ### 2. Partition Function and Canonical Bridges -/

section Partition

variable {V W : Type*} [Fintype V] [Fintype W]

/-- Real-valued hard-core partition function
$Z_G(\lambda) = \sum_{J \in \mathcal{I}(G)} \lambda^{|J|}$. -/
noncomputable def partitionFun (G : SimpleGraph V) (lam : ℝ) : ℝ :=
  ∑ J ∈ G.indepFinsets, lam ^ J.card

lemma partitionFun_def (G : SimpleGraph V) (lam : ℝ) :
    partitionFun G lam = ∑ J ∈ G.indepFinsets, lam ^ J.card := by rfl

private noncomputable def indepSubtypeEquiv (G : SimpleGraph V) :
    {s : Finset V // G.IsIndepSet (s : Set V)} ≃ {s : Finset V // s ∈ G.indepFinsets} where
  toFun I := ⟨I.1, (G.mem_indepFinsets I.1).mpr I.2⟩
  invFun I := ⟨I.1, (G.mem_indepFinsets I.1).mp I.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- For nonnegative fugacity, `partitionFun` agrees with `SimpleGraph.hardCorePartition`. -/
theorem partitionFun_eq_hardCorePartition (G : SimpleGraph V) {lam : ℝ} (hlam : 0 ≤ lam) :
    partitionFun G lam = (G.hardCorePartition lam.toNNReal : ℝ) := by
  classical
  rw [partitionFun_def, G.hardCorePartition_def, NNReal.coe_sum]
  simp_rw [NNReal.coe_pow, Real.coe_toNNReal lam hlam]
  rw [← Finset.sum_coe_sort G.indepFinsets]
  exact (Fintype.sum_equiv (indepSubtypeEquiv G) _ _ fun _ ↦ rfl).symm

/-- `partitionFun` evaluates `SimpleGraph.independencePolynomial` at `lam`. -/
theorem partitionFun_eq_aeval_independencePolynomial (G : SimpleGraph V) (lam : ℝ) :
    partitionFun G lam = Polynomial.aeval lam G.independencePolynomial := by
  rw [partitionFun_def, G.independencePolynomial_def, map_sum]
  exact Finset.sum_congr rfl fun J _ ↦ by simp

/-- Expansion of `partitionFun` in terms of `SimpleGraph.indepSetCount`. -/
theorem partitionFun_eq_sum_indepSetCount (G : SimpleGraph V) (lam : ℝ) :
    partitionFun G lam =
      ∑ k ∈ Finset.range (Fintype.card V + 1), (G.indepSetCount k : ℝ) * lam ^ k := by
  rw [partitionFun_eq_aeval_independencePolynomial, G.independencePolynomial_eq_sum_indepSetCount,
    map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp

lemma one_le_partitionFun (G : SimpleGraph V) {lam : ℝ} (hlam : 0 ≤ lam) :
    1 ≤ partitionFun G lam := by
  rw [partitionFun_eq_hardCorePartition G hlam]
  exact_mod_cast G.one_le_hardCorePartition lam.toNNReal

lemma partitionFun_pos (G : SimpleGraph V) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 < partitionFun G lam :=
  lt_of_lt_of_le zero_lt_one (one_le_partitionFun G hlam)

@[simp]
lemma partitionFun_zero (G : SimpleGraph V) : partitionFun G 0 = 1 := by
  rw [partitionFun_eq_hardCorePartition G le_rfl, Real.toNNReal_zero]
  exact_mod_cast G.hardCorePartition_zero

lemma partitionFun_of_isEmpty [IsEmpty V] (G : SimpleGraph V) (lam : ℝ) :
    partitionFun G lam = 1 := by
  classical
  have hset : G.indepFinsets = {∅} := by
    ext J; simp [Subsingleton.elim J ∅]
  rw [partitionFun_def, hset, Finset.sum_singleton, Finset.card_empty, pow_zero]

lemma partitionFun_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (lam : ℝ) :
    partitionFun G lam = partitionFun H lam := by
  rw [partitionFun_eq_aeval_independencePolynomial, partitionFun_eq_aeval_independencePolynomial,
    e.independencePolynomial_eq]

/-- Every subset of a maximum independent set is independent, giving
$Z_G(\lambda) \ge (1 + \lambda)^{\alpha(G)}$ for $\lambda \ge 0$. -/
theorem one_add_pow_indepNum_le_partitionFun (G : SimpleGraph V) {lam : ℝ} (hlam : 0 ≤ lam) :
    (1 + lam) ^ G.indepNum ≤ partitionFun G lam := by
  classical
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  have hsub : S.powerset ⊆ G.indepFinsets := fun J hJ ↦ by
    rw [G.mem_indepFinsets]
    exact hS.isIndepSet.mono (Finset.coe_subset.mpr (Finset.mem_powerset.mp hJ))
  calc
    (1 + lam) ^ G.indepNum = (lam + 1) ^ S.card := by rw [add_comm, hS.card_eq]
    _ = ∑ J ∈ S.powerset, lam ^ J.card := by
      rw [add_pow, Finset.sum_powerset]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hconst : ∀ J ∈ Finset.powersetCard m S, lam ^ J.card = lam ^ m := fun J hJ ↦ by
        rw [(Finset.mem_powersetCard.mp hJ).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, one_pow,
        mul_one, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ J ∈ G.indepFinsets, lam ^ J.card :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun J _ _ ↦ pow_nonneg hlam J.card

end Partition

/-! ### 3. Sampled Size Law, Mean, Variance, and Occupation Probabilities -/

section Moments

variable {V W : Type*} [Fintype V] [Fintype W]

/-- Law of the independent-set size $X = |I|$ on $\mathbb{R}$ induced by `SimpleGraph.hardCorePMF`
at fugacity $\max(\lambda, 0)$. -/
noncomputable def hardCoreSizeLaw (G : SimpleGraph V) (lam : ℝ) : Measure ℝ :=
  ((G.hardCorePMF lam.toNNReal).map fun I ↦ (I.1.card : ℝ)).toMeasure

lemma hardCoreSizeLaw_def (G : SimpleGraph V) (lam : ℝ) :
    hardCoreSizeLaw G lam =
      ((G.hardCorePMF lam.toNNReal).map fun I ↦ (I.1.card : ℝ)).toMeasure := by rfl

/-- `hardCoreSizeLaw G lam` is a probability measure on $\mathbb{R}$. -/
instance instIsProbabilityMeasureHardCoreSizeLaw (G : SimpleGraph V) (lam : ℝ) :
    IsProbabilityMeasure (hardCoreSizeLaw G lam) := by
  rw [hardCoreSizeLaw_def]
  infer_instance

/-- Mean $\mu = \mathbb{E}_\lambda X$ of the independent-set size under the hard-core model. -/
noncomputable def hardCoreMean (G : SimpleGraph V) (lam : ℝ) : ℝ :=
  (∑ J ∈ G.indepFinsets, (J.card : ℝ) * lam ^ J.card) / partitionFun G lam

lemma hardCoreMean_def (G : SimpleGraph V) (lam : ℝ) :
    hardCoreMean G lam =
      (∑ J ∈ G.indepFinsets, (J.card : ℝ) * lam ^ J.card) / partitionFun G lam := by rfl

/-- Variance $\sigma^2 = \mathrm{Var}_\lambda X$ of the independent-set size under the hard-core
model. -/
noncomputable def hardCoreVar (G : SimpleGraph V) (lam : ℝ) : ℝ :=
  (∑ J ∈ G.indepFinsets, ((J.card : ℝ) - hardCoreMean G lam) ^ 2 * lam ^ J.card) /
    partitionFun G lam

lemma hardCoreVar_def (G : SimpleGraph V) (lam : ℝ) :
    hardCoreVar G lam =
      (∑ J ∈ G.indepFinsets, ((J.card : ℝ) - hardCoreMean G lam) ^ 2 * lam ^ J.card) /
        partitionFun G lam := by rfl

/-- Marginal vertex occupation probability $\mathbb{P}_\lambda(v \in I)$. -/
noncomputable def hardCoreOccProb (G : SimpleGraph V) (lam : ℝ) (v : V) : ℝ := by
  classical exact (∑ J ∈ G.indepFinsets with v ∈ J, lam ^ J.card) / partitionFun G lam

lemma hardCoreOccProb_eq_filter [DecidableEq V] (G : SimpleGraph V) (lam : ℝ) (v : V) :
    hardCoreOccProb G lam v =
      (∑ J ∈ G.indepFinsets with v ∈ J, lam ^ J.card) / partitionFun G lam := by
  unfold hardCoreOccProb
  congr 2
  ext J
  simp

/-- Absence probability $\mathbb{P}_\lambda(I \cap A = \emptyset)$ of a vertex set $A$. -/
noncomputable def hardCoreAbsentProb (G : SimpleGraph V) (lam : ℝ) (A : Set V) : ℝ := by
  classical
  exact (∑ J ∈ G.indepFinsets.filter (fun J : Finset V ↦ Disjoint (J : Set V) A), lam ^ J.card) /
    partitionFun G lam

lemma hardCoreAbsentProb_eq_filter [DecidableEq V] (G : SimpleGraph V) (lam : ℝ) (A : Finset V) :
    hardCoreAbsentProb G lam (A : Set V) =
      (∑ J ∈ G.indepFinsets with Disjoint J A, lam ^ J.card) / partitionFun G lam := by
  unfold hardCoreAbsentProb
  congr 2
  ext J
  simp [Finset.disjoint_coe]

/-- Real point mass of `SimpleGraph.hardCorePMF` at an independent set $I$. -/
theorem hardCorePMF_toReal_apply (G : SimpleGraph V) {lam : ℝ} (hlam : 0 ≤ lam)
    (I : {s : Finset V // G.IsIndepSet (s : Set V)}) :
    (G.hardCorePMF lam.toNNReal I).toReal = lam ^ I.1.card / partitionFun G lam := by
  rw [G.hardCorePMF_apply, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.coe_toReal,
    ENNReal.coe_toReal, Real.coe_toNNReal lam hlam, partitionFun_eq_hardCorePartition G hlam]

private lemma hardCorePMF_apply_eq_ofReal (G : SimpleGraph V) {lam : ℝ} (hlam : 0 ≤ lam)
    (I : {s : Finset V // G.IsIndepSet (s : Set V)}) :
    G.hardCorePMF lam.toNNReal I = ENNReal.ofReal (lam ^ I.1.card / partitionFun G lam) := by
  have hne : G.hardCorePMF lam.toNNReal I ≠ ⊤ := PMF.apply_ne_top _ _
  rw [← hardCorePMF_toReal_apply G hlam I, ENNReal.ofReal_toReal hne]

private lemma finset_sum_measure_apply {ι α : Type*} [MeasurableSpace α] (u : Finset ι)
    (μ : ι → Measure α) (s : Set α) :
    (∑ i ∈ u, μ i) s = ∑ i ∈ u, μ i s := by
  classical
  induction u using Finset.induction with
  | empty => simp
  | @insert i u hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, ih]

private lemma integral_finset_sum_dirac {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (u : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ u, 0 ≤ w i) (x : ι → ℝ)
    (f : ℝ → E) :
    ∫ y, f y ∂(∑ i ∈ u, ENNReal.ofReal (w i) • Measure.dirac (x i)) =
      ∑ i ∈ u, w i • f (x i) := by
  classical
  have hint_sum : ∀ v : Finset ι, (∀ i ∈ v, 0 ≤ w i) →
      Integrable f (∑ i ∈ v, ENNReal.ofReal (w i) • Measure.dirac (x i)) ∧
        ∫ y, f y ∂(∑ i ∈ v, ENNReal.ofReal (w i) • Measure.dirac (x i)) =
          ∑ i ∈ v, w i • f (x i) := by
    intro v
    induction v using Finset.induction with
    | empty =>
      intro _
      simp
    | @insert i v hi ih =>
      intro hv
      have hhead : Integrable f (ENNReal.ofReal (w i) • Measure.dirac (x i)) :=
        (integrable_dirac (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top
      obtain ⟨htail_int, htail_eq⟩ := ih fun j hj ↦ hv j (Finset.mem_insert_of_mem hj)
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      refine ⟨hhead.add_measure htail_int, ?_⟩
      rw [integral_add_measure hhead htail_int, htail_eq, integral_smul_measure, integral_dirac,
        ENNReal.toReal_ofReal (hv i (Finset.mem_insert_self i v))]
  exact (hint_sum u hw).2

/-- Decomposition of `hardCoreSizeLaw` as a finite weighted sum of Dirac masses over
`G.indepFinsets`. -/
theorem hardCoreSizeLaw_eq_sum_dirac (G : SimpleGraph V) {lam : ℝ} (hlam : 0 ≤ lam) :
    hardCoreSizeLaw G lam =
      ∑ J ∈ G.indepFinsets,
        ENNReal.ofReal (lam ^ J.card / partitionFun G lam) • Measure.dirac (J.card : ℝ) := by
  classical
  ext s hs
  let mα : MeasurableSpace {s : Finset V // G.IsIndepSet (s : Set V)} := ⊤
  have hm_singleton : @MeasurableSingletonClass {s : Finset V // G.IsIndepSet (s : Set V)} mα :=
    ⟨fun _ ↦ trivial⟩
  have hf : @Measurable _ _ mα _ (fun I : {s : Finset V // G.IsIndepSet (s : Set V)} ↦
      (I.1.card : ℝ)) := fun _ _ ↦ trivial
  rw [hardCoreSizeLaw_def, @PMF.toMeasure_map_apply _ _ _ _ s mα _ hf hs,
    @PMF.toMeasure_apply_fintype _ mα _ hm_singleton _ _, finset_sum_measure_apply]
  have hsum : (∑ I : {s : Finset V // G.IsIndepSet (s : Set V)},
      ((fun I : {s : Finset V // G.IsIndepSet (s : Set V)} ↦ (I.1.card : ℝ)) ⁻¹' s).indicator
        (G.hardCorePMF lam.toNNReal) I) =
      ∑ J : {s : Finset V // s ∈ G.indepFinsets},
        (ENNReal.ofReal (lam ^ J.1.card / partitionFun G lam) •
          Measure.dirac (J.1.card : ℝ)) s := by
    refine Fintype.sum_equiv (indepSubtypeEquiv G) _ _ fun I ↦ ?_
    simp only [smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul, Set.indicator,
      Set.mem_preimage, indepSubtypeEquiv, Equiv.coe_fn_mk, hardCorePMF_apply_eq_ofReal G hlam I]
    by_cases hmem : (I.1.card : ℝ) ∈ s <;> simp [hmem]
  rw [hsum]
  exact (Finset.sum_coe_sort G.indepFinsets fun J ↦
    (ENNReal.ofReal (lam ^ J.card / partitionFun G lam) • Measure.dirac (J.card : ℝ)) s)

/-- Real measure of a measurable set under `hardCoreSizeLaw`. -/
theorem measureReal_hardCoreSizeLaw (G : SimpleGraph V) {lam : ℝ} (hlam : 0 ≤ lam)
    {s : Set ℝ} (hs : MeasurableSet s) [DecidablePred (· ∈ s)] :
    (hardCoreSizeLaw G lam).real s =
      (∑ J ∈ G.indepFinsets, if (J.card : ℝ) ∈ s then lam ^ J.card else 0) /
        partitionFun G lam := by
  have hpos := partitionFun_pos G hlam
  have hfin : ∀ J ∈ G.indepFinsets,
      (ENNReal.ofReal (lam ^ J.card / partitionFun G lam) • Measure.dirac (J.card : ℝ)) s ≠ ⊤ := by
    intro J _
    rw [smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by by_cases h : (J.card : ℝ) ∈ s <;> simp [h])
  rw [Measure.real, hardCoreSizeLaw_eq_sum_dirac G hlam, finset_sum_measure_apply,
    ENNReal.toReal_sum hfin, Finset.sum_div]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
  by_cases hmem : (J.card : ℝ) ∈ s
  · simp [hmem, ENNReal.toReal_ofReal (div_nonneg (pow_nonneg hlam _) hpos.le)]
  · simp [hmem]

/-- Point probability $\mathbb{P}_\lambda(X = k)$ at any integer $k \in \mathbb{Z}$. -/
theorem measureReal_hardCoreSizeLaw_singleton_int (G : SimpleGraph V) {lam : ℝ} (hlam : 0 ≤ lam)
    (k : ℤ) :
    (hardCoreSizeLaw G lam).real {(k : ℝ)} =
      if 0 ≤ k then (G.indepSetCount k.toNat : ℝ) * lam ^ k.toNat / partitionFun G lam else 0 := by
  classical
  rw [measureReal_hardCoreSizeLaw G hlam (measurableSet_singleton (k : ℝ))]
  split_ifs with hk
  · have hfilt : (∑ J ∈ G.indepFinsets,
        if (J.card : ℝ) ∈ ({(k : ℝ)} : Set ℝ) then lam ^ J.card else 0) =
        ∑ J ∈ G.indepFinsets with J.card = k.toNat, lam ^ k.toNat := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      have heq : (J.card : ℝ) = (k : ℝ) ↔ J.card = k.toNat := by
        rw [← Int.cast_natCast J.card, Int.cast_inj]
        omega
      by_cases hJ : J.card = k.toNat
      · have hk_cast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk
        simp [hJ, hk_cast]
      · have hne : (J.card : ℝ) ≠ (k : ℝ) := mt heq.mp hJ
        simp [hne, hJ]
    have hcard : (G.indepFinsets.filter fun J ↦ J.card = k.toNat).card =
        G.indepSetCount k.toNat := by
      rw [G.indepSetCount_eq_card_indepSetFinset]
      congr 1; ext J; simp [mem_indepSetFinset_iff, isNIndepSet_iff]
    rw [hfilt, Finset.sum_const, hcard, nsmul_eq_mul]
  · have hzero : ∀ J ∈ G.indepFinsets,
        (if (J.card : ℝ) ∈ ({(k : ℝ)} : Set ℝ) then lam ^ J.card else 0) = 0 := fun J _ ↦ by
      have hne : (J.card : ℝ) ≠ (k : ℝ) := by
        have hklt : (k : ℝ) < 0 := by exact_mod_cast not_le.mp hk
        have hJ0 : (0 : ℝ) ≤ (J.card : ℝ) := Nat.cast_nonneg J.card
        linarith
      simp [hne]
    rw [Finset.sum_eq_zero hzero, zero_div]

lemma measureReal_hardCoreSizeLaw_singleton_nat (G : SimpleGraph V) {lam : ℝ} (hlam : 0 ≤ lam)
    (k : ℕ) :
    (hardCoreSizeLaw G lam).real {(k : ℝ)} =
      (G.indepSetCount k : ℝ) * lam ^ k / partitionFun G lam := by
  simpa using measureReal_hardCoreSizeLaw_singleton_int G hlam (k : ℤ)

/-- Bochner integral of any function $f : \mathbb{R} \to E$ against `hardCoreSizeLaw`. -/
theorem integral_hardCoreSizeLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (G : SimpleGraph V) {lam : ℝ} (hlam : 0 ≤ lam) (f : ℝ → E) :
    ∫ x, f x ∂(hardCoreSizeLaw G lam) =
      ∑ J ∈ G.indepFinsets, (lam ^ J.card / partitionFun G lam) • f (J.card : ℝ) := by
  have hpos := partitionFun_pos G hlam
  rw [hardCoreSizeLaw_eq_sum_dirac G hlam]
  exact integral_finset_sum_dirac G.indepFinsets
    (fun J ↦ lam ^ J.card / partitionFun G lam)
    (fun J _ ↦ div_nonneg (pow_nonneg hlam _) hpos.le)
    (fun J ↦ (J.card : ℝ)) f

/-- Mean of `hardCoreSizeLaw` equals `hardCoreMean`. -/
theorem integral_id_hardCoreSizeLaw (G : SimpleGraph V) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ x, x ∂(hardCoreSizeLaw G lam) = hardCoreMean G lam := by
  rw [integral_hardCoreSizeLaw G hlam (fun x ↦ x), hardCoreMean_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  simp only [smul_eq_mul]; ring

/-- Variance of `hardCoreSizeLaw` equals `hardCoreVar`. -/
theorem variance_id_hardCoreSizeLaw (G : SimpleGraph V) {lam : ℝ} (hlam : 0 ≤ lam) :
    variance id (hardCoreSizeLaw G lam) = hardCoreVar G lam := by
  rw [variance_eq_integral measurable_id.aemeasurable]
  simp only [id_eq, integral_id_hardCoreSizeLaw G hlam]
  rw [integral_hardCoreSizeLaw G hlam (fun x ↦ (x - hardCoreMean G lam) ^ 2),
    hardCoreVar_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  simp only [smul_eq_mul]; ring

/-- Characteristic function of `hardCoreSizeLaw`. -/
theorem charFun_hardCoreSizeLaw (G : SimpleGraph V) {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ) :
    charFun (hardCoreSizeLaw G lam) t =
      ∑ J ∈ G.indepFinsets,
        ((lam ^ J.card / partitionFun G lam : ℝ) : ℂ) *
          Complex.exp ((J.card : ℝ) * t * Complex.I) := by
  rw [charFun_apply_real, integral_hardCoreSizeLaw G hlam]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [Complex.real_smul]
  congr 2
  push_cast
  ring

lemma hardCoreSizeLaw_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    hardCoreSizeLaw G lam = hardCoreSizeLaw H lam := by
  classical
  rw [hardCoreSizeLaw_eq_sum_dirac G hlam, hardCoreSizeLaw_eq_sum_dirac H hlam,
    partitionFun_iso e lam]
  let φ : {J : Finset V // J ∈ G.indepFinsets} ≃ {J : Finset W // J ∈ H.indepFinsets} :=
    { toFun := fun J ↦ ⟨J.1.map e.toEquiv.toEmbedding, by
        rw [H.mem_indepFinsets]
        intro u hu v hv huv hadj
        rcases Finset.mem_map.mp (Finset.mem_coe.mp hu) with ⟨u₀, hu₀, rfl⟩
        rcases Finset.mem_map.mp (Finset.mem_coe.mp hv) with ⟨v₀, hv₀, rfl⟩
        exact (G.mem_indepFinsets J.1).mp J.2 hu₀ hv₀ (fun h ↦ huv (by simp [h]))
          (e.map_adj_iff.mp hadj)⟩
      invFun := fun J ↦ ⟨J.1.map e.symm.toEquiv.toEmbedding, by
        rw [G.mem_indepFinsets]
        intro u hu v hv huv hadj
        rcases Finset.mem_map.mp (Finset.mem_coe.mp hu) with ⟨u₀, hu₀, rfl⟩
        rcases Finset.mem_map.mp (Finset.mem_coe.mp hv) with ⟨v₀, hv₀, rfl⟩
        exact (H.mem_indepFinsets J.1).mp J.2 hu₀ hv₀ (fun h ↦ huv (by simp [h]))
          (e.symm.map_adj_iff.mp hadj)⟩
      left_inv := fun J ↦ by
        apply Subtype.ext
        ext x
        simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        exact ⟨fun ⟨y, ⟨z, hz, hy⟩, hx⟩ ↦ by subst hx hy; simpa using hz,
          fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩
      right_inv := fun J ↦ by
        apply Subtype.ext
        ext x
        simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        exact ⟨fun ⟨y, ⟨z, hz, hy⟩, hx⟩ ↦ by subst hx hy; simpa using hz,
          fun hx ↦ ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩⟩ }
  rw [← Finset.sum_coe_sort G.indepFinsets, ← Finset.sum_coe_sort H.indepFinsets]
  exact Fintype.sum_equiv φ _ _ fun J ↦ by simp [φ]

lemma hardCoreMean_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    hardCoreMean G lam = hardCoreMean H lam := by
  rw [← integral_id_hardCoreSizeLaw G hlam, ← integral_id_hardCoreSizeLaw H hlam,
    hardCoreSizeLaw_iso e hlam]

lemma hardCoreVar_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    hardCoreVar G lam = hardCoreVar H lam := by
  rw [← variance_id_hardCoreSizeLaw G hlam, ← variance_id_hardCoreSizeLaw H hlam,
    hardCoreSizeLaw_iso e hlam]

/-! ### 4. Second-Moment Expansion, Positivity, and Log-Derivative Identities -/

/-- Second-moment identity
$\mathrm{Var}_\lambda X = \mathbb{E}_\lambda[X^2] - (\mathbb{E}_\lambda X)^2$. -/
theorem hardCoreVar_eq_second_moment_sub_sq (G : SimpleGraph V) {lam : ℝ} (hlam : 0 ≤ lam) :
    hardCoreVar G lam =
      (∑ J ∈ G.indepFinsets, (J.card : ℝ) ^ 2 * lam ^ J.card) / partitionFun G lam -
        hardCoreMean G lam ^ 2 := by
  have hZ : partitionFun G lam ≠ 0 := (partitionFun_pos G hlam).ne'
  have hsum_lam : ∑ J ∈ G.indepFinsets, lam ^ J.card = partitionFun G lam :=
    (partitionFun_def G lam).symm
  have hsum_card : ∑ J ∈ G.indepFinsets, (J.card : ℝ) * lam ^ J.card =
      hardCoreMean G lam * partitionFun G lam := by
    rw [hardCoreMean_def, div_mul_cancel₀ _ hZ]
  rw [hardCoreVar_def]
  have hexp : ∑ J ∈ G.indepFinsets, ((J.card : ℝ) - hardCoreMean G lam) ^ 2 * lam ^ J.card =
      (∑ J ∈ G.indepFinsets, (J.card : ℝ) ^ 2 * lam ^ J.card) -
        2 * hardCoreMean G lam * (∑ J ∈ G.indepFinsets, (J.card : ℝ) * lam ^ J.card) +
        hardCoreMean G lam ^ 2 * (∑ J ∈ G.indepFinsets, lam ^ J.card) := by
    calc
      ∑ J ∈ G.indepFinsets, ((J.card : ℝ) - hardCoreMean G lam) ^ 2 * lam ^ J.card =
          ∑ J ∈ G.indepFinsets, ((J.card : ℝ) ^ 2 * lam ^ J.card -
            2 * hardCoreMean G lam * ((J.card : ℝ) * lam ^ J.card) +
            hardCoreMean G lam ^ 2 * lam ^ J.card) :=
        Finset.sum_congr rfl fun J _ ↦ by ring
      _ = (∑ J ∈ G.indepFinsets, (J.card : ℝ) ^ 2 * lam ^ J.card) -
            2 * hardCoreMean G lam * (∑ J ∈ G.indepFinsets, (J.card : ℝ) * lam ^ J.card) +
            hardCoreMean G lam ^ 2 * (∑ J ∈ G.indepFinsets, lam ^ J.card) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hexp, hsum_card, hsum_lam]
  field_simp
  ring

lemma hardCoreMean_nonneg (G : SimpleGraph V) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ hardCoreMean G lam :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hlam _))
    (partitionFun_pos G hlam).le

lemma hardCoreVar_nonneg (G : SimpleGraph V) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ hardCoreVar G lam :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hlam _))
    (partitionFun_pos G hlam).le

lemma hardCoreMean_pos [Nonempty V] (G : SimpleGraph V) {lam : ℝ} (hlam : 0 < lam) :
    0 < hardCoreMean G lam := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  have hv_mem : ({v} : Finset V) ∈ G.indepFinsets := by simp [IsIndepSet]
  refine div_pos ?_ (partitionFun_pos G hlam.le)
  have hle := Finset.single_le_sum
    (f := fun J : Finset V ↦ (J.card : ℝ) * lam ^ J.card)
    (fun J _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hlam.le _)) hv_mem
  refine lt_of_lt_of_le ?_ hle
  simp [hlam]

lemma hardCoreMean_lt_indepNum [Nonempty V] (G : SimpleGraph V) {lam : ℝ} (hlam : 0 < lam) :
    hardCoreMean G lam < G.indepNum := by
  have hZ := partitionFun_pos G hlam.le
  rw [hardCoreMean_def, div_lt_iff₀ hZ, partitionFun_def, Finset.mul_sum]
  refine Finset.sum_lt_sum (fun J hJ ↦ ?_) ⟨∅, G.empty_mem_indepFinsets, ?_⟩
  · have hle : J.card ≤ G.indepNum := ((G.mem_indepFinsets J).mp hJ).card_le_indepNum
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (pow_nonneg hlam.le _)
  · obtain ⟨v⟩ := ‹Nonempty V›
    have hα : 1 ≤ G.indepNum := by
      have hv : G.IsIndepSet (({v} : Finset V) : Set V) := by simp [IsIndepSet]
      simpa using hv.card_le_indepNum
    have hα_pos : (0 : ℝ) < G.indepNum := by exact_mod_cast hα
    simp [hα_pos]

/-- For a nonempty graph and positive fugacity, $\sigma^2 > 0$. -/
theorem hardCoreVar_pos [Nonempty V] (G : SimpleGraph V) {lam : ℝ} (hlam : 0 < lam) :
    0 < hardCoreVar G lam := by
  have hZ := partitionFun_pos G hlam.le
  rw [hardCoreVar_def]
  refine div_pos ?_ hZ
  have hμ : hardCoreMean G lam ≠ 0 := (hardCoreMean_pos G hlam).ne'
  have hle := Finset.single_le_sum
    (f := fun J : Finset V ↦ ((J.card : ℝ) - hardCoreMean G lam) ^ 2 * lam ^ J.card)
    (fun _ _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hlam.le _)) G.empty_mem_indepFinsets
  refine lt_of_lt_of_le ?_ hle
  simpa using sq_pos_of_ne_zero (neg_ne_zero.mpr hμ)

/-- Derivative of `partitionFun G` at positive fugacity. -/
theorem hasDerivAt_partitionFun (G : SimpleGraph V) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (partitionFun G)
      (partitionFun G lam * hardCoreMean G lam / lam) lam := by
  have hZ := (partitionFun_pos G hlam.le).ne'
  have hsum : HasDerivAt (fun x : ℝ ↦ ∑ J ∈ G.indepFinsets, x ^ J.card)
      (∑ J ∈ G.indepFinsets, (J.card : ℝ) * lam ^ (J.card - 1)) lam :=
    HasDerivAt.fun_sum fun J _ ↦ hasDerivAt_pow J.card lam
  have heq : (∑ J ∈ G.indepFinsets, (J.card : ℝ) * lam ^ (J.card - 1)) =
      partitionFun G lam * hardCoreMean G lam / lam := by
    rw [hardCoreMean_def, mul_div_cancel₀ _ hZ, Finset.sum_div]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rcases Nat.eq_zero_or_pos J.card with h0 | hpos
    · simp [h0]
    · have hpow : lam ^ J.card = lam ^ (J.card - 1) * lam := by
        conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ]
      rw [hpow, ← mul_assoc, mul_div_cancel_right₀ _ hlam.ne']
  rw [← heq]
  exact hsum

/-- First log-derivative identity $\lambda \frac{d}{d\lambda} \log Z_G(\lambda) = \mu$. -/
theorem hasDerivAt_log_partitionFun (G : SimpleGraph V) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (fun x ↦ Real.log (partitionFun G x)) (hardCoreMean G lam / lam) lam := by
  have hZ := (partitionFun_pos G hlam.le).ne'
  have h := (hasDerivAt_partitionFun G hlam).log hZ
  convert h using 1
  field_simp

/-- Second log-derivative identity $\lambda \frac{d}{d\lambda} \mu(\lambda) = \sigma^2$. -/
theorem hasDerivAt_hardCoreMean (G : SimpleGraph V) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (hardCoreMean G) (hardCoreVar G lam / lam) lam := by
  have hZ := (partitionFun_pos G hlam.le).ne'
  have h1 : HasDerivAt (fun x : ℝ ↦ ∑ J ∈ G.indepFinsets, (J.card : ℝ) * x ^ J.card)
      (∑ J ∈ G.indepFinsets, (J.card : ℝ) * ((J.card : ℝ) * lam ^ (J.card - 1))) lam :=
    HasDerivAt.fun_sum fun J _ ↦ (hasDerivAt_pow J.card lam).const_mul (J.card : ℝ)
  have hnum_eq : (∑ J ∈ G.indepFinsets, (J.card : ℝ) * ((J.card : ℝ) * lam ^ (J.card - 1))) =
      ∑ J ∈ G.indepFinsets, (J.card : ℝ) ^ 2 * lam ^ J.card / lam := by
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rcases Nat.eq_zero_or_pos J.card with h0 | hpos
    · simp [h0]
    · have hpow : lam ^ J.card = lam ^ (J.card - 1) * lam := by
        conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ]
      rw [hpow]
      field_simp
  rw [hnum_eq] at h1
  have hquot := h1.div (hasDerivAt_partitionFun G hlam) hZ
  have hval_eq : (((∑ J ∈ G.indepFinsets, (J.card : ℝ) ^ 2 * lam ^ J.card / lam) *
        partitionFun G lam -
        (∑ J ∈ G.indepFinsets, (J.card : ℝ) * lam ^ J.card) *
          (partitionFun G lam * hardCoreMean G lam / lam)) /
        partitionFun G lam ^ 2) = hardCoreVar G lam / lam := by
    have hmean_num : ∑ J ∈ G.indepFinsets, (J.card : ℝ) * lam ^ J.card =
        hardCoreMean G lam * partitionFun G lam := by
      rw [hardCoreMean_def, div_mul_cancel₀ _ hZ]
    rw [← Finset.sum_div, hardCoreVar_eq_second_moment_sub_sq G hlam.le, hmean_num]
    field_simp
  rw [hval_eq] at hquot
  exact hquot

/-- Continuity of `hardCoreMean G` on $[0, \infty)$. -/
theorem continuousOn_hardCoreMean (G : SimpleGraph V) :
    ContinuousOn (hardCoreMean G) (Set.Ici 0) := by
  refine ContinuousOn.div ?_ ?_ fun x hx ↦ (partitionFun_pos G hx).ne'
  · exact (by fun_prop : Continuous fun x : ℝ ↦
      ∑ J ∈ G.indepFinsets, (J.card : ℝ) * x ^ J.card).continuousOn
  · exact (by fun_prop : Continuous fun x : ℝ ↦
      ∑ J ∈ G.indepFinsets, x ^ J.card).continuousOn

/-- For a nonempty graph, `hardCoreMean G` is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_hardCoreMean [Nonempty V] (G : SimpleGraph V) :
    StrictMonoOn (hardCoreMean G) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ fun x hx ↦ ?_
  · exact (continuousOn_hardCoreMean G).mono Set.Ioi_subset_Ici_self
  · rw [interior_Ioi, Set.mem_Ioi] at hx
    rw [(hasDerivAt_hardCoreMean G hx).deriv]
    exact div_pos (hardCoreVar_pos G hx) hx

/-! ### 5. Marginal Occupation Sum and Absence Bound -/

/-- The expected size equals the sum of marginal occupation probabilities. -/
theorem hardCoreMean_eq_sum_hardCoreOccProb (G : SimpleGraph V) (lam : ℝ) :
    hardCoreMean G lam = ∑ v : V, hardCoreOccProb G lam v := by
  classical
  simp_rw [hardCoreOccProb_eq_filter]
  rw [← Finset.sum_div, hardCoreMean_def]
  congr 1
  have hswap : (∑ v : V, ∑ J ∈ G.indepFinsets with v ∈ J, lam ^ J.card) =
      ∑ J ∈ G.indepFinsets, ∑ v ∈ J, lam ^ J.card := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [← Finset.sum_filter]
    congr 1; ext v; simp
  rw [hswap]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [Finset.sum_const, nsmul_eq_mul]

/-- Deleting an occupied vertex injects into configurations where it is absent, bounding the
marginal occupation probability by $\lambda / (1 + \lambda)$. -/
theorem hardCoreOccProb_le (G : SimpleGraph V) {lam : ℝ} (hlam : 0 ≤ lam) (v : V) :
    hardCoreOccProb G lam v ≤ lam / (1 + lam) := by
  classical
  have hZ := partitionFun_pos G hlam
  have h1lam : 0 < 1 + lam := by linarith
  rw [hardCoreOccProb_eq_filter, div_le_div_iff₀ hZ h1lam, partitionFun_def]
  have hsplit : (∑ J ∈ G.indepFinsets, lam ^ J.card) =
      (∑ J ∈ G.indepFinsets with v ∈ J, lam ^ J.card) +
        (∑ J ∈ G.indepFinsets with v ∉ J, lam ^ J.card) :=
    (Finset.sum_filter_add_sum_filter_not G.indepFinsets (fun J ↦ v ∈ J) _).symm
  have hinj : (∑ J ∈ G.indepFinsets with v ∈ J, lam ^ J.card) ≤
      lam * ∑ J ∈ G.indepFinsets with v ∉ J, lam ^ J.card := by
    rw [Finset.mul_sum]
    have hmap : (G.indepFinsets.filter fun J ↦ v ∈ J).image (fun J ↦ J.erase v) ⊆
        G.indepFinsets.filter fun J ↦ v ∉ J := by
      intro K hK
      rcases Finset.mem_image.mp hK with ⟨J, hJ, rfl⟩
      rw [Finset.mem_filter, G.mem_indepFinsets] at hJ ⊢
      exact ⟨hJ.1.mono (fun x hx ↦ Finset.mem_of_mem_erase hx), Finset.notMem_erase v J⟩
    have hinj_on : Set.InjOn (fun J : Finset V ↦ J.erase v)
        (G.indepFinsets.filter fun J ↦ v ∈ J) := by
      intro J₁ hJ₁ J₂ hJ₂ heq
      have hv₁ : v ∈ J₁ := (Finset.mem_filter.mp hJ₁).2
      have hv₂ : v ∈ J₂ := (Finset.mem_filter.mp hJ₂).2
      have heq' : J₁.erase v = J₂.erase v := heq
      rw [← Finset.insert_erase hv₁, ← Finset.insert_erase hv₂, heq']
    have himg := Finset.sum_image (f := fun K : Finset V ↦ lam * lam ^ K.card) hinj_on
    calc
      (∑ J ∈ G.indepFinsets with v ∈ J, lam ^ J.card) =
          ∑ J ∈ G.indepFinsets with v ∈ J, lam * lam ^ (J.erase v).card := by
        refine Finset.sum_congr rfl fun J hJ ↦ ?_
        have hv : v ∈ J := (Finset.mem_filter.mp hJ).2
        rw [← Finset.card_erase_add_one hv, pow_succ']
      _ = ∑ K ∈ (G.indepFinsets.filter fun J ↦ v ∈ J).image (fun J ↦ J.erase v),
            lam * lam ^ K.card := himg.symm
      _ ≤ ∑ K ∈ G.indepFinsets with v ∉ K, lam * lam ^ K.card :=
        Finset.sum_le_sum_of_subset_of_nonneg hmap fun _ _ _ ↦
          mul_nonneg hlam (pow_nonneg hlam _)
  rw [hsplit]
  linarith

/-- Absence probability lower bound
$\mathbb{P}_\lambda(I \cap A = \emptyset) \ge (1 + \lambda)^{-|A|}$ for any finite vertex set
$A$. -/
theorem absence_prob_ge (G : SimpleGraph V) {lam : ℝ} (hlam : 0 ≤ lam) (A : Finset V) :
    ((1 + lam) ^ A.card)⁻¹ ≤ hardCoreAbsentProb G lam (A : Set V) := by
  classical
  rw [hardCoreAbsentProb_eq_filter]
  have hZ := partitionFun_pos G hlam
  have h1lam : 0 < (1 + lam) ^ A.card := pow_pos (by linarith) A.card
  rw [inv_le_iff_one_le_mul₀ h1lam, div_mul_eq_mul_div, one_le_div hZ, partitionFun_def]
  have hstep : ∀ B : Finset V,
      (∑ J ∈ G.indepFinsets, lam ^ J.card) ≤
        (1 + lam) ^ B.card * ∑ J ∈ G.indepFinsets with Disjoint J B, lam ^ J.card := by
    intro B
    induction B using Finset.induction with
    | empty => simp
    | @insert v B hv ih =>
      rw [Finset.card_insert_of_notMem hv, pow_succ']
      suffices hrec : (∑ J ∈ G.indepFinsets with Disjoint J B, lam ^ J.card) ≤
          (1 + lam) * ∑ J ∈ G.indepFinsets with Disjoint J (insert v B), lam ^ J.card by
        calc
          (∑ J ∈ G.indepFinsets, lam ^ J.card) ≤
              (1 + lam) ^ B.card * ∑ J ∈ G.indepFinsets with Disjoint J B, lam ^ J.card := ih
          _ ≤ (1 + lam) ^ B.card *
                ((1 + lam) * ∑ J ∈ G.indepFinsets with Disjoint J (insert v B), lam ^ J.card) :=
              mul_le_mul_of_nonneg_left hrec (pow_nonneg (by linarith) _)
          _ = (1 + lam) * (1 + lam) ^ B.card *
                ∑ J ∈ G.indepFinsets with Disjoint J (insert v B), lam ^ J.card := by ring
      have hpart : (G.indepFinsets.filter fun J ↦ Disjoint J B) =
          (G.indepFinsets.filter fun J ↦ Disjoint J B ∧ v ∈ J) ∪
            (G.indepFinsets.filter fun J ↦ Disjoint J (insert v B)) := by
        ext J; simp [Finset.disjoint_insert_right]; tauto
      have hdisj_union : Disjoint
          (G.indepFinsets.filter fun J ↦ Disjoint J B ∧ v ∈ J)
          (G.indepFinsets.filter fun J ↦ Disjoint J (insert v B)) := by
        rw [Finset.disjoint_filter]
        intro J _ h1 h2
        exact (Finset.disjoint_insert_right.mp h2).1 h1.2
      rw [hpart, Finset.sum_union hdisj_union, one_add_mul, add_comm]
      gcongr
      rw [Finset.mul_sum]
      have hmap : (G.indepFinsets.filter fun J ↦ Disjoint J B ∧ v ∈ J).image
          (fun J ↦ J.erase v) ⊆ G.indepFinsets.filter fun J ↦ Disjoint J (insert v B) := by
        intro K hK
        rcases Finset.mem_image.mp hK with ⟨J, hJ, rfl⟩
        rw [Finset.mem_filter, G.mem_indepFinsets] at hJ ⊢
        refine ⟨hJ.1.mono (fun x hx ↦ Finset.mem_of_mem_erase hx), ?_⟩
        rw [Finset.disjoint_insert_right]
        exact ⟨Finset.notMem_erase v J, hJ.2.1.mono_left (Finset.erase_subset v J)⟩
      have hinj_on : Set.InjOn (fun J : Finset V ↦ J.erase v)
          (G.indepFinsets.filter fun J ↦ Disjoint J B ∧ v ∈ J) := by
        intro J₁ hJ₁ J₂ hJ₂ heq
        have hv₁ := (Finset.mem_filter.mp hJ₁).2.2
        have hv₂ := (Finset.mem_filter.mp hJ₂).2.2
        have heq' : J₁.erase v = J₂.erase v := heq
        rw [← Finset.insert_erase hv₁, ← Finset.insert_erase hv₂, heq']
      have himg := Finset.sum_image (f := fun K : Finset V ↦ lam * lam ^ K.card) hinj_on
      calc
        (∑ J ∈ G.indepFinsets with Disjoint J B ∧ v ∈ J, lam ^ J.card) =
            ∑ J ∈ G.indepFinsets with Disjoint J B ∧ v ∈ J, lam * lam ^ (J.erase v).card := by
          refine Finset.sum_congr rfl fun J hJ ↦ ?_
          rw [← Finset.card_erase_add_one (Finset.mem_filter.mp hJ).2.2, pow_succ']
        _ = ∑ K ∈ (G.indepFinsets.filter fun J ↦ Disjoint J B ∧ v ∈ J).image (fun J ↦ J.erase v),
              lam * lam ^ K.card := himg.symm
        _ ≤ ∑ K ∈ G.indepFinsets with Disjoint K (insert v B), lam * lam ^ K.card :=
          Finset.sum_le_sum_of_subset_of_nonneg hmap fun _ _ _ ↦
            mul_nonneg hlam (pow_nonneg hlam _)
  simpa [mul_comm] using hstep A

end Moments

end Papers.arxiv_2609_20961
