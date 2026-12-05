module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet Faruk Saz, Duo Xu, Faramarz Fekri,
   "Goal-Oriented Logic-based Semantic Communication for Neuro-Symbolic Reasoning with
   Applications onto Autonomous Driving", arXiv:2608.00878 (v1),
   https://arxiv.org/abs/2608.00878. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00878.DirichletLayer
public import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Probability.Distributions.Beta.Basic
public import TauCeti.Probability.Distributions.PoissonBinomial.Basic

/-!
# Random-Support Marginal Evidence, Existence Dial Updates, and Soft Counts

This module formalizes Sections IV-D, IV-E, and IV-F (plus the exact posterior generalization
falsification identity from Section IV-C) of *Goal-Oriented Logic-based Semantic Communication
for Neuro-Symbolic Reasoning with Applications onto Autonomous Driving* (`arXiv:2608.00878v1`):

1. **Section IV-D**: Singular sentences and marginal probability
   of evidence under the random-support Dirichlet-Categorical model, integral derivation from
   `supportDirichletMeasure`, width-grouped likelihoods, Poisson-Binomial factorization on
   unobserved Q-sentence types, expectation against `TauCeti.Probability.poissonBinomialMeasure`,
   the mean-support-width decoupled approximation, exact posterior mean support width, and exact
   posterior generalization probability with falsification.
2. **Section IV-E**: Evidence-conditioned posterior existence dials,
   certainty of observed types, the Beta integral derivation, product formula, monotonicity,
   continuity, and asymptotic decay of the active unobserved probability $q_M$, Bayes dial updates
   for unobserved types, the three-group mean support width decomposition, and the self-consistent
   mean support width update operator with fixed-point existence and monotone iterate convergence
   (Remark 1).
3. **Section IV-F**: Expectation-maximization (EM) responsibilities
   and soft observation counts for incomplete evidence cubes, the symmetric equal-split
   responsibility approximation, implicated Q-sentence types, and the soft-count marginal evidence
   probability extending the integer-count formula.

## Source correspondence

| Source tag / location | Lean declaration |
| :--- | :--- |
| Sec. IV-D, `\mathcal{O}`, `\mathcal{U}` | `observedTypes`, `unobservedTypes` |
|  | `widthLikelihood`, `widthLikelihood_eq_prod_support` |
|  | `supportSequenceLikelihood`, `condEvidenceLikelihood` |
|  | `integral_supportSequenceLikelihood_eq_condEvidenceLikelihood` |
|  | `supportPriorProb_eq_poissonBinomialWeight`, `marginalEvidenceProb` |
|  | `marginalEvidenceProb_eq_sum_integral_supportDirichletMeasure` |
|  | `supportWidthMass`, `marginalEvidenceProb_eq_sum_width` |
|  | `unobservedPoissonBinomialPMF` |
|  | `supportWidthMass_eq_mul_poissonBinomial` |
|  | `marginalEvidenceProb_eq_poissonBinomial_sum` |
|  | `marginalEvidenceProb_eq_integral_poissonBinomialMeasure` |
|  | `meanWidthEvidenceProb` |
|  | `sum_poissonBinomial_const_width_eq_meanWidthEvidenceProb` |
| Sec. IV-C, lines 814--815 | `exactPosteriorGeneralizationProb` |
| Sec. IV-C, lines 814--815 | `exactPosteriorGeneralizationProb_eq_zero_of_not_disjoint` |
| Sec. IV-D, line 920 | `exactPosteriorMeanSupportWidth` |
| Sec. IV-D, line 920 | `exactPosteriorMeanSupportWidth_eq_sum_exactPosteriorExistenceProb` |
| Sec. IV-E, lines 943--960 | `exactPosteriorExistenceProb` |
| Sec. IV-E, lines 954--960 | `exactPosteriorExistenceProb_of_mem_observedTypes` |
|  | `activeUnobservedProb`, `activeUnobservedProb_eq_prod_range` |
|  | `strictAnti_activeUnobservedProb`, `monotoneOn_activeUnobservedProb_div` |
|  | `continuousOn_activeUnobservedProb_div` |
|  | `integral_one_sub_pow_betaMeasure_eq_activeUnobservedProb` |
|  | `integral_one_sub_eval_pow_supportDirichletMeasure` |
|  | `tendsto_activeUnobservedProb_atTop` |
|  | `posteriorExistenceDial`, `strictAnti_posteriorExistenceDial` |
|  | `tendsto_posteriorExistenceDial_atTop` |
|  | `updatedDials`, `sum_updatedDials_eq_three_group` |
|  | `meanSupportUpdateStep` |
|  | `meanSupportUpdateStep_eq_three_group` |
|  | `meanSupportUpdateStep_mem_Icc` |
|  | `monotoneOn_meanSupportUpdateStep` |
|  | `continuousOn_meanSupportUpdateStep` |
|  | `exists_fixedPoint_meanSupportUpdateStep` |
|  | `exists_tendsto_iterate_meanSupportUpdateStep` |
|  | `emResponsibility`, `emSoftCount` |
|  | `sum_emResponsibility`, `sum_emSoftCount` |
|  | `equalSplitResponsibility`, `equalSplitSoftCount` |
|  | `emResponsibility_const_eq_equalSplit`, `sum_equalSplitSoftCount` |
|  | `equalSplitSoftCount_singleton` |
| Sec. IV-F, `\widetilde{\mathcal{O}}` | `implicatedTypes`, `implicatedTypes_eq_biUnion` |
|  | `softMarginalEvidenceProb` |
|  | `softMarginalEvidenceProb_natCast_eq_meanWidthEvidenceProb` |
-/

public section

noncomputable section

namespace Papers.arxiv_2608_00878

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

variable {ι : Type*}

/-! ### Section IV-D: Singular Sentences and Marginal Probability of Evidence -/

/-- The finite set of Q-sentence types observed at least once in the evidence count vector `m`. -/
def observedTypes [Fintype ι] (m : ι → ℕ) : Finset ι :=
  Finset.univ.filter (fun i ↦ 0 < m i)

/-- The finite set of Q-sentence types with zero count in the evidence count vector `m`. -/
def unobservedTypes [Fintype ι] (m : ι → ℕ) : Finset ι :=
  Finset.univ.filter (fun i ↦ m i = 0)

/-- Membership in `observedTypes m` holds if and only if the observation count is positive. -/
@[simp]
theorem mem_observedTypes [Fintype ι] (m : ι → ℕ) (i : ι) :
    i ∈ observedTypes m ↔ 0 < m i := by
  simp [observedTypes]

/-- Membership in `unobservedTypes m` holds if and only if the observation count is zero. -/
@[simp]
theorem mem_unobservedTypes [Fintype ι] (m : ι → ℕ) (i : ι) :
    i ∈ unobservedTypes m ↔ m i = 0 := by
  simp [unobservedTypes]

/-- A Q-sentence type is not observed if and only if it belongs to `unobservedTypes m`. -/
theorem notMem_observedTypes_iff [Fintype ι] (m : ι → ℕ) (i : ι) :
    i ∉ observedTypes m ↔ i ∈ unobservedTypes m := by
  simp [Nat.pos_iff_ne_zero]

/-- The complement of `observedTypes m` in the type universe is `unobservedTypes m`. -/
@[simp]
theorem compl_observedTypes [Fintype ι] [DecidableEq ι] (m : ι → ℕ) :
    (observedTypes m)ᶜ = unobservedTypes m := by
  ext i
  simp [Nat.pos_iff_ne_zero]

/-- The observed and unobserved Q-sentence type sets are disjoint. -/
theorem disjoint_observedTypes_unobservedTypes [Fintype ι] (m : ι → ℕ) :
    Disjoint (observedTypes m) (unobservedTypes m) := by
  rw [Finset.disjoint_left]
  intro i hi hu
  rw [mem_observedTypes] at hi
  rw [mem_unobservedTypes] at hu
  exact hi.ne' hu

/-- The union of the observed and unobserved Q-sentence type sets is the full type universe. -/
theorem observedTypes_union_unobservedTypes [Fintype ι] [DecidableEq ι] (m : ι → ℕ) :
    observedTypes m ∪ unobservedTypes m = Finset.univ := by
  rw [← compl_observedTypes, Finset.union_compl]

/-- The cardinalities of the observed and unobserved type sets sum to the total number of types. -/
theorem card_observedTypes_add_card_unobservedTypes [Fintype ι] (m : ι → ℕ) :
    (observedTypes m).card + (unobservedTypes m).card = Fintype.card ι := by
  classical
  rw [← Finset.card_union_of_disjoint (disjoint_observedTypes_unobservedTypes m),
    observedTypes_union_unobservedTypes, Finset.card_univ]

/-- The number of unobserved Q-sentence types is the total number of types minus the number of
observed types. -/
theorem card_unobservedTypes [Fintype ι] (m : ι → ℕ) :
    (unobservedTypes m).card = Fintype.card ι - (observedTypes m).card := by
  have h := card_observedTypes_add_card_unobservedTypes m
  omega

/-- The conditional Dirichlet-Categorical evidence likelihood for a support of width `w`,
evaluated as a product over the observed Q-sentence types. -/
def widthLikelihood [Fintype ι] (lam : ℝ) (M : ℕ) (m : ι → ℕ) (w : ℕ) : ℝ :=
  (Real.Gamma lam / Real.Gamma (lam + M)) *
    ∏ i ∈ observedTypes m,
      (Real.Gamma ((m i : ℝ) + lam / (w : ℝ)) / Real.Gamma (lam / (w : ℝ)))

/-- For any compatible support `S` containing `observedTypes m` with positive concentration `lam`
and positive support cardinality, the product in `widthLikelihood` over `observedTypes m` equals
the product over all `i ∈ S`, because unobserved permitted types have `m i = 0` and contribute
`Γ(λ / |S|) / Γ(λ / |S|) = 1`. -/
theorem widthLikelihood_eq_prod_support [Fintype ι] (lam : ℝ) (M : ℕ) (m : ι → ℕ)
    (S : Finset ι) (hO : observedTypes m ⊆ S) (hlam : 0 < lam) (hS : 0 < S.card) :
    widthLikelihood lam M m S.card =
      (Real.Gamma lam / Real.Gamma (lam + M)) *
        ∏ i ∈ S,
          (Real.Gamma ((m i : ℝ) + lam / (S.card : ℝ)) /
            Real.Gamma (lam / (S.card : ℝ))) := by
  unfold widthLikelihood
  congr 1
  refine Finset.prod_subset hO ?_
  intro i _ hiO
  rw [notMem_observedTypes_iff, mem_unobservedTypes] at hiO
  have hdiv : 0 < lam / (S.card : ℝ) := div_pos hlam (Nat.cast_pos.mpr hS)
  have hΓ : Real.Gamma (lam / (S.card : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos hdiv).ne'
  rw [hiO, Nat.cast_zero, zero_add, div_self hΓ]

/-- Conditional categorical likelihood `∏ i, θ_i^{m_i}` of counts `m` under a frequency vector
`θ` supported on `S` (extended by `0` outside `S`, cf. ). -/
def supportSequenceLikelihood [Fintype ι] [DecidableEq ι] (S : Finset ι) (m : ι → ℕ)
    (θ : EuclideanSpace ℝ S) : ℝ :=
  ∏ i : ι, (if h : i ∈ S then θ ⟨i, h⟩ else 0) ^ m i

/-- The conditional probability of evidence counts `m` given a candidate support `S`. -/
def condEvidenceLikelihood [Fintype ι] [DecidableEq ι]
    (lam : ℝ) (M : ℕ) (m : ι → ℕ) (S : Finset ι) : ℝ :=
  if observedTypes m ⊆ S then widthLikelihood lam M m S.card else 0

/-- Exact Dirichlet-Categorical integral derivation of : integrating the
conditional categorical likelihood `supportSequenceLikelihood S m` against
`supportDirichletMeasure S lam` equals `condEvidenceLikelihood lam M m S`. -/
theorem integral_supportSequenceLikelihood_eq_condEvidenceLikelihood
    [Fintype ι] [DecidableEq ι] {lam : ℝ} (hlam : 0 < lam) {M : ℕ} (m : ι → ℕ)
    (hM : ∑ i : ι, m i = M) {S : Finset ι} (hS : S.Nonempty) :
    ∫ θ, supportSequenceLikelihood S m θ ∂supportDirichletMeasure S lam =
      condEvidenceLikelihood lam M m S := by
  by_cases hO : observedTypes m ⊆ S
  · have hfun : supportSequenceLikelihood S m = fun θ ↦ ∏ j : S, θ j ^ m j.1 := by
      ext θ
      unfold supportSequenceLikelihood
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ i ∈ S)]
      have hnot : (∏ i ∈ Finset.univ.filter (fun i ↦ ¬i ∈ S),
          (if h : i ∈ S then θ ⟨i, h⟩ else 0) ^ m i) = 1 := by
        refine Finset.prod_eq_one fun i hi ↦ ?_
        rw [Finset.mem_filter] at hi
        have hm0 : m i = 0 := (mem_unobservedTypes m i).1
          ((notMem_observedTypes_iff m i).1 fun hmem ↦ hi.2 (hO hmem))
        simp [hi.2, hm0]
      rw [hnot, mul_one]
      have hfilter : Finset.univ.filter (fun i : ι ↦ i ∈ S) = S := by ext i; simp
      rw [hfilter, ← Finset.prod_coe_sort S]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [j.2]
    have hsum_m : ∑ j : S, (m j.1 : ℝ) = (M : ℝ) := by
      rw [← Nat.cast_sum, Finset.sum_coe_sort S m]
      have hsub : ∑ i ∈ S, m i = ∑ i : ι, m i := by
        refine Finset.sum_subset (Finset.subset_univ S) fun i _ hiS ↦ ?_
        exact (mem_unobservedTypes m i).1
          ((notMem_observedTypes_iff m i).1 fun hmem ↦ hiS (hO hmem))
      rw [hsub, hM]
    rw [hfun, integral_prod_pow_supportDirichletMeasure hS hlam (fun j : S ↦ m j.1),
      hsum_m, condEvidenceLikelihood, ite_eq_left hO,
      widthLikelihood_eq_prod_support lam M m S hO hlam hS.card_pos]
    congr 1
    rw [← Finset.prod_coe_sort S]
  · obtain ⟨i₀, hi₀O, hi₀S⟩ := Finset.not_subset.mp hO
    have hm0 : m i₀ ≠ 0 := ((mem_observedTypes m i₀).1 hi₀O).ne'
    have hzero : ∀ θ : EuclideanSpace ℝ S, supportSequenceLikelihood S m θ = 0 := fun θ ↦
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀S, zero_pow hm0])
    simp [hzero, condEvidenceLikelihood, hO]

/-- When the existence dials take values in `unitInterval`, `supportPriorProb` agrees with
`TauCeti.Probability.poissonBinomialWeight`. -/
theorem supportPriorProb_eq_poissonBinomialWeight [Fintype ι] [DecidableEq ι]
    (p : ι → unitInterval) (S : Finset ι) :
    supportPriorProb (fun i ↦ (p i : ℝ)) S =
      (TauCeti.Probability.poissonBinomialWeight p S : ℝ) := by
  rw [supportPriorProb_def, TauCeti.Probability.poissonBinomialWeight_def]
  push_cast
  simp [unitInterval.coe_symm_eq]

/-- The exact marginal probability of evidence counts `m` obtained by averaging the conditional
Dirichlet-Categorical likelihood over all candidate supports `S`. -/
def marginalEvidenceProb [Fintype ι] [DecidableEq ι]
    (ρ : ι → ℝ) (lam : ℝ) (M : ℕ) (m : ι → ℕ) : ℝ :=
  ∑ S : Finset ι, supportPriorProb ρ S * condEvidenceLikelihood lam M m S

/-- Two-layer generative representation of : for any positive sample size
`0 < M`, `marginalEvidenceProb` equals the support-weighted average of the Dirichlet-Categorical
integral over all nonempty supports `S`. -/
theorem marginalEvidenceProb_eq_sum_integral_supportDirichletMeasure
    [Fintype ι] [DecidableEq ι] (ρ : ι → ℝ) {lam : ℝ} (hlam : 0 < lam) {M : ℕ}
    (hMpos : 0 < M) (m : ι → ℕ) (hM : ∑ i : ι, m i = M) :
    marginalEvidenceProb ρ lam M m =
      ∑ S : Finset ι with S.Nonempty,
        supportPriorProb ρ S *
          ∫ θ, supportSequenceLikelihood S m θ ∂supportDirichletMeasure S lam := by
  have hOne : (observedTypes m).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hm0 : ∀ i : ι, m i = 0 := fun i ↦ by
      have : i ∉ observedTypes m := by rw [hemp]; simp
      exact (mem_unobservedTypes m i).1 ((notMem_observedTypes_iff m i).1 this)
    have hsum0 : ∑ i : ι, m i = 0 := Finset.sum_eq_zero fun i _ ↦ hm0 i
    omega
  unfold marginalEvidenceProb
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hS : S.Nonempty
  · rw [ite_eq_left hS, integral_supportSequenceLikelihood_eq_condEvidenceLikelihood hlam m hM hS]
  · rw [ite_eq_right hS]
    have hnot : ¬ observedTypes m ⊆ S := by
      intro hsub
      exact hS (hOne.mono hsub)
    simp [condEvidenceLikelihood, hnot]

/-- The prior probability mass of all compatible supports of cardinality `w` containing the
observed types `observedTypes m`. -/
def supportWidthMass [Fintype ι] [DecidableEq ι]
    (ρ : ι → ℝ) (m : ι → ℕ) (w : ℕ) : ℝ :=
  ∑ S : Finset ι with S.card = w ∧ observedTypes m ⊆ S, supportPriorProb ρ S

/-- Grouping candidate supports by their cardinality `w` decomposes the marginal evidence
probability into a sum from `r = (observedTypes m).card` to `K = Fintype.card ι`. -/
theorem marginalEvidenceProb_eq_sum_width [Fintype ι] [DecidableEq ι]
    (ρ : ι → ℝ) (lam : ℝ) (M : ℕ) (m : ι → ℕ) :
    marginalEvidenceProb ρ lam M m =
      ∑ w ∈ Finset.Icc (observedTypes m).card (Fintype.card ι),
        widthLikelihood lam M m w * supportWidthMass ρ m w := by
  unfold marginalEvidenceProb condEvidenceLikelihood supportWidthMass
  have hfilter :
      ∑ S : Finset ι,
          supportPriorProb ρ S *
            (if observedTypes m ⊆ S then widthLikelihood lam M m S.card else 0) =
        ∑ S : Finset ι with observedTypes m ⊆ S,
          widthLikelihood lam M m S.card * supportPriorProb ρ S := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    split_ifs <;> ring
  rw [hfilter]
  have hmaps :
      ∀ S ∈ Finset.univ.filter (fun S : Finset ι ↦ observedTypes m ⊆ S),
        S.card ∈ Finset.Icc (observedTypes m).card (Fintype.card ι) := by
    intro S hS
    rw [Finset.mem_filter] at hS
    rw [Finset.mem_Icc]
    exact ⟨Finset.card_le_card hS.2, S.card_le_univ⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Finset.mul_sum, Finset.filter_filter]
  refine Finset.sum_congr ?_ fun S hS ↦ ?_
  · ext S
    simp [and_comm]
  · rw [Finset.mem_filter] at hS
    rw [hS.2.1]

/-- The Poisson-Binomial probability mass function of the number of active unobserved Q-sentence
types in `unobservedTypes m`. -/
def unobservedPoissonBinomialPMF [Fintype ι] [DecidableEq ι]
    (ρ : ι → ℝ) (m : ι → ℕ) (y : ℕ) : ℝ :=
  ∑ A ∈ (unobservedTypes m).powersetCard y,
    (∏ i ∈ A, ρ i) * ∏ i ∈ unobservedTypes m \ A, (1 - ρ i)

/-- The Poisson-Binomial PMF on unobserved types coincides with the singleton real measure of
`TauCeti.Probability.poissonBinomialMeasure` on the subtype `unobservedTypes m`. -/
theorem poissonBinomialMeasure_real_singleton_eq_unobservedPoissonBinomialPMF
    [Fintype ι] [DecidableEq ι] (m : ι → ℕ)
    (p : unobservedTypes m → unitInterval) (y : ℕ) :
    (TauCeti.Probability.poissonBinomialMeasure p).real {y} =
      unobservedPoissonBinomialPMF
        (fun i ↦ if h : i ∈ unobservedTypes m then (p ⟨i, h⟩ : ℝ) else 0) m y := by
  rw [TauCeti.Probability.poissonBinomialMeasure_real_singleton, unobservedPoissonBinomialPMF]
  let emb : unobservedTypes m ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  have huniv : (Finset.univ : Finset (unobservedTypes m)).map emb = unobservedTypes m := by
    ext i
    simp [emb]
  have hrhs :
      (unobservedTypes m).powersetCard y =
        ((Finset.univ : Finset (unobservedTypes m)).powersetCard y).map
          (Finset.mapEmbedding emb).toEmbedding := by
    rw [← Finset.powersetCard_map, huniv]
  rw [hrhs, Finset.sum_map]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [TauCeti.Probability.poissonBinomialWeight_def]
  push_cast
  have hmap : (Finset.mapEmbedding emb).toEmbedding s = s.map emb := rfl
  rw [hmap]
  congr 1
  · rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [emb, j.2]
  · have hdiff : unobservedTypes m \ s.map emb = sᶜ.map emb := by
      calc
        unobservedTypes m \ s.map emb =
            (Finset.univ : Finset (unobservedTypes m)).map emb \ s.map emb := by
          rw [huniv]
        _ = sᶜ.map emb := by
          rw [← Finset.map_sdiff, Finset.compl_eq_univ_sdiff]
    rw [hdiff, Finset.prod_map]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [emb, j.2, unitInterval.coe_symm_eq]

/-- The Poisson-Binomial probabilities over the possible numbers `y ∈ [0, |U|]` of active
unobserved types sum to one. -/
theorem sum_unobservedPoissonBinomialPMF [Fintype ι] [DecidableEq ι]
    (ρ : ι → ℝ) (m : ι → ℕ) :
    ∑ y ∈ Finset.range ((unobservedTypes m).card + 1),
      unobservedPoissonBinomialPMF ρ m y = 1 := by
  unfold unobservedPoissonBinomialPMF
  simp_rw [Finset.powersetCard_eq_filter]
  have hmaps :
      ∀ A ∈ (unobservedTypes m).powerset,
        A.card ∈ Finset.range ((unobservedTypes m).card + 1) := by
    intro A hA
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Finset.card_le_card (Finset.mem_powerset.mp hA)
  rw [Finset.sum_fiberwise_of_maps_to hmaps, ← Finset.prod_add]
  simp

/-- For any width `w ≥ (observedTypes m).card`, the compatible support-width probability mass
factors into the product of the observed inclusion probabilities times the Poisson-Binomial mass
of `w - (observedTypes m).card` active unobserved types. -/
theorem supportWidthMass_eq_mul_poissonBinomial [Fintype ι] [DecidableEq ι]
    (ρ : ι → ℝ) (m : ι → ℕ) {w : ℕ} (hw : (observedTypes m).card ≤ w) :
    supportWidthMass ρ m w =
      (∏ i ∈ observedTypes m, ρ i) *
        unobservedPoissonBinomialPMF ρ m (w - (observedTypes m).card) := by
  unfold supportWidthMass unobservedPoissonBinomialPMF
  simp_rw [supportPriorProb_def]
  rw [Finset.mul_sum]
  refine Finset.sum_bij'
    (fun S _ ↦ S \ observedTypes m)
    (fun A _ ↦ observedTypes m ∪ A)
    ?_ ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_filter] at hS
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro i hi
      rw [Finset.mem_sdiff] at hi
      exact (notMem_observedTypes_iff m i).mp hi.2
    · rw [Finset.card_sdiff_of_subset hS.2.2, hS.2.1]
  · intro A hA
    rw [Finset.mem_powersetCard] at hA
    have hdisj : Disjoint (observedTypes m) A :=
      Disjoint.mono_right hA.1 (disjoint_observedTypes_unobservedTypes m)
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, Finset.subset_union_left⟩
    rw [Finset.card_union_of_disjoint hdisj, hA.2, Nat.add_sub_of_le hw]
  · intro S hS
    rw [Finset.mem_filter] at hS
    exact Finset.union_sdiff_of_subset hS.2.2
  · intro A hA
    rw [Finset.mem_powersetCard] at hA
    have hdisj : Disjoint (observedTypes m) A :=
      Disjoint.mono_right hA.1 (disjoint_observedTypes_unobservedTypes m)
    exact Finset.union_sdiff_cancel_left hdisj
  · intro S hS
    rw [Finset.mem_filter] at hS
    have hunion : observedTypes m ∪ (S \ observedTypes m) = S :=
      Finset.union_sdiff_of_subset hS.2.2
    have hdisj : Disjoint (observedTypes m) (S \ observedTypes m) :=
      Finset.disjoint_sdiff
    have hprod :
        ∏ i ∈ S, ρ i =
          (∏ i ∈ observedTypes m, ρ i) * ∏ i ∈ S \ observedTypes m, ρ i := by
      conv_lhs => rw [← hunion]
      exact Finset.prod_union hdisj
    have hcompl : Sᶜ = unobservedTypes m \ (S \ observedTypes m) := by
      ext i
      simp only [Finset.mem_compl, Finset.mem_sdiff, ← notMem_observedTypes_iff]
      constructor
      · intro hiS
        exact ⟨fun hiO ↦ hiS (hS.2.2 hiO), fun h ↦ hiS h.1⟩
      · rintro ⟨hiU, hnot⟩ hiS
        exact hnot ⟨hiS, hiU⟩
    rw [hprod, hcompl, mul_assoc]

/-- The exact marginal probability of evidence written as a sum over the number `y` of active
unobserved Q-sentence types weighted by `unobservedPoissonBinomialPMF`. -/
theorem marginalEvidenceProb_eq_poissonBinomial_sum [Fintype ι] [DecidableEq ι]
    (ρ : ι → ℝ) (lam : ℝ) (M : ℕ) (m : ι → ℕ) :
    marginalEvidenceProb ρ lam M m =
      (∏ i ∈ observedTypes m, ρ i) *
        ∑ y ∈ Finset.range (Fintype.card ι - (observedTypes m).card + 1),
          unobservedPoissonBinomialPMF ρ m y *
            widthLikelihood lam M m ((observedTypes m).card + y) := by
  rw [marginalEvidenceProb_eq_sum_width, Finset.mul_sum]
  have hcard : (observedTypes m).card ≤ Fintype.card ι := Finset.card_le_univ _
  refine Finset.sum_bij'
    (fun w _ ↦ w - (observedTypes m).card)
    (fun y _ ↦ (observedTypes m).card + y)
    ?_ ?_ ?_ ?_ ?_
  · intro w hw
    rw [Finset.mem_Icc] at hw
    rw [Finset.mem_range, Nat.lt_succ_iff]
    omega
  · intro y hy
    rw [Finset.mem_range, Nat.lt_succ_iff] at hy
    rw [Finset.mem_Icc]
    omega
  · intro w hw
    rw [Finset.mem_Icc] at hw
    omega
  · intro y _
    omega
  · intro w hw
    rw [Finset.mem_Icc] at hw
    rw [supportWidthMass_eq_mul_poissonBinomial ρ m hw.1,
      Nat.add_sub_of_le hw.1]
    ring

/-- The exact marginal probability of evidence expressed as the expectation of the conditional
width likelihood against `TauCeti.Probability.poissonBinomialMeasure` on the unobserved types. -/
theorem marginalEvidenceProb_eq_integral_poissonBinomialMeasure
    [Fintype ι] [DecidableEq ι] (p : ι → unitInterval) (lam : ℝ) (M : ℕ) (m : ι → ℕ) :
    marginalEvidenceProb (fun i ↦ (p i : ℝ)) lam M m =
      (∏ i ∈ observedTypes m, (p i : ℝ)) *
        ∫ y, widthLikelihood lam M m ((observedTypes m).card + y)
          ∂TauCeti.Probability.poissonBinomialMeasure
            (fun j : unobservedTypes m ↦ p j.1) := by
  rw [marginalEvidenceProb_eq_poissonBinomial_sum]
  congr 1
  let pU : unobservedTypes m → unitInterval := fun j ↦ p j.1
  rw [TauCeti.Probability.integral_poissonBinomialMeasure]
  simp_rw [smul_eq_mul, ← card_unobservedTypes m]
  have hmaps :
      ∀ s ∈ (Finset.univ : Finset (Finset (unobservedTypes m))),
        s.card ∈ Finset.range ((unobservedTypes m).card + 1) := by
    intro s _
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact s.card_le_univ.trans_eq (Fintype.card_coe (unobservedTypes m))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hpmf :=
    poissonBinomialMeasure_real_singleton_eq_unobservedPoissonBinomialPMF m pU y
  rw [TauCeti.Probability.poissonBinomialMeasure_real_singleton,
    Finset.powersetCard_eq_filter, Finset.powerset_univ] at hpmf
  have heq :
      unobservedPoissonBinomialPMF
          (fun i ↦ if h : i ∈ unobservedTypes m then (pU ⟨i, h⟩ : ℝ) else 0) m y =
        unobservedPoissonBinomialPMF (fun i ↦ (p i : ℝ)) m y := by
    unfold unobservedPoissonBinomialPMF
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    have hAU : A ⊆ unobservedTypes m := (Finset.mem_powersetCard.mp hA).1
    congr 1
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp [pU, hAU hi]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hiU : i ∈ unobservedTypes m := (Finset.mem_sdiff.mp hi).1
      simp [pU, hiU]
  rw [heq] at hpmf
  rw [← hpmf, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mem_filter] at hs
  rw [hs.2]

/-- The mean-support-width decoupled approximation to the marginal probability of evidence,
obtained by replacing the random support width `r + J` with the mean support width `wBar`. -/
def meanWidthEvidenceProb [Fintype ι]
    (ρ : ι → ℝ) (lam wBar : ℝ) (M : ℕ) (m : ι → ℕ) : ℝ :=
  (∏ i ∈ observedTypes m, ρ i) *
    (Real.Gamma lam / Real.Gamma (lam + M)) *
    ∏ i ∈ observedTypes m,
      (Real.Gamma ((m i : ℝ) + lam / wBar) / Real.Gamma (lam / wBar))

/-- Replacing the width-dependent likelihood in the Poisson-Binomial sum by the constant-width
likelihood evaluated at `lam / wBar` yields `meanWidthEvidenceProb`, since the Poisson-Binomial
probabilities on `unobservedTypes m` sum to one. -/
theorem sum_poissonBinomial_const_width_eq_meanWidthEvidenceProb
    [Fintype ι] [DecidableEq ι] (ρ : ι → ℝ) (lam wBar : ℝ) (M : ℕ) (m : ι → ℕ) :
    (∏ i ∈ observedTypes m, ρ i) *
      ∑ y ∈ Finset.range (Fintype.card ι - (observedTypes m).card + 1),
        unobservedPoissonBinomialPMF ρ m y *
          ((Real.Gamma lam / Real.Gamma (lam + M)) *
            ∏ i ∈ observedTypes m,
              (Real.Gamma ((m i : ℝ) + lam / wBar) / Real.Gamma (lam / wBar))) =
      meanWidthEvidenceProb ρ lam wBar M m := by
  rw [← Finset.sum_mul, ← card_unobservedTypes m,
    sum_unobservedPoissonBinomialPMF, one_mul, meanWidthEvidenceProb, mul_assoc]

/-- The exact posterior probability of a generalization with forbidden Q-sentence set `F` given
evidence counts `m`, obtained by conditioning the random support `S` on `m`. -/
def exactPosteriorGeneralizationProb [Fintype ι] [DecidableEq ι]
    (ρ : ι → ℝ) (lam : ℝ) (M : ℕ) (m : ι → ℕ) (F : Finset ι) : ℝ :=
  (∑ S : Finset ι with Disjoint S F,
    supportPriorProb ρ S * condEvidenceLikelihood lam M m S) /
    marginalEvidenceProb ρ lam M m

/-- Logical falsification under the exact posterior (Section IV-C): if any observed Q-sentence type
lies in the forbidden set `F` (`¬ Disjoint (observedTypes m) F`), then every support disjoint from
`F` has zero conditional evidence likelihood and `exactPosteriorGeneralizationProb` vanishes. -/
theorem exactPosteriorGeneralizationProb_eq_zero_of_not_disjoint [Fintype ι] [DecidableEq ι]
    (ρ : ι → ℝ) (lam : ℝ) (M : ℕ) (m : ι → ℕ) {F : Finset ι}
    (h : ¬ Disjoint (observedTypes m) F) :
    exactPosteriorGeneralizationProb ρ lam M m F = 0 := by
  unfold exactPosteriorGeneralizationProb
  have hnum :
      (∑ S : Finset ι with Disjoint S F,
        supportPriorProb ρ S * condEvidenceLikelihood lam M m S) = 0 := by
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hdisj : Disjoint S F := (Finset.mem_filter.mp hS).2
    have hnot : ¬ observedTypes m ⊆ S := fun hsub ↦ h (hdisj.mono_left hsub)
    simp [condEvidenceLikelihood, hnot]
  rw [hnum, zero_div]

/-! ### Section IV-E: Updating the Existence Dials based on Evidence -/

/-- The exact posterior existence probability $\Pr(Z_i = 1 \mid e)$ of Q-sentence type `i`
given evidence counts `m`. -/
def exactPosteriorExistenceProb [Fintype ι] [DecidableEq ι]
    (ρ : ι → ℝ) (lam : ℝ) (M : ℕ) (m : ι → ℕ) (i : ι) : ℝ :=
  (∑ S : Finset ι with i ∈ S,
    supportPriorProb ρ S * condEvidenceLikelihood lam M m S) /
    marginalEvidenceProb ρ lam M m

/-- Any Q-sentence type `i ∈ observedTypes m` observed in the evidence has exact posterior
existence probability equal to `1` whenever the marginal evidence probability is nonzero. -/
theorem exactPosteriorExistenceProb_of_mem_observedTypes
    [Fintype ι] [DecidableEq ι] {ρ : ι → ℝ} {lam : ℝ} {M : ℕ} {m : ι → ℕ} {i : ι}
    (hi : i ∈ observedTypes m) (hZ : marginalEvidenceProb ρ lam M m ≠ 0) :
    exactPosteriorExistenceProb ρ lam M m i = 1 := by
  unfold exactPosteriorExistenceProb
  suffices hnum :
      (∑ S : Finset ι with i ∈ S,
        supportPriorProb ρ S * condEvidenceLikelihood lam M m S) =
        marginalEvidenceProb ρ lam M m by
    rw [hnum, div_self hZ]
  unfold marginalEvidenceProb
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hiS : i ∈ S
  · simp [hiS]
  · have hnot : ¬observedTypes m ⊆ S := fun hsub ↦ hiS (hsub hi)
    simp [hiS, condEvidenceLikelihood, hnot]

/-- The exact posterior mean support width $\bar w = \mathbb{E}[|\mathcal{S}| \mid e]$ given
evidence counts `m`. -/
def exactPosteriorMeanSupportWidth [Fintype ι] [DecidableEq ι]
    (ρ : ι → ℝ) (lam : ℝ) (M : ℕ) (m : ι → ℕ) : ℝ :=
  (∑ S : Finset ι, (S.card : ℝ) * (supportPriorProb ρ S * condEvidenceLikelihood lam M m S)) /
    marginalEvidenceProb ρ lam M m

/-- Linearity of expectation for the exact posterior support width:
$\mathbb{E}[|\mathcal{S}| \mid e] = \sum_i \Pr(Z_i = 1 \mid e)$. -/
theorem exactPosteriorMeanSupportWidth_eq_sum_exactPosteriorExistenceProb
    [Fintype ι] [DecidableEq ι] (ρ : ι → ℝ) (lam : ℝ) (M : ℕ) (m : ι → ℕ) :
    exactPosteriorMeanSupportWidth ρ lam M m =
      ∑ i : ι, exactPosteriorExistenceProb ρ lam M m i := by
  unfold exactPosteriorMeanSupportWidth exactPosteriorExistenceProb
  rw [← Finset.sum_div]
  congr 1
  calc
    ∑ S : Finset ι, (S.card : ℝ) * (supportPriorProb ρ S * condEvidenceLikelihood lam M m S) =
        ∑ S : Finset ι, ∑ _i ∈ S,
          (supportPriorProb ρ S * condEvidenceLikelihood lam M m S) := by
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ S : Finset ι, ∑ i : ι,
          if i ∈ S then supportPriorProb ρ S * condEvidenceLikelihood lam M m S else 0 := by
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp
    _ = ∑ i : ι, ∑ S : Finset ι,
          if i ∈ S then supportPriorProb ρ S * condEvidenceLikelihood lam M m S else 0 :=
      Finset.sum_comm
    _ = ∑ i : ι, ∑ S : Finset ι with i ∈ S,
          supportPriorProb ρ S * condEvidenceLikelihood lam M m S := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_filter]

/-- The probability $q_M = \Pr(m_i = 0 \mid Z_i = 1)$ that an active Q-sentence type remains
unobserved after `M` independent observations under the mean support width parameter `lamBar`. -/
def activeUnobservedProb (lam lamBar : ℝ) (M : ℕ) : ℝ :=
  (Real.Gamma lam * Real.Gamma (lam - lamBar + M)) /
    (Real.Gamma (lam - lamBar) * Real.Gamma (lam + M))

/-- The active unobserved probability `activeUnobservedProb lam lamBar M` equals the expectation
of `(1 - θ) ^ M` under the marginal coordinate Beta distribution
`ProbabilityTheory.betaMeasure lamBar (lam - lamBar)`. -/
theorem integral_one_sub_pow_betaMeasure_eq_activeUnobservedProb
    {lam lamBar : ℝ} (hBar : 0 < lamBar) (hlam : lamBar < lam) (M : ℕ) :
    ∫ θ, (1 - θ) ^ M ∂ProbabilityTheory.betaMeasure lamBar (lam - lamBar) =
      activeUnobservedProb lam lamBar M := by
  have hsub : 0 < lam - lamBar := sub_pos.mpr hlam
  have hBar0 : 0 < lamBar + (0 : ℝ) := by linarith
  have hsubM : 0 < lam - lamBar + (M : ℝ) :=
    add_pos_of_pos_of_nonneg hsub (Nat.cast_nonneg M)
  have hint :
      (fun θ : ℝ ↦ (1 - θ) ^ M) =
        fun θ : ℝ ↦ θ ^ (0 : ℝ) * (1 - θ) ^ (M : ℝ) := by
    ext θ
    rw [Real.rpow_zero, one_mul, Real.rpow_natCast]
  rw [hint,
    TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure hBar hsub hBar0 hsubM]
  rw [add_zero, ProbabilityTheory.beta, ProbabilityTheory.beta, activeUnobservedProb]
  have hlamPos : 0 < lam := hBar.trans hlam
  have hlamMPos : 0 < lam + (M : ℝ) :=
    add_pos_of_pos_of_nonneg hlamPos (Nat.cast_nonneg M)
  have hadd1 : lamBar + (lam - lamBar + (M : ℝ)) = lam + (M : ℝ) := by ring
  have hadd2 : lamBar + (lam - lamBar) = lam := by ring
  rw [hadd1, hadd2]
  have hΓBar : Real.Gamma lamBar ≠ 0 := (Real.Gamma_pos_of_pos hBar).ne'
  have hΓSub : Real.Gamma (lam - lamBar) ≠ 0 := (Real.Gamma_pos_of_pos hsub).ne'
  have hΓLam : Real.Gamma lam ≠ 0 := (Real.Gamma_pos_of_pos hlamPos).ne'
  have hΓLamM : Real.Gamma (lam + (M : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos hlamMPos).ne'
  field_simp

/-- Under `supportDirichletMeasure S lam` with `2 ≤ S.card` and `lam > 0`, the `M`-th moment of
`1 - θ i` equals `activeUnobservedProb lam (lam / |S|) M` via the Beta coordinate marginal. -/
theorem integral_one_sub_eval_pow_supportDirichletMeasure {S : Finset ι}
    (hS : 2 ≤ S.card) {lam : ℝ} (hlam : 0 < lam) (i : S) (M : ℕ) :
    ∫ θ, (1 - θ i) ^ M ∂supportDirichletMeasure S lam =
      activeUnobservedProb lam (lam / S.card) M := by
  have hSpos : 0 < S.card := by omega
  have hS1 : (1 : ℝ) < (S.card : ℝ) := by exact_mod_cast (by omega : 1 < S.card)
  have hBar : 0 < lam / S.card := div_pos hlam (Nat.cast_pos.mpr hSpos)
  have hlt : lam / S.card < lam := div_lt_self hlam hS1
  have hm : AEMeasurable (fun θ : EuclideanSpace ℝ S ↦ θ i) (supportDirichletMeasure S lam) :=
    (PiLp.continuous_apply 2 (fun _ : S ↦ ℝ) i).measurable.aemeasurable
  have hf : AEStronglyMeasurable (fun x : ℝ ↦ (1 - x) ^ M)
      ((supportDirichletMeasure S lam).map (fun θ ↦ θ i)) := by fun_prop
  rw [← integral_map hm hf, map_eval_supportDirichletMeasure hS hlam i]
  exact integral_one_sub_pow_betaMeasure_eq_activeUnobservedProb hBar hlt M

/-- At `M = 0` observations, an active Q-sentence type is unobserved with probability `1`. -/
@[simp]
theorem activeUnobservedProb_zero {lam lamBar : ℝ}
    (hBar : 0 < lamBar) (hlam : lamBar < lam) :
    activeUnobservedProb lam lamBar 0 = 1 := by
  unfold activeUnobservedProb
  have hsub : 0 < lam - lamBar := sub_pos.mpr hlam
  have hlamPos : 0 < lam := hBar.trans hlam
  have hΓSub : Real.Gamma (lam - lamBar) ≠ 0 := (Real.Gamma_pos_of_pos hsub).ne'
  have hΓLam : Real.Gamma lam ≠ 0 := (Real.Gamma_pos_of_pos hlamPos).ne'
  simp [mul_comm, hΓSub, hΓLam]

/-- One additional observation multiplies `activeUnobservedProb lam lamBar M` by the ratio
`(lam - lamBar + M) / (lam + M)`. -/
theorem activeUnobservedProb_succ {lam lamBar : ℝ}
    (hBar : 0 < lamBar) (hlam : lamBar < lam) (M : ℕ) :
    activeUnobservedProb lam lamBar (M + 1) =
      ((lam - lamBar + M) / (lam + M)) * activeUnobservedProb lam lamBar M := by
  unfold activeUnobservedProb
  have hsub : 0 < lam - lamBar := sub_pos.mpr hlam
  have hlamPos : 0 < lam := hBar.trans hlam
  have hsubM : 0 < lam - lamBar + (M : ℝ) :=
    add_pos_of_pos_of_nonneg hsub (Nat.cast_nonneg M)
  have hlamM : 0 < lam + (M : ℝ) :=
    add_pos_of_pos_of_nonneg hlamPos (Nat.cast_nonneg M)
  push_cast
  rw [← add_assoc (lam - lamBar), ← add_assoc lam,
    Real.Gamma_add_one hsubM.ne', Real.Gamma_add_one hlamM.ne', div_mul_div_comm]
  congr 1 <;> ring

/-- The active unobserved probability `activeUnobservedProb lam lamBar M` is strictly positive for
every observation count `M`. -/
theorem activeUnobservedProb_pos {lam lamBar : ℝ}
    (hBar : 0 < lamBar) (hlam : lamBar < lam) (M : ℕ) :
    0 < activeUnobservedProb lam lamBar M := by
  unfold activeUnobservedProb
  have hsub : 0 < lam - lamBar := sub_pos.mpr hlam
  have hlamPos : 0 < lam := hBar.trans hlam
  have hsubM : 0 < lam - lamBar + (M : ℝ) :=
    add_pos_of_pos_of_nonneg hsub (Nat.cast_nonneg M)
  have hlamM : 0 < lam + (M : ℝ) :=
    add_pos_of_pos_of_nonneg hlamPos (Nat.cast_nonneg M)
  exact div_pos
    (mul_pos (Real.Gamma_pos_of_pos hlamPos) (Real.Gamma_pos_of_pos hsubM))
    (mul_pos (Real.Gamma_pos_of_pos hsub) (Real.Gamma_pos_of_pos hlamM))

/-- Each additional observation strictly decreases `activeUnobservedProb lam lamBar`. -/
theorem activeUnobservedProb_succ_lt {lam lamBar : ℝ}
    (hBar : 0 < lamBar) (hlam : lamBar < lam) (M : ℕ) :
    activeUnobservedProb lam lamBar (M + 1) < activeUnobservedProb lam lamBar M := by
  rw [activeUnobservedProb_succ hBar hlam M]
  have hlamPos : 0 < lam := hBar.trans hlam
  have hlamM : 0 < lam + (M : ℝ) :=
    add_pos_of_pos_of_nonneg hlamPos (Nat.cast_nonneg M)
  have hratio : (lam - lamBar + (M : ℝ)) / (lam + (M : ℝ)) < 1 := by
    rw [div_lt_one hlamM]
    linarith
  exact mul_lt_of_lt_one_left (activeUnobservedProb_pos hBar hlam M) hratio

/-- The active unobserved probability $q_M$ is strictly decreasing in the sample size $M$. -/
theorem strictAnti_activeUnobservedProb {lam lamBar : ℝ}
    (hBar : 0 < lamBar) (hlam : lamBar < lam) :
    StrictAnti (activeUnobservedProb lam lamBar) :=
  strictAnti_nat_of_succ_lt (activeUnobservedProb_succ_lt hBar hlam)

/-- The active unobserved probability $q_M$ is bounded above by `1` for every sample size `M`. -/
theorem activeUnobservedProb_le_one {lam lamBar : ℝ}
    (hBar : 0 < lamBar) (hlam : lamBar < lam) (M : ℕ) :
    activeUnobservedProb lam lamBar M ≤ 1 := by
  rw [← activeUnobservedProb_zero hBar hlam]
  exact (strictAnti_activeUnobservedProb hBar hlam).antitone (Nat.zero_le M)

/-- Finite product expansion of the active unobserved probability $q_M$:
`activeUnobservedProb lam lamBar M = ∏ j ∈ Finset.range M, (lam - lamBar + j) / (lam + j)`. -/
theorem activeUnobservedProb_eq_prod_range {lam lamBar : ℝ}
    (hBar : 0 < lamBar) (hlam : lamBar < lam) (M : ℕ) :
    activeUnobservedProb lam lamBar M =
      ∏ j ∈ Finset.range M, (lam - lamBar + (j : ℝ)) / (lam + (j : ℝ)) := by
  induction M with
  | zero => simp [activeUnobservedProb_zero hBar hlam]
  | succ M ih =>
    rw [activeUnobservedProb_succ hBar hlam M, ih, Finset.prod_range_succ, mul_comm]

/-- For `lam > 0`, the active unobserved probability
`wBar ↦ activeUnobservedProb lam (lam / wBar) M` is monotone increasing on `(1, ∞)`. -/
theorem monotoneOn_activeUnobservedProb_div {lam : ℝ} (hlam : 0 < lam) (M : ℕ) :
    MonotoneOn (fun wBar : ℝ ↦ activeUnobservedProb lam (lam / wBar) M) (Set.Ioi 1) := by
  intro w₁ hw₁ w₂ hw₂ hw
  have hw₁' : (1 : ℝ) < w₁ := hw₁
  have hw₂' : (1 : ℝ) < w₂ := hw₂
  have hBar₁ : 0 < lam / w₁ := div_pos hlam (zero_lt_one.trans hw₁')
  have hlt₁ : lam / w₁ < lam := div_lt_self hlam hw₁'
  have hBar₂ : 0 < lam / w₂ := div_pos hlam (zero_lt_one.trans hw₂')
  have hlt₂ : lam / w₂ < lam := div_lt_self hlam hw₂'
  dsimp only
  rw [activeUnobservedProb_eq_prod_range hBar₁ hlt₁ M,
    activeUnobservedProb_eq_prod_range hBar₂ hlt₂ M]
  have hdiv : lam / w₂ ≤ lam / w₁ := div_le_div_of_nonneg_left hlam.le (zero_lt_one.trans hw₁') hw
  refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
  · have hnum : 0 ≤ lam - lam / w₁ + (j : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hden : 0 < lam + (j : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
    exact div_nonneg hnum hden.le
  · have hden : 0 < lam + (j : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
    exact div_le_div_of_nonneg_right (by linarith) hden.le

/-- For `lam > 0`, the active unobserved probability
`wBar ↦ activeUnobservedProb lam (lam / wBar) M` is continuous on `(1, ∞)`. -/
theorem continuousOn_activeUnobservedProb_div {lam : ℝ} (hlam : 0 < lam) (M : ℕ) :
    ContinuousOn (fun wBar : ℝ ↦ activeUnobservedProb lam (lam / wBar) M) (Set.Ioi 1) := by
  have hcont :
      ContinuousOn
        (fun wBar : ℝ ↦ ∏ j ∈ Finset.range M, (lam - lam / wBar + (j : ℝ)) / (lam + (j : ℝ)))
        (Set.Ioi 1) := by
    induction M with
    | zero => simpa using continuousOn_const
    | succ M ih =>
      simp_rw [Finset.prod_range_succ]
      refine ih.mul (ContinuousOn.div_const ?_ _)
      refine ContinuousOn.add (ContinuousOn.sub continuousOn_const ?_) continuousOn_const
      exact continuousOn_const.div continuousOn_id fun w hw ↦ (zero_lt_one.trans hw).ne'
  refine hcont.congr fun w hw ↦ ?_
  have hw' : (1 : ℝ) < w := hw
  exact activeUnobservedProb_eq_prod_range (div_pos hlam (zero_lt_one.trans hw'))
    (div_lt_self hlam hw') M

/-- As the number of observations $M$ tends to infinity, the probability $q_M$ that an active
Q-sentence type remains unobserved converges to `0`. -/
theorem tendsto_activeUnobservedProb_atTop {lam lamBar : ℝ}
    (hBar : 0 < lamBar) :
    Tendsto (activeUnobservedProb lam lamBar) atTop (𝓝 0) := by
  have heq :
      activeUnobservedProb lam lamBar =
        fun M : ℕ ↦
          (Real.Gamma lam / Real.Gamma (lam - lamBar)) *
            (Real.Gamma ((M : ℝ) + (lam - lamBar)) / Real.Gamma ((M : ℝ) + lam)) := by
    ext M
    unfold activeUnobservedProb
    rw [add_comm (lam - lamBar), add_comm lam, div_mul_div_comm]
  rw [heq, ← mul_zero (Real.Gamma lam / Real.Gamma (lam - lamBar))]
  exact tendsto_const_nhds.mul
    (Real.tendsto_Gamma_natCast_add_div_Gamma_natCast_add_atTop (sub_lt_self lam hBar))

/-- Bayes' rule update for the posterior existence dial $\rho_i^{\mathrm{post}}$ of an unobserved
Q-sentence type with prior dial `ρ_i` and active unobserved probability `q_M`. -/
def posteriorExistenceDial (ρ_i q_M : ℝ) : ℝ :=
  (ρ_i * q_M) / (ρ_i * q_M + (1 - ρ_i))

/-- When $q_M = 1$ (no observations, $M = 0$), the posterior existence dial equals the prior
dial `ρ_i`. -/
@[simp]
theorem posteriorExistenceDial_one (ρ_i : ℝ) :
    posteriorExistenceDial ρ_i 1 = ρ_i := by
  unfold posteriorExistenceDial
  ring

/-- When $q_M = 0$ and $\rho_i \neq 1$, the posterior existence dial vanishes. -/
theorem posteriorExistenceDial_zero {ρ_i : ℝ} (hρ : ρ_i ≠ 1) :
    posteriorExistenceDial ρ_i 0 = 0 := by
  unfold posteriorExistenceDial
  rw [mul_zero, zero_add]
  exact (div_eq_iff (sub_ne_zero.mpr hρ.symm)).mpr (by ring)

/-- For a prior dial `ρ_i ∈ [0, 1]` and nonnegative `q_M`, the posterior existence dial is
nonnegative. -/
theorem posteriorExistenceDial_nonneg {ρ_i q_M : ℝ}
    (hρ0 : 0 ≤ ρ_i) (hρ1 : ρ_i ≤ 1) (hq : 0 ≤ q_M) :
    0 ≤ posteriorExistenceDial ρ_i q_M := by
  unfold posteriorExistenceDial
  exact div_nonneg (mul_nonneg hρ0 hq) (add_nonneg (mul_nonneg hρ0 hq) (sub_nonneg.mpr hρ1))

/-- For a prior dial `ρ_i ∈ [0, 1]` and nonnegative `q_M` with nonzero denominator
(`ρ_i < 1 ∨ 0 < q_M`), the posterior existence dial is at most `1`. -/
theorem posteriorExistenceDial_le_one {ρ_i q_M : ℝ}
    (hρ0 : 0 ≤ ρ_i) (hρ1 : ρ_i ≤ 1) (hq : 0 ≤ q_M) (hden : ρ_i < 1 ∨ 0 < q_M) :
    posteriorExistenceDial ρ_i q_M ≤ 1 := by
  unfold posteriorExistenceDial
  have hpos : 0 < ρ_i * q_M + (1 - ρ_i) := by
    rcases hden with hlt | hqpos
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hρ0 hq) (sub_pos.mpr hlt)
    · rcases eq_or_lt_of_le hρ0 with rfl | hρpos
      · linarith
      · exact add_pos_of_pos_of_nonneg (mul_pos hρpos hqpos) (sub_nonneg.mpr hρ1)
  rw [div_le_one hpos]
  linarith

/-- For a non-degenerate prior dial `0 < ρ_i < 1`, `posteriorExistenceDial ρ_i` is strictly
increasing in `q_M` on `[0, ∞)`. -/
theorem posteriorExistenceDial_lt_of_lt {ρ_i q₁ q₂ : ℝ}
    (hρ0 : 0 < ρ_i) (hρ1 : ρ_i < 1) (hq₁ : 0 ≤ q₁) (hq : q₁ < q₂) :
    posteriorExistenceDial ρ_i q₁ < posteriorExistenceDial ρ_i q₂ := by
  unfold posteriorExistenceDial
  have h1ρ : 0 < 1 - ρ_i := sub_pos.mpr hρ1
  have hd₁ : 0 < ρ_i * q₁ + (1 - ρ_i) := add_pos_of_nonneg_of_pos (mul_nonneg hρ0.le hq₁) h1ρ
  have hd₂ : 0 < ρ_i * q₂ + (1 - ρ_i) :=
    add_pos_of_pos_of_nonneg (mul_pos hρ0 (hq₁.trans_lt hq)) h1ρ.le
  rw [div_lt_div_iff₀ hd₁ hd₂, ← sub_pos]
  have hfactor :
      ρ_i * q₂ * (ρ_i * q₁ + (1 - ρ_i)) - ρ_i * q₁ * (ρ_i * q₂ + (1 - ρ_i)) =
        ρ_i * (1 - ρ_i) * (q₂ - q₁) := by ring
  rw [hfactor]
  exact mul_pos (mul_pos hρ0 h1ρ) (sub_pos.mpr hq)

/-- For a non-degenerate prior dial `0 < ρ_i < 1`, the posterior existence dial of a persistently
unobserved Q-sentence type is strictly decreasing in the sample size $M$. -/
theorem strictAnti_posteriorExistenceDial {ρ_i lam lamBar : ℝ}
    (hρ0 : 0 < ρ_i) (hρ1 : ρ_i < 1) (hBar : 0 < lamBar) (hlam : lamBar < lam) :
    StrictAnti (fun M : ℕ ↦ posteriorExistenceDial ρ_i (activeUnobservedProb lam lamBar M)) := by
  intro M₁ M₂ hM
  exact posteriorExistenceDial_lt_of_lt hρ0 hρ1
    (activeUnobservedProb_pos hBar hlam M₂).le
    (strictAnti_activeUnobservedProb hBar hlam hM)

/-- As the number of observations $M$ tends to infinity, the posterior existence dial of a
persistently unobserved Q-sentence type with prior $\rho_i \neq 1$ converges to `0`. -/
theorem tendsto_posteriorExistenceDial_atTop {ρ_i lam lamBar : ℝ}
    (hρ1 : ρ_i ≠ 1) (hBar : 0 < lamBar) :
    Tendsto (fun M : ℕ ↦ posteriorExistenceDial ρ_i (activeUnobservedProb lam lamBar M))
      atTop (𝓝 0) := by
  unfold posteriorExistenceDial
  have hq := tendsto_activeUnobservedProb_atTop (lam := lam) hBar
  have hnum : Tendsto (fun M : ℕ ↦ ρ_i * activeUnobservedProb lam lamBar M) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hq
  have hden :
      Tendsto (fun M : ℕ ↦ ρ_i * activeUnobservedProb lam lamBar M + (1 - ρ_i))
        atTop (𝓝 (1 - ρ_i)) := by
    simpa using hnum.add tendsto_const_nhds
  rw [← zero_div (1 - ρ_i)]
  exact hnum.div hden (sub_ne_zero.mpr hρ1.symm)

/-- The three-group posterior existence dial vector across uniquely observed types `O`, partially
instantiated types `B` (with intermediate posterior dials `ρPart`), and uninstantiated types
sharing prior `ρ0`. -/
def updatedDials [DecidableEq ι]
    (O B : Finset ι) (ρPart : ι → ℝ) (ρ0 q_M : ℝ) (i : ι) : ℝ :=
  if i ∈ O then 1 else if i ∈ B then ρPart i else posteriorExistenceDial ρ0 q_M

/-- When the uniquely observed type set `O` and the partially instantiated type set `B` are
disjoint, the sum of the posterior existence dials decomposes into the three-group mean support
width formula `|O| + ∑_{i ∈ B} ρ_i^{\mathrm{post}} + (K - |O| - |B|) ρ_{\mathrm{unt}}`. -/
theorem sum_updatedDials_eq_three_group [Fintype ι] [DecidableEq ι]
    {O B : Finset ι} (hOB : Disjoint O B) (ρPart : ι → ℝ) (ρ0 q_M : ℝ) :
    ∑ i : ι, updatedDials O B ρPart ρ0 q_M i =
      (O.card : ℝ) + (∑ i ∈ B, ρPart i) +
        ((Fintype.card ι - O.card - B.card : ℕ) : ℝ) * posteriorExistenceDial ρ0 q_M := by
  let U := (O ∪ B)ᶜ
  have huniv : (Finset.univ : Finset ι) = (O ∪ B) ∪ U := (Finset.union_compl (O ∪ B)).symm
  have hdisjU : Disjoint (O ∪ B) U := disjoint_compl_right
  rw [huniv, Finset.sum_union hdisjU, Finset.sum_union hOB]
  have hO : ∑ i ∈ O, updatedDials O B ρPart ρ0 q_M i = (O.card : ℝ) := by
    have : ∀ i ∈ O, updatedDials O B ρPart ρ0 q_M i = 1 := fun i hi ↦ by
      simp [updatedDials, hi]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hB : ∑ i ∈ B, updatedDials O B ρPart ρ0 q_M i = ∑ i ∈ B, ρPart i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiO : i ∉ O := Finset.disjoint_right.mp hOB hi
    simp [updatedDials, hiO, hi]
  have hU :
      ∑ i ∈ U, updatedDials O B ρPart ρ0 q_M i =
        ((Fintype.card ι - O.card - B.card : ℕ) : ℝ) * posteriorExistenceDial ρ0 q_M := by
    have : ∀ i ∈ U, updatedDials O B ρPart ρ0 q_M i = posteriorExistenceDial ρ0 q_M := by
      intro i hi
      simp only [U, Finset.mem_compl, Finset.mem_union, not_or] at hi
      simp [updatedDials, hi.1, hi.2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    congr 2
    rw [Finset.card_compl, Finset.card_union_of_disjoint hOB, Nat.sub_sub]
  rw [hO, hB, hU]

/-- One fixed-point iteration step $\bar w^{(k+1)} = \sum_{i=1}^K \rho_i^{\mathrm{post},(k)}$ of
the self-consistent mean support width update from Remark 1. -/
def meanSupportUpdateStep [Fintype ι] [DecidableEq ι]
    (O B : Finset ι) (ρPart : ℝ → ι → ℝ) (ρ0 lam : ℝ) (M : ℕ) (wBar : ℝ) : ℝ :=
  ∑ i : ι, updatedDials O B (ρPart wBar) ρ0 (activeUnobservedProb lam (lam / wBar) M) i

/-- The self-consistent mean support width update step evaluates to the three-group closed form at
`q_M = activeUnobservedProb lam (lam / wBar) M`. -/
theorem meanSupportUpdateStep_eq_three_group [Fintype ι] [DecidableEq ι]
    {O B : Finset ι} (hOB : Disjoint O B)
    (ρPart : ℝ → ι → ℝ) (ρ0 lam : ℝ) (M : ℕ) (wBar : ℝ) :
    meanSupportUpdateStep O B ρPart ρ0 lam M wBar =
      (O.card : ℝ) + (∑ i ∈ B, ρPart wBar i) +
        ((Fintype.card ι - O.card - B.card : ℕ) : ℝ) *
          posteriorExistenceDial ρ0 (activeUnobservedProb lam (lam / wBar) M) :=
  sum_updatedDials_eq_three_group hOB (ρPart wBar) ρ0
    (activeUnobservedProb lam (lam / wBar) M)

/-- Every self-consistent mean support width update step remains bounded in `[|O|, K]`. -/
theorem meanSupportUpdateStep_mem_Icc [Fintype ι] [DecidableEq ι]
    {O B : Finset ι} (hOB : Disjoint O B) (ρPart : ℝ → ι → ℝ) {ρ0 lam wBar : ℝ}
    (hρ0 : 0 ≤ ρ0) (hρ1 : ρ0 ≤ 1) (hlam : 0 < lam) (hw : 1 < wBar) (M : ℕ)
    (hPart : ∀ i ∈ B, 0 ≤ ρPart wBar i ∧ ρPart wBar i ≤ 1) :
    meanSupportUpdateStep O B ρPart ρ0 lam M wBar ∈
      Set.Icc (O.card : ℝ) (Fintype.card ι : ℝ) := by
  have hBar : 0 < lam / wBar := div_pos hlam (zero_lt_one.trans hw)
  have hlt : lam / wBar < lam := div_lt_self hlam hw
  have hq : 0 < activeUnobservedProb lam (lam / wBar) M := activeUnobservedProb_pos hBar hlt M
  have hdial0 : 0 ≤ posteriorExistenceDial ρ0 (activeUnobservedProb lam (lam / wBar) M) :=
    posteriorExistenceDial_nonneg hρ0 hρ1 hq.le
  have hdial1 : posteriorExistenceDial ρ0 (activeUnobservedProb lam (lam / wBar) M) ≤ 1 :=
    posteriorExistenceDial_le_one hρ0 hρ1 hq.le (Or.inr hq)
  rw [meanSupportUpdateStep_eq_three_group hOB]
  have hB0 : 0 ≤ ∑ i ∈ B, ρPart wBar i := Finset.sum_nonneg fun i hi ↦ (hPart i hi).1
  have hB1 : ∑ i ∈ B, ρPart wBar i ≤ (B.card : ℝ) := by
    calc
      ∑ i ∈ B, ρPart wBar i ≤ ∑ _i ∈ B, (1 : ℝ) :=
        Finset.sum_le_sum fun i hi ↦ (hPart i hi).2
      _ = (B.card : ℝ) := by simp
  have hOBcard : O.card + B.card ≤ Fintype.card ι := by
    rw [← Finset.card_union_of_disjoint hOB]
    exact Finset.card_le_univ _
  refine ⟨?_, ?_⟩
  · have : 0 ≤ ((Fintype.card ι - O.card - B.card : ℕ) : ℝ) *
        posteriorExistenceDial ρ0 (activeUnobservedProb lam (lam / wBar) M) :=
      mul_nonneg (Nat.cast_nonneg _) hdial0
    linarith
  · have hU1 : ((Fintype.card ι - O.card - B.card : ℕ) : ℝ) *
        posteriorExistenceDial ρ0 (activeUnobservedProb lam (lam / wBar) M) ≤
        ((Fintype.card ι - O.card - B.card : ℕ) : ℝ) :=
      mul_le_of_le_one_right (Nat.cast_nonneg _) hdial1
    have hnat : (O.card : ℝ) + (B.card : ℝ) +
        ((Fintype.card ι - O.card - B.card : ℕ) : ℝ) = (Fintype.card ι : ℝ) := by
      exact_mod_cast (by omega : O.card + B.card + (Fintype.card ι - O.card - B.card) =
        Fintype.card ι)
    linarith

private theorem posteriorExistenceDial_le_of_le {ρ_i q₁ q₂ : ℝ}
    (hρ0 : 0 ≤ ρ_i) (hρ1 : ρ_i ≤ 1) (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂) :
    posteriorExistenceDial ρ_i q₁ ≤ posteriorExistenceDial ρ_i q₂ := by
  unfold posteriorExistenceDial
  have hq₂ : 0 < q₂ := hq₁.trans_le hq
  have hden_pos (q : ℝ) (hqpos : 0 < q) : 0 < ρ_i * q + (1 - ρ_i) := by
    rcases eq_or_lt_of_le hρ0 with rfl | hρpos
    · linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos hρpos hqpos) (sub_nonneg.mpr hρ1)
  rw [div_le_div_iff₀ (hden_pos q₁ hq₁) (hden_pos q₂ hq₂), ← sub_nonneg]
  have hfactor :
      ρ_i * q₂ * (ρ_i * q₁ + (1 - ρ_i)) - ρ_i * q₁ * (ρ_i * q₂ + (1 - ρ_i)) =
        ρ_i * (1 - ρ_i) * (q₂ - q₁) := by ring
  rw [hfactor]
  exact mul_nonneg (mul_nonneg hρ0 (sub_nonneg.mpr hρ1)) (sub_nonneg.mpr hq)

/-- Monotonicity of the self-consistent mean support width update operator (Remark 1): if the
partially instantiated dials are monotone on `s ⊆ (1, ∞)`, then `meanSupportUpdateStep` is monotone
on `s`. -/
theorem monotoneOn_meanSupportUpdateStep [Fintype ι] [DecidableEq ι]
    {O B : Finset ι} (hOB : Disjoint O B) (ρPart : ℝ → ι → ℝ) {ρ0 lam : ℝ}
    (hρ0 : 0 ≤ ρ0) (hρ1 : ρ0 ≤ 1) (hlam : 0 < lam) (M : ℕ) {s : Set ℝ}
    (hs : s ⊆ Set.Ioi 1) (hPart : ∀ i ∈ B, MonotoneOn (fun wBar ↦ ρPart wBar i) s) :
    MonotoneOn (meanSupportUpdateStep O B ρPart ρ0 lam M) s := by
  intro w₁ hw₁ w₂ hw₂ hw
  rw [meanSupportUpdateStep_eq_three_group hOB, meanSupportUpdateStep_eq_three_group hOB]
  have hw₁' : (1 : ℝ) < w₁ := hs hw₁
  have hq₁ : 0 < activeUnobservedProb lam (lam / w₁) M :=
    activeUnobservedProb_pos (div_pos hlam (zero_lt_one.trans hw₁')) (div_lt_self hlam hw₁') M
  have hq_le : activeUnobservedProb lam (lam / w₁) M ≤ activeUnobservedProb lam (lam / w₂) M :=
    monotoneOn_activeUnobservedProb_div hlam M (hs hw₁) (hs hw₂) hw
  have hdial_le :
      posteriorExistenceDial ρ0 (activeUnobservedProb lam (lam / w₁) M) ≤
        posteriorExistenceDial ρ0 (activeUnobservedProb lam (lam / w₂) M) :=
    posteriorExistenceDial_le_of_le hρ0 hρ1 hq₁ hq_le
  have hB_le : ∑ i ∈ B, ρPart w₁ i ≤ ∑ i ∈ B, ρPart w₂ i :=
    Finset.sum_le_sum fun i hi ↦ hPart i hi hw₁ hw₂ hw
  have hU_le :
      ((Fintype.card ι - O.card - B.card : ℕ) : ℝ) *
          posteriorExistenceDial ρ0 (activeUnobservedProb lam (lam / w₁) M) ≤
        ((Fintype.card ι - O.card - B.card : ℕ) : ℝ) *
          posteriorExistenceDial ρ0 (activeUnobservedProb lam (lam / w₂) M) :=
    mul_le_mul_of_nonneg_left hdial_le (Nat.cast_nonneg _)
  linarith

/-- Continuity of the self-consistent mean support width update operator (Remark 1): if the
partially instantiated dials are continuous on `s ⊆ (1, ∞)`, then `meanSupportUpdateStep` is
continuous on `s`. -/
theorem continuousOn_meanSupportUpdateStep [Fintype ι] [DecidableEq ι]
    {O B : Finset ι} (hOB : Disjoint O B) (ρPart : ℝ → ι → ℝ) {ρ0 lam : ℝ}
    (hρ0 : 0 ≤ ρ0) (hρ1 : ρ0 ≤ 1) (hlam : 0 < lam) (M : ℕ) {s : Set ℝ}
    (hs : s ⊆ Set.Ioi 1) (hPart : ∀ i ∈ B, ContinuousOn (fun wBar ↦ ρPart wBar i) s) :
    ContinuousOn (meanSupportUpdateStep O B ρPart ρ0 lam M) s := by
  have hqCont : ContinuousOn (fun wBar : ℝ ↦ activeUnobservedProb lam (lam / wBar) M) s :=
    (continuousOn_activeUnobservedProb_div hlam M).mono hs
  have hdialCont :
      ContinuousOn
        (fun wBar : ℝ ↦ posteriorExistenceDial ρ0 (activeUnobservedProb lam (lam / wBar) M)) s := by
    unfold posteriorExistenceDial
    refine (continuousOn_const.mul hqCont).div
      ((continuousOn_const.mul hqCont).add continuousOn_const) fun w hw ↦ ?_
    have hw' : (1 : ℝ) < w := hs hw
    have hqpos : 0 < activeUnobservedProb lam (lam / w) M :=
      activeUnobservedProb_pos (div_pos hlam (zero_lt_one.trans hw')) (div_lt_self hlam hw') M
    rcases eq_or_lt_of_le hρ0 with rfl | hρpos
    · linarith
    · exact (add_pos_of_pos_of_nonneg (mul_pos hρpos hqpos) (sub_nonneg.mpr hρ1)).ne'
  have hBCont : ContinuousOn (fun wBar : ℝ ↦ ∑ i ∈ B, ρPart wBar i) s := by
    clear hOB
    induction B using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | @insert a B ha ih =>
      have hsub : ∀ i ∈ B, ContinuousOn (fun wBar ↦ ρPart wBar i) s :=
        fun i hi ↦ hPart i (Finset.mem_insert_of_mem hi)
      simp_rw [Finset.sum_insert ha]
      exact (hPart a (Finset.mem_insert_self a B)).add (ih hsub)
  have hcont :
      ContinuousOn
        (fun wBar : ℝ ↦ (O.card : ℝ) + (∑ i ∈ B, ρPart wBar i) +
          ((Fintype.card ι - O.card - B.card : ℕ) : ℝ) *
            posteriorExistenceDial ρ0 (activeUnobservedProb lam (lam / wBar) M)) s :=
    (continuousOn_const.add hBCont).add (continuousOn_const.mul hdialCont)
  exact hcont.congr fun w _ ↦ meanSupportUpdateStep_eq_three_group hOB ρPart ρ0 lam M w

/-- Fixed-point existence for the self-consistent mean support width update operator (Remark 1):
when `2 ≤ O.card` and the partially instantiated dials are continuous and `[0, 1]`-valued on
`[|O|, K]`, the intermediate value theorem yields a fixed point `wStar ∈ [|O|, K]`. -/
theorem exists_fixedPoint_meanSupportUpdateStep [Fintype ι] [DecidableEq ι]
    {O B : Finset ι} (hOB : Disjoint O B) (hO : 2 ≤ O.card) (ρPart : ℝ → ι → ℝ)
    {ρ0 lam : ℝ} (hρ0 : 0 ≤ ρ0) (hρ1 : ρ0 ≤ 1) (hlam : 0 < lam) (M : ℕ)
    (hCont : ∀ i ∈ B, ContinuousOn (fun wBar ↦ ρPart wBar i)
      (Set.Icc (O.card : ℝ) (Fintype.card ι : ℝ)))
    (hBounds : ∀ w ∈ Set.Icc (O.card : ℝ) (Fintype.card ι : ℝ),
      ∀ i ∈ B, 0 ≤ ρPart w i ∧ ρPart w i ≤ 1) :
    ∃ wStar ∈ Set.Icc (O.card : ℝ) (Fintype.card ι : ℝ),
      meanSupportUpdateStep O B ρPart ρ0 lam M wStar = wStar := by
  let J : Set ℝ := Set.Icc (O.card : ℝ) (Fintype.card ι : ℝ)
  have hcard_le : (O.card : ℝ) ≤ (Fintype.card ι : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_univ O)
  have hO1 : (1 : ℝ) < (O.card : ℝ) := by exact_mod_cast (by omega : 1 < O.card)
  have hJ_sub : J ⊆ Set.Ioi 1 := fun w hw ↦ hO1.trans_le hw.1
  have hfCont : ContinuousOn (meanSupportUpdateStep O B ρPart ρ0 lam M) J :=
    continuousOn_meanSupportUpdateStep hOB ρPart hρ0 hρ1 hlam M hJ_sub hCont
  let g : ℝ → ℝ := fun w ↦ w - meanSupportUpdateStep O B ρPart ρ0 lam M w
  have hgCont : ContinuousOn g J := continuousOn_id.sub hfCont
  have ha_mem : (O.card : ℝ) ∈ J := ⟨le_rfl, hcard_le⟩
  have hb_mem : (Fintype.card ι : ℝ) ∈ J := ⟨hcard_le, le_rfl⟩
  have hfa : meanSupportUpdateStep O B ρPart ρ0 lam M (O.card : ℝ) ∈ J :=
    meanSupportUpdateStep_mem_Icc hOB ρPart hρ0 hρ1 hlam hO1 M (hBounds _ ha_mem)
  have hfb : meanSupportUpdateStep O B ρPart ρ0 lam M (Fintype.card ι : ℝ) ∈ J :=
    meanSupportUpdateStep_mem_Icc hOB ρPart hρ0 hρ1 hlam (hO1.trans_le hcard_le) M
      (hBounds _ hb_mem)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (g (O.card : ℝ)) (g (Fintype.card ι : ℝ)) :=
    ⟨sub_nonpos.mpr hfa.1, sub_nonneg.mpr hfb.2⟩
  obtain ⟨wStar, hwStar, hgw⟩ := intermediate_value_Icc hcard_le hgCont h0_mem
  exact ⟨wStar, hwStar, (sub_eq_zero.mp hgw).symm⟩

/-- Monotone iterate convergence for the self-consistent mean support width update (Remark 1): when
`2 ≤ O.card` and the partially instantiated dials are continuous, monotone, and `[0, 1]`-valued on
`[|O|, K]`, iterating `meanSupportUpdateStep` from `|O|` converges monotonically to a fixed point
`wStar ∈ [|O|, K]`. -/
theorem exists_tendsto_iterate_meanSupportUpdateStep [Fintype ι] [DecidableEq ι]
    {O B : Finset ι} (hOB : Disjoint O B) (hO : 2 ≤ O.card) (ρPart : ℝ → ι → ℝ)
    {ρ0 lam : ℝ} (hρ0 : 0 ≤ ρ0) (hρ1 : ρ0 ≤ 1) (hlam : 0 < lam) (M : ℕ)
    (hCont : ∀ i ∈ B, ContinuousOn (fun wBar ↦ ρPart wBar i)
      (Set.Icc (O.card : ℝ) (Fintype.card ι : ℝ)))
    (hMono : ∀ i ∈ B, MonotoneOn (fun wBar ↦ ρPart wBar i)
      (Set.Icc (O.card : ℝ) (Fintype.card ι : ℝ)))
    (hBounds : ∀ w ∈ Set.Icc (O.card : ℝ) (Fintype.card ι : ℝ),
      ∀ i ∈ B, 0 ≤ ρPart w i ∧ ρPart w i ≤ 1) :
    ∃ wStar ∈ Set.Icc (O.card : ℝ) (Fintype.card ι : ℝ),
      meanSupportUpdateStep O B ρPart ρ0 lam M wStar = wStar ∧
        Tendsto (fun k ↦ (meanSupportUpdateStep O B ρPart ρ0 lam M)^[k] (O.card : ℝ))
          atTop (𝓝 wStar) := by
  let J : Set ℝ := Set.Icc (O.card : ℝ) (Fintype.card ι : ℝ)
  let f : ℝ → ℝ := meanSupportUpdateStep O B ρPart ρ0 lam M
  let u : ℕ → ℝ := fun k ↦ f^[k] (O.card : ℝ)
  have hcard_le : (O.card : ℝ) ≤ (Fintype.card ι : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_univ O)
  have hO1 : (1 : ℝ) < (O.card : ℝ) := by exact_mod_cast (by omega : 1 < O.card)
  have hJ_sub : J ⊆ Set.Ioi 1 := fun w hw ↦ hO1.trans_le hw.1
  have hfCont : ContinuousOn f J :=
    continuousOn_meanSupportUpdateStep hOB ρPart hρ0 hρ1 hlam M hJ_sub hCont
  have hfMono : MonotoneOn f J :=
    monotoneOn_meanSupportUpdateStep hOB ρPart hρ0 hρ1 hlam M hJ_sub hMono
  have hu_mem : ∀ k : ℕ, u k ∈ J := by
    intro k
    induction k with
    | zero => exact ⟨le_rfl, hcard_le⟩
    | succ k ih =>
      change f^[k + 1] (O.card : ℝ) ∈ J
      rw [Function.iterate_succ_apply']
      exact meanSupportUpdateStep_mem_Icc hOB ρPart hρ0 hρ1 hlam (hJ_sub ih) M (hBounds _ ih)
  have hu_mono : Monotone u := by
    refine monotone_nat_of_le_succ fun k ↦ ?_
    induction k with
    | zero => exact (hu_mem 1).1
    | succ k ih =>
      change f^[k + 1] (O.card : ℝ) ≤ f^[k + 2] (O.card : ℝ)
      rw [Function.iterate_succ_apply' f k, Function.iterate_succ_apply' f (k + 1)]
      exact hfMono (hu_mem k) (hu_mem (k + 1)) ih
  have hu_bdd : BddAbove (Set.range u) :=
    ⟨(Fintype.card ι : ℝ), by rintro _ ⟨k, rfl⟩; exact (hu_mem k).2⟩
  let wStar : ℝ := ⨆ k, u k
  have htend : Tendsto u atTop (𝓝 wStar) := tendsto_atTop_ciSup hu_mono hu_bdd
  have hwStar_mem : wStar ∈ J :=
    isClosed_Icc.mem_of_tendsto htend (Filter.Eventually.of_forall hu_mem)
  have htend_within : Tendsto u atTop (𝓝[J] wStar) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u htend
      (Filter.Eventually.of_forall hu_mem)
  have htend_fu : Tendsto (fun k ↦ f (u k)) atTop (𝓝 (f wStar)) :=
    (hfCont.continuousWithinAt hwStar_mem).tendsto.comp htend_within
  have htend_succ : Tendsto (fun k ↦ f (u k)) atTop (𝓝 wStar) := by
    have hshift : Tendsto (fun k ↦ u (k + 1)) atTop (𝓝 wStar) :=
      (tendsto_add_atTop_iff_nat 1).mpr htend
    refine hshift.congr fun k ↦ ?_
    exact Function.iterate_succ_apply' f k (O.card : ℝ)
  exact ⟨wStar, hwStar_mem, tendsto_nhds_unique htend_fu htend_succ, htend⟩

/-! ### Section IV-F: Soft Counts for Incomplete Evidence -/

/-- The Expectation-Maximization (EM) responsibility $\gamma_{t,i}$ assigned by observation cube
`B_t` to Q-sentence type `i` under frequency parameter vector `θ`. -/
def emResponsibility [DecidableEq ι] (B_t : Finset ι) (θ : ι → ℝ) (i : ι) : ℝ :=
  if i ∈ B_t then θ i / (∑ j ∈ B_t, θ j) else 0

/-- The EM soft count $\widetilde m_i = \sum_{t=1}^M \gamma_{t,i}$ of Q-sentence type `i` across
`M` incomplete observation cubes `B`. -/
def emSoftCount [DecidableEq ι] {M : ℕ} (B : Fin M → Finset ι) (θ : ι → ℝ) (i : ι) : ℝ :=
  ∑ t : Fin M, emResponsibility (B t) θ i

/-- Whenever the total probability mass of cube `B_t` under `θ` is nonzero, the EM
responsibilities at observation `t` sum to `1` across all Q-sentence types. -/
theorem sum_emResponsibility [Fintype ι] [DecidableEq ι]
    {B_t : Finset ι} {θ : ι → ℝ} (hsum : ∑ j ∈ B_t, θ j ≠ 0) :
    ∑ i : ι, emResponsibility B_t θ i = 1 := by
  unfold emResponsibility
  rw [← Finset.sum_filter]
  have hfilter : Finset.univ.filter (fun i ↦ i ∈ B_t) = B_t := by
    ext i
    simp
  rw [hfilter, ← Finset.sum_div, div_self hsum]

/-- Whenever every observation cube `B t` has nonzero total probability mass under `θ`, the EM
soft counts sum to the total number of observations `M`. -/
theorem sum_emSoftCount [Fintype ι] [DecidableEq ι]
    {M : ℕ} {B : Fin M → Finset ι} {θ : ι → ℝ}
    (hsum : ∀ t : Fin M, ∑ j ∈ B t, θ j ≠ 0) :
    ∑ i : ι, emSoftCount B θ i = (M : ℝ) := by
  unfold emSoftCount
  rw [Finset.sum_comm]
  have h1 : ∀ t ∈ (Finset.univ : Finset (Fin M)), ∑ i : ι, emResponsibility (B t) θ i = 1 :=
    fun t _ ↦ sum_emResponsibility (hsum t)
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

/-- The symmetric equal-split responsibility $\gamma_{t,i} = \mathbf{1}\{i \in B_t\} / |B_t|$
under the uniform indicator-likelihood approximation. -/
def equalSplitResponsibility [DecidableEq ι] (B_t : Finset ι) (i : ι) : ℝ :=
  if i ∈ B_t then 1 / (B_t.card : ℝ) else 0

/-- The symmetric equal-split soft count
$\widetilde m_i = \sum_{t=1}^M \mathbf{1}\{i \in B_t\} / |B_t|$ of Q-sentence type `i`. -/
def equalSplitSoftCount [DecidableEq ι] {M : ℕ} (B : Fin M → Finset ι) (i : ι) : ℝ :=
  ∑ t : Fin M, equalSplitResponsibility (B t) i

/-- When `θ` takes a nonzero constant value `c` on the compatible types of cube `B_t`, the EM
responsibility reduces to the symmetric equal-split responsibility. -/
theorem emResponsibility_const_eq_equalSplit [DecidableEq ι]
    {B_t : Finset ι} {θ : ι → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hθ : ∀ j ∈ B_t, θ j = c) (i : ι) :
    emResponsibility B_t θ i = equalSplitResponsibility B_t i := by
  unfold emResponsibility equalSplitResponsibility
  split_ifs with hi
  · rw [hθ i hi, Finset.sum_congr rfl hθ, Finset.sum_const, nsmul_eq_mul,
      show c / ((B_t.card : ℝ) * c) = (1 * c) / ((B_t.card : ℝ) * c) by ring,
      mul_div_mul_right 1 (B_t.card : ℝ) hc]
  · rfl

/-- For any nonempty observation cube `B_t`, the equal-split responsibilities sum to `1`. -/
theorem sum_equalSplitResponsibility [Fintype ι] [DecidableEq ι]
    {B_t : Finset ι} (hB : B_t.Nonempty) :
    ∑ i : ι, equalSplitResponsibility B_t i = 1 := by
  unfold equalSplitResponsibility
  rw [← Finset.sum_filter]
  have hfilter : Finset.univ.filter (fun i ↦ i ∈ B_t) = B_t := by
    ext i
    simp
  have hcard : (B_t.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.card_ne_zero
  rw [hfilter, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hcard]

/-- When every observation cube `B t` is nonempty, the equal-split soft counts sum to the total
number of observations `M`. -/
theorem sum_equalSplitSoftCount [Fintype ι] [DecidableEq ι]
    {M : ℕ} {B : Fin M → Finset ι} (hB : ∀ t : Fin M, (B t).Nonempty) :
    ∑ i : ι, equalSplitSoftCount B i = (M : ℝ) := by
  unfold equalSplitSoftCount
  rw [Finset.sum_comm]
  have h1 : ∀ t ∈ (Finset.univ : Finset (Fin M)), ∑ i : ι, equalSplitResponsibility (B t) i = 1 :=
    fun t _ ↦ sum_equalSplitResponsibility (hB t)
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

/-- When every observation is complete (`B t = {X t}`), the equal-split soft count of type `i`
recovers the exact integer count of observations equal to `i`. -/
theorem equalSplitSoftCount_singleton [DecidableEq ι]
    {M : ℕ} (X : Fin M → ι) (i : ι) :
    equalSplitSoftCount (fun t ↦ {X t}) i =
      ((Finset.univ.filter (fun t : Fin M ↦ X t = i)).card : ℝ) := by
  unfold equalSplitSoftCount equalSplitResponsibility
  simp only [Finset.mem_singleton, Finset.card_singleton, Nat.cast_one, div_one]
  rw [← Finset.sum_filter]
  have hfilter :
      Finset.univ.filter (fun t : Fin M ↦ i = X t) =
        Finset.univ.filter (fun t : Fin M ↦ X t = i) := by
    ext t
    simp [eq_comm]
  rw [hfilter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- The set $\widetilde{\mathcal{O}} = \{i : \widetilde m_i > 0\}$ of Q-sentence types implicated
by the incomplete evidence cubes `B`. -/
def implicatedTypes [Fintype ι] [DecidableEq ι]
    {M : ℕ} (B : Fin M → Finset ι) : Finset ι :=
  Finset.univ.filter (fun i ↦ 0 < equalSplitSoftCount B i)

/-- A Q-sentence type has positive equal-split soft count if and only if it belongs to at least
one observation cube `B t`, so `implicatedTypes B` is the union of all cubes `B t`. -/
theorem implicatedTypes_eq_biUnion [Fintype ι] [DecidableEq ι]
    {M : ℕ} (B : Fin M → Finset ι) :
    implicatedTypes B = Finset.univ.biUnion B := by
  ext i
  rw [implicatedTypes, Finset.mem_filter, Finset.mem_biUnion, equalSplitSoftCount]
  simp only [Finset.mem_univ, true_and]
  have hnonneg : ∀ t ∈ (Finset.univ : Finset (Fin M)), 0 ≤ equalSplitResponsibility (B t) i := by
    intro t _
    unfold equalSplitResponsibility
    split_ifs <;> positivity
  rw [Finset.sum_pos_iff_of_nonneg hnonneg]
  constructor
  · rintro ⟨t, _, hpos⟩
    unfold equalSplitResponsibility at hpos
    split_ifs at hpos with hi
    · exact ⟨t, hi⟩
    · exact (lt_irrefl 0 hpos).elim
  · rintro ⟨t, hi⟩
    refine ⟨t, Finset.mem_univ t, ?_⟩
    unfold equalSplitResponsibility
    rw [ite_eq_left hi]
    have hcard : 0 < (B t).card := Finset.card_pos.mpr ⟨i, hi⟩
    positivity

/-- The soft-count marginal evidence probability approximation obtained by substituting fractional
counts `mTilde` into the Gamma-function likelihood at mean support width `wBar`. -/
def softMarginalEvidenceProb [Fintype ι]
    (ρ : ι → ℝ) (lam wBar : ℝ) (M : ℕ) (mTilde : ι → ℝ) : ℝ :=
  (∏ i ∈ Finset.univ.filter (fun i ↦ 0 < mTilde i), ρ i) *
    (Real.Gamma lam / Real.Gamma (lam + M)) *
    ∏ i ∈ Finset.univ.filter (fun i ↦ 0 < mTilde i),
      (Real.Gamma (mTilde i + lam / wBar) / Real.Gamma (lam / wBar))

/-- When the soft counts `mTilde` are integer counts `(m i : ℝ)`, `softMarginalEvidenceProb`
coincides identically with `meanWidthEvidenceProb`. -/
@[simp]
theorem softMarginalEvidenceProb_natCast_eq_meanWidthEvidenceProb [Fintype ι]
    (ρ : ι → ℝ) (lam wBar : ℝ) (M : ℕ) (m : ι → ℕ) :
    softMarginalEvidenceProb ρ lam wBar M (fun i ↦ (m i : ℝ)) =
      meanWidthEvidenceProb ρ lam wBar M m := by
  unfold softMarginalEvidenceProb meanWidthEvidenceProb observedTypes
  simp

end Papers.arxiv_2608_00878
