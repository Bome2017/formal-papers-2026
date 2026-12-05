module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, Roman Vershynin, "Random sets
   are close to low-discrepancy sets", arXiv:2607.12263v1, https://arxiv.org/abs/2607.12263v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Discrepancy.IteratedThinning
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.UniformOn

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Moments.Basic

/-!
# Coupling Bernoulli and Fixed-Size Sampling and Binomial Slice Maxima

This module formalizes the exact finite-set de-Poissonization coupling between uniform fixed-size
subset sampling and independent Bernoulli subset sampling, together with the binomial excess
expectation bound and the exponential-moment upper bound on the expected maximum of dependent
binomial counts.

## Main declarations

* `Papers.arxiv_2607_12263.fixedCardSubsetMeasure`: uniform probability measure on the `n`-element
  subsets of `Fin N` (when `n ≤ N`).
* `Papers.arxiv_2607_12263.bernoulliSubsetMeasure_real_card_eq`,
  `Papers.arxiv_2607_12263.map_card_bernoulliSubsetMeasure`, and
  `Papers.arxiv_2607_12263.map_coe_bernoulliSubsetMeasure_eq_setBernoulli`: binomial
  cardinality distribution and equivalence with `ProbabilityTheory.setBernoulli` for
  `Discrepancy.bernoulliSubsetMeasure`.
* `Papers.arxiv_2607_12263.depoissonizationStep` and
  `Papers.arxiv_2607_12263.depoissonizationKernel`: the explicit Markov kernel drawing
  `ξ ~ Bin(n * 2 ^ k, 2 ^ (-k))` and uniformly adding `ξ - n` elements outside `S` (when `ξ > n`)
  or uniformly removing `n - ξ` elements from `S` (when `ξ < n`).
* `Papers.arxiv_2607_12263.bernoulli_fixedSize_coupling_symmDiff_eq` and
  `Papers.arxiv_2607_12263.bernoulli_fixedSize_coupling`: proves that pushing forward the uniform
  `n`-subset measure on `Fin (n * 2 ^ k)` along `depoissonizationKernel n k` produces
  `Discrepancy.bernoulliSubsetMeasure (n * 2 ^ k) (2 ^ (-k))`, with expected symmetric difference
  equal to `𝔼 |ξ - n| ≤ √n`.
* `Papers.arxiv_2607_12263.integral_posPart_card_sub_le_sqrt_of_bernoulliSubset`: upper bound
  `√n` on the expected positive excess `max (#S - n) 0` for
  `S ~ Discrepancy.bernoulliSubsetMeasure (n * 2 ^ k) (2 ^ (-k))`.
* `Papers.arxiv_2607_12263.integral_sup'_binomial_count_le`: exponential-moment upper bound
  `2 * N * p + log M` on the expected maximum of `M` possibly dependent `Bin(N, p)` event counts.

## Source correspondence

* `main.tex`:
  `\label{lem:depoissonization}` and `\eqref{eq:coupling-distance}`
  (`bernoulli_fixedSize_coupling_symmDiff_eq`, `bernoulli_fixedSize_coupling`),
  `\eqref{eq: slice count}` (`integral_sup'_binomial_count_le`).
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2607_12263

private lemma integrable_of_finite {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) :
    Integrable f μ := by
  classical
  cases nonempty_fintype α
  refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable (∑ x : α, ‖f x‖)
    (ae_of_all _ fun x ↦ ?_)
  exact Finset.single_le_sum (fun y _ ↦ norm_nonneg (f y)) (Finset.mem_univ x)

private lemma lintegral_finset_sum_measure_aux {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫⁻ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, lintegral_add_measure, ih]

/-! ### 1. Uniform Fixed-Cardinality Subset Measure -/

section FixedCard

/-- The uniform probability measure on the family of `n`-element subsets of `Fin N` when `n ≤ N`
(and the zero measure when `N < n`). -/
@[expose] noncomputable def fixedCardSubsetMeasure (N n : ℕ) : Measure (Finset (Fin N)) :=
  ProbabilityTheory.uniformOn {S : Finset (Fin N) | S.card = n}

/-- Definitional unfolding of `fixedCardSubsetMeasure`. -/
lemma fixedCardSubsetMeasure_def (N n : ℕ) :
    fixedCardSubsetMeasure N n = ProbabilityTheory.uniformOn {S : Finset (Fin N) | S.card = n} :=
  rfl

private lemma coe_powersetCard_univ (N n : ℕ) :
    (((Finset.univ : Finset (Fin N)).powersetCard n : Finset (Finset (Fin N))) :
      Set (Finset (Fin N))) = {S : Finset (Fin N) | S.card = n} := by
  ext S
  simp

/-- When `n ≤ N`, `fixedCardSubsetMeasure N n` is a probability measure. -/
theorem isProbabilityMeasure_fixedCardSubsetMeasure {N n : ℕ} (hn : n ≤ N) :
    IsProbabilityMeasure (fixedCardSubsetMeasure N n) := by
  rw [fixedCardSubsetMeasure_def, ← coe_powersetCard_univ]
  refine ProbabilityTheory.isProbabilityMeasure_uniformOn (Finset.finite_toSet _) ?_
  rw [Finset.coe_nonempty, Finset.powersetCard_nonempty]
  simpa using hn

scoped instance instIsProbabilityMeasureFixedCardSubsetMeasure (N n : ℕ) [Fact (n ≤ N)] :
    IsProbabilityMeasure (fixedCardSubsetMeasure N n) :=
  isProbabilityMeasure_fixedCardSubsetMeasure Fact.out

scoped instance instIsProbabilityMeasureFixedCardSubsetMeasureMulPowTwo (n k : ℕ) :
    IsProbabilityMeasure (fixedCardSubsetMeasure (n * 2 ^ k) n) :=
  isProbabilityMeasure_fixedCardSubsetMeasure (Nat.le_mul_of_pos_right n (Nat.two_pow_pos k))

@[simp]
theorem fixedCardSubsetMeasure_singleton (N n : ℕ) (S : Finset (Fin N)) :
    fixedCardSubsetMeasure N n {S} = if S.card = n then (N.choose n : ℝ≥0∞)⁻¹ else 0 := by
  rw [fixedCardSubsetMeasure_def, ← coe_powersetCard_univ, ← Finset.coe_singleton,
    ProbabilityTheory.uniformOn_apply_finset]
  have hcard : ((Finset.univ : Finset (Fin N)).powersetCard n).card = N.choose n := by
    simp
  rw [hcard]
  by_cases hS : S.card = n
  · have hmem : S ∈ (Finset.univ : Finset (Fin N)).powersetCard n := by simp [hS]
    have hinter : (Finset.univ : Finset (Fin N)).powersetCard n ∩ {S} = {S} :=
      Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hmem)
    simp [hS]
  · have hnmem : S ∉ (Finset.univ : Finset (Fin N)).powersetCard n := by simp [hS]
    have hinter : (Finset.univ : Finset (Fin N)).powersetCard n ∩ {S} = ∅ := by
      simp [hnmem]
    simp [hS]

@[simp]
theorem fixedCardSubsetMeasure_real_singleton (N n : ℕ) (S : Finset (Fin N)) :
    (fixedCardSubsetMeasure N n).real {S} = if S.card = n then (N.choose n : ℝ)⁻¹ else 0 := by
  by_cases hS : S.card = n <;> simp [measureReal_def, hS]

/-- Almost every subset under `fixedCardSubsetMeasure N n` has cardinality `n`. -/
theorem fixedCardSubsetMeasure_ae_card (N n : ℕ) :
    ∀ᵐ S ∂(fixedCardSubsetMeasure N n), S.card = n := by
  rw [ae_iff]
  have hfin : {S : Finset (Fin N) | S.card ≠ n}.Finite := Set.toFinite _
  have hunion : (hfin.toFinset : Set (Finset (Fin N))) = ⋃ S ∈ hfin.toFinset, {S} := by
    ext S
    simp
  rw [← hfin.coe_toFinset, hunion,
    measure_biUnion_finset (by simp) (fun _ _ ↦ measurableSet_singleton _)]
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hS
  simp [hS]

/-- Real-valued probability of an arbitrary subset family under `fixedCardSubsetMeasure N n`. -/
theorem fixedCardSubsetMeasure_real_apply (N n : ℕ) (A : Set (Finset (Fin N)))
    [DecidablePred (· ∈ A)] :
    (fixedCardSubsetMeasure N n).real A =
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
        if S ∈ A then (N.choose n : ℝ)⁻¹ else 0 := by
  classical
  have : IsFiniteMeasure (fixedCardSubsetMeasure N n) := by
    rw [fixedCardSubsetMeasure_def]
    infer_instance
  have hAfin : A.Finite := Set.toFinite A
  have hA : A = ⋃ S ∈ hAfin.toFinset, ({S} : Set _) := by
    ext S
    simp
  conv_lhs => rw [hA]
  rw [measureReal_biUnion_finset (by simp) (fun _ _ ↦ measurableSet_singleton _)]
  have hiff : ∀ S, S ∈ hAfin.toFinset ↔ S ∈ A := fun S ↦ Set.Finite.mem_toFinset hAfin
  have hlhs : ∑ S ∈ hAfin.toFinset, (fixedCardSubsetMeasure N n).real {S} =
      ∑ S : Finset (Fin N), if S ∈ A ∧ S.card = n then (N.choose n : ℝ)⁻¹ else 0 := by
    rw [← Finset.sum_subset (fun _ _ ↦ Finset.mem_univ _)]
    · refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hSA : S ∈ A := (hiff S).mp hS
      by_cases hSc : S.card = n <;> simp [hSA, hSc]
    · intro S _ hSA
      simp only [Set.Finite.mem_toFinset] at hSA
      simp [hSA]
  have hrhs : ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
      (if S ∈ A then (N.choose n : ℝ)⁻¹ else 0) =
      ∑ S : Finset (Fin N), if S ∈ A ∧ S.card = n then (N.choose n : ℝ)⁻¹ else 0 := by
    rw [← Finset.sum_subset (fun _ _ ↦ Finset.mem_univ _)]
    · refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hSc : S.card = n := (Finset.mem_powersetCard.mp hS).2
      by_cases hSA : S ∈ A <;> simp [hSA, hSc]
    · intro S _ hSn
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hSn
      simp [hSn]
  rw [hlhs, hrhs]

end FixedCard

/-! ### 2. Product Bernoulli Subset Measure Distribution API -/

section BernoulliSubset

/-- Under `Discrepancy.bernoulliSubsetMeasure N p`, the cardinality of the random subset follows
the binomial distribution `Bin(N, p)`. -/
theorem bernoulliSubsetMeasure_real_card_eq {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (r : ℕ) :
    (Discrepancy.bernoulliSubsetMeasure N p).real {S : Finset (Fin N) | S.card = r} =
      (N.choose r : ℝ) * p ^ r * (1 - p) ^ (N - r) := by
  have : IsProbabilityMeasure (Discrepancy.bernoulliSubsetMeasure N p) :=
    Discrepancy.instIsProbabilityMeasureBernoulliSubsetMeasure N p
  have hset : ({S : Finset (Fin N) | S.card = r} : Set (Finset (Fin N))) =
      ⋃ S ∈ (Finset.univ : Finset (Fin N)).powersetCard r, ({S} : Set _) := by
    ext S
    simp
  rw [hset, measureReal_biUnion_finset (by simp) (fun _ _ ↦ measurableSet_singleton _)]
  have hterm : ∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard r,
      (Discrepancy.bernoulliSubsetMeasure N p).real {S} = p ^ r * (1 - p) ^ (N - r) := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    rw [Discrepancy.bernoulliSubsetMeasure_real_singleton hp0 hp1 S, hS.2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin,
    nsmul_eq_mul, mul_assoc]

/-- Pushing forward `Discrepancy.bernoulliSubsetMeasure N p` along `Finset.card` yields
`ProbabilityTheory.binomial N ⟨p, _⟩`. -/
theorem map_card_bernoulliSubsetMeasure {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (Discrepancy.bernoulliSubsetMeasure N p).map Finset.card =
      ProbabilityTheory.binomial N ⟨p, ⟨hp0, hp1⟩⟩ := by
  have : IsProbabilityMeasure (Discrepancy.bernoulliSubsetMeasure N p) :=
    Discrepancy.instIsProbabilityMeasureBernoulliSubsetMeasure N p
  refine Measure.ext_of_measureReal_singleton fun r ↦ ?_
  rw [map_measureReal_apply .of_discrete (measurableSet_singleton r),
    ProbabilityTheory.binomial_real_singleton]
  have hpre : Finset.card ⁻¹' ({r} : Set ℕ) = {S : Finset (Fin N) | S.card = r} := by
    ext S
    simp
  rw [hpre, bernoulliSubsetMeasure_real_card_eq hp0 hp1 r]

/-- Pushing forward `Discrepancy.bernoulliSubsetMeasure N p` along `Finset.coe` yields Mathlib's
`ProbabilityTheory.setBernoulli Set.univ ⟨p, _⟩`. -/
theorem map_coe_bernoulliSubsetMeasure_eq_setBernoulli {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    (Discrepancy.bernoulliSubsetMeasure N p).map (fun S : Finset (Fin N) ↦ (S : Set (Fin N))) =
      ProbabilityTheory.setBernoulli (Set.univ : Set (Fin N)) ⟨p, ⟨hp0, hp1⟩⟩ := by
  have : IsProbabilityMeasure (Discrepancy.bernoulliSubsetMeasure N p) :=
    Discrepancy.instIsProbabilityMeasureBernoulliSubsetMeasure N p
  refine Measure.ext_of_measureReal_singleton fun s ↦ ?_
  rw [map_measureReal_apply .of_discrete (measurableSet_singleton s)]
  have hfin : s.Finite := Set.toFinite s
  rw [← hfin.coe_toFinset]
  have hpre : (fun S : Finset (Fin N) ↦ (S : Set (Fin N))) ⁻¹' ({(hfin.toFinset : Set (Fin N))} :
      Set (Set (Fin N))) = {hfin.toFinset} := by
    ext S
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by subst h; rfl⟩
  rw [hpre, Discrepancy.bernoulliSubsetMeasure_real_singleton hp0 hp1 _,
    ProbabilityTheory.setBernoulli_real_singleton _ (Set.subset_univ _) Set.finite_univ,
    Set.ncard_coe_finset]
  have hsdiff : ((Set.univ : Set (Fin N)) \ (hfin.toFinset : Set (Fin N))).ncard =
      N - hfin.toFinset.card := by
    rw [← Finset.coe_univ, ← Finset.coe_sdiff, Set.ncard_coe_finset, Finset.card_sdiff]
    simp
  rw [hsdiff]

end BernoulliSubset

open scoped Papers.arxiv_2607_12263

/-! ### 3. Binomial First and Second Central Moment Bounds -/

section BinomialMoments

private lemma sum_binomial_choose_eq_one (N : ℕ) (p : ℝ) :
    ∑ r ∈ Finset.Iic N, (N.choose r : ℝ) * p ^ r * (1 - p) ^ (N - r) = 1 := by
  rw [← Nat.range_succ_eq_Iic]
  have hcomm : ∀ r ∈ Finset.range (N + 1),
      (N.choose r : ℝ) * p ^ r * (1 - p) ^ (N - r) =
        p ^ r * (1 - p) ^ (N - r) * (N.choose r : ℝ) := by
    intro r _
    ring
  rw [Finset.sum_congr rfl hcomm]
  simpa [add_sub_cancel] using (add_pow p (1 - p) N).symm

private lemma integral_binomial_cast (N : ℕ) (q : I) :
    ∫ r : ℕ, (r : ℝ) ∂ProbabilityTheory.binomial N q = (N : ℝ) * (q : ℝ) := by
  have hlaw : HasLaw (Nat.cast : ℕ → ℝ) ((ProbabilityTheory.binomial N q).map (Nat.cast : ℕ → ℝ))
      (ProbabilityTheory.binomial N q) :=
    ⟨.of_discrete, rfl⟩
  rw [ProbabilityTheory.integral_of_hasLaw_binomial hlaw, mul_comm]

private lemma sum_binomial_choose_mul_sub_one (N : ℕ) (p : ℝ) :
    ∑ r ∈ Finset.Iic N, (N.choose r : ℝ) * (r : ℝ) * ((r : ℝ) - 1) * p ^ r * (1 - p) ^ (N - r) =
      (N : ℝ) * ((N : ℝ) - 1) * p ^ 2 := by
  rcases N with _ | _ | m
  · rw [← Nat.range_succ_eq_Iic, Finset.sum_range_one]
    simp
  · rw [← Nat.range_succ_eq_Iic, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  · rw [← Nat.range_succ_eq_Iic, Finset.sum_range_succ', Finset.sum_range_succ']
    have hz0 : ((m + 1 + 1).choose 0 : ℝ) * ((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) - 1) * p ^ 0 *
        (1 - p) ^ (m + 1 + 1 - 0) = 0 := by
      simp
    have hz1 : ((m + 1 + 1).choose (0 + 1) : ℝ) * ((0 + 1 : ℕ) : ℝ) *
        (((0 + 1 : ℕ) : ℝ) - 1) * p ^ (0 + 1) * (1 - p) ^ (m + 1 + 1 - (0 + 1)) = 0 := by
      push_cast
      ring
    rw [hz0, hz1, add_zero, add_zero]
    have hterm : ∀ x ∈ Finset.range (m + 1),
        ((m + 1 + 1).choose (x + 1 + 1) : ℝ) * ((x + 1 + 1 : ℕ) : ℝ) *
            (((x + 1 + 1 : ℕ) : ℝ) - 1) * p ^ (x + 1 + 1) *
            (1 - p) ^ (m + 1 + 1 - (x + 1 + 1)) =
          ((m + 1 + 1 : ℕ) : ℝ) * (((m + 1 + 1 : ℕ) : ℝ) - 1) * p ^ 2 *
            ((m.choose x : ℝ) * p ^ x * (1 - p) ^ (m - x)) := by
      intro x _
      have hch1 := Nat.add_one_mul_choose_eq (m + 1) (x + 1)
      have hch2 := Nat.add_one_mul_choose_eq m x
      have hnat : (m + 1 + 1).choose (x + 1 + 1) * (x + 1 + 1) * (x + 1) =
          m.choose x * (m + 1 + 1) * (m + 1) := by
        nlinarith
      have hch : (((m + 1 + 1).choose (x + 1 + 1) * (x + 1 + 1) * (x + 1) : ℕ) : ℝ) =
          ((m.choose x * (m + 1 + 1) * (m + 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      have hsub : m + 1 + 1 - (x + 1 + 1) = m - x := by omega
      rw [hsub]
      push_cast at hch ⊢
      calc
        ((m + 1 + 1).choose (x + 1 + 1) : ℝ) * ((x : ℝ) + 1 + 1) * ((x : ℝ) + 1 + 1 - 1) *
            p ^ (x + 1 + 1) * (1 - p) ^ (m - x)
            = (((m + 1 + 1).choose (x + 1 + 1) : ℝ) * ((x : ℝ) + 1 + 1) * ((x : ℝ) + 1)) *
                p ^ (x + 1 + 1) * (1 - p) ^ (m - x) := by ring
        _ = ((m.choose x : ℝ) * ((m : ℝ) + 1 + 1) * ((m : ℝ) + 1)) *
              p ^ (x + 1 + 1) * (1 - p) ^ (m - x) := by rw [hch]
        _ = ((m : ℝ) + 1 + 1) * ((m : ℝ) + 1 + 1 - 1) * p ^ 2 *
              ((m.choose x : ℝ) * p ^ x * (1 - p) ^ (m - x)) := by
            have hpow : x + 1 + 1 = x + 2 := by omega
            rw [hpow, pow_add p x 2]
            ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Nat.range_succ_eq_Iic,
      sum_binomial_choose_eq_one, mul_one]

private lemma integral_binomial_sq_sub_mean_eq (N : ℕ) (q : I) :
    ∫ r : ℕ, ((r : ℝ) - (N : ℝ) * (q : ℝ)) ^ 2 ∂ProbabilityTheory.binomial N q =
      (N : ℝ) * (q : ℝ) * (1 - (q : ℝ)) := by
  rw [ProbabilityTheory.integral_binomial]
  simp only [smul_eq_mul]
  set μ : ℝ := (N : ℝ) * (q : ℝ)
  have hexpand : ∀ r ∈ Finset.Iic N,
      ((N.choose r : ℝ) * (q : ℝ) ^ r * (1 - (q : ℝ)) ^ (N - r)) * ((r : ℝ) - μ) ^ 2 =
        ((N.choose r : ℝ) * (r : ℝ) * ((r : ℝ) - 1) * (q : ℝ) ^ r * (1 - (q : ℝ)) ^ (N - r)) +
          (1 - 2 * μ) * ((N.choose r : ℝ) * (q : ℝ) ^ r * (1 - (q : ℝ)) ^ (N - r) * (r : ℝ)) +
          μ ^ 2 * ((N.choose r : ℝ) * (q : ℝ) ^ r * (1 - (q : ℝ)) ^ (N - r)) := by
    intro r _
    ring
  rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 : ∑ r ∈ Finset.Iic N, (N.choose r : ℝ) * (q : ℝ) ^ r * (1 - (q : ℝ)) ^ (N - r) * (r : ℝ) =
      μ := by
    simpa [smul_eq_mul, μ, ProbabilityTheory.integral_binomial] using integral_binomial_cast N q
  rw [sum_binomial_choose_mul_sub_one, h1, sum_binomial_choose_eq_one]
  simp only [μ]
  ring

private lemma integral_binomial_abs_sub_mean_le_sqrt (n k : ℕ) :
    ∫ r : ℕ, |(r : ℝ) - (n : ℝ)| ∂ProbabilityTheory.binomial (n * 2 ^ k)
      ⟨(1 / 2 : ℝ) ^ k, by positivity, pow_le_one₀ (by positivity) (by norm_num)⟩ ≤
      Real.sqrt (n : ℝ) := by
  set q : I := ⟨(1 / 2 : ℝ) ^ k, by positivity, pow_le_one₀ (by positivity) (by norm_num)⟩
  set N : ℕ := n * 2 ^ k
  have hmean : (N : ℝ) * (q : ℝ) = (n : ℝ) := by
    simp only [N, q, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow]
    have hpow : ((2 : ℝ) ^ k) ≠ 0 := by positivity
    field_simp [hpow]
  have hvar : ∫ r : ℕ, ((r : ℝ) - (n : ℝ)) ^ 2 ∂ProbabilityTheory.binomial N q ≤ (n : ℝ) := by
    rw [← hmean, integral_binomial_sq_sub_mean_eq]
    have hq0 : 0 ≤ (q : ℝ) := q.2.1
    have hq1 : (q : ℝ) ≤ 1 := q.2.2
    have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
    have h1q : 1 - (q : ℝ) ≤ 1 := by linarith
    have h1q0 : 0 ≤ 1 - (q : ℝ) := by linarith
    nlinarith [mul_nonneg hN0 hq0]
  have hcs : (∫ r : ℕ, |(r : ℝ) - (n : ℝ)| ∂ProbabilityTheory.binomial N q) ^ 2 ≤
      ∫ r : ℕ, ((r : ℝ) - (n : ℝ)) ^ 2 ∂ProbabilityTheory.binomial N q := by
    rw [ProbabilityTheory.integral_binomial, ProbabilityTheory.integral_binomial]
    simp only [smul_eq_mul]
    set w : ℕ → ℝ := fun r ↦ (N.choose r : ℝ) * (q : ℝ) ^ r * (1 - (q : ℝ)) ^ (N - r)
    have hw_nonneg : ∀ r ∈ Finset.Iic N, 0 ≤ w r := by
      intro r _
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg q.2.1 _))
        (pow_nonneg (sub_nonneg.mpr q.2.2) _)
    have hw_sum : ∑ r ∈ Finset.Iic N, w r = 1 := sum_binomial_choose_eq_one N (q : ℝ)
    have hconv := (convexOn_pow 2).map_sum_le hw_nonneg hw_sum
      (fun r _ ↦ Set.mem_Ici.mpr (abs_nonneg ((r : ℝ) - (n : ℝ))))
    simpa [sq_abs] using hconv
  have hnonneg : 0 ≤ ∫ r : ℕ, |(r : ℝ) - (n : ℝ)| ∂ProbabilityTheory.binomial N q :=
    integral_nonneg fun _ ↦ abs_nonneg _
  rw [← Real.sqrt_sq hnonneg]
  exact Real.sqrt_le_sqrt (hcs.trans hvar)

end BinomialMoments

/-! ### 4. De-Poissonization Markov Kernel and Lemma 3 -/

section Depoissonization

/-- Given `S : Finset (Fin N)` and a target cardinality `r : ℕ`, the conditional transition
measure on `Finset (Fin N)` obtained by adding `r - n` uniformly chosen points of
`Finset.univ \ S` when `n < r` (and `r - n ≤ (Finset.univ \ S).card`), removing `n - r`
uniformly chosen points of `S` when `r ≤ n` (and `n - r ≤ S.card`), and returning `Measure.dirac S`
otherwise. -/
noncomputable def depoissonizationStep (N n : ℕ) (S : Finset (Fin N)) (r : ℕ) :
    Measure (Finset (Fin N)) :=
  if n < r then
    if r - n ≤ (Finset.univ \ S).card then
      (ProbabilityTheory.uniformOn
        ((Finset.univ \ S).powersetCard (r - n) : Set (Finset (Fin N)))).map (fun A ↦ S ∪ A)
    else
      Measure.dirac S
  else
    if n - r ≤ S.card then
      (ProbabilityTheory.uniformOn
        (S.powersetCard (n - r) : Set (Finset (Fin N)))).map (fun B ↦ S \ B)
    else
      Measure.dirac S

scoped instance instIsProbabilityMeasureDepoissonizationStep (N n : ℕ) (S : Finset (Fin N))
    (r : ℕ) :
    IsProbabilityMeasure (depoissonizationStep N n S r) := by
  unfold depoissonizationStep
  split_ifs with h1 h2 h3
  · have : IsProbabilityMeasure
        (ProbabilityTheory.uniformOn
          ((Finset.univ \ S).powersetCard (r - n) : Set (Finset (Fin N)))) := by
      refine ProbabilityTheory.isProbabilityMeasure_uniformOn (Finset.finite_toSet _) ?_
      rw [Finset.coe_nonempty, Finset.powersetCard_nonempty]
      exact h2
    exact ⟨by rw [Measure.map_apply .of_discrete MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  · infer_instance
  · have : IsProbabilityMeasure
        (ProbabilityTheory.uniformOn (S.powersetCard (n - r) : Set (Finset (Fin N)))) := by
      refine ProbabilityTheory.isProbabilityMeasure_uniformOn (Finset.finite_toSet _) ?_
      rw [Finset.coe_nonempty, Finset.powersetCard_nonempty]
      exact h3
    exact ⟨by rw [Measure.map_apply .of_discrete MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  · infer_instance

private lemma depoissonizationStep_real_singleton_of_lt {N n r : ℕ} (hrN : r ≤ N) (hnr : n < r)
    {S S' : Finset (Fin N)} (hS : S.card = n) :
    (depoissonizationStep N n S r).real {S'} =
      if S ⊆ S' ∧ S'.card = r then ((N - n).choose (r - n) : ℝ)⁻¹ else 0 := by
  classical
  have hcompl : (Finset.univ \ S).card = N - n := by
    rw [Finset.card_sdiff]
    simp [hS]
  have hle : r - n ≤ (Finset.univ \ S).card := by omega
  unfold depoissonizationStep
  simp only [hnr, ↓reduceIte, hle]
  rw [map_measureReal_apply .of_discrete (measurableSet_singleton S')]
  set F : Finset (Finset (Fin N)) := (Finset.univ \ S).powersetCard (r - n)
  have hFcard : F.card = (N - n).choose (r - n) := by
    simp [F, hcompl]
  have hpre : (fun A ↦ S ∪ A) ⁻¹' ({S'} : Set (Finset (Fin N))) =
      ((F.filter fun A ↦ S ∪ A = S' : Finset (Finset (Fin N))) : Set (Finset (Fin N))) ∪
        {A | A ∉ F ∧ S ∪ A = S'} := by
    ext A
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Finset.mem_coe,
      Finset.mem_filter, Set.mem_ofPred_eq]
    tauto
  have hnull : ProbabilityTheory.uniformOn (F : Set (Finset (Fin N)))
      {A | A ∉ F ∧ S ∪ A = S'} = 0 := by
    rw [ProbabilityTheory.uniformOn_eq_zero_iff (Finset.finite_toSet F)]
    ext A
    simp +contextual
  have hunion_eq : ProbabilityTheory.uniformOn (F : Set (Finset (Fin N)))
      (((F.filter fun A ↦ S ∪ A = S' : Finset (Finset (Fin N))) : Set (Finset (Fin N))) ∪
        {A | A ∉ F ∧ S ∪ A = S'}) =
      ProbabilityTheory.uniformOn (F : Set (Finset (Fin N)))
        ((F.filter fun A ↦ S ∪ A = S' : Finset (Finset (Fin N))) : Set (Finset (Fin N))) :=
    le_antisymm ((measure_union_le _ _).trans (by simp [hnull]))
      (measure_mono Set.subset_union_left)
  rw [measureReal_def, hpre, hunion_eq, ProbabilityTheory.uniformOn_apply_finset]
  have hinter : F ∩ F.filter (fun A ↦ S ∪ A = S') = F.filter (fun A ↦ S ∪ A = S') :=
    Finset.inter_eq_right.mpr (Finset.filter_subset _ F)
  rw [hinter, hFcard, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  by_cases hcond : S ⊆ S' ∧ S'.card = r
  · simp only [hcond, and_self, ↓reduceIte]
    have hfilt : F.filter (fun A ↦ S ∪ A = S') = {S' \ S} := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_sdiff,
        Finset.mem_singleton, F]
      constructor
      · rintro ⟨⟨⟨_, hdisj⟩, _⟩, hunion⟩
        rw [← hunion, Finset.union_comm, Finset.union_sdiff_cancel_right hdisj]
      · rintro rfl
        refine ⟨⟨⟨Finset.subset_univ _, Finset.disjoint_sdiff.symm⟩, ?_⟩,
          Finset.union_sdiff_of_subset hcond.1⟩
        rw [Finset.card_sdiff]
        simp [hcond.1, hcond.2, hS]
    rw [hfilt, Finset.card_singleton, Nat.cast_one, one_div]
  · simp only [hcond, ↓reduceIte]
    have hfilt : F.filter (fun A ↦ S ∪ A = S') = ∅ := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_sdiff,
        Finset.notMem_empty, iff_false, not_and, F]
      rintro ⟨⟨_, hdisj⟩, hAcard⟩ hunion
      apply hcond
      refine ⟨?_, ?_⟩
      · rw [← hunion]
        exact Finset.subset_union_left
      · rw [← hunion, Finset.card_union_of_disjoint hdisj.symm, hS, hAcard]
        omega
    rw [hfilt, Finset.card_empty, Nat.cast_zero, zero_div]

private lemma depoissonizationStep_real_singleton_of_le {N n r : ℕ} (hrn : r ≤ n)
    {S S' : Finset (Fin N)} (hS : S.card = n) :
    (depoissonizationStep N n S r).real {S'} =
      if S' ⊆ S ∧ S'.card = r then (n.choose r : ℝ)⁻¹ else 0 := by
  classical
  have hle : n - r ≤ S.card := by omega
  unfold depoissonizationStep
  simp only [not_lt.mpr hrn, ↓reduceIte, hle]
  rw [map_measureReal_apply .of_discrete (measurableSet_singleton S')]
  set F : Finset (Finset (Fin N)) := S.powersetCard (n - r)
  have hFcard : F.card = n.choose r := by
    rw [Finset.card_powersetCard, hS, Nat.choose_symm hrn]
  have hpre : (fun B ↦ S \ B) ⁻¹' ({S'} : Set (Finset (Fin N))) =
      ((F.filter fun B ↦ S \ B = S' : Finset (Finset (Fin N))) : Set (Finset (Fin N))) ∪
        {B | B ∉ F ∧ S \ B = S'} := by
    ext B
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Finset.mem_coe,
      Finset.mem_filter, Set.mem_ofPred_eq]
    tauto
  have hnull : ProbabilityTheory.uniformOn (F : Set (Finset (Fin N)))
      {B | B ∉ F ∧ S \ B = S'} = 0 := by
    rw [ProbabilityTheory.uniformOn_eq_zero_iff (Finset.finite_toSet F)]
    ext B
    simp +contextual
  have hunion_eq : ProbabilityTheory.uniformOn (F : Set (Finset (Fin N)))
      (((F.filter fun B ↦ S \ B = S' : Finset (Finset (Fin N))) : Set (Finset (Fin N))) ∪
        {B | B ∉ F ∧ S \ B = S'}) =
      ProbabilityTheory.uniformOn (F : Set (Finset (Fin N)))
        ((F.filter fun B ↦ S \ B = S' : Finset (Finset (Fin N))) : Set (Finset (Fin N))) :=
    le_antisymm ((measure_union_le _ _).trans (by simp [hnull]))
      (measure_mono Set.subset_union_left)
  rw [measureReal_def, hpre, hunion_eq, ProbabilityTheory.uniformOn_apply_finset]
  have hinter : F ∩ F.filter (fun B ↦ S \ B = S') = F.filter (fun B ↦ S \ B = S') :=
    Finset.inter_eq_right.mpr (Finset.filter_subset _ F)
  rw [hinter, hFcard, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  by_cases hcond : S' ⊆ S ∧ S'.card = r
  · simp only [hcond, and_self, ↓reduceIte]
    have hfilt : F.filter (fun B ↦ S \ B = S') = {S \ S'} := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_singleton, F]
      constructor
      · rintro ⟨⟨hBS, _⟩, hsdiff⟩
        rw [← hsdiff, Finset.sdiff_sdiff_eq_self hBS]
      · rintro rfl
        refine ⟨⟨Finset.sdiff_subset, ?_⟩, Finset.sdiff_sdiff_eq_self hcond.1⟩
        rw [Finset.card_sdiff]
        simp [hcond.1, hcond.2, hS]
    rw [hfilt, Finset.card_singleton, Nat.cast_one, one_div]
  · simp only [hcond, ↓reduceIte]
    have hfilt : F.filter (fun B ↦ S \ B = S') = ∅ := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.notMem_empty, iff_false,
        not_and, F]
      rintro ⟨hBS, hBcard⟩ hsdiff
      apply hcond
      refine ⟨?_, ?_⟩
      · rw [← hsdiff]
        exact Finset.sdiff_subset
      · rw [← hsdiff, Finset.card_sdiff]
        simp only [Finset.inter_eq_left.mpr hBS, hS, hBcard]
        omega
    rw [hfilt, Finset.card_empty, Nat.cast_zero, zero_div]

private lemma sum_fixedCard_depoissonizationStep_eq {N n r : ℕ} (hnN : n ≤ N) (hrN : r ≤ N)
    {S' : Finset (Fin N)} (hS' : S'.card = r) :
    ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
      (N.choose n : ℝ)⁻¹ * (depoissonizationStep N n S r).real {S'} = (N.choose r : ℝ)⁻¹ := by
  classical
  by_cases hnr : n < r
  · have hterm : ∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
        (N.choose n : ℝ)⁻¹ * (depoissonizationStep N n S r).real {S'} =
          if S ⊆ S' then (N.choose n : ℝ)⁻¹ * ((N - n).choose (r - n) : ℝ)⁻¹ else 0 := by
      intro S hS
      rw [Finset.mem_powersetCard] at hS
      rw [depoissonizationStep_real_singleton_of_lt hrN hnr hS.2]
      by_cases hsub : S ⊆ S'
      · simp [hsub, hS']
      · simp [hsub]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    have hfilt : ((Finset.univ : Finset (Fin N)).powersetCard n).filter (fun S ↦ S ⊆ S') =
        S'.powersetCard n := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      tauto
    rw [hfilt, Finset.sum_const, Finset.card_powersetCard, hS', nsmul_eq_mul]
    have hchoose : (N.choose r : ℝ) * (r.choose n : ℝ) =
        (N.choose n : ℝ) * ((N - n).choose (r - n) : ℝ) := by
      exact_mod_cast Nat.choose_mul (n := N) hnr.le
    have hpos1 : (N.choose r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hrN).ne'
    have hpos2 : (N.choose n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hnN).ne'
    have hpos3 : ((N - n).choose (r - n) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    field_simp [hpos1, hpos2, hpos3]
    linarith [mul_comm (N.choose n : ℝ) ((N - n).choose (r - n) : ℝ)]
  · have hrn : r ≤ n := not_lt.mp hnr
    have hterm : ∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
        (N.choose n : ℝ)⁻¹ * (depoissonizationStep N n S r).real {S'} =
          if S' ⊆ S then (N.choose n : ℝ)⁻¹ * (n.choose r : ℝ)⁻¹ else 0 := by
      intro S hS
      rw [Finset.mem_powersetCard] at hS
      rw [depoissonizationStep_real_singleton_of_le hrn hS.2]
      by_cases hsub : S' ⊆ S
      · simp [hsub, hS']
      · simp [hsub]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    have hbij :
        (((Finset.univ : Finset (Fin N)).powersetCard n).filter (fun S ↦ S' ⊆ S)).card =
          ((Finset.univ \ S').powersetCard (n - r)).card := by
      refine Finset.card_bij (fun S _ ↦ S \ S') ?_ ?_ ?_
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
        simp only [Finset.mem_powersetCard, Finset.subset_sdiff]
        refine ⟨⟨Finset.subset_univ _, Finset.disjoint_sdiff.symm⟩, ?_⟩
        rw [Finset.card_sdiff]
        simp [hS.2, hS.1, hS']
      · intro S₁ hS₁ S₂ hS₂ heq
        simp only [Finset.mem_filter] at hS₁ hS₂
        rw [← Finset.union_sdiff_of_subset hS₁.2, ← Finset.union_sdiff_of_subset hS₂.2, heq]
      · intro T hT
        simp only [Finset.mem_powersetCard, Finset.subset_sdiff] at hT
        refine ⟨S' ∪ T, ?_, Finset.union_sdiff_cancel_left hT.1.2.symm⟩
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        refine ⟨?_, Finset.subset_union_left⟩
        rw [Finset.card_union_of_disjoint hT.1.2.symm, hS', hT.2]
        omega
    have hcompl : (Finset.univ \ S').card = N - r := by
      rw [Finset.card_sdiff]
      simp [hS']
    rw [Finset.sum_const, hbij, Finset.card_powersetCard, hcompl, nsmul_eq_mul]
    have hchoose : (N.choose n : ℝ) * (n.choose r : ℝ) =
        (N.choose r : ℝ) * ((N - r).choose (n - r) : ℝ) := by
      exact_mod_cast Nat.choose_mul (n := N) hrn
    have hpos1 : (N.choose r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hrN).ne'
    have hpos2 : (N.choose n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hnN).ne'
    have hpos3 : ((N - r).choose (n - r) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hpos4 : (n.choose r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hrn).ne'
    field_simp [hpos1, hpos2, hpos3, hpos4]
    linarith [mul_comm (N.choose r : ℝ) ((N - r).choose (n - r) : ℝ)]

private lemma integral_symmDiff_depoissonizationStep {N n r : ℕ} (hrN : r ≤ N)
    {S : Finset (Fin N)} (hS : S.card = n) :
    ∫ S', ((symmDiff S S').card : ℝ) ∂(depoissonizationStep N n S r) = |(r : ℝ) - (n : ℝ)| := by
  classical
  by_cases hnr : n < r
  · have hcompl : (Finset.univ \ S).card = N - n := by
      rw [Finset.card_sdiff]
      simp [hS]
    have hle : r - n ≤ (Finset.univ \ S).card := by omega
    unfold depoissonizationStep
    simp only [hnr, ↓reduceIte, hle]
    rw [integral_map .of_discrete .of_discrete]
    set F : Finset (Finset (Fin N)) := (Finset.univ \ S).powersetCard (r - n)
    have hFnonempty : (F : Set (Finset (Fin N))).Nonempty := by
      rw [Finset.coe_nonempty, Finset.powersetCard_nonempty]
      exact hle
    have : IsProbabilityMeasure (ProbabilityTheory.uniformOn (F : Set (Finset (Fin N)))) :=
      ProbabilityTheory.isProbabilityMeasure_uniformOn (Finset.finite_toSet F) hFnonempty
    have hae : ∀ᵐ A ∂ProbabilityTheory.uniformOn (F : Set (Finset (Fin N))),
        ((symmDiff S (S ∪ A)).card : ℝ) = |(r : ℝ) - (n : ℝ)| := by
      rw [ae_iff]
      have hnull : ProbabilityTheory.uniformOn (F : Set (Finset (Fin N))) (F : Set _)ᶜ = 0 := by
        rw [ProbabilityTheory.uniformOn_eq_zero_iff (Finset.finite_toSet F)]
        simp
      refine measure_mono_null (fun A hA ↦ ?_) hnull
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Finset.mem_coe] at hA ⊢
      intro hAF
      apply hA
      simp only [Finset.mem_powersetCard, Finset.subset_sdiff, F] at hAF
      have hsd : symmDiff S (S ∪ A) = A := by
        ext x
        simp only [Finset.mem_symmDiff, Finset.mem_union]
        have hx : x ∈ S → x ∉ A := fun hxS hxA ↦ Finset.disjoint_right.mp hAF.1.2 hxS hxA
        tauto
      rw [hsd, hAF.2, Nat.cast_sub hnr.le, abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hnr))]
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  · have hrn : r ≤ n := not_lt.mp hnr
    have hle : n - r ≤ S.card := by omega
    unfold depoissonizationStep
    simp only [not_lt.mpr hrn, ↓reduceIte, hle]
    rw [integral_map .of_discrete .of_discrete]
    set F : Finset (Finset (Fin N)) := S.powersetCard (n - r)
    have hFnonempty : (F : Set (Finset (Fin N))).Nonempty := by
      rw [Finset.coe_nonempty, Finset.powersetCard_nonempty]
      exact hle
    have : IsProbabilityMeasure (ProbabilityTheory.uniformOn (F : Set (Finset (Fin N)))) :=
      ProbabilityTheory.isProbabilityMeasure_uniformOn (Finset.finite_toSet F) hFnonempty
    have hae : ∀ᵐ B ∂ProbabilityTheory.uniformOn (F : Set (Finset (Fin N))),
        ((symmDiff S (S \ B)).card : ℝ) = |(r : ℝ) - (n : ℝ)| := by
      rw [ae_iff]
      have hnull : ProbabilityTheory.uniformOn (F : Set (Finset (Fin N))) (F : Set _)ᶜ = 0 := by
        rw [ProbabilityTheory.uniformOn_eq_zero_iff (Finset.finite_toSet F)]
        simp
      refine measure_mono_null (fun B hB ↦ ?_) hnull
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Finset.mem_coe] at hB ⊢
      intro hBF
      apply hB
      simp only [Finset.mem_powersetCard, F] at hBF
      have hsd : symmDiff S (S \ B) = B := by
        ext x
        simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
        have hx : x ∈ B → x ∈ S := fun hxB ↦ hBF.1 hxB
        tauto
      rw [hsd, hBF.2, Nat.cast_sub hrn, abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hrn)),
        neg_sub]
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

private lemma bind_binomial_eq_sum (N : ℕ) (q : I) (f : ℕ → Measure (Finset (Fin N))) :
    (ProbabilityTheory.binomial N q).bind f =
      ∑ r ∈ Finset.Iic N,
        ENNReal.ofReal ((N.choose r : ℝ) * (q : ℝ) ^ r * (1 - (q : ℝ)) ^ (N - r)) • f r := by
  ext s hs
  rw [Measure.bind_apply hs .of_discrete, ProbabilityTheory.binomial_eq_sum_dirac,
    sum_apply, lintegral_finset_sum_measure_aux]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_apply]

/-- The coupling Markov kernel mapping a subset `S` of `Fin (n * 2 ^ k)` to a
`Bin(n * 2 ^ k, 2 ^ (-k))`-sized subset `S'` by drawing `ξ ~ Bin(n * 2 ^ k, 2 ^ (-k))`, adding
`ξ - n` uniformly chosen points outside `S` when `ξ > n`, and removing `n - ξ` uniformly chosen
points of `S` when `ξ < n`. -/
noncomputable def depoissonizationKernel (n k : ℕ) :
    ProbabilityTheory.Kernel (Finset (Fin (n * 2 ^ k))) (Finset (Fin (n * 2 ^ k))) :=
  ProbabilityTheory.Kernel.ofFunOfCountable fun S ↦
    (ProbabilityTheory.binomial (n * 2 ^ k)
      ⟨(1 / 2 : ℝ) ^ k, by positivity, pow_le_one₀ (by positivity) (by norm_num)⟩).bind
      (depoissonizationStep (n * 2 ^ k) n S)

scoped instance instIsMarkovKernelDepoissonizationKernel (n k : ℕ) :
    ProbabilityTheory.IsMarkovKernel (depoissonizationKernel n k) := by
  refine ⟨fun S ↦ ⟨?_⟩⟩
  change ((ProbabilityTheory.binomial _ _).bind _) Set.univ = 1
  rw [bind_binomial_eq_sum, sum_apply]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg, sum_binomial_choose_eq_one, ENNReal.ofReal_one]
  intro r _
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by positivity) _))
    (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ (by positivity) (by norm_num))) _)

private lemma depoissonizationKernel_real_singleton (n k : ℕ)
    (S S' : Finset (Fin (n * 2 ^ k))) :
    (depoissonizationKernel n k S).real {S'} =
      ∑ r ∈ Finset.Iic (n * 2 ^ k),
        ((n * 2 ^ k).choose r : ℝ) * ((1 / 2 : ℝ) ^ k) ^ r *
          (1 - (1 / 2 : ℝ) ^ k) ^ (n * 2 ^ k - r) *
          (depoissonizationStep (n * 2 ^ k) n S r).real {S'} := by
  change ((ProbabilityTheory.binomial _ _).bind _).real {S'} = _
  rw [bind_binomial_eq_sum, measureReal_def, sum_apply,
    ENNReal.toReal_sum (fun r _ ↦ by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_ne_top (by simp) (measure_ne_top _ _))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal]
  · rfl
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by positivity) _))
      (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ (by positivity) (by norm_num))) _)

private lemma integral_symmDiff_depoissonizationKernel {n k : ℕ}
    {S : Finset (Fin (n * 2 ^ k))} (hS : S.card = n) :
    ∫ S', ((symmDiff S S').card : ℝ) ∂(depoissonizationKernel n k S) =
      ∫ r : ℕ, |(r : ℝ) - (n : ℝ)| ∂ProbabilityTheory.binomial (n * 2 ^ k)
        ⟨(1 / 2 : ℝ) ^ k, by positivity, pow_le_one₀ (by positivity) (by norm_num)⟩ := by
  change ∫ S', ((symmDiff S S').card : ℝ) ∂((ProbabilityTheory.binomial _ _).bind _) = _
  rw [bind_binomial_eq_sum,
    integral_finsetSum_measure (fun _ _ ↦ (integrable_of_finite _ _).smul_measure (by simp)),
    ProbabilityTheory.integral_binomial]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_Iic] at hr
  rw [integral_smul_measure, ENNReal.toReal_ofReal,
    integral_symmDiff_depoissonizationStep hr hS, smul_eq_mul]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by positivity) _))
    (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ (by positivity) (by norm_num))) _)

/-- **Coupling distance identity**: under the joint coupling
`(fixedCardSubsetMeasure (n * 2 ^ k) n) ⊗ₘ (depoissonizationKernel n k)`, the expected symmetric
difference between the input and output subsets equals
`∫ r, |(r : ℝ) - n| ∂Bin(n * 2 ^ k, 2 ^ (-k))`. -/
theorem bernoulli_fixedSize_coupling_symmDiff_eq (n k : ℕ) :
    ∫ pair : Finset (Fin (n * 2 ^ k)) × Finset (Fin (n * 2 ^ k)),
        ((symmDiff pair.1 pair.2).card : ℝ) ∂
          ((fixedCardSubsetMeasure (n * 2 ^ k) n) ⊗ₘ (depoissonizationKernel n k)) =
      ∫ r : ℕ, |(r : ℝ) - (n : ℝ)| ∂ProbabilityTheory.binomial (n * 2 ^ k)
        ⟨(1 / 2 : ℝ) ^ k, by positivity, pow_le_one₀ (by positivity) (by norm_num)⟩ := by
  set N : ℕ := n * 2 ^ k
  set p : ℝ := (1 / 2 : ℝ) ^ k
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  rw [Measure.integral_compProd (integrable_of_finite _ _)]
  have hae : (fun S ↦ ∫ S', ((symmDiff S S').card : ℝ) ∂(depoissonizationKernel n k S))
      =ᵐ[fixedCardSubsetMeasure N n] fun _ ↦
        ∫ r : ℕ, |(r : ℝ) - (n : ℝ)| ∂ProbabilityTheory.binomial N ⟨p, ⟨hp0, hp1⟩⟩ := by
    filter_upwards [fixedCardSubsetMeasure_ae_card N n] with S hS
    exact integral_symmDiff_depoissonizationKernel hS
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- **Coupling Bernoulli and fixed-size sampling**: pushing forward the uniform distribution on
`n`-element subsets of `Fin (n * 2 ^ k)` along `depoissonizationKernel n k` yields the i.i.d.
Bernoulli(`2 ^ (-k)`) subset measure `Discrepancy.bernoulliSubsetMeasure`, and the expected
symmetric difference between the input and output sets under the joint coupling law is at most
`√n`. -/
theorem bernoulli_fixedSize_coupling (n k : ℕ) :
    (depoissonizationKernel n k) ∘ₘ (fixedCardSubsetMeasure (n * 2 ^ k) n) =
      Discrepancy.bernoulliSubsetMeasure (n * 2 ^ k) ((1 / 2 : ℝ) ^ k) ∧
    ∫ pair : Finset (Fin (n * 2 ^ k)) × Finset (Fin (n * 2 ^ k)),
        ((symmDiff pair.1 pair.2).card : ℝ) ∂
          ((fixedCardSubsetMeasure (n * 2 ^ k) n) ⊗ₘ (depoissonizationKernel n k)) ≤
      Real.sqrt (n : ℝ) := by
  set N : ℕ := n * 2 ^ k
  set p : ℝ := (1 / 2 : ℝ) ^ k
  have hnN : n ≤ N := Nat.le_mul_of_pos_right n (Nat.two_pow_pos k)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  refine ⟨?_, ?_⟩
  · refine Measure.ext_of_measureReal_singleton fun S' ↦ ?_
    rw [Measure.comp_eq_sum_of_countable, measureReal_def,
      Measure.sum_apply _ (measurableSet_singleton S'), tsum_fintype,
      ENNReal.toReal_sum (fun S _ ↦ by
        rw [smul_apply, smul_eq_mul]
        exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
    simp only [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ← measureReal_def]
    simp_rw [fixedCardSubsetMeasure_real_singleton, depoissonizationKernel_real_singleton]
    have hsupp : ∑ S : Finset (Fin N),
        (if S.card = n then (N.choose n : ℝ)⁻¹ else 0) *
          ∑ r ∈ Finset.Iic N, (N.choose r : ℝ) * p ^ r * (1 - p) ^ (N - r) *
            (depoissonizationStep N n S r).real {S'} =
        ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
          ∑ r ∈ Finset.Iic N, (N.choose r : ℝ) * p ^ r * (1 - p) ^ (N - r) *
            ((N.choose n : ℝ)⁻¹ * (depoissonizationStep N n S r).real {S'}) := by
      rw [← Finset.sum_subset (fun _ _ ↦ Finset.mem_univ _)]
      · refine Finset.sum_congr rfl fun S hS ↦ ?_
        rw [Finset.mem_powersetCard] at hS
        simp only [hS.2, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        ring
      · intro S _ hSn
        simp at hSn
        simp [hSn]
    rw [hsupp, Finset.sum_comm]
    have hS'le : S'.card ≤ N := by simpa using S'.card_le_univ
    have hcollapse : ∑ r ∈ Finset.Iic N,
        ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
          (N.choose r : ℝ) * p ^ r * (1 - p) ^ (N - r) *
            ((N.choose n : ℝ)⁻¹ * (depoissonizationStep N n S r).real {S'}) =
        ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
          (N.choose S'.card : ℝ) * p ^ S'.card * (1 - p) ^ (N - S'.card) *
            ((N.choose n : ℝ)⁻¹ * (depoissonizationStep N n S S'.card).real {S'}) := by
      refine Finset.sum_eq_single S'.card ?_ ?_
      · intro r hrIic hrne
        refine Finset.sum_eq_zero fun S hS ↦ ?_
        rw [Finset.mem_powersetCard] at hS
        have hstep0 : (depoissonizationStep N n S r).real {S'} = 0 := by
          by_cases hnr : n < r
          · rw [depoissonizationStep_real_singleton_of_lt (Finset.mem_Iic.mp hrIic) hnr hS.2]
            simp [Ne.symm hrne]
          · rw [depoissonizationStep_real_singleton_of_le (not_lt.mp hnr) hS.2]
            simp [Ne.symm hrne]
        simp [hstep0]
      · intro hnotmem
        exact False.elim (hnotmem (Finset.mem_Iic.mpr hS'le))
    rw [hcollapse, ← Finset.mul_sum,
      sum_fixedCard_depoissonizationStep_eq hnN hS'le rfl]
    dsimp only [N]
    rw [Discrepancy.bernoulliSubsetMeasure_real_singleton hp0 hp1 S']
    have hpos : ((n * 2 ^ k : ℕ).choose S'.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by simpa [N] using hS'le)).ne'
    field_simp [hpos]
  · exact (bernoulli_fixedSize_coupling_symmDiff_eq n k).trans_le
      (integral_binomial_abs_sub_mean_le_sqrt n k)

end Depoissonization

/-! ### 5. Binomial Excess and Slice Maximum Bounds -/

section SliceBounds

/-- Under the i.i.d. Bernoulli(`2 ^ (-k)`) subset measure
`Discrepancy.bernoulliSubsetMeasure (n * 2 ^ k) (2 ^ (-k))`, the expected positive excess
`max (#S - n) 0` is at most `√n`. -/
theorem integral_posPart_card_sub_le_sqrt_of_bernoulliSubset (n k : ℕ) :
    ∫ S, max ((S.card : ℝ) - (n : ℝ)) 0
        ∂(Discrepancy.bernoulliSubsetMeasure (n * 2 ^ k) ((1 / 2 : ℝ) ^ k)) ≤
      Real.sqrt (n : ℝ) := by
  set p : ℝ := (1 / 2 : ℝ) ^ k
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have hmap : ∫ S, max ((S.card : ℝ) - (n : ℝ)) 0
        ∂(Discrepancy.bernoulliSubsetMeasure (n * 2 ^ k) p) =
      ∫ r : ℕ, max ((r : ℝ) - (n : ℝ)) 0
        ∂((Discrepancy.bernoulliSubsetMeasure (n * 2 ^ k) p).map Finset.card) := by
    rw [integral_map .of_discrete .of_discrete]
  rw [hmap, map_card_bernoulliSubsetMeasure hp0 hp1]
  refine (integral_mono (ProbabilityTheory.integrable_binomial _)
    (ProbabilityTheory.integrable_binomial _) fun r ↦ ?_).trans
    (integral_binomial_abs_sub_mean_le_sqrt n k)
  exact max_le (le_abs_self _) (abs_nonneg _)

private lemma integral_exp_indicator_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Set Ω} (hA : MeasurableSet A) {p : ℝ} (hp0 : 0 ≤ p)
    (hprob : P.real A = p) :
    ∫ ω, Real.exp (A.indicator (1 : Ω → ℝ) ω) ∂P ≤ Real.exp (2 * p) := by
  have hpt : ∀ ω, Real.exp (A.indicator (1 : Ω → ℝ) ω) =
      1 + (Real.exp 1 - 1) * A.indicator (1 : Ω → ℝ) ω := by
    intro ω
    by_cases hω : ω ∈ A <;> simp [hω]
  have hint_ind : Integrable (A.indicator (1 : Ω → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hA
  have hint_exp : Integrable (fun ω ↦ Real.exp (A.indicator (1 : Ω → ℝ) ω)) P :=
    Integrable.of_bound ((measurable_one.indicator hA).exp.aestronglyMeasurable) (Real.exp 1)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
        by_cases hω : ω ∈ A <;> simp [hω])
  calc
    ∫ ω, Real.exp (A.indicator (1 : Ω → ℝ) ω) ∂P
        = ∫ ω, (1 + (Real.exp 1 - 1) * A.indicator (1 : Ω → ℝ) ω) ∂P := by
          simp_rw [hpt]
    _ = (∫ _ : Ω, (1 : ℝ) ∂P) + (Real.exp 1 - 1) * ∫ ω, A.indicator (1 : Ω → ℝ) ω ∂P := by
          rw [integral_add (integrable_const 1) (hint_ind.const_mul _), integral_const_mul]
    _ = 1 + (Real.exp 1 - 1) * p := by
          simp [integral_indicator_one hA, hprob]
    _ ≤ Real.exp ((Real.exp 1 - 1) * p) := by
          linarith [Real.add_one_le_exp ((Real.exp 1 - 1) * p)]
    _ ≤ Real.exp (2 * p) := by
          rw [Real.exp_le_exp]
          have he : Real.exp 1 - 1 ≤ 2 := by linarith [Real.exp_one_lt_three]
          nlinarith

private lemma measurable_finset_sup' {Ω ι : Type*} [MeasurableSpace Ω] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable fun ω ↦ s.sup' hs fun i ↦ f i ω := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
      simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
      simp_rw [Finset.sup'_cons hs]
      exact (hf a (Finset.mem_cons_self a s)).sup
        (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma integrable_finset_sum_helper {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
      simp_rw [Finset.sum_cons]
      exact (hf a (Finset.mem_cons_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma integral_finset_sum_helper {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
      simp_rw [Finset.sum_cons]
      rw [integral_add (hf a (Finset.mem_cons_self a s))
        (integrable_finset_sum_helper s fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

/-- **Expected maximum of dependent binomial counts**: if `E : Fin M → Fin N → Set Ω` is a family
of `M` rows of `N` independent measurable events of common probability `p ∈ [0, 1]` on a
probability space `(Ω, P)` with `1 ≤ M`, then the expected maximum count across the `M` rows is at
most `2 * N * p + log M`. -/
theorem integral_sup'_binomial_count_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M N : ℕ} (hM : 1 ≤ M) {p : ℝ} (hp0 : 0 ≤ p) (_hp1 : p ≤ 1)
    {E : Fin M → Fin N → Set Ω} [∀ j i, DecidablePred (· ∈ E j i)]
    (hE : ∀ j i, MeasurableSet (E j i))
    (hindep : ∀ j : Fin M, ProbabilityTheory.iIndepFun
      (fun i : Fin N ↦ (E j i).indicator (1 : Ω → ℝ)) P)
    (hprob : ∀ j : Fin M, ∀ i : Fin N, P.real (E j i) = p) :
    ∫ ω, (Finset.univ.sup'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM)) fun j : Fin M ↦
          ((Finset.univ.filter fun i : Fin N ↦ ω ∈ E j i).card : ℝ)) ∂P ≤
      2 * (N : ℝ) * p + Real.log (M : ℝ) := by
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  let X : Fin M → Ω → ℝ := fun j ω ↦
    ∑ i : Fin N, (E j i).indicator (1 : Ω → ℝ) ω
  let Z : Ω → ℝ := fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun j : Fin M ↦ X j ω
  have hX_eq : ∀ j ω,
      ((Finset.univ.filter fun i : Fin N ↦ ω ∈ E j i).card : ℝ) = X j ω := by
    intro j ω
    simp only [X, Finset.card_filter, Nat.cast_sum, Set.indicator_apply, Pi.one_apply, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
  have hX_meas : ∀ j, Measurable (X j) := fun j ↦
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_one.indicator (hE j i)
  have hZ_meas : Measurable Z :=
    measurable_finset_sup' Finset.univ_nonempty fun j _ ↦ hX_meas j
  have hZ_bound : ∀ ω, Z ω ≤ (N : ℝ) := by
    intro ω
    refine Finset.sup'_le _ _ fun j _ ↦ ?_
    rw [← hX_eq]
    have hle : (Finset.univ.filter fun i : Fin N ↦ ω ∈ E j i).card ≤ N :=
      (Finset.card_filter_le Finset.univ _).trans_eq (Finset.card_fin N)
    exact Nat.cast_le.mpr hle
  have hZ_nonneg : ∀ ω, 0 ≤ Z ω := by
    intro ω
    obtain ⟨j₀⟩ := (inferInstance : Nonempty (Fin M))
    refine le_trans ?_ (Finset.le_sup' (fun j ↦ X j ω) (Finset.mem_univ j₀))
    rw [← hX_eq]
    exact Nat.cast_nonneg _
  have hint_Z : Integrable Z P :=
    Integrable.of_bound hZ_meas.aestronglyMeasurable (N : ℝ)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hZ_nonneg ω)]
        exact hZ_bound ω)
  have hint_expZ : Integrable (fun ω ↦ Real.exp (Z ω)) P :=
    Integrable.of_bound hZ_meas.exp.aestronglyMeasurable (Real.exp (N : ℝ))
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
        exact hZ_bound ω)
  have hint_expX : ∀ j : Fin M, Integrable (fun ω ↦ Real.exp (X j ω)) P := by
    intro j
    refine Integrable.of_bound (hX_meas j).exp.aestronglyMeasurable (Real.exp (N : ℝ))
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp, ← hX_eq]
    have hle : (Finset.univ.filter fun i : Fin N ↦ ω ∈ E j i).card ≤ N :=
      (Finset.card_filter_le Finset.univ _).trans_eq (Finset.card_fin N)
    exact Nat.cast_le.mpr hle
  have hrow_mgf : ∀ j : Fin M, ∫ ω, Real.exp (X j ω) ∂P ≤ Real.exp (2 * (N : ℝ) * p) := by
    intro j
    have hmgf : ∫ ω, Real.exp (X j ω) ∂P =
        ∏ i : Fin N, ∫ ω, Real.exp ((E j i).indicator (1 : Ω → ℝ) ω) ∂P := by
      simpa [ProbabilityTheory.mgf, X, one_mul] using
        (hindep j).mgf_sum (fun i ↦ measurable_one.indicator (hE j i)) Finset.univ (t := 1)
    rw [hmgf]
    calc
      ∏ i : Fin N, ∫ ω, Real.exp ((E j i).indicator (1 : Ω → ℝ) ω) ∂P
          ≤ ∏ _i : Fin N, Real.exp (2 * p) := by
            gcongr with i _
            exact integral_exp_indicator_le (hE j i) hp0 (hprob j i)
      _ = Real.exp (2 * (N : ℝ) * p) := by
            rw [Finset.prod_const, Finset.card_fin, ← Real.exp_nat_mul]
            congr 1
            ring
  have hexpZ_le : ∫ ω, Real.exp (Z ω) ∂P ≤ Real.exp (2 * (N : ℝ) * p + Real.log (M : ℝ)) := by
    have hpt : ∀ ω, Real.exp (Z ω) ≤ ∑ j : Fin M, Real.exp (X j ω) := by
      intro ω
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin M ↦ X j ω)
      have hZ_j₀ : Z ω = X j₀ ω := hj₀
      rw [hZ_j₀]
      exact Finset.single_le_sum (f := fun j : Fin M ↦ Real.exp (X j ω))
        (fun j _ ↦ (Real.exp_pos _).le) (Finset.mem_univ j₀)
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    calc
      ∫ ω, Real.exp (Z ω) ∂P
          ≤ ∫ ω, (∑ j : Fin M, Real.exp (X j ω)) ∂P :=
            integral_mono hint_expZ
              (integrable_finset_sum_helper Finset.univ fun j _ ↦ hint_expX j) hpt
      _ = ∑ j : Fin M, ∫ ω, Real.exp (X j ω) ∂P :=
            integral_finset_sum_helper Finset.univ fun j _ ↦ hint_expX j
      _ ≤ ∑ _j : Fin M, Real.exp (2 * (N : ℝ) * p) :=
            Finset.sum_le_sum fun j _ ↦ hrow_mgf j
      _ = (M : ℝ) * Real.exp (2 * (N : ℝ) * p) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = Real.exp (2 * (N : ℝ) * p + Real.log (M : ℝ)) := by
            rw [Real.exp_add, Real.exp_log hMpos, mul_comm]
  set B : ℝ := 2 * (N : ℝ) * p + Real.log (M : ℝ)
  have hlin : ∀ ω, Z ω - B ≤ Real.exp (-B) * Real.exp (Z ω) - 1 := by
    intro ω
    have h1 := Real.add_one_le_exp (Z ω - B)
    rw [sub_eq_neg_add, Real.exp_add] at h1
    linarith
  have hint_diff : ∫ ω, (Z ω - B) ∂P ≤ ∫ ω, (Real.exp (-B) * Real.exp (Z ω) - 1) ∂P :=
    integral_mono (hint_Z.sub (integrable_const B))
      ((hint_expZ.const_mul (Real.exp (-B))).sub (integrable_const 1)) hlin
  rw [integral_sub hint_Z (integrable_const B),
    integral_sub (hint_expZ.const_mul (Real.exp (-B))) (integrable_const 1),
    integral_const_mul] at hint_diff
  simp only [integral_const, probReal_univ, one_smul] at hint_diff
  have hprod_le : Real.exp (-B) * ∫ ω, Real.exp (Z ω) ∂P ≤ 1 := by
    calc
      Real.exp (-B) * ∫ ω, Real.exp (Z ω) ∂P
          ≤ Real.exp (-B) * Real.exp B :=
            mul_le_mul_of_nonneg_left hexpZ_le (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hZ_le_B : ∫ ω, Z ω ∂P ≤ B := by linarith
  simpa only [Z, X, hX_eq, B] using hZ_le_B

end SliceBounds

end Papers.arxiv_2607_12263
