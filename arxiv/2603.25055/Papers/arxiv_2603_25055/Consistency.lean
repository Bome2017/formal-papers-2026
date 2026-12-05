module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Stepanov, "Kendall Correlation
   Coefficient for non-Identically Distributed Variables", arXiv:2603.25055,
   https://arxiv.org/abs/2603.25055v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2603_25055.Defs

import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2603_25055.UnbiasednessAndLimits

/-!
# Variance Bound and Weak Consistency of the Rank Kendall Coefficient

This module formalizes Section 2, Theorem 2.3 (Equations `(2.1)` and the five-term second-moment
decomposition `E_1 + E_2 + E_3 + E_4 + E_5`) of Alexei Stepanov, *"Kendall Correlation Coefficient
for non-Identically Distributed Variables"* (`arXiv:2603.25055v1`), establishing the variance
upper bound for `\tilde{τ}_n`, unconditional convergence in probability `\tilde{τ}_n - τ_n → 0`,
subsequential weak consistency `\tilde{τ}_{φ(m)} → τ ∈ [-1, 1]`, and conditional consistency
`\tilde{τ}_n → τ` whenever `τ_n → τ`.

## Main declarations

* `Papers.arxiv_2603_25055.concomitantConcordanceSum`: the sum
  `S_n(ω) = ∑_{i} ∑_{j < i} I_{ji}(ω)` of concomitant concordance indicators.
* `Papers.arxiv_2603_25055.integral_concomitantConcordanceSum_eq` and
  `Papers.arxiv_2603_25055.integral_rankKendallTauRV_eq`: unbiasedness identities
  `E[S_n] = ∑_{k} ∑_{m ≠ k} p_{mk}` and `E[\tilde{τ}_n] = τ_n`.
* `Papers.arxiv_2603_25055.variance_rankKendallTauRV_le_secondMoment_sub`: Equation `(2.1)`
  bounding `Var(\tilde{τ}_n)` by `16 / (n - 1)^4 * (E[S_n^2] - (∑_{k} ∑_{m ≠ k} p_{mk})^2)`.
* `Papers.arxiv_2603_25055.integral_concomitantConcordanceSum_sq_eq_five_terms` and
  `Papers.arxiv_2603_25055.integral_disjointPairs_concomitantConcordance_le`: the five-term
  second-moment decomposition `E[S_n^2] = E_1 + E_2 + E_3 + E_4 + E_5` and the cancellation bound
  `E_5 ≤ (∑_{k} ∑_{m ≠ k} p_{mk})^2`.
* `Papers.arxiv_2603_25055.variance_rankKendallTauRV_le` and
  `Papers.arxiv_2603_25055.tendsto_variance_rankKendallTauRV`: the explicit variance bound
  `Var(\tilde{τ}_n) ≤ 8 n (2 n - 3) / (n - 1)^3` and `Var(\tilde{τ}_n) → 0`.
* `Papers.arxiv_2603_25055.tendstoInMeasure_rankKendallTauRV_sub`,
  `Papers.arxiv_2603_25055.tendstoInMeasure_rankKendallTauRV_of_tendsto`, and
  `Papers.arxiv_2603_25055.tendstoInMeasure_rankKendallTauRV_subseq`: unconditional fluctuation
  consistency `\tilde{τ}_n - τ_n → 0`, repaired conditional Theorem 2.3 (`\tilde{τ}_n → τ`
  when `τ_n → τ`), and unconditional subsequential consistency along a convergent subsequence
  of `τ_n`.

## Source correspondence

* Section 2 (`Kendall_non-Identically_Distributed.tex`, lines 257–259, Equation `(2.1)`):
  `concomitantConcordanceSum`, `variance_rankKendallTauRV_le_secondMoment_sub`.
* Section 2 (`Kendall_non-Identically_Distributed.tex`, lines 262–306, `E_1`–`E_5`):
  `integral_concomitantConcordanceSum_sq_eq_five_terms`,
  `integral_diag_concomitantConcordance_le`,
  `two_mul_integral_chain_concomitantConcordance_le`,
  `two_mul_integral_sharedUpper_concomitantConcordance_le`,
  `two_mul_integral_sharedLower_concomitantConcordance_le`,
  `integral_disjointPairs_concomitantConcordance_eq`,
  `integral_disjointPairs_concomitantConcordance_le`.
* Section 2 (`Kendall_non-Identically_Distributed.tex`, lines 244–255 and 308–311, Theorem 2.3):
  `variance_rankKendallTauRV_le`, `tendsto_variance_rankKendallTauRV`,
  `tendstoInMeasure_rankKendallTauRV_sub`, `tendstoInMeasure_rankKendallTauRV_of_tendsto`,
  `tendstoInMeasure_rankKendallTauRV_subseq`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2603_25055

/-! ### 1. Concomitant Concordance Sum and Unbiasedness -/

/-- The sum `S_n(ω) = ∑_{i} ∑_{j < i} I_{ji}(ω)` of concomitant concordance indicators
appearing in Equations `(1.1)` and `(2.1)`. -/
def concomitantConcordanceSum {Ω : Type*} {n : ℕ} (X Y : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ Finset.Iio i,
    concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) j i

/-- Definitional unfolding of `concomitantConcordanceSum`. -/
theorem concomitantConcordanceSum_def {Ω : Type*} {n : ℕ} (X Y : Fin n → Ω → ℝ) (ω : Ω) :
    concomitantConcordanceSum X Y ω =
      ∑ i : Fin n, ∑ j ∈ Finset.Iio i,
        concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) j i := by
  unfold concomitantConcordanceSum
  rfl

/-- Nonnegativity `0 ≤ concomitantConcordanceSum X Y ω`. -/
theorem concomitantConcordanceSum_nonneg {Ω : Type*} {n : ℕ} (X Y : Fin n → Ω → ℝ) (ω : Ω) :
    0 ≤ concomitantConcordanceSum X Y ω :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    concomitantConcordanceInd_nonneg _ _ j i

private lemma sum_card_Iio_eq (n : ℕ) :
    (∑ i : Fin n, ((Finset.Iio i).card : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have hnat : 2 * ∑ i : Fin n, (i : ℕ) = n * (n - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ k), mul_comm 2, Finset.sum_range_id_mul_two]
  have hcast : (2 : ℝ) * (∑ i : Fin n, (i : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) := by
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel] at hnat ⊢
      have hcast' : ((2 * ∑ i : Fin (m + 1), (i : ℕ) : ℕ) : ℝ) = (((m + 1) * m : ℕ) : ℝ) :=
        congrArg Nat.cast hnat
      push_cast at hcast' ⊢
      linarith
  have hcard : ∀ i : Fin n, ((Finset.Iio i).card : ℝ) = (i : ℝ) := fun i ↦ by
    rw [Fin.card_Iio]
  simp_rw [hcard]
  linarith

/-- Deterministic upper bound `concomitantConcordanceSum X Y ω ≤ n (n - 1) / 2`. -/
theorem concomitantConcordanceSum_le {Ω : Type*} {n : ℕ} (X Y : Fin n → Ω → ℝ) (ω : Ω) :
    concomitantConcordanceSum X Y ω ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  rw [concomitantConcordanceSum_def]
  calc (∑ i : Fin n, ∑ j ∈ Finset.Iio i,
          concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) j i)
      ≤ ∑ i : Fin n, ∑ _j ∈ Finset.Iio i, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          concomitantConcordanceInd_le_one _ _ j i
    _ = ∑ i : Fin n, ((Finset.Iio i).card : ℝ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp
    _ = (n : ℝ) * ((n : ℝ) - 1) / 2 := sum_card_Iio_eq n

/-- Borel measurability of `concomitantConcordanceSum X Y`. -/
@[fun_prop]
theorem measurable_concomitantConcordanceSum {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {X Y : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) :
    Measurable (concomitantConcordanceSum X Y) := by
  refine Finset.measurable_sum Finset.univ fun i _ ↦
    Finset.measurable_sum (Finset.Iio i) fun j _ ↦ ?_
  exact (measurable_concomitantConcordanceInd j i).comp
    ((Measurable.of_eval hX).prodMk (Measurable.of_eval hY))

/-- Square-integrability (`MemLp _ 2 μ`) of `concomitantConcordanceSum X Y` on a probability
space. -/
theorem memLp_concomitantConcordanceSum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} {X Y : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) :
    MemLp (concomitantConcordanceSum X Y) 2 μ := by
  refine MemLp.of_bound (measurable_concomitantConcordanceSum hX hY).aestronglyMeasurable
    ((n : ℝ) * ((n : ℝ) - 1) / 2) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (concomitantConcordanceSum_nonneg X Y ω)]
  exact concomitantConcordanceSum_le X Y ω

/-- Representation of `rankKendallTauRV X Y ω` as a linear rescaling of
`concomitantConcordanceSum X Y ω`. -/
theorem rankKendallTauRV_eq_sub {Ω : Type*} {n : ℕ} (X Y : Fin n → Ω → ℝ) (ω : Ω) :
    rankKendallTauRV X Y ω =
      4 / ((n : ℝ) * ((n : ℝ) - 1)) * concomitantConcordanceSum X Y ω - 1 := by
  rw [rankKendallTauRV_def, rankKendallTau_def, concomitantConcordanceSum_def]
  ring

private lemma integrable_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω]
    (s : Finset ι) {μ : Measure Ω} {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfn : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      rw [Finset.sum_insert ha]
    rw [hfn]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω]
    (s : Finset ι) {μ : Measure Ω} {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfn : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      rw [Finset.sum_insert ha]
    rw [hfn, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma ite_sort_eq_concomitantConcordanceInd_of_injective {n : ℕ} {x y : Fin n → ℝ}
    (hx : Function.Injective x) {a b : Fin n} (hab : a ≠ b) :
    (if x (Tuple.sort x a) ≤ x (Tuple.sort x b) ∧ y (Tuple.sort x a) ≤ y (Tuple.sort x b)
      then (1 : ℝ) else 0) =
      if a < b then concomitantConcordanceInd x y a b else 0 := by
  have hmono : StrictMono (x ∘ Tuple.sort x) :=
    (Tuple.monotone_sort x).strictMono_of_injective (hx.comp (Tuple.sort x).injective)
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hxle : x (Tuple.sort x a) ≤ x (Tuple.sort x b) := (hmono hlt).le
    simp only [hlt, hxle, true_and, ↓reduceIte, concomitantConcordanceInd_def, concomitant_def]
    rfl
  · have hxgt : x (Tuple.sort x b) < x (Tuple.sort x a) := hmono hgt
    have hnotle : ¬ (x (Tuple.sort x a) ≤ x (Tuple.sort x b)) := not_le.mpr hxgt
    have hnotlt : ¬ (a < b) := not_lt.mpr hgt.le
    simp [hnotle, hnotlt]

private lemma concomitantConcordanceSum_eq_sum_ne_of_injective {n : ℕ} {x y : Fin n → ℝ}
    (hx : Function.Injective x) :
    (∑ i : Fin n, ∑ j ∈ Finset.Iio i, concomitantConcordanceInd x y j i) =
      ∑ k : Fin n, ∑ m ∈ Finset.univ.erase k,
        if x m ≤ x k ∧ y m ≤ y k then (1 : ℝ) else 0 := by
  let σ := Tuple.sort x
  have hleft :
      (∑ i : Fin n, ∑ j ∈ Finset.Iio i, concomitantConcordanceInd x y j i) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          concomitantConcordanceInd x y p.1 p.2 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type (γ := ℝ), Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter (s := Finset.univ)]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
  have hright :
      (∑ k : Fin n, ∑ m ∈ Finset.univ.erase k,
        if x m ≤ x k ∧ y m ≤ y k then (1 : ℝ) else 0) =
        ∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin n ↦ q.1 ≠ q.2),
          if x q.1 ≤ x q.2 ∧ y q.1 ≤ y q.2 then (1 : ℝ) else 0 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type (γ := ℝ), Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_filter (s := Finset.univ)]
    congr 1
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase]
  rw [hleft, hright]
  have hperm :
      (∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin n ↦ q.1 ≠ q.2),
        if x q.1 ≤ x q.2 ∧ y q.1 ≤ y q.2 then (1 : ℝ) else 0) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
        if x (σ p.1) ≤ x (σ p.2) ∧ y (σ p.1) ≤ y (σ p.2) then (1 : ℝ) else 0 := by
    refine Finset.sum_bij (fun p _ ↦ (σ.symm p.1, σ.symm p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact σ.symm.injective.ne hp
    · intro p₁ _ p₂ _ h
      exact Prod.ext (σ.symm.injective (Prod.mk.inj h).1) (σ.symm.injective (Prod.mk.inj h).2)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨(σ q.1, σ q.2), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact σ.injective.ne hq
    · intro p _
      simp
  rw [hperm]
  have hterm :
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
        if x (σ p.1) ≤ x (σ p.2) ∧ y (σ p.1) ≤ y (σ p.2) then (1 : ℝ) else 0) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
        if p.1 < p.2 then concomitantConcordanceInd x y p.1 p.2 else 0 := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact ite_sort_eq_concomitantConcordanceInd_of_injective hx hp
  rw [hterm, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h1 : p.1 < p.2
  · simp [h1, h1.ne]
  · simp [h1]

private lemma measurableSet_le_and_le {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {X Y : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (j i : Fin n) :
    MeasurableSet {ω | X j ω ≤ X i ω ∧ Y j ω ≤ Y i ω} :=
  (measurableSet_le (hX j) (hX i)).inter (measurableSet_le (hY j) (hY i))

private lemma integral_ite_le_and_le_eq_crossConcordanceProb {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {n : ℕ} {X Y : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (j i : Fin n) :
    (∫ ω, (if X j ω ≤ X i ω ∧ Y j ω ≤ Y i ω then (1 : ℝ) else 0) ∂μ) =
      crossConcordanceProb μ X Y j i := by
  let S : Set Ω := {ω | X j ω ≤ X i ω ∧ Y j ω ≤ Y i ω}
  have hS : MeasurableSet S := measurableSet_le_and_le hX hY j i
  have hind : (fun ω ↦ if X j ω ≤ X i ω ∧ Y j ω ≤ Y i ω then (1 : ℝ) else 0) =
      S.indicator (1 : Ω → ℝ) := by
    ext ω
    by_cases h : X j ω ≤ X i ω ∧ Y j ω ≤ Y i ω <;> simp [S, h]
  rw [hind, integral_indicator_one hS, crossConcordanceProb_def]

/-- Unbiasedness of the concomitant concordance sum: `E[S_n] = ∑_{k} ∑_{m ≠ k} p_{mk}` when
`(X_i, Y_i)` are independent with atom-free `X`-marginals. -/
theorem integral_concomitantConcordanceSum_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} {X Y : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ)
    (hatom : ∀ i, NullSingletonClass (μ.map (X i))) :
    ∫ ω, concomitantConcordanceSum X Y ω ∂μ =
      ∑ k : Fin n, ∑ m ∈ Finset.univ.erase k, crossConcordanceProb μ X Y m k := by
  have hindepX : iIndepFun X μ :=
    hindep.comp (fun _ p ↦ p.1) (fun _ ↦ measurable_fst)
  have hae : ∀ᵐ ω ∂μ, concomitantConcordanceSum X Y ω =
      ∑ k : Fin n, ∑ m ∈ Finset.univ.erase k,
        if X m ω ≤ X k ω ∧ Y m ω ≤ Y k ω then (1 : ℝ) else 0 := by
    filter_upwards [ae_injective_of_iIndepFun_nullSingletonClass μ hX hindepX hatom] with ω hω
    exact concomitantConcordanceSum_eq_sum_ne_of_injective hω
  rw [integral_congr_ae hae]
  have hint_inner : ∀ k : Fin n, ∀ m ∈ Finset.univ.erase k,
      Integrable (fun ω ↦ if X m ω ≤ X k ω ∧ Y m ω ≤ Y k ω then (1 : ℝ) else 0) μ := by
    intro k m _
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun ω ↦ ?_)
    · exact (Measurable.ite (measurableSet_le_and_le hX hY m k)
        measurable_const measurable_const).aestronglyMeasurable
    · split_ifs <;> simp
  rw [integral_finset_sum_fun Finset.univ fun k _ ↦
    integrable_finset_sum_fun (Finset.univ.erase k) (hint_inner k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finset_sum_fun (Finset.univ.erase k) (hint_inner k)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  exact integral_ite_le_and_le_eq_crossConcordanceProb μ hX hY m k

/-- Unbiasedness `E[\tilde{τ}_n] = τ_n` of the rank Kendall correlation coefficient for
independent non-identical bivariate observations with atom-free `X`-marginals. -/
theorem integral_rankKendallTauRV_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} {X Y : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ)
    (hatom : ∀ i, NullSingletonClass (μ.map (X i))) :
    ∫ ω, rankKendallTauRV X Y ω ∂μ = nonIdenticalKendallTau μ X Y := by
  have hintS : Integrable (concomitantConcordanceSum X Y) μ :=
    (memLp_concomitantConcordanceSum μ hX hY).integrable one_le_two
  have hfn : rankKendallTauRV X Y =
      fun ω ↦ 4 / ((n : ℝ) * ((n : ℝ) - 1)) * concomitantConcordanceSum X Y ω - 1 := by
    ext ω
    exact rankKendallTauRV_eq_sub X Y ω
  rw [hfn, integral_sub (hintS.const_mul _) (integrable_const 1), integral_const_mul,
    integral_const, probReal_univ, one_smul,
    integral_concomitantConcordanceSum_eq μ hX hY hindep hatom, nonIdenticalKendallTau_def]
  ring

/-! ### 2. Equation (2.1): Variance Bound via Second Moment of `S_n` -/

/-- **Equation `(2.1)`** (`Kendall_non-Identically_Distributed.tex`, line 258):
for `2 ≤ n`,
`Var(\tilde{τ}_n) ≤ (16 / (n - 1)^4) * (E[S_n^2] - (∑_{k} ∑_{m ≠ k} p_{mk})^2)`. -/
theorem variance_rankKendallTauRV_le_secondMoment_sub {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (hn : 2 ≤ n) {X Y : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ)
    (hatom : ∀ i, NullSingletonClass (μ.map (X i))) :
    ProbabilityTheory.variance (rankKendallTauRV X Y) μ ≤
      16 / (((n : ℝ) - 1) ^ 4) *
        ((∫ ω, concomitantConcordanceSum X Y ω ^ 2 ∂μ) -
          (∑ k : Fin n, ∑ m ∈ Finset.univ.erase k, crossConcordanceProb μ X Y m k) ^ 2) := by
  let a : ℝ := 4 / ((n : ℝ) * ((n : ℝ) - 1))
  have hfn : rankKendallTauRV X Y = fun ω ↦ a * concomitantConcordanceSum X Y ω - 1 := by
    ext ω
    exact rankKendallTauRV_eq_sub X Y ω
  have hmeasS : AEStronglyMeasurable (concomitantConcordanceSum X Y) μ :=
    (measurable_concomitantConcordanceSum hX hY).aestronglyMeasurable
  have hmemS : MemLp (concomitantConcordanceSum X Y) 2 μ :=
    memLp_concomitantConcordanceSum μ hX hY
  have hvar_eq : ProbabilityTheory.variance (rankKendallTauRV X Y) μ =
      a ^ 2 * ProbabilityTheory.variance (concomitantConcordanceSum X Y) μ := by
    rw [hfn, ProbabilityTheory.variance_sub_const (hmeasS.const_mul a) 1,
      ProbabilityTheory.variance_const_mul]
  have hvarS : ProbabilityTheory.variance (concomitantConcordanceSum X Y) μ =
      (∫ ω, concomitantConcordanceSum X Y ω ^ 2 ∂μ) -
        (∑ k : Fin n, ∑ m ∈ Finset.univ.erase k, crossConcordanceProb μ X Y m k) ^ 2 := by
    rw [ProbabilityTheory.variance_eq_sub hmemS,
      integral_concomitantConcordanceSum_eq μ hX hY hindep hatom]
    rfl
  have hvarS_nonneg : 0 ≤ ProbabilityTheory.variance (concomitantConcordanceSum X Y) μ :=
    ProbabilityTheory.variance_nonneg _ _
  have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hsub_pos : 0 < (n : ℝ) - 1 := by linarith
  have ha_sq : a ^ 2 = 16 / ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2) := by
    dsimp [a]
    rw [div_pow]
    ring
  have hden_le : (((n : ℝ) - 1) ^ 4) ≤ (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 := by
    have hsq : ((n : ℝ) - 1) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
    have hpow : ((n : ℝ) - 1) ^ 4 = ((n : ℝ) - 1) ^ 2 * ((n : ℝ) - 1) ^ 2 := by ring
    rw [hpow]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have ha_le : a ^ 2 ≤ 16 / (((n : ℝ) - 1) ^ 4) := by
    rw [ha_sq]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
  rw [hvar_eq, ← hvarS]
  exact mul_le_mul_of_nonneg_right ha_le hvarS_nonneg

/-! ### 3. Five-Term Second-Moment Decomposition `E_1 + E_2 + E_3 + E_4 + E_5` -/

private lemma concomitantConcordanceSum_sq_eq_five_terms {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j ∈ Finset.Iio i, concomitantConcordanceInd x y j i) ^ 2 =
      (∑ i : Fin n, ∑ j ∈ Finset.Iio i, concomitantConcordanceInd x y j i ^ 2) +
      2 * (∑ k : Fin n, ∑ i ∈ Finset.Iio k, ∑ j ∈ Finset.Iio i,
        concomitantConcordanceInd x y j i * concomitantConcordanceInd x y i k) +
      2 * (∑ i : Fin n, ∑ j ∈ Finset.Iio i, ∑ m ∈ Finset.Iio j,
        concomitantConcordanceInd x y j i * concomitantConcordanceInd x y m i) +
      2 * (∑ i : Fin n, ∑ k ∈ Finset.Iio i, ∑ j ∈ Finset.Iio k,
        concomitantConcordanceInd x y j i * concomitantConcordanceInd x y j k) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        ∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin n ↦
          q.1 < q.2 ∧ q.1 ≠ p.1 ∧ q.1 ≠ p.2 ∧ q.2 ≠ p.1 ∧ q.2 ≠ p.2),
        concomitantConcordanceInd x y p.1 p.2 * concomitantConcordanceInd x y q.1 q.2) := by
  let P : Finset (Fin n × Fin n) := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  let f : (Fin n × Fin n) × (Fin n × Fin n) → ℝ := fun a ↦
    concomitantConcordanceInd x y a.1.1 a.1.2 * concomitantConcordanceInd x y a.2.1 a.2.2
  have hsumP : (∑ i : Fin n, ∑ j ∈ Finset.Iio i, concomitantConcordanceInd x y j i) =
      ∑ p ∈ P, concomitantConcordanceInd x y p.1 p.2 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp
  have hsq : (∑ p ∈ P, concomitantConcordanceInd x y p.1 p.2) ^ 2 =
      ∑ a ∈ P ×ˢ P, f a := by
    rw [sq, Finset.sum_mul_sum, Finset.sum_product]
  rw [hsumP, hsq]
  let S := P ×ˢ P
  let S₁ := S.filter (fun a ↦ ¬ a.1 = a.2)
  let S₂ := S₁.filter (fun a ↦ ¬ a.1.1 = a.2.1)
  let S₃ := S₂.filter (fun a ↦ ¬ a.1.2 = a.2.2)
  let S₄ := S₃.filter (fun a ↦ ¬ a.1.2 = a.2.1)
  let S₅ := S₄.filter (fun a ↦ ¬ a.1.1 = a.2.2)
  have hsplit1 : ∑ a ∈ S, f a =
      (∑ a ∈ S.filter (fun a ↦ a.1 = a.2), f a) + ∑ a ∈ S₁, f a :=
    (Finset.sum_filter_add_sum_filter_not S (fun a ↦ a.1 = a.2) f).symm
  have hsplit2 : ∑ a ∈ S₁, f a =
      (∑ a ∈ S₁.filter (fun a ↦ a.1.1 = a.2.1), f a) + ∑ a ∈ S₂, f a :=
    (Finset.sum_filter_add_sum_filter_not S₁ (fun a ↦ a.1.1 = a.2.1) f).symm
  have hsplit3 : ∑ a ∈ S₂, f a =
      (∑ a ∈ S₂.filter (fun a ↦ a.1.2 = a.2.2), f a) + ∑ a ∈ S₃, f a :=
    (Finset.sum_filter_add_sum_filter_not S₂ (fun a ↦ a.1.2 = a.2.2) f).symm
  have hsplit4 : ∑ a ∈ S₃, f a =
      (∑ a ∈ S₃.filter (fun a ↦ a.1.2 = a.2.1), f a) + ∑ a ∈ S₄, f a :=
    (Finset.sum_filter_add_sum_filter_not S₃ (fun a ↦ a.1.2 = a.2.1) f).symm
  have hsplit5 : ∑ a ∈ S₄, f a =
      (∑ a ∈ S₄.filter (fun a ↦ a.1.1 = a.2.2), f a) + ∑ a ∈ S₅, f a :=
    (Finset.sum_filter_add_sum_filter_not S₄ (fun a ↦ a.1.1 = a.2.2) f).symm
  -- Term 1: diagonal `a.1 = a.2`
  have hE1 : (∑ a ∈ S.filter (fun a ↦ a.1 = a.2), f a) =
      ∑ i : Fin n, ∑ j ∈ Finset.Iio i, concomitantConcordanceInd x y j i ^ 2 := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun a _ ↦ (⟨a.1.2, a.1.1⟩ : Σ _ : Fin n, Fin n)) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [S, P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at ha
      simp [ha.1.1]
    · intro a₁ ha₁ a₂ ha₂ h
      simp only [S, P, Finset.mem_filter] at ha₁ ha₂
      rcases a₁ with ⟨⟨x₁, y₁⟩, ⟨z₁, w₁⟩⟩
      rcases a₂ with ⟨⟨x₂, y₂⟩, ⟨z₂, w₂⟩⟩
      have heq1 : (x₁, y₁) = (z₁, w₁) := ha₁.2
      have heq2 : (x₂, y₂) = (z₂, w₂) := ha₂.2
      injection heq1 with hxz1 hyw1
      injection heq2 with hxz2 hyw2
      injection h with hy hx
      subst hy hx hxz1 hyw1 hxz2 hyw2
      rfl
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, true_and] at hp
      refine ⟨((p.2, p.1), (p.2, p.1)), ?_, rfl⟩
      simp [S, P, hp]
    · intro a ha
      simp only [S, P, Finset.mem_filter] at ha
      dsimp only [f]
      rw [ha.2]
      ring
  -- Term 2a: chain `a.1.2 = a.2.1` (`j < i = m < k`)
  have hE2a : (∑ a ∈ S₃.filter (fun a ↦ a.1.2 = a.2.1), f a) =
      ∑ k : Fin n, ∑ i ∈ Finset.Iio k, ∑ j ∈ Finset.Iio i,
        concomitantConcordanceInd x y j i * concomitantConcordanceInd x y i k := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij
      (fun a _ ↦ (⟨⟨a.2.2, a.2.1⟩, a.1.1⟩ : Σ _ : Σ _ : Fin n, Fin n, Fin n)) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [S₃, S₂, S₁, S, P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and] at ha
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, _⟩, _⟩, _⟩, hmid⟩ := ha
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, true_and]
      exact ⟨h2, hmid ▸ h1⟩
    · intro a₁ ha₁ a₂ ha₂ h
      simp only [S₃, S₂, S₁, S, P, Finset.mem_filter] at ha₁ ha₂
      rcases a₁ with ⟨⟨x₁, y₁⟩, ⟨z₁, w₁⟩⟩
      rcases a₂ with ⟨⟨x₂, y₂⟩, ⟨z₂, w₂⟩⟩
      have hmid1 : y₁ = z₁ := ha₁.2
      have hmid2 : y₂ = z₂ := ha₂.2
      injection h with h1 hx
      injection h1 with hw hz
      subst hw hz hx hmid1 hmid2
      rfl
    · intro t ht
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, true_and] at ht
      rcases ht with ⟨hik, hji⟩
      refine ⟨((t.2, t.1.2), (t.1.2, t.1.1)), ?_, rfl⟩
      simp only [S₃, S₂, S₁, S, P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and]
      exact ⟨⟨⟨⟨⟨hji, hik⟩, fun h ↦ hji.ne (congrArg Prod.fst h)⟩, hji.ne⟩, hik.ne⟩, trivial⟩
    · intro a ha
      simp only [S₃, S₂, S₁, S, P, Finset.mem_filter] at ha
      dsimp only [f]
      rw [ha.2]
  -- Term 2b: chain `a.1.1 = a.2.2` (`m < k = j < i`)
  have hE2b : (∑ a ∈ S₄.filter (fun a ↦ a.1.1 = a.2.2), f a) =
      ∑ k : Fin n, ∑ i ∈ Finset.Iio k, ∑ j ∈ Finset.Iio i,
        concomitantConcordanceInd x y j i * concomitantConcordanceInd x y i k := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij
      (fun a _ ↦ (⟨⟨a.1.2, a.1.1⟩, a.2.1⟩ : Σ _ : Σ _ : Fin n, Fin n, Fin n)) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [S₄, S₃, S₂, S₁, S, P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and] at ha
      obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, _⟩, _⟩, _⟩, _⟩, hmid⟩ := ha
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, true_and]
      exact ⟨h1, hmid.symm ▸ h2⟩
    · intro a₁ ha₁ a₂ ha₂ h
      simp only [S₄, S₃, S₂, S₁, S, P, Finset.mem_filter] at ha₁ ha₂
      rcases a₁ with ⟨⟨x₁, y₁⟩, ⟨z₁, w₁⟩⟩
      rcases a₂ with ⟨⟨x₂, y₂⟩, ⟨z₂, w₂⟩⟩
      have hmid1 : x₁ = w₁ := ha₁.2
      have hmid2 : x₂ = w₂ := ha₂.2
      injection h with h1 hz
      injection h1 with hy hx
      subst hy hx hz hmid1 hmid2
      rfl
    · intro t ht
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, true_and] at ht
      rcases ht with ⟨hik, hji⟩
      have hjk : t.2 < t.1.1 := lt_trans hji hik
      refine ⟨((t.1.2, t.1.1), (t.2, t.1.2)), ?_, rfl⟩
      simp only [S₄, S₃, S₂, S₁, S, P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and]
      exact ⟨⟨⟨⟨⟨⟨hik, hji⟩, fun h ↦ hji.ne (congrArg Prod.fst h).symm⟩,
        hji.ne.symm⟩, hik.ne.symm⟩, hjk.ne.symm⟩, trivial⟩
    · intro a ha
      simp only [S₄, S₃, S₂, S₁, S, P, Finset.mem_filter] at ha
      dsimp only [f]
      rw [ha.2]
      ring
  -- Term 3: shared upper `a.1.2 = a.2.2` and `a.1.1 ≠ a.2.1`
  have hE3 : (∑ a ∈ S₂.filter (fun a ↦ a.1.2 = a.2.2), f a) =
      2 * ∑ i : Fin n, ∑ j ∈ Finset.Iio i, ∑ m ∈ Finset.Iio j,
        concomitantConcordanceInd x y j i * concomitantConcordanceInd x y m i := by
    let U := S₂.filter (fun a ↦ a.1.2 = a.2.2)
    rw [← Finset.sum_filter_add_sum_filter_not U (fun a ↦ a.2.1 < a.1.1) f, two_mul]
    congr 1
    · rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij
        (fun a _ ↦ (⟨⟨a.1.2, a.1.1⟩, a.2.1⟩ : Σ _ : Σ _ : Fin n, Fin n, Fin n))
        ?_ ?_ ?_ ?_
      · intro a ha
        simp only [U, S₂, S₁, S, P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and] at ha
        obtain ⟨⟨⟨⟨⟨h1, _⟩, _⟩, _⟩, _⟩, hlt⟩ := ha
        simp [h1, hlt]
      · intro a₁ ha₁ a₂ ha₂ h
        simp only [U, S₂, S₁, S, P, Finset.mem_filter] at ha₁ ha₂
        rcases a₁ with ⟨⟨x₁, y₁⟩, ⟨z₁, w₁⟩⟩
        rcases a₂ with ⟨⟨x₂, y₂⟩, ⟨z₂, w₂⟩⟩
        have hup1 : y₁ = w₁ := ha₁.1.2
        have hup2 : y₂ = w₂ := ha₂.1.2
        injection h with h1 hz
        injection h1 with hy hx
        subst hy hx hz hup1 hup2
        rfl
      · intro t ht
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, true_and] at ht
        rcases ht with ⟨hji, hmj⟩
        have hmi : t.2 < t.1.1 := lt_trans hmj hji
        refine ⟨((t.1.2, t.1.1), (t.2, t.1.1)), ?_, rfl⟩
        simp only [U, S₂, S₁, S, P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and]
        exact ⟨⟨⟨⟨⟨hji, hmi⟩, fun h ↦ hmj.ne (congrArg Prod.fst h).symm⟩,
          hmj.ne.symm⟩, trivial⟩, hmj⟩
      · intro a ha
        simp only [U, S₂, S₁, S, P, Finset.mem_filter] at ha
        dsimp only [f]
        rw [ha.1.2]
    · rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij
        (fun a _ ↦ (⟨⟨a.1.2, a.2.1⟩, a.1.1⟩ : Σ _ : Σ _ : Fin n, Fin n, Fin n))
        ?_ ?_ ?_ ?_
      · intro a ha
        simp only [U, S₂, S₁, S, P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and] at ha
        obtain ⟨⟨⟨⟨⟨_, h2⟩, _⟩, hne⟩, hup⟩, hnlt⟩ := ha
        have hlt : a.1.1 < a.2.1 := lt_of_le_of_ne (not_lt.mp hnlt) hne
        simp [hup, h2, hlt]
      · intro a₁ ha₁ a₂ ha₂ h
        simp only [U, S₂, S₁, S, P, Finset.mem_filter] at ha₁ ha₂
        rcases a₁ with ⟨⟨x₁, y₁⟩, ⟨z₁, w₁⟩⟩
        rcases a₂ with ⟨⟨x₂, y₂⟩, ⟨z₂, w₂⟩⟩
        have hup1 : y₁ = w₁ := ha₁.1.2
        have hup2 : y₂ = w₂ := ha₂.1.2
        injection h with h1 hx
        injection h1 with hy hz
        subst hy hz hx hup1 hup2
        rfl
      · intro t ht
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, true_and] at ht
        rcases ht with ⟨hji, hmj⟩
        have hmi : t.2 < t.1.1 := lt_trans hmj hji
        refine ⟨((t.2, t.1.1), (t.1.2, t.1.1)), ?_, rfl⟩
        simp only [U, S₂, S₁, S, P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and]
        exact ⟨⟨⟨⟨⟨hmi, hji⟩, fun h ↦ hmj.ne (congrArg Prod.fst h)⟩, hmj.ne⟩, trivial⟩,
          not_lt.mpr hmj.le⟩
      · intro a ha
        simp only [U, S₂, S₁, S, P, Finset.mem_filter] at ha
        dsimp only [f]
        rw [ha.1.2]
        ring
  -- Term 4: shared lower `a.1.1 = a.2.1` and `a.1.2 ≠ a.2.2`
  have hE4 : (∑ a ∈ S₁.filter (fun a ↦ a.1.1 = a.2.1), f a) =
      2 * ∑ i : Fin n, ∑ k ∈ Finset.Iio i, ∑ j ∈ Finset.Iio k,
        concomitantConcordanceInd x y j i * concomitantConcordanceInd x y j k := by
    let L := S₁.filter (fun a ↦ a.1.1 = a.2.1)
    rw [← Finset.sum_filter_add_sum_filter_not L (fun a ↦ a.2.2 < a.1.2) f, two_mul]
    congr 1
    · rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij
        (fun a _ ↦ (⟨⟨a.1.2, a.2.2⟩, a.1.1⟩ : Σ _ : Σ _ : Fin n, Fin n, Fin n))
        ?_ ?_ ?_ ?_
      · intro a ha
        simp only [L, S₁, S, P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and] at ha
        obtain ⟨⟨⟨⟨_, h2⟩, _⟩, hlo⟩, hlt⟩ := ha
        simp [hlo, h2, hlt]
      · intro a₁ ha₁ a₂ ha₂ h
        simp only [L, S₁, S, P, Finset.mem_filter] at ha₁ ha₂
        rcases a₁ with ⟨⟨x₁, y₁⟩, ⟨z₁, w₁⟩⟩
        rcases a₂ with ⟨⟨x₂, y₂⟩, ⟨z₂, w₂⟩⟩
        have hlo1 : x₁ = z₁ := ha₁.1.2
        have hlo2 : x₂ = z₂ := ha₂.1.2
        injection h with h1 hx
        injection h1 with hy hw
        subst hy hw hx hlo1 hlo2
        rfl
      · intro t ht
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, true_and] at ht
        rcases ht with ⟨hki, hjk⟩
        have hji : t.2 < t.1.1 := lt_trans hjk hki
        refine ⟨((t.2, t.1.1), (t.2, t.1.2)), ?_, rfl⟩
        simp only [L, S₁, S, P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and]
        exact ⟨⟨⟨⟨hji, hjk⟩, fun h ↦ hki.ne (congrArg Prod.snd h).symm⟩, trivial⟩, hki⟩
      · intro a ha
        simp only [L, S₁, S, P, Finset.mem_filter] at ha
        dsimp only [f]
        rw [ha.1.2]
    · rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij
        (fun a _ ↦ (⟨⟨a.2.2, a.1.2⟩, a.1.1⟩ : Σ _ : Σ _ : Fin n, Fin n, Fin n))
        ?_ ?_ ?_ ?_
      · intro a ha
        simp only [L, S₁, S, P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and] at ha
        obtain ⟨⟨⟨⟨h1, _⟩, hne⟩, hlo⟩, hnlt⟩ := ha
        have hne2 : a.1.2 ≠ a.2.2 := fun h ↦ hne (Prod.ext hlo h)
        have hlt : a.1.2 < a.2.2 := lt_of_le_of_ne (not_lt.mp hnlt) hne2
        simp [h1, hlt]
      · intro a₁ ha₁ a₂ ha₂ h
        simp only [L, S₁, S, P, Finset.mem_filter] at ha₁ ha₂
        rcases a₁ with ⟨⟨x₁, y₁⟩, ⟨z₁, w₁⟩⟩
        rcases a₂ with ⟨⟨x₂, y₂⟩, ⟨z₂, w₂⟩⟩
        have hlo1 : x₁ = z₁ := ha₁.1.2
        have hlo2 : x₂ = z₂ := ha₂.1.2
        injection h with h1 hx
        injection h1 with hw hy
        subst hw hy hx hlo1 hlo2
        rfl
      · intro t ht
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, true_and] at ht
        rcases ht with ⟨hki, hjk⟩
        have hji : t.2 < t.1.1 := lt_trans hjk hki
        refine ⟨((t.2, t.1.2), (t.2, t.1.1)), ?_, rfl⟩
        simp only [L, S₁, S, P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and]
        exact ⟨⟨⟨⟨hjk, hji⟩, fun h ↦ hki.ne (congrArg Prod.snd h)⟩, trivial⟩,
          not_lt.mpr hki.le⟩
      · intro a ha
        simp only [L, S₁, S, P, Finset.mem_filter] at ha
        dsimp only [f]
        rw [ha.1.2]
        ring
  -- Term 5: all four indices distinct
  have hE5 : (∑ a ∈ S₅, f a) =
      ∑ p ∈ P, ∑ q ∈ P.filter (fun q ↦
        q.1 ≠ p.1 ∧ q.1 ≠ p.2 ∧ q.2 ≠ p.1 ∧ q.2 ≠ p.2), f (p, q) := by
    have hS5 : S₅ = (P ×ˢ P).filter (fun a ↦
        a.1.1 ≠ a.2.1 ∧ a.1.2 ≠ a.2.2 ∧ a.1.2 ≠ a.2.1 ∧ a.1.1 ≠ a.2.2) := by
      ext a
      simp only [S₅, S₄, S₃, S₂, S₁, S, P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and]
      constructor
      · intro h
        exact ⟨h.1.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
      · rintro ⟨hpq, h11, h22, h21, h12⟩
        exact ⟨⟨⟨⟨⟨hpq, fun h ↦ h11 (congrArg Prod.fst h)⟩, h11⟩, h22⟩, h21⟩, h12⟩
    rw [hS5, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_filter]
    congr 1
    ext q
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hq, r11, r22, r21, r12⟩
      exact ⟨hq, r11.symm, r21.symm, r12.symm, r22.symm⟩
    · rintro ⟨hq, h11, h12, h21, h22⟩
      exact ⟨hq, h11.symm, h22.symm, h12.symm, h21.symm⟩
  dsimp only [P, f] at hE5
  simp only [Finset.filter_filter] at hE5
  rw [hsplit1, hsplit2, hsplit3, hsplit4, hsplit5, hE1, hE2a, hE2b, hE3, hE4, hE5]
  linarith

private lemma measurable_prod_concomitantConcordanceInd {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {X Y : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (a b c d : Fin n) :
    Measurable fun ω ↦
      concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) a b *
        concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) c d := by
  have hm1 : Measurable fun ω ↦
      concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) a b :=
    (measurable_concomitantConcordanceInd a b).comp
      ((Measurable.of_eval hX).prodMk (Measurable.of_eval hY))
  have hm2 : Measurable fun ω ↦
      concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) c d :=
    (measurable_concomitantConcordanceInd c d).comp
      ((Measurable.of_eval hX).prodMk (Measurable.of_eval hY))
  exact hm1.mul hm2

private lemma integrable_prod_concomitantConcordanceInd {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} {X Y : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (a b c d : Fin n) :
    Integrable (fun ω ↦
      concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) a b *
        concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) c d) μ := by
  refine Integrable.of_bound
    (measurable_prod_concomitantConcordanceInd hX hY a b c d).aestronglyMeasurable
    1 (ae_of_all _ fun ω ↦ ?_)
  have h1 := concomitantConcordanceInd_nonneg (fun r ↦ X r ω) (fun r ↦ Y r ω) a b
  have h2 := concomitantConcordanceInd_le_one (fun r ↦ X r ω) (fun r ↦ Y r ω) a b
  have h3 := concomitantConcordanceInd_nonneg (fun r ↦ X r ω) (fun r ↦ Y r ω) c d
  have h4 := concomitantConcordanceInd_le_one (fun r ↦ X r ω) (fun r ↦ Y r ω) c d
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 h3)]
  nlinarith

/-- **Five-term second-moment decomposition** (`Kendall_non-Identically_Distributed.tex`,
line 262): `E[S_n^2] = E_1 + E_2 + E_3 + E_4 + E_5`. -/
theorem integral_concomitantConcordanceSum_sq_eq_five_terms {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} {X Y : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) :
    (∫ ω, concomitantConcordanceSum X Y ω ^ 2 ∂μ) =
      (∫ ω, ∑ i : Fin n, ∑ j ∈ Finset.Iio i,
        concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) j i ^ 2 ∂μ) +
      2 * (∫ ω, ∑ k : Fin n, ∑ i ∈ Finset.Iio k, ∑ j ∈ Finset.Iio i,
        concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) j i *
          concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) i k ∂μ) +
      2 * (∫ ω, ∑ i : Fin n, ∑ j ∈ Finset.Iio i, ∑ m ∈ Finset.Iio j,
        concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) j i *
          concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) m i ∂μ) +
      2 * (∫ ω, ∑ i : Fin n, ∑ k ∈ Finset.Iio i, ∑ j ∈ Finset.Iio k,
        concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) j i *
          concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) j k ∂μ) +
      (∫ ω, ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        ∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin n ↦
          q.1 < q.2 ∧ q.1 ≠ p.1 ∧ q.1 ≠ p.2 ∧ q.2 ≠ p.1 ∧ q.2 ≠ p.2),
        concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) p.1 p.2 *
          concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) q.1 q.2 ∂μ) := by
  let f1 : Ω → ℝ := fun ω ↦ ∑ i : Fin n, ∑ j ∈ Finset.Iio i,
    concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) j i ^ 2
  let f2 : Ω → ℝ := fun ω ↦ ∑ k : Fin n, ∑ i ∈ Finset.Iio k, ∑ j ∈ Finset.Iio i,
    concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) j i *
      concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) i k
  let f3 : Ω → ℝ := fun ω ↦ ∑ i : Fin n, ∑ j ∈ Finset.Iio i, ∑ m ∈ Finset.Iio j,
    concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) j i *
      concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) m i
  let f4 : Ω → ℝ := fun ω ↦ ∑ i : Fin n, ∑ k ∈ Finset.Iio i, ∑ j ∈ Finset.Iio k,
    concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) j i *
      concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) j k
  let f5 : Ω → ℝ := fun ω ↦
    ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
      ∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin n ↦
        q.1 < q.2 ∧ q.1 ≠ p.1 ∧ q.1 ≠ p.2 ∧ q.2 ≠ p.1 ∧ q.2 ≠ p.2),
      concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) p.1 p.2 *
        concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) q.1 q.2
  have hint1 : Integrable f1 μ := by
    refine integrable_finset_sum_fun Finset.univ fun i _ ↦
      integrable_finset_sum_fun (Finset.Iio i) fun j _ ↦ ?_
    simpa only [sq] using integrable_prod_concomitantConcordanceInd μ hX hY j i j i
  have hint2 : Integrable f2 μ :=
    integrable_finset_sum_fun Finset.univ fun k _ ↦
      integrable_finset_sum_fun (Finset.Iio k) fun i _ ↦
        integrable_finset_sum_fun (Finset.Iio i) fun j _ ↦
          integrable_prod_concomitantConcordanceInd μ hX hY j i i k
  have hint3 : Integrable f3 μ :=
    integrable_finset_sum_fun Finset.univ fun i _ ↦
      integrable_finset_sum_fun (Finset.Iio i) fun j _ ↦
        integrable_finset_sum_fun (Finset.Iio j) fun m _ ↦
          integrable_prod_concomitantConcordanceInd μ hX hY j i m i
  have hint4 : Integrable f4 μ :=
    integrable_finset_sum_fun Finset.univ fun i _ ↦
      integrable_finset_sum_fun (Finset.Iio i) fun k _ ↦
        integrable_finset_sum_fun (Finset.Iio k) fun j _ ↦
          integrable_prod_concomitantConcordanceInd μ hX hY j i j k
  have hint5 : Integrable f5 μ :=
    integrable_finset_sum_fun _ fun p _ ↦ integrable_finset_sum_fun _ fun q _ ↦
      integrable_prod_concomitantConcordanceInd μ hX hY p.1 p.2 q.1 q.2
  have hpoint' : ∀ ω, concomitantConcordanceSum X Y ω ^ 2 =
      f1 ω + (2 * f2 ω + (2 * f3 ω + (2 * f4 ω + f5 ω))) := by
    intro ω
    rw [concomitantConcordanceSum_def,
      concomitantConcordanceSum_sq_eq_five_terms (fun r ↦ X r ω) (fun r ↦ Y r ω)]
    ring
  simp_rw [hpoint']
  rw [integral_add (f := f1) (g := fun ω ↦ 2 * f2 ω + (2 * f3 ω + (2 * f4 ω + f5 ω))) hint1
        ((hint2.const_mul 2).add ((hint3.const_mul 2).add ((hint4.const_mul 2).add hint5))),
    integral_add (f := fun ω ↦ 2 * f2 ω) (g := fun ω ↦ 2 * f3 ω + (2 * f4 ω + f5 ω))
        (hint2.const_mul 2) ((hint3.const_mul 2).add ((hint4.const_mul 2).add hint5)),
    integral_add (f := fun ω ↦ 2 * f3 ω) (g := fun ω ↦ 2 * f4 ω + f5 ω)
        (hint3.const_mul 2) ((hint4.const_mul 2).add hint5),
    integral_add (f := fun ω ↦ 2 * f4 ω) (g := f5)
        (hint4.const_mul 2) hint5,
    integral_const_mul, integral_const_mul, integral_const_mul]
  ring

/-! ### 4. Bounds for `E_1`, `E_2`, `E_3`, `E_4` -/

private lemma six_mul_triple_Iio_nat (n : ℕ) :
    6 * ∑ i : Fin n, ∑ j ∈ Finset.Iio i, ∑ _m ∈ Finset.Iio j, (1 : ℕ) =
      n * (n - 1) * (n - 2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hlast :
        (∑ j ∈ Finset.Iio (Fin.last n), ∑ _m ∈ Finset.Iio j, (1 : ℕ)) =
          ∑ j : Fin n, (j : ℕ) := by
      refine Finset.sum_bij
        (fun (j : Fin (n + 1)) hj ↦ (⟨(j : ℕ), Fin.lt_def.mp (Finset.mem_Iio.mp hj)⟩ : Fin n))
        ?_ ?_ ?_ ?_
      · intro _ _
        exact Finset.mem_univ _
      · intro j₁ _ j₂ _ h
        exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
      · intro b _
        refine ⟨Fin.castSucc b, Finset.mem_Iio.mpr (Fin.castSucc_lt_last b), ?_⟩
        ext
        simp
      · intro j _
        simp [Fin.card_Iio]
    have hprev :
        (∑ i : Fin n, ∑ j ∈ Finset.Iio i.castSucc, ∑ _m ∈ Finset.Iio j, (1 : ℕ)) =
          ∑ i : Fin n, ∑ j ∈ Finset.Iio i, ∑ _m ∈ Finset.Iio j, (1 : ℕ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_bij
        (fun (j : Fin (n + 1)) hj ↦
          (⟨(j : ℕ), lt_trans (Fin.lt_def.mp (Finset.mem_Iio.mp hj)) i.isLt⟩ : Fin n))
        ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_Iio, Fin.lt_def] at hj ⊢
        exact hj
      · intro j₁ _ j₂ _ h
        exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
      · intro b hb
        simp only [Finset.mem_Iio, Fin.lt_def] at hb
        refine ⟨Fin.castSucc b, Finset.mem_Iio.mpr (Fin.mk_lt_mk.mpr hb), ?_⟩
        ext
        simp
      · intro j _
        simp [Fin.card_Iio]
    rw [hprev, hlast, mul_add, ih]
    have htri : 2 * ∑ j : Fin n, (j : ℕ) = n * (n - 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ k), mul_comm 2, Finset.sum_range_id_mul_two]
    cases n with
    | zero => rfl
    | succ m =>
      simp only [Nat.add_sub_cancel] at htri ⊢
      have h3 : 6 * ∑ j : Fin (m + 1), (j : ℕ) = 3 * ((m + 1) * m) := by omega
      rw [h3]
      cases m with
      | zero => rfl
      | succ k =>
        have hk : k + 1 + 1 - 2 = k := by omega
        have hk2 : k + 1 + 1 + 1 - 2 = k + 1 := by omega
        rw [hk, hk2]
        ring

private lemma triple_Iio_real_eq {n : ℕ} (hn : 2 ≤ n) :
    (∑ i : Fin n, ∑ j ∈ Finset.Iio i, ∑ _m ∈ Finset.Iio j, (1 : ℝ)) =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 := by
  have hnat := six_mul_triple_Iio_nat n
  have hcast :
      (6 : ℝ) * (∑ i : Fin n, ∑ j ∈ Finset.Iio i, ∑ _m ∈ Finset.Iio j, (1 : ℝ)) =
        ((n * (n - 1) * (n - 2) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hsub1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hsub2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := Nat.cast_sub hn
  push_cast at hcast hsub2
  rw [hsub1, hsub2] at hcast
  linarith

private lemma two_mul_integral_triple_Iio_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 2 ≤ n) {X Y : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (α β γ δ : Fin n → Fin n → Fin n → Fin n) :
    2 * (∫ ω, ∑ i : Fin n, ∑ j ∈ Finset.Iio i, ∑ m ∈ Finset.Iio j,
      concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) (α i j m) (β i j m) *
        concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) (γ i j m) (δ i j m) ∂μ) ≤
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 3 := by
  have hint : Integrable (fun ω ↦ ∑ i : Fin n, ∑ j ∈ Finset.Iio i, ∑ m ∈ Finset.Iio j,
      concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) (α i j m) (β i j m) *
        concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) (γ i j m) (δ i j m)) μ :=
    integrable_finset_sum_fun Finset.univ fun i _ ↦
      integrable_finset_sum_fun (Finset.Iio i) fun j _ ↦
        integrable_finset_sum_fun (Finset.Iio j) fun m _ ↦
          integrable_prod_concomitantConcordanceInd μ hX hY
            (α i j m) (β i j m) (γ i j m) (δ i j m)
  have hpoint : ∀ ω, (∑ i : Fin n, ∑ j ∈ Finset.Iio i, ∑ m ∈ Finset.Iio j,
      concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) (α i j m) (β i j m) *
        concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) (γ i j m) (δ i j m)) ≤
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 := fun ω ↦ by
    calc (∑ i : Fin n, ∑ j ∈ Finset.Iio i, ∑ m ∈ Finset.Iio j,
            concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) (α i j m) (β i j m) *
              concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) (γ i j m) (δ i j m))
        ≤ ∑ i : Fin n, ∑ j ∈ Finset.Iio i, ∑ _m ∈ Finset.Iio j, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun m _ ↦ by
            have h1 := concomitantConcordanceInd_nonneg (fun r ↦ X r ω) (fun r ↦ Y r ω)
              (α i j m) (β i j m)
            have h2 := concomitantConcordanceInd_le_one (fun r ↦ X r ω) (fun r ↦ Y r ω)
              (α i j m) (β i j m)
            have h3 := concomitantConcordanceInd_nonneg (fun r ↦ X r ω) (fun r ↦ Y r ω)
              (γ i j m) (δ i j m)
            have h4 := concomitantConcordanceInd_le_one (fun r ↦ X r ω) (fun r ↦ Y r ω)
              (γ i j m) (δ i j m)
            nlinarith
      _ = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 := triple_Iio_real_eq hn
  have hle : (∫ ω, ∑ i : Fin n, ∑ j ∈ Finset.Iio i, ∑ m ∈ Finset.Iio j,
      concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) (α i j m) (β i j m) *
        concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) (γ i j m) (δ i j m) ∂μ) ≤
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 := by
    calc _ ≤ ∫ _ : Ω, ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6) ∂μ :=
          integral_mono hint (integrable_const _) hpoint
      _ = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 := by simp
  linarith

/-- Diagonal bound `E_1 ≤ n (n - 1) / 2` (`Kendall_non-Identically_Distributed.tex`, line 266). -/
theorem integral_diag_concomitantConcordance_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} {X Y : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) :
    (∫ ω, ∑ i : Fin n, ∑ j ∈ Finset.Iio i,
      concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) j i ^ 2 ∂μ) ≤
      (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have hpoint : ∀ ω, (∑ i : Fin n, ∑ j ∈ Finset.Iio i,
      concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) j i ^ 2) ≤
      (n : ℝ) * ((n : ℝ) - 1) / 2 := fun ω ↦ by
    simp_rw [concomitantConcordanceInd_sq]
    exact concomitantConcordanceSum_le X Y ω
  have hint : Integrable (fun ω ↦ ∑ i : Fin n, ∑ j ∈ Finset.Iio i,
      concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) j i ^ 2) μ := by
    refine integrable_finset_sum_fun Finset.univ fun i _ ↦
      integrable_finset_sum_fun (Finset.Iio i) fun j _ ↦ ?_
    simpa only [sq] using integrable_prod_concomitantConcordanceInd μ hX hY j i j i
  calc (∫ ω, ∑ i : Fin n, ∑ j ∈ Finset.Iio i,
          concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) j i ^ 2 ∂μ)
      ≤ ∫ _ : Ω, ((n : ℝ) * ((n : ℝ) - 1) / 2) ∂μ :=
        integral_mono hint (integrable_const _) hpoint
    _ = (n : ℝ) * ((n : ℝ) - 1) / 2 := by simp

/-- Chained-index bound `E_2 ≤ n (n - 1) (n - 2) / 3`
(`Kendall_non-Identically_Distributed.tex`, line 269). -/
theorem two_mul_integral_chain_concomitantConcordance_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (hn : 2 ≤ n) {X Y : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) :
    2 * (∫ ω, ∑ k : Fin n, ∑ i ∈ Finset.Iio k, ∑ j ∈ Finset.Iio i,
      concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) j i *
        concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) i k ∂μ) ≤
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 3 :=
  two_mul_integral_triple_Iio_le μ hn hX hY
    (fun _ _ j ↦ j) (fun _ i _ ↦ i) (fun _ i _ ↦ i) (fun k _ _ ↦ k)

/-- Shared-upper-index bound `E_3 ≤ n (n - 1) (n - 2) / 3`
(`Kendall_non-Identically_Distributed.tex`, line 274). -/
theorem two_mul_integral_sharedUpper_concomitantConcordance_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (hn : 2 ≤ n) {X Y : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) :
    2 * (∫ ω, ∑ i : Fin n, ∑ j ∈ Finset.Iio i, ∑ m ∈ Finset.Iio j,
      concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) j i *
        concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) m i ∂μ) ≤
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 3 :=
  two_mul_integral_triple_Iio_le μ hn hX hY
    (fun _ j _ ↦ j) (fun i _ _ ↦ i) (fun _ _ m ↦ m) (fun i _ _ ↦ i)

/-- Shared-lower-index bound `E_4 ≤ n (n - 1) (n - 2) / 3`
(`Kendall_non-Identically_Distributed.tex`, line 278). -/
theorem two_mul_integral_sharedLower_concomitantConcordance_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (hn : 2 ≤ n) {X Y : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) :
    2 * (∫ ω, ∑ i : Fin n, ∑ k ∈ Finset.Iio i, ∑ j ∈ Finset.Iio k,
      concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) j i *
        concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) j k ∂μ) ≤
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 3 :=
  two_mul_integral_triple_Iio_le μ hn hX hY
    (fun _ _ j ↦ j) (fun i _ _ ↦ i) (fun _ _ j ↦ j) (fun _ k _ ↦ k)

/-! ### 5. Four-Distinct-Index Sum `E_5` and Cancellation Bound -/

private lemma disjointPairs_concomitantConcordance_eq_of_injective {n : ℕ} {x y : Fin n → ℝ}
    (hx : Function.Injective x) :
    (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
      ∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin n ↦
        q.1 < q.2 ∧ q.1 ≠ p.1 ∧ q.1 ≠ p.2 ∧ q.2 ≠ p.1 ∧ q.2 ≠ p.2),
      concomitantConcordanceInd x y p.1 p.2 * concomitantConcordanceInd x y q.1 q.2) =
    ∑ a ∈ Finset.univ.filter (fun a : (Fin n × Fin n) × (Fin n × Fin n) ↦
        a.1.1 ≠ a.1.2 ∧ a.2.1 ≠ a.2.2 ∧
        a.1.1 ≠ a.2.1 ∧ a.1.1 ≠ a.2.2 ∧ a.1.2 ≠ a.2.1 ∧ a.1.2 ≠ a.2.2),
      (if x a.1.1 ≤ x a.1.2 ∧ y a.1.1 ≤ y a.1.2 then (1 : ℝ) else 0) *
        (if x a.2.1 ≤ x a.2.2 ∧ y a.2.1 ≤ y a.2.2 then (1 : ℝ) else 0) := by
  let σ := Tuple.sort x
  let D := Finset.univ.filter (fun a : (Fin n × Fin n) × (Fin n × Fin n) ↦
    a.1.1 ≠ a.1.2 ∧ a.2.1 ≠ a.2.2 ∧
    a.1.1 ≠ a.2.1 ∧ a.1.1 ≠ a.2.2 ∧ a.1.2 ≠ a.2.1 ∧ a.1.2 ≠ a.2.2)
  have hperm :
      (∑ a ∈ D,
        (if x a.1.1 ≤ x a.1.2 ∧ y a.1.1 ≤ y a.1.2 then (1 : ℝ) else 0) *
          (if x a.2.1 ≤ x a.2.2 ∧ y a.2.1 ≤ y a.2.2 then (1 : ℝ) else 0)) =
      ∑ a ∈ D,
        (if x (σ a.1.1) ≤ x (σ a.1.2) ∧ y (σ a.1.1) ≤ y (σ a.1.2) then (1 : ℝ) else 0) *
          (if x (σ a.2.1) ≤ x (σ a.2.2) ∧ y (σ a.2.1) ≤ y (σ a.2.2) then (1 : ℝ) else 0) := by
    refine Finset.sum_bij
      (fun a _ ↦ ((σ.symm a.1.1, σ.symm a.1.2), (σ.symm a.2.1, σ.symm a.2.2))) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rcases ha with ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨σ.symm.injective.ne h1, σ.symm.injective.ne h2, σ.symm.injective.ne h3,
        σ.symm.injective.ne h4, σ.symm.injective.ne h5, σ.symm.injective.ne h6⟩
    · intro a₁ _ a₂ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨h11, h12⟩, ⟨h21, h22⟩⟩ := h
      exact Prod.ext (Prod.ext (σ.symm.injective h11) (σ.symm.injective h12))
        (Prod.ext (σ.symm.injective h21) (σ.symm.injective h22))
    · intro b hb
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      rcases hb with ⟨h1, h2, h3, h4, h5, h6⟩
      refine ⟨((σ b.1.1, σ b.1.2), (σ b.2.1, σ b.2.2)), ?_, ?_⟩
      · simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨σ.injective.ne h1, σ.injective.ne h2, σ.injective.ne h3,
          σ.injective.ne h4, σ.injective.ne h5, σ.injective.ne h6⟩
      · ext <;> simp
    · intro a _
      simp
  rw [hperm]
  have hterm :
      (∑ a ∈ D,
        (if x (σ a.1.1) ≤ x (σ a.1.2) ∧ y (σ a.1.1) ≤ y (σ a.1.2) then (1 : ℝ) else 0) *
          (if x (σ a.2.1) ≤ x (σ a.2.2) ∧ y (σ a.2.1) ≤ y (σ a.2.2) then (1 : ℝ) else 0)) =
      ∑ a ∈ D,
        if a.1.1 < a.1.2 ∧ a.2.1 < a.2.2 then
          concomitantConcordanceInd x y a.1.1 a.1.2 * concomitantConcordanceInd x y a.2.1 a.2.2
        else 0 := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    dsimp only [σ]
    rw [ite_sort_eq_concomitantConcordanceInd_of_injective hx ha.1,
      ite_sort_eq_concomitantConcordanceInd_of_injective hx ha.2.1]
    by_cases h1 : a.1.1 < a.1.2 <;> by_cases h2 : a.2.1 < a.2.2 <;> simp [h1, h2]
  rw [hterm, ← Finset.sum_filter]
  have hD : D.filter (fun a ↦ a.1.1 < a.1.2 ∧ a.2.1 < a.2.2) =
      Finset.univ.filter (fun a : (Fin n × Fin n) × (Fin n × Fin n) ↦
        a.1.1 < a.1.2 ∧ a.2.1 < a.2.2 ∧
        a.2.1 ≠ a.1.1 ∧ a.2.1 ≠ a.1.2 ∧ a.2.2 ≠ a.1.1 ∧ a.2.2 ≠ a.1.2) := by
    ext a
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, _, h3, h4, h5, h6⟩, hlt1, hlt2⟩
      exact ⟨hlt1, hlt2, h3.symm, h5.symm, h4.symm, h6.symm⟩
    · rintro ⟨hlt1, hlt2, h3, h4, h5, h6⟩
      exact ⟨⟨hlt1.ne, hlt2.ne, h3.symm, h5.symm, h4.symm, h6.symm⟩, hlt1, hlt2⟩
  rw [hD, Finset.sum_filter (s := (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n)))),
    Fintype.sum_prod_type (γ := ℝ)]
  rw [Finset.sum_filter (s := (Finset.univ : Finset (Fin n × Fin n)))]
  refine Finset.sum_congr (M := ℝ) rfl fun (p : Fin n × Fin n) _ ↦ ?_
  by_cases hp : p.1 < p.2
  · simp only [hp, ↓reduceIte, true_and]
    rw [Finset.sum_filter (s := (Finset.univ : Finset (Fin n × Fin n)))]
  · simp [hp]

private lemma integral_mul_ite_eq_mul_crossConcordanceProb {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {n : ℕ} {X Y : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ)
    {t l w s : Fin n} (htw : t ≠ w) (hts : t ≠ s) (hlw : l ≠ w) (hls : l ≠ s) :
    (∫ ω, (if X t ω ≤ X l ω ∧ Y t ω ≤ Y l ω then (1 : ℝ) else 0) *
      (if X w ω ≤ X s ω ∧ Y w ω ≤ Y s ω then (1 : ℝ) else 0) ∂μ) =
      crossConcordanceProb μ X Y t l * crossConcordanceProb μ X Y w s := by
  have hXY : ∀ i, Measurable fun ω ↦ (X i ω, Y i ω) := fun i ↦ (hX i).prodMk (hY i)
  have hpair_indep :
      IndepFun (fun ω ↦ ((X t ω, Y t ω), (X l ω, Y l ω)))
        (fun ω ↦ ((X w ω, Y w ω), (X s ω, Y s ω))) μ :=
    hindep.indepFun_prodMk_prodMk hXY t l w s htw hts hlw hls
  let φ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p ↦
    if p.1.1 ≤ p.2.1 ∧ p.1.2 ≤ p.2.2 then 1 else 0
  have hφ : Measurable φ := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_le (measurable_fst.comp measurable_fst)
      (measurable_fst.comp measurable_snd)).inter
      (measurableSet_le (measurable_snd.comp measurable_fst)
        (measurable_snd.comp measurable_snd))
  have hind_funs :
      IndepFun (fun ω ↦ if X t ω ≤ X l ω ∧ Y t ω ≤ Y l ω then (1 : ℝ) else 0)
        (fun ω ↦ if X w ω ≤ X s ω ∧ Y w ω ≤ Y s ω then (1 : ℝ) else 0) μ :=
    hpair_indep.comp hφ hφ
  have hm1 : AEStronglyMeasurable
      (fun ω ↦ if X t ω ≤ X l ω ∧ Y t ω ≤ Y l ω then (1 : ℝ) else 0) μ :=
    (Measurable.ite (measurableSet_le_and_le hX hY t l)
      measurable_const measurable_const).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable
      (fun ω ↦ if X w ω ≤ X s ω ∧ Y w ω ≤ Y s ω then (1 : ℝ) else 0) μ :=
    (Measurable.ite (measurableSet_le_and_le hX hY w s)
      measurable_const measurable_const).aestronglyMeasurable
  have hmul := hind_funs.integral_mul_eq_mul_integral hm1 hm2
  simp only [Pi.mul_apply] at hmul
  rw [hmul, integral_ite_le_and_le_eq_crossConcordanceProb μ hX hY t l,
    integral_ite_le_and_le_eq_crossConcordanceProb μ hX hY w s]

/-- **Exact formula for `E_5`** (`Kendall_non-Identically_Distributed.tex`, line 300):
`E_5 = ∑_{t, l, w, s distinct} p_{tl} p_{ws}`. -/
theorem integral_disjointPairs_concomitantConcordance_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} {X Y : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ)
    (hatom : ∀ i, NullSingletonClass (μ.map (X i))) :
    (∫ ω, ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
      ∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin n ↦
        q.1 < q.2 ∧ q.1 ≠ p.1 ∧ q.1 ≠ p.2 ∧ q.2 ≠ p.1 ∧ q.2 ≠ p.2),
      concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) p.1 p.2 *
        concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) q.1 q.2 ∂μ) =
    ∑ a ∈ Finset.univ.filter (fun a : (Fin n × Fin n) × (Fin n × Fin n) ↦
        a.1.1 ≠ a.1.2 ∧ a.2.1 ≠ a.2.2 ∧
        a.1.1 ≠ a.2.1 ∧ a.1.1 ≠ a.2.2 ∧ a.1.2 ≠ a.2.1 ∧ a.1.2 ≠ a.2.2),
      crossConcordanceProb μ X Y a.1.1 a.1.2 * crossConcordanceProb μ X Y a.2.1 a.2.2 := by
  have hindepX : iIndepFun X μ :=
    hindep.comp (fun _ p ↦ p.1) (fun _ ↦ measurable_fst)
  have hae : ∀ᵐ ω ∂μ,
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        ∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin n ↦
          q.1 < q.2 ∧ q.1 ≠ p.1 ∧ q.1 ≠ p.2 ∧ q.2 ≠ p.1 ∧ q.2 ≠ p.2),
        concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) p.1 p.2 *
          concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) q.1 q.2) =
      ∑ a ∈ Finset.univ.filter (fun a : (Fin n × Fin n) × (Fin n × Fin n) ↦
          a.1.1 ≠ a.1.2 ∧ a.2.1 ≠ a.2.2 ∧
          a.1.1 ≠ a.2.1 ∧ a.1.1 ≠ a.2.2 ∧ a.1.2 ≠ a.2.1 ∧ a.1.2 ≠ a.2.2),
        (if X a.1.1 ω ≤ X a.1.2 ω ∧ Y a.1.1 ω ≤ Y a.1.2 ω then (1 : ℝ) else 0) *
          (if X a.2.1 ω ≤ X a.2.2 ω ∧ Y a.2.1 ω ≤ Y a.2.2 ω then (1 : ℝ) else 0) := by
    filter_upwards [ae_injective_of_iIndepFun_nullSingletonClass μ hX hindepX hatom] with ω hω
    exact disjointPairs_concomitantConcordance_eq_of_injective hω
  rw [integral_congr_ae hae]
  have hint : ∀ a ∈ Finset.univ.filter (fun a : (Fin n × Fin n) × (Fin n × Fin n) ↦
      a.1.1 ≠ a.1.2 ∧ a.2.1 ≠ a.2.2 ∧
      a.1.1 ≠ a.2.1 ∧ a.1.1 ≠ a.2.2 ∧ a.1.2 ≠ a.2.1 ∧ a.1.2 ≠ a.2.2),
      Integrable (fun ω ↦
        (if X a.1.1 ω ≤ X a.1.2 ω ∧ Y a.1.1 ω ≤ Y a.1.2 ω then (1 : ℝ) else 0) *
          (if X a.2.1 ω ≤ X a.2.2 ω ∧ Y a.2.1 ω ≤ Y a.2.2 ω then (1 : ℝ) else 0)) μ := by
    intro a _
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun ω ↦ ?_)
    · exact ((Measurable.ite (measurableSet_le_and_le hX hY a.1.1 a.1.2)
        measurable_const measurable_const).mul
        (Measurable.ite (measurableSet_le_and_le hX hY a.2.1 a.2.2)
          measurable_const measurable_const)).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      split_ifs <;> norm_num
  rw [integral_finset_sum_fun _ hint]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
  rcases ha with ⟨_, _, h3, h4, h5, h6⟩
  exact integral_mul_ite_eq_mul_crossConcordanceProb μ hX hY hindep h3 h4 h5 h6

/-- **Upper bound for `E_5`** (`Kendall_non-Identically_Distributed.tex`, line 305):
`E_5 ≤ (∑_{k} ∑_{m ≠ k} p_{mk})^2`. -/
theorem integral_disjointPairs_concomitantConcordance_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} {X Y : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ)
    (hatom : ∀ i, NullSingletonClass (μ.map (X i))) :
    (∫ ω, ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
      ∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin n ↦
        q.1 < q.2 ∧ q.1 ≠ p.1 ∧ q.1 ≠ p.2 ∧ q.2 ≠ p.1 ∧ q.2 ≠ p.2),
      concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) p.1 p.2 *
        concomitantConcordanceInd (fun r ↦ X r ω) (fun r ↦ Y r ω) q.1 q.2 ∂μ) ≤
    (∑ k : Fin n, ∑ m ∈ Finset.univ.erase k, crossConcordanceProb μ X Y m k) ^ 2 := by
  rw [integral_disjointPairs_concomitantConcordance_eq μ hX hY hindep hatom]
  have hsq :
      (∑ k : Fin n, ∑ m ∈ Finset.univ.erase k, crossConcordanceProb μ X Y m k) ^ 2 =
      ∑ a ∈ Finset.univ.filter (fun a : (Fin n × Fin n) × (Fin n × Fin n) ↦
          a.1.1 ≠ a.1.2 ∧ a.2.1 ≠ a.2.2),
        crossConcordanceProb μ X Y a.1.1 a.1.2 * crossConcordanceProb μ X Y a.2.1 a.2.2 := by
    have hsingle :
        (∑ k : Fin n, ∑ m ∈ Finset.univ.erase k, crossConcordanceProb μ X Y m k) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
          crossConcordanceProb μ X Y p.1 p.2 := by
      rw [Finset.sum_filter, Fintype.sum_prod_type (γ := ℝ), Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_filter (s := Finset.univ)]
      congr 1
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase]
    rw [hsingle, sq, Finset.sum_mul_sum,
      Finset.sum_filter (s := (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n)))),
      Fintype.sum_prod_type (γ := ℝ)]
    rw [Finset.sum_filter (s := (Finset.univ : Finset (Fin n × Fin n)))]
    refine Finset.sum_congr (M := ℝ) rfl fun (a₁ : Fin n × Fin n) _ ↦ ?_
    by_cases h1 : a₁.1 ≠ a₁.2
    · simp only [ne_eq] at h1
      simp only [ne_eq, h1, not_false_eq_true, ↓reduceIte, true_and]
      rw [Finset.sum_filter (s := (Finset.univ : Finset (Fin n × Fin n)))]
    · simp [h1]
  rw [hsq]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter] at ha ⊢
    exact ⟨ha.1, ⟨ha.2.1, ha.2.2.1⟩⟩
  · intro a _ _
    exact mul_nonneg (crossConcordanceProb_nonneg μ X Y a.1.1 a.1.2)
      (crossConcordanceProb_nonneg μ X Y a.2.1 a.2.2)

/-! ### 6. Variance Bound and Convergence in Probability (Theorem 2.3) -/

/-- **Variance bound** (`Kendall_non-Identically_Distributed.tex`, line 309):
for `2 ≤ n` and independent bivariate observations with atom-free `X`-marginals,
`Var(\tilde{τ}_n) ≤ 8 n (2 n - 3) / (n - 1)^3`. -/
theorem variance_rankKendallTauRV_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 2 ≤ n) {X Y : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ)
    (hatom : ∀ i, NullSingletonClass (μ.map (X i))) :
    ProbabilityTheory.variance (rankKendallTauRV X Y) μ ≤
      8 * (n : ℝ) * (2 * (n : ℝ) - 3) / (((n : ℝ) - 1) ^ 3) := by
  have heq21 := variance_rankKendallTauRV_le_secondMoment_sub μ hn hX hY hindep hatom
  have hdecomp := integral_concomitantConcordanceSum_sq_eq_five_terms μ hX hY
  have hE1 := integral_diag_concomitantConcordance_le μ hX hY
  have hE2 := two_mul_integral_chain_concomitantConcordance_le μ hn hX hY
  have hE3 := two_mul_integral_sharedUpper_concomitantConcordance_le μ hn hX hY
  have hE4 := two_mul_integral_sharedLower_concomitantConcordance_le μ hn hX hY
  have hE5 := integral_disjointPairs_concomitantConcordance_le μ hX hY hindep hatom
  have hsub_le :
      (∫ ω, concomitantConcordanceSum X Y ω ^ 2 ∂μ) -
        (∑ k : Fin n, ∑ m ∈ Finset.univ.erase k, crossConcordanceProb μ X Y m k) ^ 2 ≤
      (n : ℝ) * ((n : ℝ) - 1) / 2 +
        3 * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 3) := by
    linarith
  have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hsub_pos : 0 < (n : ℝ) - 1 := by linarith
  have hsub_ne : (n : ℝ) - 1 ≠ 0 := hsub_pos.ne'
  have hmul_le :
      16 / (((n : ℝ) - 1) ^ 4) *
        ((∫ ω, concomitantConcordanceSum X Y ω ^ 2 ∂μ) -
          (∑ k : Fin n, ∑ m ∈ Finset.univ.erase k, crossConcordanceProb μ X Y m k) ^ 2) ≤
      16 / (((n : ℝ) - 1) ^ 4) *
        ((n : ℝ) * ((n : ℝ) - 1) / 2 +
          3 * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 3)) :=
    mul_le_mul_of_nonneg_left hsub_le (by positivity)
  have halg :
      16 / (((n : ℝ) - 1) ^ 4) *
        ((n : ℝ) * ((n : ℝ) - 1) / 2 +
          3 * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 3)) =
      8 * (n : ℝ) * (2 * (n : ℝ) - 3) / (((n : ℝ) - 1) ^ 3) := by
    field_simp [hsub_ne]
    ring
  exact heq21.trans (hmul_le.trans_eq halg)

/-- Asymptotic vanishing `Var(\tilde{τ}_n) → 0` as `n → ∞`
(`Kendall_non-Identically_Distributed.tex`, line 309). -/
theorem tendsto_variance_rankKendallTauRV {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X Y : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ)
    (hatom : ∀ i, NullSingletonClass (μ.map (X i))) :
    Tendsto
      (fun n ↦ ProbabilityTheory.variance
        (rankKendallTauRV (fun i : Fin n ↦ X i) (fun i : Fin n ↦ Y i)) μ)
      atTop (nhds 0) := by
  have hupper_tendsto :
      Tendsto (fun n : ℕ ↦ (32 : ℝ) / ((n : ℝ) - 1)) atTop (nhds 0) := by
    have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) - 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop hden
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto ?_ ?_
  · exact Eventually.of_forall fun n ↦ ProbabilityTheory.variance_nonneg _ _
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hvar := variance_rankKendallTauRV_le μ hn
      (fun i : Fin n ↦ hX i) (fun i : Fin n ↦ hY i)
      (hindep.precomp Fin.val_injective) (fun i : Fin n ↦ hatom i)
    have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    have hsub_pos : 0 < (n : ℝ) - 1 := by linarith
    have hnum_le : 8 * (n : ℝ) * (2 * (n : ℝ) - 3) ≤ 32 * ((n : ℝ) - 1) ^ 2 := by
      nlinarith
    have hbound : 8 * (n : ℝ) * (2 * (n : ℝ) - 3) / (((n : ℝ) - 1) ^ 3) ≤
        32 / ((n : ℝ) - 1) := by
      rw [div_le_div_iff₀ (by positivity) hsub_pos]
      calc 8 * (n : ℝ) * (2 * (n : ℝ) - 3) * ((n : ℝ) - 1)
          ≤ (32 * ((n : ℝ) - 1) ^ 2) * ((n : ℝ) - 1) :=
            mul_le_mul_of_nonneg_right hnum_le hsub_pos.le
        _ = 32 * ((n : ℝ) - 1) ^ 3 := by ring
    exact hvar.trans hbound

/-- **Unconditional weak consistency**: `\tilde{τ}_n - τ_n → 0` in probability as `n → ∞`
via Chebyshev's inequality (`Kendall_non-Identically_Distributed.tex`, lines 251–255). -/
theorem tendstoInMeasure_rankKendallTauRV_sub {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X Y : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ)
    (hatom : ∀ i, NullSingletonClass (μ.map (X i))) :
    TendstoInMeasure μ
      (fun n ω ↦ rankKendallTauRV (fun i : Fin n ↦ X i) (fun i : Fin n ↦ Y i) ω -
        nonIdenticalKendallTau μ (fun i : Fin n ↦ X i) (fun i : Fin n ↦ Y i))
      atTop 0 := by
  rw [MeasureTheory.tendstoInMeasure_iff_norm]
  intro ε hε
  let Z : ℕ → Ω → ℝ := fun n ↦
    rankKendallTauRV (fun i : Fin n ↦ X i) (fun i : Fin n ↦ Y i)
  let τ : ℕ → ℝ := fun n ↦
    nonIdenticalKendallTau μ (fun i : Fin n ↦ X i) (fun i : Fin n ↦ Y i)
  have hvar0 := tendsto_variance_rankKendallTauRV μ hX hY hindep hatom
  have hcheb_tendsto :
      Tendsto (fun n ↦ ENNReal.ofReal (ProbabilityTheory.variance (Z n) μ / ε ^ 2))
        atTop (nhds 0) := by
    have hdiv : Tendsto (fun n ↦ ProbabilityTheory.variance (Z n) μ / ε ^ 2)
        atTop (nhds (0 / ε ^ 2)) := hvar0.div_const (ε ^ 2)
    rw [zero_div] at hdiv
    have h0 : ENNReal.ofReal 0 = 0 := ENNReal.ofReal_zero
    rw [← h0]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcheb_tendsto ?_ ?_
  · exact Eventually.of_forall fun _ ↦ bot_le
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hZ_meas : Measurable (Z n) :=
      measurable_rankKendallTauRV (fun i : Fin n ↦ hX i) (fun i : Fin n ↦ hY i)
    have hZ_memLp : MemLp (Z n) 2 μ := by
      refine MemLp.of_bound hZ_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      exact abs_rankKendallTau_le_one hn _ _
    have hZ_mean : μ[Z n] = τ n :=
      integral_rankKendallTauRV_eq μ (fun i : Fin n ↦ hX i) (fun i : Fin n ↦ hY i)
        (hindep.precomp Fin.val_injective) (fun i : Fin n ↦ hatom i)
    have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hZ_memLp hε
    simpa only [Pi.zero_apply, sub_zero, Real.norm_eq_abs, hZ_mean] using hcheb

private lemma tendstoInMeasure_of_sub_tendsto {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {Z : ℕ → Ω → ℝ} {a : ℕ → ℝ} {τ : ℝ}
    (hsub : TendstoInMeasure μ (fun n ω ↦ Z n ω - a n) atTop 0)
    (ha : Tendsto a atTop (nhds τ)) :
    TendstoInMeasure μ Z atTop (fun _ ↦ τ) := by
  rw [MeasureTheory.tendstoInMeasure_iff_norm] at hsub ⊢
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  have hsub' := hsub (ε / 2) hhalf
  have hdet : ∀ᶠ n in atTop, ‖a n - τ‖ < ε / 2 := Metric.tendsto_nhds.mp ha (ε / 2) hhalf
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsub' ?_ ?_
  · exact Eventually.of_forall fun _ ↦ bot_le
  · filter_upwards [hdet] with n hn
    refine measure_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero] at hω ⊢
    have htri : ‖Z n ω - τ‖ ≤ ‖Z n ω - a n‖ + ‖a n - τ‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    linarith

/-- **Repaired Theorem 2.3 (conditional consistency)** (`Kendall_non-Identically_Distributed.tex`,
lines 244–248): if `(X_1, Y_1), (X_2, Y_2), …` are independent bivariate vectors with atom-free
`X`-marginals and `τ_n → τ` as `n → ∞`, then the rank Kendall correlation coefficient
`\tilde{τ}_n` converges in probability to `τ`. -/
theorem tendstoInMeasure_rankKendallTauRV_of_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X Y : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ)
    (hatom : ∀ i, NullSingletonClass (μ.map (X i)))
    {τ : ℝ}
    (htau : Tendsto
      (fun n ↦ nonIdenticalKendallTau μ (fun i : Fin n ↦ X i) (fun i : Fin n ↦ Y i))
      atTop (nhds τ)) :
    TendstoInMeasure μ
      (fun n ↦ rankKendallTauRV (fun i : Fin n ↦ X i) (fun i : Fin n ↦ Y i))
      atTop (fun _ ↦ τ) :=
  tendstoInMeasure_of_sub_tendsto μ
    (tendstoInMeasure_rankKendallTauRV_sub μ hX hY hindep hatom) htau

/-- **Subsequential weak consistency** (repaired Theorems 2.2–2.3): for any independent sequence
`(X_1, Y_1), (X_2, Y_2), …` with atom-free `X`-marginals, there exist `τ ∈ [-1, 1]` and a
strictly increasing subsequence `φ : ℕ → ℕ` such that `τ_{φ(m)} → τ` and the rank Kendall
correlation coefficient `\tilde{τ}_{φ(m)}` converges in probability to `τ`. -/
theorem tendstoInMeasure_rankKendallTauRV_subseq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X Y : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ)
    (hatom : ∀ i, NullSingletonClass (μ.map (X i))) :
    ∃ τ ∈ Set.Icc (-1 : ℝ) 1, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun m ↦ nonIdenticalKendallTau μ (fun i : Fin (φ m) ↦ X i)
        (fun i : Fin (φ m) ↦ Y i)) atTop (nhds τ) ∧
      TendstoInMeasure μ
        (fun m ↦ rankKendallTauRV (fun i : Fin (φ m) ↦ X i) (fun i : Fin (φ m) ↦ Y i))
        atTop (fun _ ↦ τ) := by
  let P : ℕ → Measure (ℝ × ℝ) := fun k ↦ μ.map (fun ω ↦ (X k ω, Y k ω))
  have hP_prob : ∀ k, IsProbabilityMeasure (P k) := fun k ↦ by
    have : AEMeasurable (fun ω ↦ (X k ω, Y k ω)) μ := ((hX k).prodMk (hY k)).aemeasurable
    exact inferInstance
  have hP_fst_atom : ∀ k, NullSingletonClass (P k).fst := fun k ↦ by
    have hfst : (P k).fst = μ.map (X k) := by
      rw [Measure.fst, Measure.map_map measurable_fst ((hX k).prodMk (hY k))]
      rfl
    rw [hfst]
    exact hatom k
  have hP_atom : ∀ k, NullSingletonClass (P k) := fun k ↦ nullSingletonClass_of_fst (P k)
  obtain ⟨τ, hτ, φ, hφ_mono, htau_laws⟩ := exists_subseq_tendsto_nonIdenticalKendallTauOfLaws P
  have htau_eq : ∀ n : ℕ,
      nonIdenticalKendallTau μ (fun i : Fin n ↦ X i) (fun i : Fin n ↦ Y i) =
        nonIdenticalKendallTauOfLaws (fun i : Fin n ↦ P i) := fun n ↦ by
    rw [nonIdenticalKendallTau_eq_nonIdenticalKendallTauOfLaws μ
      (fun i : Fin n ↦ hX i) (fun i : Fin n ↦ hY i)
      (fun i j hij ↦ (hindep.precomp Fin.val_injective).indepFun hij)]
    rfl
  have htau : Tendsto (fun m ↦ nonIdenticalKendallTau μ (fun i : Fin (φ m) ↦ X i)
      (fun i : Fin (φ m) ↦ Y i)) atTop (nhds τ) := by
    simpa only [htau_eq] using htau_laws
  have hsub_subseq : TendstoInMeasure μ
      (fun m ω ↦ rankKendallTauRV (fun i : Fin (φ m) ↦ X i) (fun i : Fin (φ m) ↦ Y i) ω -
        nonIdenticalKendallTau μ (fun i : Fin (φ m) ↦ X i) (fun i : Fin (φ m) ↦ Y i))
      atTop 0 :=
    (tendstoInMeasure_rankKendallTauRV_sub μ hX hY hindep hatom).comp hφ_mono.tendsto_atTop
  exact ⟨τ, hτ, φ, hφ_mono, htau, tendstoInMeasure_of_sub_tendsto μ hsub_subseq htau⟩

end Papers.arxiv_2603_25055

end
