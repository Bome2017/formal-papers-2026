module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Humeyra Bodur, Frederik Walter, and Antonia Wachter-Zeh, "Probabilistic GC-Constraints for
Composite DNA", arXiv:2610.09998 (v1), https://arxiv.org/abs/2610.09998. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2610_09998.Defs

/-!
# Deterministic Reduction at $\epsilon = 0$ and Example 4 Benchmark

This module formalizes Remark 6 (Reduction to Deterministic Case) and Example 4 (Pessimism of
Deterministic Bounds) from Section II.B of H. Bodur, F. Walter, and A. Wachter-Zeh,
*"Probabilistic GC-Constraints for Composite DNA"* (`arXiv:2610.09998v1`):

1. At $\epsilon = 0$ and $k > 0$, global and $w$-windowed $\epsilon$-probabilistic GC compliance
   are equivalent to deterministic GC compliance (`compliesProbGC_zero_iff_compliesDetGC`,
   `compliesWindowProbGC_zero_iff_compliesWindowDetGC`).
2. Concrete verification of the length-$10$, resolution-$4$ sequence `example4Seq` showing
   deterministic rejection (`not_compliesDetGC_example4Seq`) alongside exact violation probability
   $1 / 64$ (`gcViolationProb_example4Seq`) and compliance probability $63 / 64$
   (`complianceProb_example4Seq`).

## Source correspondence

* Section II.B: Example 4 (`example4PureGC`, `example4PureAT`, `example4Mixed`, `example4Seq`,
  `sum_indMin_example4Seq`, `sum_indMax_example4Seq`, `not_compliesDetGC_example4Seq`,
  `gcViolationProb_example4Seq`, `complianceProb_example4Seq`, `compliesProbGC_example4Seq`);
  Remark 6 (`compliesProbGC_zero_iff_compliesDetGC`,
  `compliesWindowProbGC_zero_iff_compliesWindowDetGC`).

## Formalization Notes

None for the results in this module. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2610_09998

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory unitInterval

/-! ### 1. Reduction to the Deterministic Case at $\epsilon = 0$ (Remark 6) -/

private lemma poissonBinomialMeasure_real_eq_zero_iff {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) (A : Set ℕ) :
    (poissonBinomialMeasure p).real A = 0 ↔
      ∀ y ∈ A, poissonBinomialMeasure p {y} = 0 := by
  classical
  rw [measureReal_eq_zero_iff, poissonBinomialMeasure_apply, Finset.sum_eq_zero_iff]
  constructor
  · intro h y hy
    rw [poissonBinomialMeasure_singleton, Finset.sum_eq_zero_iff]
    intro s hs
    rw [Finset.mem_powersetCard] at hs
    exact h s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs.2.symm ▸ hy⟩)
  · intro h s hs
    rw [Finset.mem_filter] at hs
    have hy := h s.card hs.2
    rw [poissonBinomialMeasure_singleton, Finset.sum_eq_zero_iff] at hy
    exact hy s (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, rfl⟩)

private lemma card_filter_gcProbUnit_eq_one {k n : ℕ} (hk : 0 < k)
    (S : Fin n → CompositeSymbol k) :
    ((Finset.univ.filter fun j : Fin n ↦ (S j).gcProbUnit = 1).card : ℝ) =
      ∑ j : Fin n, ((S j).indMin : ℝ) := by
  classical
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [CompositeSymbol.indMin_def, CompositeSymbol.gcProbUnit_eq_one_iff hk]
  split_ifs <;> simp

private lemma card_filter_gcProbUnit_ne_zero {k n : ℕ} (hk : 0 < k)
    (S : Fin n → CompositeSymbol k) :
    ((Finset.univ.filter fun j : Fin n ↦ (S j).gcProbUnit ≠ 0).card : ℝ) =
      ∑ j : Fin n, ((S j).indMax : ℝ) := by
  classical
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hiff : (S j).gcProbUnit ≠ 0 ↔ 0 < (S j).gcCount := by
    rw [ne_eq, (S j).gcProbUnit_eq_zero_iff hk, Nat.pos_iff_ne_zero]
  simp only [CompositeSymbol.indMax_def, hiff]
  split_ifs <;> simp

private lemma card_filter_eq_one_le_card_filter_ne_zero {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) :
    (Finset.univ.filter fun i : ι ↦ p i = 1).card ≤
      (Finset.univ.filter fun i : ι ↦ p i ≠ 0).card := by
  classical
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  rw [hi]
  exact one_ne_zero

/-- **Remark 6 (Global Reduction to Deterministic Case)**: For positive resolution $k > 0$ and zero
error tolerance $\epsilon = 0$, the $\epsilon$-probabilistic GC constraint holds if and only if the
deterministic GC constraint holds. -/
theorem compliesProbGC_zero_iff_compliesDetGC {k n : ℕ} (hk : 0 < k) (α β : ℝ)
    (S : Fin n → CompositeSymbol k) :
    CompliesProbGC α β 0 S ↔ CompliesDetGC α β S := by
  classical
  let p : Fin n → unitInterval := fun j ↦ (S j).gcProbUnit
  let cMin : ℕ := (Finset.univ.filter fun j : Fin n ↦ p j = 1).card
  let cMax : ℕ := (Finset.univ.filter fun j : Fin n ↦ p j ≠ 0).card
  have hcMin_le_cMax : cMin ≤ cMax := card_filter_eq_one_le_card_filter_ne_zero p
  have hcMin_eq : (cMin : ℝ) = ∑ j : Fin n, ((S j).indMin : ℝ) :=
    card_filter_gcProbUnit_eq_one hk S
  have hcMax_eq : (cMax : ℝ) = ∑ j : Fin n, ((S j).indMax : ℝ) :=
    card_filter_gcProbUnit_ne_zero hk S
  rw [compliesProbGC_iff, compliesDetGC_iff, ← hcMin_eq, ← hcMax_eq, gcViolationProb_def,
    gcCountMeasure_def]
  have hnonneg₁ : 0 ≤ (poissonBinomialMeasure p).real {y : ℕ | (y : ℝ) < (n : ℝ) * α} :=
    measureReal_nonneg
  have hnonneg₂ : 0 ≤ (poissonBinomialMeasure p).real {y : ℕ | (n : ℝ) * β < (y : ℝ)} :=
    measureReal_nonneg
  have hle_zero :
      (poissonBinomialMeasure p).real {y : ℕ | (y : ℝ) < (n : ℝ) * α} +
          (poissonBinomialMeasure p).real {y : ℕ | (n : ℝ) * β < (y : ℝ)} ≤ 0 ↔
        (poissonBinomialMeasure p).real {y : ℕ | (y : ℝ) < (n : ℝ) * α} = 0 ∧
          (poissonBinomialMeasure p).real {y : ℕ | (n : ℝ) * β < (y : ℝ)} = 0 := by
    constructor
    · intro h; exact ⟨by linarith, by linarith⟩
    · rintro ⟨h₁, h₂⟩; linarith
  rw [hle_zero, poissonBinomialMeasure_real_eq_zero_iff, poissonBinomialMeasure_real_eq_zero_iff]
  refine and_congr ?_ ?_
  · constructor
    · intro h
      by_contra! hlt
      have hne : poissonBinomialMeasure p {cMin} ≠ 0 :=
        (poissonBinomialMeasure_singleton_ne_zero_iff p cMin).mpr ⟨le_rfl, hcMin_le_cMax⟩
      exact hne (h cMin hlt)
    · intro hle y hy
      rw [Set.mem_ofPred_eq] at hy
      by_contra hne
      have hsupp := (poissonBinomialMeasure_singleton_ne_zero_iff p y).mp hne
      have hyle : (cMin : ℝ) ≤ (y : ℝ) := Nat.cast_le.mpr hsupp.1
      linarith
  · constructor
    · intro h
      by_contra! hlt
      have hne : poissonBinomialMeasure p {cMax} ≠ 0 :=
        (poissonBinomialMeasure_singleton_ne_zero_iff p cMax).mpr ⟨hcMin_le_cMax, le_rfl⟩
      exact hne (h cMax hlt)
    · intro hle y hy
      rw [Set.mem_ofPred_eq] at hy
      by_contra hne
      have hsupp := (poissonBinomialMeasure_singleton_ne_zero_iff p y).mp hne
      have hyle : (y : ℝ) ≤ (cMax : ℝ) := Nat.cast_le.mpr hsupp.2
      linarith

/-- **Remark 6 (Windowed Reduction to Deterministic Case)**: For positive resolution $k > 0$ and
zero error tolerance $\epsilon = 0$, the $w$-windowed $\epsilon$-probabilistic GC constraint holds
if and only if the $w$-windowed deterministic GC constraint holds. -/
theorem compliesWindowProbGC_zero_iff_compliesWindowDetGC {k n : ℕ} (hk : 0 < k) (w : ℕ)
    (α β : ℝ) (S : Fin n → CompositeSymbol k) :
    CompliesWindowProbGC w α β 0 S ↔ CompliesWindowDetGC w α β S := by
  simp only [compliesWindowProbGC_iff, compliesWindowDetGC_iff,
    compliesProbGC_zero_iff_compliesDetGC hk]

/-! ### 2. Concrete Benchmark: Pessimism of Deterministic Bounds (Example 4) -/

/-- A pure-GC composite symbol $(0, 0, 4, 0) \in \mathcal{A}_4$ with $q(S) = 1$. -/
def example4PureGC : CompositeSymbol 4 := ⟨0, 0, 4, 0, rfl⟩

/-- A pure-AT composite symbol $(4, 0, 0, 0) \in \mathcal{A}_4$ with $q(S) = 0$. -/
def example4PureAT : CompositeSymbol 4 := ⟨4, 0, 0, 0, rfl⟩

/-- A mixed AT-biased composite symbol $(3, 1, 0, 0) \in \mathcal{A}_4$ with $3$ adenines and
$1$ cytosine, yielding $q(S) = 1/4 = 0.25$. -/
def example4Mixed : CompositeSymbol 4 := ⟨3, 1, 0, 0, rfl⟩

/-- The length-$10$ composite DNA sequence at resolution $k = 4$ from Example 4, consisting of
$4$ pure-GC symbols ($q = 1$), $3$ pure-AT symbols ($q = 0$), and $3$ mixed symbols ($q = 1/4$). -/
def example4Seq (j : Fin 10) : CompositeSymbol 4 :=
  if j.1 < 4 then example4PureGC
  else if j.1 < 7 then example4PureAT
  else example4Mixed

/-- Definitional formula for `example4Seq`. -/
theorem example4Seq_def (j : Fin 10) :
    example4Seq j =
      if j.1 < 4 then example4PureGC
      else if j.1 < 7 then example4PureAT
      else example4Mixed := rfl

/-- The guaranteed minimum physical GC count $\sum_{j=1}^{10} \mathbb{I}_{\min}(S_j)$ of
`example4Seq` is $4$. -/
theorem sum_indMin_example4Seq : ∑ j : Fin 10, ((example4Seq j).indMin : ℝ) = 4 := by
  have h : ∑ j : Fin 10, (example4Seq j).indMin = 4 := by decide
  exact_mod_cast h

/-- The potential maximum physical GC count $\sum_{j=1}^{10} \mathbb{I}_{\max}(S_j)$ of
`example4Seq` is $7$. -/
theorem sum_indMax_example4Seq : ∑ j : Fin 10, ((example4Seq j).indMax : ℝ) = 7 := by
  have h : ∑ j : Fin 10, (example4Seq j).indMax = 7 := by decide
  exact_mod_cast h

/-- The composite sequence `example4Seq` is rejected by the deterministic GC constraint with
limits $\alpha = 0.4$ and $\beta = 0.6$ because its potential maximum GC weight is $7 > 6$. -/
theorem not_compliesDetGC_example4Seq : ¬ CompliesDetGC (0.4 : ℝ) (0.6 : ℝ) example4Seq := by
  rw [compliesDetGC_iff, sum_indMin_example4Seq, sum_indMax_example4Seq]
  norm_num

private lemma gcCountMeasure_example4Seq_eq_zero_of_lt_four {y : ℕ} (hy : y < 4) :
    gcCountMeasure example4Seq {y} = 0 := by
  classical
  by_contra hne
  have hsupp := (poissonBinomialMeasure_singleton_ne_zero_iff
    (fun j : Fin 10 ↦ (example4Seq j).gcProbUnit) y).mp hne
  have hcard : (Finset.univ.filter fun j : Fin 10 ↦ (example4Seq j).gcProbUnit = 1).card = 4 := by
    have h := card_filter_gcProbUnit_eq_one (by decide : 0 < 4) example4Seq
    rw [sum_indMin_example4Seq] at h
    exact_mod_cast h
  omega

private lemma gcCountMeasure_example4Seq_eq_zero_of_seven_lt {y : ℕ} (hy : 7 < y) :
    gcCountMeasure example4Seq {y} = 0 := by
  classical
  by_contra hne
  have hsupp := (poissonBinomialMeasure_singleton_ne_zero_iff
    (fun j : Fin 10 ↦ (example4Seq j).gcProbUnit) y).mp hne
  have hcard : (Finset.univ.filter fun j : Fin 10 ↦ (example4Seq j).gcProbUnit ≠ 0).card = 7 := by
    have h := card_filter_gcProbUnit_ne_zero (by decide : 0 < 4) example4Seq
    rw [sum_indMax_example4Seq] at h
    exact_mod_cast h
  omega

private def example4MaxSet : Finset (Fin 10) :=
  Finset.univ.filter (fun j : Fin 10 ↦ j.1 < 4 ∨ 7 ≤ j.1)

private lemma card_example4MaxSet : example4MaxSet.card = 7 := by decide

private lemma gcProbUnit_example4Seq_coe (j : Fin 10) :
    ((example4Seq j).gcProbUnit : ℝ) =
      if j.1 < 4 then 1 else if j.1 < 7 then 0 else 1 / 4 := by
  fin_cases j <;>
    simp [example4Seq, example4PureGC, example4PureAT, example4Mixed, CompositeSymbol.gcCount_def]

private lemma poissonBinomialWeight_example4Seq_eq_zero_of_ne (s : Finset (Fin 10))
    (hcard : s.card = 7) (hne : s ≠ example4MaxSet) :
    (poissonBinomialWeight (fun j : Fin 10 ↦ (example4Seq j).gcProbUnit) s : ℝ) = 0 := by
  classical
  have hnot_sub : ¬ s ⊆ example4MaxSet := by
    intro hsub
    exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [card_example4MaxSet, hcard]))
  obtain ⟨j, hjs, hjnot⟩ := Finset.not_subset.mp hnot_sub
  have hj_zero : (example4Seq j).gcProbUnit = 0 := by
    rw [example4MaxSet, Finset.mem_filter] at hjnot
    simp only [Finset.mem_univ, true_and] at hjnot
    have hj_mid : 4 ≤ j.1 ∧ j.1 < 7 := by omega
    rw [← Subtype.coe_inj, Set.Icc.coe_zero, gcProbUnit_example4Seq_coe]
    simp [hj_mid.2, Nat.not_lt.mpr hj_mid.1]
  have hw0 : poissonBinomialWeight (fun j : Fin 10 ↦ (example4Seq j).gcProbUnit) s = 0 := by
    by_contra hw
    exact ((poissonBinomialWeight_ne_zero_iff _ s).mp hw).1 j hjs hj_zero
  exact_mod_cast hw0

private lemma poissonBinomialWeight_example4Seq_maxSet :
    (poissonBinomialWeight (fun j : Fin 10 ↦ (example4Seq j).gcProbUnit) example4MaxSet : ℝ) =
      1 / 64 := by
  classical
  rw [poissonBinomialWeight_def]
  push_cast
  simp only [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq, gcProbUnit_example4Seq_coe]
  have h1 :
      (∏ i ∈ example4MaxSet,
        (if i.1 < 4 then (1 : ℝ) else if i.1 < 7 then 0 else 1 / 4)) = 1 / 64 := by
    have hset : example4MaxSet = {0, 1, 2, 3, 7, 8, 9} := by decide
    rw [hset]; norm_num
  have h2 :
      (∏ i ∈ example4MaxSetᶜ,
        (1 - if i.1 < 4 then (1 : ℝ) else if i.1 < 7 then 0 else 1 / 4)) = 1 := by
    have hset : example4MaxSetᶜ = {4, 5, 6} := by decide
    rw [hset]; norm_num
  rw [h1, h2, mul_one]

private lemma gcCountMeasure_real_singleton_seven_example4Seq :
    (gcCountMeasure example4Seq).real {7} = 1 / 64 := by
  classical
  rw [gcCountMeasure_def, poissonBinomialMeasure_real_singleton]
  have hmem : example4MaxSet ∈ (Finset.univ : Finset (Fin 10)).powersetCard 7 := by
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, card_example4MaxSet⟩
  rw [Finset.sum_eq_single example4MaxSet]
  · exact poissonBinomialWeight_example4Seq_maxSet
  · intro s hs hne
    rw [Finset.mem_powersetCard] at hs
    exact poissonBinomialWeight_example4Seq_eq_zero_of_ne s hs.2 hne
  · intro hnot; exact (hnot hmem).elim

private lemma example4_lt_four_iff (y : ℕ) : (y : ℝ) < ((10 : ℕ) : ℝ) * 0.4 ↔ y < 4 := by
  rw [show ((10 : ℕ) : ℝ) * 0.4 = ((4 : ℕ) : ℝ) by norm_num, Nat.cast_lt]

private lemma example4_six_lt_iff (y : ℕ) : ((10 : ℕ) : ℝ) * 0.6 < (y : ℝ) ↔ 6 < y := by
  rw [show ((10 : ℕ) : ℝ) * 0.6 = ((6 : ℕ) : ℝ) by norm_num, Nat.cast_lt]

/-- The probabilistic GC constraint violation probability $\Pr(Y < 4) + \Pr(Y > 6)$ of
`example4Seq` is $1 / 64 = (0.25)^3$. -/
theorem gcViolationProb_example4Seq :
    gcViolationProb (0.4 : ℝ) (0.6 : ℝ) example4Seq = 1 / 64 := by
  classical
  rw [gcViolationProb_def]
  have hlow : (gcCountMeasure example4Seq).real {y : ℕ | (y : ℝ) < ((10 : ℕ) : ℝ) * 0.4} = 0 := by
    rw [gcCountMeasure_def, poissonBinomialMeasure_real_eq_zero_iff]
    intro y hy
    rw [Set.mem_ofPred_eq, example4_lt_four_iff] at hy
    exact gcCountMeasure_example4Seq_eq_zero_of_lt_four hy
  have hhigh :
      (gcCountMeasure example4Seq).real {y : ℕ | ((10 : ℕ) : ℝ) * 0.6 < (y : ℝ)} =
        (gcCountMeasure example4Seq).real {7} := by
    rw [measureReal_def, measureReal_def]
    congr 1
    have hsplit : {y : ℕ | ((10 : ℕ) : ℝ) * 0.6 < (y : ℝ)} = {7} ∪ {y : ℕ | 7 < y} := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, example4_six_lt_iff]
      omega
    rw [hsplit, measure_union (by simp) MeasurableSet.of_discrete]
    have hzero : gcCountMeasure example4Seq {y : ℕ | 7 < y} = 0 := by
      rw [← measureReal_eq_zero_iff, gcCountMeasure_def, poissonBinomialMeasure_real_eq_zero_iff]
      intro y hy
      exact gcCountMeasure_example4Seq_eq_zero_of_seven_lt hy
    rw [hzero, add_zero]
  rw [hlow, hhigh, zero_add, gcCountMeasure_real_singleton_seven_example4Seq]

/-- The probability that a physical DNA strand synthesized from `example4Seq` contains between
$4$ and $6$ GC nucleotides is $63 / 64$. -/
theorem complianceProb_example4Seq :
    (gcCountMeasure example4Seq).real {y : ℕ | 4 ≤ y ∧ y ≤ 6} = 63 / 64 := by
  have hcompl :
      {y : ℕ | 4 ≤ y ∧ y ≤ 6}ᶜ =
        {y : ℕ | (y : ℝ) < ((10 : ℕ) : ℝ) * 0.4} ∪
          {y : ℕ | ((10 : ℕ) : ℝ) * 0.6 < (y : ℝ)} := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union, example4_lt_four_iff,
      example4_six_lt_iff]
    omega
  have hdisj :
      Disjoint {y : ℕ | (y : ℝ) < ((10 : ℕ) : ℝ) * 0.4}
        {y : ℕ | ((10 : ℕ) : ℝ) * 0.6 < (y : ℝ)} := by
    rw [Set.disjoint_left]
    intro y hy1 hy2
    simp only [Set.mem_ofPred_eq, example4_lt_four_iff, example4_six_lt_iff] at hy1 hy2
    omega
  have hprob := probReal_compl_eq_one_sub (μ := gcCountMeasure example4Seq)
    (s := {y : ℕ | 4 ≤ y ∧ y ≤ 6}) MeasurableSet.of_discrete
  rw [hcompl, measureReal_union hdisj MeasurableSet.of_discrete] at hprob
  change gcViolationProb (0.4 : ℝ) (0.6 : ℝ) example4Seq =
    1 - (gcCountMeasure example4Seq).real {y : ℕ | 4 ≤ y ∧ y ≤ 6} at hprob
  rw [gcViolationProb_example4Seq] at hprob
  linarith

/-- The sequence `example4Seq` complies with the $\epsilon$-probabilistic GC constraint with
limits $\alpha = 0.4$, $\beta = 0.6$, and error tolerance $\epsilon = 0.02$
(since $1 / 64 = 0.015625 \le 0.02$). -/
theorem compliesProbGC_example4Seq :
    CompliesProbGC (0.4 : ℝ) (0.6 : ℝ) (0.02 : ℝ) example4Seq := by
  rw [compliesProbGC_iff, gcViolationProb_example4Seq]
  norm_num

end Papers.arxiv_2610_09998
end
